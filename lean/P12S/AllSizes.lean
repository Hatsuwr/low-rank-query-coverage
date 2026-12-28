module

public import P12S.Cut

@[expose] public section

/-! All sample sizes s=n+2 ≥ 6. The last theorem starts from a finite
weighted symmetric binary graph and the actual count of compatible
binary sign choices. It includes the edit penalty to the threshold cut.
No moment identities or scalar bounds are hypotheses of that theorem. -/
noncomputable section
namespace P12S
open Finset
variable {ι α : Type*} [Fintype ι] [LinearOrder ι] [Fintype α] [DecidableEq α]
variable {n : ℕ} {x h U T M : ℝ}

theorem combine_loss (w : Budget n h x U T M) :
    g n*lower n h U T M =
      g n*((1-h)^(n+2)-(n+2:ℝ)/2*(1-h)^n*U*eta n h U) +
      g n*(h^(n+2)-(n+2:ℝ)/2*h^n*T) +
      (n+2:ℝ)*(147/100*g n*(1-h)^n*M-(n+1:ℝ)*n/4*h*(1-h)^(n-1)*U) := by
  have p := low_pos w
  have k := g_pos w.size
  have e : (1-h)^(n-1) = (1-h)^n/(1-h) := by
    rw [eq_div_iff p.ne',←pow_succ,Nat.sub_add_cancel (by linarith only [w.size] : 1 ≤ n)]
  unfold lower cost target
  rw [e]
  field_simp
  ring

variable (G : Graph α)

theorem cut_lower (u v : α → ℝ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hm : mass u = 1-mass v)
    (hd : ∀ i, u i ≠ 0 → deg G u i ≤ t)
    (hz : ∀ i, v i ≠ 0 → mass u-deg G u i ≤ 53/100)
    (w : Budget n (mass v) x (pairs G u u) (pairs G v v) (mass v*mass u-pairs G v u))
    (size : Fintype.card ι = n+2) {f : (ι → α) → ℝ} (H : Envelope G n f) :
    g n*target n x + edit (pairs G u u) (pairs G v v) (mass v*mass u-pairs G v u)/1000 ≤
      avg (fun _ i => v i+u i) f := by
  have l := pure_low G u hu hd hm (low_pos w) w.size size H
  have r := pure_high G v hv w.size size H
  have hl : 927/1000 ≤ mass u := by linarith only [bound_h w,hm]
  have z := sum_le_sum (s:=(univ : Finset ι))
    (fun i _ => mixed G i u v hu hv hl hz w.size size H)
  rw [sum_const,nsmul_eq_mul,card_univ,size,Nat.cast_add,Nat.cast_ofNat] at z
  have e := add_le_add (add_le_add l r) z
  have p := keep_cases u v hu hv (by omega) f (envelope_nonneg G H)
  refine (lower_bound w).trans (le_trans ?_ p)
  rw [combine_loss w]
  rw [hm] at e ⊢
  exact e

def distance (w : α → ℝ) :=
  let u := low G w
  let v := high G w
  edit (pairs G u u) (pairs G v v) (mass v*mass u-pairs G v u)

/-- With s=n+2 independent sampled positions, edge density p=2x(1-x)
at most 2^(2-s), and x the smaller root, the expected sign loss is at
least the complete-cut value plus 1/1000 of the ordered edit mass. -/
theorem sign_cut_bound (w : α → ℝ) (hw : ∀ i, 0 ≤ w i) (hm : mass w = 1)
    (hn : 4 ≤ n) (size : Fintype.card ι = n+2) (x0 : 0 ≤ x) (xh : x ≤ 1/2)
    (hp : pairs G w w = 2*x*(1-x)) (small : pairs G w w*2^n ≤ 1) :
    g n*target n x + distance G w/1000 ≤
      avg (fun _ : ι => w) (ambiguity G) := by
  have e := cut_lower G _ _ (low_nonneg G hw) (high_pos G hw) (low_mass G hm)
    (low_degree G hw) (missing_degree G hw hm) (feasible G hw hm hn x0 xh hp small)
    size (actual_loss G size)
  rw [whole] at e
  exact e

end P12S