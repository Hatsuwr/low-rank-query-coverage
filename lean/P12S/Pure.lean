module

public import P12S.Game

@[expose] public section

/-! The two contributions with all sample positions on one side of
the degree cut. The second moment improves the low-side estimate. -/
noncomputable section
namespace P12S
open Finset

variable {ι α : Type*} [Fintype ι] [LinearOrder ι] [Fintype α] [DecidableEq α]
variable (G : Graph α) {n : ℕ} {f : (ι → α) → ℝ}

theorem pure_high (u : α → ℝ) (hu : ∀ x, 0 ≤ u x) (hn : 4 ≤ n)
    (size : Fintype.card ι = n+2) (H : Envelope G n f) :
    g n*((mass u)^(n+2) - (n+2:ℝ)/2*(mass u)^n*pairs G u u) ≤
      avg (fun _ => u) f := by
  have e := avg_le (fun _ : ι => u)
    (fun X => g n - g n/(n+1:ℝ)*countE G univ X) f (fun _ => hu)
    (fun X => by
      obtain ⟨r,hr,hj,h⟩ := H X
      exact (linear_loss hn hr hj).trans h)
  rw [avg_sub,avg_const,prod_const,card_univ,size,avg_mul,average_edges G u n size] at e
  refine le_trans (le_of_eq ?_) e
  field_simp

def beta (n : ℕ) (l U : ℝ) := t/l + U/(l*t) + (n-1:ℝ)*U/(2*l^2)

theorem raw_second {l U W : ℝ} (hn : 4 ≤ n) (hl : 0 < l)
    (hw : 2*W ≤ t*U + U^2/t) :
    2*n*W*l^(n-1) + n*(n-1:ℝ)/2 * U^2*l^(n-2) ≤ n*l^n*U*beta n l U := by
  have a : l^(n-1) = l^n/l := by
    rw [eq_div_iff hl.ne',←pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  have b : l^(n-2) = l^n/l^2 := by
    rw [eq_div_iff (by positivity),←pow_add, Nat.sub_add_cancel (by omega : 2 ≤ n)]
  rw [a,b]
  calc
    _ ≤ n*(l^n/l)*(t*U+U^2/t) + n*(n-1:ℝ)/2*U^2*(l^n/l^2) := by
      linarith only [mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ n*(l^n/l))]
    _ = _ := by
      have tp : 0 < t := by norm_num [t]
      unfold beta
      field_simp

theorem scale_gain (hn : 4 ≤ n) (l U h : ℝ) (he : l = 1-h) :
    1/2^(n+1)*((n+2:ℝ)*(n+1)/2*l^n*U) +
      bend (n+1)/2^(n+1)*((n+2:ℝ)*(n+1)/2*(n*l^n*U*beta n l U)) =
        g n*((n+2:ℝ)/2*l^n*U*eta n h U) := by
  have k : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have p : 0 < (2:ℝ)^(n+1)-1 := sub_pos.mpr (power_big hn)
  have a1 : (1:ℝ)/2^(n+1)*(n+1) = g n*a n := by
    unfold g a
    field_simp
  have a2 : bend (n+1)/2^(n+1)*((n+1:ℝ)*n) = g n*(1-a n) := by
    unfold bend g a
    push_cast
    rw [add_sub_cancel_right]
    field_simp
  have ee : eta n h U = a n+(1-a n)*beta n l U := by rw [he]; rfl
  rw [ee]
  linear_combination (n+2:ℝ)/2*l^n*U*a1 + (n+2:ℝ)/2*l^n*U*beta n l U*a2

theorem pure_low (u : α → ℝ) (hu : ∀ x, 0 ≤ u x)
    (hd : ∀ x, u x ≠ 0 → deg G u x ≤ t) {h : ℝ} (hm : mass u = 1-h)
    (hl : 0 < 1-h) (hn : 4 ≤ n) (size : Fintype.card ι = n+2) (H : Envelope G n f) :
    g n*((1-h)^(n+2) - (n+2:ℝ)/2*(1-h)^n*pairs G u u*eta n h (pairs G u u)) ≤
      avg (fun _ => u) f := by
  have e := avg_le (fun _ : ι => u)
      (fun X => g n - 1/2^(n+1)*countE G univ X -
        bend (n+1)/2^(n+1)*((countE G univ X-1)*countE G univ X)) f (fun _ => hu)
      (fun X => by
        obtain ⟨r,hr,hj,z⟩ := H X
        exact (quadratic_loss hn hr hj (count_gap G X)).trans z)
  rw [avg_sub,avg_sub,avg_const,prod_const,card_univ,size,avg_mul,avg_mul,
    average_edges G u n size,second_moment G u hn size,hm] at e
  have p := raw_second hn hl (wedges_bound G u hu hd)
  have b := bend_nonneg (by omega : 2 ≤ n+1)
  have m := mul_le_mul_of_nonneg_left p (by positivity : 0 ≤ (n+2:ℝ)*(n+1)/2)
  have k := mul_le_mul_of_nonneg_left m (by positivity : 0 ≤ bend (n+1)/2^(n+1))
  linarith only [e,k,scale_gain hn (1-h) (pairs G u u) h rfl]

end P12S