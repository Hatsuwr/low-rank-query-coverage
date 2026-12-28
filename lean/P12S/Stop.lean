module

public import P12S.Previous
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

noncomputable section
namespace P12S
open Finset

variable {X Y : ℝ} {n : ℕ}

theorem test_region (hx : 0 ≤ X) (hy : 0 < Y) (hxy : X ≤ Y)
    (h : test n X Y ≤ test (n+1) X Y)
    (x : ℝ) (h0 : 0 ≤ x) (hY : Y ≤ 1-x) : 2*x*(1-x)*2^(n+1) < 1 := by
  have ha := rise hx hy hxy h
  have hh : (2:ℝ)^(n+2)*x ≤ 1+x := by
    have hp := step_pos n
    have a := ha.trans (mul_le_mul_of_nonneg_left hY (by linarith))
    unfold step at a
    linarith
  rcases h0.eq_or_lt with rfl|h1
  · simp
  have z := mul_le_mul_of_nonneg_right hh (show 0 ≤ 1-x by linarith)
  rw [show n+2=n+1+1 by omega,pow_succ (2:ℝ) (n+1)] at z
  nlinarith only [z,sq_pos_of_pos h1]

theorem exists_stop (hx : 0 ≤ X) (hy : 0 < Y) (hxy : X ≤ Y) (hu : Y < 1) :
    ∃ k : ℕ, test (k+1) X Y ≤ test k X Y := by
  obtain ⟨n,hn⟩ := exists_nat_gt (Y/(1-Y))
  have he := (div_lt_iff₀ (sub_pos.mpr hu)).mp hn
  have hb (m : ℕ) : (m:ℝ) ≤ step m := by
    induction m with
    | zero => simpa using (step_pos 0).le
    | succ m ih =>
      have h : step (m+1)=2*step m+2 := by
        unfold step
        rw [show m+1+2=m+2+1 by omega,pow_succ]
        ring
      rw [Nat.cast_succ,h]
      linarith
  refine ⟨n,le_of_not_gt (fun hlt => ?_)⟩
  have hc := mul_le_mul_of_nonneg_right (hb n) (sub_pos.mpr hu).le
  linarith only [he,hc,rise hx hy hxy hlt.le]

theorem falls (hx : 0 ≤ X) (hy : 0 < Y) (hxy : X ≤ Y) (hs : X+Y ≤ 1)
    (h : test (n+1) X Y ≤ test n X Y) (m : ℕ) (hm : n < m) :
    test (m+1) X Y < test m X Y := by
  induction m,hm using Nat.le_induction with
  | base => exact lt_of_not_ge fun hh => (previous hx hy hxy hs hh).not_ge h
  | succ i _ ih => exact lt_of_not_ge fun hh => (previous hx hy hxy hs hh).not_ge ih.le

theorem stops (hx : 0 ≤ X) (hy : 0 < Y) (hxy : X ≤ Y) (hs : X+Y ≤ 1) (hu : Y < 1) :
    ∃ n : ℕ, test (n+1) X Y ≤ test n X Y ∧
     (∀ m < n, test m X Y < test (m+1) X Y) ∧
     (∀ m > n, test (m+1) X Y < test m X Y) := by
  classical
  have e := exists_stop hx hy hxy hu
  refine ⟨Nat.find e,Nat.find_spec e,?_,falls hx hy hxy hs (Nat.find_spec e)⟩
  exact fun _ h => lt_of_not_ge (Nat.find_min e h)

end P12S
