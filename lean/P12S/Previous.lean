module

public import P12S.Test

@[expose] public section

noncomputable section
namespace P12S
open Finset

variable {X Y : ℝ} {n : ℕ}

theorem thin (hx : 0 ≤ X) (hy : 0 < Y) (hxy : X ≤ Y) (hs : X+Y ≤ 1)
    (h : test n X Y ≤ test (n+1) X Y) : step n * X ≤ Y := by
  have hp := rise hx hy hxy h
  nlinarith [mul_le_mul_of_nonneg_left hs (step_pos n).le]

theorem factor_gain (n : ℕ) (h : step (n+1) ≤ (step (n+1)+1)*Y) :
    g n * (1+(1/step (n+1))^2) < g (n+1)*Y := by
  let T := step (n+1)
  have hp : 0 < T := step_pos _
  apply lt_of_mul_lt_mul_right _ (by linarith : 0 ≤ T+2)
  change g n * (1+(1/T)^2) * (step (n+1)+2) < g (n+1)*Y*(step (n+1)+2)
  rw [mul_right_comm,g_before,mul_right_comm (g (n+1)),g_step]
  change (T-2)*(1+(1/T)^2) < T*Y
  have ht : (T-2)*(1+(1/T)^2) < T*(T/(T+1)) := by
    field_simp
    nlinarith only [show 0 < T^3+T^2+T+2 by positivity]
  exact ht.trans_le (mul_le_mul_of_nonneg_left ((div_le_iff₀ (by linarith : 0 < T+1)).mpr
    (by rw [mul_comm]; exact h)) hp.le)

theorem previous (hx : 0 ≤ X) (hy : 0 < Y) (hxy : X ≤ Y) (hs : X+Y ≤ 1)
    (h : test (n+1) X Y ≤ test (n+2) X Y) :
    test n X Y < test (n+1) X Y := by
  have a := thin hx hy hxy hs h
  have b := factor_gain n (rise hx hy hxy h)
  have c : X^(n+2) ≤ (1/step (n+1))^2*Y^(n+2) := by
    have hq : X ≤ (1/step (n+1))*Y := by
      rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (step_pos _),mul_comm]
      exact a
    have e := mul_le_mul (pow_le_pow_left₀ hx hq 2) (pow_le_pow_left₀ hx hxy n)
      (pow_nonneg hx _) (sq_nonneg _)
    rw [pow_add,pow_add]
    rw [mul_comm (X^n)]
    exact e.trans (le_of_eq (by ring))
  have d := mul_lt_mul_of_pos_right b (show 0 < Y^(n+2) by positivity)
  unfold test
  rw [show n+1+2=n+2+1 by omega,pow_succ X (n+2),pow_succ Y (n+2)]
  linarith only [d,mul_le_mul_of_nonneg_left c (g_positive n).le,
    mul_nonneg (g_positive (n+1)).le (show 0 ≤ X^(n+2)*X by positivity)]

end P12S
