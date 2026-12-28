module

public import P12S.Base

@[expose] public section

noncomputable section
namespace P12S
open Finset

/-! Write X = ax and Y = a(1−x), and index tests by n=s−2. -/
def test (n : ℕ) (X Y : ℝ) := g n * (X^(n+2)+Y^(n+2))

def step (n : ℕ) : ℝ := 2^(n+2)-2

theorem step_pos (n : ℕ) : 0 < step n := by
  have h : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
  rw [step,pow_add]
  linarith

theorem g_step (n : ℕ) : g n*(step n+2)=step n := by
  rw [g,step,sub_add_cancel]
  field_simp
  ring

theorem g_after (n : ℕ) : g (n+1)*(step n+2)=step n+1 := by
  rw [g,step,sub_add_cancel]
  field_simp
  ring

theorem g_before (n : ℕ) : g n * (step (n+1)+2) = step (n+1)-2 := by
  rw [g,step,sub_add_cancel]
  field_simp
  ring

theorem g_positive (n : ℕ) : 0 < g n := by
  have h := step_pos n
  exact pos_of_mul_pos_left (by rw [g_step]; exact h) (by linarith : 0 ≤ step n+2)

variable {X Y : ℝ} {n : ℕ}

theorem rise (hx : 0 ≤ X) (hy : 0 < Y) (hxy : X ≤ Y)
    (h : test n X Y ≤ test (n+1) X Y) :
    step n ≤ (step n+1)*Y := by
  have hm : 0 < X^(n+2)+Y^(n+2) := by positivity
  have ht : g n ≤ g (n+1)*Y := by
    apply le_of_mul_le_mul_right _ hm
    apply h.trans
    unfold test
    rw [show n+1+2=n+2+1 by omega,pow_succ X (n+2),pow_succ Y (n+2),mul_assoc (g (n+1)) Y]
    apply mul_le_mul_of_nonneg_left _ (g_positive _).le
    linarith [mul_le_mul_of_nonneg_left hxy (show 0 ≤ X^(n+2) by positivity)]
  have z := mul_le_mul_of_nonneg_right ht (by linarith [step_pos n] : 0 ≤ step n+2)
  rwa [g_step,mul_right_comm (g (n+1)),g_after] at z

end P12S
