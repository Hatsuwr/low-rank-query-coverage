module

public import P12S.Base

@[expose] public section

/-! Conditional on one high-degree draw, the contribution before the
edges among low-degree vertices are added has a uniform linear bound. -/
noncomputable section
namespace P12S

theorem star_five {z : ℝ} (z0 : 0 ≤ z) (hz : z ≤ 530/927) :
    147/100*z*g 4 ≤ 1-(1-z/2)^5 := by
  have b : 662/927 ≤ 1-z/2 := by linarith
  have p := pow_le_pow_left₀ (by norm_num) b 2
  have q := pow_le_pow_left₀ (by norm_num) b 3
  have r := pow_le_pow_left₀ (by norm_num) b 4
  have l : 147/100*g 4 ≤ (1+(1-z/2)+(1-z/2)^2+(1-z/2)^3+(1-z/2)^4)/2 := by
    unfold g
    linarith only [b,p,q,r]
  linarith only [mul_le_mul_of_nonneg_right l z0]

theorem star {z : ℝ} (z0 : 0 ≤ z) (hz : z ≤ 530/927) {n : ℕ} (hn : 4 ≤ n) :
    147/100*z*g n ≤ 1-(1-z/2)^(n+1) := by
  induction n, hn using Nat.le_induction with
  | base => exact star_five z0 hz
  | succ k hk ih =>
    have p : (147:ℝ)/100 ≤ 2^(k+1)*(1-z/2)^(k+1) := by
      rw [← mul_pow]
      calc
        _ ≤ (7/5:ℝ)^2 := by norm_num
        _ ≤ (7/5:ℝ)^(k+1) := pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith) _
    have h : (147:ℝ)/100*(1/2^(k+1)) ≤ (1-z/2)^(k+1) := by
      rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
      linarith only [p]
    have eq : g (k+1) = g k + (1/2^(k+1))/2 := by
      unfold g
      rw [pow_succ _ (k+1)]
      field_simp
      ring
    rw [eq,pow_succ _ (k+1)]
    linarith only [ih,mul_le_mul_of_nonneg_left h z0]

end P12S
