module

public import P12S.Base

@[expose] public section

/-! Bounds uniform in the unbounded sample size. With n ≥ 5 the allowed
density decays fast enough to absorb the quadratic number of pairs. -/
noncomputable section
namespace P12S

variable {n : ℕ} {h x U T M : ℝ}

theorem tangent {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (m : ℕ) :
    b^(m+1)+(m+1:ℝ)*b^m*(c-b) ≤ c^(m+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast
    have e := mul_le_mul_of_nonneg_right ih hc
    have p : 0 ≤ (m+1:ℝ) * b^m * (c-b)^2 := by positivity
    rw [pow_succ b (m+1),pow_succ b m,pow_succ c (m+1)]
    rw [pow_succ b m] at e
    linarith only [e,p]

theorem bernoulli {z : ℝ} (hz : z ≤ 1) (m : ℕ) :
    1-(m:ℝ)*z ≤ (1-z)^m := by
  cases m with
  | zero => simp
  | succ m =>
    have e := tangent (by norm_num : (0:ℝ) ≤ 1) (sub_nonneg.mpr hz) m
    simp only [one_pow] at e
    push_cast
    linarith

theorem compare_power (hn : 5 ≤ n) :
    (n-1:ℝ) ≤ 4/32*2^n ∧ (n:ℝ) ≤ 5/32*2^n ∧
    (n+1:ℝ) ≤ 6/32*2^n ∧ (n+1:ℝ)*n ≤ 30/32*2^n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have b : (5:ℝ) ≤ k := by exact_mod_cast hk
    obtain ⟨u,v,y,z⟩ := ih
    rw [pow_succ]
    push_cast
    refine ⟨by linarith,by linarith,by linarith,?_⟩
    nlinarith

theorem large_size (w : Budget n h x U T M) (hn : 5 ≤ n) :
    U ≤ 1/32 ∧ h ≤ 35/1000 ∧ x ≤ 16/1000 ∧
    (n-1:ℝ)*U ≤ 4/32 ∧ (n+1:ℝ)*n*h ≤ 30*35/1000 ∧
    (n+1:ℝ)*h ≤ 6*35/1000 ∧ (n+1:ℝ)*n*x ≤ 30*16/1000 ∧
    (n:ℝ)*x ≤ 5*16/1000 := by
  have h0 := w.h0
  have x0 := w.x0
  have u0 := w.U0
  have p0 : 0 ≤ 2*x*(1-x) := mul_nonneg (by positivity) (by linarith [w.xhalf])
  have hp : 2*x*(1-x) ≤ 1/32 := by
    have e : (2:ℝ)^5 ≤ 2^n := pow_le_pow_right₀ (by norm_num) hn
    linarith only [w.small,mul_le_mul_of_nonneg_left e p0]
  have E := w.pure
  unfold t at E
  have hu : U ≤ 2*x*(1-x) := by
    nlinarith only [E,mul_nonneg h0 (show 0 ≤ 94/100-h by linarith [bound_h w])]
  have hh : h ≤ 35/1000 := by
    by_contra! hz
    nlinarith only [hp,E,u0,mul_nonneg (sub_nonneg.mpr hz.le)
      (show 0 ≤ 94/100-35/1000-h by linarith [bound_h w])]
  have hx : x ≤ 16/1000 := by
    by_contra! hz
    nlinarith only [hp,mul_nonneg (sub_nonneg.mpr hz.le)
      (show 0 ≤ 1-16/1000-x by linarith [w.xhalf])]
  have p2 : 0 ≤ (2:ℝ)^n := by positivity
  have su : U*2^n ≤ 1 := (mul_le_mul_of_nonneg_right hu p2).trans w.small
  have sh : h*2^n ≤ 32*35/1000 := by
    have e : 905/1000*h ≤ 2*x*(1-x) := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right e p2,w.small]
  have sx : x*2^n ≤ 32*16/1000 := by
    have e : 1968/1000*x ≤ 2*x*(1-x) := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right e p2,w.small]
  obtain ⟨a₁,a₂,a₃,a₄⟩ := compare_power hn
  exact ⟨hu.trans hp,hh,hx,by linarith only [mul_le_mul_of_nonneg_right a₁ u0,su],
    by linarith only [mul_le_mul_of_nonneg_right a₄ h0,sh],
    by linarith only [mul_le_mul_of_nonneg_right a₃ h0,sh],
    by linarith only [mul_le_mul_of_nonneg_right a₄ x0,sx],
    by linarith only [mul_le_mul_of_nonneg_right a₂ x0,sx]⟩

theorem g_later (hn : 5 ≤ n) : 63/64 ≤ g n := by
  have z : (2:ℝ)^6 ≤ 2^(n+1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have u := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2^6) z
  unfold g
  linarith

theorem a_later (hn : 5 ≤ n) : a n ≤ 6/63 := by
  unfold a
  rw [div_le_iff₀ (sub_pos.mpr (power_big (by omega : 4 ≤ n)))]
  have u := (compare_power hn).2.2.1
  have z : (2:ℝ)^5 ≤ 2^n := pow_le_pow_right₀ (by norm_num) hn
  rw [pow_succ]
  linarith

end P12S
