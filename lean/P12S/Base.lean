module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Small-density comparison for the real rank-two game.
The sample has s = n + 2 vertices, n ≥ 4. Work with independent draws.
All densities here are masses of ordered pairs. The high-degree side
uses the threshold 47/100, fixed throughout. -/

noncomputable section
namespace P12S

def t : ℝ := 47/100
def g (n : ℕ) : ℝ := 1 - 1/2^(n+1)
def a (n : ℕ) : ℝ := (n+1:ℝ) / (2^(n+1)-1)
def target (n : ℕ) (x : ℝ) := x^(n+2)+(1-x)^(n+2)
def ratio (n : ℕ) (h x : ℝ) :=
  ((1-x)^(n+1)-x^(n+1))/((1-h-x)*(1-h)^n)
def eta (n : ℕ) (h U : ℝ) :=
  a n+(1-a n)*(t/(1-h)+U/((1-h)*t)+(n-1:ℝ)*U/(2*(1-h)^2))
def cost (n : ℕ) (h U : ℝ) :=
  eta n h U+(n+1:ℝ)*n*h/(2*g n*(1-h))

/-- Inputs to the scalar comparison. Here x is the small part of the
complete cut at the given density, h the mass above threshold, U and T
the two internal edge masses and M the missing mass from high to low. -/
structure Budget (n : ℕ) (h x U T M : ℝ) : Prop where
  size : 4 ≤ n
  h0 : 0 ≤ h
  x0 : 0 ≤ x
  xhalf : x ≤ 1/2
  U0 : 0 ≤ U
  T0 : 0 ≤ T
  M0 : 0 ≤ M
  small : 2*x*(1-x)*2^n ≤ 1
  degree : h*t ≤ 2*x*(1-x)
  pure : U + 2*h*t - h^2 ≤ 2*x*(1-x)
  split : 2*x*(1-x) = 2*h*(1-h)+U+T-2*M

variable {n : ℕ} {h x U T M : ℝ}

theorem p16 (w : Budget n h x U T M) : 2*x*(1-x) ≤ 1/16 := by
  have e : (2:ℝ)^4 ≤ 2^n := pow_le_pow_right₀ (by norm_num) w.size
  have hp : 0 ≤ 2*x*(1-x) := mul_nonneg (by linarith [w.x0]) (by linarith [w.xhalf])
  nlinarith only [w.small,mul_le_mul_of_nonneg_left e hp]

theorem bound_x (w : Budget n h x U T M) : x ≤ 323/10000 := by
  by_contra! hz
  nlinarith only [p16 w,mul_nonneg (sub_nonneg.mpr hz.le)
    (show 0 ≤ 1-323/10000-x by linarith [w.xhalf])]

theorem bound_h (w : Budget n h x U T M) : h ≤ 73/1000 := by
  have E := w.degree
  have D := w.pure
  unfold t at E D
  have hp := p16 w
  by_contra! hz
  nlinarith only [hp,D,w.U0,mul_nonneg (sub_nonneg.mpr hz.le)
    (show 0 ≤ 2*(47/100)-73/1000-h by linarith)]

theorem denom (w : Budget n h x U T M) : 0 < 1-h-x := by
  linarith [bound_h w, w.xhalf]

theorem low_pos (w : Budget n h x U T M) : 0 < 1-h := by
  linarith [bound_h w]

theorem g_lower (hn : 4 ≤ n) : 31/32 ≤ g n := by
  have z : (2:ℝ)^5 ≤ 2^(n+1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have u := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2^5) z
  unfold g
  linarith

theorem g_pos (hn : 4 ≤ n) : 0 < g n := by linarith [g_lower hn]

theorem power_big (hn : 4 ≤ n) : 1 < (2:ℝ)^(n+1) := by
  have z : (2:ℝ)^5 ≤ 2^(n+1) := pow_le_pow_right₀ (by norm_num) (by omega)
  linarith

theorem a_positive (hn : 4 ≤ n) : 0 ≤ a n := by
  unfold a
  exact div_nonneg (by positivity) (sub_nonneg.mpr (power_big hn).le)

theorem factor (w : Budget n h x U T M) :
    (x-h)*(1-h-x) = (U+T)/2-M := by
  linarith only [w.split]

end P12S
