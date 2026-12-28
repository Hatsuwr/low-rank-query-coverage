module

public import P12S.Cost
public import P12S.Star

@[expose] public section

/-! Combination of the two pure-sample bounds and the one-high-vertex
bound. The comparison has slack even at h = x. -/
noncomputable section
namespace P12S

variable {n : ℕ} {h x U T M : ℝ}

/-- Ordered edit mass to the cut. The cross part is counted twice. -/
def edit (U T M : ℝ) := U+T+2*M

def lower (n : ℕ) (h U T M : ℝ) :=
  target n h + (n+2:ℝ)*(1-h)^n*(147/100*M - cost n h U*U/2) -
    (n+2:ℝ)*h^n*T/2

theorem high_ratio (w : Budget n h x U T M) :
    (h/(1-h))^n ≤ 1/10 := by
  have b := low_pos w
  have u : h/(1-h) ≤ 1/10 := by
    rw [div_le_iff₀ b]
    linarith [bound_h w]
  have e : 1 ≤ n := by linarith [w.size]
  simpa using (pow_le_pow_of_le_one (div_nonneg w.h0 b.le)
    (by linarith : h/(1-h) ≤ 1) e).trans (by simpa using u : (h/(1-h))^1 ≤ 1/10)

theorem edit_pos (w : Budget n h x U T M) : 0 ≤ edit U T M := by
  unfold edit
  linarith only [w.U0,w.T0,w.M0]

theorem compare_sides (w : Budget n h x U T M) :
    edit U T M/1000 ≤
      (ratio n h x-cost n h U)*U/2 + (ratio n h x-(h/(1-h))^n)*T/2 +
        (147/100-ratio n h x)*M := by
  have a := ratio_upper w
  have b := high_ratio w
  have c := cost_upper w
  have e := w.U0
  have f := w.T0
  have m := w.M0
  unfold edit
  rcases le_total h x with hx|xh
  · obtain ⟨d,r⟩ := local_gap w hx
    have j : 8/1000 ≤ ratio n h x-cost n h U := by linarith
    have k : 77/100 ≤ ratio n h x-(h/(1-h))^n := by linarith
    linarith only [e,f,m,mul_le_mul_of_nonneg_right j e,
      mul_le_mul_of_nonneg_right k f,mul_le_mul_of_nonneg_right a m]
  · have u : 0 ≤ M-(U+T)/2 := by
      linarith only [factor w,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr xh) (denom w).le]
    linarith only [e,f,u,mul_le_mul_of_nonneg_right a u,
      mul_le_mul_of_nonneg_right c e,mul_le_mul_of_nonneg_right b f]

theorem scale_one (w : Budget n h x U T M) :
    1 ≤ g n*((n+2:ℝ)*(1-h)^n) := by
  have l := low_pos w
  have e := pow_le_pow_of_le_one l.le (by linarith [w.h0] : 1-h ≤ 1) (show n ≤ n+1 by omega)
  have hn : (4:ℝ) ≤ n := by exact_mod_cast w.size
  have lp : 2/3 ≤ (1-h)^n := by linarith only [e,low_power w]
  have m := mul_le_mul (show (6:ℝ) ≤ n+2 by linarith) lp (by norm_num) (by positivity)
  have p := mul_le_mul (g_lower w.size) m (by norm_num) (g_pos w.size).le
  linarith

theorem lower_bound (w : Budget n h x U T M) :
    g n*target n x + edit U T M/1000 ≤ g n*lower n h U T M := by
  have l := low_pos w
  have eq : (n+2:ℝ)*(1-h)^n * ((h/(1-h))^n*T) = (n+2:ℝ)*h^n*T := by
    rw [div_pow]
    field_simp
  have p : 0 ≤ (n+2:ℝ)*(1-h)^n := by positivity
  have e : target n x + (n+2:ℝ)*(1-h)^n*(edit U T M/1000) ≤ lower n h U T M := by
    unfold lower
    linarith only [eq,tangent_cut w,mul_le_mul_of_nonneg_left (compare_sides w) p]
  linarith only [mul_le_mul_of_nonneg_left e (g_pos w.size).le,
    mul_le_mul_of_nonneg_right (scale_one w) (edit_pos w)]

end P12S
