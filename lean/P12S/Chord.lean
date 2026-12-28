module

public import P12S.Base

@[expose] public section

/-! A pair of inequalities for a count J. Only the integer rank r needs
to be compared with J, and J is either zero or at least one. -/
noncomputable section
namespace P12S

def loss (n r : ℕ) : ℝ := 1-2^r/2^(n+1)

def bend (j : ℕ) : ℝ := (2^j-1-j)/((j:ℝ)*(j-1))

theorem at_least_linear (j : ℕ) : (j:ℝ)+1 ≤ 2^j := by
  induction j with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ]
    push_cast
    linarith [show (0:ℝ) ≤ k by positivity]

theorem bend_nonneg {j : ℕ} (hj : 2 ≤ j) : 0 ≤ bend j := by
  have t : (2:ℝ) ≤ j := by exact_mod_cast hj
  exact div_nonneg (by linarith [at_least_linear j]) (mul_nonneg (by positivity) (by linarith))

theorem bend_step {j : ℕ} (hj : 2 ≤ j) : bend j ≤ bend (j+1) := by
  rcases eq_or_lt_of_le hj with a|a
  · subst j; norm_num [bend]
  have c : (3:ℝ) ≤ j := by exact_mod_cast (show 3 ≤ j from a)
  have z : 0 < (j:ℝ)-1 := by linarith
  have j0 : 0 < (j:ℝ) := by linarith
  unfold bend
  rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right,pow_succ]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have e : 0 ≤ ((j:ℝ)-3)*2^j*j := by
    exact mul_nonneg (mul_nonneg (by linarith) (by positivity)) j0.le
  linarith only [e,sq_nonneg (j:ℝ),j0]

theorem bend_increasing {r j : ℕ} (hr : 2 ≤ r) (hj : r ≤ j) : bend r ≤ bend j := by
  induction j, hj using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact ih.trans (bend_step (hr.trans hk))

theorem bent_power {r k : ℕ} (_hk : 2 ≤ k) (hr : r ≤ k) :
    (2:ℝ)^r - 1 ≤ r + bend k*((r:ℝ)-1)*r := by
  by_cases h : 2 ≤ r
  · have u : (2:ℝ) ≤ r := by exact_mod_cast h
    have p : 0 < (r:ℝ)*(r-1) := mul_pos (by linarith) (by linarith)
    have e := bend_increasing h hr
    unfold bend at e ⊢
    rw [div_le_iff₀ p] at e
    linarith only [e]
  · have z : r=0 ∨ r=1 := by omega
    rcases z with q|q <;> subst r <;> norm_num

theorem line_power {r k : ℕ} (hk : 2 ≤ k) (hr : r ≤ k) :
    ((2:ℝ)^r - 1)*k ≤ ((2:ℝ)^k - 1)*r := by
  have b := bend_nonneg hk
  have r0 : (0:ℝ) ≤ r := by positivity
  have k0 : (2:ℝ) ≤ k := by exact_mod_cast hk
  have c : 0 < (k:ℝ)*(k-1) := mul_pos (by linarith) (by linarith)
  have d : bend k*((k:ℝ)*(k-1)) = (2:ℝ)^k-1-k := div_mul_cancel₀ _ c.ne'
  have j : (r:ℝ) ≤ k := by exact_mod_cast hr
  have e := mul_le_mul_of_nonneg_right (bent_power hk hr) (by positivity : (0:ℝ) ≤ k)
  have a := mul_nonneg (mul_nonneg b (sub_nonneg.mpr j))
    (show 0 ≤ (r:ℝ)*k by positivity)
  linarith only [e,a,congrArg (fun z : ℝ => z*r) d]

theorem loss_nonneg {r n : ℕ} (hr : r ≤ n+1) : 0 ≤ loss n r := by
  unfold loss
  apply sub_nonneg.mpr
  rw [div_le_iff₀ (by positivity),one_mul]
  exact pow_le_pow_right₀ (by norm_num) hr

theorem quadratic_loss {r n : ℕ} {J : ℝ} (hn : 4 ≤ n) (hr : r ≤ n+1)
    (hj : (r:ℝ) ≤ J) (hJ : J=0 ∨ 1 ≤ J) :
    g n - (1/2^(n+1))*J - (bend (n+1)/2^(n+1))*((J-1)*J) ≤ loss n r := by
  have k : 2 ≤ n+1 := by omega
  have b := bend_nonneg k
  have m : ((r:ℝ)-1)*r ≤ (J-1)*J := by
    rcases hJ with h|h
    · have e : (r:ℝ) = 0 := by linarith [show (0:ℝ) ≤ r by positivity]
      rw [e,h]
    · exact mul_le_mul (by linarith) hj (by positivity) (by linarith)
  have e := bent_power k hr
  unfold g loss
  field_simp
  linarith only [hj,e,mul_le_mul_of_nonneg_left m b]

theorem linear_loss {r n : ℕ} {J : ℝ} (hn : 4 ≤ n) (hr : r ≤ n+1)
    (hj : (r:ℝ) ≤ J) : g n - (g n/(n+1:ℝ))*J ≤ loss n r := by
  have e := line_power (by omega : 2 ≤ n+1) hr
  push_cast at e
  have p := mul_le_mul_of_nonneg_left hj (sub_nonneg.mpr (power_big hn).le)
  unfold g loss
  field_simp
  linarith only [e,p]

theorem near_star {r d n : ℕ} {J : ℝ} (hr : r ≤ n+1)
    (hj : (r:ℝ) ≤ d+J) (hp : 0 ≤ J) : 1-(2:ℝ)^d/2^(n+1)-J/2 ≤ loss n r := by
  have p : (2:ℝ)^r ≤ 2^d + 2^n*J := by
    rcases le_total r d with h|h
    · linarith only [pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h,
        mul_nonneg (show (0:ℝ) ≤ 2^n by positivity) hp]
    · have step : ∀ k : ℕ, d ≤ k → k ≤ n+1 →
          (2:ℝ)^k ≤ 2^d + 2^n*((k:ℝ)-d) := by
        intro k hd
        induction k, hd using Nat.le_induction with
        | base => intro; simp
        | succ j _ ih =>
          intro h
          have l := ih (by omega)
          rw [pow_succ]
          push_cast
          linarith only [l,pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : j ≤ n)]
      linarith only [step r h hr,mul_le_mul_of_nonneg_left hj (by positivity : (0:ℝ) ≤ 2^n)]
  unfold loss
  rw [pow_succ]
  field_simp
  linarith only [p]

end P12S
