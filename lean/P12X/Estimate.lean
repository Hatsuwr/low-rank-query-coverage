module

public import P12X.Finite
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! The finite inequality with the original probabilities, together with the
numerical tail comparison. Here the order is specialized to N=m+2. -/
namespace P12X.Dense

noncomputable def U (m a s : ℕ) : ℝ :=
  let b := m - 1 - a
  ((1 - 1 / (2:ℝ)^(s-1)) * ((a+1).choose s + ((b+1).choose s : ℝ)) +
    (b.choose (s-1) : ℝ)/2) / (m+2).choose s

theorem den_pos {m s : ℕ} (h : s ≤ m+2) :
    0 < (den Nat.choose m s : ℝ) := by
  have := Nat.choose_pos h
  unfold den
  positivity

theorem U_fraction {m a s : ℕ} (hs : 1 ≤ s) (h : s ≤ m+2) :
    U m a s = (num Nat.choose m a s : ℝ) / den Nat.choose m s := by
  have pp : 0 < (((m+2).choose s) : ℝ) := by exact_mod_cast Nat.choose_pos h
  have h2 : 2 ≤ 2^s := by
    simpa using (Nat.pow_le_pow_right (n := 2) (by decide) hs)
  have he : (2:ℝ)^s = 2^(s-1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel hs]
  unfold U num den
  push_cast [Nat.cast_sub h2]
  rw [he]
  field_simp

theorem finite_estimate {m a : ℕ} (hm : 6 ≤ m) (hM : m ≤ 128)
    (hlo : m-1 ≤ 4*a) (hhi : 2*a ≤ m-2) :
    ((m+2).choose 2 : ℝ) * (U m a 4 + U m a ((m+3)/2)) ≤
        (((a+1).choose 2 : ℝ) + (m-1-a).choose 2) / 2 := by
  have h := finite_check hm hM hlo hhi
  unfold comparison at h
  let t := (m+3)/2
  have cross : (2:ℝ) * (m+2).choose 2 *
        ((num Nat.choose m a 4 : ℝ) * den Nat.choose m t +
         (num Nat.choose m a t : ℝ) * den Nat.choose m 4) ≤
        (((a+1).choose 2 : ℝ) + (m-1-a).choose 2) *
          den Nat.choose m 4 * den Nat.choose m t := by exact_mod_cast h
  have ha : 4 ≤ m+2 := by omega
  have hb : t ≤ m+2 := by omega
  have h4 := den_pos ha
  have ht := den_pos hb
  rw [U_fraction (by decide) ha, U_fraction (by omega) hb]
  field_simp
  linarith only [cross]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
theorem tail_estimate {w : ℝ} (hw : 128 ≤ w) :
    (287/320 + 27/(8*w))/(1-2/w) * (1+(15/16)^62) < (1:ℝ) := by
  have wp : 0 < w := by linarith
  have dp : 0 < 1-2/w := by field_simp; linarith
  rw [div_mul_eq_mul_div, div_lt_iff₀ dp]
  field_simp
  linarith

#print axioms U_fraction
#print axioms finite_estimate
#print axioms tail_estimate
end P12X.Dense
