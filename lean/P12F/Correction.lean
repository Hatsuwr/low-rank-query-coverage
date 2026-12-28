module

public import P12F.Sampling

@[expose] public section

/-! Expected correction and expected loss for the actual uniform ordered
sample. The graph is fixed, and the only randomness is the labeling. -/
namespace P12F
open Vertex Finset
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem mean_add (A : α → α → Bool) (F G : Graph → ℝ) :
    mean A (fun z => F z + G z) = mean A F + mean A G := by
  simp only [mean, sum_add_distrib, add_div]

theorem mean_sub (A : α → α → Bool) (F G : Graph → ℝ) :
    mean A (fun z => F z - G z) = mean A F - mean A G := by
  simp only [mean, sum_sub_distrib, sub_div]

theorem mean_scale (A : α → α → Bool) (r : ℝ) (F : Graph → ℝ) :
    mean A (fun z => r * F z) = r * mean A F := by
  simp only [mean, ← mul_sum, mul_div_assoc]

theorem mean_const (hm : 5 ≤ Fintype.card α) (A : α → α → Bool) (r : ℝ) :
    mean A (fun _ => r) = r := by
  have hn : 0 < ((samples α).card : ℝ) := by exact_mod_cast samples_pos hm
  simp [mean, nsmul_eq_mul, mul_div_cancel_left₀ _ hn.ne']

theorem mean_mono (A : α → α → Bool) (F G : Graph → ℝ) (hfg : ∀ z, F z ≤ G z) :
    mean A F ≤ mean A G :=
  div_le_div_of_nonneg_right (sum_le_sum (fun z _ => hfg (induced A z))) (by positivity)

set_option maxHeartbeats 1200000 in
/-- Each of the thirty terms in the definition of R counts four orders.
The theorem has no separate exchangeability or moment hypothesis. -/
theorem correction (hm : 5 ≤ Fintype.card α) (A : α → α → Bool)
    (loop : ∀ i, A i i = false) (sym : ∀ i j, A i j = A j i) :
    -720 / (Fintype.card α - (4:ℝ)) ≤ mean A (fun G => R G) := by
  simp only [R, Int.cast_mul, Int.cast_ofNat, Int.cast_add, mean_add, mean_scale]
  have t0 := ordered_row hm A loop sym a b c d e (by decide)
  have t1 := ordered_row hm A loop sym a b d c e (by decide)
  have t2 := ordered_row hm A loop sym a b e c d (by decide)
  have t3 := ordered_row hm A loop sym a c b d e (by decide)
  have t4 := ordered_row hm A loop sym a c d b e (by decide)
  have t5 := ordered_row hm A loop sym a c e b d (by decide)
  have t6 := ordered_row hm A loop sym a d b c e (by decide)
  have t7 := ordered_row hm A loop sym a d c b e (by decide)
  have t8 := ordered_row hm A loop sym a d e b c (by decide)
  have t9 := ordered_row hm A loop sym a e b c d (by decide)
  have t10 := ordered_row hm A loop sym a e c b d (by decide)
  have t11 := ordered_row hm A loop sym a e d b c (by decide)
  have t12 := ordered_row hm A loop sym b c a d e (by decide)
  have t13 := ordered_row hm A loop sym b c d a e (by decide)
  have t14 := ordered_row hm A loop sym b c e a d (by decide)
  have t15 := ordered_row hm A loop sym b d a c e (by decide)
  have t16 := ordered_row hm A loop sym b d c a e (by decide)
  have t17 := ordered_row hm A loop sym b d e a c (by decide)
  have t18 := ordered_row hm A loop sym b e a c d (by decide)
  have t19 := ordered_row hm A loop sym b e c a d (by decide)
  have t20 := ordered_row hm A loop sym b e d a c (by decide)
  have t21 := ordered_row hm A loop sym c d a b e (by decide)
  have t22 := ordered_row hm A loop sym c d b a e (by decide)
  have t23 := ordered_row hm A loop sym c d e a b (by decide)
  have t24 := ordered_row hm A loop sym c e a b d (by decide)
  have t25 := ordered_row hm A loop sym c e b a d (by decide)
  have t26 := ordered_row hm A loop sym c e d a b (by decide)
  have t27 := ordered_row hm A loop sym d e a b c (by decide)
  have t28 := ordered_row hm A loop sym d e b a c (by decide)
  have t29 := ordered_row hm A loop sym d e c a b (by decide)
  rw [show -720 / (Fintype.card α - (4:ℝ)) =
    120 * (-6 / (Fintype.card α - (4:ℝ))) by ring]
  linarith only [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11,
    t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24,
    t25, t26, t27, t28, t29]

theorem mean_five (hm : 5 ≤ Fintype.card α) (A : α → α → Bool)
    (loop : ∀ i, A i i = false) (sym : ∀ i j, A i j = A j i) :
    180 - 45 * mean A (fun G => j G) + 15 * mean A (fun G => P G) -
      720 / (Fintype.card α - (4:ℝ)) + mean A (fun G => pen G) ≤ 192 * mean A loss := by
  have h := mean_mono A _ _ five_loss
  simp only [baseTerm, mean_add, mean_scale, mean_sub, mean_const hm] at h
  have hR := correction hm A loop sym
  rw [neg_div] at hR
  linarith only [h, hR]

end P12F
