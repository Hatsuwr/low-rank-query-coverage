module

public import P12F.Coupling

@[expose] public section

/-! One edge has the global density. For two disjoint pairs the product
estimate loses at most 4p/m by excluding collisions with the first pair. -/
namespace P12F
open Vertex Finset
variable {α : Type*}

noncomputable def bit (A : α → α → Bool) (p : α × α) : ℝ := (A p.1 p.2).toNat

theorem bit_nonneg (A : α → α → Bool) (p : α × α) : 0 ≤ bit A p := by
  unfold bit
  positivity

theorem bit_unit (A : α → α → Bool) (p : α × α) : bit A p ≤ 1 := by
  unfold bit
  cases A p.1 p.2 <;> simp

variable [Fintype α]
noncomputable def density (A : α → α → Bool) :=
  (∑ p ∈ pairs α, bit A p) / (pairs α).card

theorem density_eq (hm : 5 ≤ Fintype.card α) (A : α → α → Bool) :
    ∑ p ∈ pairs α, bit A p = density A * (pairs α).card :=
  (div_mul_cancel₀ _ (pairs_pos hm).ne').symm

theorem density_nonneg (A : α → α → Bool) : 0 ≤ density A :=
  div_nonneg (sum_nonneg (fun p _ => bit_nonneg A p)) (by positivity)

theorem density_le (hm : 5 ≤ Fintype.card α) (A : α → α → Bool) : density A ≤ 1 := by
  rw [density, div_le_iff₀ (pairs_pos hm)]
  simpa using sum_le_card_nsmul (pairs α) (bit A) 1 (fun p _ => bit_unit A p)

variable [DecidableEq α]

theorem swapped_cd (A : α → α → Bool) (z : Vertex → α) (hz : z ∈ samples α)
    (p : α × α) (hp : p ∈ pairs α) :
    bit A (replacePair z p c, replacePair z p d) = bit A p := by
  have h := (mem_samples.mp hz).ne (show c ≠ d by decide)
  simp only [replacePair, Function.comp_apply, send_first h (mem_pairs.mp hp), send_second,
    Prod.mk.eta]

theorem edge_sum (hm : 5 ≤ Fintype.card α) (A : α → α → Bool) :
    ∑ z ∈ samples α, bit A (z c, z d) = (samples α).card * density A := by
  have ht := swap_sum (fun z => bit A (z c,z d))
  have hsum : ∑ z ∈ samples α, ∑ p ∈ pairs α, bit A (replacePair z p c, replacePair z p d) =
      ∑ _z ∈ samples α, ∑ p ∈ pairs α, bit A p := by
    exact sum_congr rfl (fun z hz => sum_congr rfl (fun p hp => swapped_cd A z hz p hp))
  rw [hsum, density_eq hm] at ht
  simp only [sum_const, nsmul_eq_mul, ← mul_sum] at ht
  apply mul_left_cancel₀ (pairs_pos hm).ne'
  rw [← ht]
  ring

theorem sum_ab (hm : 5 ≤ Fintype.card α) (A : α → α → Bool) :
    ∑ z ∈ samples α, bit A (z a, z b) = (samples α).card * density A := by
  have hp : Function.Injective (tuple c d a b e) := by decide
  exact (reindex_samples _ hp (fun z => bit A (z c,z d))).trans (edge_sum hm A)

theorem safe_sum (hm : 5 ≤ Fintype.card α) (A : α → α → Bool) {x y : α} (h : x ≠ y) :
    (density A - 4 / Fintype.card α) * (pairs α).card ≤ ∑ p ∈ safe x y, bit A p := by
  have hs := sum_sdiff (f := bit A) (safe_subset x y)
  rw [density_eq hm A] at hs
  have hb : ∑ p ∈ pairs α \ safe x y, bit A p ≤ ((pairs α \ safe x y).card : ℝ) := by
    simpa using sum_le_card_nsmul (pairs α \ safe x y) (bit A) 1 (fun p _ => bit_unit A p)
  linarith only [hs, hb, lost_card hm h]

theorem fixed_ab (z : Vertex → α) (hz : z ∈ samples α)
    (p : α × α) (hp : p ∈ safe (z a) (z b)) :
    replacePair z p a = z a ∧ replacePair z p b = z b := by
  have hi := mem_samples.mp hz
  simp only [safe, mem_offDiag, mem_erase, mem_univ, and_true] at hp
  obtain ⟨⟨hxb, hxa⟩, ⟨hyb, hya⟩, _⟩ := hp
  exact ⟨send_fixes (hi.ne (show a ≠ c by decide)) (hi.ne (show a ≠ d by decide)) hxa.symm hya.symm,
    send_fixes (hi.ne (show b ≠ c by decide)) (hi.ne (show b ≠ d by decide)) hxb.symm hyb.symm⟩

noncomputable def both (A : α → α → Bool) (z : Vertex → α) :=
  bit A (z a,z b) * bit A (z c,z d)

theorem switched_product (hm : 5 ≤ Fintype.card α) (A : α → α → Bool)
    (z : Vertex → α) (hz : z ∈ samples α) :
    bit A (z a,z b) * ((density A - 4 / Fintype.card α) * (pairs α).card) ≤
    ∑ p ∈ pairs α, both A (replacePair z p) := by
  calc
    _ ≤ bit A (z a,z b) * ∑ p ∈ safe (z a) (z b), bit A p :=
      mul_le_mul_of_nonneg_left
        (safe_sum hm A ((mem_samples.mp hz).ne (show a ≠ b by decide))) (bit_nonneg _ _)
    _ = ∑ p ∈ safe (z a) (z b), both A (replacePair z p) := by
      rw [mul_sum]
      refine sum_congr rfl ?_
      intro p hp
      obtain ⟨ha,hb⟩ := fixed_ab z hz p hp
      rw [both, ha, hb, swapped_cd A z hz p (safe_subset _ _ hp)]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (safe_subset _ _) (fun p _ _ =>
      mul_nonneg (bit_nonneg _ _) (bit_nonneg _ _))

theorem disjoint_sum (hm : 5 ≤ Fintype.card α) (A : α → α → Bool) :
    (samples α).card * (density A * (density A - 4 / Fintype.card α)) ≤
    ∑ z ∈ samples α, both A z := by
  have he := sum_le_sum (s := samples α) (fun z hz => switched_product hm A z hz)
  rw [swap_sum (both A), ← sum_mul, sum_ab hm A] at he
  simp only [sum_const, nsmul_eq_mul, ← mul_sum] at he
  apply le_of_mul_le_mul_left _ (pairs_pos hm)
  linarith only [he]

end P12F
