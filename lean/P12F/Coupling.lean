module

public import P12F.Correction
public import Mathlib.Logic.Equiv.Basic

@[expose] public section

/-! Couple the sampled pair in positions c,d with an independent uniform
ordered pair. Two swaps suffice, even when the pairs intersect. -/
namespace P12F
open Vertex Finset
variable {α : Type*} [DecidableEq α]

def sendPair (x y u v : α) : Equiv.Perm α :=
  (Equiv.swap x u).trans (Equiv.swap (Equiv.swap x u y) v)

theorem send_first {x y u v : α} (h : x ≠ y) (k : u ≠ v) :
    sendPair x y u v x = u := by
  have hn := (Equiv.swap x u).injective.ne h
  rw [Equiv.swap_apply_left] at hn
  unfold sendPair
  rw [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hn k]

theorem send_second (x y u v : α) : sendPair x y u v y = v := by
  unfold sendPair
  rw [Equiv.trans_apply, Equiv.swap_apply_left]

theorem send_fixes {x y u v t : α} (hx : t ≠ x) (hy : t ≠ y)
    (hu : t ≠ u) (hv : t ≠ v) : sendPair x y u v t = t := by
  have hn := (Equiv.swap x u).injective.ne hy
  rw [Equiv.swap_apply_of_ne_of_ne hx hu] at hn
  unfold sendPair
  rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hx hu, Equiv.swap_apply_of_ne_of_ne hn hv]

variable [Fintype α]
def pairs (α : Type*) [Fintype α] := (univ : Finset α).offDiag

omit [DecidableEq α] in
theorem mem_pairs {p : α × α} : p ∈ pairs α ↔ p.1 ≠ p.2 := by
  simp [pairs, mem_offDiag]

def replacePair (z : Vertex → α) (p : α × α) :=
  sendPair (z c) (z d) p.1 p.2 ∘ z

theorem swap_sum (F : (Vertex → α) → ℝ) :
    ∑ z ∈ samples α, ∑ p ∈ pairs α, F (replacePair z p) =
      ∑ z ∈ samples α, ∑ _p ∈ pairs α, F z := by
  let back (z : Vertex → α) (p : α × α) := (sendPair p.1 p.2 (z c) (z d)).symm ∘ z
  rw [← sum_product', ← sum_product']
  refine sum_bij' (fun t _ => (replacePair t.1 t.2, (t.1 c,t.1 d)))
    (fun t _ => (back t.1 t.2, (t.1 c,t.1 d))) ?_ ?_ ?_ ?_ ?_
  · intro ⟨z,p⟩ h
    obtain ⟨hz,_⟩ := mem_product.mp h
    have hi := mem_samples.mp hz
    exact mem_product.mpr ⟨mem_samples.mpr ((sendPair _ _ _ _).injective.comp hi),
      mem_pairs.mpr (hi.ne (show c ≠ d by decide))⟩
  · intro ⟨z,p⟩ h
    obtain ⟨hz,_⟩ := mem_product.mp h
    have hi := mem_samples.mp hz
    exact mem_product.mpr ⟨mem_samples.mpr ((sendPair _ _ _ _).symm.injective.comp hi),
      mem_pairs.mpr (hi.ne (show c ≠ d by decide))⟩
  · intro ⟨z,p⟩ h
    obtain ⟨hz,hp⟩ := mem_product.mp h
    have hi := (mem_samples.mp hz).ne (show c ≠ d by decide)
    have hd := mem_pairs.mp hp
    simp only [replacePair, back, Function.comp_apply, send_first hi hd, send_second,
      Prod.mk.injEq, Prod.mk.eta, and_true]
    funext i
    simp
  · intro ⟨z,p⟩ h
    obtain ⟨hz,hp⟩ := mem_product.mp h
    have hi := (mem_samples.mp hz).ne (show c ≠ d by decide)
    have hd := mem_pairs.mp hp
    have hc : back z p c = p.1 := by
      exact (Equiv.symm_apply_eq _).mpr (send_first hd hi).symm
    have he : back z p d = p.2 := by
      exact (Equiv.symm_apply_eq _).mpr (send_second _ _ _ _).symm
    change (sendPair (back z p c) (back z p d) (z c) (z d) ∘ back z p,
      (back z p c,back z p d)) = (z,p)
    rw [hc, he]
    congr 1
    funext i
    simp [back]
  · intro _ _
    rfl

omit [DecidableEq α] in
theorem pairs_card (hm : 5 ≤ Fintype.card α) :
    ((pairs α).card : ℝ) = Fintype.card α * (Fintype.card α - (1:ℝ)) := by
  simpa [pairs] using pair_count (univ : Finset α) (by rw [card_univ]; omega)

omit [DecidableEq α] in
theorem pairs_pos (hm : 5 ≤ Fintype.card α) : 0 < ((pairs α).card : ℝ) := by
  have hm' : (5:ℝ) ≤ Fintype.card α := by exact_mod_cast hm
  rw [pairs_card hm]
  exact mul_pos (by linarith) (by linarith)

/-- Keep targets avoiding the first two vertices. -/
def safe (x y : α) := ((univ.erase x).erase y).offDiag

theorem safe_subset (x y : α) : safe x y ⊆ pairs α :=
  offDiag_mono (subset_univ _)

theorem lost_card (hm : 5 ≤ Fintype.card α) {x y : α} (h : x ≠ y) :
    ((pairs α \ safe x y).card : ℝ) ≤ 4 / (Fintype.card α : ℝ) * (pairs α).card := by
  have hm' : (5:ℝ) ≤ Fintype.card α := by exact_mod_cast hm
  have hn : 0 < (Fintype.card α : ℝ) := by linarith
  let s := (univ.erase x).erase y
  have hs : s.card = Fintype.card α - 2 := by
    unfold s
    rw [card_erase_of_mem (by simp [h.symm]), card_erase_of_mem (mem_univ _), card_univ]
    omega
  have he : (safe x y).card = s.offDiag.card := rfl
  rw [card_sdiff_of_subset (safe_subset x y),
    Nat.cast_sub (card_le_card (safe_subset x y)), he, pair_count s (by omega),
    hs, Nat.cast_sub (by omega : 2 ≤ Fintype.card α), pairs_card hm, ← mul_assoc,
    div_mul_cancel₀ _ hn.ne']
  norm_num
  linarith

end P12F
