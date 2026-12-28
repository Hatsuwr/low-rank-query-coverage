module

public import P12F.Conditional
public import P12F.Cuts
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-! A uniform ordered five-set is an injective map from the five labels.
Conditioning on three positions leaves a uniform ordered pair of distinct
vertices outside those positions. -/
namespace P12F
open Vertex Finset

instance : Fintype Vertex := Fintype.ofList verts every

def tuple {α : Type*} (u v w x y : α) : Vertex → α
  | a => u
  | b => v
  | c => w
  | d => x
  | e => y

variable {α : Type*}

def induced (A : α → α → Bool) (z : Vertex → α) : Graph :=
  ⟨A (z a) (z b), A (z a) (z c), A (z a) (z d), A (z a) (z e), A (z b) (z c),
    A (z b) (z d), A (z b) (z e), A (z c) (z d), A (z c) (z e), A (z d) (z e)⟩

theorem induced_edge (A : α → α → Bool) (loop : ∀ i, A i i = false)
    (sym : ∀ i j, A i j = A j i) (z : Vertex → α) :
    edge (induced A z) = fun i j => A (z i) (z j) := by
  funext i j
  cases i <;> cases j <;> first | rfl | exact (loop _).symm | exact sym _ _

theorem row_induced (A : α → α → Bool) (loop : ∀ i, A i i = false)
    (sym : ∀ i j, A i j = A j i) (z : Vertex → α) (u v w x y : Vertex) :
    row (induced A z) u v w x y = contribution A (z u) (z v) (z w) (z x) (z y) := by
  rw [← contribution_row, induced_edge A loop sym]
  rfl

variable [Fintype α] [DecidableEq α]

def samples (α : Type*) [Fintype α] [DecidableEq α] : Finset (Vertex → α) :=
  univ.filter Function.Injective

theorem mem_samples {z : Vertex → α} : z ∈ samples α ↔ Function.Injective z := by
  simp [samples]

theorem samples_pos (hm : 5 ≤ Fintype.card α) : 0 < (samples α).card := by
  have h : Fintype.card Vertex ≤ Fintype.card α := by
    rw [show Fintype.card Vertex = 5 by decide]
    exact hm
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le h
  exact card_pos.mpr ⟨i, mem_samples.mpr i.injective⟩

def roots (z : Vertex → α) := (z a, z b, z c)

def rest (u v w : α) : Finset α := ((univ.erase u).erase v).erase w

theorem rest_size {u v w : α} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    (rest u v w).card = Fintype.card α - 3 := by
  unfold rest
  rw [card_erase_of_mem (by simp [hvw.symm, huw.symm]), card_erase_of_mem (by simp [huv.symm]),
    card_erase_of_mem (mem_univ _), card_univ]
  omega

theorem complete_tuple {u v w x y : α} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hxy : (x,y) ∈ (rest u v w).offDiag) :
    Function.Injective (tuple u v w x y) := by
  simp only [rest, mem_offDiag, mem_erase, mem_univ, and_true] at hxy
  obtain ⟨⟨hxw, hxv, hxu⟩, ⟨hyw, hyv, hyu⟩, hne⟩ := hxy
  intro i j
  cases i <;> cases j <;> simp [tuple, huv, huw, hvw, hxw, hxv, hxu, hyw, hyv, hyu, hne,
    huv.symm, huw.symm, hvw.symm, hxw.symm, hxv.symm, hxu.symm, hyw.symm, hyv.symm, hyu.symm,
    hne.symm]

/-- Exact conditional counting identity for an arbitrary test function. -/
theorem fiber_sum {u v w : α} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (F : (Vertex → α) → ℝ) :
    ∑ z ∈ samples α with roots z = (u,v,w), F z =
    ∑ xy ∈ (rest u v w).offDiag, F (tuple u v w xy.1 xy.2) := by
  refine sum_bij' (fun z _ => (z d,z e)) (fun xy _ => tuple u v w xy.1 xy.2) ?_ ?_ ?_ ?_ ?_
  · intro z hz
    simp only [mem_filter, mem_samples, roots, Prod.mk.injEq] at hz
    obtain ⟨hi, rfl, rfl, rfl⟩ := hz
    simp [mem_offDiag, rest, hi.eq_iff]
  · intro ⟨x,y⟩ hxy
    exact mem_filter.mpr ⟨mem_samples.mpr (complete_tuple huv huw hvw hxy), rfl⟩
  · intro z hz
    simp only [mem_filter, roots, Prod.mk.injEq] at hz
    obtain ⟨_, rfl, rfl, rfl⟩ := hz
    funext i
    cases i <;> rfl
  · intro xy _
    rfl
  · intro z hz
    simp only [mem_filter, roots, Prod.mk.injEq] at hz
    obtain ⟨_, rfl, rfl, rfl⟩ := hz
    congr 1
    funext i
    cases i <;> rfl

theorem canonical_nonneg (hm : 5 ≤ Fintype.card α) (A : α → α → Bool) :
    0 ≤ ∑ z ∈ samples α,
      ((contribution A (z a) (z b) (z c) (z d) (z e) : ℝ) + 6 / (Fintype.card α - (4:ℝ))) := by
  rw [← sum_fiberwise_of_maps_to (g := @roots α) (t := (samples α).image roots)
    (fun i hi => mem_image_of_mem _ hi)]
  apply sum_nonneg
  intro p hp
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
  have hi := mem_samples.mp hz
  have hab : z a ≠ z b := hi.ne (by decide)
  have hac : z a ≠ z c := hi.ne (by decide)
  have hbc : z b ≠ z c := hi.ne (by decide)
  let s := rest (z a) (z b) (z c)
  have hs : s.card = Fintype.card α - 3 := rest_size hab hac hbc
  have hn : 2 ≤ s.card := by omega
  have he : (Fintype.card α : ℝ) - 4 = (s.card : ℝ) - 1 := by
    rw [hs, Nat.cast_sub (by omega : 3 ≤ Fintype.card α)]
    norm_num
    ring
  have hm' : 0 < (s.card : ℝ) - 1 := by
    have h' : (2:ℝ) ≤ s.card := by exact_mod_cast hn
    linarith
  rw [roots, fiber_sum hab hac hbc, sum_add_distrib, sum_const, nsmul_eq_mul, he]
  change 0 ≤ (∑ xy ∈ s.offDiag, (contribution A (z a) (z b) (z c) xy.1 xy.2 : ℝ)) +
    s.offDiag.card * (6 / ((s.card : ℝ) - 1))
  rw [pair_count s hn, mul_assoc, mul_div_cancel₀ _ hm'.ne']
  linarith only [row_lower s A (z a) (z b) (z c)]

/-- Permuting the positions preserves the sum over all ordered samples. -/
theorem reindex_samples (σ : Vertex → Vertex) (hσ : Function.Injective σ)
    (F : (Vertex → α) → ℝ) :
    ∑ z ∈ samples α, F (z ∘ σ) = ∑ z ∈ samples α, F z := by
  let p := Equiv.ofBijective σ ⟨hσ, Finite.injective_iff_surjective.mp hσ⟩
  refine sum_bij' (fun z _ => z ∘ p) (fun z _ => z ∘ p.symm) ?_ ?_ ?_ ?_ ?_
  · intro z hz
    exact mem_samples.mpr ((mem_samples.mp hz).comp p.injective)
  · intro z hz
    exact mem_samples.mpr ((mem_samples.mp hz).comp p.symm.injective)
  · intro z _
    funext i
    simp
  · intro z _
    funext i
    simp
  · intro z _
    rfl

noncomputable def mean (A : α → α → Bool) (F : Graph → ℝ) :=
  (∑ z ∈ samples α, F (induced A z)) / (samples α).card

theorem ordered_row (hm : 5 ≤ Fintype.card α) (A : α → α → Bool)
    (loop : ∀ i, A i i = false) (sym : ∀ i j, A i j = A j i)
    (u v w x y : Vertex) (hp : Function.Injective (tuple u v w x y)) :
    -6 / (Fintype.card α - (4:ℝ)) ≤ mean A (fun G => row G u v w x y) := by
  have hn : 0 < ((samples α).card : ℝ) := by exact_mod_cast samples_pos hm
  have hr := reindex_samples (tuple u v w x y) hp (fun z =>
    (contribution A (z a) (z b) (z c) (z d) (z e) : ℝ))
  unfold mean
  simp only [row_induced A loop sym]
  simp only [Function.comp_apply, tuple] at hr
  rw [hr, le_div_iff₀ hn]
  have hc := canonical_nonneg hm A
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at hc
  rw [neg_div]
  linarith only [hc]

end P12F
