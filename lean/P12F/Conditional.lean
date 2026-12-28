module

public import P12F.Local
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Sampling an ordered pair without replacement. Each root has up to
three bounded functions on the remaining population. -/
namespace P12F
open Finset
variable {α : Type*}

theorem pair_identity (s : Finset α) (f : α → ℝ) :
    ∑ xy ∈ s.offDiag, f xy.1 * f xy.2 = (∑ x ∈ s, f x)^2 - ∑ x ∈ s, (f x)^2 := by
  classical
  have hh := sum_union (f := fun xy : α × α => f xy.1 * f xy.2) (disjoint_diag_offDiag s)
  rw [diag_union_offDiag, sum_diag, sum_product] at hh
  simp only [sq, sum_mul_sum]
  linarith only [hh]

theorem pair_lower (s : Finset α) (f : α → ℝ) (hf : ∀ x ∈ s, (f x)^2 ≤ 1) :
    -(s.card : ℝ) ≤ ∑ xy ∈ s.offDiag, f xy.1 * f xy.2 := by
  have hb : ∑ x ∈ s, (f x)^2 ≤ (s.card : ℝ) := by
    simpa using (sum_le_sum (s := s) (g := fun _ => (1:ℝ)) hf)
  rw [pair_identity]
  linarith only [hb, sq_nonneg (∑ x ∈ s, f x)]

theorem pair_count (s : Finset α) (hn : 2 ≤ s.card) :
    (s.offDiag.card : ℝ) = s.card * ((s.card : ℝ) - 1) := by
  have hle : s.card ≤ s.card * s.card := Nat.le_mul_of_pos_right _ (by omega)
  rw [offDiag_card, Nat.cast_sub hle, Nat.cast_mul]
  ring

theorem pair_mean (s : Finset α) (hn : 2 ≤ s.card) (f : α → ℝ)
    (hf : ∀ x ∈ s, (f x)^2 ≤ 1) :
    -1 / ((s.card : ℝ) - 1) ≤ (∑ xy ∈ s.offDiag, f xy.1 * f xy.2) / s.offDiag.card := by
  have hn' : (2 : ℝ) ≤ s.card := by exact_mod_cast hn
  have hd : 0 < (s.card : ℝ) - 1 := by linarith
  have hs : 0 < (s.card : ℝ) := by linarith
  rw [pair_count s hn]
  field_simp
  linarith only [pair_lower s f hf]

/-- The same integer expression as a local row, on any ground set. -/
def contribution (A : α → α → Bool) (u v w x y : α) : ℤ :=
  if A u w || A v w then 0
  else
    let f (z : α) := ((A u z).toNat : ℤ) - (A v z).toNat
    let H (z : α) := h (A u z) (A v z) (A w z)
    let K (z : α) := k (A u z) (A v z) (A w z)
    if A u v then 3*f x*f y + H x*H y + 2*K x*K y else 6*f x*f y

theorem contribution_row (G : Graph) (u v w x y : Vertex) :
    contribution (edge G) u v w x y = row G u v w x y := rfl

theorem row_lower (s : Finset α) (A : α → α → Bool) (u v w : α) :
    -6 * (s.card : ℝ) ≤ ∑ xy ∈ s.offDiag, (contribution A u v w xy.1 xy.2 : ℝ) := by
  let f := fun z => ((A u z).toNat : ℤ) - (A v z).toNat
  let H := fun z => h (A u z) (A v z) (A w z)
  let K := fun z => k (A u z) (A v z) (A w z)
  have hf := pair_lower s (fun z => (f z : ℝ)) (by
    intro z _
    dsimp [f]
    cases A u z <;> cases A v z <;> norm_num)
  have hh := pair_lower s (fun z => (H z : ℝ)) (by
    intro z _
    dsimp [H]
    cases A u z <;> cases A v z <;> cases A w z <;> norm_num [h])
  have hk := pair_lower s (fun z => (K z : ℝ)) (by
    intro z _
    dsimp [K]
    cases A u z <;> cases A v z <;> cases A w z <;> norm_num [k])
  change -6 * (s.card : ℝ) ≤ ∑ xy ∈ s.offDiag,
    ((if A u w || A v w then 0 else if A u v then
      3*f xy.1*f xy.2 + H xy.1*H xy.2 + 2*K xy.1*K xy.2 else 6*f xy.1*f xy.2 : ℤ) : ℝ)
  by_cases hz : (A u w || A v w) = true
  · simp only [hz, ite_true, Int.cast_zero, sum_const_zero]
    linarith only [Nat.cast_nonneg (α := ℝ) s.card]
  simp only [ite_eq_right hz]
  by_cases ht : A u v = true
  · simp only [ite_eq_left ht, Int.cast_add, Int.cast_mul, Int.cast_ofNat, mul_assoc, sum_add_distrib,
      ← mul_sum]
    linarith only [hf, hh, hk]
  · simp only [ite_eq_right ht, Int.cast_mul, Int.cast_ofNat, mul_assoc, ← mul_sum]
    linarith only [hf]

theorem row_mean (s : Finset α) (hn : 2 ≤ s.card) (A : α → α → Bool) (u v w : α) :
    -6 / ((s.card : ℝ) - 1) ≤
    (∑ xy ∈ s.offDiag, (contribution A u v w xy.1 xy.2 : ℝ)) / s.offDiag.card := by
  have hn' : (2 : ℝ) ≤ s.card := by exact_mod_cast hn
  have hd : 0 < (s.card : ℝ) - 1 := by linarith
  have hs : 0 < (s.card : ℝ) := by linarith
  rw [pair_count s hn]
  field_simp
  linarith only [row_lower s A u v w]

end P12F
