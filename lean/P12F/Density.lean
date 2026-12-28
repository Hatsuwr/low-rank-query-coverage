module

public import P12F.Moments

@[expose] public section

/-! Finite lower bound for the five-vertex test. Here p is the exact
ordered edge density of the underlying graph. All expectations refer to
a uniform injection of the five labels into that graph. -/
namespace P12F
open Vertex Finset
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem mean_edge (hm : 5 ≤ Fintype.card α) (A : α → α → Bool)
    (loop : ∀ i, A i i = false) (sym : ∀ i j, A i j = A j i)
    (u v w x y : Vertex) (hp : Function.Injective (tuple u v w x y)) :
    mean A (fun G => adj G u v) = density A := by
  have h := reindex_samples _ hp (fun z => bit A (z a,z b))
  simp only [Function.comp_apply, tuple, sum_ab hm A] at h
  have hn : 0 < ((samples α).card : ℝ) := by exact_mod_cast samples_pos hm
  rw [mean, div_eq_iff hn.ne', mul_comm]
  simp only [adj, induced_edge A loop sym, Int.cast_natCast]
  exact h

theorem mean_pair (hm : 5 ≤ Fintype.card α) (A : α → α → Bool)
    (loop : ∀ i, A i i = false) (sym : ∀ i j, A i j = A j i)
    (u v w x y : Vertex) (hp : Function.Injective (tuple u v w x y)) :
    density A * (density A - 4 / Fintype.card α) ≤
    mean A (fun G => (adj G u v : ℝ) * adj G w x) := by
  have hn : 0 < ((samples α).card : ℝ) := by exact_mod_cast samples_pos hm
  rw [mean, le_div_iff₀ hn, mul_comm]
  simp only [adj, induced_edge A loop sym, Int.cast_natCast]
  exact (disjoint_sum hm A).trans_eq (reindex_samples _ hp (both A)).symm

theorem mean_j (hm : 5 ≤ Fintype.card α) (A : α → α → Bool)
    (loop : ∀ i, A i i = false) (sym : ∀ i j, A i j = A j i) :
    mean A (fun G => j G) = 10 * density A := by
  simp only [j, Int.cast_add, mean_add]
  have t0 := mean_edge hm A loop sym a b c d e (by decide)
  have t1 := mean_edge hm A loop sym a c b d e (by decide)
  have t2 := mean_edge hm A loop sym a d b c e (by decide)
  have t3 := mean_edge hm A loop sym a e b c d (by decide)
  have t4 := mean_edge hm A loop sym b c a d e (by decide)
  have t5 := mean_edge hm A loop sym b d a c e (by decide)
  have t6 := mean_edge hm A loop sym b e a c d (by decide)
  have t7 := mean_edge hm A loop sym c d a b e (by decide)
  have t8 := mean_edge hm A loop sym c e a b d (by decide)
  have t9 := mean_edge hm A loop sym d e a b c (by decide)
  linarith only [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9]

theorem mean_P (hm : 5 ≤ Fintype.card α) (A : α → α → Bool)
    (loop : ∀ i, A i i = false) (sym : ∀ i j, A i j = A j i) :
    15 * (density A * (density A - 4 / Fintype.card α)) ≤ mean A (fun G => P G) := by
  simp only [P, Int.cast_add, Int.cast_mul, mean_add]
  have t0 := mean_pair hm A loop sym a b c d e (by decide)
  have t1 := mean_pair hm A loop sym a b c e d (by decide)
  have t2 := mean_pair hm A loop sym a b d e c (by decide)
  have t3 := mean_pair hm A loop sym a c b d e (by decide)
  have t4 := mean_pair hm A loop sym a c b e d (by decide)
  have t5 := mean_pair hm A loop sym a c d e b (by decide)
  have t6 := mean_pair hm A loop sym a d b c e (by decide)
  have t7 := mean_pair hm A loop sym a d b e c (by decide)
  have t8 := mean_pair hm A loop sym a d c e b (by decide)
  have t9 := mean_pair hm A loop sym a e b c d (by decide)
  have t10 := mean_pair hm A loop sym a e b d c (by decide)
  have t11 := mean_pair hm A loop sym a e c d b (by decide)
  have t12 := mean_pair hm A loop sym b c d e a (by decide)
  have t13 := mean_pair hm A loop sym b d c e a (by decide)
  have t14 := mean_pair hm A loop sym b e c d a (by decide)
  linarith only [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14]

open scoped Classical in
noncomputable def noncut (G : Graph) : ℝ := if IsCut G then 0 else 1

theorem noncut_eq (G : Graph) : noncut G = (pen G : ℝ) := by
  unfold noncut
  split
  · next h => rw [(pen_zero_iff G).mpr h, Int.cast_zero]
  · next h => rw [(pen_one_iff G).mpr h, Int.cast_one]

noncomputable def bFive (p : ℝ) := 15/16 * (1 - 5*p/2 + 5*p^2/4)

/-- The finite inequality before column avoidance. The penalty is the exact
fraction of sampled graphs that are not cuts. -/
theorem finite_five (hm : 5 ≤ Fintype.card α) (A : α → α → Bool)
    (loop : ∀ i, A i i = false) (sym : ∀ i j, A i j = A j i) :
    bFive (density A) + mean A noncut / 192 -
    (720 / (Fintype.card α - (4:ℝ)) + 900 * density A / Fintype.card α) / 192 ≤
    mean A loss := by
  have h := mean_five hm A loop sym
  rw [mean_j hm A loop sym, ← (funext noncut_eq)] at h
  have hp := mean_P hm A loop sym
  unfold bFive
  simp only [div_eq_mul_inv] at hp h ⊢
  linarith only [h, hp]

end P12F
