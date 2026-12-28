module

public import P12S.Mixed

@[expose] public section

/-! Select the pure samples and the samples having exactly one
distinguished position in the finite product expansion. -/
noncomputable section
namespace P12S
open Finset
variable {ι α : Type*} [Fintype ι] [DecidableEq ι]

theorem keep_terms (a b : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (size : 2 ≤ Fintype.card ι) :
    (∏ i, a i)+(∏ i, b i)+(∑ i, b i*∏ j ∈ univ.erase i, a j) ≤
      ∏ i, (b i+a i) := by
  let singleton := fun i : ι => ({i} : Finset ι)
  let S := univ.image singleton
  let F := fun s : Finset ι => (∏ i ∈ s, b i)*∏ i ∈ univ \ s, a i
  have ei : ∅ ∉ S := by simp [S,singleton]
  have ui : univ ∉ S := by
    intro h
    obtain ⟨i,_,e⟩ := mem_image.mp h
    have q := congrArg Finset.card e
    simp [singleton] at q
    omega
  have ne : (∅ : Finset ι) ≠ univ := by
    intro h
    have q := congrArg Finset.card h
    simp at q
    omega
  have inj : Function.Injective singleton := by
    intro i j h
    simpa [singleton] using h
  have sub : insert ∅ (insert univ S) ⊆ (univ : Finset ι).powerset :=
    fun s _ => mem_powerset.mpr (subset_univ s)
  have e := sum_le_sum_of_subset_of_nonneg (f:=F) sub
    (fun s _ _ => mul_nonneg (prod_nonneg fun i _ => hb i) (prod_nonneg fun i _ => ha i))
  rw [sum_insert (by simp [ne,ei]),sum_insert ui] at e
  unfold S at e
  rw [sum_image inj.injOn] at e
  rw [prod_add,add_assoc]
  simpa only [F,singleton,prod_empty,sdiff_empty,sdiff_self,show (⊥ : Finset ι) = ∅ by rfl,one_mul,mul_one,
    prod_singleton,sdiff_singleton_eq_erase] using e

theorem expand_weight (u v : α → ℝ) (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x)
    (size : 2 ≤ Fintype.card ι) (X : ι → α) :
    wt (fun _ => u) X + wt (fun _ => v) X + (∑ i, wt (special i u v) X) ≤
      wt (fun _ x => v x+u x) X := by
  have e (i : ι) : wt (special i u v) X = v (X i) * ∏ j ∈ univ.erase i, u (X j) := by
    unfold wt
    rw [←mul_prod_erase _ _ (mem_univ i),show special i u v i = v by simp [special]]
    congr 1
    exact prod_congr rfl fun j hj => by simp [special,(mem_erase.mp hj).1]
  simp_rw [e]
  exact keep_terms (fun i => u (X i)) (fun i => v (X i)) (fun _ => hu _) (fun _ => hv _) size

variable [Fintype α]

theorem keep_cases (u v : α → ℝ) (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x)
    (size : 2 ≤ Fintype.card ι) (f : (ι → α) → ℝ) (hf : ∀ X, 0 ≤ f X) :
    avg (fun _ => u) f + avg (fun _ => v) f + (∑ i, avg (special i u v) f) ≤
      avg (fun _ x => v x+u x) f := by
  unfold avg
  rw [sum_comm (s:= (univ : Finset ι)),←sum_add_distrib,←sum_add_distrib]
  refine sum_le_sum fun X _ => ?_
  rw [←sum_mul,←add_mul,←add_mul]
  exact mul_le_mul_of_nonneg_right (expand_weight u v hu hv size X) (hf X)

end P12S