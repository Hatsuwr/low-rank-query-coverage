module

public import P12S.Labels

@[expose] public section

/-! The actual binary sign game meets the rank envelope. The order on
the sample positions only chooses one orientation for each edge. -/
noncomputable section
namespace P12S
open Finset

variable {ι α : Type*} [Fintype ι] (G : Graph α) {n : ℕ}

def Envelope [DecidableEq ι] (n : ℕ) (f : (ι → α) → ℝ) : Prop :=
  ∀ X, ∃ r : ℕ, r ≤ n+1 ∧ (r:ℝ) ≤ countE G univ X ∧ loss n r ≤ f X

theorem envelope_nonneg [DecidableEq ι] {f : (ι → α) → ℝ} (H : Envelope G n f)
    (X : ι → α) : 0 ≤ f X := by
  obtain ⟨_,hr,_,e⟩ := H X
  exact (loss_nonneg hr).trans e

variable [LinearOrder ι]

def tests (X : ι → α) :=
  (univ ×ˢ univ).filter (fun p : ι × ι => p.1 < p.2 ∧ G.adj (X p.1) (X p.2))

theorem tests_card (X : ι → α) : ((tests G X).card:ℝ) = countE G univ X := by
  let d (i j : ι) : ℝ := if i<j ∧ G.adj (X i) (X j) then 1 else 0
  have e : ((tests G X).card:ℝ) = ∑ i, ∑ j, d i j := by
    unfold tests
    rw [←sum_boole,sum_product]
  have q (i : ι) : row G (univ.erase i) i X = (∑ j, d i j) + ∑ j, d j i := by
    rw [←sum_add_distrib,←sum_erase_add _ (fun j => d i j+d j i) (mem_univ i)]
    have h : d i i = 0 := by simp [d]
    rw [h,zero_add,add_zero]
    refine sum_congr rfl fun j hj => ?_
    rcases lt_or_gt_of_ne (mem_erase.mp hj).1 with k|k
    · simp [edge,d,k,not_lt_of_ge k.le,G.sym (X j) (X i)]
    · simp [edge,d,k,not_lt_of_ge k.le]
  unfold countE
  simp_rw [q]
  rw [sum_add_distrib,sum_comm (f:=fun i j => d j i),e]
  ring

theorem count_gap (X : ι → α) :
    countE G univ X = 0 ∨ 1 ≤ countE G univ X := by
  rw [← tests_card]
  rcases Nat.eq_zero_or_pos (tests G X).card with h|h
  · left; simp [h]
  · right; exact_mod_cast h

def ambiguity (X : ι → α) := signLoss (tests G X)

theorem actual_loss (size : Fintype.card ι = n+2) :
    Envelope G n (ambiguity G (ι:=ι)) := by
  intro X
  refine ⟨min (tests G X).card (n+1),min_le_right _ _,?_,sign_bound _ size⟩
  rw [←tests_card G X]
  exact_mod_cast min_le_left _ _

end P12S