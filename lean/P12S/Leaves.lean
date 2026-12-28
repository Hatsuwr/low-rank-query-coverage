module

public import P12S.Pure

@[expose] public section

/-! If one sample position is distinguished, expose its incident
edges first. Then charge the edges between its leaves. -/
noncomputable section
namespace P12S
open Finset
variable {ι α : Type*} [Fintype ι] [DecidableEq ι] (G : Graph α) {n : ℕ}

def special (i : ι) (u v : α → ℝ) (j : ι) := if j=i then v else u

def starValue (i : ι) (X : ι → α) :=
  ∏ j ∈ univ.erase i, (1 + edge G (X i) (X j))/2

theorem star_value (i : ι) (X : ι → α) (size : Fintype.card ι = n+2) :
    ∃ d : ℕ, (d:ℝ) = row G (univ.erase i) i X ∧ starValue G i X = 2^d/2^(n+1) := by
  let p (j : ι) : Prop := G.adj (X i) (X j) = true
  let _ : DecidablePred p := fun _ => inferInstanceAs (Decidable (_ = true))
  have e : row G (univ.erase i) i X = ((filter p (univ.erase i)).card:ℝ) := by
    unfold row edge
    rw [sum_boole]
  refine ⟨_,e.symm,?_⟩
  have q (j : ι) : 1 + edge G (X i) (X j) = (if p j then 2 else 1) := by
    unfold edge p
    split <;> norm_num
  unfold starValue
  simp_rw [q]
  rw [prod_div_distrib,prod_ite,prod_const,prod_const,prod_const,
    card_erase_of_mem (mem_univ i),card_univ,size]
  simp

theorem star_charge {f : (ι → α) → ℝ} (i : ι)
    (size : Fintype.card ι = n+2) (H : Envelope G n f) (X : ι → α) :
    1-starValue G i X - countE G (univ.erase i) X/2 ≤ f X := by
  obtain ⟨d,q,e⟩ := star_value G i X size
  obtain ⟨r,hr,hj,k⟩ := H X
  rw [count_delete G (mem_univ i),← q] at hj
  rw [e]
  exact (near_star hr hj (count_nonneg G _ _)).trans k

variable [Fintype α] [DecidableEq α]

theorem leaves_edges (i : ι) (u v : α → ℝ) (size : Fintype.card ι = n+2) :
    avg (special i u v) (countE G (univ.erase i)) =
      (n+1:ℝ)*n/2*mass v*(mass u)^(n-1)*pairs G u u := by
  let w := special i u v
  have eu (j : ι) (h : j ≠ i) : w j = u := ite_eq_right h
  have ev : w i = v := ite_eq_left rfl
  have sizeS : (univ.erase i).card = n+1 := by
    rw [card_erase_of_mem (mem_univ i),card_univ,size]
    omega
  have e := marked G w (univ.erase i) (fun _ => 1)
    (pairs G u u * (mass v * (mass u)^(n-1))) (by
      intro j hj k hk
      have kj := (mem_erase.mp hk).1
      have ki := (mem_erase.mp (mem_erase.mp hk).2).1
      have ji := (mem_erase.mp hj).1
      have hi : i ∈ (univ.erase k).erase j := by simp [ki.symm,ji.symm]
      simp only [one_mul]
      rw [avg_edge G w kj,eu j ji,eu k ki,
        ←mul_prod_erase _ (fun l => mass (w l)) hi,ev]
      have ee : (((univ.erase k).erase j).erase i).card = n-1 := by
        rw [card_erase_of_mem hi,positions_two (mem_erase.mpr ⟨kj,mem_univ k⟩),size]
        omega
      have p := prod_congr (rfl : ((univ.erase k).erase j).erase i =
            ((univ.erase k).erase j).erase i)
          (fun l hl => congrArg mass (eu l (mem_erase.mp hl).1))
      rw [p,prod_const,ee])
  simp only [one_mul,sizeS,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at e
  rw [show special i u v = w by rfl,e]
  ring

end P12S