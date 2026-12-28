module

public import P12S.Graph

@[expose] public section

/-! Exact iid moments on two, three and four distinct sample positions.
Values drawn at distinct positions may coincide. -/
noncomputable section
namespace P12S
open Finset
variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
variable {i j k l : ι}

theorem avg_two (w : ι → α → ℝ) (ij : j ≠ i) (V : α → α → ℝ) :
    avg w (fun X => V (X i) (X j)) =
      (∑ x, w i x * ∑ y, w j y * V x y) *
      ∏ r ∈ (univ.erase j).erase i, mass (w r) := by
  rw [split_coord w i (fun x X => V x (X j)),sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [split_coord _ j (fun y _ => V x y),pin_ne w x ij, mul_assoc, sum_mul]
  congr 1
  refine sum_congr rfl fun y _ => ?_
  rw [avg_const,mass_erase _ _ _ _ (mem_univ j),
    mass_erase _ _ _ _ (mem_erase.mpr ⟨ij.symm,mem_univ i⟩),mul_assoc]

variable (G : Graph α)

theorem avg_edge (w : ι → α → ℝ) (ij : j ≠ i) :
    avg w (fun X => edge G (X i) (X j)) =
      pairs G (w i) (w j) * ∏ r ∈ (univ.erase j).erase i, mass (w r) :=
  avg_two w ij (edge G)

theorem avg_wedge (u : α → ℝ) (ij : j ≠ i) (ik : k ≠ i) (jk : k ≠ j) :
    avg (fun _ : ι => u) (fun X => edge G (X i) (X j)*edge G (X i) (X k)) =
      wedges G u * (mass u)^(Fintype.card ι-3) := by
  rw [split_coord _ i (fun x X => edge G x (X j)*edge G x (X k))]
  unfold wedges
  rw [sum_mul]
  refine sum_congr rfl fun x _ => ?_
  have m : i ∈ (univ.erase k).erase j := by simp [ik.symm,ij.symm]
  have e : ((univ.erase k).erase j |>.erase i).card = Fintype.card ι-3 := by
    rw [card_erase_of_mem m,card_erase_of_mem (by simp [jk.symm] : j ∈ univ.erase k),
      card_erase_of_mem (mem_univ k),card_univ]
    omega
  rw [avg_two _ jk (fun y z => edge G x y * edge G x z),mass_erase _ _ _ _ m,
    pin_ne _ _ ij,pin_ne _ _ ik,prod_const,e,mul_assoc]
  have a : (∑ y, u y * ∑ z, u z * (edge G x y * edge G x z)) = (deg G u x)^2 := by
    unfold deg
    rw [pow_two,sum_mul]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_sum,mul_sum]
    exact sum_congr rfl fun z _ => by ring
  rw [a]

theorem avg_disjoint (u : α → ℝ) (ij : j ≠ i) (ik : k ≠ i) (il : l ≠ i)
    (jk : k ≠ j) (jl : l ≠ j) (kl : l ≠ k) :
    avg (fun _ : ι => u) (fun X => edge G (X i) (X j)*edge G (X k) (X l)) =
      (pairs G u u)^2 * (mass u)^(Fintype.card ι-4) := by
  let w := fun _ : ι => u
  have mj : j ∈ (univ.erase l).erase k := by simp [jl.symm,jk.symm]
  have mi : i ∈ ((univ.erase l).erase k).erase j := by simp [ij.symm,il.symm,ik.symm]
  have e : (((univ.erase l).erase k).erase j |>.erase i).card = Fintype.card ι-4 := by
    rw [card_erase_of_mem mi,card_erase_of_mem mj,
      card_erase_of_mem (by simp [kl.symm] : k ∈ univ.erase l),
      card_erase_of_mem (mem_univ l),card_univ]
    omega
  rw [split_coord w i (fun x X => edge G x (X j)*edge G (X k) (X l)),pow_two, mul_assoc]
  conv => rhs; lhs; unfold pairs deg
  rw [sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [split_coord _ j (fun y X => edge G x y*edge G (X k) (X l)),
    pin_ne w x ij,mul_assoc,sum_mul]
  congr 1
  refine sum_congr rfl fun y _ => ?_
  rw [avg_mul,avg_edge _ _ kl,pin_ne _ _ jk,pin_ne _ _ jl,pin_ne _ _ ik,pin_ne _ _ il,
    mass_erase _ _ _ _ mj,mass_erase _ _ _ _ mi]
  unfold w
  rw [prod_const,e,mul_assoc]

end P12S
