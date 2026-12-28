module

public import P12S.Positions

@[expose] public section

/-! Compute the second factorial moment of the number of observed edges.
Mark one edge, then separate edges sharing an endpoint from disjoint ones. -/
noncomputable section
namespace P12S
open Finset

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
variable (G : Graph α) (u : α → ℝ) {n : ℕ}

theorem marked_row {i j : ι} (ij : j ≠ i) (s : Finset ι)
    (hi : i ∉ s) (hj : j ∉ s) :
    avg (fun _ : ι => u) (fun X => edge G (X i) (X j)*row G s i X) =
      s.card*(wedges G u * (mass u)^(Fintype.card ι-3)) := by
  unfold row
  simp_rw [mul_sum]
  rw [avg_sum _ _ (fun k X => edge G (X i) (X j)*edge G (X i) (X k))]
  have t (k) (hk : k ∈ s) := avg_wedge G u ij (ne_of_mem_of_not_mem hk hi)
    (ne_of_mem_of_not_mem hk hj)
  rw [sum_congr rfl t,sum_const,nsmul_eq_mul]

theorem marked_pair (hn : 4 ≤ n) (size : Fintype.card ι = n+2)
    (i j : ι) (hij : j ∈ univ.erase i) :
    avg (fun _ : ι => u) (fun X => (countE G univ X - 1)*edge G (X i) (X j)) =
      2*n*(wedges G u * (mass u)^(n-1))+
      n*(n-1:ℝ)*(pairs G u u ^ 2 * (mass u)^(n-2))/2 := by
  let S := (univ.erase i).erase j
  let w := fun _ : ι => u
  let f := fun X : ι → α => edge G (X i) (X j)
  have ij := (mem_erase.mp hij).1
  have sizeS : S.card = n := by
    unfold S
    rw [card_erase_of_mem hij,card_erase_of_mem (mem_univ i),card_univ,size]
    omega
  have hi : i ∉ S := by simp [S]
  have hj : j ∉ S := by simp [S]
  have first := marked_row G u ij S hi hj
  have second := marked_row G u ij.symm S hj hi
  simp_rw [show ∀ X : ι → α, edge G (X j) (X i) = edge G (X i) (X j)
    from fun X => edge_sym G _ _] at second
  have rem := marked G w S f
    (pairs G u u ^ 2 * (mass u)^(Fintype.card ι-4)) (by
      intro k hk l hl
      have hl' := (mem_erase.mp hl).2
      exact avg_disjoint G u ij (ne_of_mem_of_not_mem hk hi)
        (ne_of_mem_of_not_mem hl' hi) (ne_of_mem_of_not_mem hk hj)
        (ne_of_mem_of_not_mem hl' hj) (mem_erase.mp hl).1)
  have split (X : ι → α) : (countE G univ X - 1)*edge G (X i) (X j) =
      f X*row G S i X + f X*row G S j X + f X*countE G S X := by
    have e := count_delete_two G (mem_univ i) hij X
    change countE G univ X = f X+row G S i X+row G S j X+countE G S X at e
    have sq : f X * f X = f X := edge_sq G _ _
    change (countE G univ X - 1)*f X = _
    rw [e]
    linarith only [sq]
  simp_rw [split]
  unfold f w at *
  rw [avg_add, avg_add, first,second, rem,sizeS,size,
    show n+2-3 = n-1 by omega,show n+2-4 = n-2 by omega]
  rw [Nat.cast_sub (by omega : 1 ≤ n)]
  push_cast
  ring

theorem second_moment (hn : 4 ≤ n) (size : Fintype.card ι = n+2) :
    avg (fun _ : ι => u) (fun X => (countE G univ X - 1)*countE G univ X) =
      (n+2:ℝ)*(n+1)/2 * (2*n*wedges G u*(mass u)^(n-1)+
        n*(n-1:ℝ)/2 * (pairs G u u)^2*(mass u)^(n-2)) := by
  have e := marked G (fun _ : ι => u) univ (fun X => countE G univ X - 1)
    _ (fun i _ j hj => marked_pair G u hn size i j hj)
  rw [e,card_univ,size,show n+2-1=n+1 by omega]
  push_cast
  ring

end P12S
