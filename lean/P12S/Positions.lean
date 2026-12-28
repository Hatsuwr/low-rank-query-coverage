module

public import P12S.Interactions

@[expose] public section

/-! Edge counting on subsets of the sample positions. -/
noncomputable section
namespace P12S
open Finset
variable {ι α : Type*} [DecidableEq ι] (G : Graph α)

def row (s : Finset ι) (i : ι) (X : ι → α) :=
  ∑ j ∈ s, edge G (X i) (X j)

def countE (s : Finset ι) (X : ι → α) :=
  (∑ i ∈ s, row G (s.erase i) i X)/2

theorem row_delete {s : Finset ι} {i j : ι} (hj : j ∈ s) (X : ι → α) :
    row G s i X = row G (s.erase j) i X + edge G (X i) (X j) :=
  (sum_erase_add _ (fun k => edge G (X i) (X k)) hj).symm

theorem count_delete {s : Finset ι} {i : ι} (hi : i ∈ s) (X : ι → α) :
    countE G s X = row G (s.erase i) i X + countE G (s.erase i) X := by
  have e : ∑ j ∈ s.erase i, row G (s.erase j) j X =
      (∑ j ∈ s.erase i, row G ((s.erase i).erase j) j X) +
        row G (s.erase i) i X := by
    unfold row
    rw [←sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    rw [erase_right_comm, edge_sym G (X i)]
    have m := mem_erase.mpr ⟨(mem_erase.mp hj).1.symm,hi⟩
    exact (sum_erase_add _ (fun k => edge G (X j) (X k)) m).symm
  unfold countE
  rw [← sum_erase_add _ _ hi,e]
  ring

theorem count_delete_two {s : Finset ι} {i j : ι} (hi : i ∈ s)
    (hj : j ∈ s.erase i) (X : ι → α) :
    let S := (s.erase i).erase j
    countE G s X = edge G (X i) (X j) + row G S i X + row G S j X + countE G S X := by
  dsimp only
  rw [count_delete G hi, count_delete G hj, row_delete G hj]
  ring

theorem count_nonneg (s : Finset ι) (X : ι → α) : 0 ≤ countE G s X := by
  unfold countE row
  exact div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    edge_nonneg G _ _) (by norm_num)

variable [Fintype ι] [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
theorem avg_count (w : ι → α → ℝ) (s : Finset ι) :
    avg w (countE G s) =
    (∑ i ∈ s, ∑ j ∈ s.erase i, avg w (fun X => edge G (X i) (X j)))/2 := by
  unfold countE row
  rw [avg_div,avg_sum w s (fun i X => ∑ j ∈ s.erase i, edge G (X i) (X j))]
  congr 1
  exact sum_congr rfl fun i _ => avg_sum w _ (fun j X => edge G (X i) (X j))

theorem positions_two {i j : ι} (hj : j ∈ (univ.erase i)) :
    ((univ.erase j).erase i).card = Fintype.card ι-2 := by
  have m : i ∈ univ.erase j := by simp [(mem_erase.mp hj).1.symm]
  rw [card_erase_of_mem m,card_erase_of_mem (mem_univ j),card_univ]
  omega

theorem average_edges (u : α → ℝ) (n : ℕ) (size : Fintype.card ι = n+2) :
    avg (fun _ : ι => u) (countE G univ) =
      (n+2:ℝ)*(n+1)/2 * (mass u)^n * pairs G u u := by
  rw [avg_count]
  have q (i : ι) :
      ∑ j ∈ univ.erase i, avg (fun _ : ι => u) (fun X => edge G (X i) (X j)) =
        (n+1:ℝ)*(pairs G u u * mass u^n) := by
    calc
      _ = ∑ _j ∈ univ.erase i, pairs G u u * mass u^n := by
        refine sum_congr rfl fun j hj => ?_
        rw [avg_edge _ _ (mem_erase.mp hj).1,prod_const,positions_two hj,size]
        simp
      _ = _ := by
        rw [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ i),card_univ,size]
        simp
  simp_rw [q]
  rw [sum_const,nsmul_eq_mul,card_univ,size]
  push_cast
  ring

omit [DecidableEq α] in
theorem marked (w : ι → α → ℝ) (s : Finset ι) (f : (ι → α) → ℝ)
    (v : ℝ) (e : ∀ i ∈ s, ∀ j ∈ s.erase i,
      avg w (fun X => f X * edge G (X i) (X j)) = v) :
    avg w (fun X => f X * countE G s X) = (s.card:ℝ) * (↑(s.card-1) : ℝ) * v / 2 := by
  have m (X : ι → α) : f X * countE G s X =
      (∑ i ∈ s, ∑ j ∈ s.erase i, f X * edge G (X i) (X j))/2 := by
    unfold countE row
    rw [← mul_div_assoc]
    simp only [mul_sum]
  simp_rw [m]
  rw [avg_div,avg_sum w s (fun i X => ∑ j ∈ s.erase i, f X * edge G (X i) (X j))]
  have step (i : ι) (hi : i ∈ s) :
      avg w (fun X => ∑ j ∈ s.erase i, f X * edge G (X i) (X j)) =
      (↑(s.card-1):ℝ) * v := by
    rw [avg_sum w _ (fun j X => f X * edge G (X i) (X j)),
      sum_congr rfl (e i hi),sum_const, nsmul_eq_mul,card_erase_of_mem hi]
  rw [sum_congr rfl step,sum_const,nsmul_eq_mul,mul_assoc]

end P12S
