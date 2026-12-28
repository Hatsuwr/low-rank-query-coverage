module

public import P12S.Product

@[expose] public section

/-! Incident edges in independent samples. All sums use unnormalized
vertex weights. A graph can even have a nonzero diagonal. -/
noncomputable section
namespace P12S
open Finset

structure Graph (α : Type*) where
  adj : α → α → Bool
  sym : ∀ x y, adj x y = adj y x

variable {α : Type*} (G : Graph α)

def edge (x y : α) : ℝ := if G.adj x y then 1 else 0

theorem edge_sym (x y : α) : edge G x y = edge G y x := by
  unfold edge
  rw [G.sym x y]

theorem edge_zero_one (x y : α) : edge G x y = 0 ∨ edge G x y = 1 := by
  unfold edge
  split <;> simp

theorem edge_nonneg (x y : α) : 0 ≤ edge G x y := by
  rcases edge_zero_one G x y with h|h <;> norm_num [h]

theorem edge_sq (x y : α) : edge G x y * edge G x y = edge G x y := by
  rcases edge_zero_one G x y with h|h <;> norm_num [h]

variable [Fintype α]

def deg (u : α → ℝ) (x : α) := ∑ y, u y * edge G x y
def pairs (u v : α → ℝ) := ∑ x, u x * deg G v x
def wedges (u : α → ℝ) := ∑ x, u x * (deg G u x)^2

theorem deg_nonneg {u : α → ℝ} (hu : ∀ x, 0 ≤ u x) (x : α) :
    0 ≤ deg G u x :=
  sum_nonneg fun _ _ => mul_nonneg (hu _) (edge_nonneg G _ _)

theorem deg_le {u : α → ℝ} (hu : ∀ x, 0 ≤ u x) (x : α) :
    deg G u x ≤ mass u := by
  apply sum_le_sum
  intro y _
  rcases edge_zero_one G x y with e|e
  · simpa [e] using hu y
  · simp [e]

theorem pairs_nonneg {u v : α → ℝ} (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x) :
    0 ≤ pairs G u v :=
  sum_nonneg fun _ _ => mul_nonneg (hu _) (deg_nonneg G hv _)

theorem pairs_sym (u v : α → ℝ) : pairs G u v = pairs G v u := by
  unfold pairs deg
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  rw [edge_sym G x y]
  ring

theorem wedges_bound (u : α → ℝ) (hu : ∀ x, 0 ≤ u x)
    (hd : ∀ x, u x ≠ 0 → deg G u x ≤ t) :
    2 * wedges G u ≤ t * pairs G u u + (pairs G u u)^2 / t := by
  let d := deg G u
  let B := fun x y => u x * u y * edge G x y
  have total : ∑ x, ∑ y, B x y = pairs G u u := by
    unfold pairs deg
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun y _ => by unfold B; ring
  have left : ∑ x, ∑ y, B x y * d x = wedges G u := by
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_mul]
    have e : (∑ y, B x y) = u x * d x := by
      unfold d deg
      rw [mul_sum]
      exact sum_congr rfl fun y _ => by unfold B; ring
    rw [e]
    unfold d
    ring
  have right : ∑ x, ∑ y, B x y * d y = wedges G u := by
    rw [sum_comm,←left]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    unfold B
    rw [edge_sym G y x]
    ring
  have e : ∑ x, ∑ y, (B x y*d x+B x y*d y) ≤
      ∑ x, ∑ y, (t*B x y+(u x*d x)*(u y*d y)/t) := by
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    unfold B
    by_cases hx : u x = 0
    · simp [hx]
    by_cases hy : u y = 0
    · simp [hy]
    have t0 : 0 < t := by norm_num [t]
    have pos := mul_nonneg (hu x) (hu y)
    rcases edge_zero_one G x y with he|he
    · rw [he]
      have a : 0 ≤ d x := deg_nonneg G hu x
      have b : 0 ≤ d y := deg_nonneg G hu y
      simp only [mul_zero,zero_mul,add_zero,zero_add]
      exact div_nonneg (mul_nonneg (mul_nonneg (hu x) a) (mul_nonneg (hu y) b)) t0.le
    · rw [he]
      have a : d x ≤ t := hd x hx
      have b : d y ≤ t := hd y hy
      have k := mul_nonneg pos (mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b))
      rw [← sub_le_iff_le_add',le_div_iff₀ t0]
      linarith only [k]
  have sd (f : α → ℝ) : (∑ x, f x / t) = (∑ x, f x)/t := by
    simp only [div_eq_mul_inv,sum_mul]
  simp only [sum_add_distrib,← mul_sum,sd] at e
  rw [left,right,total,← sum_mul] at e
  rw [pow_two,two_mul]
  exact e

end P12S
