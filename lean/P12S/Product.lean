module

public import P12S.Balance
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

/-! Unnormalized finite product measures. Zero weights allow us to keep
both sides of the cut in the same ambient vertex type. -/
noncomputable section
namespace P12S
open Finset

variable {ι α : Type*} [Fintype ι] [Fintype α]

def mass (w : α → ℝ) := ∑ x, w x

def wt (w : ι → α → ℝ) (X : ι → α) := ∏ i, w i (X i)

variable [DecidableEq ι]

def avg (w : ι → α → ℝ) (f : (ι → α) → ℝ) :=
   ∑ X : ι → α, wt w X * f X

variable (w : ι → α → ℝ) (f g : (ι → α) → ℝ)

theorem avg_le (hw : ∀ i x, 0 ≤ w i x) (h : ∀ X, f X ≤ g X) : avg w f ≤ avg w g :=
  sum_le_sum fun X _ => mul_le_mul_of_nonneg_left (h X) (prod_nonneg fun i _ => hw i _)

theorem avg_add : avg w (fun X => f X + g X) = avg w f + avg w g := by
  simp only [avg,mul_add,sum_add_distrib]

theorem avg_sub : avg w (fun X => f X - g X) = avg w f - avg w g := by
  simp only [avg,mul_sub,sum_sub_distrib]

theorem avg_mul (b : ℝ) : avg w (fun X => b * f X) = b * avg w f := by
  simp only [avg,mul_left_comm b, mul_sum]

theorem avg_right (b : ℝ) : avg w (fun X => f X * b) = avg w f * b := by
  simp only [avg, sum_mul, mul_assoc]

theorem avg_div (b : ℝ) : avg w (fun X => f X / b) = avg w f / b := by
  simp only [div_eq_mul_inv,avg_right]

theorem avg_sum {β : Type*} (s : Finset β) (F : β → (ι → α) → ℝ) :
    avg w (fun X => ∑ j ∈ s, F j X) = ∑ j ∈ s, avg w (F j) := by
  simp only [avg, mul_sum]
  exact sum_comm

theorem avg_prod (V : ι → α → ℝ) :
    avg w (fun X => ∏ i, V i (X i)) = ∏ i, ∑ x, w i x * V i x := by
  unfold avg wt
  simp_rw [← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i x => w i x * V i x)).symm

theorem avg_const (b : ℝ) :
    avg w (fun _ => b) = b * ∏ i, mass (w i) := by
  unfold avg wt mass
  rw [← sum_mul,← Fintype.prod_sum w,mul_comm]

variable [DecidableEq α]

def pin (i : ι) (x : α) (j : ι) (y : α) :=
  if j=i then (if y=x then (1:ℝ) else 0) else w j y

omit [Fintype ι] in
theorem pin_at (i : ι) (x : α) : mass (pin w i x i) = 1 := by
  simp [mass,pin]

omit [Fintype ι] [Fintype α] in
theorem pin_ne {i j : ι} (x : α) (h : j ≠ i) : pin w i x j = w j := by
  funext y
  simp [pin,h]

omit [Fintype α] in
theorem wt_pin (X : ι → α) (i : ι) (x : α) :
    wt (pin w i x) X = (if X i=x then 1 else 0) *
      ∏ j ∈ univ.erase i, w j (X j) := by
  unfold wt
  rw [← mul_prod_erase _ _ (mem_univ i)]
  simp only [pin,ite_true]
  congr 1
  refine prod_congr rfl fun j hj => ?_
  simp [(mem_erase.mp hj).1]

theorem split_coord (i : ι) (V : α → (ι → α) → ℝ) :
    avg w (fun X => V (X i) X) = ∑ x, w i x * avg (pin w i x) (V x) := by
  unfold avg
  simp_rw [mul_sum]
  rw [sum_comm (s:=univ (α:=α))]
  refine sum_congr rfl fun X _ => ?_
  rw [sum_eq_single (X i)]
  · simp only [wt_pin,ite_true,one_mul,← mul_assoc]
    unfold wt
    rw [mul_prod_erase _ (fun j => w j (X j)) (mem_univ i)]
  · intro x _ hx
    simp [wt_pin,Ne.symm hx]
  · simp

omit [Fintype ι] in
theorem mass_erase (i : ι) (x : α) (s : Finset ι) (hi : i ∈ s) :
    ∏ j ∈ s, mass (pin w i x j) = ∏ j ∈ s.erase i, mass (w j) := by
  rw [← mul_prod_erase _ _ hi,pin_at,one_mul]
  refine prod_congr rfl fun j hj => ?_
  rw [pin_ne w x (mem_erase.mp hj).1]



end P12S
