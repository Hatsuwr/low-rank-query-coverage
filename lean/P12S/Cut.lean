module

public import P12S.Expand

@[expose] public section

/-! The threshold cut really gives a feasible numerical budget,
with no assumptions on the sizes of the two parts. -/
noncomputable section
namespace P12S
open Finset
variable {α : Type*} [Fintype α] (G : Graph α) {n : ℕ} {x : ℝ}

def high (w : α → ℝ) (i : α) := if t ≤ deg G w i then w i else 0
def low (w : α → ℝ) (i : α) := if t ≤ deg G w i then 0 else w i

theorem high_pos {w : α → ℝ} (hw : ∀ i, 0 ≤ w i) (i : α) : 0 ≤ high G w i := by
  unfold high
  split <;> simp [hw]

theorem low_nonneg {w : α → ℝ} (hw : ∀ i, 0 ≤ w i) (i : α) : 0 ≤ low G w i := by
  unfold low
  split <;> simp [hw]

theorem whole (w : α → ℝ) : (fun i => high G w i+low G w i) = w := by
  funext i
  unfold high low
  split <;> simp

theorem low_mass {w : α → ℝ} (hm : mass w = 1) : mass (low G w) = 1-mass (high G w) := by
  have e := congrArg mass (whole G w)
  rw [hm] at e
  unfold mass at *
  rw [sum_add_distrib] at e
  linarith

theorem whole_degree (w : α → ℝ) (i : α) :
    deg G (high G w) i + deg G (low G w) i = deg G w i := by
  unfold deg
  rw [←sum_add_distrib]
  exact sum_congr rfl fun j _ => by rw [←add_mul,show high G w j+low G w j=w j
    from congrFun (whole G w) j]

theorem whole_pairs (w : α → ℝ) :
    pairs G w w = pairs G (low G w) (low G w) + pairs G (high G w) (high G w) +
      2*pairs G (high G w) (low G w) := by
  rw [two_mul,pairs_sym G (high G w) (low G w)]
  have e : pairs G (low G w) (high G w) = pairs G (high G w) (low G w) := pairs_sym G _ _
  conv_rhs => rhs; rhs; rw [e]
  unfold pairs
  rw [←sum_add_distrib,←sum_add_distrib,←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [←whole_degree G w i]
  have k := congrFun (whole G w) i
  change high G w i+low G w i=w i at k
  rw [←k]
  ring

theorem low_degree {w : α → ℝ} (hw : ∀ i, 0 ≤ w i)
    (i : α) (hi : low G w i ≠ 0) : deg G (low G w) i ≤ t := by
  have h : ¬t ≤ deg G w i := fun e => hi (ite_eq_left e)
  linarith only [lt_of_not_ge h,whole_degree G w i,deg_nonneg G (high_pos G hw) i]

theorem missing_degree {w : α → ℝ} (hw : ∀ i, 0 ≤ w i) (hm : mass w = 1)
    (i : α) (hi : high G w i ≠ 0) : mass (low G w)-deg G (low G w) i ≤ 53/100 := by
  have h : t ≤ deg G w i := by
    by_contra k
    exact hi (ite_eq_right k)
  unfold t at h
  linarith only [h,low_mass G hm,whole_degree G w i,deg_le G (high_pos G hw) i]

theorem bounded_pairs {u v : α → ℝ} (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) :
    pairs G u v ≤ mass u*mass v := by
  unfold pairs
  rw [show mass u*mass v = ∑ i, u i*mass v by unfold mass; rw [sum_mul]]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (deg_le G hv i) (hu i)

theorem high_average {w : α → ℝ} (hw : ∀ i, 0 ≤ w i) :
    mass (high G w)*t ≤ pairs G (high G w) (high G w)+pairs G (high G w) (low G w) := by
  unfold mass pairs
  rw [sum_mul,←sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [←mul_add,whole_degree]
  by_cases e : t ≤ deg G w i
  · exact mul_le_mul_of_nonneg_left e (high_pos G hw i)
  · simp [high,e]

theorem feasible {w : α → ℝ} (hw : ∀ i, 0 ≤ w i) (hm : mass w = 1)
    (hn : 4 ≤ n) (x0 : 0 ≤ x) (xh : x ≤ 1/2)
    (hp : pairs G w w = 2*x*(1-x)) (small : pairs G w w*2^n ≤ 1) :
    let u := low G w
    let v := high G w
    Budget n (mass v) x (pairs G u u) (pairs G v v) (mass v*mass u-pairs G v u) := by
  have hu := low_nonneg G hw
  have hv := high_pos G hw
  have U := pairs_nonneg G hu hu
  have T := pairs_nonneg G hv hv
  have C := pairs_nonneg G hv hu
  have e := whole_pairs G w
  have d := high_average G hw
  refine ⟨hn,sum_nonneg (fun i _ => hv i),x0,xh,U,T,
    sub_nonneg.mpr (bounded_pairs G hv hu),by rwa [←hp],?_,?_,?_⟩
  · linarith only [e,hp,d,C,U]
  · linarith only [e,hp,d,bounded_pairs G hv hv]
  · rw [low_mass G hm]
    linarith only [hp,e]

end P12S