module

public import P12S.Leaves

@[expose] public section

/-! Exact star average with one high vertex, and the lower bound after
the cost of restoring edges between its leaves. -/
noncomputable section
namespace P12S
open Finset
variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
variable (G : Graph α) {n : ℕ}

def frame (i : ι) (x : α) (j : ι) (y : α) :=
  if j=i then 1 else (1+edge G x y)/2

omit [Fintype α] [DecidableEq α] in
theorem frame_star (i : ι) (X : ι → α) :
    starValue G i X = ∏ j, frame G i (X i) j (X j) := by
  rw [← mul_prod_erase _ _ (mem_univ i),show frame G i (X i) i (X i) = 1 by simp [frame],
    one_mul]
  exact prod_congr rfl fun j hj => by simp [frame,(mem_erase.mp hj).1]

theorem pinned_frame (i : ι) (u v : α → ℝ) (x : α) (size : Fintype.card ι = n+2) :
    avg (pin (special i u v) i x) (fun X => ∏ j, frame G i x j (X j)) =
      ((mass u + deg G u x)/2)^(n+1) := by
  let w := special i u v
  let A := fun j => ∑ y, pin w i x j y * frame G i x j y
  have hi : A i = 1 := by simp [A,frame,pin]
  have hj (j : ι) (h : j ∈ univ.erase i) : A j = (mass u+deg G u x)/2 := by
    have k := (mem_erase.mp h).1
    unfold A
    rw [pin_ne w x k]
    simp only [w,special,frame,ite_eq_right k,mass,deg,←sum_add_distrib,
      div_eq_mul_inv,sum_mul]
    exact sum_congr rfl fun y _ => by ring
  rw [avg_prod _ (frame G i x)]
  change (∏ j, A j) = _
  rw [←mul_prod_erase _ _ (mem_univ i),hi,one_mul,prod_congr rfl hj,
    prod_const,card_erase_of_mem (mem_univ i),card_univ,size]
  simp

theorem star_average (i : ι) (u v : α → ℝ) (size : Fintype.card ι = n+2) :
    avg (special i u v) (fun X => 1-starValue G i X) =
      ∑ x, v x * (mass u^(n+1) - ((mass u+deg G u x)/2)^(n+1)) := by
  simp_rw [frame_star]
  rw [split_coord _ i (fun x X => 1 - ∏ j, frame G i x j (X j))]
  refine sum_congr rfl fun x _ => ?_
  rw [avg_sub,avg_const,pinned_frame G i u v x size,
    mass_erase _ _ _ _ (mem_univ i),one_mul]
  have q : ∏ j ∈ univ.erase i, mass (special i u v j) = mass u^(n+1) := by
    rw [prod_congr rfl (fun j hj => show mass (special i u v j) = mass u by
      simp [special,(mem_erase.mp hj).1]),prod_const,
      card_erase_of_mem (mem_univ i),card_univ,size]
    simp
  rw [q]; simp [special]

theorem missing_star {l d : ℝ} (hn : 4 ≤ n) (hl : 927/1000 ≤ l)
    (hd : d ≤ l) (hm : l-d ≤ 53/100) :
    147/100*g n*l^n*(l-d) ≤ l^(n+1)-((l+d)/2)^(n+1) := by
  have p : 0 < l := by linarith
  have e := star (div_nonneg (sub_nonneg.mpr hd) p.le)
    (by rw [div_le_iff₀ p]; linarith : (l-d)/l ≤ 530/927) hn
  have k := mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ l^(n+1))
  rw [mul_sub,mul_one,←mul_pow,show l*(1-(l-d)/l/2)=(l+d)/2 by field_simp; ring] at k
  have eq : l^(n+1)*(147/100*((l-d)/l)*g n) = 147/100*g n*l^n*(l-d) := by
    rw [pow_succ]
    field_simp
  rwa [eq] at k

theorem mixed (i : ι) (u v : α → ℝ) (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x)
    (hl : 927/1000 ≤ mass u) (hd : ∀ x, v x ≠ 0 → mass u-deg G u x ≤ 53/100)
    (hn : 4 ≤ n) (size : Fintype.card ι = n+2)
    {f : (ι → α) → ℝ} (H : Envelope G n f) :
    147/100*g n*(mass u)^n*(mass v*mass u-pairs G v u) -
      (n+1:ℝ)*n/4*mass v*(mass u)^(n-1)*pairs G u u ≤
      avg (special i u v) f := by
  have hw (j : ι) (x : α) : 0 ≤ special i u v j x := by
    unfold special
    split
    · exact hv x
    · exact hu x
  have e := avg_le (special i u v) _ f hw (star_charge G i size H)
  rw [avg_sub,star_average G i u v size,avg_div,leaves_edges G i u v size] at e
  have k : 147/100*g n*(mass u)^n*(mass v*mass u-pairs G v u) ≤
      ∑ x, v x * (mass u^(n+1)-((mass u+deg G u x)/2)^(n+1)) := by
    rw [show mass v*mass u-pairs G v u = ∑ x, v x*(mass u-deg G u x) by
      simp only [mass,pairs,mul_sub,sum_sub_distrib,sum_mul],mul_sum]
    refine sum_le_sum fun x _ => ?_
    by_cases h : v x = 0
    · simp [h]
    · linarith only [mul_le_mul_of_nonneg_left
        (missing_star hn hl (deg_le G hu x) (hd x h)) (hv x)]
  linarith only [e,k]

end P12S