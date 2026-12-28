module

public import P12S.Scales

@[expose] public section

/-! Tangent to the complete-cut loss and uniform control of its slope. -/
noncomputable section
namespace P12S

variable {n : ℕ} {h x U T M : ℝ}

theorem low_power (w : Budget n h x U T M) :
    1 ≤ 1461/1000*(1-h)^(n+1) := by
  rcases eq_or_lt_of_le w.size with he | hn
  · subst n
    have e := pow_le_pow_left₀ (by norm_num)
      (show 927/1000 ≤ 1-h by linarith [bound_h w]) 5
    linarith
  · have hv : 5 ≤ n := hn
    obtain ⟨_,_,_,_,_,hh,_,_⟩ := large_size w hv
    have e := bernoulli (by linarith [bound_h w] : h ≤ 1) (n+1)
    push_cast at e
    linarith

theorem ratio_upper (w : Budget n h x U T M) :
    ratio n h x ≤ 1461/1000 := by
  have l := low_pos w
  have b := denom w
  have x0 := w.x0
  have p : (1-x)^(n+1) ≤ (1-x)^2 := by
    apply pow_le_pow_of_le_one (by linarith [w.xhalf]) (by linarith)
    have := w.size
    omega
  have f : (1-x)^2*(1-h) ≤ 1-h-x := by
    have u : 1 ≤ (2-x)*(1-h) := by
      nlinarith [w.xhalf, bound_h w, w.h0]
    linarith only [mul_le_mul_of_nonneg_right u x0]
  unfold ratio
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ l
  have e := mul_le_mul_of_nonneg_left (low_power w) b.le
  rw [pow_succ] at e
  linarith only [e,f,mul_le_mul_of_nonneg_right
    (show (1-x)^(n+1)-x^(n+1) ≤ (1-x)^2 by
      linarith only [p,show 0 ≤ x^(n+1) by positivity]) l.le]

theorem ratio_later (w : Budget n h x U T M) (hn : 5 ≤ n) :
    91/100 ≤ ratio n h x := by
  obtain ⟨_,_,hx,_,_,_,_,nx⟩ := large_size w hn
  have h0 := w.h0
  have x0 := w.x0
  have l := low_pos w
  have b := denom w
  have u : (1-x)^n ≥ 92/100 := by
    linarith only [bernoulli (by linarith : x ≤ 1) n,nx]
  have v : x^(n+1) ≤ (16/1000)^2 :=
    (pow_le_pow_of_le_one x0 (by linarith) (by omega : 2 ≤ n+1)).trans
      (pow_le_pow_left₀ x0 hx 2)
  unfold ratio
  rw [le_div_iff₀ (by positivity),pow_succ (1-x)]
  have e := mul_le_mul_of_nonneg_left
    (pow_le_one₀ l.le (by linarith : 1-h ≤ 1) (n:=n)) b.le
  linarith only [e,mul_le_mul_of_nonneg_right u (by linarith : 0 ≤ 1-x),v,h0,hx]

theorem ratio_four (w : Budget 4 h x U T M) :
    876/1000*(1+5*h+14*h^2) ≤ ratio 4 h x := by
  have x0 := w.x0
  have h0 := w.h0
  have b := denom w
  have l := low_pos w
  have x1 : 0 ≤ 1-x := by linarith [w.xhalf]
  have u : 876/1000*(1-x) ≤ (1-x)^5-x^5 := by
    have v := pow_le_pow_left₀ (by norm_num)
      (show 9677/10000 ≤ 1-x by linarith [bound_x w]) 4
    have e := pow_le_pow_left₀ x0 (bound_x w) 5
    linarith only [mul_le_mul_of_nonneg_right v x1, e, bound_x w]
  have v : (1+h)*(1-h-x) ≤ 1-x := by nlinarith
  have d : (1+4*h+10*h^2)*(1-h)^4 ≤ 1 := by
    have e : 0 ≤ 20-45*h+36*h^2-10*h^3 := by
      have q : h^3 ≤ h^2 := pow_le_pow_of_le_one h0 (by linarith [bound_h w]) (by decide)
      linarith [sq_nonneg h,bound_h w]
    linarith only [mul_nonneg (show 0 ≤ h^3 by positivity) e]
  have f : (1+5*h+14*h^2)*(1-h)^4 ≤ 1+h := by
    have e : 1+5*h+14*h^2 ≤ (1+h)*(1+4*h+10*h^2) := by
      linarith only [show 0 ≤ h^3 by positivity]
    linarith only [mul_le_mul_of_nonneg_left d (show 0 ≤ 1+h by positivity),
      mul_le_mul_of_nonneg_right e (show 0 ≤ (1-h)^4 by positivity)]
  unfold ratio
  rw [le_div_iff₀ (by positivity)]
  norm_num
  linarith only [u,v,mul_le_mul_of_nonneg_right f b.le]

theorem tangent_cut (w : Budget n h x U T M) :
    target n x+(n+2:ℝ)*(1-h)^n*ratio n h x*((U+T)/2-M) ≤ target n h := by
  have x0 := w.x0
  have h0 := w.h0
  have hx : 0 ≤ 1-x := by linarith [w.xhalf]
  have l := low_pos w
  have b := denom w
  have e := tangent x0 h0 (n+1)
  have f := tangent hx l.le (n+1)
  push_cast at e f
  have v : (1-h)^n * ratio n h x * (1-h-x) = (1-x)^(n+1)-x^(n+1) := by
    unfold ratio
    field_simp
  rw [← factor w]
  unfold target
  linarith only [e,f,congrArg (fun z : ℝ => (n+2:ℝ)*(x-h)*z) v]

end P12S
