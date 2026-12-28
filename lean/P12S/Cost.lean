module

public import P12S.Ratio

@[expose] public section

/-! Upper bounds for the coefficient charged against edges inside the
low-degree side of the threshold cut. All terminating decimals below
are rational bounds. -/
noncomputable section
namespace P12S

variable {n : ℕ} {h x U T M : ℝ}

def cap (z A P V K G : ℝ) :=
  A+(1-A)*(t/(1-z)+P/((1-z)*t)+V/(2*(1-z)^2))+K/(2*G*(1-z))

theorem cost_le (w : Budget n h x U T M) {z A P V K G : ℝ}
    (hz : h ≤ z) (hz' : z < 1) (ha : a n ≤ A) (ha' : A ≤ 1)
    (hp : U ≤ P) (hv : (n-1:ℝ)*U ≤ V) (hk : (n+1:ℝ)*n*h ≤ K)
    (hg : G ≤ g n) (hg' : 0 < G)
    (hc : t/(1-z)+P/((1-z)*t)+V/(2*(1-z)^2) ≤ 1) :
    cost n h U ≤ cap z A P V K G := by
  have b := w.h0
  have z0 := sub_pos.mpr hz'
  have t0 : 0 < t := by unfold t; norm_num
  have l := low_pos w
  have d : 1-z ≤ 1-h := by linarith
  have c : (1-z)^2 ≤ (1-h)^2 := pow_le_pow_left₀ z0.le d _
  have p0 := w.U0.trans hp
  have hn : (4:ℝ) ≤ n := by exact_mod_cast w.size
  have v0 : 0 ≤ V := (mul_nonneg (by linarith : 0 ≤ (n-1:ℝ)) w.U0).trans hv
  have k0 : 0 ≤ K := (show 0 ≤ (n+1:ℝ)*n*h by positivity).trans hk
  have e := div_le_div₀ p0 hp (by positivity : 0 < (1-z)*t)
    (mul_le_mul_of_nonneg_right d t0.le)
  have f := div_le_div₀ v0 hv (by positivity : 0 < 2*(1-z)^2)
    (mul_le_mul_of_nonneg_left c (by norm_num : (0:ℝ) ≤ 2))
  have j := div_le_div_of_nonneg_left t0.le z0 d
  have last := div_le_div₀ k0 hk (by positivity : 0 < 2*G*(1-z))
    (mul_le_mul (mul_le_mul_of_nonneg_left hg (by norm_num : (0:ℝ) ≤ 2)) d z0.le
      (by have := g_pos w.size; positivity))
  have a0 : 0 ≤ 1-a n := by linarith
  unfold cost eta cap
  have y := mul_le_mul_of_nonneg_left (add_le_add (add_le_add j e) f) a0
  linarith only [last,y,mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hc)]

theorem cost_four (w : Budget 4 h x U T M) : cost 4 h U ≤ 14/10 := by
  have hz := bound_h w
  have h0 := w.h0
  have E := w.pure
  unfold t at E
  have hp : U ≤ 1/16-(94/100-73/1000)*h := by nlinarith [p16 w]
  have c := cost_le w hz (by norm_num) (le_refl (a 4)) (by norm_num [a]) hp
    (show (4-1:ℝ)*U ≤ 3*(1/16-(94/100-73/1000)*h) by linarith)
    (show (4+1:ℝ)*4*h ≤ 20*h by linarith) (le_refl (g 4)) (by norm_num [g])
    (by norm_num [t]; linarith only [h0])
  norm_num [cap,t,g,a] at c
  linarith only [c,h0,hz]

theorem cost_four_local (w : Budget 4 h x U T M) (hx : h ≤ x) :
    cost 4 h U ≤ 77/100+78/10*h := by
  have hz := hx.trans (bound_x w)
  have h0 := w.h0
  have E := w.pure
  unfold t at E
  have hp : U ≤ 1/16-(94/100-323/10000)*h := by nlinarith [p16 w]
  have c := cost_le w hz (by norm_num) (le_refl (a 4)) (by norm_num [a]) hp
    (show (4-1:ℝ)*U ≤ 3*(1/16-(94/100-323/10000)*h) by linarith)
    (show (4+1:ℝ)*4*h ≤ 20*h by linarith) (le_refl (g 4)) (by norm_num [g])
    (by norm_num [t]; linarith only [h0])
  norm_num [cap,t,g,a] at c
  linarith only [c,h0,hz]

theorem cost_later (w : Budget n h x U T M) (hn : 5 ≤ n) :
    cost n h U ≤ 122/100 := by
  obtain ⟨u,hz,_,v,k,_,_,_⟩ := large_size w hn
  exact (cost_le w hz (by norm_num) (a_later hn) (by norm_num) u v k (g_later hn)
     (by norm_num) (by norm_num [t])).trans (by norm_num [cap,t])

theorem cost_later_local (w : Budget n h x U T M) (hn : 5 ≤ n) (hx : h ≤ x) :
    cost n h U ≤ 9/10 := by
  obtain ⟨u,_,xz,v,_,_,k,_⟩ := large_size w hn
  have k' := (mul_le_mul_of_nonneg_left hx (show 0 ≤ (n+1:ℝ)*n by positivity)).trans k
  exact (cost_le w (hx.trans xz) (by norm_num) (a_later hn) (by norm_num) u v k'
     (g_later hn) (by norm_num) (by norm_num [t])).trans (by norm_num [cap,t])

theorem cost_upper (w : Budget n h x U T M) : cost n h U ≤ 14/10 := by
  rcases eq_or_lt_of_le w.size with he|hn
  · subst n; exact cost_four w
  · linarith [cost_later w hn]

theorem local_gap (w : Budget n h x U T M) (hx : h ≤ x) :
    87/100 ≤ ratio n h x ∧ cost n h U + 8/1000 ≤ ratio n h x := by
  rcases eq_or_lt_of_le w.size with he|hn
  · subst n
    have b := ratio_four w
    have h0 := w.h0
    have hz := hx.trans (bound_x w)
    constructor
    · linarith [sq_nonneg h]
    · linarith only [cost_four_local w hx,b,hz,sq_nonneg (323/10000-h)]
  · constructor <;> linarith [cost_later_local w hn hx,ratio_later w hn]

end P12S
