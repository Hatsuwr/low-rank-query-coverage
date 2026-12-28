module

public import P12S.Stop
public import P12S.AllSizes

@[expose] public section

/-! A large test maximizing the scaled cut profile is necessarily in
the sparse regime. This connects the stopping rule to the actual loss
for independent draws from a weighted binary graph. -/
noncomputable section
namespace P12S
open Finset

def scaled (n : ℕ) (b x : ℝ) := b^(n+2)*(g n*target n x)

theorem test_eq (n : ℕ) (b x : ℝ) :
    test n (b*x) (b*(1-x)) = scaled n b x := by
  unfold test scaled target
  rw [mul_pow,mul_pow]
  ring

theorem maximizing {b x : ℝ} (hb : 0 < b) (hu : b ≤ 1)
    (hx : 0 ≤ x) (hh : x ≤ 1/2) (h : b*(1-x)<1) :
    ∃ n : ℕ, scaled (n+1) b x ≤ scaled n b x ∧
     (∀ m < n, scaled m b x < scaled (m+1) b x) ∧
     (∀ m > n, scaled (m+1) b x < scaled m b x) := by
  have e := stops (mul_nonneg hb.le hx) (mul_pos hb (show 0 < 1-x by linarith))
    (mul_le_mul_of_nonneg_left (by linarith : x ≤ 1-x) hb.le) (by linarith) h
  simpa only [test_eq] using e

theorem active {b x : ℝ} (hb : 0 < b) (hu : b ≤ 1) (hx : 0 ≤ x) (hh : x ≤ 1/2)
    {n : ℕ} (hn : 1 ≤ n) (hc : scaled (n-1) b x ≤ scaled n b x) :
    2*x*(1-x)*2^n < 1 := by
  obtain _|n := n
  · omega
  rw [Nat.add_sub_cancel,←test_eq,←test_eq] at hc
  exact test_region (mul_nonneg hb.le hx) (mul_pos hb (by linarith))
    (mul_le_mul_of_nonneg_left (by linarith) hb.le) hc x hx
    (mul_le_of_le_one_left (by linarith) hu)

variable {ι α : Type*} [Fintype ι] [LinearOrder ι] [Fintype α] [DecidableEq α]

theorem active_test_bound (G : Graph α) (w : α → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hm : mass w = 1)
    {b x : ℝ} (hb : 0 < b) (hu : b ≤ 1) (hx : 0 ≤ x) (hh : x ≤ 1/2)
    {n : ℕ} (hn : 4 ≤ n) (size : Fintype.card ι = n+2)
    (hp : pairs G w w = 2*x*(1-x)) (hc : scaled (n-1) b x ≤ scaled n b x) :
    scaled n b x + b^(n+2)*distance G w/1000 ≤
      b^(n+2)*avg (fun _ : ι => w) (ambiguity G) := by
  have hs : pairs G w w*2^n ≤ 1 := by
    rw [hp]
    exact (active hb hu hx hh (show 1 ≤ n by omega) hc).le
  have hz := sign_cut_bound G w hw hm hn size hx hh hp hs
  unfold scaled
  linarith only [mul_le_mul_of_nonneg_left hz (show 0 ≤ b^(n+2) by positivity)]

end P12S
