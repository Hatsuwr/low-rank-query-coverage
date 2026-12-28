module

public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

/-! Finite range in the large-split estimate. All comparisons reduce in the
Lean kernel. The faster evaluation formula is proved equal to Nat.choose. -/
namespace P12X
namespace Dense

def bin (n k : ℕ) : ℕ :=
  if k ≤ n then n.factorial / (k.factorial * (n-k).factorial) else 0

theorem bin_eq : bin = Nat.choose := by
  funext n k
  unfold bin
  split
  · exact (Nat.choose_eq_factorial_div_factorial (by assumption)).symm
  · exact (Nat.choose_eq_zero_of_lt (by omega)).symm

def num (C : ℕ → ℕ → ℕ) (m a s : ℕ) :=
  let b := m - 1 - a
  (2 ^ s - 2) * (C (a+1) s + C (b+1) s) + 2 ^ (s-1) * C b (s-1)

def den (C : ℕ → ℕ → ℕ) (m s : ℕ) :=
  2 ^ s * C (m+2) s

def comparison (C : ℕ → ℕ → ℕ) (m a : ℕ) : Prop :=
  let b := m - 1 - a
  let t := (m+3)/2
  2 * C (m+2) 2 * (num C m a 4 * den C m t + num C m a t * den C m 4) ≤
    (C (a+1) 2 + C b 2) * den C m 4 * den C m t

instance (C : ℕ → ℕ → ℕ) (m a : ℕ) : Decidable (comparison C m a) := by
  unfold comparison
  infer_instance

def row (m : ℕ) : Bool :=
  let start := (m+2)/4
  (List.range ((m-2)/2 + 1 - start)).all fun i =>
    decide (comparison bin m (start+i))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem rows : (List.range 123).all (fun n => row (n+6)) = true := by
  decide +kernel

theorem finite_check {m a : ℕ} (hm : 6 ≤ m) (hM : m ≤ 128)
    (hlo : m-1 ≤ 4*a) (hhi : 2*a ≤ m-2) : comparison Nat.choose m a := by
  have h := List.all_eq_true.mp rows (m-6) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hm] at h
  have h' := List.all_eq_true.mp h (a-(m+2)/4) (List.mem_range.mpr (by omega))
  have e : (m+2)/4 + (a-(m+2)/4) = a := by omega
  have h'' := of_decide_eq_true h'
  rw [e, bin_eq] at h''
  exact h''

#print axioms finite_check
end Dense
end P12X
