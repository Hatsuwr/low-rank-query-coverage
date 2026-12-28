module

public import P12S.Factorial
public import P12S.Chord

@[expose] public section

/-! Count the ambiguity of binary signs directly. Each admissible
labelling is constant on components, so the denominator in signLoss
counts two possibilities per component, including isolated vertices. -/
noncomputable section
namespace P12S
open Finset

variable {ι α : Type*} [Fintype ι] [DecidableEq ι]

def signature (S : Finset (ι × ι)) (f : ι → Bool) (z : ↥S) : Bool :=
  f z.val.1 ^^ f z.val.2

def labels (S : Finset (ι × ι)) := {f : ι → Bool // ∀ z : ↥S, f z.val.1 = f z.val.2}

instance (S : Finset (ι × ι)) : Fintype (labels S) := by
  unfold labels
  infer_instance

theorem at_least_two (S : Finset (ι × ι)) (h : Nonempty ι) :
    2 ≤ Fintype.card (labels S) := by
  let c : Bool → labels S := fun b => ⟨fun _ => b, fun _ => rfl⟩
  let i := Classical.choice h
  have inj : Function.Injective c := fun _ _ e =>
    congrArg (fun z : labels S => z.val i) e
  simpa using Fintype.card_le_of_injective c inj

theorem signature_count (S : Finset (ι × ι)) :
    2^Fintype.card ι ≤ 2^S.card * Fintype.card (labels S) := by
  classical
  let sec (y : ↥S → Bool) : ι → Bool :=
    if h : ∃ f, signature S f = y then Classical.choose h else fun _ => false
  have good (f : ι → Bool) : signature S (sec (signature S f)) = signature S f := by
    have h : ∃ g, signature S g = signature S f := ⟨f,rfl⟩
    unfold sec
    rw [dite_eq_left h]
    exact Classical.choose_spec h
  have flip (a b c d : Bool) (h : (a ^^ b) = (c ^^ d)) : (c ^^ a) = (d ^^ b) := by
    revert h
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  let residual (f : ι → Bool) : labels S :=
    ⟨fun i => f i ^^ sec (signature S f) i, fun z =>
      flip _ _ _ _ (congrFun (good f) z)⟩
  let code (f : ι → Bool) := (signature S f, residual f)
  have inj : Function.Injective code := by
    intro f g h
    have he : signature S f = signature S g := congrArg Prod.fst h
    funext i
    have e := congrArg (fun z : (↥S → Bool) × labels S => z.2.val i) h
    change (f i ^^ sec (signature S f) i) = (g i ^^ sec (signature S g) i) at e
    rw [he] at e
    have cancel (a b c : Bool) (p : (a ^^ c) = (b ^^ c)) : a = b := by
      revert p
      cases a <;> cases b <;> cases c <;> decide
    exact cancel _ _ _ e
  simpa only [Fintype.card_fun,Fintype.card_prod,Fintype.card_bool,
    Fintype.card_coe] using Fintype.card_le_of_injective code inj

def signLoss (S : Finset (ι × ι)) : ℝ := 1 - 2 / Fintype.card (labels S)

theorem sign_bound (S : Finset (ι × ι)) {n : ℕ} (size : Fintype.card ι = n+2) :
    loss n (min S.card (n+1)) ≤ signLoss S := by
  have k := at_least_two S (Fintype.card_pos_iff.mp (by omega))
  have p : (0:ℝ) < Fintype.card (labels S) := by exact_mod_cast (by omega :
    0 < Fintype.card (labels S))
  have b : (2:ℝ)^(n+2) ≤ 2^(min S.card (n+1))*Fintype.card (labels S) := by
    rcases le_total S.card (n+1) with h|h
    · rw [min_eq_left h]
      have e := signature_count S
      rw [size] at e
      exact_mod_cast e
    · rw [min_eq_right h,pow_succ]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast k) (by positivity)
  unfold loss signLoss
  apply sub_le_sub_left
  rw [div_le_div_iff₀ p (by positivity),mul_comm 2]
  rw [pow_succ] at b
  exact b

end P12S