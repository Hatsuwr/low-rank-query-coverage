module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Tactic.LinearCombination
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory
open scoped Function
noncomputable section
namespace P12Joint

/-! Section 4, a bound on zero observations. An adaptive rule is deterministic
once its random tape is fixed. A query can encode a column, an individual entry
or a dummy query padding a path after it has stopped. The history below lists
replies in reverse chronological order. Abstention is represented by none. -/

variable {Ω X Q Y : Type*}

/-- The oracle rule, random tape and decoder have no finiteness restrictions. -/
structure Rule (Ω X Q Y : Type*) where
  ask : Ω → List Y → Q
  reply : X → Q → Y
  decode : Ω → List Y → Option X

namespace Rule

def history (R : Rule Ω X Q Y) (A : X) (ω : Ω) : ℕ → List Y
  | 0 => []
  | t+1 => let u := R.history A ω t
           R.reply A (R.ask ω u) :: u

/-- The reference execution only uses allowed queries, regardless of issuance. -/
def stays (R : Rule Ω X Q Y) (D : X) (G : Set Q) (T : ℕ) : Set Ω :=
  {ω | ∀ t < T, R.ask ω (R.history D ω t) ∈ G}

def exactOn (R : Rule Ω X Q Y) (T : ℕ) (A : X) : Set Ω :=
  {ω | R.decode ω (R.history A ω T) = some A}

theorem same_history (R : Rule Ω X Q Y) {D A : X} {G : Set Q} {T : ℕ} {ω : Ω}
    (agree : ∀ q ∈ G, R.reply A q = R.reply D q) (h : ω ∈ R.stays D G T) :
    R.history A ω T = R.history D ω T := by
  induction T with
  | zero => rfl
  | succ t ih =>
    have lower : ω ∈ R.stays D G t := fun s hs => h s (Nat.lt_succ_of_lt hs)
    simp only [history, ih lower, agree _ (h t (Nat.lt_succ_self _))]

theorem unique_on_match (R : Rule Ω X Q Y) {D A B : X} {G : Set Q} {T : ℕ} {ω : Ω}
    (ha : ∀ q ∈ G, R.reply A q = R.reply D q)
    (hb : ∀ q ∈ G, R.reply B q = R.reply D q)
    (h : ω ∈ R.stays D G T)
    (sa : ω ∈ R.exactOn T A) (sb : ω ∈ R.exactOn T B) : A = B := by
  change R.decode _ _ = some _ at sa sb
  rw [R.same_history ha h] at sa
  rw [R.same_history hb h] at sb
  exact Option.some.inj (sa.symm.trans sb)

end Rule

variable [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Disjoint successful guesses on a common event cost one shared mass.
The bound uses the actual probability measure on tapes, not a uniform proxy. -/
theorem shared_mass {ι : Type*} [Fintype ι] (E : Set Ω) (S : ι → Set Ω) (γ : ℝ)
    (he : MeasurableSet E) (hs : ∀ i, MeasurableSet (S i))
    (cover : ∀ i, γ ≤ μ.real (S i))
    (unique : ∀ i j, ∀ ω ∈ E, ω ∈ S i → ω ∈ S j → i = j) :
    (Fintype.card ι : ℝ) * (γ - (1 - μ.real E)) ≤ μ.real E := by
  let good (i : ι) := S i ∩ E
  have dis : Pairwise (Disjoint on good) := by
    intro i j hne
    apply Set.disjoint_left.mpr
    intro ω hi hj
    exact hne (unique i j ω hi.2 hi.1 hj.1)
  have lower (i : ι) : γ - (1 - μ.real E) ≤ μ.real (good i) := by
    have sub : S i ⊆ good i ∪ Eᶜ := by
      intro ω hi
      by_cases h : ω ∈ E
      · exact Or.inl ⟨hi,h⟩
      · exact Or.inr h
    have bound := (cover i).trans ((measureReal_mono (μ := μ) sub).trans
      (measureReal_union_le (μ := μ) (good i) Eᶜ))
    rw [probReal_compl_eq_one_sub he] at bound
    exact sub_le_iff_le_add.mpr bound
  calc
    _ = ∑ _ : ι, (γ - (1 - μ.real E)) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ∑ i, μ.real (good i) := Finset.sum_le_sum (fun i _ => lower i)
    _ = μ.real (⋃ i, good i) :=
      (measureReal_iUnion_fintype dis (fun i => (hs i).inter he)).symm
    _ ≤ _ := measureReal_mono (Set.iUnion_subset fun _ => Set.inter_subset_right)

/-- The finite-completion inequality, with the adaptive execution made explicit. -/
theorem completion_bound {ι : Type*} [Fintype ι] (R : Rule Ω X Q Y)
    (D : X) (G : Set Q) (T : ℕ) (γ : ℝ) (A : ι → X)
    (inj : Function.Injective A) (agree : ∀ i, ∀ q ∈ G, R.reply (A i) q = R.reply D q)
    (he : MeasurableSet (R.stays D G T)) (hs : ∀ i, MeasurableSet (R.exactOn T (A i)))
    (cover : ∀ i, γ ≤ μ.real (R.exactOn T (A i))) :
    (Fintype.card ι : ℝ) * (γ - (1 - μ.real (R.stays D G T))) ≤ μ.real (R.stays D G T) :=
  shared_mass μ _ _ γ he hs cover fun i j _ hw hi hj =>
    inj (R.unique_on_match (agree i) (agree j) hw hi hj)

/-- Real bound for a family with one free sign per unanchored vertex. -/
theorem sign_bound {d : ℕ} (hd : d ≠ 0) (R : Rule Ω X Q Y)
    (D : X) (G : Set Q) (T : ℕ) (γ : ℝ) (A : (Fin d → Bool) → X)
    (inj : Function.Injective A) (agree : ∀ i, ∀ q ∈ G, R.reply (A i) q = R.reply D q)
    (he : MeasurableSet (R.stays D G T)) (hs : ∀ i, MeasurableSet (R.exactOn T (A i)))
    (cover : ∀ i, γ ≤ μ.real (R.exactOn T (A i))) :
    μ.real (R.stays D G T) ≤ min 1 ((1 - γ) / (1 - 1 / 2^d)) := by
  have h := completion_bound μ R D G T γ A inj agree he hs cover
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at h
  have hp : 1 < (2 : ℝ)^d := one_lt_pow₀ (by norm_num) hd
  have hq : 0 < (2 : ℝ)^d := by positivity
  have den : (0 : ℝ) < 1 - 1 / 2^d := sub_pos.mpr ((div_lt_one hq).mpr hp)
  refine le_min measureReal_le_one ((le_div_iff₀ den).mpr ?_)
  apply (mul_le_mul_iff_left₀ hq).mp
  field_simp
  linarith

/-- Infinitely many pairwise distinct completions give the complex bound.
Only finite disjoint sums are needed, with no limit interchange on tapes. -/
theorem phase_bound (R : Rule Ω X Q Y)
    (D : X) (G : Set Q) (T : ℕ) (γ : ℝ) (A : ℕ → X)
    (inj : Function.Injective A) (agree : ∀ i, ∀ q ∈ G, R.reply (A i) q = R.reply D q)
    (he : MeasurableSet (R.stays D G T)) (hs : ∀ i, MeasurableSet (R.exactOn T (A i)))
    (cover : ∀ i, γ ≤ μ.real (R.exactOn T (A i))) :
    μ.real (R.stays D G T) ≤ 1 - γ := by
  by_contra! h
  have strict : 0 < γ - (1 - μ.real (R.stays D G T)) := by linarith
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt strict
  have lower := (div_lt_iff₀ (by positivity : (0 : ℝ) < n + 1)).mp hn
  have upper := completion_bound μ R D G T γ (fun i : Fin (n+1) => A i.val)
    (fun _ _ hij => Fin.ext (inj hij)) (fun i => agree i.val) he
    (fun i => hs i.val) (fun i => cover i.val)
  rw [Fintype.card_fin, Nat.cast_add, Nat.cast_one] at upper
  linarith [upper.trans measureReal_le_one]

/-! The rank hypothesis supplies the completion family. Choosing a basis of
columns gives an anchored set of size at most r. Every row has a nonzero
entry in an anchored column, since the diagonal is nonzero. This directly
distinguishes the free phases without counting connected components. -/

section Matrices
variable {V K : Type*} [Fintype V] [Field K]

theorem free_coordinates (A : Matrix V V K) {r : ℕ} (hr : A.rank ≤ r)
    (hd : ∀ i, A i i ≠ 0) :
    ∃ f : Fin (Fintype.card V - r) ↪ V, ∀ i, ∃ j ∉ Set.range f, A (f i) j ≠ 0 := by
  classical
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' K A.col
  let _ := Fintype.ofInjective a ha
  have size : Fintype.card (Set.range a) ≤ r := by
    rw [← Fintype.card_congr (Equiv.ofInjective a ha), ← finrank_span_eq_card hli,
      hsp, Matrix.finrank_span_range_col]
    exact hr
  have fits : Fintype.card (Fin (Fintype.card V - r)) ≤ Fintype.card ↥((Set.range a)ᶜ) := by
    rw [Fintype.card_fin, Fintype.card_compl_set]
    exact Nat.sub_le_sub_left size _
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le fits
  let f : Fin (Fintype.card V - r) ↪ V :=
    ⟨fun i => (e i).val, fun _ _ h => e.injective (Subtype.ext h)⟩
  refine ⟨f, fun i => ?_⟩
  by_contra! he
  have hrow (k : κ) : A (f i) (a k) = 0 := by
    apply he
    rintro ⟨u,hu⟩
    exact (e u).property ⟨k,hu.symm⟩
  have mem : A.col (f i) ∈ Submodule.span K (Set.range (A.col ∘ a)) := by
    rw [hsp]
    exact Submodule.subset_span ⟨_, rfl⟩
  apply hd (f i)
  exact Submodule.span_induction (p := fun x _ => x (f i) = 0)
    (fun x hx => by obtain ⟨k,rfl⟩ := hx; exact hrow k)
    rfl (fun x y _ _ hx hy => by simp [hx,hy])
    (fun c x _ hx => by simp [hx]) mem

variable [DecidableEq V] [StarRing K] {d : ℕ}

def twist (A : Matrix V V K) (f : Fin d ↪ V) (z : Fin d → K) : Matrix V V K :=
  let U := Matrix.diagonal (Function.extend f z (fun _ => 1))
  U.conjTranspose * A * U

theorem twist_apply (A : Matrix V V K) (f : Fin d ↪ V) (z : Fin d → K) (i j : V) :
    twist A f z i j = star (Function.extend f z (fun _ => 1) i) * A i j *
      Function.extend f z (fun _ => 1) j := by
  unfold twist
  rw [Matrix.mul_diagonal, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul]
  rfl

theorem twist_injective (A : Matrix V V K) (f : Fin d ↪ V)
    (anchor : ∀ i, ∃ j ∉ Set.range f, A (f i) j ≠ 0) :
    Function.Injective (twist A f) := by
  intro z w h
  funext i
  obtain ⟨j,hj,hij⟩ := anchor i
  have entry := congrArg (fun B : Matrix V V K => B (f i) j) h
  simp only [twist_apply, f.injective.extend_apply,
    Function.extend_apply' _ _ j hj, mul_one] at entry
  exact star_injective (mul_right_cancel₀ hij entry)

variable [PartialOrder K]

/-- Validity of a low-rank completion and its zero pattern. -/
structure Matches (A B : Matrix V V K) (r : ℕ) : Prop where
  psd : B.PosSemidef
  rank : B.rank ≤ r
  diag : ∀ i, B i i = A i i
  zeros : ∀ i j, A i j = 0 → B i j = 0

theorem twist_matches (A : Matrix V V K) {r : ℕ} (ha : A.PosSemidef)
    (hr : A.rank ≤ r) (f : Fin d ↪ V) (z : Fin d → K) (hz : ∀ i, star (z i) * z i = 1) :
    Matches A (twist A f z) r := by
  let u := Function.extend f z (fun _ => 1)
  let U := Matrix.diagonal u
  have hu (i : V) : star (u i) * u i = 1 := by
    by_cases hi : i ∈ Set.range f
    · obtain ⟨a,rfl⟩ := hi
      simpa only [u, f.injective.extend_apply] using hz a
    · simp only [u, Function.extend_apply' _ _ i hi, star_one, one_mul]
  refine ⟨ha.conjTranspose_mul_mul_same U, ?_, ?_, ?_⟩
  · exact (Matrix.rank_mul_le_left (U.conjTranspose * A) U).trans
      ((Matrix.rank_mul_le_right U.conjTranspose A).trans hr)
  · intro i
    rw [twist_apply, mul_right_comm, hu i, one_mul]
  · intro i j h
    rw [twist_apply, h, mul_zero, zero_mul]

end Matrices

open scoped ComplexOrder

/-- An explicit infinite sequence of unit complex numbers. -/
def phase (n : ℕ) : ℂ := ((n : ℂ) + Complex.I) / ((n : ℂ) - Complex.I)

theorem phase_den (n : ℕ) : (n : ℂ) - Complex.I ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  norm_num at this

theorem phase_unit (n : ℕ) : star (phase n) * phase n = 1 := by
  have h : (n : ℂ) + Complex.I ≠ 0 := by
    intro e
    have := congrArg Complex.im e
    norm_num at this
  unfold phase
  rw [Complex.star_def, map_div₀, map_add, map_sub, Complex.conj_I, map_natCast,
    sub_neg_eq_add, ← sub_eq_add_neg, div_mul_div_cancel₀ h, div_self (phase_den n)]

theorem phase_injective : Function.Injective phase := by
  intro m n e
  have h := (div_eq_div_iff (phase_den m) (phase_den n)).mp e
  apply Nat.cast_injective (R := ℂ)
  apply mul_right_cancel₀ (show (2 : ℂ) * Complex.I ≠ 0 by
    exact mul_ne_zero (by norm_num) Complex.I_ne_zero)
  linear_combination -h

section Masks
variable {V K : Type*} [Fintype V] [DecidableEq V] [Field K]

/-- A query sees specified matrix positions. The locality condition covers both
full column queries and single-entry queries, in any adaptive order. -/
structure Design (Ω V K Q Y : Type*) extends Rule Ω (Matrix V V K) Q Y where
  reads : Q → V → V → Prop
  locality : ∀ B C q, (∀ i j, reads q i j → B i j = C i j) → reply B q = reply C q

namespace Design

def allowed (P : Design Ω V K Q Y) (G : V → V → Prop) : Set Q :=
  {q | ∀ i j, P.reads q i j → i ≠ j → G i j}

def zeroEvent (P : Design Ω V K Q Y) (G : V → V → Prop) (d : V → K) (T : ℕ) : Set Ω :=
  P.toRule.stays (Matrix.diagonal d) (P.allowed G) T

variable [StarRing K] [PartialOrder K]

omit [MeasurableSpace Ω] [Fintype V] in
theorem replies (P : Design Ω V K Q Y) {G : V → V → Prop}
    {A B : Matrix V V K} {d : V → K} {r : ℕ}
    (hd : ∀ i, A i i = d i) (hg : ∀ i j, G i j → A i j = 0) (h : Matches A B r) :
    ∀ q ∈ P.allowed G, P.reply B q = P.reply (Matrix.diagonal d) q := by
  intro q hq
  apply P.locality
  intro i j hij
  by_cases eq : i = j
  · subst j
    rw [h.diag, hd, Matrix.diagonal_apply_eq]
  · rw [h.zeros _ _ (hg i j (hq i j hij eq)), Matrix.diagonal_apply_ne _ eq]

/-- Correct service is unconditional, including tapes ending in abstention. -/
def covers (P : Design Ω V K Q Y) (d : V → K) (r T : ℕ) (γ : ℝ) : Prop :=
  ∀ B : Matrix V V K, B.PosSemidef → B.rank ≤ r → (∀ i, B i i = d i) →
    MeasurableSet (P.toRule.exactOn T B) ∧ γ ≤ μ.real (P.toRule.exactOn T B)

omit [IsProbabilityMeasure μ] [Fintype V] [DecidableEq V] in
theorem covers.matched {P : Design Ω V K Q Y} {d : V → K} {r T : ℕ} {γ : ℝ}
    (cov : P.covers μ d r T γ) {A B : Matrix V V K}
    (hd : ∀ i, A i i = d i) (h : Matches A B r) :
    MeasurableSet (P.toRule.exactOn T B) ∧ γ ≤ μ.real (P.toRule.exactOn T B) :=
  cov B h.psd h.rank (fun i => (h.diag i).trans (hd i))

end Design

/-- Proposition 9, real upper bound. A single PSD completion suffices. -/
theorem zero_observations_real (P : Design Ω V ℝ Q Y)
    (G : V → V → Prop) (d : V → ℝ) (r T : ℕ) (γ : ℝ)
    (hr : r < Fintype.card V) (hd : ∀ i, d i ≠ 0)
    (cov : P.covers μ d r T γ) (he : MeasurableSet (P.zeroEvent G d T))
    (A : Matrix V V ℝ) (ha : A.PosSemidef) (rank : A.rank ≤ r)
    (diag : ∀ i, A i i = d i) (hg : ∀ i j, G i j → A i j = 0) :
    μ.real (P.zeroEvent G d T) ≤
      min 1 ((1 - γ) / (1 - 1 / 2^(Fintype.card V - r))) := by
  obtain ⟨f, hf⟩ := free_coordinates A rank (fun i => (diag i).symm ▸ hd i)
  let z (b : Fin (Fintype.card V - r) → Bool) := fun i => if b i then (1 : ℝ) else -1
  have inj : Function.Injective z := by
    intro a b hab
    funext i
    have h := congrFun hab i
    cases ha' : a i <;> cases hb' : b i <;> first | rfl | norm_num [z, ha', hb'] at h
  have valid b : Matches A (twist A f (z b)) r := by
    apply twist_matches A ha rank
    intro i
    cases eq : b i <;> simp [z, eq]
  refine sign_bound μ (Nat.sub_pos_of_lt hr).ne' P.toRule (Matrix.diagonal d) (P.allowed G)
    T γ (fun b => twist A f (z b)) ((twist_injective A f hf).comp inj)
    (fun b => P.replies diag hg (valid b)) he ?_ ?_
  · exact fun b => (Design.covers.matched μ cov diag (valid b)).1
  · exact fun b => (Design.covers.matched μ cov diag (valid b)).2

/-- Proposition 9, complex upper bound. The extra phases remove the finite
guessing term even when there is only one free coordinate. -/
theorem zero_observations_complex (P : Design Ω V ℂ Q Y)
    (G : V → V → Prop) (d : V → ℂ) (r T : ℕ) (γ : ℝ)
    (hr : r < Fintype.card V) (hd : ∀ i, d i ≠ 0)
    (cov : P.covers μ d r T γ) (he : MeasurableSet (P.zeroEvent G d T))
    (A : Matrix V V ℂ) (ha : A.PosSemidef) (rank : A.rank ≤ r)
    (diag : ∀ i, A i i = d i) (hg : ∀ i j, G i j → A i j = 0) :
    μ.real (P.zeroEvent G d T) ≤ 1 - γ := by
  obtain ⟨f, hf⟩ := free_coordinates A rank (fun i => (diag i).symm ▸ hd i)
  let z (n : ℕ) := fun _ : Fin (Fintype.card V - r) => phase n
  have inj : Function.Injective z := by
    intro m n h
    exact phase_injective (congrFun h ⟨0, Nat.sub_pos_of_lt hr⟩)
  have valid n : Matches A (twist A f (z n)) r :=
    twist_matches A ha rank f (z n) (fun _ => phase_unit n)
  refine phase_bound μ P.toRule (Matrix.diagonal d) (P.allowed G)
    T γ (fun n => twist A f (z n)) ((twist_injective A f hf).comp inj)
    (fun n => P.replies diag hg (valid n)) he ?_ ?_
  · exact fun n => (Design.covers.matched μ cov diag (valid n)).1
  · exact fun n => (Design.covers.matched μ cov diag (valid n)).2

end Masks

end P12Joint
