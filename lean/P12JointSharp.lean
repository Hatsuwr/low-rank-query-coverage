module

public import P12Joint
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ComplexOrder
namespace P12Joint


/-! Sharpness over masks for low-rank exact coverage alone.
We use two batches, a cross-part test followed by either all entries or
a dummy query. Each batch can be expanded to a finite list of entries.
The tape is none for full inspection and some i for a uniform guess. -/

section Lottery
variable {I : Type*} [Fintype I] [MeasurableSpace (Option I)]
  [MeasurableSingletonClass (Option I)]

def weight (p : ℝ) : Option I → ℝ
  | none => 1 - p
  | some _ => p / Fintype.card I

def lottery (p : ℝ) : Measure (Option I) :=
  ∑ i : Option I, ENNReal.ofReal (weight p i) • Measure.dirac i

variable {p : ℝ}

omit [MeasurableSpace (Option I)] [MeasurableSingletonClass (Option I)] in
theorem weight_nonneg (lo : 0 ≤ p) (hi : p ≤ 1) (x : Option I) : 0 ≤ weight p x := by
  cases x
  · exact sub_nonneg.mpr hi
  · exact div_nonneg lo (Nat.cast_nonneg _)

theorem lottery_singleton (lo : 0 ≤ p) (hi : p ≤ 1) (x : Option I) :
    (lottery p).real {x} = weight p x := by
  classical
  rw [Measure.real, lottery, sum_apply, Finset.sum_eq_single x]
  · simp [ENNReal.toReal_ofReal (weight_nonneg lo hi x)]
  · intro y _ ne
    simp [ne]
  · simp

variable [Nonempty I]

theorem lottery_probability (lo : 0 ≤ p) (hi : p ≤ 1) :
    IsProbabilityMeasure (lottery p : Measure (Option I)) := by
  constructor
  rw [lottery, sum_apply]
  simp only [smul_apply, Measure.dirac_apply, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => weight_nonneg lo hi i), Fintype.sum_option]
  have hc : (Fintype.card I : ℝ) ≠ 0 := by positivity
  simp only [weight, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_div_cancel₀ _ hc, sub_add_cancel, ENNReal.ofReal_one]

end Lottery


section Batches
variable {V K I : Type*} [Fintype V] [Field K]

def Clean (G : V → V → Prop) (B : Matrix V V K) : Prop :=
  ∀ i j, G i j → B i j = 0

open Classical in
def batch (G : V → V → Prop) (r : ℕ) (guess : I → Option (Matrix V V K)) :
    Design (Option I) V K (Option Bool) (Option (Matrix V V K)) where
  reads
    | none => G
    | some true => fun _ _ => True
    | some false => fun _ _ => False
  ask ω
    | [] => none
    | b :: _ => some (b.isSome || ω.isNone)
  reply B
    | none => if Clean G B then none else some 0
    | some true => some B
    | some false => none
  decode ω
    | some B :: _ => if B.rank ≤ r then some B else none
    | _ => ω.bind guess
  locality := by
    intro B C q h
    match q with
    | none =>
      have e : Clean G B ↔ Clean G C := by
        constructor
        · exact fun t i j hg => (h i j hg).symm.trans (t i j hg)
        · exact fun t i j hg => (h i j hg).trans (t i j hg)
      simp only [e]
    | some true =>
      have e : B = C := Matrix.ext (fun i j => h i j trivial)
      rw [e]
    | some false => rfl

variable (G : V → V → Prop) (r : ℕ) (guess : I → Option (Matrix V V K))

omit [Fintype V] in
theorem batch_success {B : Matrix V V K} (hr : B.rank ≤ r) (ω : Option I)
    (ok : ω = none ∨ ¬ Clean G B ∨ ω.bind guess = some B) :
    ω ∈ (batch G r guess).toRule.exactOn 2 B := by
  classical
  cases ω with
  | none =>
    by_cases h : Clean G B <;> simp [batch, Rule.exactOn, Rule.history, h, hr]
  | some i =>
    by_cases h : Clean G B
    · simp [h] at ok
      simp [batch, Rule.exactOn, Rule.history, h, ok]
    · simp [batch, Rule.exactOn, Rule.history, h, hr]

variable [DecidableEq V] [Fintype I] [Nonempty I]
  [MeasurableSpace (Option I)] [MeasurableSingletonClass (Option I)]

omit [Fintype V] in
theorem batch_zero_mass (d : V → K) (loop : ∀ i, ¬ G i i)
    (gap : ∃ i j, i ≠ j ∧ ¬ G i j) {p : ℝ} (lo : 0 ≤ p) (hi : p ≤ 1) :
    (lottery p).real ((batch G r guess).zeroEvent G d 2) = p := by
  classical
  have hd : Clean G (Matrix.diagonal d) := by
    intro i j h
    exact Matrix.diagonal_apply_ne _ (by rintro rfl; exact loop i h)
  have eq : (batch G r guess).zeroEvent G d 2 = ({none} : Set (Option I))ᶜ := by
    ext ω
    change (∀ t < 2, _ ∈ _) ↔ ω ∈ ({none} : Set (Option I))ᶜ
    cases ω with
    | none =>
      obtain ⟨i,j,ne,miss⟩ := gap
      constructor
      · intro h
        have test := h 1 (by decide)
        simp only [Design.allowed, Set.mem_ofPred_eq, batch, Rule.history, hd, ite_true] at test
        exact False.elim (miss (test i j trivial ne))
      · simp
    | some i =>
      constructor
      · simp
      · intro _ t ht
        have casesT : t = 0 ∨ t = 1 := by omega
        rcases casesT with rfl | rfl
        · exact fun _ _ hg _ => hg
        · simp [Design.allowed, batch, Rule.history, hd]
  let _ := lottery_probability (I := I) lo hi
  rw [eq, probReal_compl_eq_one_sub (measurableSet_singleton _),
    lottery_singleton lo hi, weight, sub_sub_cancel]

variable [StarRing K] [PartialOrder K]

omit [Fintype V] [DecidableEq V] in
theorem batch_coverage (d : V → K) (γ : ℝ) {p : ℝ} (lo : 0 ≤ p) (hi : p ≤ 1)
    (hg : γ ≤ 1)
    (condition : ∀ B : Matrix V V K, B.PosSemidef → B.rank ≤ r →
      (∀ i, B i i = d i) → Clean G B →
      γ ≤ 1 - p ∨ (γ ≤ 1 - p + p / Fintype.card I ∧ ∃ i, guess i = some B)) :
    (batch G r guess).covers (lottery p) d r 2 γ := by
  let _ := lottery_probability (I := I) lo hi
  intro B psd hr diag
  refine ⟨(Set.toFinite _).measurableSet, ?_⟩
  let E := (batch G r guess).toRule.exactOn 2 B
  have noneSucceeds : none ∈ E := batch_success G r guess hr _ (Or.inl rfl)
  by_cases clean : Clean G B
  · rcases condition B psd hr diag clean with small | ⟨win,i,gi⟩
    · apply le_trans _ (measureReal_mono (Set.singleton_subset_iff.mpr noneSucceeds))
      rw [lottery_singleton lo hi]
      exact small
    · have get : some i ∈ E := batch_success G r guess hr _ (Or.inr (Or.inr gi))
      have sub : ({none} ∪ {some i} : Set (Option I)) ⊆ E :=
        Set.union_subset (Set.singleton_subset_iff.mpr noneSucceeds)
          (Set.singleton_subset_iff.mpr get)
      apply le_trans _ (measureReal_mono sub)
      rw [measureReal_union (by simp) (measurableSet_singleton _), lottery_singleton lo hi,
        lottery_singleton lo hi]
      exact win
  · have all : Set.univ ⊆ E := fun ω _ => batch_success G r guess hr ω (Or.inr (Or.inl clean))
    exact hg.trans (probReal_univ.symm.le.trans (measureReal_mono all))

end Batches


section Partitions
variable {A F : Type*} [Fintype A] [Fintype F]

/-- One distinguished vertex per part, with any remaining vertices assigned
to parts by a map g. -/
def part (g : F → A) : A ⊕ F → A := Sum.elim id g

def cross (g : F → A) (i j : A ⊕ F) : Prop := part g i ≠ part g j

omit [Fintype A] [Fintype F] in
theorem missing_pair [Nonempty F] (g : F → A) : ∃ i j, i ≠ j ∧ ¬ cross g i j := by
  obtain ⟨u⟩ := ‹Nonempty F›
  exact ⟨Sum.inl (g u), Sum.inr u, Sum.inl_ne_inr, fun h => h rfl⟩

theorem partition_completion {K : Type*} [Field K] [StarRing K] [PartialOrder K]
    [StarOrderedRing K] (g : F → A) (d z : A ⊕ F → K)
    (unit : ∀ i, star (z i) * z i = d i) :
    ∃ B : Matrix (A ⊕ F) (A ⊕ F) K, B.PosSemidef ∧ B.rank ≤ Fintype.card A ∧
      (∀ i, B i i = d i) ∧ Clean (cross g) B := by
  classical
  let W : Matrix A (A ⊕ F) K := fun a i => if part g i = a then z i else 0
  refine ⟨W.conjTranspose * W, Matrix.posSemidef_conjTranspose_mul_self W,
    (Matrix.rank_mul_le_right _ _).trans W.rank_le_card_height, ?_, ?_⟩
  · intro i
    rw [Matrix.mul_apply, Finset.sum_eq_single (part g i)]
    · rw [Matrix.conjTranspose_apply]
      simp [W, unit]
    · intro j _ h
      simp [W, Ne.symm h]
    · simp
  · intro i j h
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro a _
    by_cases e : part g i = a
    · have h' : part g j ≠ a := fun t => h (e.trans t.symm)
      simp [W, h']
    · rw [Matrix.conjTranspose_apply]
      simp [W, e]

variable (g : F → A) (B : Matrix (A ⊕ F) (A ⊕ F) ℝ)

/-- Under the rank cap, one anchor column per part spans all columns. -/
theorem anchor_span (diag : ∀ i, B i i ≠ 0) (clean : Clean (cross g) B)
    (rank : B.rank ≤ Fintype.card A) :
    Submodule.span ℝ (Set.range (B.col ∘ Sum.inl)) =
      Submodule.span ℝ (Set.range B.col) := by
  have indep : LinearIndependent ℝ (B.col ∘ Sum.inl) := by
    rw [Fintype.linearIndependent_iff]
    intro w hw i
    have eq := congrFun hw (Sum.inl i)
    rw [Finset.sum_apply, Finset.sum_eq_single i] at eq
    · exact (mul_eq_zero.mp (show w i * B (Sum.inl i) (Sum.inl i) = 0 from eq)).resolve_right
        (diag _)
    · intro j _ ne
      have h : B (Sum.inl i) (Sum.inl j) = 0 := clean _ _ (Ne.symm ne)
      simp [h]
    · simp
  apply Submodule.eq_of_le_of_finrank_le (Submodule.span_mono (Set.range_comp_subset_range _ _))
  rw [Matrix.finrank_span_range_col, finrank_span_eq_card indep]
  exact rank

theorem anchor_relation (diag : ∀ i, B i i ≠ 0) (clean : Clean (cross g) B)
    (rank : B.rank ≤ Fintype.card A) (i j : A ⊕ F) :
    B i j * B (Sum.inl (part g i)) (Sum.inl (part g i)) =
      B (Sum.inl (part g i)) j * B i (Sum.inl (part g i)) := by
  let a : A ⊕ F := Sum.inl (part g i)
  have mem : B.col j ∈ Submodule.span ℝ (Set.range (B.col ∘ Sum.inl)) := by
    rw [anchor_span g B diag clean rank]
    exact Submodule.subset_span ⟨_, rfl⟩
  apply Submodule.span_induction (p := fun x _ => x i * B a a = x a * B i a)
    _ _ _ _ mem
  · rintro x ⟨b,rfl⟩
    change B i (Sum.inl b) * B a a = B a (Sum.inl b) * B i a
    by_cases hb : part g i = b
    · rw [← hb]; exact mul_comm _ _
    · rw [clean i (Sum.inl b) hb, clean a (Sum.inl b) hb, zero_mul, zero_mul]
  · simp
  · intro u v _ _ hu hv
    simp [add_mul, hu, hv]
  · intro c u _ hu
    simp [mul_assoc, hu]

def signCode (g : F → A) (B : Matrix (A ⊕ F) (A ⊕ F) ℝ) (u : F) : Bool :=
  decide (0 ≤ B (Sum.inr u) (Sum.inl (g u)))

def feasible (g : F → A) (d : A ⊕ F → ℝ) : Set (Matrix (A ⊕ F) (A ⊕ F) ℝ) :=
  {B | B.PosSemidef ∧ B.rank ≤ Fintype.card A ∧ (∀ i, B i i = d i) ∧ Clean (cross g) B}


theorem signCode_injective (d : A ⊕ F → ℝ) (hd : ∀ i, d i ≠ 0) :
    Set.InjOn (signCode g) (feasible g d) := by
  intro X hx Y hy same
  obtain ⟨px,rx,dx,cx⟩ := hx
  obtain ⟨py,ry,dy,cy⟩ := hy
  have sx := anchor_relation g X (fun i => (dx i).symm ▸ hd i) cx rx
  have sy := anchor_relation g Y (fun i => (dy i).symm ▸ hd i) cy ry
  have tx (i j) : X i j = X j i := by simpa using px.isHermitian.apply j i
  have ty (i j) : Y i j = Y j i := by simpa using py.isHermitian.apply j i
  have first (i : A ⊕ F) : X i (Sum.inl (part g i)) = Y i (Sum.inl (part g i)) := by
    cases i with
    | inl a => exact (dx (Sum.inl a)).trans (dy _).symm
    | inr u =>
      let i : A ⊕ F := Sum.inr u
      let j : A ⊕ F := Sum.inl (part g i)
      have hx' : X i j ^ 2 = d i * d j := by
        rw [sq, ← dx i, ← dx j, sx i i, tx j i]
      have hy' : Y i j ^ 2 = d i * d j := by
        rw [sq, ← dy i, ← dy j, sy i i, ty j i]
      have hsign : 0 ≤ X i j ↔ 0 ≤ Y i j := by
        have e := congrFun same u
        simp only [signCode, decide_eq_decide] at e
        exact e
      change X i j = Y i j
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hx'.trans hy'.symm) with e | e
      · exact e
      · by_cases h : 0 ≤ X i j
        · linarith [hsign.mp h]
        · have hn : ¬ 0 ≤ Y i j := mt hsign.mpr h
          linarith
  apply Matrix.ext
  intro i j
  by_cases e : part g i = part g j
  · apply mul_right_cancel₀ (hd (Sum.inl (part g i)))
    have ex := sx i j
    have ey := sy i j
    rw [dx] at ex
    rw [dy] at ey
    rw [ex, ey, first i, tx _ j, ty _ j, e, first j]
  · rw [cx i j e, cy i j e]

open Classical in
def signGuess (g : F → A) (d : A ⊕ F → ℝ) (b : F → Bool) :
    Option (Matrix (A ⊕ F) (A ⊕ F) ℝ) :=
  if h : ∃ B ∈ feasible g d, signCode g B = b then some h.choose else none

theorem signGuess_correct (d : A ⊕ F → ℝ) (hd : ∀ i, d i ≠ 0)
    (h : B ∈ feasible g d) : signGuess g d (signCode g B) = some B := by
  have ex : ∃ C ∈ feasible g d, signCode g C = signCode g B := ⟨B,h,rfl⟩
  rw [signGuess, dite_eq_left ex, signCode_injective g d hd ex.choose_spec.1 h ex.choose_spec.2]

end Partitions


/-- Sharpness uses full exact recovery on the promised family at rate γ,
with no cost bound and no separate service constraint on the diagonal. -/
def Attains {V K I : Type*} [Field K] [StarRing K] [PartialOrder K] [DecidableEq V]
    [MeasurableSpace (Option I)] (G : V → V → Prop) (r : ℕ) (d : V → K)
    (γ p : ℝ) (μ : Measure (Option I))
    (P : Design (Option I) V K (Option Bool) (Option (Matrix V V K))) : Prop :=
  IsProbabilityMeasure μ ∧ MeasurableSet (P.zeroEvent G d 2) ∧
    μ.real (P.zeroEvent G d 2) = p ∧ P.covers μ d r 2 γ ∧
    ∃ B : Matrix V V K, B.PosSemidef ∧ B.rank ≤ r ∧ (∀ i, B i i = d i) ∧ Clean G B

section Sharpness
local instance tapeSpace (I : Type*) : MeasurableSpace (Option I) := ⊤
local instance tapeAtoms (I : Type*) : MeasurableSingletonClass (Option I) := ⟨fun _ => trivial⟩
variable {A F : Type*} [Fintype A] [Fintype F] [Nonempty F] [DecidableEq A] [DecidableEq F]

/-- Attainment of the real bound with card A parts and card F free vertices. -/
theorem sharp_real (g : F → A)
    (d : A ⊕ F → ℝ) (hd : ∀ i, 0 < d i) (γ : ℝ) (hg : γ ≤ 1) :
    let p := min 1 ((1 - γ) / (1 - 1 / (2 : ℝ)^Fintype.card F))
    Attains (cross g) (Fintype.card A) d γ p (lottery p)
      (batch (cross g) (Fintype.card A) (signGuess g d)) := by
  intro p
  have hp : 1 < (2 : ℝ)^Fintype.card F :=
    one_lt_pow₀ (by norm_num) Fintype.card_pos.ne'
  have den : (0 : ℝ) < 1 - 1 / 2^Fintype.card F :=
    sub_pos.mpr ((div_lt_one (by positivity : (0 : ℝ) < 2^Fintype.card F)).mpr hp)
  have lo : 0 ≤ p := le_min zero_le_one (div_nonneg (sub_nonneg.mpr hg) den.le)
  have hi : p ≤ 1 := min_le_left _ _
  refine ⟨lottery_probability lo hi, (Set.toFinite _).measurableSet,
    batch_zero_mass _ _ _ d (fun _ h => h rfl) (missing_pair g) lo hi,
    batch_coverage _ _ _ d γ lo hi hg ?_, ?_⟩
  · intro B hB hr hdB clean
    refine Or.inr ⟨?_, signCode g B, signGuess_correct g B d (fun i => (hd i).ne')
      ⟨hB,hr,hdB,clean⟩⟩
    rw [Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
    have h : p * (1 - 1 / 2^Fintype.card F) ≤ 1 - γ :=
      (le_div_iff₀ den).mp (min_le_right _ _)
    rw [mul_sub, mul_one, ← mul_div_assoc, mul_one] at h
    linarith
  · exact partition_completion g d (fun i => Real.sqrt (d i))
      (fun i => by simpa [sq] using Real.sq_sqrt (hd i).le)

/-- Attainment of the complex bound. The unqueried branch abstains. -/
theorem sharp_complex
    (g : F → A) (d : A ⊕ F → ℝ) (hd : ∀ i, 0 < d i)
    (γ : ℝ) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    Attains (cross g) (Fintype.card A) (fun i => (d i : ℂ)) γ (1 - γ)
      (lottery (I := Unit) (1 - γ)) (batch (cross g) (Fintype.card A) (fun _ => none)) := by
  have lo := sub_nonneg.mpr h1
  have hi : 1 - γ ≤ 1 := sub_le_self _ h0
  refine ⟨lottery_probability lo hi, (Set.toFinite _).measurableSet,
    batch_zero_mass _ _ _ _ (fun _ h => h rfl) (missing_pair g) lo hi,
    batch_coverage _ _ _ _ γ lo hi h1 (fun _ _ _ _ _ => Or.inl (by linarith)), ?_⟩
  refine partition_completion g _ (fun i => (Real.sqrt (d i) : ℂ)) (fun i => ?_)
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq, Real.sq_sqrt (hd i).le]

end Sharpness

end P12Joint
