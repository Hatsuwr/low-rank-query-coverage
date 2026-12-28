module

public import P12F.Local
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! A cut means a complete bipartite graph, allowing one part to be empty. -/
namespace P12F
open Vertex

def IsCut (G : Graph) : Prop :=
  ∃ side : Vertex → Bool, ∀ x y, edge G x y = xor (side x) (side y)

theorem pen_zero_iff (G : Graph) : pen G = 0 ↔ IsCut G := by
  constructor
  · intro hp
    simp [pen, edge] at hp
    obtain ⟨⟨⟨⟨⟨p, q⟩, r⟩, s⟩, t⟩, u⟩ := hp
    have flip : ∀ i j k : Bool, i = (j != k) → k = xor i j := by decide
    refine ⟨edge G a, ?_⟩
    intro x y
    cases x <;> cases y <;> simp [edge, Bool.xor_comm] <;> exact flip _ _ _ (by assumption)
  · rintro ⟨f, hf⟩
    have hh : ∀ u v w : Bool, xor (xor u v) (xor u w) = xor v w := by decide
    simp [pen, hf, hh]

theorem pen_one_iff (G : Graph) : pen G = 1 ↔ ¬ IsCut G := by
  rw [← pen_zero_iff]
  unfold pen
  split <;> simp

noncomputable def loss (G : Graph) : ℝ := 1 - 1 / (2:ℝ)^(components G - 1)
noncomputable def baseTerm (G : Graph) : ℝ := 180 - 45*(j G : ℝ) + 15*(P G : ℝ) + R G

/-- The real inequality with penalty one on every noncut. -/
theorem five_loss (G : Graph) : baseTerm G + pen G ≤ 192 * loss G := by
  have hG : (2:ℝ)^(components G - 1) * (baseTerm G + pen G) ≤
      192*((2:ℝ)^(components G - 1)-1) := by
    unfold baseTerm
    exact_mod_cast five_integer G
  unfold loss
  field_simp
  linarith only [hG]

/-- Before the penalty, equality characterizes cuts exactly. -/
theorem tight_iff (G : Graph) : baseTerm G = 192 * loss G ↔ IsCut G := by
  constructor
  · intro ht
    by_contra hG
    have h := five_loss G
    rw [ht, (pen_one_iff G).mpr hG] at h
    norm_num at h
  · intro hcut
    have hG : (2:ℝ)^(components G - 1) * baseTerm G =
        192*((2:ℝ)^(components G - 1)-1) := by
      unfold baseTerm
      exact_mod_cast five_tight G ((pen_zero_iff G).mpr hcut)
    unfold loss
    field_simp
    linarith only [hG]

end P12F
