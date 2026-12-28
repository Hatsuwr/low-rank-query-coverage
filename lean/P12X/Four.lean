module

public import Mathlib.Logic.Relation
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! The four-row inequality for every undirected simple graph on the
ordered vertices a,b,c,d. Connectivity uses the reflexive transitive closure.
No connectedness or absence of isolates is assumed. -/
namespace P12X.Four
inductive Vertex where | a | b | c | d
deriving DecidableEq
open Vertex

def verts := [a,b,c,d]
theorem every (x : Vertex) : x ∈ verts := by cases x <;> decide

structure Graph where
  ab : Bool
  ac : Bool
  ad : Bool
  bc : Bool
  bd : Bool
  cd : Bool

def edge (G : Graph) : Vertex → Vertex → Bool
  | a,b | b,a => G.ab
  | a,c | c,a => G.ac
  | a,d | d,a => G.ad
  | b,c | c,b => G.bc
  | b,d | d,b => G.bd
  | c,d | d,c => G.cd
  | _,_ => false

theorem edge_comm (G : Graph) (x y : Vertex) : edge G x y = edge G y x := by
  cases x <;> cases y <;> rfl

theorem represents (e : Vertex → Vertex → Bool)
    (loop : ∀ x, e x x = false) (sym : ∀ x y, e x y = e y x) :
    ∃ G, edge G = e := by
  refine ⟨⟨e a b, e a c, e a d, e b c, e b d, e c d⟩, ?_⟩
  funext x y
  cases x <;> cases y <;> first | rfl | exact (loop _).symm | exact sym _ _

def connected (G : Graph) :=
  Relation.ReflTransGen fun x y => edge G x y = true

def path (G : Graph) (x : Vertex) : ℕ → Vertex → Bool
  | 0, y => decide (x = y)
  | n+1, y => decide (x = y) || verts.any fun z => path G x n z && edge G z y

theorem sound (G : Graph) (x : Vertex) {n : ℕ} {y : Vertex}
    (h : path G x n y = true) : connected G x y := by
  induction n generalizing y with
  | zero =>
    simp [path] at h
    cases h
    exact .refl
  | succ n ih =>
    simp only [path, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
      Bool.and_eq_true] at h
    rcases h with rfl | ⟨z, _, hz, he⟩
    · exact .refl
    · exact .tail (ih hz) he

def allGraphs (f : Graph → Bool) : Prop :=
  ∀ p q r s t u : Bool, f ⟨p,q,r,s,t,u⟩ = true

instance (f : Graph → Bool) : Decidable (allGraphs f) := by
  unfold allGraphs
  infer_instance

theorem instantiate (f : Graph → Bool) (h : allGraphs f) (G : Graph) :
    f G = true := by
  cases G
  exact h _ _ _ _ _ _

def stable (G : Graph) : Bool :=
  verts.all fun x => verts.all fun y => verts.all fun z =>
    !(edge G y z && path G x 3 y) || path G x 3 z

set_option maxHeartbeats 1500000 in
theorem stability : allGraphs stable := by decide +kernel

theorem path_iff (G : Graph) (x y : Vertex) :
    path G x 3 y = true ↔ connected G x y := by
  refine ⟨sound G x, ?_⟩
  intro h
  induction h with
  | refl => simp [path]
  | @tail y z _ he ih =>
    have H := instantiate stable stability G
    unfold stable at H
    have h1 := List.all_eq_true.mp H x (every _)
    have h2 := List.all_eq_true.mp h1 y (every _)
    have h3 := List.all_eq_true.mp h2 z (every _)
    change edge G y z = true at he
    simpa only [he, ih, Bool.and_self, Bool.not_true, Bool.false_or] using h3

/-- Count components by counting their first vertices in the order a,b,c,d. -/
def countFirst (r : Vertex → Vertex → Bool) : ℕ :=
  1 + (!r b a).toNat + (!(r c a || r c b)).toNat +
    (!(r d a || r d b || r d c)).toNat

open scoped Classical in
noncomputable def components (G : Graph) :=
  countFirst fun x y => decide (connected G x y)

def fastCount (G : Graph) := countFirst fun x y => path G x 3 y

theorem count_eq (G : Graph) : components G = fastCount G := by
  classical
  unfold components fastCount
  congr 1
  funext x y
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, path_iff]

def adj (G : Graph) (x y : Vertex) : ℤ := (edge G x y).toNat

def j (G : Graph) : ℤ :=
  adj G a b + adj G a c + adj G a d + adj G b c + adj G b d + adj G c d

def P (G : Graph) : ℤ :=
  adj G a b * adj G c d + adj G a c * adj G b d + adj G a d * adj G b c

def term (G : Graph) (u v w z : Vertex) : ℤ :=
  if edge G u v then 0 else (adj G u w - adj G v w) * (adj G u z - adj G v z)

def R (G : Graph) : ℤ :=
  term G a b c d + term G a c b d + term G a d b c +
  term G b c a d + term G b d a c + term G c d a b

def check (G : Graph) : Bool :=
  let t := (2:ℤ)^(fastCount G - 1)
  decide (t * (42 - 14*j G + 7*P G + 7*R G) ≤ 48*(t-1))

set_option maxHeartbeats 1000000 in
theorem verified : allGraphs check := by decide +kernel

theorem four_integer (G : Graph) :
    let t := (2:ℤ)^(components G - 1)
    t * (42 - 14*j G + 7*P G + 7*R G) ≤ 48*(t-1) := by
  rw [count_eq]
  exact of_decide_eq_true (instantiate check verified G)

#print axioms represents
#print axioms path_iff
#print axioms count_eq
#print axioms four_integer
end P12X.Four
