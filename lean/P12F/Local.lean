module

public import Mathlib.Logic.Relation
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! The five-vertex inequality for every undirected simple graph on the
ordered vertices a,b,c,d,e. The sign of f is reversed in both factors, leaving all products unchanged.
Connectivity uses the reflexive transitive closure.
No connectedness or absence of isolates is assumed. -/
namespace P12F
inductive Vertex where | a | b | c | d | e
deriving DecidableEq
open Vertex

def verts := [a,b,c,d,e]
theorem every (x : Vertex) : x ∈ verts := by cases x <;> decide

structure Graph where
  ab : Bool
  ac : Bool
  ad : Bool
  ae : Bool
  bc : Bool
  bd : Bool
  be : Bool
  cd : Bool
  ce : Bool
  de : Bool

def edge (G : Graph) : Vertex → Vertex → Bool
  | a,b | b,a => G.ab
  | a,c | c,a => G.ac
  | a,d | d,a => G.ad
  | a,e | e,a => G.ae
  | b,c | c,b => G.bc
  | b,d | d,b => G.bd
  | b,e | e,b => G.be
  | c,d | d,c => G.cd
  | c,e | e,c => G.ce
  | d,e | e,d => G.de
  | _,_ => false

theorem edge_comm (G : Graph) (x y : Vertex) : edge G x y = edge G y x := by
  cases x <;> cases y <;> rfl

theorem represents (f : Vertex → Vertex → Bool)
    (loop : ∀ x, f x x = false) (sym : ∀ x y, f x y = f y x) :
    ∃ G, edge G = f := by
  refine ⟨⟨f a b, f a c, f a d, f a e, f b c, f b d, f b e, f c d, f c e, f d e⟩, ?_⟩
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
  ∀ p q r s t u v w y z : Bool, f ⟨p,q,r,s,t,u,v,w,y,z⟩ = true

instance (f : Graph → Bool) : Decidable (allGraphs f) := by
  unfold allGraphs
  infer_instance

theorem instantiate (f : Graph → Bool) (h : allGraphs f) (G : Graph) :
    f G = true := by
  cases G
  exact h _ _ _ _ _ _ _ _ _ _

def stable (G : Graph) : Bool :=
  verts.all fun x => verts.all fun y => verts.all fun z =>
    !(edge G y z && path G x 4 y) || path G x 4 z

set_option maxHeartbeats 25000000 in
theorem stability : allGraphs stable := by decide +kernel

theorem path_iff (G : Graph) (x y : Vertex) :
    path G x 4 y = true ↔ connected G x y := by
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

/-- Count components by counting their first vertices in the order a,b,c,d,e. -/
def countFirst (r : Vertex → Vertex → Bool) : ℕ :=
  1 + (!r b a).toNat + (!(r c a || r c b)).toNat +
    (!(r d a || r d b || r d c)).toNat +
    (!(r e a || r e b || r e c || r e d)).toNat

open scoped Classical in
noncomputable def components (G : Graph) :=
  countFirst fun x y => decide (connected G x y)

def fastCount (G : Graph) := countFirst fun x y => path G x 4 y

theorem count_eq (G : Graph) : components G = fastCount G := by
  classical
  unfold components fastCount
  congr 1
  funext x y
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, path_iff]

def adj (G : Graph) (x y : Vertex) : ℤ := (edge G x y).toNat

/-- Number of edges. -/
def j (G : Graph) : ℤ :=
  adj G a b +
  adj G a c +
  adj G a d +
  adj G a e +
  adj G b c +
  adj G b d +
  adj G b e +
  adj G c d +
  adj G c e +
  adj G d e

/-- Number of unordered pairs of disjoint edges. -/
def P (G : Graph) : ℤ :=
  adj G a b * adj G c d +
  adj G a b * adj G c e +
  adj G a b * adj G d e +
  adj G a c * adj G b d +
  adj G a c * adj G b e +
  adj G a c * adj G d e +
  adj G a d * adj G b c +
  adj G a d * adj G b e +
  adj G a d * adj G c e +
  adj G a e * adj G b c +
  adj G a e * adj G b d +
  adj G a e * adj G c d +
  adj G b c * adj G d e +
  adj G b d * adj G c e +
  adj G b e * adj G c d

/-- Two symmetric weights indexed by adjacency to u,v and the root w. -/
def h : Bool → Bool → Bool → ℤ
  | false,false,_ => 0
  | true,true,true => 0
  | _,_,true => -1
  | _,_,false => 1

def k : Bool → Bool → Bool → ℤ
  | false,false,_ => 1
  | true,true,false => -1
  | _,_,_ => 0

/-- Each row represents the four orders of the unordered pair u,v and
the two remaining vertices x,y. The isolated vertex of the root is w. -/
def row (G : Graph) (u v w x y : Vertex) : ℤ :=
  if edge G u w || edge G v w then 0
  else
    let f (z : Vertex) := adj G u z - adj G v z
    let H (z : Vertex) := h (edge G u z) (edge G v z) (edge G w z)
    let K (z : Vertex) := k (edge G u z) (edge G v z) (edge G w z)
    if edge G u v then 3*f x*f y + H x*H y + 2*K x*K y else 6*f x*f y

def R (G : Graph) : ℤ :=
  4 * (
    row G a b c d e +
    row G a b d c e +
    row G a b e c d +
    row G a c b d e +
    row G a c d b e +
    row G a c e b d +
    row G a d b c e +
    row G a d c b e +
    row G a d e b c +
    row G a e b c d +
    row G a e c b d +
    row G a e d b c +
    row G b c a d e +
    row G b c d a e +
    row G b c e a d +
    row G b d a c e +
    row G b d c a e +
    row G b d e a c +
    row G b e a c d +
    row G b e c a d +
    row G b e d a c +
    row G c d a b e +
    row G c d b a e +
    row G c d e a b +
    row G c e a b d +
    row G c e b a d +
    row G c e d a b +
    row G d e a b c +
    row G d e b a c +
    row G d e c a b)

/-- Odd edge parity on any triple through a witnesses a non-cut. -/
def pen (G : Graph) : ℤ :=
  if (xor (edge G a b) (edge G a c) != edge G b c) ||
     (xor (edge G a b) (edge G a d) != edge G b d) ||
     (xor (edge G a b) (edge G a e) != edge G b e) ||
     (xor (edge G a c) (edge G a d) != edge G c d) ||
     (xor (edge G a c) (edge G a e) != edge G c e) ||
     (xor (edge G a d) (edge G a e) != edge G d e)
  then 1 else 0

/-- The signed inequality, with equality before the penalty on cuts. -/
def check (G : Graph) : Bool :=
  let t := (2:ℤ)^(fastCount G - 1)
  let b := 180 - 45*j G + 15*P G + R G
  decide (t * (b + pen G) ≤ 192*(t-1) ∧
    (pen G = 0 → t*b = 192*(t-1)))

set_option maxHeartbeats 45000000 in
theorem verified : allGraphs check := by decide +kernel

theorem five_integer (G : Graph) :
    let t := (2:ℤ)^(components G - 1)
    t * (180 - 45*j G + 15*P G + R G + pen G) ≤ 192*(t-1) := by
  rw [count_eq]
  exact (of_decide_eq_true (instantiate check verified G)).1

theorem five_tight (G : Graph) (hG : pen G = 0) :
    let t := (2:ℤ)^(components G - 1)
    t * (180 - 45*j G + 15*P G + R G) = 192*(t-1) := by
  rw [count_eq]
  exact (of_decide_eq_true (instantiate check verified G)).2 hG

end P12F
