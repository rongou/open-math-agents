import Mathlib

/-!
# Enumerating constrained actions up to permutations within the blocks

Source: https://mathoverflow.net/questions/241776 (Kim Morrison).
The fibers of `color` are the blocks; `allowed g i j` says that the whole
block j is contained in Y(g,i). A word in generators is provided for every
group element. For a finite group one can always take all elements as
generators and singleton words. Smaller generating sets reduce the search.

For each assignment of permutations to generators, reconstruct its full
table from the words. Multiplication only needs to be tested along generator
edges. Filter by all of the original image constraints, then compare their multisets of colored orbit descriptions. A rooted
orbit description records the stabilizer and the colors of all translates.
An orbit description is the set of such descriptions over all possible roots. The recursion scans its input from right to left.
-/

namespace OMA.S_mo_241776

variable {G X I J : Type} [Group G]

abbrev Table (G X : Type) := G → Equiv.Perm X

def wordValue {A : Type} [Monoid A] (s : J → A) (w : List J) : A :=
  (w.map s).prod

def build (words : G → List J) (images : J → Equiv.Perm X) : Table G X :=
  fun g => wordValue images (words g)

def edgeTest (gens : J → G) (t : Table G X) : Prop :=
  t 1 = 1 ∧ ∀ g j, t (g * gens j) = t g * t (gens j)

def permitted (color : X → I) (allowed : G → I → I → Prop) (t : Table G X) : Prop :=
  ∀ g x, allowed g (color x) (color (t g x))

def same (color : X → I) (a b : Table G X) : Prop :=
  ∃ π : Equiv.Perm X, (∀ x, color (π x) = color x) ∧
    ∀ g x, π (a g x) = b g (π x)

open scoped Classical in
/-- Distinct orbits, counted once even when several roots give the same orbit. -/
noncomputable def parts [Fintype X] (t : Table G X) : Finset (Set X) :=
  Finset.univ.image (fun x => Set.range (fun g => t g x))

def partName (c : X → I) (t : Table G X) (O : Set X) : Set (Set G × (G → I)) :=
  {z | ∃ x ∈ O, (({g | t g x = x} : Set G), fun g => c (t g x)) = z}

/-- Repeated isomorphic orbits contribute their full multiplicity. -/
noncomputable def profile [Fintype X] (c : X → I) (t : Table G X) :
    Multiset (Set (Set G × (G → I))) :=
  (parts t).val.map (partName c t)

/-- Discard a candidate if a representative from its class already occurs. -/
def select (rel : Table G X → Table G X → Prop) [DecidableRel rel] :
    List (Table G X) → List (Table G X)
  | [] => []
  | t :: ts =>
    let rest := select rel ts
    if rest.any (fun u => decide (rel t u)) then rest else t :: rest

open scoped Classical in
noncomputable def representatives [Fintype J] [Fintype X] [DecidableEq J] [DecidableEq X]
    (gens : J → G) (words : G → List J) (color : X → I) (allowed : G → I → I → Prop) :
    List (Table G X) :=
  let candidates := (Finset.univ : Finset (J → Equiv.Perm X)).toList.map (build words)
  select (fun a b => profile color a = profile color b) (candidates.filter fun t => decide (edgeTest gens t ∧ permitted color allowed t))

/-- All output tables are admissible actions, no two output entries are related,
and every constrained group action is represented. -/
theorem main : ∀ (G X I J : Type) [Group G] [Fintype G] [Fintype X] [Fintype J] [DecidableEq J] [DecidableEq X]
    (gens : J → G) (words : G → List J) (_hw : ∀ g, wordValue gens (words g) = g)
    (color : X → I) (allowed : G → I → I → Prop),
    let out := representatives gens words color allowed
    (∀ t ∈ out, ∃ ρ : G →* Equiv.Perm X, (⇑ρ : Table G X) = t ∧ permitted color allowed t) ∧
    out.Pairwise (fun t u => ¬ same color t u) ∧
    ∀ ρ : G →* Equiv.Perm X, permitted color allowed ρ →
      ∃ t ∈ out, same color ρ t := by
  sorry

end OMA.S_mo_241776
