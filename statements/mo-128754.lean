import Mathlib

/-!
# Topological dimension of quotient group determined by the inverse limit of discrete free monoids

Source: https://mathoverflow.net/questions/128754
Credit: @bufoproover

Let `M₁ ⊆ M₂ ⊆ ⋯` be a sequence of discrete free monoids on signed
alphabets `Lₙ ∪ Lₙ⁻¹`, with retractions `rₙ : Mₙ₊₁ → Mₙ` fixing `Mₙ`
pointwise. Lean index `n : ℕ` denotes source stage `n + 1`. The alphabet
at that stage is `L n × Bool`, with `true` for a generator and `false`
for its formal inverse. There is no cancellation in the monoid.
The inclusions are represented by monoid homomorphisms that are right
inverses to the retractions.

The canonical discrete group at each stage is the free group on the
unsigned alphabet. The stage quotient map sends the two signs to a
generator and its group inverse. For the canonical map of inverse limits
to be defined, each retraction must induce a group homomorphism commuting
with the stage quotient maps. No such condition is imposed on the monoid
inclusions.

Each inverse limit consists of sequences compatible at every successive
pair of stages and has the subspace topology from the product of the
discrete stages. Let `M` be the monoid inverse limit and `q` the
coordinatewise map to the group inverse limit. The source calls
`G = q(M)` a group, so the image is required to be closed under
coordinatewise inversion. Give `G` the quotient topology from `M`,
not the subspace topology from the group inverse limit.

Must `G` have topological dimension zero? Here dimension zero means large
inductive dimension zero: for any two disjoint closed subsets of `G`,
a clopen subset of `G` contains the first and is disjoint from the second.
-/

namespace OMA.S_mo_128754

abbrev SignedWords (α : Type*) := FreeMonoid (α × Bool)

def wordToGroup (α : Type*) : SignedWords α →* FreeGroup α :=
  FreeMonoid.lift (fun p : α × Bool =>
    if p.2 = true then FreeGroup.of p.1 else (FreeGroup.of p.1)⁻¹)

abbrev CompatibleSeq {X : ℕ → Type*} (p : (n : ℕ) → X (n + 1) → X n) :=
  {x : (n : ℕ) → X n // ∀ n, p n (x (n + 1)) = x n}

def limitQuotientMap {L : ℕ → Type*}
    (r : (n : ℕ) → SignedWords (L (n + 1)) →* SignedWords (L n))
    (s : (n : ℕ) → FreeGroup (L (n + 1)) →* FreeGroup (L n))
    (hs : ∀ (n : ℕ) (w : SignedWords (L (n + 1))),
      s n (wordToGroup (L (n + 1)) w) = wordToGroup (L n) (r n w))
    (x : CompatibleSeq (X := fun n => SignedWords (L n)) (fun n w => r n w)) :
    CompatibleSeq (X := fun n => FreeGroup (L n)) (fun n g => s n g) :=
  ⟨fun n => wordToGroup (L n) (x.val n), fun n =>
    (hs n (x.val (n + 1))).trans
      (congrArg (fun w => wordToGroup (L n) w) (x.property n))⟩

theorem main :
    ∀ (L : ℕ → Type*)
      (i : (n : ℕ) → SignedWords (L n) →* SignedWords (L (n + 1)))
      (r : (n : ℕ) → SignedWords (L (n + 1)) →* SignedWords (L n))
      (_hRet : ∀ (n : ℕ) (w : SignedWords (L n)), r n (i n w) = w)
      (s : (n : ℕ) → FreeGroup (L (n + 1)) →* FreeGroup (L n))
      (hs : ∀ (n : ℕ) (w : SignedWords (L (n + 1))),
        s n (wordToGroup (L (n + 1)) w) = wordToGroup (L n) (r n w)),
      let q := limitQuotientMap (L := L) r s hs
      (∀ x, ∃ y, ∀ n : ℕ, (q y).val n = ((q x).val n)⁻¹) →
      letI : ∀ n : ℕ, TopologicalSpace (SignedWords (L n)) := fun _ => ⊥
      letI : TopologicalSpace ↥(Set.range q) :=
        TopologicalSpace.coinduced (Set.rangeFactorization q) inferInstance
      ∀ A B : Set ↥(Set.range q), IsClosed A → IsClosed B → Disjoint A B →
        ∃ C : Set ↥(Set.range q), IsClopen C ∧ A ⊆ C ∧ Disjoint C B := by
  sorry

end OMA.S_mo_128754
