import OMAStatements.S_mo_131233
import Mathlib

/-!
# Reduction of MathOverflow 131233 to the Commutative Special Case

Credit: @bigdegenenergy

Let `p` be a prime and `a : (ZMod p)ˣ → Equiv.Perm ((ZMod p)ˣ)` be a family of
permutations of the nonzero residues mod `p` satisfying condition (A): for distinct
`i, j`, the pointwise difference `k ↦ a i k - a j k` in `ZMod p` is also a
permutation of `(ZMod p)ˣ`.

Following the decomposition highlighted in the problem's Note (corresponding in
projective geometry to separating Lenz-Barlotti class II.2 abelian direct-product
difference sets from general class II.1 `(P, ℓ)`-transitive planes of prime order):

* `H1` (provable commutative special case): Every normalized (`∀ x, g x 1 = x`),
  pairwise commuting (`∀ x y, g x * g y = g y * g x`) family `g` satisfying
  condition (A) is standard multiplication `g x y = x * y` in `(ZMod p)ˣ`.
* `H2` (complementary open commutativity problem): For every family `a` satisfying
  condition (A), the right-normalized permutations `a i * (a 1)⁻¹` pairwise commute.

The combination proof reduces an arbitrary family `a` to a normalized, reindexed
commuting family `g` by factoring out the column permutation `b = a 1` and proving
that evaluation at `1` induces a row permutation `c` of `(ZMod p)ˣ`.
-/

namespace OMA.R_mo_131233_R1

/-- Special case (normalized commutative orthomorphism / abelian direct-product
difference set characterization): any family of pairwise commuting permutations of
`(ZMod p)ˣ` normalized by `g x 1 = x` whose pairwise differences are permutations
coincides with multiplication in `(ZMod p)ˣ`. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime]
    (g : (ZMod p)ˣ → Equiv.Perm ((ZMod p)ˣ)),
    (∀ x : (ZMod p)ˣ, g x 1 = x) →
    (∀ x y : (ZMod p)ˣ, g x * g y = g y * g x) →
    (∀ x y : (ZMod p)ˣ, x ≠ y →
      ∃ d : Equiv.Perm ((ZMod p)ˣ), ∀ k : (ZMod p)ˣ,
        (d k : ZMod p) = (g x k : ZMod p) - (g y k : ZMod p)) →
    ∀ x y : (ZMod p)ˣ, g x y = x * y

/-- Complementary open remainder: for every family `a` of permutations of `(ZMod p)ˣ`
whose pairwise differences are permutations, the normalized permutations
`a i * (a 1)⁻¹` pairwise commute. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime]
    (a : (ZMod p)ˣ → Equiv.Perm ((ZMod p)ˣ)),
    (∀ i j : (ZMod p)ˣ, i ≠ j →
      ∃ d : Equiv.Perm ((ZMod p)ˣ), ∀ k : (ZMod p)ˣ,
        (d k : ZMod p) = (a i k : ZMod p) - (a j k : ZMod p)) →
    ∀ i j : (ZMod p)ˣ,
      (a i * (a 1)⁻¹) * (a j * (a 1)⁻¹) = (a j * (a 1)⁻¹) * (a i * (a 1)⁻¹)

/-- Right-composing every permutation in a family by a fixed permutation `σ`
preserves the pairwise difference-permutation condition. -/
lemma condA_mul_right (p : ℕ) [Fact p.Prime]
    (a : (ZMod p)ˣ → Equiv.Perm ((ZMod p)ˣ))
    (ha : ∀ i j : (ZMod p)ˣ, i ≠ j →
      ∃ d : Equiv.Perm ((ZMod p)ˣ), ∀ k : (ZMod p)ˣ,
        (d k : ZMod p) = (a i k : ZMod p) - (a j k : ZMod p))
    (σ : Equiv.Perm ((ZMod p)ˣ)) :
    ∀ i j : (ZMod p)ˣ, i ≠ j →
      ∃ d : Equiv.Perm ((ZMod p)ˣ), ∀ k : (ZMod p)ˣ,
        (d k : ZMod p) = ((a i * σ) k : ZMod p) - ((a j * σ) k : ZMod p) := by
  intro i j hij
  rcases ha i j hij with ⟨d, hd⟩
  refine ⟨d * σ, fun k => ?_⟩
  simp only [Equiv.Perm.mul_apply]
  exact hd (σ k)

/-- For any family `f` satisfying the pairwise difference-permutation condition,
evaluating at `1 : (ZMod p)ˣ` yields a bijection `(ZMod p)ˣ → (ZMod p)ˣ`. -/
lemma eval_one_bijective (p : ℕ) [Fact p.Prime]
    (f : (ZMod p)ˣ → Equiv.Perm ((ZMod p)ˣ))
    (hf : ∀ i j : (ZMod p)ˣ, i ≠ j →
      ∃ d : Equiv.Perm ((ZMod p)ˣ), ∀ k : (ZMod p)ˣ,
        (d k : ZMod p) = (f i k : ZMod p) - (f j k : ZMod p)) :
    Function.Bijective (fun i : (ZMod p)ˣ => f i 1) := by
  rw [← Finite.injective_iff_bijective]
  intro i j hij
  dsimp only at hij
  by_contra hne
  rcases hf i j hne with ⟨d, hd⟩
  have hzero : (d 1 : ZMod p) = 0 := by
    rw [hd 1, hij, sub_self]
  exact Units.ne_zero (d 1) hzero

/-- Reindexing a family `f` satisfying the pairwise difference-permutation condition
along a permutation `τ` preserves the condition. -/
lemma condA_reindex (p : ℕ) [Fact p.Prime]
    (f : (ZMod p)ˣ → Equiv.Perm ((ZMod p)ˣ))
    (hf : ∀ i j : (ZMod p)ˣ, i ≠ j →
      ∃ d : Equiv.Perm ((ZMod p)ˣ), ∀ k : (ZMod p)ˣ,
        (d k : ZMod p) = (f i k : ZMod p) - (f j k : ZMod p))
    (τ : Equiv.Perm ((ZMod p)ˣ)) :
    ∀ x y : (ZMod p)ˣ, x ≠ y →
      ∃ d : Equiv.Perm ((ZMod p)ˣ), ∀ k : (ZMod p)ˣ,
        (d k : ZMod p) = (f (τ x) k : ZMod p) - (f (τ y) k : ZMod p) := by
  intro x y hxy
  exact hf (τ x) (τ y) (τ.injective.ne hxy)

theorem main : H1 → H2 → type_of% @OMA.S_mo_131233.main := by
  intro h1 h2 p hp a ha
  let b : Equiv.Perm ((ZMod p)ˣ) := a 1
  let f : (ZMod p)ˣ → Equiv.Perm ((ZMod p)ˣ) := fun i => a i * b⁻¹
  have hf_condA : ∀ i j : (ZMod p)ˣ, i ≠ j →
      ∃ d : Equiv.Perm ((ZMod p)ˣ), ∀ k : (ZMod p)ˣ,
        (d k : ZMod p) = (f i k : ZMod p) - (f j k : ZMod p) :=
    condA_mul_right p a ha b⁻¹
  have hc_bij : Function.Bijective (fun i : (ZMod p)ˣ => f i 1) :=
    eval_one_bijective p f hf_condA
  let c : Equiv.Perm ((ZMod p)ˣ) := Equiv.ofBijective (fun i : (ZMod p)ˣ => f i 1) hc_bij
  have hc_apply : ∀ i : (ZMod p)ˣ, c i = f i 1 := Equiv.ofBijective_apply _ hc_bij
  let g : (ZMod p)ˣ → Equiv.Perm ((ZMod p)ˣ) := fun x => f (c⁻¹ x)
  have hg_one : ∀ x : (ZMod p)ˣ, g x 1 = x := by
    intro x
    change f (c⁻¹ x) 1 = x
    rw [← hc_apply (c⁻¹ x), Equiv.Perm.inv_def, c.apply_symm_apply]
  have hg_comm : ∀ x y : (ZMod p)ˣ, g x * g y = g y * g x := by
    intro x y
    exact h2 p a ha (c⁻¹ x) (c⁻¹ y)
  have hg_condA : ∀ x y : (ZMod p)ˣ, x ≠ y →
      ∃ d : Equiv.Perm ((ZMod p)ˣ), ∀ k : (ZMod p)ˣ,
        (d k : ZMod p) = (g x k : ZMod p) - (g y k : ZMod p) :=
    condA_reindex p f hf_condA c⁻¹
  have hg_mul : ∀ x y : (ZMod p)ˣ, g x y = x * y :=
    h1 p g hg_one hg_comm hg_condA
  refine ⟨b, c, fun i k => ?_⟩
  have hgi : g (c i) (b k) = a i k := by
    change f (c⁻¹ (c i)) (b k) = a i k
    have hci : c⁻¹ (c i) = i := by
      rw [Equiv.Perm.inv_def, c.symm_apply_apply]
    rw [hci]
    change (a i * b⁻¹) (b k) = a i k
    rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, b.symm_apply_apply]
  rw [← hgi, hg_mul (c i) (b k)]

end OMA.R_mo_131233_R1
