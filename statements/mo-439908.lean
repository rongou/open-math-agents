import Mathlib

/-!
# Getting an equivariant morphism

Source: https://mathoverflow.net/questions/439908
Credit: @marcusbuffett

The general statement fails for the sign action of the algebraic
group of square roots of 1 on the affine line. Embed it as the first
factor of its square, with the second factor acting by signs on the
affine plane. These finite groups are linearly reductive in characteristic
zero. For the quiver setting, the specified inclusion of the vertex
groups does give a closed embedding by padding the arrow matrices with
zeros. The statement uses a chosen complement at each vertex.
-/

namespace OMA.S_mo_439908

open Matrix

abbrev Coords {V E : Type*} (src dst : E → V) (d : V → Type*) :=
  Σ e, d (dst e) × d (src e)

abbrev Rep (K : Type*) {V E : Type*} (src dst : E → V) (d : V → Type*) :=
  ∀ e, Matrix (d (dst e)) (d (src e)) K

def point {K V E : Type*} {src dst : E → V} {d : V → Type*}
    (M : Rep K src dst d) (c : Coords src dst d) : K :=
  M c.1 c.2.1 c.2.2

def zeros {K V E : Type*} [Field K] {src dst : E → V} {d : V → Type*}
    (S : Set (MvPolynomial (Coords src dst d) K)) : Set (Rep K src dst d) :=
  {M | ∀ p ∈ S, MvPolynomial.eval (point M) p = 0}

def pad {K V E : Type*} [Field K] {src dst : E → V} {d c : V → Type*}
    (M : Rep K src dst d) : Rep K src dst (fun v => d v ⊕ c v) :=
  fun e => fromBlocks (M e) 0 0 0

def padBase {K : Type*} [Field K] {d c : Type*} [DecidableEq c]
    (g : Matrix d d K) : Matrix (d ⊕ c) (d ⊕ c) K :=
  fromBlocks g 0 0 1

theorem main :
    (¬ ∃ f : ℂ → (Fin 2 → ℂ), Function.Injective f ∧ ∀ z, f (-z) = f z) ∧
    ∀ (K V E : Type*) [Field K] (src dst : E → V) (n m : V → ℕ),
      let d := fun v => Fin (n v)
      let c := fun v => Fin (m v)
      let big := fun v => d v ⊕ c v
      Function.Injective (pad (K := K) (src := src) (dst := dst) (d := d) (c := c)) ∧
      (∀ (M : Rep K src dst d) (g : ∀ v, (Matrix (d v) (d v) K)ˣ),
        pad (c := c) (fun e => (g (dst e)).val * M e * ((g (src e))⁻¹).val) =
          fun e => padBase (c := c (dst e)) (g (dst e)).val * pad (c := c) M e *
            padBase (c := c (src e)) ((g (src e))⁻¹).val) ∧
      ∀ S : Set (MvPolynomial (Coords src dst d) K),
        ∃ T : Set (MvPolynomial (Coords src dst big) K),
          pad (c := c) '' zeros S = zeros T := by
  sorry

end OMA.S_mo_439908
