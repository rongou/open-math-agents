import Mathlib

/-!
# Is convolution in ℓ₁(ℤ) an open map?

Source: https://mathoverflow.net/questions/504613 (Tomasz Kania, CC BY-SA 4.0).
Credit: @jeremyfo

The source: is the convolution map `m : ℓ₁(ℤ) × ℓ₁(ℤ) → ℓ₁(ℤ)` open? (We work with complex
scalars.)

`main` states the positive answer. A negative answer is a proof of the negation of `main`.

Reading choices, where the source leaves something implicit:
* `ℓ₁(ℤ)` is Mathlib's `lp (fun _ : ℤ => ℂ) 1`, the Banach space of absolutely summable complex
  families indexed by `ℤ`.
* The convolution of `f` and `g` is `n ↦ ∑ k, f k * g (n - k)`.
* A map is open when the image of every open set is open. `main` says this directly for the
  image of an open subset `W` of the product: `h` is in the image when `h` is the convolution
  of the two components of some point of `W`. This avoids building the convolution as a map
  into `lp`, which would need a proof of summability inside the statement.
-/

namespace OMA.S_mo_504613

/-- `h` is the convolution of `f` and `g`: `h n = ∑ k, f k * g (n - k)` for all `n`. -/
def IsConvolution (f g h : lp (fun _ : ℤ => ℂ) 1) : Prop :=
  ∀ n : ℤ, h n = ∑' k : ℤ, f k * g (n - k)

theorem main :
    ∀ W : Set (lp (fun _ : ℤ => ℂ) 1 × lp (fun _ : ℤ => ℂ) 1), IsOpen W →
      IsOpen {h : lp (fun _ : ℤ => ℂ) 1 | ∃ p ∈ W, IsConvolution p.1 p.2 h} := by
  sorry

end OMA.S_mo_504613
