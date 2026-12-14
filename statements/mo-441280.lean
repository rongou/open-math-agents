import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Protomodularity for R-modules vs failure for the Boolean semiring quotient N -> B

Source: https://mathoverflow.net/questions/441280 (question body).
Credit: @yhay81

The question observes that for modules over a commutative ring `R`, submodules and quotients
correspond via kernels and cokernels (the kernel of the quotient `N → N / im(f)` is `im(f)`,
and a surjection `f : M → N` induces an isomorphism `M / ker(f) ≃ N`), whereas for commutative
semirings the surjective homomorphism `ℕ → 𝔹` to the Boolean semifield has trivial kernel
`{0}` yet is not injective.

Here `BooleanSemifield` is the two-element commutative semiring with `0 = false`, `1 = true`,
addition `||`, and multiplication `&&`, and `natToBool : ℕ →+* BooleanSemifield` sends `0`
to `false` and every positive natural number to `true`.

Not stated here: the open-ended question of what the right homotopical analogue of short
exact sequences is for simplicial commutative monoids or derived algebraic geometry over F_1.
-/

namespace OMA.S_mo_441280

/-- The two-element Boolean semifield `𝔹` with `0 = false`, `1 = true`, `+ = ||`, `* = &&`. -/
structure BooleanSemifield where
  val : Bool
  deriving DecidableEq

instance : CommSemiring BooleanSemifield where
  add a b := ⟨a.val || b.val⟩
  add_assoc a b c := by
    rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> rcases c with ⟨_ | _⟩ <;> rfl
  zero := ⟨false⟩
  zero_add a := by rcases a with ⟨_ | _⟩ <;> rfl
  add_zero a := by rcases a with ⟨_ | _⟩ <;> rfl
  nsmul n a := ⟨decide (n ≠ 0) && a.val⟩
  nsmul_zero a := by rcases a with ⟨_ | _⟩ <;> rfl
  nsmul_succ n a := by rcases a with ⟨_ | _⟩ <;> cases n <;> rfl
  add_comm a b := by rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> rfl
  mul a b := ⟨a.val && b.val⟩
  left_distrib a b c := by
    rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> rcases c with ⟨_ | _⟩ <;> rfl
  right_distrib a b c := by
    rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> rcases c with ⟨_ | _⟩ <;> rfl
  zero_mul a := by rcases a with ⟨_ | _⟩ <;> rfl
  mul_zero a := by rcases a with ⟨_ | _⟩ <;> rfl
  mul_assoc a b c := by
    rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> rcases c with ⟨_ | _⟩ <;> rfl
  one := ⟨true⟩
  one_mul a := by rcases a with ⟨_ | _⟩ <;> rfl
  mul_one a := by rcases a with ⟨_ | _⟩ <;> rfl
  mul_comm a b := by rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> rfl

/-- The canonical semiring homomorphism `ℕ → 𝔹` mapping `0 ↦ 0` and `n + 1 ↦ 1`. -/
def natToBool : ℕ →+* BooleanSemifield where
  toFun
    | 0 => ⟨false⟩
    | _ + 1 => ⟨true⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' a b := by
    cases a <;> cases b <;> rfl
  map_mul' a b := by
    cases a with
    | zero => simp; rfl
    | succ a =>
      cases b with
      | zero => simp; rfl
      | succ b =>
        show (match (a + 1) * (b + 1) with | 0 => ⟨false⟩ | _ + 1 => ⟨true⟩ : BooleanSemifield) = ⟨true⟩
        have h : (a + 1) * (b + 1) = a * b + a + b + 1 := by ring
        rw [h]

theorem main :
    (∀ (R M N : Type) [CommRing R] [AddCommGroup M] [AddCommGroup N]
        [Module R M] [Module R N] (f : M →ₗ[R] N),
      LinearMap.ker (LinearMap.range f).mkQ = LinearMap.range f ∧
      (Function.Surjective f → Nonempty ((M ⧸ LinearMap.ker f) ≃ₗ[R] N))) ∧
    (Function.Surjective natToBool ∧
      (∀ n : ℕ, natToBool n = 0 ↔ n = 0) ∧
      ¬ Function.Injective natToBool) := by
  sorry

end OMA.S_mo_441280
