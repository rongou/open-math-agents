import Mathlib

/-!
# Algebraic cycles on a K3 surface after hyperKähler rotation

Source: https://mathoverflow.net/questions/132401

`L` is the integral intersection lattice, realized by `ι` in real cohomology
with form `B`. The Gram determinant hypothesis is what is needed of signature
`(1,t)`. The period kernel condition expresses `NS(S) = M` by the integral
(1,1) criterion. The conclusions distinguish a projective period (complex
structure) from a choice of normalized representative: a phase can always be
chosen to make a given integral period real. Nevertheless only countably many
phases in the slope chart can have any nonzero integral (1,1) class after
rotation. The chart covers phases modulo sign apart from the vertical phase;
sign does not affect period orthogonality. Absence of such classes rules out
curves, whose classes are nonzero by positivity of Kähler area.
-/
namespace OMA.S_mo_132401

def polarization {L : Type*} [AddCommGroup L] {r : ℕ} (b : Fin r → L) :
    Submodule ℤ L := Submodule.span ℤ (Set.range b)

/-- Imaginary part after multiplying the period by `(1 + i s) / √(1+s²)`. -/
noncomputable def phaseImag {V : Type*} [AddCommGroup V] [Module ℝ V]
    (u v : V) (s : ℝ) : V := (Real.sqrt (1 + s ^ 2))⁻¹ • (v + s • u)

noncomputable def periodPair {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) (x a b : V) : ℂ :=
  (B x a : ℂ) + (B x b : ℂ) * Complex.I

theorem main :
    ∀ (L : Type*) [AddCommGroup L] [Countable L]
      (V : Type*) [AddCommGroup V] [Module ℝ V]
      (ι : L →+ V) (q : L →+ L →+ ℤ) (B : LinearMap.BilinForm ℝ V)
      (r : ℕ) (b : Fin r → L) (u v ω : V),
      Function.Injective ι →
      (∀ x y : L, B (ι x) (ι y) = (q x y : ℝ)) →
      (∀ x y : V, B x y = B y x) →
      (Matrix.of (fun i j => q (b i) (b j))).det ≠ 0 →
      ω ∈ Submodule.span ℝ (Set.range (fun i => ι (b i))) →
      (∀ x : L, x ∈ polarization b → B (ι x) ω = 0 → x = 0) →
      (∀ x : L, x ∈ polarization b ↔ periodPair B (ι x) u v = 0) →
      (0 < B ω ω ∧ B u u = B ω ω ∧ B v v = B ω ω ∧
        B u v = 0 ∧ B u ω = 0 ∧ B v ω = 0) →
      (∀ x : L, ∃ c : ℂ, ‖c‖ = 1 ∧ (c * periodPair B (ι x) u v).im = 0) ∧
      (∀ x : L, B (ι x) ω = 0 ↔ ∀ m : L, m ∈ polarization b → q x m = 0) ∧
      (∀ η : V,
        (∀ x : L, x ≠ 0 → (∀ m : L, m ∈ polarization b → q x m = 0) →
          B (ι x) η ≠ 0) →
        ∀ x : L, periodPair B (ι x) η ω = 0 → x = 0) ∧
      (∀ s : ℝ, B (phaseImag u v s) (phaseImag u v s) = B ω ω ∧
        B (phaseImag u v s) ω = 0) ∧
      ({s : ℝ | ∃ x : L, x ≠ 0 ∧
        periodPair B (ι x) (phaseImag u v s) ω = 0}).Countable := by
  sorry

end OMA.S_mo_132401
