import Mathlib

/-!
# Conjugation by an invertible operator acts on the Hilbert-Schmidt operators, faithfully modulo scalars
Source: https://mathoverflow.net/questions/298302
The asker wants to generalise the Carey-Crowley-Murray embedding PU(H) -> U(T) (T the Hilbert space of
Hilbert-Schmidt operators, a -> (t -> a t a^*)) to a map PGL(H) -> GL(T), [a] -> (t -> a t a^{-1}), and says
that one needs: the map is well defined, and injective (and a few more properties).
Here the Hilbert-Schmidt operators are defined elementarily relative to a Hilbert basis b:
t is Hilbert-Schmidt iff the sum of ||t (b i)||^2 converges.
Claim: for every invertible bounded operator a on H,
 (1) well defined: a t a^{-1} is Hilbert-Schmidt whenever t is;
 (2) injective on PGL(H): if a commutes with every Hilbert-Schmidt operator then a is a scalar.
-/

namespace OMA.S_mo_298302

/-- `t` is a Hilbert-Schmidt operator with respect to the Hilbert basis `b`. -/
def IsHS {ι H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (b : HilbertBasis ι ℂ H) (t : H →L[ℂ] H) : Prop :=
  Summable fun i => ‖t (b i)‖ ^ 2

theorem main : ∀ (ι H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (b : HilbertBasis ι ℂ H) (a : (H →L[ℂ] H)ˣ),
    (∀ t : H →L[ℂ] H, IsHS b t → IsHS b ((a : H →L[ℂ] H) * t * ((a⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H))) ∧
    ((∀ t : H →L[ℂ] H, IsHS b t → (a : H →L[ℂ] H) * t = t * (a : H →L[ℂ] H)) →
      ∃ c : ℂ, (a : H →L[ℂ] H) = c • (1 : H →L[ℂ] H)) := by
  sorry

end OMA.S_mo_298302
