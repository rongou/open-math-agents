import Mathlib

namespace OMA.S_mo_303549

open CategoryTheory CategoryTheory.Limits
open TopologicalSpace

universe u

abbrev ComplexScalars := ULift.{u} ℂ
abbrev Coefficients := ModuleCat.{u} ComplexScalars.{u}

noncomputable def constantComplex (X : TopCat.{u}) : X.Sheaf Coefficients.{u} :=
  (constantSheaf (Opens.grothendieckTopology X) Coefficients.{u}).obj
    (ModuleCat.of ComplexScalars.{u} ComplexScalars.{u})

/-- For a closed subset, this kernel is extension by zero from its open complement. -/
noncomputable def relativeCoefficients {X : TopCat.{u}} (A : Set X)
    (F : X.Sheaf Coefficients.{u}) : X.Sheaf Coefficients.{u} :=
  let i : TopCat.of A ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  kernel ((TopCat.Sheaf.pullbackPushforwardAdjunction Coefficients.{u} i).unit.app F)

noncomputable def relativeCohomology {X : TopCat.{u}} (A : Set X)
    (F : X.Sheaf Coefficients.{u}) (n : ℕ) : Coefficients.{u} :=
  let sections := Sheaf.Γ (Opens.grothendieckTopology X) Coefficients.{u}
  letI : sections.Additive := Functor.additive_of_preserves_binary_products _
  (sections.rightDerived n).obj (relativeCoefficients A F)

noncomputable def proposedSheaf {X Y : TopCat.{u}} (f : X ⟶ Y)
    (B : Set Y) (q : ℕ) : Y.Sheaf Coefficients.{u} :=
  let pushforward := TopCat.Sheaf.pushforward Coefficients.{u} f
  letI : pushforward.Additive := Functor.additive_of_preserves_binary_products _
  (pushforward.rightDerived q).obj (relativeCoefficients (f ⁻¹' B) (constantComplex X))

/-- Convergence through a finite decreasing filtration with graded pieces given by
the stabilized page. At bidegree (p,q) stabilization holds by page p+q+2. -/
def ConvergesTo (E : E₂CohomologicalSpectralSequenceNat Coefficients.{u})
    (H : ℕ → Coefficients.{u}) : Prop :=
  ∀ n : ℕ, ∃ F : ℕ → Submodule ComplexScalars.{u} (H n),
    Antitone F ∧ F 0 = ⊤ ∧ F (n + 1) = ⊥ ∧
      ∀ p q : ℕ, p + q = n →
        Nonempty ((E.page ((p : ℤ) + q + 2)).X (p, q) ≅
          ModuleCat.of ComplexScalars.{u} (F p ⧸ (F (p + 1)).comap (F p).subtype))

/--
BrianT, https://mathoverflow.net/questions/303549.

For a continuous map of pairs with A and B closed and f(A) contained in B,
the claim is that there is a relative Leray spectral sequence with second
page Hᵖ(Y,B; Jᑫ) converging to Hᵖ⁺ᑫ(X,A; ℂ).
Following the question's absolute Leray paragraph, Jᑫ is the sheafification
of the proposed relative presheaf with value Hᑫ(f⁻¹(U), f⁻¹(U ∩ B); ℂ)
on each open U in Y. This sheafification is represented by
the higher direct image of the relative coefficient sheaf for f⁻¹(B).
The same absolute paragraph specifies constant complex coefficients and the
usual cohomological Leray indexing, so the pages start at two and p,q range
over the first quadrant. The scalar field is a universe lift of ℂ.
The phrase local cohomology in the question is read
as the displayed relative cohomology of a pair, in agreement with the
vanishing for B = Y in Petersen's reply. Here it is computed as cohomology
of the extension by zero of the coefficients on the open complement.

Degree-zero control on the discrete space {0,1,2} with f the identity,
A = {0} and B = {0,1}. Enumerating the points outside B and A gives
coordinate bases indexed by {2} for the proposed E₂ at (0,0) and
{1,2} for H⁰(X,A; ℂ), hence dimensions one and two respectively.
In the first quadrant the (0,0) term is already stable on page two.

Not stated here: the stalk-vanishing observation and the corrected spectral
sequence, since the claim is the proposed second page and abutment.
-/
theorem main :
    ∀ (X Y : TopCat.{u}) (A : Set X) (B : Set Y),
      IsClosed A → IsClosed B → ∀ (f : X ⟶ Y), Set.MapsTo f A B →
        ∃ E : E₂CohomologicalSpectralSequenceNat Coefficients.{u},
          (∀ p q : ℕ,
            Nonempty ((E.page 2).X (p, q) ≅ relativeCohomology B (proposedSheaf f B q) p)) ∧
          ConvergesTo E (relativeCohomology A (constantComplex X)) := by
  sorry

end OMA.S_mo_303549
