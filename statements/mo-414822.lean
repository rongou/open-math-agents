import Mathlib
/-! # Multi-variable cohomology operations
https://mathoverflow.net/questions/414822

Use the represented description of cohomology: in the homotopy category the objects `K i` represent the input degrees and coefficient groups. `H` is the output cohomology functor. No additivity in the inputs is required. Operations are classified by all output cohomology classes of the product, not only those constructed using cup products.
-/
namespace OMA.S_mo_414822
open CategoryTheory CategoryTheory.Limits Opposite
universe u v w z
variable {C : Type u} [Category.{v} C] {I : Type w}
def Operation (K : I → C) (H : Cᵒᵖ ⥤ Type z) :=
  { t : (X : C) → ((i : I) → X ⟶ K i) → H.obj (op X) //
    ∀ (X Y : C) (f : X ⟶ Y) (a : (i : I) → Y ⟶ K i),
      t X (fun i => f ≫ a i) = H.map f.op (t Y a) }
theorem main : ∀ (K : I → C) [HasProduct K] (H : Cᵒᵖ ⥤ Type z),
    ∃ e : Operation K H ≃ H.obj (op (∏ᶜ K)),
      (∀ t, e t = t.val _ (Pi.π K)) ∧
      ∀ c X (a : (i : I) → X ⟶ K i), (e.symm c).val X a = H.map (Pi.lift a).op c := by sorry
end OMA.S_mo_414822
