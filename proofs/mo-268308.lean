import OMAStatements.S_mo_268308

namespace OMA.S_mo_268308.Sol

private lemma transport_rebase {V : Type} [Quiver V] (d : V → ℕ)
    (A : Rep d) (g : ∀ v, (Matrix (Fin (d v)) (Fin (d v)) ℂ)ˣ)
    {i j : V} (p : Quiver.Path i j) :
    transport d (rebase d A g) p = (g j).val * transport d A p * (g i)⁻¹.val := by
  induction p with
  | nil =>
    simp [transport]
  | cons p e ih =>
    simp [transport, rebase, ih, Matrix.mul_assoc]

end OMA.S_mo_268308.Sol

theorem OMA.solution : type_of% @OMA.S_mo_268308.main := by
  intro V _ d A g v p _ _
  have h : OMA.S_mo_268308.transport d (OMA.S_mo_268308.rebase d A g) p =
      (g v).val * OMA.S_mo_268308.transport d A p * (g v)⁻¹.val :=
    OMA.S_mo_268308.Sol.transport_rebase d A g p
  have hcp : (OMA.S_mo_268308.transport d (OMA.S_mo_268308.rebase d A g) p).charpoly =
      (OMA.S_mo_268308.transport d A p).charpoly := by
    rw [h, Matrix.mul_assoc, Matrix.charpoly_mul_comm]
    simp [Matrix.mul_assoc]
  simp only [OMA.S_mo_268308.spectral, hcp]
