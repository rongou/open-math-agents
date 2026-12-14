import OMAStatements.S_mo_65348

namespace MO65348

private abbrev E := Module.End ℚ (ℕ → ℚ)
private abbrev A := ℚ × E

private def r : E where
  toFun g k := if k = 0 then 0 else g (k - 1)
  map_add' g h := by ext k; by_cases hk : k = 0 <;> simp [hk]
  map_smul' c g := by ext k; by_cases hk : k = 0 <;> simp [hk]

private def l : E := LinearMap.funLeft ℚ ℚ (fun k : ℕ => k + 1)

private theorem a : l * r = 1 := by
  ext g k
  simp [l, r, LinearMap.funLeft]

private theorem b : r * l ≠ 1 := by
  intro h
  have h0 := congrArg (fun F : E => F (fun _ => (1 : ℚ)) 0) h
  simp [r, l, LinearMap.funLeft] at h0

private instance : InvariantBasisNumber A := by
  rw [invariantBasisNumber_iff_matrix]
  intro n m f g c d
  let p := RingHom.fst ℚ E
  simpa using Matrix.square_of_invertible (f.map p) (g.map p)
    (by rw [← Matrix.map_mul, c, Matrix.map_one] <;> simp)
    (by rw [← Matrix.map_mul, d, Matrix.map_one] <;> simp)

end MO65348

open MO65348 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_65348.main) := by
  intro h
  let _ : IsStablyFiniteRing A := isStablyFiniteRing_iff_injective_of_surjective.mpr
    fun n f hf => (h A n f hf).1
  let e := (Matrix.uniqueRingEquiv (m := Fin 1) (A := A)).symm
  let _ : IsDedekindFiniteMonoid A := .of_injective e.toRingHom e.injective
  have i : ((1, l) : A) * (1, r) = 1 := by simp [a]
  exact b (congrArg Prod.snd (mul_eq_one_comm.mp i))
