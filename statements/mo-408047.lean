import Mathlib

/-!
# Non-vanishing criterion for a Hom space of induced representations

Source: https://mathoverflow.net/questions/408047
Asked by Andrew.

Andrew asks whether there is a nonzero equivariant linear map between the two
Borel-induced representations exactly when their sets of inducing characters
and inverses coincide. The phrase as a set is implemented as equality of
unions of ranges. The tuples may contain repeated characters. Andrew's follow-up
about reducible cases keeps both principal series unrestricted.

The title specifies p-adic groups. Here a local field of characteristic zero
is a locally compact field with a nontrivial ultrametric field norm and
characteristic zero. The sentence specifying a 2n-dimensional symplectic
space and a Borel is expressed in a symplectic basis carrying the chosen
Borel to the standard one. All such spaces admit symplectic bases, and the
F-rational Borels are conjugate over F. In the order e₀, …, eₙ₋₁, fₙ₋₁, …, f₀,
this Borel consists of the upper triangular symplectic matrices, with its
torus coordinates given by the e-diagonal entries.

The lines specifying characters and induction are read in the smooth
complex sense, with normalized induction as in Bernstein–Zelevinsky §1.8,
the paper cited in the answer at https://mathoverflow.net/a/422024.
Smooth vectors are functions invariant on the right by some open subgroup.
The normalization is the square root of the modulus of conjugation on the
unipotent radical, namely the product of the Haar absolute values of the
torus coordinates raised to n, n − 1, …, 1.

For ranks one through four, sample torus absolute values were used to compare
the product over positive roots with the square of the implemented normalization.
Controls over ℚ₃ used b(3ᵛu) = 3ᵛ and a(3ᵛu) = 2ᵛ times +1 or −1 according
as the unit u has residue 1 or 2 modulo 3. A rank-one inverse pair had equal
inverse-closed sets.
In rank three, (a, a⁻¹, b) and (a, b, b⁻¹) also had equal inverse-closed sets.
Exact rational evaluations at valuations −2 through 2 and both unit residues
distinguished all four characters. The products of the character values at
−1 were +1 and −1 respectively. The normalization is 1 on −I, so these
opposite central scalars force every intertwiner between the two series to vanish.
The answer supplies the Weyl-conjugacy criterion. Signed permutations preserve
multiplicities within each inversion orbit, which set equality can forget.
-/

namespace OMA.S_mo_408047

open Matrix

abbrev Sp (F : Type*) [CommRing F] (n : ℕ) :=
  Matrix.symplecticGroup (Fin n) F

/-- Order a symplectic basis with the second half reversed. -/
def basisOrder (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (n + n) :=
  (Equiv.sumCongr (Equiv.refl _) Fin.revPerm).trans finSumFinEquiv

noncomputable def borel (F : Type*) [Field F] (n : ℕ) : Subgroup (Sp F n) where
  carrier := {g | g.val.BlockTriangular (basisOrder n)}
  one_mem' := Matrix.blockTriangular_one
  mul_mem' ha hb := Matrix.BlockTriangular.mul ha hb
  inv_mem' {g} hg := by
    change g.val.BlockTriangular (basisOrder n) at hg
    change (g⁻¹).val.BlockTriangular (basisOrder n)
    let _ := Matrix.invertibleOfIsUnitDet g.val (SymplecticGroup.symplectic_det g.property)
    rw [SymplecticGroup.coe_inv']
    exact Matrix.blockTriangular_inv_of_blockTriangular hg

/-- The first half of the diagonal gives the coordinates of the Borel's torus quotient. -/
noncomputable def torusEntry {F : Type*} [Field F] {n : ℕ}
    (b : borel F n) (i : Fin n) : Fˣ := by
  let j : Fin n ⊕ Fin n := Sum.inl i
  have hb : b.val.val.BlockTriangular (basisOrder n) := b.property
  have hbInv : (b⁻¹).val.val.BlockTriangular (basisOrder n) := (b⁻¹).property
  have hdiag : (b.val.val * (b⁻¹).val.val) j j =
      b.val.val j j * (b⁻¹).val.val j j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · intro k _ hk
      rcases lt_or_gt_of_ne ((basisOrder n).injective.ne hk) with hkj | hjk
      · rw [hb hkj, zero_mul]
      · rw [hbInv hjk, mul_zero]
    · simp
  have hcancel : (b.val.val * (b⁻¹).val.val) j j = 1 := by
    change (b.val * (b⁻¹).val).val j j = 1
    rw [← Subgroup.coe_mul, mul_inv_cancel]
    exact Matrix.one_apply_eq j
  refine Units.mk0 (b.val.val j j) ?_
  intro hz
  rw [hcancel, hz, zero_mul] at hdiag
  exact one_ne_zero hdiag

/-- The Haar absolute value on F is the scaling factor of additive Haar measure. -/
noncomputable def haarAbs {F : Type*} [NontriviallyNormedField F] [LocallyCompactSpace F]
    (t : Fˣ) : ℝ :=
  MeasureTheory.distribHaarChar F t

abbrev Character (F : Type*) [Field F] [TopologicalSpace F] :=
  {χ : Fˣ →* ℂˣ // IsLocallyConstant (⇑χ)}

noncomputable def inducingFactor {F : Type*} [NontriviallyNormedField F] [LocallyCompactSpace F]
    {n : ℕ} (χ : Fin n → Character F) (b : borel F n) : ℂ :=
  ∏ i : Fin n, (haarAbs (torusEntry b i) : ℂ) ^ (n - i.val) * (χ i).val (torusEntry b i)

section

variable {F : Type*} [NontriviallyNormedField F] [LocallyCompactSpace F] {n : ℕ}

/-- The space of normalized smooth induction from the Borel. -/
noncomputable def inducedSpace (χ : Fin n → Character F) : Submodule ℂ (Sp F n → ℂ) where
  carrier := {f |
    (∀ (b : borel F n) (x : Sp F n), f (b.val * x) = inducingFactor χ b * f x) ∧
    ∃ K : OpenSubgroup (Sp F n), ∀ x : Sp F n, ∀ k ∈ K, f (x * k) = f x}
  zero_mem' := ⟨by simp, ⟨⊤, by simp⟩⟩
  add_mem' := by
    rintro f g ⟨hf, K, hK⟩ ⟨hg, L, hL⟩
    refine ⟨?_, K ⊓ L, ?_⟩
    · intro b x
      simp [hf, hg, mul_add]
    · intro x k hk
      simp [hK x k (OpenSubgroup.mem_inf.mp hk).1, hL x k (OpenSubgroup.mem_inf.mp hk).2]
  smul_mem' := by
    rintro c f ⟨hf, K, hK⟩
    refine ⟨?_, K, ?_⟩
    · intro b x
      simp [hf, smul_eq_mul, mul_left_comm]
    · intro x k hk
      simp [hK x k hk]

instance spContinuousMul : ContinuousMul (Sp F n) where
  continuous_mul := by
    apply Continuous.subtype_mk
    exact continuous_fst.subtype_val.matrix_mul continuous_snd.subtype_val

/-- Right translations act on the induced space. -/
noncomputable def principalSeries (χ : Fin n → Character F) :
    Representation ℂ (Sp F n) (inducedSpace χ) where
  toFun g :=
    { toFun f := ⟨fun x => f.val (x * g), by
        rcases f.property with ⟨hf, K, hK⟩
        refine ⟨?_, K.comap (MulAut.conj g⁻¹).toMonoidHom ?_, ?_⟩
        · intro b x
          change f.val ((b.val * x) * g) = inducingFactor χ b * f.val (x * g)
          rw [mul_assoc, hf]
        · change Continuous fun k : Sp F n => g⁻¹ * k * (g⁻¹)⁻¹
          exact (continuous_const.mul continuous_id).mul continuous_const
        · intro x k hk
          have hk' : g⁻¹ * k * g ∈ K := by
            change g⁻¹ * k * (g⁻¹)⁻¹ ∈ K at hk
            simpa using hk
          change f.val ((x * k) * g) = f.val (x * g)
          simpa [mul_assoc] using hK (x * g) (g⁻¹ * k * g) hk'⟩
      map_add' f h := rfl
      map_smul' c f := rfl }
  map_one' := by
    ext f x
    change f.val (x * 1) = f.val x
    rw [mul_one]
  map_mul' g h := by
    ext f x
    change f.val (x * (g * h)) = f.val ((x * g) * h)
    rw [mul_assoc]

end

/-- The underlying set of characters and their inverses. -/
def characterSet {F : Type*} [Field F] [TopologicalSpace F] {n : ℕ}
    (χ : Fin n → Character F) : Set (Fˣ →* ℂˣ) :=
  Set.range (fun i => (χ i).val) ∪ Set.range (fun i => (χ i).val⁻¹)

theorem main :
    ∀ {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]
      [LocallyCompactSpace F] [CharZero F] (n : ℕ) (χ χ' : Fin n → Character F),
      (∃ T : (principalSeries χ).IntertwiningMap (principalSeries χ'), T ≠ 0) ↔
        characterSet χ = characterSet χ' := by
  sorry

end OMA.S_mo_408047
