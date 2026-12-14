import OMAStatements.S_mo_199606

-- Credit: @bigdegenenergy

namespace OMA.R_mo_199606_R1

open MvPolynomial Topology
open OMA.S_mo_199606 (zeroSet projImage)

/-- Linear equivalence gives a homeomorphism of projective complements. The descent
works for arbitrary subsets, not just polynomial zero loci. -/
def H1 : Prop :=
  ∀ (n : ℕ) (A B : Set (Fin n → ℂ)) (L : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)),
    L '' A = B → Nonempty (↥(projImage A)ᶜ ≃ₜ ↥(projImage B)ᶜ)

/-- The remaining pairs: there is a zero-fixing ambient homeomorphism of the zero
loci, but no complex-linear automorphism taking one zero locus onto the other. -/
def H2 : Prop :=
  ∀ (n : ℕ) (f g : MvPolynomial (Fin n) ℂ),
    Irreducible f → Irreducible g →
    (∃ d, f.IsHomogeneous d) → (∃ d, g.IsHomogeneous d) →
    (∃ h : (Fin n → ℂ) ≃ₜ (Fin n → ℂ), h '' zeroSet f = zeroSet g ∧ h 0 = 0) →
    (¬ ∃ L : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ), L '' zeroSet f = zeroSet g) →
    ∃ (x : ↥(projImage (zeroSet f))ᶜ) (y : ↥(projImage (zeroSet g))ᶜ),
      Nonempty (FundamentalGroup ↥(projImage (zeroSet f))ᶜ x ≃*
        FundamentalGroup ↥(projImage (zeroSet g))ᶜ y)

theorem continuous_projective_map {n : ℕ}
    (L : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) :
    Continuous (Projectivization.map L.toLinearMap L.injective) := by
  change Continuous (X := Quotient (projectivizationSetoid ℂ (Fin n → ℂ))) _
  apply isQuotientMap_quotient_mk'.continuous_iff.mpr
  let T : {v : Fin n → ℂ // v ≠ 0} → {v : Fin n → ℂ // v ≠ 0} :=
    fun v => ⟨L v.1, fun h => v.2 (L.injective (h.trans L.map_zero.symm))⟩
  have hT : Continuous T :=
    (L.toLinearMap.continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _
  exact isQuotientMap_quotient_mk'.continuous.comp hT

/-- The projective maps of `L` and `L.symm` are inverse by evaluating on representatives. -/
theorem linear_case : H1 := by
  intro n A B L hAB
  let F := Projectivization.map L.toLinearMap L.injective
  let G := Projectivization.map L.symm.toLinearMap L.symm.injective
  have hGF : Function.LeftInverse G F := by
    intro p
    induction p using Projectivization.ind with
    | h v hv => simp [F, G, Projectivization.map_mk]
  have hFG : Function.RightInverse G F := by
    intro p
    induction p using Projectivization.ind with
    | h v hv => simp [F, G, Projectivization.map_mk]
  let e : Projectivization ℂ (Fin n → ℂ) ≃ₜ Projectivization ℂ (Fin n → ℂ) :=
    { toFun := F
      invFun := G
      left_inv := hGF
      right_inv := hFG
      continuous_toFun := continuous_projective_map L
      continuous_invFun := continuous_projective_map L.symm }
  refine ⟨e.subtype (fun p => not_congr ?_)⟩
  change p ∈ projImage A ↔ F p ∈ projImage B
  constructor
  · rintro ⟨v, hvA, hv, rfl⟩
    exact ⟨L v, hAB ▸ Set.mem_image_of_mem L hvA, _, Projectivization.map_mk _ _ _ _⟩
  · rintro ⟨w, hwB, hw, heq⟩
    have hw' : w ∈ L '' A := hAB.symm ▸ hwB
    rcases hw' with ⟨v, hvA, rfl⟩
    have hv : v ≠ 0 := fun h => hw (by simp [h])
    refine ⟨v, hvA, hv, ?_⟩
    apply hGF.injective
    exact heq.trans (Projectivization.map_mk _ _ _ _).symm

private theorem homogeneous_eval_smul {n d : ℕ} {f : MvPolynomial (Fin n) ℂ}
    (hf : f.IsHomogeneous d) (a : ℂ) (v : Fin n → ℂ) :
    eval (a • v) f = a ^ d * eval v f := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hd : m.degree = d := by
    rw [Finsupp.degree_eq_weight_one]
    exact hf (mem_support_iff.mp hm)
  calc
    _ = f.coeff m * ((∏ i ∈ m.support, a ^ m i) * ∏ i ∈ m.support, v i ^ m i) := by
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib]
    _ = _ := by
      rw [Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_apply, hd]
      ring

private theorem projective_complement_nonempty {n d : ℕ} {f : MvPolynomial (Fin n) ℂ}
    (hi : Irreducible f) (hf : f.IsHomogeneous d) : Nonempty ↥(projImage (zeroSet f))ᶜ := by
  classical
  have hd : d ≠ 0 := by
    intro h
    have hdeg : f.totalDegree = 0 := Nat.eq_zero_of_le_zero (h ▸ hf.totalDegree_le)
    have hC := totalDegree_eq_zero_iff_eq_C.mp hdeg
    have ha : f.coeff 0 ≠ 0 := fun h => hi.ne_zero (by simpa [h] using hC)
    exact hi.not_isUnit (hC.symm ▸ (isUnit_iff_ne_zero.mpr ha).map C)
  have hex : ∃ v, eval v f ≠ 0 := by
    by_contra! h
    exact hi.ne_zero (hf.eq_zero_of_forall_eval_eq_zero h)
  obtain ⟨v, hv⟩ := hex
  have hv0 : v ≠ 0 := by
    rintro rfl
    apply hv
    simpa [zero_pow hd] using homogeneous_eval_smul hf 0 (0 : Fin n → ℂ)
  refine ⟨⟨Projectivization.mk ℂ v hv0, ?_⟩⟩
  rintro ⟨w, hw, hw0, heq⟩
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ v w hv0 hw0).mp heq
  change eval w f = 0 at hw
  apply hv
  rw [← ha, homogeneous_eval_smul hf, hw, mul_zero]

private theorem fundamental_of_homeomorph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (x : X) : Nonempty (FundamentalGroup X x ≃* FundamentalGroup Y (e x)) := by
  let E := FundamentalGroupoidFunctor.equivOfHomotopyEquiv e.toHomotopyEquiv
  exact ⟨E.fullyFaithfulFunctor.mulEquivEnd (FundamentalGroupoid.mk x)⟩

/-- In the linear case, transport a base point and its fundamental group along
    the descended homeomorphism; otherwise use the complementary hypothesis. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_199606.main := by
  classical
  intro h1 h2 n f g hif hig hf hg hh
  by_cases hL : ∃ L : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ), L '' zeroSet f = zeroSet g
  · obtain ⟨L, hAB⟩ := hL
    obtain ⟨e⟩ := h1 n (zeroSet f) (zeroSet g) L hAB
    obtain ⟨d, hd⟩ := hf
    obtain ⟨x⟩ := projective_complement_nonempty hif hd
    exact ⟨x, e x, fundamental_of_homeomorph e x⟩
  · exact h2 n f g hif hig hf hg hh hL

end OMA.R_mo_199606_R1
