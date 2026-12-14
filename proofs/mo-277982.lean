import OMAStatements.S_mo_277982
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Algebra.Polynomial.Roots

namespace OMA.S_mo_277982.Proof

open scoped TensorProduct Classical
open OMA.S_mo_277982

/-! ## Part 1: Affine Galois Descent (Speiser's Lemma) -/

section AffineDescent

private lemma galois_fixed_eq_algebraMap {K L : Type*} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] {c : L}
    (hc : ∀ σ : L ≃ₐ[K] L, σ c = c) :
    ∃ r : K, algebraMap K L r = c := by
  have hmem : c ∈ IntermediateField.fixedField
      (IntermediateField.fixingSubgroup (⊥ : IntermediateField K L)) := by
    rw [IntermediateField.mem_fixedField_iff]
    intro σ _
    exact hc σ
  rw [IsGalois.fixedField_fixingSubgroup (⊥ : IntermediateField K L)] at hmem
  exact IntermediateField.mem_bot.mp hmem

private lemma galoisDescentMap_equivariant {K L A : Type*} [Field K] [Field L]
    [Algebra K L] [CommRing A] [Algebra K A] [Algebra L A] [IsScalarTower K L A]
    [MulSemiringAction (L ≃ₐ[K] L) A] (hsem : IsGaloisSemilinear K L A)
    (σ : L ≃ₐ[K] L) (l : L) (a : galoisFixedSubalgebra K L A hsem) :
    σ • galoisDescentMap K L A hsem (l ⊗ₜ[K] a) =
      galoisDescentMap K L A hsem ((σ l) ⊗ₜ[K] a) := by
  simp only [galoisDescentMap, Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply,
    Subalgebra.coe_val]
  rw [smul_mul', hsem σ l, a.2 σ]

private lemma galois_dual_trace_weights {K L : Type*} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] :
    ∃ (d : ℕ) (u b : Fin d → L),
      ∀ σ : L ≃ₐ[K] L, ∑ j : Fin d, u j * σ (b j) = if σ = 1 then 1 else 0 := by
  let _ : Fintype (L ≃ₐ[K] L) := Fintype.ofFinite (L ≃ₐ[K] L)
  let d := Module.finrank K L
  let e : Module.Basis (Fin d) K L := Module.finBasis K L
  let T : ((L ≃ₐ[K] L) → L) →ₗ[L] (Fin d → L) :=
    { toFun := fun w j => ∑ σ : L ≃ₐ[K] L, w σ * σ (e j)
      map_add' := fun w₁ w₂ => by
        funext j; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c w => by
        funext j; simp [Finset.mul_sum, mul_assoc] }
  have hTinj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have hlin : ∑ σ : L ≃ₐ[K] L, w σ • (σ.toAlgHom.toLinearMap) = (0 : L →ₗ[K] L) := by
      apply e.ext
      intro j
      have hj := congrFun hw j
      simpa [T, LinearMap.sum_apply, LinearMap.smul_apply] using hj
    have hind : LinearIndependent L (fun σ : L ≃ₐ[K] L => σ.toAlgHom.toLinearMap) := by
      have h0 := linearIndependent_algHom_toLinearMap K L L
      exact h0.comp (fun σ : L ≃ₐ[K] L => σ.toAlgHom)
        (fun σ τ h => AlgEquiv.ext (fun x => AlgHom.congr_fun h x))
    have hcoeff := Fintype.linearIndependent_iff.mp hind w hlin
    funext σ
    exact hcoeff σ
  have hrank : Module.finrank L ((L ≃ₐ[K] L) → L) = Module.finrank L (Fin d → L) := by
    rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_fin]
    have hcard : Nat.card (L ≃ₐ[K] L) = d := IsGalois.card_aut_eq_finrank K L
    rwa [Nat.card_eq_fintype_card] at hcard
  have hTsurj : Function.Surjective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).mp hTinj
  let eT : ((L ≃ₐ[K] L) → L) ≃ₗ[L] (Fin d → L) :=
    LinearEquiv.ofBijective T ⟨hTinj, hTsurj⟩
  refine ⟨d, fun j => eT.symm (Pi.single j 1) 1, fun j => e j, fun σ => ?_⟩
  have hTsingle : T (Pi.single σ 1) = fun j => σ (e j) := by
    funext j
    simp [T, Pi.single_apply]
  have hvec : (fun j : Fin d => σ (e j)) = ∑ j : Fin d, σ (e j) • Pi.single j (1 : L) := by
    funext k
    simp [Finset.sum_apply, Pi.single_apply]
  have hcalc :
      ∑ j : Fin d, (eT.symm (Pi.single j 1) 1) * σ (e j) =
        eT.symm (∑ j : Fin d, σ (e j) • Pi.single j (1 : L)) 1 := by
    rw [map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [hcalc, ← hvec, ← hTsingle]
  have hinv : eT.symm (T (Pi.single σ 1)) = Pi.single σ 1 := eT.symm_apply_apply _
  rw [hinv, Pi.single_apply]
  by_cases hσ : σ = 1
  · subst hσ; simp
  · have hne : (1 : L ≃ₐ[K] L) ≠ σ := Ne.symm hσ
    simp [hσ, hne]

private lemma galoisDescentMap_surjective {K L A : Type*} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [CommRing A] [Algebra K A] [Algebra L A] [IsScalarTower K L A]
    [MulSemiringAction (L ≃ₐ[K] L) A] (hsem : IsGaloisSemilinear K L A) :
    Function.Surjective (galoisDescentMap K L A hsem) := by
  let _ : Fintype (L ≃ₐ[K] L) := Fintype.ofFinite (L ≃ₐ[K] L)
  obtain ⟨d, u, b, hub⟩ := galois_dual_trace_weights (K := K) (L := L)
  intro x
  let tr : Fin d → galoisFixedSubalgebra K L A hsem := fun j =>
    ⟨∑ σ : L ≃ₐ[K] L, σ • (algebraMap L A (b j) * x), fun τ => by
      rw [Finset.smul_sum]
      have hcomp :
          ∑ σ : L ≃ₐ[K] L, τ • (σ • (algebraMap L A (b j) * x)) =
            ∑ σ : L ≃ₐ[K] L, (τ * σ) • (algebraMap L A (b j) * x) :=
        Finset.sum_congr rfl fun σ _ => (mul_smul τ σ _).symm
      rw [hcomp]
      exact Equiv.sum_comp (Equiv.mulLeft τ) (fun σ => σ • (algebraMap L A (b j) * x))⟩
  refine ⟨∑ j : Fin d, (u j) ⊗ₜ[K] (tr j), ?_⟩
  rw [map_sum]
  have hterm : ∀ j : Fin d,
      galoisDescentMap K L A hsem ((u j) ⊗ₜ[K] (tr j)) =
        ∑ σ : L ≃ₐ[K] L, algebraMap L A (u j * σ (b j)) * (σ • x) := by
    intro j
    simp only [galoisDescentMap, Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply,
      Subalgebra.coe_val, tr, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [smul_mul', hsem σ (b j), map_mul, mul_assoc]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hinner : ∀ σ : L ≃ₐ[K] L,
      ∑ j : Fin d, algebraMap L A (u j * σ (b j)) * (σ • x) =
        algebraMap L A (if σ = 1 then 1 else 0) * (σ • x) := by
    intro σ
    rw [← Finset.sum_mul, ← map_sum, hub σ]
  simp_rw [hinner]
  rw [Finset.sum_eq_single (1 : L ≃ₐ[K] L)]
  · simp
  · intro σ _ hσ
    simp [hσ]
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma galoisDescentMap_injective {K L A : Type*} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [CommRing A] [Algebra K A] [Algebra L A] [IsScalarTower K L A]
    [MulSemiringAction (L ≃ₐ[K] L) A] (hsem : IsGaloisSemilinear K L A) :
    Function.Injective (galoisDescentMap K L A hsem) := by
  let AG := galoisFixedSubalgebra K L A hsem
  let B := Module.Basis.ofVectorSpace K AG
  let ι := Module.Basis.ofVectorSpaceIndex K AG
  have hrep : ∀ z : L ⊗[K] AG, ∃ (S : Finset ι) (c : ι → L),
      z = ∑ i ∈ S, (c i) ⊗ₜ[K] (B i) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨∅, fun _ => 0, by simp⟩
    | tmul l a =>
      refine ⟨(B.repr a).support, fun i => l * algebraMap K L (B.repr a i), ?_⟩
      have ha : a = ∑ i ∈ (B.repr a).support, (B.repr a i) • B i := by
        have hlin := B.linearCombination_repr a
        rw [Finsupp.linearCombination_apply, Finsupp.sum] at hlin
        exact hlin.symm
      conv_lhs => rw [ha]
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_comm]
    | add z₁ z₂ ih₁ ih₂ =>
      obtain ⟨S₁, c₁, rfl⟩ := ih₁
      obtain ⟨S₂, c₂, rfl⟩ := ih₂
      refine ⟨S₁ ∪ S₂, fun i => (if i ∈ S₁ then c₁ i else 0) + (if i ∈ S₂ then c₂ i else 0), ?_⟩
      have h1 : ∑ i ∈ S₁, c₁ i ⊗ₜ[K] B i =
          ∑ i ∈ S₁ ∪ S₂, (if i ∈ S₁ then c₁ i else 0) ⊗ₜ[K] B i := by
        calc ∑ i ∈ S₁, c₁ i ⊗ₜ[K] B i
            = ∑ i ∈ S₁, (if i ∈ S₁ then c₁ i else 0) ⊗ₜ[K] B i :=
              Finset.sum_congr rfl fun i hi => by simp [hi]
          _ = ∑ i ∈ S₁ ∪ S₂, (if i ∈ S₁ then c₁ i else 0) ⊗ₜ[K] B i :=
              Finset.sum_subset Finset.subset_union_left fun i _ hi => by simp [hi]
      have h2 : ∑ i ∈ S₂, c₂ i ⊗ₜ[K] B i =
          ∑ i ∈ S₁ ∪ S₂, (if i ∈ S₂ then c₂ i else 0) ⊗ₜ[K] B i := by
        calc ∑ i ∈ S₂, c₂ i ⊗ₜ[K] B i
            = ∑ i ∈ S₂, (if i ∈ S₂ then c₂ i else 0) ⊗ₜ[K] B i :=
              Finset.sum_congr rfl fun i hi => by simp [hi]
          _ = ∑ i ∈ S₁ ∪ S₂, (if i ∈ S₂ then c₂ i else 0) ⊗ₜ[K] B i :=
              Finset.sum_subset Finset.subset_union_right fun i _ hi => by simp [hi]
      rw [h1, h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [TensorProduct.add_tmul]
  have hmin : ∀ n : ℕ, ∀ (S : Finset ι), S.card = n → ∀ (c : ι → L),
      galoisDescentMap K L A hsem (∑ i ∈ S, (c i) ⊗ₜ[K] (B i)) = 0 →
      ∀ i ∈ S, c i = 0 := by
    intro n
    induction n with
    | zero =>
      intro S hcard _ _ i hi
      rw [Finset.card_eq_zero.mp hcard] at hi
      exact absurd hi (Finset.notMem_empty i)
    | succ n ih =>
      intro S hcard c hsum
      by_cases hzero : ∃ i₀ ∈ S, c i₀ = 0
      · obtain ⟨i₀, hi₀S, hci₀⟩ := hzero
        have hsum' : galoisDescentMap K L A hsem
            (∑ i ∈ S.erase i₀, (c i) ⊗ₜ[K] (B i)) = 0 := by
          rw [← Finset.sum_erase_add _ _ hi₀S, hci₀, TensorProduct.zero_tmul, add_zero] at hsum
          exact hsum
        have hcard' : (S.erase i₀).card = n := by
          rw [Finset.card_erase_of_mem hi₀S, hcard]; omega
        intro i hi
        by_cases hii₀ : i = i₀
        · subst hii₀; exact hci₀
        · exact ih (S.erase i₀) hcard' c hsum' i (Finset.mem_erase.mpr ⟨hii₀, hi⟩)
      · push Not at hzero
        have hne : S.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨i₀, hi₀S⟩ := hne
        have hci₀ : c i₀ ≠ 0 := hzero i₀ hi₀S
        let d : ι → L := fun i => (c i₀)⁻¹ * c i
        have hdi₀ : d i₀ = 1 := inv_mul_cancel₀ hci₀
        have hdsum : galoisDescentMap K L A hsem (∑ i ∈ S, (d i) ⊗ₜ[K] (B i)) = 0 := by
          have hscale : ∑ i ∈ S, (d i) ⊗ₜ[K] (B i) =
              (c i₀)⁻¹ • ∑ i ∈ S, (c i) ⊗ₜ[K] (B i) := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rfl
          rw [hscale, map_smul, hsum, smul_zero]
        have hfixed : ∀ i ∈ S, ∀ σ : L ≃ₐ[K] L, σ (d i) = d i := by
          intro i hi σ
          have hdiff : galoisDescentMap K L A hsem
              (∑ j ∈ S.erase i₀, (σ (d j) - d j) ⊗ₜ[K] (B j)) = 0 := by
            have hact : ∑ j ∈ S, algebraMap L A (σ (d j)) * (B j).1 = 0 := by
              have h0 := congrArg (fun a : A => σ • a) hdsum
              rw [smul_zero, map_sum, Finset.smul_sum] at h0
              convert h0 using 1
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [galoisDescentMap_equivariant hsem σ (d j) (B j)]
              simp [galoisDescentMap]
            have hraw : ∑ j ∈ S, algebraMap L A (d j) * (B j).1 = 0 := by
              simpa [galoisDescentMap, map_sum] using hdsum
            have hsub : ∑ j ∈ S, algebraMap L A (σ (d j) - d j) * (B j).1 = 0 := by
              have : ∑ j ∈ S, algebraMap L A (σ (d j) - d j) * (B j).1 =
                  (∑ j ∈ S, algebraMap L A (σ (d j)) * (B j).1) -
                  (∑ j ∈ S, algebraMap L A (d j) * (B j).1) := by
                rw [← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [map_sub, sub_mul]
              rw [this, hact, hraw, sub_self]
            rw [← Finset.sum_erase_add _ _ hi₀S, hdi₀, map_one, sub_self, map_zero,
              zero_mul, add_zero] at hsub
            simpa [galoisDescentMap, map_sum] using hsub
          have hcard' : (S.erase i₀).card = n := by
            rw [Finset.card_erase_of_mem hi₀S, hcard]; omega
          by_cases hii₀ : i = i₀
          · subst hii₀; rw [hdi₀, map_one]
          · exact sub_eq_zero.mp
              (ih (S.erase i₀) hcard' (fun j => σ (d j) - d j) hdiff i
                (Finset.mem_erase.mpr ⟨hii₀, hi⟩))
        have hr : ∀ i : ι, ∃ r : K, i ∈ S → algebraMap K L r = d i := fun i => by
          by_cases hi : i ∈ S
          · obtain ⟨r, hr⟩ := galois_fixed_eq_algebraMap (hfixed i hi)
            exact ⟨r, fun _ => hr⟩
          · exact ⟨0, fun h => absurd h hi⟩
        choose r hr using hr
        have hlinAG : ∑ i ∈ S, r i • B i = (0 : AG) := by
          apply Subtype.ext
          change (∑ i ∈ S, r i • B i).1 = 0
          rw [AddSubmonoidClass.coe_finsetSum]
          have hterm : ∀ i ∈ S, (r i • B i).1 = algebraMap L A (d i) * (B i).1 := by
            intro i hi
            rw [Subalgebra.coe_smul, Algebra.smul_def, IsScalarTower.algebraMap_apply K L A,
              hr i hi]
          rw [Finset.sum_congr rfl hterm]
          simpa [galoisDescentMap, map_sum] using hdsum
        have hri₀ : r i₀ = 0 :=
          linearIndependent_iff'.mp B.linearIndependent S r hlinAG i₀ hi₀S
        have h10 : (1 : L) = 0 := by
          calc (1 : L) = d i₀ := hdi₀.symm
            _ = algebraMap K L (r i₀) := (hr i₀ hi₀S).symm
            _ = algebraMap K L 0 := by rw [hri₀]
            _ = 0 := map_zero _
        exact absurd h10 one_ne_zero
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨S, c, rfl⟩ := hrep z
  have hc0 := hmin S.card S rfl c hz
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [hc0 i hi, TensorProduct.zero_tmul]

end AffineDescent

/-! ## Part 2: Functoriality and Principal Localization Compatibility -/

section FunctorialityAndLocalization

private lemma galoisFixedMap_naturality {K L A B : Type*} [Field K] [Field L]
    [Algebra K L] [CommRing A] [Algebra K A] [Algebra L A] [IsScalarTower K L A]
    [MulSemiringAction (L ≃ₐ[K] L) A] (hsemA : IsGaloisSemilinear K L A)
    [CommRing B] [Algebra K B] [Algebra L B] [IsScalarTower K L B]
    [MulSemiringAction (L ≃ₐ[K] L) B] (hsemB : IsGaloisSemilinear K L B)
    (f : A →ₐ[L] B) (heq : ∀ (σ : L ≃ₐ[K] L) (a : A), f (σ • a) = σ • f a)
    (z : L ⊗[K] galoisFixedSubalgebra K L A hsemA) :
    f (galoisDescentMap K L A hsemA z) =
      galoisDescentMap K L B hsemB
        (Algebra.TensorProduct.map (AlgHom.id K L) (galoisFixedMap hsemA hsemB f heq) z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul l a =>
    simp [galoisDescentMap, galoisFixedMap, map_mul, AlgHom.commutes]
  | add z₁ z₂ ih₁ ih₂ =>
    simp [map_add, ih₁, ih₂]

private lemma galoisFixedMap_bijective_iff {K L A B : Type*} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [CommRing A] [Algebra K A] [Algebra L A] [IsScalarTower K L A]
    [MulSemiringAction (L ≃ₐ[K] L) A] (hsemA : IsGaloisSemilinear K L A)
    [CommRing B] [Algebra K B] [Algebra L B] [IsScalarTower K L B]
    [MulSemiringAction (L ≃ₐ[K] L) B] (hsemB : IsGaloisSemilinear K L B)
    (f : A →ₐ[L] B) (heq : ∀ (σ : L ≃ₐ[K] L) (a : A), f (σ • a) = σ • f a) :
    Function.Bijective f ↔ Function.Bijective (galoisFixedMap hsemA hsemB f heq) := by
  constructor
  · intro ⟨hfinj, hfsurj⟩
    refine ⟨fun a₁ a₂ h => Subtype.ext (hfinj (congrArg Subtype.val h)), fun b => ?_⟩
    obtain ⟨a, ha⟩ := hfsurj b.1
    have haG : ∀ σ : L ≃ₐ[K] L, σ • a = a := fun σ => by
      apply hfinj
      rw [heq σ a, ha, b.2 σ]
    exact ⟨⟨a, haG⟩, Subtype.ext ha⟩
  · intro hfG
    let eG : galoisFixedSubalgebra K L A hsemA ≃ₐ[K] galoisFixedSubalgebra K L B hsemB :=
      AlgEquiv.ofBijective (galoisFixedMap hsemA hsemB f heq) hfG
    let eT := Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[K] L) eG
    have hbijA : Function.Bijective (galoisDescentMap K L A hsemA) :=
      ⟨galoisDescentMap_injective hsemA, galoisDescentMap_surjective hsemA⟩
    have hbijB : Function.Bijective (galoisDescentMap K L B hsemB) :=
      ⟨galoisDescentMap_injective hsemB, galoisDescentMap_surjective hsemB⟩
    have hcomp : (f : A → B) ∘ galoisDescentMap K L A hsemA =
        galoisDescentMap K L B hsemB ∘ eT := by
      funext z
      exact galoisFixedMap_naturality hsemA hsemB f heq z
    have hbijComp : Function.Bijective ((f : A → B) ∘ galoisDescentMap K L A hsemA) := by
      rw [hcomp]
      exact hbijB.comp eT.bijective
    exact (Function.Bijective.of_comp_iff f hbijA).mp hbijComp

private lemma localization_away_galois_descent {K L A : Type*} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [CommRing A] [Algebra K A] [Algebra L A] [IsScalarTower K L A]
    [MulSemiringAction (L ≃ₐ[K] L) A] (hsem : IsGaloisSemilinear K L A)
    (s : galoisFixedSubalgebra K L A hsem) :
    ∃ (act : MulSemiringAction (L ≃ₐ[K] L) (Localization.Away s.1))
      (hsemLoc : @IsGaloisSemilinear K L (Localization.Away s.1) _ _ _ _ _ act),
      (∀ (σ : L ≃ₐ[K] L) (a : A),
        @HSMul.hSMul _ _ _ (@instHSMul _ _ act.toSMul) σ (algebraMap A (Localization.Away s.1) a) =
          algebraMap A (Localization.Away s.1) (σ • a)) ∧
      Nonempty (Localization.Away s ≃ₐ[K]
        @galoisFixedSubalgebra K L (Localization.Away s.1) _ _ _ _ _ _ _ act hsemLoc) := by
  let _ : Fintype (L ≃ₐ[K] L) := Fintype.ofFinite (L ≃ₐ[K] L)
  let locHom : (L ≃ₐ[K] L) → (Localization.Away s.1 →+* Localization.Away s.1) := fun σ =>
    IsLocalization.Away.lift s.1 (g := (algebraMap A (Localization.Away s.1)).comp
      (MulSemiringAction.toRingHom (L ≃ₐ[K] L) A σ)) (by
        change IsUnit (algebraMap A (Localization.Away s.1) (σ • s.1))
        rw [s.2 σ]
        exact IsLocalization.Away.algebraMap_isUnit s.1)
  have hloc_alg : ∀ (σ : L ≃ₐ[K] L) (a : A),
      locHom σ (algebraMap A (Localization.Away s.1) a) =
        algebraMap A (Localization.Away s.1) (σ • a) := fun σ a => by
    simp [locHom]
  have hloc_one : locHom 1 = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers s.1)
    ext a
    simp [hloc_alg]
  have hloc_mul : ∀ σ τ : L ≃ₐ[K] L, locHom (σ * τ) = (locHom σ).comp (locHom τ) := by
    intro σ τ
    apply IsLocalization.ringHom_ext (Submonoid.powers s.1)
    ext a
    simp [hloc_alg, mul_smul]
  let act : MulSemiringAction (L ≃ₐ[K] L) (Localization.Away s.1) :=
    { smul := fun σ x => locHom σ x
      one_smul := fun x => by change locHom 1 x = x; rw [hloc_one]; rfl
      mul_smul := fun σ τ x => by
        change locHom (σ * τ) x = locHom σ (locHom τ x)
        rw [hloc_mul]; rfl
      smul_zero := fun σ => map_zero (locHom σ)
      smul_add := fun σ x y => map_add (locHom σ) x y
      smul_one := fun σ => map_one (locHom σ)
      smul_mul := fun σ x y => map_mul (locHom σ) x y }
  have hsemLoc : @IsGaloisSemilinear K L (Localization.Away s.1) _ _ _ _ _ act := by
    intro σ c
    change locHom σ (algebraMap L (Localization.Away s.1) c) =
      algebraMap L (Localization.Away s.1) (σ c)
    rw [IsScalarTower.algebraMap_apply L A (Localization.Away s.1), hloc_alg σ (algebraMap L A c),
      hsem σ c, ← IsScalarTower.algebraMap_apply L A (Localization.Away s.1)]
  let _ : MulSemiringAction (L ≃ₐ[K] L) (Localization.Away s.1) := act
  let AG := galoisFixedSubalgebra K L A hsem
  let LocG := galoisFixedSubalgebra K L (Localization.Away s.1) hsemLoc
  let incl : AG →ₐ[K] LocG :=
    { toFun := fun a => ⟨algebraMap A (Localization.Away s.1) a.1, fun σ => by
        change locHom σ (algebraMap A (Localization.Away s.1) a.1) =
          algebraMap A (Localization.Away s.1) a.1
        rw [hloc_alg, a.2 σ]⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ _ _)
      commutes' := fun r => Subtype.ext (by
        change algebraMap A (Localization.Away s.1) (algebraMap K A r) =
          algebraMap K (Localization.Away s.1) r
        rw [← IsScalarTower.algebraMap_apply K A (Localization.Away s.1)]) }
  have hsUnit : IsUnit (incl s) := by
    obtain ⟨u, hu⟩ := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away s.1) s.1
    have hinvG : ∀ σ : L ≃ₐ[K] L, σ • (↑u⁻¹ : Localization.Away s.1) = ↑u⁻¹ := by
      intro σ
      have h1 : σ • (algebraMap A (Localization.Away s.1) s.1 * (↑u⁻¹ : Localization.Away s.1)) =
          1 := by
        rw [← hu, Units.mul_inv, smul_one]
      rw [smul_mul', show σ • algebraMap A (Localization.Away s.1) s.1 =
          algebraMap A (Localization.Away s.1) s.1 by
        change locHom σ _ = _; rw [hloc_alg, s.2 σ]] at h1
      have h2 := congrArg (fun x => (↑u⁻¹ : Localization.Away s.1) * x) h1
      rw [← mul_assoc, ← hu, Units.inv_mul, one_mul, mul_one] at h2
      exact h2
    refine isUnit_iff_exists_inv.mpr ⟨⟨↑u⁻¹, hinvG⟩, Subtype.ext ?_⟩
    change algebraMap A (Localization.Away s.1) s.1 * ↑u⁻¹ = 1
    rw [← hu, Units.mul_inv]
  let ψRing : Localization.Away s →+* LocG :=
    IsLocalization.Away.lift s (g := incl.toRingHom) hsUnit
  have hψRing_alg : ∀ a : AG, ψRing (algebraMap AG (Localization.Away s) a) = incl a := fun a =>
    IsLocalization.lift_eq _ a
  let ψ : Localization.Away s →ₐ[K] LocG :=
    { toRingHom := ψRing
      commutes' := fun r => by
        change ψRing (algebraMap K (Localization.Away s) r) = algebraMap K LocG r
        rw [IsScalarTower.algebraMap_apply K AG (Localization.Away s), hψRing_alg,
          AlgHom.commutes] }
  have hψ_alg : ∀ a : AG, ψ (algebraMap AG (Localization.Away s) a) = incl a := hψRing_alg
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨⟨a, ⟨d, k, hk⟩⟩, hxmk⟩ := IsLocalization.surj (Submonoid.powers s) x
    dsimp only at hxmk hk
    have h0 : algebraMap A (Localization.Away s.1) a.1 = 0 := by
      have h1 := congrArg (fun z : LocG => z.1) (congrArg ψ hxmk)
      rw [map_mul, hx, zero_mul, hψ_alg a] at h1
      exact h1.symm
    have hex := (IsLocalization.map_eq_zero_iff (Submonoid.powers s.1)
      (Localization.Away s.1) a.1).mp h0
    obtain ⟨⟨c, m, hm⟩, hca⟩ := hex
    dsimp only at hm hca
    have hsm : s ^ m * a = 0 := by
      apply Subtype.ext
      change s.1 ^ m * a.1 = 0
      rw [hm]
      exact hca
    have ha0 : algebraMap AG (Localization.Away s) a = 0 :=
      (IsLocalization.map_eq_zero_iff (Submonoid.powers s) (Localization.Away s) a).mpr
        ⟨⟨s ^ m, m, rfl⟩, hsm⟩
    rw [ha0, ← hk] at hxmk
    have hu : IsUnit (algebraMap AG (Localization.Away s) (s ^ k)) := by
      rw [map_pow]
      exact (IsLocalization.Away.algebraMap_isUnit s).pow k
    exact hu.mul_left_eq_zero.mp hxmk
  have hψ_surj : Function.Surjective ψ := by
    intro z
    obtain ⟨⟨a, ⟨d, m, hm⟩⟩, hz⟩ := IsLocalization.surj (Submonoid.powers s.1) z.1
    dsimp only at hz hm
    have hex_k : ∀ σ : L ≃ₐ[K] L, ∃ k : ℕ, s.1 ^ k * (σ • a) = s.1 ^ k * a := by
      intro σ
      have heq : algebraMap A (Localization.Away s.1) (σ • a) =
          algebraMap A (Localization.Away s.1) a := by
        have h1 := congrArg (fun w => locHom σ w) hz
        rw [map_mul, hloc_alg, hloc_alg] at h1
        have hsm : σ • (s.1 ^ m) = s.1 ^ m := by
          rw [smul_pow', s.2 σ]
        rw [← hm, hsm] at h1
        have hzσ : locHom σ z.1 = z.1 := z.2 σ
        rw [hzσ, hm] at h1
        exact h1.symm.trans hz
      obtain ⟨⟨c, k, hk⟩, hck⟩ :=
        (IsLocalization.eq_iff_exists (Submonoid.powers s.1) (Localization.Away s.1)).mp heq
      dsimp only at hk hck
      exact ⟨k, by rw [hk]; exact hck⟩
    choose kf hkf using hex_k
    let N : ℕ := Finset.univ.sup kf
    have ha'G : ∀ σ : L ≃ₐ[K] L, σ • (s.1 ^ N * a) = s.1 ^ N * a := by
      intro σ
      have hle : kf σ ≤ N := Finset.le_sup (Finset.mem_univ σ)
      have hN : s.1 ^ N = s.1 ^ (N - kf σ) * s.1 ^ (kf σ) := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      rw [smul_mul', smul_pow', s.2 σ, hN, mul_assoc, hkf σ, ← mul_assoc]
    let a' : AG := ⟨s.1 ^ N * a, ha'G⟩
    let x : Localization.Away s :=
      IsLocalization.mk' (Localization.Away s) a' (⟨s ^ (m + N), m + N, rfl⟩ : Submonoid.powers s)
    refine ⟨x, Subtype.ext ?_⟩
    have hxmul : x * algebraMap AG (Localization.Away s) (s ^ (m + N)) =
        algebraMap AG (Localization.Away s) a' :=
      IsLocalization.mk'_spec (Localization.Away s) a' (⟨s ^ (m + N), m + N, rfl⟩ : Submonoid.powers s)
    have hψmul := congrArg (fun w : LocG => w.1) (congrArg ψ hxmul)
    rw [map_mul, hψ_alg a', hψ_alg (s ^ (m + N))] at hψmul
    change (ψ x).1 * algebraMap A (Localization.Away s.1) (s.1 ^ (m + N)) =
      algebraMap A (Localization.Away s.1) (s.1 ^ N * a) at hψmul
    have hzmul : z.1 * algebraMap A (Localization.Away s.1) (s.1 ^ (m + N)) =
        algebraMap A (Localization.Away s.1) (s.1 ^ N * a) := by
      rw [pow_add, map_mul, map_mul, ← mul_assoc, hm, hz, mul_comm]
    have heq' : (ψ x).1 * algebraMap A (Localization.Away s.1) (s.1 ^ (m + N)) =
        z.1 * algebraMap A (Localization.Away s.1) (s.1 ^ (m + N)) :=
      hψmul.trans hzmul.symm
    have hu : IsUnit (algebraMap A (Localization.Away s.1) (s.1 ^ (m + N))) := by
      rw [map_pow]
      exact (IsLocalization.Away.algebraMap_isUnit s.1).pow (m + N)
    exact hu.mul_right_cancel heq'
  exact ⟨act, hsemLoc, hloc_alg, ⟨AlgEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩⟩⟩

end FunctorialityAndLocalization

/-! ## Part 3: Orbit-in-Affine Cover Criterion and Projective Hyperplane Avoidance -/

section SufficientConditions

private lemma orbit_in_affine_cover {G Y : Type*} [Group G] [Fintype G] [MulAction G Y]
    (𝒜 : Set (Set Y))
    (htrans : ∀ (σ : G) {U : Set Y}, U ∈ 𝒜 → (fun y => σ • y) '' U ∈ 𝒜)
    (hinter : ∀ {U V : Set Y}, U ∈ 𝒜 → V ∈ 𝒜 → U ∩ V ∈ 𝒜)
    (horbit : ∀ y : Y, ∃ U ∈ 𝒜, ∀ σ : G, σ • y ∈ U) :
    ∀ y : Y, ∃ V ∈ 𝒜, y ∈ V ∧ ∀ σ : G, (fun z => σ • z) '' V = V := by
  intro y
  obtain ⟨U, hU, horbU⟩ := horbit y
  let V : Set Y := ⋂ σ : G, (fun z => σ • z) '' U
  have hV_mem : V ∈ 𝒜 := by
    have hfin : ∀ S : Finset G, S.Nonempty →
        (⋂ σ ∈ S, (fun z => σ • z) '' U) ∈ 𝒜 := by
      intro S
      induction S using Finset.cons_induction with
      | empty => intro h; exact absurd h Finset.not_nonempty_empty
      | cons a S ha ih =>
        intro _
        by_cases hS : S.Nonempty
        · have heq : (⋂ σ ∈ Finset.cons a S ha, (fun z => σ • z) '' U) =
              ((fun z => a • z) '' U) ∩ (⋂ σ ∈ S, (fun z => σ • z) '' U) := by
            ext z; simp
          rw [heq]
          exact hinter (htrans a hU) (ih hS)
        · rw [Finset.not_nonempty_iff_eq_empty] at hS
          subst hS
          have heq : (⋂ σ ∈ Finset.cons a ∅ ha, (fun z => σ • z) '' U) =
              (fun z => a • z) '' U := by
            ext z; simp
          rw [heq]
          exact htrans a hU
    have huniv : V = ⋂ σ ∈ (Finset.univ : Finset G), (fun z => σ • z) '' U := by
      ext z; simp [V]
    rw [huniv]
    exact hfin Finset.univ ⟨1, Finset.mem_univ 1⟩
  have hyV : y ∈ V := by
    rw [Set.mem_iInter]
    intro σ
    exact ⟨σ⁻¹ • y, horbU σ⁻¹, smul_inv_smul σ y⟩
  have hVinv : ∀ τ : G, (fun z => τ • z) '' V = V := by
    intro τ
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [Set.mem_iInter] at hw ⊢
      intro σ
      obtain ⟨u, hu, hwu⟩ := hw (τ⁻¹ * σ)
      refine ⟨u, hu, ?_⟩
      dsimp only at hwu ⊢
      rw [← hwu, ← mul_smul, mul_inv_cancel_left]
    · intro hz
      refine ⟨τ⁻¹ • z, ?_, smul_inv_smul τ z⟩
      rw [Set.mem_iInter] at hz ⊢
      intro σ
      obtain ⟨u, hu, hzu⟩ := hz (τ * σ)
      refine ⟨u, hu, ?_⟩
      dsimp only at hzu ⊢
      rw [← hzu, ← mul_smul, inv_mul_cancel_left]
  exact ⟨V, hV_mem, hyV, hVinv⟩

private lemma projective_hyperplane_avoidance {L : Type*} [Field L] [Infinite L]
    (d : ℕ) (S : Finset (Fin (d + 1) → L)) (hne : ∀ v ∈ S, v ≠ 0) :
    ∃ H : Fin (d + 1) → L, ∀ v ∈ S, ∑ i : Fin (d + 1), H i * v i ≠ 0 := by
  let poly : (Fin (d + 1) → L) → Polynomial L :=
    fun v => ∑ i : Fin (d + 1), Polynomial.C (v i) * Polynomial.X ^ (i : ℕ)
  have hpoly_ne : ∀ v ∈ S, poly v ≠ 0 := by
    intro v hv h0
    apply hne v hv
    funext i
    have hcoeff := congrArg (fun p : Polynomial L => p.coeff (i : ℕ)) h0
    simp only [poly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_zero, mul_ite, mul_one, mul_zero] at hcoeff
    rw [Finset.sum_eq_single i] at hcoeff
    · simpa using hcoeff
    · intro j _ hji
      have : (i : ℕ) ≠ (j : ℕ) := fun h => hji (Fin.ext h.symm)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ i) h
  let P : Polynomial L := ∏ v ∈ S, poly v
  have hPne : P ≠ 0 := Finset.prod_ne_zero_iff.mpr hpoly_ne
  obtain ⟨t₀, ht₀⟩ := Infinite.exists_notMem_finset P.roots.toFinset
  have hPeval : P.eval t₀ ≠ 0 := by
    intro h0
    apply ht₀
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne]
    exact h0
  refine ⟨fun i => t₀ ^ (i : ℕ), fun v hv hzero => hPeval ?_⟩
  have hveval : (poly v).eval t₀ = 0 := by
    simp only [poly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    simpa [mul_comm] using hzero
  simp only [P, Polynomial.eval_prod]
  exact Finset.prod_eq_zero hv hveval

end SufficientConditions

/-! ## Part 4: Concrete `ℂ / ℝ` Non-Descent Counterexample (`DoubledOriginC`) -/

section DoubledOriginCounterexample

private lemma conj_eval_poly (f : Polynomial ℂ) (z : ℂ) :
    (f.map (starRingEnd ℂ)).eval (starRingEnd ℂ z) = starRingEnd ℂ (f.eval z) := by
  rw [Polynomial.eval_map, Polynomial.eval₂_hom]

private lemma conjSpecC_pointPrimeC (z : ℂ) :
    conjSpecC (pointPrimeC z) = pointPrimeC (starRingEnd ℂ z) := by
  apply PrimeSpectrum.ext
  ext f
  change f.map (starRingEnd ℂ) ∈ RingHom.ker (Polynomial.evalRingHom z) ↔
    f ∈ RingHom.ker (Polynomial.evalRingHom (starRingEnd ℂ z))
  simp only [RingHom.mem_ker, Polynomial.coe_evalRingHom]
  have h := conj_eval_poly (f.map (starRingEnd ℂ)) z
  have hmap : (f.map (starRingEnd ℂ)).map (starRingEnd ℂ) = f := by
    rw [Polynomial.map_map]
    have hcomp : (starRingEnd ℂ).comp (starRingEnd ℂ) = RingHom.id ℂ := by
      ext w; simp
    rw [hcomp, Polynomial.map_id]
  rw [hmap] at h
  constructor
  · intro hz
    rw [h, hz, map_zero]
  · intro hz
    have h1 := congrArg (starRingEnd ℂ) hz
    rw [h, map_zero, starRingEnd_self_apply] at h1
    exact h1

private lemma conjSpecC_origin : conjSpecC (pointPrimeC 0) = pointPrimeC 0 := by
  rw [conjSpecC_pointPrimeC, map_zero]

private lemma conjSpecC_invol (p : PrimeSpectrum (Polynomial ℂ)) :
    conjSpecC (conjSpecC p) = p := by
  apply PrimeSpectrum.ext
  ext f
  change (f.map (starRingEnd ℂ)).map (starRingEnd ℂ) ∈ p.asIdeal ↔ f ∈ p.asIdeal
  rw [Polynomial.map_map]
  have hcomp : (starRingEnd ℂ).comp (starRingEnd ℂ) = RingHom.id ℂ := by
    ext w; simp
  rw [hcomp, Polynomial.map_id]

private lemma conjDoubledOrigin_invol (x : DoubledOriginC) :
    conjDoubledOrigin (conjDoubledOrigin x) = x := by
  cases x with
  | none =>
    simp [conjDoubledOrigin, originPlus, originMinus]
  | some p =>
    by_cases hp : p = pointPrimeC 0
    · subst hp
      simp [conjDoubledOrigin, originPlus, originMinus]
    · have hcp : conjSpecC p ≠ pointPrimeC 0 := by
        intro h
        apply hp
        have h1 := congrArg conjSpecC h
        rw [conjSpecC_invol, conjSpecC_origin] at h1
        exact h1
      simp [conjDoubledOrigin, hp, hcp, conjSpecC_invol]

private lemma conjDoubledOrigin_preimage_open (U : Set DoubledOriginC)
    (hU : IsDoubledOriginOpen U) :
    IsDoubledOriginOpen (conjDoubledOrigin ⁻¹' U) := by
  have hcont : Continuous conjSpecC :=
    PrimeSpectrum.continuous_comap (Polynomial.mapRingHom (starRingEnd ℂ))
  have h1 : chartPlus ⁻¹' (conjDoubledOrigin ⁻¹' U) = conjSpecC ⁻¹' (chartMinus ⁻¹' U) := by
    ext p
    by_cases hp : p = pointPrimeC 0
    · subst hp
      simp [chartPlus, chartMinus, conjDoubledOrigin, originMinus, conjSpecC_origin]
    · have hcp : conjSpecC p ≠ pointPrimeC 0 := by
        intro h
        apply hp
        have h0 := congrArg conjSpecC h
        rw [conjSpecC_invol, conjSpecC_origin] at h0
        exact h0
      simp [chartPlus, chartMinus, conjDoubledOrigin, hp, hcp]
  have h2 : chartMinus ⁻¹' (conjDoubledOrigin ⁻¹' U) = conjSpecC ⁻¹' (chartPlus ⁻¹' U) := by
    ext p
    by_cases hp : p = pointPrimeC 0
    · subst hp
      simp [chartPlus, chartMinus, conjDoubledOrigin, originPlus, conjSpecC_origin]
    · simp [chartPlus, chartMinus, conjDoubledOrigin, hp]
  exact ⟨h1 ▸ hU.2.preimage hcont, h2 ▸ hU.1.preimage hcont⟩

private lemma doubledOrigin_not_separated (U V : Set DoubledOriginC)
    (hU : IsDoubledOriginOpen U) (h0U : originPlus ∈ U)
    (hV : IsDoubledOriginOpen V) (h0V : originMinus ∈ V) :
    ∃ p : PrimeSpectrum (Polynomial ℂ), p ≠ pointPrimeC 0 ∧ some p ∈ U ∩ V := by
  let botP : PrimeSpectrum (Polynomial ℂ) := ⟨⊥, Ideal.isPrime_bot⟩
  have hbot_ne : botP ≠ pointPrimeC 0 := by
    intro h
    have hX : Polynomial.X ∈ (pointPrimeC 0).asIdeal := by
      simp [pointPrimeC, RingHom.mem_ker]
    rw [← h] at hX
    exact Polynomial.X_ne_zero (Ideal.mem_bot.mp hX)
  have hbot_mem : ∀ W : Set (PrimeSpectrum (Polynomial ℂ)),
      IsOpen W → W.Nonempty → botP ∈ W := by
    intro W hW ⟨q, hq⟩
    rw [PrimeSpectrum.isOpen_iff] at hW
    obtain ⟨S, hS⟩ := hW
    have hmem : ∀ p : PrimeSpectrum (Polynomial ℂ), p ∈ W ↔ ¬ S ⊆ p.asIdeal := fun p => by
      rw [← Set.notMem_compl_iff, hS, PrimeSpectrum.mem_zeroLocus]
    rw [hmem] at hq ⊢
    intro hle
    exact hq (le_trans hle (SetLike.coe_subset_coe.mpr (bot_le : botP.asIdeal ≤ q.asIdeal)))
  have hUmem : botP ∈ chartPlus ⁻¹' U := hbot_mem _ hU.1 ⟨pointPrimeC 0, h0U⟩
  have hVmem : botP ∈ chartMinus ⁻¹' V :=
    hbot_mem _ hV.2 ⟨pointPrimeC 0, by simpa [chartMinus, originMinus] using h0V⟩
  refine ⟨botP, hbot_ne, hUmem, ?_⟩
  simpa [chartMinus, hbot_ne] using hVmem

private lemma doubledOrigin_no_section_separation (U : Set DoubledOriginC)
    (hU : IsDoubledOriginOpen U) (h0U : originPlus ∈ U)
    (hinv : conjDoubledOrigin ⁻¹' U = U) :
    originMinus ∈ U ∧
    ∀ (a1 b1 a2 b2 : Polynomial ℂ),
      (∀ p ∈ chartPlus ⁻¹' U, b1 ∉ p.asIdeal) →
      (∀ p ∈ chartMinus ⁻¹' U, b2 ∉ p.asIdeal) →
      (∀ z : ℂ, z ≠ 0 → some (pointPrimeC z) ∈ U →
        a1.eval z * b2.eval z = a2.eval z * b1.eval z) →
      a1 * b2 = a2 * b1 ∧ a1.eval 0 * b2.eval 0 = a2.eval 0 * b1.eval 0 := by
  have h0minus : originMinus ∈ U := by
    rw [← hinv]
    change conjDoubledOrigin originMinus ∈ U
    simpa [conjDoubledOrigin, originMinus] using h0U
  refine ⟨h0minus, fun a1 b1 a2 b2 _ _ hagree => ?_⟩
  have hopen := hU.1
  rw [PrimeSpectrum.isOpen_iff] at hopen
  obtain ⟨S, hS⟩ := hopen
  have hmemU : ∀ p : PrimeSpectrum (Polynomial ℂ),
      p ∈ chartPlus ⁻¹' U ↔ ¬ S ⊆ p.asIdeal := fun p => by
    rw [← Set.notMem_compl_iff, hS, PrimeSpectrum.mem_zeroLocus]
  have hnotle : ¬ S ⊆ (pointPrimeC 0).asIdeal := (hmemU (pointPrimeC 0)).mp h0U
  rw [Set.not_subset] at hnotle
  obtain ⟨f, hfS, hf0⟩ := hnotle
  have hf_ne : f ≠ 0 := by
    intro h0; subst h0; exact hf0 (Ideal.zero_mem _)
  let Q : Polynomial ℂ := Polynomial.X * f * (a1 * b2 - a2 * b1)
  have hQeval : ∀ z : ℂ, Q.eval z = 0 := by
    intro z
    by_cases hz : z = 0
    · subst hz; simp [Q]
    · by_cases hfz : f.eval z = 0
      · simp [Q, hfz]
      · have hpz : pointPrimeC z ∈ chartPlus ⁻¹' U := by
          rw [hmemU]
          intro hsub
          apply hfz
          have hfz' : f ∈ (pointPrimeC z).asIdeal := hsub hfS
          simpa [pointPrimeC, RingHom.mem_ker] using hfz'
        have hdiff : (a1 * b2 - a2 * b1).eval z = 0 := by
          simp only [Polynomial.eval_sub, Polynomial.eval_mul, sub_eq_zero]
          exact hagree z hz hpz
        simp [Q, hdiff]
  have hQzero : Q = 0 := by
    by_contra hQne
    let _ : Infinite ℂ := Infinite.of_injective ((↑) : ℕ → ℂ) Nat.cast_injective
    obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset Q.roots.toFinset
    apply hz
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQne]
    exact hQeval z
  have hXf_ne : Polynomial.X * f ≠ 0 := mul_ne_zero Polynomial.X_ne_zero hf_ne
  have hdiff0 : a1 * b2 - a2 * b1 = 0 :=
    (mul_eq_zero.mp hQzero).resolve_left hXf_ne
  have heq : a1 * b2 = a2 * b1 := sub_eq_zero.mp hdiff0
  refine ⟨heq, ?_⟩
  have hev := congrArg (fun p : Polynomial ℂ => p.eval 0) heq
  simpa [Polynomial.eval_mul] using hev

end DoubledOriginCounterexample

end OMA.S_mo_277982.Proof

theorem OMA.solution : type_of% @OMA.S_mo_277982.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K L A _ _ _ _ _ _ _ _ _ _ hsem
    exact ⟨⟨OMA.S_mo_277982.Proof.galoisDescentMap_injective hsem,
        OMA.S_mo_277982.Proof.galoisDescentMap_surjective hsem⟩,
      OMA.S_mo_277982.Proof.galoisDescentMap_equivariant hsem⟩
  · intro K L A B _ _ _ _ _ _ _ _ _ _ hsemA _ _ _ _ _ hsemB f heq
    exact ⟨OMA.S_mo_277982.Proof.galoisFixedMap_naturality hsemA hsemB f heq,
      OMA.S_mo_277982.Proof.galoisFixedMap_bijective_iff hsemA hsemB f heq⟩
  · intro K L A _ _ _ _ _ _ _ _ _ _ hsem s
    exact OMA.S_mo_277982.Proof.localization_away_galois_descent hsem s
  · intro G Y _ _ _ 𝒜 htrans hinter horbit
    exact OMA.S_mo_277982.Proof.orbit_in_affine_cover 𝒜 htrans hinter horbit
  · intro L _ _ d S hne
    exact OMA.S_mo_277982.Proof.projective_hyperplane_avoidance d S hne
  · refine ⟨Option.some_ne_none _, ?_, rfl,
      OMA.S_mo_277982.Proof.conjDoubledOrigin_invol,
      OMA.S_mo_277982.Proof.conjDoubledOrigin_preimage_open,
      OMA.S_mo_277982.Proof.doubledOrigin_not_separated,
      OMA.S_mo_277982.Proof.doubledOrigin_no_section_separation⟩
    simp [OMA.S_mo_277982.conjDoubledOrigin, OMA.S_mo_277982.originPlus,
      OMA.S_mo_277982.originMinus]
