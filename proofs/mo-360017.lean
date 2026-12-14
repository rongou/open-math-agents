import OMAStatements.S_mo_360017
import Mathlib

-- Problem: mo-360017
-- Upstream: https://mathoverflow.net/questions/360017
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_360017
open OMA.S_mo_360017

theorem selfZero {R : Type} [CommRing R] {g : Nat} (u : SurfaceH1 R g) :
    omega u u = 0 := by
  unfold omega
  apply Finset.sum_eq_zero
  intro i hi
  ring

theorem skew {R : Type} [CommRing R] {g : Nat} (u v : SurfaceH1 R g) :
    omega u v = -omega v u := by
  unfold omega
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem isotropicImage {R : Type} [CommRing R] {g : Nat} (X : Bounding3Manifold R g)
    (a b : X.H2rel) : omega (X.bdry a) (X.bdry b) = 0 := by
  rw [X.pl_duality, X.exact_im_ker, X.pl_zero_right]

theorem linComb_eq {R : Type} [CommRing R] {g k : Nat}
    (v : Fin k → SurfaceH1 R g) (c : Fin k → R) :
    Fintype.linearCombination R v c = h1LinComb c v := by
  rw [Fintype.linearCombination_apply]
  funext j
  simp [h1LinComb, Finset.sum_apply, Prod.fst_sum, Prod.snd_sum, Prod.ext_iff]

theorem add_eq {R : Type} [CommRing R] {g : Nat} (u v : SurfaceH1 R g) :
    h1Add u v = u + v := rfl

def pairing {R : Type} [CommRing R] {g : Nat} :
    SurfaceH1 R g →ₗ[R] SurfaceH1 R g →ₗ[R] R where
  toFun u :=
    { toFun := omega u
      map_add' := by
        intro v w
        unfold omega
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        change (u i).1 * ((v i).2 + (w i).2) - (u i).2 * ((v i).1 + (w i).1) = _
        ring
      map_smul' := by
        intro c v
        unfold omega
        change _ = c * _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        change (u i).1 * (c * (v i).2) - (u i).2 * (c * (v i).1) = _
        ring }
  map_add' := by
    intro u v
    apply LinearMap.ext
    intro w
    change omega (u + v) w = omega u w + omega v w
    unfold omega
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    change ((u i).1 + (v i).1) * (w i).2 - ((u i).2 + (v i).2) * (w i).1 = _
    ring
  map_smul' := by
    intro c u
    apply LinearMap.ext
    intro w
    change omega (c • u) w = c * omega u w
    unfold omega
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    change (c * (u i).1) * (w i).2 - (c * (u i).2) * (w i).1 = _
    ring

theorem omegaA {R : Type} [CommRing R] {g : Nat} (u : SurfaceH1 R g) (i : Fin g) :
    omega (basisA i) u = (u i).2 := by
  unfold omega
  rw [Finset.sum_eq_single i]
  · simp [basisA]
  · intro j hj hji
    simp [basisA, hji]
  · simp

theorem omegaB {R : Type} [CommRing R] {g : Nat} (u : SurfaceH1 R g) (i : Fin g) :
    omega (basisB i) u = -(u i).1 := by
  unfold omega
  rw [Finset.sum_eq_single i]
  · simp [basisB]
  · intro j hj hji
    simp [basisB, hji]
  · simp

theorem pairing_inj {F : Type} [Field F] {g : Nat} :
    Function.Injective (pairing (R := F) (g := g)).flip := by
  apply (injective_iff_map_eq_zero _).2
  intro u hu
  funext i
  have ha := LinearMap.congr_fun hu (basisA i)
  have hb := LinearMap.congr_fun hu (basisB i)
  change omega (basisA i) u = 0 at ha
  change omega (basisB i) u = 0 at hb
  rw [omegaA] at ha
  rw [omegaB, neg_eq_zero] at hb
  exact Prod.ext hb ha


theorem pairing_surj {F : Type} [Field F] {g : Nat} :
    Function.Surjective (pairing (R := F) (g := g)).flip := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank _).mp pairing_inj
  exact Subspace.dual_finrank_eq.symm

theorem dualVectors {F : Type} [Field F] {g : Nat} (v : Fin g → SurfaceH1 F g)
    (hv : ∀ c : Fin g → F, h1LinComb c v = (fun _ => (0, 0)) → ∀ i, c i = 0) :
    ∃ t : Fin g → SurfaceH1 F g, ∀ i j, omega (v i) (t j) = if i = j then 1 else 0 := by
  classical
  let f := Fintype.linearCombination F v
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro c hc
    have hc' : h1LinComb c v = (fun _ => (0, 0)) := by
      rw [← linComb_eq]
      exact hc
    funext i
    exact hv c hc' i
  have hx (j : Fin g) : ∃ t : SurfaceH1 F g, ∀ i, omega (v i) t = if i = j then 1 else 0 := by
    obtain ⟨l, hl⟩ := LinearMap.dualMap_surjective_of_injective hf (LinearMap.proj j)
    obtain ⟨t, ht⟩ := pairing_surj l
    refine ⟨t, fun i => ?_⟩
    have h := LinearMap.congr_fun hl (Pi.single i 1)
    rw [LinearMap.dualMap_apply] at h
    have hf' : f (Pi.single i 1) = v i := by
      simp [f, Fintype.linearCombination_apply, Pi.single_apply]
    rw [hf', ← ht] at h
    change omega (v i) t = (Pi.single i (1 : F) : Fin g → F) j at h
    simpa [Pi.single_apply, eq_comm] using h
  choose t ht using hx
  exact ⟨t, fun i j => ht j i⟩

theorem omega_add_right {R : Type} [CommRing R] {g : Nat} (u v w : SurfaceH1 R g) :
    omega u (v+w) = omega u v + omega u w :=
  (pairing u).map_add v w

theorem omega_add_left {R : Type} [CommRing R] {g : Nat} (u v w : SurfaceH1 R g) :
    omega (u+v) w = omega u w + omega v w :=
  (pairing.flip w).map_add u v

theorem omega_comb_right {R : Type} [CommRing R] {g k : Nat}
    (u : SurfaceH1 R g) (v : Fin k → SurfaceH1 R g) (c : Fin k → R) :
    omega u (Fintype.linearCombination R v c) = ∑ i, c i * omega u (v i) := by
  change (pairing u) _ = _
  simp [Fintype.linearCombination_apply, map_sum, map_smul, smul_eq_mul, pairing]

theorem omega_comb_left {R : Type} [CommRing R] {g k : Nat}
    (u : SurfaceH1 R g) (v : Fin k → SurfaceH1 R g) (c : Fin k → R) :
    omega (Fintype.linearCombination R v c) u = ∑ i, c i * omega (v i) u := by
  change (pairing.flip u) _ = _
  simp [Fintype.linearCombination_apply, map_sum, map_smul, smul_eq_mul, pairing]

theorem extension {F : Type} [Field F] {g : Nat} (v : Fin g → SurfaceH1 F g)
    (hv : ∀ c : Fin g → F, h1LinComb c v = (fun _ => (0, 0)) → ∀ i, c i = 0)
    (hi : ∀ i j, omega (v i) (v j) = 0) :
    ∃ w : Fin g → SurfaceH1 F g,
        (∀ i j : Fin g, omega (w i) (w j) = 0) ∧
        (∀ i j : Fin g, omega (v i) (w j) = if i = j then 1 else 0) ∧
        (∀ u : SurfaceH1 F g, ∃ a b : Fin g → F,
          u = h1Add (h1LinComb a v) (h1LinComb b w)) := by
  classical
  obtain ⟨t, ht⟩ := dualVectors v hv
  let c (j i : Fin g) := if i < j then omega (t i) (t j) else 0
  let q (j : Fin g) := Fintype.linearCombination F v (c j)
  let w (j : Fin g) := t j + q j
  have hq (i j : Fin g) : omega (v i) (q j) = 0 := by
    simp [q, omega_comb_right, hi]
  have hqt (i j : Fin g) : omega (q i) (t j) = c i j := by
    simp [q, omega_comb_left, ht]
  have htq (i j : Fin g) : omega (t i) (q j) = -c j i := by
    rw [skew, hqt]
  have hqq (i j : Fin g) : omega (q i) (q j) = 0 := by
    change omega (Fintype.linearCombination F v (c i)) (q j) = 0
    simp [omega_comb_left, hq]
  have hw (i j : Fin g) : omega (v i) (w j) = if i = j then 1 else 0 := by
    simp [w, omega_add_right, hq, ht]
  have hww (i j : Fin g) : omega (w i) (w j) = 0 := by
    simp only [w, omega_add_left, omega_add_right, hqt, htq, hqq, add_zero]
    rcases lt_trichotomy i j with h | rfl | h
    · simp [c, h, not_lt_of_gt h]
    · simp [c, selfZero]
    · simp only [c, h, not_lt_of_gt h, if_true, if_false, neg_zero, add_zero]
      rw [skew (t j) (t i)]
      ring
  refine ⟨w, hww, hw, ?_⟩
  let f : ((Fin g → F) × (Fin g → F)) →ₗ[F] SurfaceH1 F g :=
    (Fintype.linearCombination F v).coprod (Fintype.linearCombination F w)
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨a,b⟩ hab
    change Fintype.linearCombination F v a + Fintype.linearCombination F w b = 0 at hab
    have hb (i : Fin g) : b i = 0 := by
      have h := congrArg (omega (v i)) hab
      change _ = (pairing (v i)) 0 at h
      simpa [omega_add_right, omega_comb_right, hi, hw, eq_comm] using h
    have ha (i : Fin g) : a i = 0 := by
      have h := congrArg (fun z => omega z (w i)) hab
      change _ = (pairing.flip (w i)) 0 at h
      simpa [omega_add_left, omega_comb_left, hww, hw] using h
    exact Prod.ext (funext ha) (funext hb)
  have hr : Module.finrank F ((Fin g → F) × (Fin g → F)) =
      Module.finrank F (SurfaceH1 F g) := by
    change Module.finrank F ((Fin g → F) × (Fin g → F)) =
      Module.finrank F (Fin g → F × F)
    rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi_fintype]
    simp [Module.finrank_prod]
    omega
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr).mp hf
  intro u
  obtain ⟨⟨a,b⟩, hab⟩ := hs u
  refine ⟨a,b, ?_⟩
  change Fintype.linearCombination F v a + Fintype.linearCombination F w b = u at hab
  simpa [linComb_eq, add_eq] using hab.symm


theorem badFormula {R : Type} [CommRing R] {g : Nat} (hg : 2 ≤ g) (i : Fin g) :
    badHalfBasis (R := R) hg i =
      if i.val = 1 then basisB ⟨0, by omega⟩
      else basisA ⟨i.val - 1, by have := i.isLt; omega⟩ := by
  rcases i with ⟨i, hi⟩
  rcases i with _ | i
  · rfl
  rcases i with _ | i
  · rfl
  · rfl

theorem badIndependent {R : Type} [CommRing R] {g : Nat} (hg : 2 ≤ g)
    (c : Fin g → R) (hc : h1LinComb c (badHalfBasis hg) = (fun _ => (0, 0))) (i : Fin g) :
    c i = 0 := by
  by_cases hi : i.val = 1
  · let z : Fin g := ⟨0, by omega⟩
    have h := congrArg (fun u : SurfaceH1 R g => (u z).2) hc
    change (∑ k : Fin g, c k * (badHalfBasis hg k z).2) = 0 at h
    rw [Finset.sum_eq_single i] at h
    · simpa [badFormula, hi, basisB, z] using h
    · intro k hk hki
      have hk' : k.val ≠ 1 := by
        intro he
        apply hki
        exact Fin.ext (he.trans hi.symm)
      simp [badFormula, hk', basisA]
      split <;> simp
    · simp
  · let z : Fin g := ⟨i.val - 1, by have := i.isLt; omega⟩
    have h := congrArg (fun u : SurfaceH1 R g => (u z).1) hc
    change (∑ k : Fin g, c k * (badHalfBasis hg k z).1) = 0 at h
    rw [Finset.sum_eq_single i] at h
    · simpa [badFormula, hi, basisA, z] using h
    · intro k hk hki
      by_cases hk' : k.val = 1
      · simp [badFormula, hk', basisB]
        split <;> simp
      · have hz : z ≠ (⟨k.val - 1, by have := k.isLt; omega⟩ : Fin g) := by
          intro he
          have he' := congrArg Fin.val he
          change i.val - 1 = k.val - 1 at he'
          apply hki
          apply Fin.ext
          omega
        simp [badFormula, hk', basisA, hz]
    · simp

theorem badNotRealized {R : Type} [CommRing R] {g : Nat} (hg : 2 ≤ g)
    (hn : (1 : R) ≠ 0) (X : Bounding3Manifold R g) :
    ¬ realizesGenerators X (badHalfBasis hg) := by
  intro h
  let i : Fin g := ⟨0, by omega⟩
  let j : Fin g := ⟨1, by omega⟩
  obtain ⟨a, ha⟩ := h i
  obtain ⟨b, hb⟩ := h j
  have hzero := isotropicImage X a b
  rw [ha,hb] at hzero
  apply hn
  simpa [badFormula, i, j, omegaA, basisB] using hzero

theorem standardRealized (R : Type) [CommRing R] (g : Nat) :
    ∃ X : Bounding3Manifold R g, realizesGenerators X (basisA (R := R) (g := g)) := by
  let X : Bounding3Manifold R g :=
    { H1X := Fin g → R
      H2rel := Fin g → R
      bdry := fun c i => (c i, 0)
      incl := fun u i => (u i).2
      zeroX := fun _ => 0
      addX := fun u v i => u i + v i
      smulX := fun c u i => c * u i
      incl_add := by intros; rfl
      incl_smul := by intros; rfl
      exact_im_ker := by intros; rfl
      plPairing := fun a b => ∑ i, a i * b i
      pl_zero_right := by intro a; simp
      pl_duality := by intro a v; simp [omega] }
  refine ⟨X, fun i => ⟨fun j => if j = i then 1 else 0, ?_⟩⟩
  funext j
  change ((if j = i then 1 else 0), 0) = basisA i j
  by_cases h : j = i <;> simp [basisA, h]

end OMA.Aux_mo_360017

open OMA.S_mo_360017 OMA.Aux_mo_360017 in
theorem OMA.solution : type_of% @OMA.S_mo_360017.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ g u v
    refine ⟨selfZero u, skew u v, ?_⟩
    funext i
    simp [sympJ, h1Smul]
  · intro R _ g X a b
    exact isotropicImage X a b
  · intro F _ u v _ hv
    obtain ⟨c, rfl⟩ := hv
    unfold omega
    apply Finset.sum_eq_zero
    intro i hi
    simp only [h1Smul]
    ring
  · intro R _ g hg
    exact ⟨fun _ => badIndependent hg, badNotRealized hg⟩
  · exact standardRealized
  · intro F _ g v hv hi
    exact extension v hv hi
