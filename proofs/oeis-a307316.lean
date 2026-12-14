import OMAStatements.S_oeis_a307316
import Mathlib

namespace LabA

open OMA.S_oeis_a307316

/-! Upper bound: the symmetrized monomials of leafless multigraphs span the image. -/

theorem relabel_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (e : Edge n) :
    relabel (σ * τ) e = relabel σ (relabel τ e) := by
  apply Subtype.ext
  exact (Sym2.map_map (g := σ) (f := τ) e.val).symm

theorem relabel_eq_self {n : ℕ} (τ : Equiv.Perm (Fin n)) (e : Edge n)
    (h : ∀ x ∈ e.val, τ x = x) : relabel τ e = e := by
  apply Subtype.ext
  exact (Sym2.map_congr (f := τ) (g := id) h).trans (congrFun Sym2.map_id e.val)

theorem relabel_one {n : ℕ} (e : Edge n) : relabel (1 : Equiv.Perm (Fin n)) e = e :=
  relabel_eq_self 1 e (fun _ _ => rfl)

def relabelEquiv {n : ℕ} (σ : Equiv.Perm (Fin n)) : Edge n ≃ Edge n where
  toFun := relabel σ
  invFun := relabel σ⁻¹
  left_inv e := by rw [← relabel_mul, inv_mul_cancel, relabel_one]
  right_inv e := by rw [← relabel_mul, mul_inv_cancel, relabel_one]

theorem relabel_injective {n : ℕ} (σ : Equiv.Perm (Fin n)) : Function.Injective (relabel σ) :=
  (relabelEquiv σ).injective

theorem relabel_surjective {n : ℕ} (σ : Equiv.Perm (Fin n)) : Function.Surjective (relabel σ) :=
  (relabelEquiv σ).surjective

/-- Sum of all relabelings. -/
noncomputable def symmetrize (n : ℕ) : PolynomialRing n →ₗ[ℚ] PolynomialRing n :=
  ∑ σ : Equiv.Perm (Fin n), (MvPolynomial.rename (relabel σ)).toLinearMap

theorem symmetrize_apply (n : ℕ) (p : PolynomialRing n) :
    symmetrize n p = ∑ σ : Equiv.Perm (Fin n), MvPolynomial.rename (relabel σ) p := by
  unfold symmetrize
  rw [LinearMap.sum_apply]
  rfl

theorem symmetrize_rename (n : ℕ) (τ : Equiv.Perm (Fin n)) (p : PolynomialRing n) :
    symmetrize n (MvPolynomial.rename (relabel τ) p) = symmetrize n p := by
  rw [symmetrize_apply, symmetrize_apply]
  refine Fintype.sum_equiv (Equiv.mulRight τ) _ _ (fun σ => ?_)
  have h : relabel σ ∘ relabel τ = relabel (σ * τ) :=
    funext (fun e => (relabel_mul σ τ e).symm)
  rw [MvPolynomial.rename_rename, h]
  rfl

theorem symmetrize_of_mem (n : ℕ) (p : PolynomialRing n)
    (hp : p ∈ (⨅ σ : Equiv.Perm (Fin n), LinearMap.ker
      ((MvPolynomial.rename (relabel σ)).toLinearMap - LinearMap.id) :
        Submodule ℚ (PolynomialRing n))) :
    symmetrize n p = (Fintype.card (Equiv.Perm (Fin n))) • p := by
  rw [symmetrize_apply]
  have h : ∀ σ : Equiv.Perm (Fin n), MvPolynomial.rename (relabel σ) p = p := by
    intro σ
    have h1 := (Submodule.mem_iInf _).mp hp σ
    rw [LinearMap.mem_ker, LinearMap.sub_apply, AlgHom.toLinearMap_apply, LinearMap.id_apply,
      sub_eq_zero] at h1
    exact h1
  rw [Finset.sum_congr rfl (fun σ _ => h σ), Finset.sum_const, Finset.card_univ]

/-- The star sum at a particle. -/
noncomputable def starSum (n : ℕ) (i : Fin n) : PolynomialRing n :=
  ∑ e : Edge n, if i ∈ e.val then MvPolynomial.X e else 0

theorem starSum_mem (n : ℕ) (i : Fin n) : starSum n i ∈ momentumIdeal n := by
  unfold momentumIdeal starSum
  apply Ideal.subset_span
  refine ⟨i, ?_⟩
  refine Finset.sum_congr rfl (fun e _ => ?_)
  congr

theorem rename_starSum (n : ℕ) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    MvPolynomial.rename (relabel σ) (starSum n i) = starSum n (σ i) := by
  unfold starSum
  rw [map_sum]
  refine Fintype.sum_equiv (relabelEquiv σ) _ _ (fun e => ?_)
  have hmem : σ i ∈ (relabel σ e).val ↔ i ∈ e.val := by
    change σ i ∈ e.val.map σ ↔ i ∈ e.val
    rw [Sym2.mem_map]
    constructor
    · rintro ⟨a, ha, hab⟩
      rw [← σ.injective hab]
      exact ha
    · intro h
      exact ⟨i, h, rfl⟩
  change MvPolynomial.rename (relabel σ) (if i ∈ e.val then MvPolynomial.X e else 0) =
    if σ i ∈ (relabel σ e).val then MvPolynomial.X (relabel σ e) else 0
  by_cases h : i ∈ e.val
  · rw [if_pos h, if_pos (hmem.mpr h), MvPolynomial.rename_X]
  · rw [if_neg h, if_neg (fun h' => h (hmem.mp h')), map_zero]

/-- Symmetrize, then pass to the quotient. -/
noncomputable def qmap (n : ℕ) :
    PolynomialRing n →ₗ[ℚ] (PolynomialRing n ⧸ momentumIdeal n) :=
  (Ideal.Quotient.mkₐ ℚ (momentumIdeal n)).toLinearMap ∘ₗ symmetrize n

theorem qmap_apply (n : ℕ) (p : PolynomialRing n) :
    qmap n p = Ideal.Quotient.mk (momentumIdeal n) (symmetrize n p) := rfl

theorem qmap_rename (n : ℕ) (τ : Equiv.Perm (Fin n)) (p : PolynomialRing n) :
    qmap n (MvPolynomial.rename (relabel τ) p) = qmap n p := by
  rw [qmap_apply, qmap_apply, symmetrize_rename]

theorem qmap_mul_starSum (n : ℕ) (p : PolynomialRing n) (i : Fin n) :
    qmap n (p * starSum n i) = 0 := by
  rw [qmap_apply, Ideal.Quotient.eq_zero_iff_mem, symmetrize_apply]
  refine Ideal.sum_mem _ (fun σ _ => ?_)
  rw [map_mul, rename_starSum]
  exact Ideal.mul_mem_left _ _ (starSum_mem n (σ i))

/-- Class of the symmetrized monomial with exponent vector `m`. -/
noncomputable def gm (n : ℕ) (m : Edge n →₀ ℕ) : PolynomialRing n ⧸ momentumIdeal n :=
  qmap n (MvPolynomial.monomial m 1)

theorem gm_mapDomain (n : ℕ) (τ : Equiv.Perm (Fin n)) (m : Edge n →₀ ℕ) :
    gm n (m.mapDomain (relabel τ)) = gm n m := by
  unfold gm
  rw [← MvPolynomial.rename_monomial, qmap_rename]

/-- Exponent vector of a leafless multigraph. -/
noncomputable def toF {n d : ℕ} (a : Leafless n d) : Edge n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun e => (a.val e).val)

theorem toF_apply {n d : ℕ} (a : Leafless n d) (e : Edge n) : toF a e = (a.val e).val := rfl

noncomputable def gcls (n d : ℕ) (a : Leafless n d) : PolynomialRing n ⧸ momentumIdeal n :=
  gm n (toF a)

theorem gcls_congr (n d : ℕ) (a b : Leafless n d) (h : (graphIso n d).r a b) :
    gcls n d a = gcls n d b := by
  obtain ⟨σ, hσ⟩ := h
  have hab : toF b = (toF a).mapDomain (relabel σ) := by
    ext e'
    obtain ⟨e, rfl⟩ := relabel_surjective σ e'
    rw [Finsupp.mapDomain_apply (relabel_injective σ), toF_apply, toF_apply, hσ]
  unfold gcls
  rw [hab, gm_mapDomain]

/-- Active vertices of an exponent vector. -/
noncomputable def act {n : ℕ} (m : Edge n →₀ ℕ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun v => ∃ e : Edge n, m e ≠ 0 ∧ v ∈ e.val)

theorem mem_act {n : ℕ} (m : Edge n →₀ ℕ) (v : Fin n) :
    v ∈ act m ↔ ∃ e : Edge n, m e ≠ 0 ∧ v ∈ e.val := by
  unfold act
  simp

theorem mem_act_add_single {n : ℕ} (m : Edge n →₀ ℕ) (e : Edge n) (x : Fin n) :
    x ∈ act (m + Finsupp.single e 1) ↔ x ∈ act m ∨ x ∈ e.val := by
  rw [mem_act, mem_act]
  constructor
  · rintro ⟨e', he', hx⟩
    by_cases h : e' = e
    · right
      rw [← h]
      exact hx
    · left
      refine ⟨e', ?_, hx⟩
      rw [Finsupp.add_apply, Finsupp.single_apply, if_neg (Ne.symm h), add_zero] at he'
      exact he'
  · rintro (⟨e', he', hx⟩ | hx)
    · refine ⟨e', ?_, hx⟩
      rw [Finsupp.add_apply]
      omega
    · refine ⟨e, ?_, hx⟩
      rw [Finsupp.add_apply, Finsupp.single_eq_same]
      omega

theorem sum_add_single {n : ℕ} (m0 : Edge n →₀ ℕ) (e : Edge n) :
    (∑ e' : Edge n, (m0 + Finsupp.single e 1 : Edge n →₀ ℕ) e') = (∑ e' : Edge n, m0 e') + 1 := by
  rw [← Finsupp.degree_eq_sum, ← Finsupp.degree_eq_sum, map_add, Finsupp.degree_single]

theorem monomial_mul_X {n : ℕ} (m0 : Edge n →₀ ℕ) (e : Edge n) :
    (MvPolynomial.monomial m0 (1 : ℚ)) * MvPolynomial.X e =
      MvPolynomial.monomial (m0 + Finsupp.single e 1) 1 := by
  change (MvPolynomial.monomial m0 (1 : ℚ)) * MvPolynomial.monomial (Finsupp.single e 1) 1 = _
  rw [MvPolynomial.monomial_mul, mul_one]

theorem sum_zero_mem {ι M : Type*} [AddCommGroup M] [Module ℚ M] (W : Submodule ℚ M)
    (s : Finset ι) (x : ι → M) (y : M) (i0 : ι) (hi0 : i0 ∈ s) (h0 : x i0 = y)
    (hsum : ∑ i ∈ s, x i = 0) (hd : ∀ i ∈ s, x i = y ∨ x i ∈ W) : y ∈ W := by
  classical
  have hsplit := Finset.sum_filter_add_sum_filter_not s (fun i => x i = y) x
  have h1 : ∑ i ∈ s.filter (fun i => x i = y), x i = (s.filter (fun i => x i = y)).card • y := by
    rw [Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp hi).2), Finset.sum_const]
  have h2 : ∑ i ∈ s.filter (fun i => ¬ x i = y), x i ∈ W := by
    refine Submodule.sum_mem _ (fun i hi => ?_)
    rcases hd i (Finset.mem_filter.mp hi).1 with h | h
    · exact absurd h (Finset.mem_filter.mp hi).2
    · exact h
  have hc : (s.filter (fun i => x i = y)).card ≠ 0 :=
    Finset.card_ne_zero_of_mem (Finset.mem_filter.mpr ⟨hi0, h0⟩)
  have h3 : (s.filter (fun i => x i = y)).card • y ∈ W := by
    have h4 : (s.filter (fun i => x i = y)).card • y =
        - ∑ i ∈ s.filter (fun i => ¬ x i = y), x i := by
      rw [← h1]
      rw [hsum] at hsplit
      exact eq_neg_of_add_eq_zero_left hsplit
    rw [h4]
    exact W.neg_mem h2
  rw [← Nat.cast_smul_eq_nsmul ℚ] at h3
  exact (W.smul_mem_iff (Nat.cast_ne_zero.mpr hc)).mp h3

theorem leaf_edge {n : ℕ} (m : Edge n →₀ ℕ) (v : Fin n)
    (hv : (∑ e : Edge n, if v ∈ e.val then m e else 0) = 1) :
    ∃ e0 : Edge n, v ∈ e0.val ∧ m e0 = 1 ∧ ∀ e : Edge n, v ∈ e.val → e ≠ e0 → m e = 0 := by
  have hne : (∑ e : Edge n, if v ∈ e.val then m e else 0) ≠ 0 := by
    rw [hv]
    exact one_ne_zero
  obtain ⟨e0, _, he0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hv0 : v ∈ e0.val := by
    by_contra h
    exact he0 (if_neg h)
  rw [if_pos hv0] at he0
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ e0), if_pos hv0] at hv
  have hrest : ∑ e ∈ Finset.univ.erase e0, (if v ∈ e.val then m e else 0) = 0 := by omega
  refine ⟨e0, hv0, by omega, fun e he hne' => ?_⟩
  have h := (Finset.sum_eq_zero_iff.mp hrest) e (Finset.mem_erase.mpr ⟨hne', Finset.mem_univ e⟩)
  rw [if_pos he] at h
  exact h

theorem leaf_decomp {n : ℕ} (m : Edge n →₀ ℕ) (v : Fin n)
    (hv : (∑ e : Edge n, if v ∈ e.val then m e else 0) = 1) :
    ∃ (m0 : Edge n →₀ ℕ) (e0 : Edge n) (u : Fin n),
      m = m0 + Finsupp.single e0 1 ∧ e0.val = s(v, u) ∧ v ≠ u ∧ v ∉ act m0 := by
  obtain ⟨e0, hv0, hm0, hother⟩ := leaf_edge m v hv
  obtain ⟨u, hu⟩ := Sym2.mem_iff_exists.mp hv0
  refine ⟨m.erase e0, e0, u, ?_, hu, ?_, ?_⟩
  · have h := Finsupp.erase_add_single e0 m
    rw [hm0] at h
    exact h.symm
  · intro h
    apply e0.property
    rw [hu, h]
    exact Sym2.mk_isDiag_iff.mpr rfl
  · rw [mem_act]
    rintro ⟨e, he, hve⟩
    by_cases hee : e = e0
    · rw [hee, Finsupp.erase_same] at he
      exact he rfl
    · rw [Finsupp.erase_ne hee] at he
      exact he (hother e hve hee)

theorem step (n : ℕ) (W : Submodule ℚ (PolynomialRing n ⧸ momentumIdeal n))
    (m0 : Edge n →₀ ℕ) (e0 : Edge n) (u v : Fin n)
    (he0 : e0.val = s(v, u)) (hvu : v ≠ u) (hv : v ∉ act m0)
    (ih : ∀ m' : Edge n →₀ ℕ, (act m').card < (act (m0 + Finsupp.single e0 1)).card →
      (∑ e : Edge n, m' e) = (∑ e : Edge n, (m0 + Finsupp.single e0 1 : Edge n →₀ ℕ) e) →
        gm n m' ∈ W) :
    gm n (m0 + Finsupp.single e0 1) ∈ W := by
  have hrel : ∑ e ∈ Finset.univ.filter (fun e : Edge n => u ∈ e.val),
      gm n (m0 + Finsupp.single e 1) = 0 := by
    have h := qmap_mul_starSum n (MvPolynomial.monomial m0 1) u
    rw [starSum, Finset.mul_sum, map_sum] at h
    rw [Finset.sum_filter]
    refine (Finset.sum_congr rfl (fun e _ => ?_)).trans h
    by_cases hu : u ∈ e.val
    · rw [if_pos hu, if_pos hu]
      exact congrArg (qmap n) (monomial_mul_X m0 e).symm
    · rw [if_neg hu, if_neg hu, mul_zero, map_zero]
  refine sum_zero_mem W (Finset.univ.filter (fun e : Edge n => u ∈ e.val))
    (fun e => gm n (m0 + Finsupp.single e 1)) (gm n (m0 + Finsupp.single e0 1)) e0 ?_ rfl hrel ?_
  · rw [Finset.mem_filter, he0]
    exact ⟨Finset.mem_univ _, Sym2.mem_mk_right v u⟩
  · intro e he
    show gm n (m0 + Finsupp.single e 1) = gm n (m0 + Finsupp.single e0 1) ∨
      gm n (m0 + Finsupp.single e 1) ∈ W
    have hue : u ∈ e.val := (Finset.mem_filter.mp he).2
    obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp hue
    have huw : u ≠ w := by
      intro h
      apply e.property
      rw [hw, h]
      exact Sym2.mk_isDiag_iff.mpr rfl
    by_cases hwS : w ∈ act m0
    · right
      apply ih
      · have hsub : act (m0 + Finsupp.single e 1) ⊆
            (act (m0 + Finsupp.single e0 1)).erase v := by
          intro x hx
          rw [mem_act_add_single, hw, Sym2.mem_iff] at hx
          rw [Finset.mem_erase, mem_act_add_single, he0, Sym2.mem_iff]
          rcases hx with hx | hx | hx
          · exact ⟨fun h => hv (h ▸ hx), Or.inl hx⟩
          · exact ⟨fun h => hvu (h.symm.trans hx), Or.inr (Or.inr hx)⟩
          · subst hx
            exact ⟨fun h => hv (h ▸ hwS), Or.inl hwS⟩
        have hvm : v ∈ act (m0 + Finsupp.single e0 1) := by
          rw [mem_act_add_single, he0]
          exact Or.inr (Sym2.mem_mk_left v u)
        exact lt_of_le_of_lt (Finset.card_le_card hsub) (Finset.card_erase_lt_of_mem hvm)
      · rw [sum_add_single, sum_add_single]
    · left
      have hfix : ∀ e' ∈ m0.support, relabel (Equiv.swap v w) e' = id e' := by
        intro e' he'
        apply relabel_eq_self
        intro x hx
        have hxS : x ∈ act m0 :=
          (mem_act m0 x).mpr ⟨e', Finsupp.mem_support_iff.mp he', hx⟩
        exact Equiv.swap_apply_of_ne_of_ne (fun h => hv (h ▸ hxS)) (fun h => hwS (h ▸ hxS))
      have hedge : relabel (Equiv.swap v w) e0 = e := by
        apply Subtype.ext
        change e0.val.map (Equiv.swap v w) = e.val
        rw [he0, hw, Sym2.map_mk, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne hvu.symm huw]
        exact Sym2.eq_swap
      have hmap : (m0 + Finsupp.single e0 1).mapDomain (relabel (Equiv.swap v w)) =
          m0 + Finsupp.single e 1 := by
        rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, hedge,
          Finsupp.mapDomain_congr hfix, Finsupp.mapDomain_id]
      rw [← hmap, gm_mapDomain]

theorem key (n d : ℕ) (k : ℕ) : ∀ (m : Edge n →₀ ℕ), (act m).card = k →
    (∑ e : Edge n, m e) = d → gm n m ∈ Submodule.span ℚ (Set.range (gcls n d)) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro m hk hd
    by_cases hleaf : ∀ v : Fin n, (∑ e : Edge n, if v ∈ e.val then m e else 0) ≠ 1
    · have hle : ∀ e : Edge n, m e < d + 1 := by
        intro e
        have h := Finset.single_le_sum (f := fun e : Edge n => m e)
          (fun i _ => Nat.zero_le _) (Finset.mem_univ e)
        omega
      have ha : toF (⟨fun e => ⟨m e, hle e⟩, hd, hleaf⟩ : Leafless n d) = m := by
        ext e
        rfl
      apply Submodule.subset_span
      refine ⟨⟨fun e => ⟨m e, hle e⟩, hd, hleaf⟩, ?_⟩
      unfold gcls
      rw [ha]
    · obtain ⟨v, hv⟩ := not_forall.mp hleaf
      obtain ⟨m0, e0, u, hm, he0, hvu, hvS⟩ := leaf_decomp m v (of_not_not hv)
      subst hm
      apply step n (Submodule.span ℚ (Set.range (gcls n d))) m0 e0 u v he0 hvu hvS
      intro m' hlt hdeg
      exact ih (act m').card (by rw [← hk]; exact hlt) m' rfl (hdeg.trans hd)

theorem qmap_mem_of_homogeneous (n d : ℕ) (p : PolynomialRing n) (hp : p.IsHomogeneous d) :
    qmap n p ∈ Submodule.span ℚ (Set.range (gcls n d)) := by
  have h : qmap n p =
      ∑ m ∈ p.support, qmap n (MvPolynomial.monomial m (MvPolynomial.coeff m p)) := by
    rw [← map_sum, MvPolynomial.support_sum_monomial_coeff]
  rw [h]
  refine Submodule.sum_mem _ (fun m hm => ?_)
  have hmon : MvPolynomial.monomial m (MvPolynomial.coeff m p) =
      (MvPolynomial.coeff m p) • MvPolynomial.monomial m (1 : ℚ) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hmon, map_smul]
  refine Submodule.smul_mem _ _ ?_
  have hdeg : (∑ e : Edge n, m e) = d := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_apply]
    exact (hp.degree_eq_sum_deg_support hm).symm
  exact key n d _ m rfl hdeg

/-- The upper bound holds for every number of particles. -/
theorem upper_all (d n : ℕ) :
    Module.finrank ℚ (restrictedPolynomials n d) ≤ Nat.card (Quotient (graphIso n d)) := by
  classical
  have hsub : restrictedPolynomials n d ≤
      Submodule.span ℚ (Set.range (Quotient.lift (gcls n d)
        (fun a b h => gcls_congr n d a b h))) := by
    have hrange : Set.range (Quotient.lift (gcls n d) (fun a b h => gcls_congr n d a b h)) =
        Set.range (gcls n d) := by
      ext x
      constructor
      · rintro ⟨c, rfl⟩
        induction c using Quotient.inductionOn with
        | _ a => exact ⟨a, rfl⟩
      · rintro ⟨a, rfl⟩
        exact ⟨Quotient.mk _ a, rfl⟩
    rw [hrange]
    intro x hx
    unfold restrictedPolynomials at hx
    rw [Submodule.mem_map] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    unfold symmetricHomogeneous at hp
    rw [Submodule.mem_inf] at hp
    have hq := qmap_mem_of_homogeneous n d p ((MvPolynomial.mem_homogeneousSubmodule d p).mp hp.1)
    rw [qmap_apply, symmetrize_of_mem n p hp.2, map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ] at hq
    exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)).mp hq
  have hfin : Finite (Leafless n d) := by
    unfold Leafless
    infer_instance
  have hft : Fintype (Quotient (graphIso n d)) := Fintype.ofFinite _
  have hmf : Module.Finite ℚ (Submodule.span ℚ (Set.range (Quotient.lift (gcls n d)
      (fun a b h => gcls_congr n d a b h)))) :=
    Module.Finite.span_of_finite ℚ (Set.finite_range _)
  calc Module.finrank ℚ (restrictedPolynomials n d)
      ≤ Module.finrank ℚ (Submodule.span ℚ (Set.range (Quotient.lift (gcls n d)
        (fun a b h => gcls_congr n d a b h)))) := Submodule.finrank_mono hsub
    _ ≤ Fintype.card (Quotient (graphIso n d)) := finrank_range_le_card _
    _ = Nat.card (Quotient (graphIso n d)) := Nat.card_eq_fintype_card.symm

theorem upper (d n : ℕ) (hn : 6 * d + 1 ≤ n) :
    Module.finrank ℚ (restrictedPolynomials n d) ≤ Nat.card (Quotient (graphIso n d)) := by
  have _hn := hn
  exact upper_all d n

end LabA

open OMA.S_oeis_a307316

namespace LabB

open MvPolynomial

variable {n d : ℕ}

theorem relabel_val (σ : Equiv.Perm (Fin n)) (e : Edge n) :
    (relabel σ e).val = e.val.map σ := rfl

theorem relabel_symm_relabel (σ : Equiv.Perm (Fin n)) (e : Edge n) :
    relabel σ.symm (relabel σ e) = e := by
  apply Subtype.ext
  rw [relabel_val, relabel_val, Sym2.map_map]
  have h : (σ.symm : Fin n → Fin n) ∘ σ = id := funext σ.symm_apply_apply
  rw [h, Sym2.map_id]
  rfl

theorem relabel_relabel_symm (σ : Equiv.Perm (Fin n)) (e : Edge n) :
    relabel σ (relabel σ.symm e) = e := by
  have := relabel_symm_relabel σ.symm e
  rwa [Equiv.symm_symm] at this

def relabelEquiv (σ : Equiv.Perm (Fin n)) : Edge n ≃ Edge n where
  toFun := relabel σ
  invFun := relabel σ.symm
  left_inv e := relabel_symm_relabel σ e
  right_inv e := relabel_relabel_symm σ e

theorem relabel_injective (σ : Equiv.Perm (Fin n)) : Function.Injective (relabel σ) :=
  fun a b h => (relabelEquiv σ).injective h

theorem mem_relabel (σ : Equiv.Perm (Fin n)) (e : Edge n) (v : Fin n) :
    v ∈ (relabel σ e).val ↔ σ.symm v ∈ e.val := by
  rw [relabel_val, Sym2.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa using ha
  · intro h
    exact ⟨σ.symm v, h, by simp⟩

/-- the relabelled leafless multigraph: its value at relabel σ e is the old value at e -/
def actL (σ : Equiv.Perm (Fin n)) (b : Leafless n d) : Leafless n d :=
  ⟨fun e => b.val (relabel σ.symm e), by
    refine ⟨?_, fun v => ?_⟩
    · exact (Fintype.sum_equiv (relabelEquiv σ.symm) _ (fun e => (b.val e).val)
        (fun e => rfl)).trans b.property.1
    · convert b.property.2 (σ.symm v) using 1
      symm
      refine Fintype.sum_equiv (relabelEquiv σ) _ _ (fun e => ?_)
      simp only [relabelEquiv, Equiv.coe_fn_mk, mem_relabel, relabel_symm_relabel]⟩

theorem actL_val (σ : Equiv.Perm (Fin n)) (b : Leafless n d) (e : Edge n) :
    (actL σ b).val e = b.val (relabel σ.symm e) := rfl

def actEquiv (σ : Equiv.Perm (Fin n)) : Leafless n d ≃ Leafless n d where
  toFun := actL σ
  invFun := actL σ.symm
  left_inv b := by
    apply Subtype.ext
    funext e
    show b.val (relabel σ.symm (relabel σ.symm.symm e)) = b.val e
    rw [Equiv.symm_symm, relabel_symm_relabel]
  right_inv b := by
    apply Subtype.ext
    funext e
    show b.val (relabel σ.symm.symm (relabel σ.symm e)) = b.val e
    rw [Equiv.symm_symm, relabel_relabel_symm]

theorem mk_actL (σ : Equiv.Perm (Fin n)) (b : Leafless n d) :
    Quotient.mk (graphIso n d) (actL σ b) = Quotient.mk (graphIso n d) b := by
  apply Quotient.sound
  exact ⟨σ.symm, fun e => rfl⟩

instance instFiniteLeafless : Finite (Leafless n d) := by
  unfold Leafless
  infer_instance

noncomputable instance instFintypeLeafless : Fintype (Leafless n d) := Fintype.ofFinite _

noncomputable def ex (b : Leafless n d) : Edge n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun e => (b.val e).val)

@[simp] theorem ex_apply (b : Leafless n d) (e : Edge n) : ex b e = (b.val e).val := by
  simp [ex]

theorem ex_actL (σ : Equiv.Perm (Fin n)) (b : Leafless n d) :
    ex (actL σ b) = Finsupp.mapDomain (relabel σ) (ex b) := by
  ext e
  have h := Finsupp.mapDomain_apply (relabel_injective σ) (ex b) (relabel σ.symm e)
  rw [relabel_relabel_symm] at h
  rw [h, ex_apply, ex_apply]
  rfl

theorem degree_ex (b : Leafless n d) : (ex b).degree = d := by
  rw [Finsupp.degree_eq_sum]
  simpa using b.property.1

open Classical in
/-- the class sum of a relabelling class -/
noncomputable def O (K : Quotient (graphIso n d)) : PolynomialRing n :=
  ∑ b : Leafless n d, if Quotient.mk (graphIso n d) b = K then monomial (ex b) (1 : ℚ) else 0

theorem O_mem (K : Quotient (graphIso n d)) : O K ∈ symmetricHomogeneous n d := by
  classical
  refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
  · refine Submodule.sum_mem _ (fun b _ => ?_)
    split_ifs
    · exact (mem_homogeneousSubmodule _ _).mpr (isHomogeneous_monomial _ (degree_ex b))
    · exact Submodule.zero_mem _
  · refine (Submodule.mem_iInf _).mpr (fun σ => ?_)
    rw [LinearMap.mem_ker, LinearMap.sub_apply, AlgHom.toLinearMap_apply, LinearMap.id_apply,
      sub_eq_zero]
    unfold O
    rw [map_sum]
    refine Fintype.sum_equiv (actEquiv σ) _ _ (fun b => ?_)
    show _ = (if Quotient.mk (graphIso n d) (actL σ b) = K then
      monomial (ex (actL σ b)) (1 : ℚ) else 0)
    rw [mk_actL, ex_actL, apply_ite (rename (relabel σ)), map_zero, rename_monomial]

theorem restricted_finite : Module.Finite ℚ (restrictedPolynomials n d) := by
  rw [Module.Finite.iff_fg]
  apply Submodule.FG.map
  haveI : Module.Finite ℚ (homogeneousSubmodule (Edge n) ℚ d) :=
    Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg (Edge n) ℚ d)
  haveI : Module.Finite ℚ (symmetricHomogeneous n d) :=
    Submodule.finiteDimensional_of_le (inf_le_left : symmetricHomogeneous n d ≤ _)
  exact Module.Finite.iff_fg.mp inferInstance

/-! test map -/

section TestMap

variable (E : Fin d × Fin 3 ↪ Fin n)

open Classical in
noncomputable def cl (v : Fin n) : Fin n :=
  if h : ∃ x, E x = v then E ((Classical.choose h).1, 0) else v

theorem cl_E (x : Fin d × Fin 3) : cl E (E x) = E (x.1, 0) := by
  have h : ∃ y, E y = E x := ⟨x, rfl⟩
  have hx : Classical.choose h = x := E.injective (Classical.choose_spec h)
  rw [cl, dif_pos h, hx]

theorem cl_of_not (v : Fin n) (hv : ∀ x, E x ≠ v) : cl E v = v := by
  have h : ¬ ∃ x, E x = v := fun ⟨x, hx⟩ => hv x hx
  rw [cl, dif_neg h]

def om : Fin 3 → ℚ := ![1, 1, -2]

theorem sum_om : ∑ s : Fin 3, om s = 0 := by
  simp [om, Fin.sum_univ_three]
  norm_num

open Classical in
noncomputable def wt (v : Fin n) : ℚ :=
  if h : ∃ x, E x = v then om (Classical.choose h).2 else 0

theorem wt_E (x : Fin d × Fin 3) : wt E (E x) = om x.2 := by
  have h : ∃ y, E y = E x := ⟨x, rfl⟩
  have hx : Classical.choose h = x := E.injective (Classical.choose_spec h)
  rw [wt, dif_pos h, hx]

theorem wt_of_not (v : Fin n) (hv : ∀ x, E x ≠ v) : wt E v = 0 := by
  have h : ¬ ∃ x, E x = v := fun ⟨x, hx⟩ => hv x hx
  rw [wt, dif_neg h]

noncomputable def toE (z : Sym2 (Fin n)) : PolynomialRing n :=
  if h : z.IsDiag then 0 else X ⟨z, h⟩

theorem toE_diag (z : Sym2 (Fin n)) (h : z.IsDiag) : toE z = 0 := by
  rw [toE, dif_pos h]

noncomputable def W (z : Sym2 (Fin n)) : ℚ := ∏ v ∈ z.toFinset, wt E v

noncomputable def gen (e : Edge n) : PolynomialRing n := C (W E e.val) * toE (e.val.map (cl E))

noncomputable def phi : PolynomialRing n →ₐ[ℚ] PolynomialRing n := aeval (gen E)

theorem phi_X (e : Edge n) : phi E (X e) = gen E e := aeval_X _ _

theorem fibre_sum (u : Fin n) : ∑ j : Fin n, (if cl E j = u then wt E j else 0) = 0 := by
  classical
  have h1 : ∑ j : Fin n, (if cl E j = u then wt E j else 0) =
      ∑ x : Fin d × Fin 3, (if cl E (E x) = u then wt E (E x) else 0) := by
    rw [← Finset.sum_map Finset.univ E (fun j => if cl E j = u then wt E j else 0)]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro v _ hv
    have : ∀ x, E x ≠ v := by
      intro x hx
      apply hv
      rw [← hx]
      exact Finset.mem_map_of_mem E (Finset.mem_univ x)
    simp [wt_of_not E v this]
  rw [h1, Fintype.sum_prod_type]
  simp only [cl_E, wt_E]
  refine Finset.sum_eq_zero (fun j _ => ?_)
  by_cases hp : E (j, 0) = u
  · simp [hp, sum_om]
  · simp [hp]

theorem sum_edges_at {M : Type*} [AddCommMonoid M] (i : Fin n) (F : Sym2 (Fin n) → M)
    (hF : ∀ z : Sym2 (Fin n), z.IsDiag → F z = 0) :
    (∑ e : Edge n, if i ∈ e.val then F e.val else 0) = ∑ j : Fin n, F s(i, j) := by
  classical
  symm
  refine Finset.sum_bij_ne_zero
    (fun j _ hj => (⟨s(i, j), fun hd => hj (hF _ hd)⟩ : Edge n)) ?_ ?_ ?_ ?_
  · intros
    exact Finset.mem_univ _
  · intro j₁ _ _ j₂ _ _ h
    exact Sym2.congr_right.mp (congrArg Subtype.val h)
  · intro e _ he
    have hi : i ∈ e.val := by
      by_contra hc
      exact he (if_neg hc)
    refine ⟨Sym2.Mem.other hi, Finset.mem_univ _, ?_, ?_⟩
    · rw [Sym2.other_spec hi]
      rwa [if_pos hi] at he
    · apply Subtype.ext
      exact Sym2.other_spec hi
  · intro j _ _
    simp

theorem phi_star (i : Fin n) : phi E (∑ e : Edge n, if i ∈ e.val then X e else 0) = 0 := by
  classical
  rw [map_sum]
  simp_rw [apply_ite (phi E), map_zero, phi_X]
  have hg : ∀ e : Edge n, gen E e = (fun z => C (W E z) * toE (z.map (cl E))) e.val :=
    fun e => rfl
  simp_rw [hg]
  rw [sum_edges_at i (fun z => C (W E z) * toE (z.map (cl E)))
    (fun z hz => by simp [toE_diag _ (hz.map (f := cl E))])]
  have hterm : ∀ j, C (W E s(i, j)) * toE (s(i, j).map (cl E)) =
      C (wt E i * wt E j) * toE s(cl E i, cl E j) := by
    intro j
    rw [Sym2.map_mk]
    by_cases hij : i = j
    · subst hij
      rw [toE_diag _ (Sym2.mk_isDiag_iff.mpr rfl), mul_zero, mul_zero]
    · rw [W, Sym2.toFinset_mk_eq, Finset.prod_pair hij]
  rw [Finset.sum_congr rfl (fun j _ => hterm j)]
  rw [← Finset.sum_fiberwise Finset.univ (cl E)]
  refine Finset.sum_eq_zero (fun u _ => ?_)
  rw [Finset.sum_congr rfl (g := fun j => C (wt E i * wt E j) * toE s(cl E i, u))
    (fun j hj => by rw [(Finset.mem_filter.mp hj).2])]
  rw [← Finset.sum_mul, ← map_sum, ← Finset.mul_sum, Finset.sum_filter, fibre_sum, mul_zero,
    map_zero, zero_mul]

theorem phi_ideal (p : PolynomialRing n) (hp : p ∈ momentumIdeal n) : phi E p = 0 := by
  have h : momentumIdeal n ≤ RingHom.ker (phi E) := by
    unfold momentumIdeal
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact (RingHom.mem_ker).mpr (phi_star E i)
  exact (RingHom.mem_ker).mp (h hp)


noncomputable def cE (e : Edge n) : Edge n :=
  if h : (e.val.map (cl E)).IsDiag then e else ⟨e.val.map (cl E), h⟩

theorem cE_val (e : Edge n) (h : ¬ (e.val.map (cl E)).IsDiag) :
    (cE E e).val = e.val.map (cl E) := by
  rw [cE, dif_neg h]

theorem gen_eq (e : Edge n) (h : ¬ (e.val.map (cl E)).IsDiag) :
    gen E e = monomial (Finsupp.single (cE E e) 1) (W E e.val) := by
  have hc : cE E e = ⟨e.val.map (cl E), h⟩ := by rw [cE, dif_neg h]
  rw [gen, toE, dif_neg h, C_mul_X_eq_monomial, hc]

theorem prod_monomial' {ι : Type*} (t : Finset ι) (f : ι → Edge n →₀ ℕ) (g : ι → ℚ) :
    ∏ i ∈ t, (monomial (f i) (g i) : PolynomialRing n) =
      monomial (∑ i ∈ t, f i) (∏ i ∈ t, g i) := by
  classical
  refine Finset.induction_on t ?_ ?_
  · simp
  · intro a t ha ih
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha, ih, monomial_mul]

theorem phi_monomial (s : Edge n →₀ ℕ) :
    phi E (monomial s 1) = if ∀ e ∈ s.support, ¬ (e.val.map (cl E)).IsDiag then
      monomial (Finsupp.mapDomain (cE E) s) (∏ e ∈ s.support, W E e.val ^ s e) else 0 := by
  classical
  rw [phi, aeval_monomial, map_one, one_mul, Finsupp.prod]
  split_ifs with h
  · rw [Finset.prod_congr rfl (fun e he => by rw [gen_eq E e (h e he), monomial_pow]),
      prod_monomial']
    have hs : (∑ e ∈ s.support, s e • Finsupp.single (cE E e) 1) =
        Finsupp.mapDomain (cE E) s := by
      rw [Finsupp.mapDomain, Finsupp.sum]
      exact Finset.sum_congr rfl (fun e _ => by simp)
    rw [hs]
  · push Not at h
    obtain ⟨e, he, hd⟩ := h
    refine Finset.prod_eq_zero he ?_
    rw [gen, toE_diag _ hd, mul_zero, zero_pow (Finsupp.mem_support_iff.mp he)]

theorem coeff_phi_monomial (s H : Edge n →₀ ℕ) :
    coeff H (phi E (monomial s 1)) =
      if (∀ e ∈ s.support, ¬ (e.val.map (cl E)).IsDiag) ∧ Finsupp.mapDomain (cE E) s = H then
        ∏ e ∈ s.support, W E e.val ^ s e else 0 := by
  classical
  rw [phi_monomial]
  by_cases h1 : ∀ e ∈ s.support, ¬ (e.val.map (cl E)).IsDiag
  · rw [if_pos h1, coeff_monomial]
    by_cases h2 : Finsupp.mapDomain (cE E) s = H
    · rw [if_pos h2, if_pos ⟨h1, h2⟩]
    · rw [if_neg h2, if_neg (fun h => h2 h.2)]
  · rw [if_neg h1, coeff_zero, if_neg (fun h => h1 h.1)]

end TestMap

def deg (s : Edge n →₀ ℕ) (v : Fin n) : ℕ := ∑ e : Edge n, if v ∈ e.val then s e else 0

theorem prod_edges_eq (f : Fin n → ℚ) (s : Edge n →₀ ℕ) :
    ∏ e ∈ s.support, (∏ v ∈ e.val.toFinset, f v) ^ s e = ∏ v : Fin n, f v ^ deg s v := by
  classical
  rw [Finset.prod_subset (Finset.subset_univ s.support) (fun e _ he => by
    rw [Finsupp.notMem_support_iff.mp he, pow_zero])]
  simp_rw [← Finset.prod_pow]
  have h1 : ∀ e : Edge n, ∏ v ∈ e.val.toFinset, f v ^ s e =
      ∏ v : Fin n, f v ^ (if v ∈ e.val then s e else 0) := by
    intro e
    rw [← Finset.prod_subset (Finset.subset_univ e.val.toFinset) ?_]
    · refine Finset.prod_congr rfl (fun v hv => ?_)
      rw [if_pos (Sym2.mem_toFinset.mp hv)]
    · intro v _ hv
      rw [if_neg (fun h => hv (Sym2.mem_toFinset.mpr h)), pow_zero]
  simp_rw [h1]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl (fun v _ => ?_)
  rw [Finset.prod_pow_eq_pow_sum, deg]

/-- the active vertices of an exponent vector -/
def act (s : Edge n →₀ ℕ) : Finset (Fin n) := s.support.biUnion (fun e => e.val.toFinset)

theorem mem_act (s : Edge n →₀ ℕ) (v : Fin n) : v ∈ act s ↔ ∃ e ∈ s.support, v ∈ e.val := by
  simp only [act, Finset.mem_biUnion, Sym2.mem_toFinset]

theorem push_class (b H : Leafless n d) (σ : Equiv.Perm (Fin n)) (f : Edge n → Edge n)
    (hf : ∀ e ∈ (ex b).support, f e = relabel σ e)
    (hpush : Finsupp.mapDomain f (ex b) = ex H) :
    Quotient.mk (graphIso n d) b = Quotient.mk (graphIso n d) H := by
  apply Quotient.sound
  refine ⟨σ, fun e => ?_⟩
  have h1 : Finsupp.mapDomain f (ex b) = Finsupp.mapDomain (relabel σ) (ex b) :=
    Finsupp.mapDomain_congr hf
  have h2 := Finsupp.mapDomain_apply (relabel_injective σ) (ex b) e
  rw [← h1, hpush, ex_apply, ex_apply] at h2
  exact Fin.ext h2

theorem handshake (b : Leafless n d) :
    ∑ v : Fin n, (∑ e : Edge n, if v ∈ e.val then (b.val e).val else 0) = 2 * d := by
  classical
  rw [Finset.sum_comm]
  have h : ∀ e : Edge n, (∑ v : Fin n, if v ∈ e.val then (b.val e).val else 0) =
      2 * (b.val e).val := by
    intro e
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    have hf : (Finset.univ.filter (fun v : Fin n => v ∈ e.val)) = e.val.toFinset := by
      ext v
      simp [Sym2.mem_toFinset]
    rw [hf, Sym2.card_toFinset_of_not_isDiag _ e.property]
  rw [Finset.sum_congr rfl (fun e _ => h e), ← Finset.mul_sum, b.property.1]

theorem card_act_le (b : Leafless n d) : (act (ex b)).card ≤ d := by
  classical
  have h2 : ∀ v ∈ act (ex b), 2 ≤ ∑ e : Edge n, if v ∈ e.val then (b.val e).val else 0 := by
    intro v hv
    obtain ⟨e, he, hve⟩ := (mem_act _ v).mp hv
    have hpos : 0 < (b.val e).val := by
      rw [Finsupp.mem_support_iff, ex_apply] at he
      omega
    have h1 : (b.val e).val ≤ ∑ e' : Edge n, if v ∈ e'.val then (b.val e').val else 0 := by
      have := Finset.single_le_sum
        (f := fun e' : Edge n => if v ∈ e'.val then (b.val e').val else 0)
        (fun e' _ => Nat.zero_le _) (Finset.mem_univ e)
      rw [if_pos hve] at this
      exact this
    have hne := b.property.2 v
    omega
  have hsum : 2 * (act (ex b)).card ≤ 2 * d := by
    rw [← handshake b]
    calc 2 * (act (ex b)).card = ∑ v ∈ act (ex b), 2 := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ act (ex b), (∑ e : Edge n, if v ∈ e.val then (b.val e).val else 0) :=
          Finset.sum_le_sum h2
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  omega

theorem tri (E : Fin d × Fin 3 ↪ Fin n) (b H : Leafless n d)
    (hc : (act (ex b)).card ≤ (act (ex H)).card)
    (hne : coeff (ex H) (phi E (monomial (ex b) 1)) ≠ 0) :
    Quotient.mk (graphIso n d) b = Quotient.mk (graphIso n d) H := by
  classical
  rw [coeff_phi_monomial] at hne
  by_cases hv : (∀ e ∈ (ex b).support, ¬ (e.val.map (cl E)).IsDiag) ∧
      Finsupp.mapDomain (cE E) (ex b) = ex H
  swap
  · exact absurd (if_neg hv) hne
  obtain ⟨hval, hpush⟩ := hv
  have hsub : act (ex H) ⊆ (act (ex b)).image (cl E) := by
    intro v hv
    obtain ⟨e', he', hve'⟩ := (mem_act _ v).mp hv
    rw [← hpush] at he'
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support he')
    rw [cE_val E e (hval e he), Sym2.mem_map] at hve'
    obtain ⟨w, hw, rfl⟩ := hve'
    exact Finset.mem_image_of_mem _ ((mem_act _ w).mpr ⟨e, he, hw⟩)
  have hcard : ((act (ex b)).image (cl E)).card = (act (ex b)).card :=
    le_antisymm Finset.card_image_le (hc.trans (Finset.card_le_card hsub))
  have hinj : Set.InjOn (cl E) (act (ex b)) := Finset.injOn_of_card_image_eq hcard
  obtain ⟨g, hg⟩ := Finset.exists_equiv_extend_of_card_eq (α := Fin n)
    (t := (Finset.univ : Finset (Fin n))) (by simp) (Finset.subset_univ _) hinj
  let σ : Equiv.Perm (Fin n) := g.trans (Equiv.subtypeUnivEquiv Finset.mem_univ)
  refine push_class b H σ (cE E) (fun e he => ?_) hpush
  apply Subtype.ext
  rw [cE_val E e (hval e he), relabel_val]
  apply Sym2.map_congr
  intro x hx
  exact (hg x ((mem_act _ x).mpr ⟨e, he, hx⟩)).symm

open Classical in
theorem coeff_phi_O (E : Fin d × Fin 3 ↪ Fin n) (K : Quotient (graphIso n d))
    (H : Edge n →₀ ℕ) :
    coeff H (phi E (O K)) = ∑ b : Leafless n d,
      if Quotient.mk (graphIso n d) b = K then coeff H (phi E (monomial (ex b) 1)) else 0 := by
  unfold O
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  split_ifs
  · rfl
  · rw [map_zero, coeff_zero]

theorem lower_of_diag (hD : ∀ H : Leafless n d, ∃ E : Fin d × Fin 3 ↪ Fin n,
      coeff (ex H) (phi E (O (Quotient.mk (graphIso n d) H))) ≠ 0) :
    Nat.card (Quotient (graphIso n d)) ≤ Module.finrank ℚ (restrictedPolynomials n d) := by
  classical
  have hfin := restricted_finite (n := n) (d := d)
  letI : Fintype (Quotient (graphIso n d)) := Fintype.ofFinite _
  let v : Quotient (graphIso n d) → restrictedPolynomials n d := fun K =>
    ⟨(Ideal.Quotient.mkₐ ℚ (momentumIdeal n)).toLinearMap (O K),
      Submodule.mem_map_of_mem (O_mem K)⟩
  have hli : LinearIndependent ℚ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hmem : (∑ K, g K • O K) ∈ momentumIdeal n := by
      have h1 : ((∑ K, g K • v K : restrictedPolynomials n d) :
          PolynomialRing n ⧸ momentumIdeal n) = 0 := by
        rw [hg]
        rfl
      have h2 : Ideal.Quotient.mkₐ ℚ (momentumIdeal n) (∑ K, g K • O K) = 0 := by
        rw [← h1, Submodule.coe_sum, map_sum]
        refine Finset.sum_congr rfl (fun K _ => ?_)
        rw [Submodule.coe_smul, map_smul]
        rfl
      rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at h2
      exact h2
    intro K0
    by_contra hK0
    let S := Finset.univ.filter (fun b : Leafless n d => g (Quotient.mk (graphIso n d) b) ≠ 0)
    have hSne : S.Nonempty := ⟨K0.out, by simp [S, Quotient.out_eq, hK0]⟩
    obtain ⟨H, hHS, hHmax⟩ := Finset.exists_max_image S (fun b => (act (ex b)).card) hSne
    obtain ⟨E, hE⟩ := hD H
    have hz := phi_ideal E _ hmem
    have h3 : coeff (ex H) (phi E (∑ K, g K • O K)) =
        g (Quotient.mk (graphIso n d) H) *
          coeff (ex H) (phi E (O (Quotient.mk (graphIso n d) H))) := by
      rw [map_sum, coeff_sum]
      rw [Finset.sum_eq_single (Quotient.mk (graphIso n d) H)]
      · rw [map_smul, coeff_smul, smul_eq_mul]
      · intro K _ hK
        rw [map_smul, coeff_smul, smul_eq_mul]
        by_cases hg0 : g K = 0
        · rw [hg0, zero_mul]
        · rw [coeff_phi_O, Finset.sum_eq_zero, mul_zero]
          intro b _
          split_ifs with hb
          · by_contra hne
            have hbS : b ∈ S := by simp [S, hb, hg0]
            exact hK (hb.symm.trans (tri E b H (hHmax b hbS) hne))
          · rfl
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [hz, coeff_zero] at h3
    have h4 := (mul_eq_zero.mp h3.symm).resolve_right hE
    exact (Finset.mem_filter.mp hHS).2 h4
  rw [Nat.card_eq_fintype_card]
  exact hli.fintype_card_le_finrank

theorem exists_E (hn : 3 * d ≤ n) (A : Finset (Fin n)) (hA : A.card ≤ d) :
    ∃ E : Fin d × Fin 3 ↪ Fin n, ∀ v ∈ A, ∃ j, E (j, 0) = v := by
  classical
  obtain ⟨E0⟩ : Nonempty (Fin d × Fin 3 ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by simp; omega)
  let B0 : Finset (Fin n) := Finset.univ.image (fun j : Fin d => E0 (j, 0))
  have hB0 : B0.card = d := by
    rw [Finset.card_image_of_injective _ (fun a b h => by simpa using E0.injective h)]
    simp
  obtain ⟨f⟩ : Nonempty (A ↪ B0) :=
    Function.Embedding.nonempty_of_card_le (by simp [hB0, hA])
  let F : Fin n → Fin n := fun v => if h : v ∈ A then (f ⟨v, h⟩).val else v
  have hinj : Set.InjOn F A := by
    intro x hx y hy hxy
    have hx' : x ∈ A := Finset.mem_coe.mp hx
    have hy' : y ∈ A := Finset.mem_coe.mp hy
    simp only [F, dif_pos hx', dif_pos hy'] at hxy
    have := f.injective (Subtype.ext hxy)
    simpa using this
  obtain ⟨g, hg⟩ := Finset.exists_equiv_extend_of_card_eq (α := Fin n)
    (t := (Finset.univ : Finset (Fin n))) (by simp) (Finset.subset_univ _) hinj
  let π : Equiv.Perm (Fin n) := g.trans (Equiv.subtypeUnivEquiv Finset.mem_univ)
  refine ⟨E0.trans π.symm.toEmbedding, fun v hv => ?_⟩
  have hFv : F v ∈ B0 := by
    simp only [F, dif_pos hv]
    exact (f ⟨v, hv⟩).property
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hFv
  refine ⟨j, ?_⟩
  have hπ : π v = F v := hg v hv
  rw [Function.Embedding.trans_apply, hj, ← hπ]
  simp

theorem act_rel (b H : Leafless n d) (σ : Equiv.Perm (Fin n))
    (h : ∀ e, H.val (relabel σ e) = b.val e) (v : Fin n) :
    v ∈ act (ex b) ↔ σ v ∈ act (ex H) := by
  rw [mem_act, mem_act]
  constructor
  · rintro ⟨e, he, hv⟩
    refine ⟨relabel σ e, ?_, ?_⟩
    · rw [Finsupp.mem_support_iff, ex_apply, h, ← ex_apply]
      exact Finsupp.mem_support_iff.mp he
    · rw [mem_relabel, Equiv.symm_apply_apply]
      exact hv
  · rintro ⟨e, he, hv⟩
    refine ⟨relabel σ.symm e, ?_, ?_⟩
    · rw [Finsupp.mem_support_iff, ex_apply, ← h, relabel_relabel_symm, ← ex_apply]
      exact Finsupp.mem_support_iff.mp he
    · rw [mem_relabel, Equiv.symm_symm]
      exact hv

theorem card_act_rel (b H : Leafless n d) (σ : Equiv.Perm (Fin n))
    (h : ∀ e, H.val (relabel σ e) = b.val e) :
    (act (ex H)).card = (act (ex b)).card := by
  have hm : act (ex H) = (act (ex b)).map σ.toEmbedding := by
    ext u
    rw [Finset.mem_map_equiv, act_rel b H σ h, Equiv.apply_symm_apply]
  rw [hm, Finset.card_map]

theorem push_eq (b H : Leafless n d) (σ : Equiv.Perm (Fin n)) (f : Edge n → Edge n)
    (hf : ∀ e ∈ (ex b).support, f e = relabel σ e)
    (hpush : Finsupp.mapDomain f (ex b) = ex H) (e : Edge n) :
    H.val (relabel σ e) = b.val e := by
  have h1 : Finsupp.mapDomain f (ex b) = Finsupp.mapDomain (relabel σ) (ex b) :=
    Finsupp.mapDomain_congr hf
  have h2 := Finsupp.mapDomain_apply (relabel_injective σ) (ex b) e
  rw [← h1, hpush, ex_apply, ex_apply] at h2
  exact Fin.ext h2

theorem deg_eq_zero (s : Edge n →₀ ℕ) (v : Fin n) (hv : v ∉ act s) : deg s v = 0 := by
  unfold deg
  refine Finset.sum_eq_zero (fun e _ => ?_)
  split_ifs with h
  · by_contra hne
    exact hv ((mem_act s v).mpr ⟨e, Finsupp.mem_support_iff.mpr hne, h⟩)
  · rfl

theorem two_le_deg (b : Leafless n d) (v : Fin n) (hv : v ∈ act (ex b)) :
    2 ≤ deg (ex b) v := by
  have hd : deg (ex b) v = ∑ e : Edge n, if v ∈ e.val then (b.val e).val else 0 := by
    simp only [deg, ex_apply]
  rw [hd]
  obtain ⟨e, he, hve⟩ := (mem_act _ v).mp hv
  have hpos : 0 < (b.val e).val := by
    rw [Finsupp.mem_support_iff, ex_apply] at he
    omega
  have h1 : (b.val e).val ≤ ∑ e' : Edge n, if v ∈ e'.val then (b.val e').val else 0 := by
    have := Finset.single_le_sum
      (f := fun e' : Edge n => if v ∈ e'.val then (b.val e').val else 0)
      (fun e' _ => Nat.zero_le _) (Finset.mem_univ e)
    rw [if_pos hve] at this
    exact this
  have hne := b.property.2 v
  omega

theorem om_sum_ne (D : ℕ) (hD : 2 ≤ D) : ∑ s : Fin 3, om s ^ D ≠ 0 := by
  rw [Fin.sum_univ_three]
  have h0 : om 0 = 1 := by simp [om]
  have h1 : om 1 = 1 := by simp [om]
  have h2 : om 2 = -2 := by simp [om]
  rw [h0, h1, h2, one_pow]
  have h4 : (4 : ℚ) ≤ 2 ^ D := by
    calc (4 : ℚ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ D := pow_le_pow_right₀ (by norm_num) hD
  intro h
  rcases Nat.even_or_odd D with he | ho
  · rw [he.neg_pow] at h
    linarith
  · rw [ho.neg_pow] at h
    linarith

section Diag

variable (E : Fin d × Fin 3 ↪ Fin n)

/-- the cluster permutation: inside cluster j it swaps the columns 0 and t j -/
def rho (t : Fin d → Fin 3) : Equiv.Perm (Fin d × Fin 3) :=
  Equiv.prodShear (Equiv.refl _) (fun j => Equiv.swap 0 (t j))

noncomputable def tau (t : Fin d → Fin 3) : Equiv.Perm (Fin n) := (rho t).viaEmbedding E

theorem tau_E (t : Fin d → Fin 3) (j : Fin d) (s : Fin 3) :
    tau E t (E (j, s)) = E (j, Equiv.swap 0 (t j) s) := by
  rw [tau, Equiv.Perm.viaEmbedding_apply]
  rfl

theorem tau_E_t (t : Fin d → Fin 3) (j : Fin d) : tau E t (E (j, t j)) = E (j, 0) := by
  rw [tau_E, Equiv.swap_apply_right]

noncomputable def lift (t : Fin d → Fin 3) (H : Leafless n d) : Leafless n d :=
  actL (tau E t).symm H

theorem lift_val (t : Fin d → Fin 3) (H : Leafless n d) (e : Edge n) :
    (lift E t H).val e = H.val (relabel (tau E t) e) := by
  rw [lift, actL_val, Equiv.symm_symm]

theorem ex_lift_apply (t : Fin d → Fin 3) (H : Leafless n d) (e : Edge n) :
    ex (lift E t H) e = ex H (relabel (tau E t) e) := by
  rw [ex_apply, ex_apply, lift_val]

theorem deg_lift (t : Fin d → Fin 3) (H : Leafless n d) (v : Fin n) :
    deg (ex (lift E t H)) v = deg (ex H) (tau E t v) := by
  unfold deg
  refine Fintype.sum_equiv (relabelEquiv (tau E t)) _ _ (fun e => ?_)
  simp only [relabelEquiv, Equiv.coe_fn_mk, mem_relabel, Equiv.symm_apply_apply, ex_lift_apply]

theorem cl_eq_tau (H : Leafless n d) (hB : ∀ v ∈ act (ex H), ∃ j, E (j, 0) = v)
    (t : Fin d → Fin 3) (v : Fin n) (hv : tau E t v ∈ act (ex H)) :
    cl E v = tau E t v := by
  obtain ⟨j, hj⟩ := hB _ hv
  have hv' : v = E (j, t j) := by
    apply (tau E t).injective
    rw [tau_E_t, hj]
  subst hv'
  rw [tau_E_t]
  exact cl_E E (j, t j)

theorem cE_lift (H : Leafless n d) (hB : ∀ v ∈ act (ex H), ∃ j, E (j, 0) = v)
    (t : Fin d → Fin 3) (e : Edge n) (he : e ∈ (ex (lift E t H)).support) :
    ¬ (e.val.map (cl E)).IsDiag ∧ cE E e = relabel (tau E t) e := by
  have hmap : e.val.map (cl E) = (relabel (tau E t) e).val := by
    rw [relabel_val]
    apply Sym2.map_congr
    intro x hx
    apply cl_eq_tau E H hB t x
    have hrel := act_rel (lift E t H) H (tau E t) (fun e' => (lift_val E t H e').symm) x
    exact hrel.mp ((mem_act _ x).mpr ⟨e, he, hx⟩)
  have hnd : ¬ (e.val.map (cl E)).IsDiag := by
    rw [hmap]
    exact (relabel (tau E t) e).property
  refine ⟨hnd, ?_⟩
  apply Subtype.ext
  rw [cE_val E e hnd, hmap]

theorem coeff_lift (H : Leafless n d) (hB : ∀ v ∈ act (ex H), ∃ j, E (j, 0) = v)
    (t : Fin d → Fin 3) :
    coeff (ex H) (phi E (monomial (ex (lift E t H)) 1)) =
      ∏ j : Fin d, om (t j) ^ deg (ex H) (E (j, 0)) := by
  classical
  have hpush : Finsupp.mapDomain (cE E) (ex (lift E t H)) = ex H := by
    rw [Finsupp.mapDomain_congr (fun e he => (cE_lift E H hB t e he).2)]
    have h := ex_actL (tau E t) (lift E t H)
    rw [← h]
    exact congrArg ex ((actEquiv (tau E t)).apply_symm_apply H)
  rw [coeff_phi_monomial, if_pos ⟨fun e he => (cE_lift E H hB t e he).1, hpush⟩]
  have hinjB : Set.InjOn (fun j : Fin d => E (j, 0)) (Finset.univ : Finset (Fin d)) := by
    intro a _ b _ h
    simpa using E.injective h
  have hout : ∀ u ∈ (Finset.univ : Finset (Fin n)),
      u ∉ (Finset.univ : Finset (Fin d)).image (fun j : Fin d => E (j, 0)) →
        wt E ((tau E t).symm u) ^ deg (ex H) u = 1 := by
    intro u _ hu
    have hna : u ∉ act (ex H) := fun h => by
      obtain ⟨j, hj⟩ := hB u h
      exact hu (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩)
    rw [deg_eq_zero _ _ hna, pow_zero]
  calc ∏ e ∈ (ex (lift E t H)).support, W E e.val ^ (ex (lift E t H)) e
      = ∏ v : Fin n, wt E v ^ deg (ex (lift E t H)) v := prod_edges_eq (wt E) _
    _ = ∏ v : Fin n, wt E v ^ deg (ex H) (tau E t v) :=
        Finset.prod_congr rfl (fun v _ => by rw [deg_lift])
    _ = ∏ u : Fin n, wt E ((tau E t).symm u) ^ deg (ex H) u :=
        Fintype.prod_equiv (tau E t) _ _ (fun v => by simp only [Equiv.symm_apply_apply])
    _ = ∏ u ∈ (Finset.univ : Finset (Fin d)).image (fun j : Fin d => E (j, 0)),
          wt E ((tau E t).symm u) ^ deg (ex H) u :=
        (Finset.prod_subset (Finset.subset_univ _) hout).symm
    _ = ∏ j : Fin d, wt E ((tau E t).symm (E (j, 0))) ^ deg (ex H) (E (j, 0)) :=
        Finset.prod_image hinjB
    _ = ∏ j : Fin d, om (t j) ^ deg (ex H) (E (j, 0)) := by
        refine Finset.prod_congr rfl (fun j _ => ?_)
        rw [(Equiv.symm_apply_eq _).mpr (tau_E_t E t j).symm]
        exact congrArg (fun x => x ^ deg (ex H) (E (j, 0))) (wt_E E (j, t j))

/-- admissible columns: any column in an active cluster, column 0 in an inactive one -/
noncomputable def Tf (H : Leafless n d) (j : Fin d) : Finset (Fin 3) :=
  if E (j, 0) ∈ act (ex H) then Finset.univ else {0}

theorem lift_inj (H : Leafless n d) (hB : ∀ v ∈ act (ex H), ∃ j, E (j, 0) = v)
    (t t' : Fin d → Fin 3) (ht : ∀ j, t j ∈ Tf E H j) (ht' : ∀ j, t' j ∈ Tf E H j)
    (h : lift E t H = lift E t' H) : t = t' := by
  funext j
  by_cases hj : E (j, 0) ∈ act (ex H)
  · have h1 : E (j, t j) ∈ act (ex (lift E t H)) := by
      rw [act_rel (lift E t H) H (tau E t) (fun e => (lift_val E t H e).symm), tau_E_t]
      exact hj
    rw [h, act_rel (lift E t' H) H (tau E t') (fun e => (lift_val E t' H e).symm),
      tau_E] at h1
    obtain ⟨j', hj'⟩ := hB _ h1
    have h2 := E.injective hj'
    have h3 : Equiv.swap 0 (t' j) (t j) = 0 := (congrArg Prod.snd h2).symm
    rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left] at h3
    exact h3
  · have ha := ht j
    have hb := ht' j
    rw [Tf, if_neg hj, Finset.mem_singleton] at ha hb
    rw [ha, hb]

theorem lift_surj (H : Leafless n d) (hB : ∀ v ∈ act (ex H), ∃ j, E (j, 0) = v)
    (b : Leafless n d) (hcl : Quotient.mk (graphIso n d) b = Quotient.mk (graphIso n d) H)
    (hne : coeff (ex H) (phi E (monomial (ex b) 1)) ≠ 0) :
    ∃ t : Fin d → Fin 3, (∀ j, t j ∈ Tf E H j) ∧ lift E t H = b := by
  classical
  obtain ⟨σ, hσ⟩ := Quotient.exact hcl
  have hcard : (act (ex H)).card = (act (ex b)).card := card_act_rel b H σ hσ
  rw [coeff_phi_monomial] at hne
  by_cases hv : (∀ e ∈ (ex b).support, ¬ (e.val.map (cl E)).IsDiag) ∧
      Finsupp.mapDomain (cE E) (ex b) = ex H
  swap
  · exact absurd (if_neg hv) hne
  rw [if_pos hv] at hne
  obtain ⟨hval, hpush⟩ := hv
  have hsub : act (ex H) ⊆ (act (ex b)).image (cl E) := by
    intro v hv
    obtain ⟨e', he', hve'⟩ := (mem_act _ v).mp hv
    rw [← hpush] at he'
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support he')
    rw [cE_val E e (hval e he), Sym2.mem_map] at hve'
    obtain ⟨w, hw, rfl⟩ := hve'
    exact Finset.mem_image_of_mem _ ((mem_act _ w).mpr ⟨e, he, hw⟩)
  have himg : (act (ex b)).image (cl E) = act (ex H) :=
    (Finset.eq_of_subset_of_card_le hsub (Finset.card_image_le.trans hcard.ge)).symm
  have hinj : Set.InjOn (cl E) (act (ex b)) :=
    Finset.injOn_of_card_image_eq (by rw [himg, hcard])
  have hwt : ∀ v ∈ act (ex b), wt E v ≠ 0 := by
    intro v hv
    obtain ⟨e, he, hve⟩ := (mem_act _ v).mp hv
    have h1 := Finset.prod_ne_zero_iff.mp hne e he
    have h2 : (∏ v ∈ e.val.toFinset, wt E v) ≠ 0 := by
      intro h
      apply h1
      show (∏ v ∈ e.val.toFinset, wt E v) ^ (ex b) e = 0
      rw [h, zero_pow (Finsupp.mem_support_iff.mp he)]
    exact Finset.prod_ne_zero_iff.mp h2 v (Sym2.mem_toFinset.mpr hve)
  have hrange : ∀ v ∈ act (ex b), ∃ x, E x = v := by
    intro v hv
    by_contra hc
    push Not at hc
    exact hwt v hv (wt_of_not E v hc)
  let t : Fin d → Fin 3 := fun j =>
    if h : ∃ s, E (j, s) ∈ act (ex b) then Classical.choose h else 0
  have ht_spec : ∀ j s, E (j, s) ∈ act (ex b) → t j = s := by
    intro j s hs
    have h : ∃ s, E (j, s) ∈ act (ex b) := ⟨s, hs⟩
    have hc := Classical.choose_spec h
    have h5 : E (j, Classical.choose h) = E (j, s) := hinj hc hs (by simp only [cl_E])
    have h' : t j = Classical.choose h := dif_pos h
    rw [h']
    exact congrArg Prod.snd (E.injective h5)
  have hT : ∀ j, t j ∈ Tf E H j := by
    intro j
    by_cases hj : E (j, 0) ∈ act (ex H)
    · rw [Tf, if_pos hj]
      exact Finset.mem_univ _
    · rw [Tf, if_neg hj, Finset.mem_singleton]
      have h : ¬ ∃ s, E (j, s) ∈ act (ex b) := by
        rintro ⟨s, hs⟩
        apply hj
        rw [← himg]
        exact Finset.mem_image.mpr ⟨E (j, s), hs, cl_E E (j, s)⟩
      exact dif_neg h
  have hcl_tau : ∀ v ∈ act (ex b), cl E v = tau E t v := by
    intro v hv
    obtain ⟨⟨j, s⟩, rfl⟩ := hrange v hv
    have hs : t j = s := ht_spec j s hv
    rw [← hs]
    exact (cl_E E (j, t j)).trans (tau_E_t E t j).symm
  refine ⟨t, hT, ?_⟩
  apply Subtype.ext
  funext e
  rw [lift_val]
  refine push_eq b H (tau E t) (cE E) (fun e he => ?_) hpush e
  apply Subtype.ext
  rw [cE_val E e (hval e he), relabel_val]
  exact Sym2.map_congr (fun x hx => hcl_tau x ((mem_act _ x).mpr ⟨e, he, hx⟩))

open Classical in
theorem diag_ne (H : Leafless n d) (hB : ∀ v ∈ act (ex H), ∃ j, E (j, 0) = v) :
    coeff (ex H) (phi E (O (Quotient.mk (graphIso n d) H))) ≠ 0 := by
  have hsum : (∑ t ∈ Fintype.piFinset (Tf E H),
      ∏ j : Fin d, om (t j) ^ deg (ex H) (E (j, 0))) =
      ∑ b : Leafless n d, if Quotient.mk (graphIso n d) b = Quotient.mk (graphIso n d) H then
        coeff (ex H) (phi E (monomial (ex b) 1)) else 0 := by
    refine Finset.sum_bij_ne_zero (fun t _ _ => lift E t H) ?_ ?_ ?_ ?_
    · intros
      exact Finset.mem_univ _
    · intro t ht _ t' ht' _ h
      exact lift_inj E H hB t t' (Fintype.mem_piFinset.mp ht) (Fintype.mem_piFinset.mp ht') h
    · intro b _ hb
      have hcl : Quotient.mk (graphIso n d) b = Quotient.mk (graphIso n d) H := by
        by_contra hc
        exact hb (if_neg hc)
      rw [if_pos hcl] at hb
      obtain ⟨t, ht, rfl⟩ := lift_surj E H hB b hcl hb
      refine ⟨t, Fintype.mem_piFinset.mpr ht, ?_, rfl⟩
      rw [← coeff_lift E H hB t]
      exact hb
    · intro t _ _
      have hm : Quotient.mk (graphIso n d) (lift E t H) = Quotient.mk (graphIso n d) H :=
        mk_actL _ H
      rw [if_pos hm, coeff_lift E H hB t]
  have key : (∏ j : Fin d, ∑ s ∈ Tf E H j, om s ^ deg (ex H) (E (j, 0))) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr (fun j _ => ?_)
    by_cases hj : E (j, 0) ∈ act (ex H)
    · rw [Tf, if_pos hj]
      exact om_sum_ne _ (two_le_deg H _ hj)
    · rw [Tf, if_neg hj, Finset.sum_singleton]
      simp [om]
  rw [Finset.prod_univ_sum] at key
  rw [coeff_phi_O, ← hsum]
  exact key

end Diag

theorem lower (d n : ℕ) (hn : 6 * d + 1 ≤ n) :
    Nat.card (Quotient (graphIso n d)) ≤ Module.finrank ℚ (restrictedPolynomials n d) := by
  apply lower_of_diag
  intro H
  obtain ⟨E, hE⟩ := exists_E (by omega : 3 * d ≤ n) (act (ex H)) (card_act_le H)
  exact ⟨E, diag_ne E H hE⟩

end LabB

namespace LabA

/-- The statement, with threshold 6 d + 1: the upper bound (graph polynomials span, leaf graphs
vanish modulo the star relations) and the lower bound (weighted test particles) put together. -/
theorem result : type_of% @OMA.S_oeis_a307316.main :=
  fun d => ⟨6 * d + 1, by omega, fun n hn => le_antisymm (LabA.upper d n hn) (LabB.lower d n hn)⟩

end LabA

theorem OMA.solution : type_of% @OMA.S_oeis_a307316.main := LabA.result
