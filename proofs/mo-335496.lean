import OMAStatements.S_mo_335496
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic

open OMA.S_mo_335496

namespace OMA.P_mo_335496

lemma inj (F K : Type*) [Field F] [Field K] [Algebra F K] :
    Function.Injective (gammaL1Hom F K) := by
  intro p q h
  have he (x : K) : (p.left : K) * p.right x = (q.left : K) * q.right x :=
    DFunLike.congr_fun h x
  have hu : p.left = q.left := Units.ext (by simpa using he 1)
  apply SemidirectProduct.ext hu
  ext x
  have hx := he x
  rw [hu] at hx
  exact mul_left_cancel₀ q.left.ne_zero hx

lemma gammaCard (F K : Type*) [Field F] [Field K] [Algebra F K] [Finite K] :
    Nat.card (gammaL1 F K) = Module.finrank F K * (Nat.card K - 1) := by
  have e := MonoidHom.ofInjective (inj F K)
  change Nat.card (gammaL1Hom F K).range = _
  rw [← Nat.card_congr e.toEquiv, SemidirectProduct.card, Nat.card_units,
    IsGalois.card_aut_eq_finrank, mul_comm]

lemma prod_eq (q d : ℕ) (hq : 1 < q) (hd : 2 ≤ d) :
    (∏ i : Fin d, (q ^ d - q ^ (i : ℕ))) = d * (q ^ d - 1) ↔ q = 2 ∧ d = 2 := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, d = n + 2 := ⟨d - 2, by omega⟩
  constructor
  · intro h
    rw [Fin.prod_univ_succ] at h
    simp only [Fin.val_zero, pow_zero, Fin.val_succ] at h
    have hp : 1 < q ^ (n + 2) := by
      exact (Nat.pow_lt_pow_right hq (show 0 < n + 2 by omega)).trans_le' (by simp)
    have he : (∏ i : Fin (n + 1), (q ^ (n + 2) - q ^ ((i : ℕ) + 1))) = n + 2 := by
      apply Nat.mul_left_cancel (show 0 < q ^ (n + 2) - 1 by omega)
      simpa [mul_comm] using h
    have hle : q ^ (n + 2) - q ≤ n + 2 := by
      have hh : q ^ (n + 2) - q ≤ ∏ i : Fin (n + 1), (q ^ (n + 2) - q ^ ((i : ℕ) + 1)) := by
        have hh := Finset.single_le_prod' (s := (Finset.univ : Finset (Fin (n + 1))))
          (f := fun i : Fin (n + 1) => q ^ (n + 2) - q ^ ((i : ℕ) + 1))
          (fun i _ => by
            have hh := Nat.pow_lt_pow_right hq (show (i : ℕ) + 1 < n + 2 by omega)
            omega) (Finset.mem_univ (0 : Fin (n + 1)))
        simpa using hh
      exact hh.trans_eq he
    have hn : n + 2 ≤ q ^ (n + 1) := Nat.succ_le_of_lt (Nat.lt_pow_self hq)
    have hm := Nat.mul_le_mul_right q hn
    rw [← pow_succ] at hm
    change (n + 2) * q ≤ q ^ (n + 2) at hm
    have hbound : (n + 2) * q ≤ (n + 2) + q := by omega
    have hq' : q = 2 := by
      nlinarith [Nat.mul_le_mul_left n (show 1 ≤ q by omega)]
    subst q
    exact ⟨rfl, by omega⟩
  · rintro ⟨rfl, h⟩
    have : n = 0 := by omega
    subst n
    norm_num [Fin.prod_univ_succ]

end OMA.P_mo_335496

open OMA.P_mo_335496

theorem OMA.solution : type_of% @OMA.S_mo_335496.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro F V _ _ _ _ G h
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    obtain ⟨g, hg, he⟩ := h 0 v
    exact hv (by simpa using he.symm)
  · intros
    infer_instance
  · intro F K _ _ _ _
    classical
    letI : Finite F := Finite.of_injective _ (algebraMap F K).injective
    letI := Fintype.ofFinite F
    letI : Finite (K ≃ₗ[F] K) := Finite.of_injective (fun g : K ≃ₗ[F] K => (g : K → K)) DFunLike.coe_injective
    let b := Module.finBasis F K
    let e := (Matrix.GeneralLinearGroup.toLin' b).trans (LinearMap.GeneralLinearGroup.generalLinearEquiv F K)
    have hc : Nat.card (K ≃ₗ[F] K) = ∏ i : Fin (Module.finrank F K),
        (Nat.card F ^ Module.finrank F K - Nat.card F ^ (i : ℕ)) := by
      rw [← Nat.card_congr e.toEquiv, Matrix.card_GL_field, Nat.card_eq_fintype_card]
    refine ⟨hc, gammaCard F K, fun hd => ?_⟩
    have hq : 1 < Nat.card F := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.one_lt_card
    rw [← Subgroup.card_eq_iff_eq_top, hc, gammaCard, Module.natCard_eq_pow_finrank (K := F), eq_comm]
    exact prod_eq _ _ hq hd
  · intro F K _ _ _
    have hh (u : Kˣ) (x : K) :
        gammaL1Hom F K (SemidirectProduct.inl u) x = (u : K) * x := by
      change (u : K) * (1 : K ≃ₐ[F] K) x = _
      rfl
    have hr (x y : K) (hx : x ≠ 0) (hy : y ≠ 0) :
        ∃! u : Kˣ, gammaL1Hom F K (SemidirectProduct.inl u) x = y := by
      let u := Units.mk0 (y / x) (div_ne_zero hy hx)
      have hu : (u : K) * x = y := div_mul_cancel₀ y hx
      refine ⟨u, (hh u x).trans hu, fun v hv => ?_⟩
      apply Units.ext
      exact mul_right_cancel₀ hx ((hh v x).symm.trans (hv.trans hu.symm))
    refine ⟨inj F K, ?_, hr, ?_⟩
    · intro x y hx hy
      obtain ⟨u, hu, _⟩ := hr x y hx hy
      exact ⟨_, ⟨SemidirectProduct.inl u, rfl⟩, hu⟩
    · intro g
      constructor
      · rintro ⟨⟨p, rfl⟩, hg⟩
        have hu : p.left = 1 := Units.ext (by simpa [gammaL1Hom] using hg)
        refine ⟨p.right, congrArg (gammaL1Hom F K) ?_⟩
        exact SemidirectProduct.ext hu rfl
      · rintro ⟨s, rfl⟩
        exact ⟨⟨_, rfl⟩, by change (1 : K) * s 1 = 1; simp⟩
  · intro F K _ _ _ _
    refine ⟨inferInstance, inferInstance, ?_⟩
    letI : Group.IsSolvable (K ≃ₐ[F] K) := by
      letI := IsCyclic.commGroup (α := K ≃ₐ[F] K)
      infer_instance
    letI : Group.IsSolvable (Kˣ ⋊[unitsAutAction F K] (K ≃ₐ[F] K)) :=
      Group.isSolvable_of_ker_le_range SemidirectProduct.inl SemidirectProduct.rightHom
        SemidirectProduct.range_inl_eq_ker_rightHom.ge
    exact Group.isSolvable_of_surjective (MonoidHom.rangeRestrict_surjective (gammaL1Hom F K))
  · intro F E V _ _ _ _ _ _ _
    refine ⟨?_, ?_, ?_⟩
    · intro g h he
      ext v
      exact DFunLike.congr_fun he v
    · intro G
      constructor
      · intro h u v hu hv
        obtain ⟨g, hg, he⟩ := h u v hu hv
        exact ⟨_, ⟨g, hg, rfl⟩, he⟩
      · intro h u v hu hv
        obtain ⟨g, ⟨f, hf, rfl⟩, he⟩ := h u v hu hv
        exact ⟨f, hf, he⟩
    · intro H
      constructor
      · intro h g hg e v
        obtain ⟨f, rfl⟩ := h hg
        exact f.map_smul e v
      · intro h g hg
        let f : V ≃ₗ[E] V :=
          { toEquiv := g.toEquiv, map_add' := g.map_add, map_smul' := h g hg }
        exact ⟨f, LinearEquiv.ext fun _ => rfl⟩
  · intro F E K _ _ _ _ _ _ _ _
    letI : Finite E := Finite.of_injective _ (algebraMap E K).injective
    constructor
    · rintro g ⟨_, ⟨p, rfl⟩, rfl⟩
      exact ⟨⟨p.left, p.right.restrictScalars F⟩, LinearEquiv.ext fun _ => rfl⟩
    · rw [gammaCard F K, gammaCard E K, ← Module.finrank_mul_finrank F E K, mul_assoc]
