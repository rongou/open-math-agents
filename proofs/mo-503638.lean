import OMAStatements.S_mo_503638

open scoped TensorProduct
open IsLocalRing Ideal

private lemma genProd_mem_pow {R ι : Type*} [CommRing R] [Fintype ι] {I : Ideal R}
    {a : ι → R} (ha : ∀ i, a i ∈ I) (α : ι →₀ ℕ) :
    (∏ i : ι, a i ^ α i) ∈ I ^ (α.sum fun _ e => e) := by
  classical
  have hsum : (α.sum fun _ e => e) = ∑ i : ι, α i := by simp [Finsupp.sum_fintype]
  rw [hsum]
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, pow_add]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (ha i) _) ih

private lemma pow_le_span_genProd {R ι : Type*} [CommRing R] [Fintype ι] {I : Ideal R}
    {a : ι → R} (hI : I = Ideal.span (Set.range a)) (k : ℕ) :
    I ^ k ≤ Ideal.span { r : R | ∃ α : ι →₀ ℕ, (α.sum fun _ e => e) = k ∧
      r = ∏ i : ι, a i ^ α i } := by
  classical
  induction k with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top, top_le_iff, Ideal.eq_top_iff_one]
    exact Ideal.subset_span ⟨0, by simp, by simp⟩
  | succ k ih =>
    rw [pow_succ]
    refine Ideal.mul_le.mpr fun x hx y hy => ?_
    refine Submodule.span_induction (p := fun z _ => z * y ∈ Ideal.span _) ?_ ?_ ?_ ?_ (ih hx)
    · rintro _ ⟨α, hα, rfl⟩
      rw [hI] at hy
      refine Submodule.span_induction (p := fun w _ => (∏ i : ι, a i ^ α i) * w ∈ Ideal.span _)
        ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨i, rfl⟩
        refine Ideal.subset_span ⟨α + Finsupp.single i 1, ?_, ?_⟩
        · rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), hα,
            Finsupp.sum_single_index rfl]
        · have hprod : (∏ j : ι, a j ^ ((α + Finsupp.single i 1 : ι →₀ ℕ) j)) =
              (∏ j : ι, a j ^ α j) * a i := by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
              ← Finset.mul_prod_erase Finset.univ (fun j => a j ^ α j) (Finset.mem_univ i)]
            simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, pow_add, pow_one]
            have heq : (∏ j ∈ Finset.univ.erase i, a j ^ α j * a j ^ Finsupp.single i 1 j) =
                ∏ j ∈ Finset.univ.erase i, a j ^ α j := by
              refine Finset.prod_congr rfl fun j hj => ?_
              rw [Finsupp.single_eq_of_ne (Finset.mem_erase.mp hj).1, pow_zero, mul_one]
            rw [heq]; ring
          exact hprod.symm
      · simp
      · intro u v _ _ hu hv; rw [mul_add]; exact Ideal.add_mem _ hu hv
      · intro c u _ hu; rw [mul_smul_comm]; exact Submodule.smul_mem _ c hu
    · simp
    · intro u v _ _ hu hv; rw [add_mul]; exact Ideal.add_mem _ hu hv
    · intro c u _ hu; rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hu

private lemma isNoetherianRing_adicCompletion (R : Type*) [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) : IsNoetherianRing (AdicCompletion I R) := by
  classical
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian I
  let ι := s
  let a : ι → R := Subtype.val
  have ha : ∀ i, a i ∈ I := fun i => hs ▸ Ideal.subset_span i.2
  have hI : I = Ideal.span (Set.range a) := by rw [← hs]; congr 1; ext x; simp [a, ι]
  let emb (k : ℕ) (β : ι → Fin k) : ι →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm fun i => (β i).val
  have hemb_inj : ∀ k, Function.Injective (emb k) := fun k β₁ β₂ h => by
    ext i; simpa [emb] using congr_arg (fun f : ι →₀ ℕ => f i) h
  let genProd (α : ι →₀ ℕ) : R := ∏ i : ι, a i ^ α i
  let J (k : ℕ) : Ideal R := I ^ k • (⊤ : Submodule R R)
  have hJ : ∀ k, J k = I ^ k := fun k => by dsimp only [J]; rw [Ideal.smul_eq_mul, Ideal.mul_top]
  let evalk (k : ℕ) (f : MvPowerSeries ι R) : R ⧸ J k :=
    Ideal.Quotient.mk (J k)
      (∑ β : ι → Fin k, MvPowerSeries.coeff (emb k β) f * genProd (emb k β))
  have evalk_trans : ∀ {m k : ℕ} (hmk : m ≤ k) (f : MvPowerSeries ι R),
      AdicCompletion.transitionMap I R hmk (evalk k f) = evalk m f := by
    intro m k hmk f
    change Ideal.Quotient.mk (J m) _ = Ideal.Quotient.mk (J m) _
    rw [Ideal.Quotient.eq, hJ m]
    let p (β : ι → Fin k) : Prop := ∀ i, (β i).val < m
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (ι → Fin k)) p]
    have h1 : (∑ β ∈ Finset.univ.filter p,
        MvPowerSeries.coeff (emb k β) f * genProd (emb k β)) =
        ∑ γ : ι → Fin m, MvPowerSeries.coeff (emb m γ) f * genProd (emb m γ) := by
      refine Finset.sum_bij (fun β hβ => fun i => ⟨(β i).val, (Finset.mem_filter.mp hβ).2 i⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun β₁ _ β₂ _ h => by ext i; exact Fin.mk.inj (congr_fun h i))
        (fun γ _ => ⟨fun i => ⟨(γ i).val, lt_of_lt_of_le (γ i).isLt hmk⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => (γ i).isLt⟩, rfl⟩)
        fun β hβ => by
          have : emb k β = emb m (fun i => ⟨(β i).val, (Finset.mem_filter.mp hβ).2 i⟩) := by
            ext i; simp [emb]
          rw [this]
    dsimp only [LinearMap.id_apply]
    rw [h1, add_sub_cancel_left]
    refine Ideal.sum_mem _ fun β hβ => Ideal.mul_mem_left _ _ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, p, not_forall, not_lt] at hβ
    obtain ⟨i0, hi0⟩ := hβ
    have hm_le : m ≤ (emb k β).sum fun _ e => e := by
      calc m ≤ (β i0).val := hi0
        _ = (emb k β) i0 := by simp [emb]
        _ ≤ ∑ i : ι, (emb k β) i :=
          Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ i0)
        _ = (emb k β).sum fun _ e => e := by simp [Finsupp.sum_fintype]
    exact Ideal.pow_le_pow_right hm_le (genProd_mem_pow ha (emb k β))
  have evalk_mul : ∀ k f g, evalk k (f * g) = evalk k f * evalk k g := by
    intro k f g
    change Ideal.Quotient.mk (J k) _ = Ideal.Quotient.mk (J k) _ * Ideal.Quotient.mk (J k) _
    rw [← map_mul, Ideal.Quotient.eq, hJ k]
    have hcoeff : ∀ β : ι → Fin k,
        MvPowerSeries.coeff (emb k β) (f * g) * genProd (emb k β) =
        ∑ q ∈ Finset.HasAntidiagonal.antidiagonal (emb k β),
          (MvPowerSeries.coeff q.1 f * genProd q.1) *
            (MvPowerSeries.coeff q.2 g * genProd q.2) := by
      intro β
      rw [MvPowerSeries.coeff_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q hq => ?_
      have hgp : genProd (emb k β) = genProd q.1 * genProd q.2 := by
        rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hq]
        simp only [genProd, ← Finset.prod_mul_distrib, Finsupp.coe_add, Pi.add_apply, pow_add]
      rw [hgp]; ring
    rw [Finset.sum_congr rfl fun β _ => hcoeff β, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    let S := (Finset.univ : Finset (ι → Fin k)).product (Finset.univ : Finset (ι → Fin k))
    have hrhs : (∑ x : ι → Fin k, ∑ y : ι → Fin k,
        (MvPowerSeries.coeff (emb k x) f * genProd (emb k x)) *
          (MvPowerSeries.coeff (emb k y) g * genProd (emb k y))) =
        ∑ xy ∈ S, (MvPowerSeries.coeff (emb k xy.1) f * genProd (emb k xy.1)) *
          (MvPowerSeries.coeff (emb k xy.2) g * genProd (emb k xy.2)) := by
      rw [← Finset.sum_product']; rfl
    rw [hrhs]
    let good (xy : (ι → Fin k) × (ι → Fin k)) : Prop := ∀ i, (xy.1 i).val + (xy.2 i).val < k
    rw [← Finset.sum_filter_add_sum_filter_not S good]
    have hlhs_eq : (∑ β : ι → Fin k, ∑ q ∈ Finset.HasAntidiagonal.antidiagonal (emb k β),
        (MvPowerSeries.coeff q.1 f * genProd q.1) *
          (MvPowerSeries.coeff q.2 g * genProd q.2)) =
        ∑ xy ∈ S.filter good,
          (MvPowerSeries.coeff (emb k xy.1) f * genProd (emb k xy.1)) *
            (MvPowerSeries.coeff (emb k xy.2) g * genProd (emb k xy.2)) := by
      refine Finset.sum_sigma' (Finset.univ : Finset (ι → Fin k))
        (fun β => Finset.HasAntidiagonal.antidiagonal (emb k β)) _ |>.trans ?_
      refine Finset.sum_bij (fun p hp =>
        (fun i => ⟨p.2.1 i, by
          have hle : p.2.1 i ≤ (emb k p.1) i := by
            rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_sigma.mp hp).2]
            exact Nat.le_add_right _ _
          exact lt_of_le_of_lt hle (by simp [emb])⟩,
         fun i => ⟨p.2.2 i, by
          have hle : p.2.2 i ≤ (emb k p.1) i := by
            rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_sigma.mp hp).2]
            exact Nat.le_add_left _ _
          exact lt_of_le_of_lt hle (by simp [emb])⟩))
        (fun p hp => by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, fun i => ?_⟩
          have hsum := congr_arg (fun v : ι →₀ ℕ => v i)
            (Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_sigma.mp hp).2)
          simpa [emb] using lt_of_eq_of_lt hsum (p.1 i).isLt)
        (fun p₁ hp₁ p₂ hp₂ heq => by
          have h1 : p₁.2.1 = p₂.2.1 := by
            ext i; exact Fin.mk.inj (congr_fun (congr_arg Prod.fst heq) i)
          have h2 : p₁.2.2 = p₂.2.2 := by
            ext i; exact Fin.mk.inj (congr_fun (congr_arg Prod.snd heq) i)
          have hfst : p₁.1 = p₂.1 := by
            apply hemb_inj k
            rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_sigma.mp hp₁).2,
                ← Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_sigma.mp hp₂).2, h1, h2]
          exact Sigma.ext hfst (heq_of_eq (Prod.ext h1 h2)))
        (fun xy hxy => by
          have hgood := (Finset.mem_filter.mp hxy).2
          refine ⟨⟨fun i => ⟨(xy.1 i).val + (xy.2 i).val, hgood i⟩,
            (emb k xy.1, emb k xy.2)⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · rw [Finset.HasAntidiagonal.mem_antidiagonal]; ext i; simp [emb]
          · exact Prod.ext (funext fun i => Fin.ext (by simp [emb]))
              (funext fun i => Fin.ext (by simp [emb])))
        (fun p hp => by
          dsimp only
          have he : ∀ (u : ι → Fin k) (v : ι →₀ ℕ), (∀ i, (u i).val = v i) → emb k u = v :=
            fun u v huv => by ext i; simp [emb, huv i]
          rw [he _ p.2.1 (fun _ => rfl), he _ p.2.2 (fun _ => rfl)])
    rw [hlhs_eq, sub_add_cancel_left, neg_mem_iff]
    refine Ideal.sum_mem _ fun xy hxy => ?_
    simp only [Finset.mem_filter, good, not_forall, not_lt] at hxy
    obtain ⟨i0, hi0⟩ := hxy.2
    have hgp : genProd (emb k xy.1) * genProd (emb k xy.2) =
        genProd (emb k xy.1 + emb k xy.2) := by
      simp only [genProd, ← Finset.prod_mul_distrib, Finsupp.coe_add, Pi.add_apply, pow_add]
    have hre : (MvPowerSeries.coeff (emb k xy.1) f * genProd (emb k xy.1)) *
        (MvPowerSeries.coeff (emb k xy.2) g * genProd (emb k xy.2)) =
        (MvPowerSeries.coeff (emb k xy.1) f * MvPowerSeries.coeff (emb k xy.2) g) *
          genProd (emb k xy.1 + emb k xy.2) := by rw [← hgp]; ring
    rw [hre]
    refine Ideal.mul_mem_left _ _ ?_
    have hk_le : k ≤ (emb k xy.1 + emb k xy.2).sum fun _ e => e := by
      calc k ≤ (xy.1 i0).val + (xy.2 i0).val := hi0
        _ = (emb k xy.1 + emb k xy.2) i0 := by simp [emb]
        _ ≤ ∑ i : ι, (emb k xy.1 + emb k xy.2) i :=
          Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ i0)
        _ = (emb k xy.1 + emb k xy.2).sum fun _ e => e := by simp [Finsupp.sum_fintype]
    exact Ideal.pow_le_pow_right hk_le (genProd_mem_pow ha _)
  let φ : MvPowerSeries ι R →+* AdicCompletion I R :=
    { toFun := fun f => ⟨fun k => evalk k f, fun hmk => evalk_trans hmk f⟩
      map_one' := by
        ext k
        cases k with
        | zero =>
          haveI : Subsingleton (R ⧸ J 0) :=
            Submodule.Quotient.subsingleton_iff.mpr (by simp [J])
          exact Subsingleton.elim _ _
        | succ k =>
          change Ideal.Quotient.mk (J (k + 1)) _ = 1
          have h1 : (∑ β : ι → Fin (k + 1),
              MvPowerSeries.coeff (emb (k + 1) β) (1 : MvPowerSeries ι R) *
                genProd (emb (k + 1) β)) = 1 := by
            rw [Finset.sum_eq_single (fun _ => 0)]
            · have he0 : emb (k + 1) (fun _ => 0) = 0 := by ext i; simp [emb]
              simp [he0, genProd]
            · intro β _ hβ
              have he0 : emb (k + 1) (fun _ => 0) = 0 := by ext i; simp [emb]
              have hne : emb (k + 1) β ≠ 0 :=
                fun h => hβ (hemb_inj (k + 1) (h.trans he0.symm))
              simp [MvPowerSeries.coeff_one, hne]
            · simp
          rw [h1, map_one]
      map_mul' := fun f g => by ext k; exact evalk_mul k f g
      map_zero' := by ext k; change Ideal.Quotient.mk (J k) _ = 0; simp
      map_add' := fun f g => by
        ext k
        change Ideal.Quotient.mk (J k) _ =
          Ideal.Quotient.mk (J k) _ + Ideal.Quotient.mk (J k) _
        rw [← map_add]; congr 1
        simp only [map_add, add_mul, Finset.sum_add_distrib] }
  refine isNoetherianRing_of_surjective _ _ φ fun x => ?_
  choose r_raw hr_raw using fun k => Ideal.Quotient.mk_surjective (x.1 k)
  let r : ℕ → R := fun k => if k = 0 then 0 else r_raw k
  have hr : ∀ k, Ideal.Quotient.mk (J k) (r k) = x.1 k := fun k => by
    cases k with
    | zero =>
      haveI : Subsingleton (R ⧸ J 0) :=
        Submodule.Quotient.subsingleton_iff.mpr (by simp [J])
      exact Subsingleton.elim _ _
    | succ k => exact hr_raw (k + 1)
  have hdiff : ∀ k : ℕ, r (k + 1) - r k ∈ I ^ k := fun k => by
    rw [← hJ k, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero, hr k]
    have hx := x.2 (Nat.le_succ k)
    rwa [← hr (k + 1)] at hx
  have hcoeff_exists : ∀ k : ℕ, ∃ (F : Finset (ι →₀ ℕ)) (c : (ι →₀ ℕ) → R),
      (∀ α ∈ F, (α.sum fun _ e => e) = k) ∧
      r (k + 1) - r k = ∑ α ∈ F, c α * genProd α := by
    intro k
    have hmem := pow_le_span_genProd hI k (hdiff k)
    rw [Submodule.mem_span_set'] at hmem
    obtain ⟨m, c_raw, v, hv_eq⟩ := hmem
    choose α_of hα_deg hα_eq using fun t : Fin m => (v t).2
    let F : Finset (ι →₀ ℕ) := Finset.univ.image α_of
    let c : (ι →₀ ℕ) → R := fun α => ∑ t ∈ Finset.univ.filter (fun t => α_of t = α), c_raw t
    refine ⟨F, c, ?_, ?_⟩
    · intro α hα
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hα
      exact hα_deg t
    · rw [← hv_eq]
      calc (∑ t : Fin m, c_raw t • (v t).1)
          = ∑ t : Fin m, c_raw t * genProd (α_of t) :=
            Finset.sum_congr rfl fun t _ => by rw [smul_eq_mul, hα_eq t]
        _ = ∑ α ∈ F, ∑ t ∈ Finset.univ.filter (fun t => α_of t = α),
              c_raw t * genProd (α_of t) :=
            (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := F)
              (fun t _ => Finset.mem_image_of_mem α_of (Finset.mem_univ t))
              (fun t => c_raw t * genProd (α_of t))).symm
        _ = ∑ α ∈ F, c α * genProd α := Finset.sum_congr rfl fun α _ => by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_filter.mp ht).2]
  choose F c hF_deg hc_eq using hcoeff_exists
  let deg (α : ι →₀ ℕ) : ℕ := α.sum fun _ e => e
  let f : MvPowerSeries ι R := fun α => if α ∈ F (deg α) then c (deg α) α else 0
  refine ⟨f, ?_⟩
  ext k
  rw [← hr k]
  change Ideal.Quotient.mk (J k) _ = Ideal.Quotient.mk (J k) (r k)
  rw [Ideal.Quotient.eq, hJ k]
  let p_deg (β : ι → Fin k) : Prop := deg (emb k β) < k
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (ι → Fin k)) p_deg]
  have hf_coeff : ∀ α, MvPowerSeries.coeff α f = if α ∈ F (deg α) then c (deg α) α else 0 := fun _ => rfl
  have hlow : (∑ β ∈ Finset.univ.filter p_deg, MvPowerSeries.coeff (emb k β) f * genProd (emb k β)) = r k := by
    have hsplit_j : (∑ β ∈ Finset.univ.filter p_deg, MvPowerSeries.coeff (emb k β) f * genProd (emb k β)) =
        ∑ j ∈ Finset.range k, ∑ α ∈ F j, c j α * genProd α := by
      have hinner : ∀ j ∈ Finset.range k,
          (∑ β ∈ (Finset.univ.filter p_deg).filter (fun β => deg (emb k β) = j),
            MvPowerSeries.coeff (emb k β) f * genProd (emb k β)) =
          ∑ α ∈ F j, c j α * genProd α := by
        intro j hj
        have hj' := Finset.mem_range.mp hj
        let S_j := (Finset.univ.filter p_deg).filter (fun β => deg (emb k β) = j)
        have hinc : F j ⊆ Finset.image (emb k) S_j := by
          intro α hα
          have hαj : deg α = j := hF_deg j α hα
          have hα_lt : ∀ i, α i < k := fun i => by
            calc α i ≤ ∑ t : ι, α t := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
              _ = deg α := by simp [deg, Finsupp.sum_fintype]
              _ < k := hαj ▸ hj'
          refine Finset.mem_image.mpr ⟨fun i => ⟨α i, hα_lt i⟩, ?_, by ext i; simp [emb]⟩
          simp only [S_j, Finset.mem_filter, Finset.mem_univ, true_and, p_deg]
          have hdeg_eq : deg (emb k fun i => ⟨α i, hα_lt i⟩) = j := by
            convert hαj using 2; ext i; simp [emb]
          exact ⟨hdeg_eq ▸ hj', hdeg_eq⟩
        rw [← Finset.sum_image (f := fun α => MvPowerSeries.coeff α f * genProd α)
          (fun β₁ _ β₂ _ h => hemb_inj k h)]
        rw [← Finset.sum_subset hinc]
        · exact Finset.sum_congr rfl fun α hα => by
            simp only [hf_coeff, deg, hF_deg j α hα, if_pos hα]
        · intro α hα hnot
          obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hα
          simp [hf_coeff, (Finset.mem_filter.mp hβ).2, hnot]
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter p_deg) (t := Finset.range k)
        (g := fun β => deg (emb k β)) (fun β hβ => Finset.mem_range.mpr (Finset.mem_filter.mp hβ).2)
        (fun β => MvPowerSeries.coeff (emb k β) f * genProd (emb k β))]
      exact Finset.sum_congr rfl hinner
    rw [hsplit_j]
    have htele : (∑ j ∈ Finset.range k, ∑ α ∈ F j, c j α * genProd α) =
        ∑ j ∈ Finset.range k, (r (j + 1) - r j) :=
      Finset.sum_congr rfl fun j _ => (hc_eq j).symm
    rw [htele, Finset.sum_range_sub r k]
    simp [r]
  rw [hlow, add_sub_cancel_left]
  refine Ideal.sum_mem _ fun β hβ => Ideal.mul_mem_left _ _ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, p_deg, not_lt] at hβ
  exact Ideal.pow_le_pow_right hβ (genProd_mem_pow ha (emb k β))

private lemma regularLocalRing_of_fiber_and_goingDown
    (A B : Type*) [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    [IsNoetherianRing A] [IsNoetherianRing B] [Algebra A B]
    [IsLocalHom (algebraMap A B)] [Module.Flat A B]
    (hA : IsRegularLocalRing A)
    (hF : IsRegularLocalRing (B ⧸ (maximalIdeal A).map (algebraMap A B))) :
    IsRegularLocalRing B := by
  let pB : Ideal B := (maximalIdeal A).map (algebraMap A B)
  have hpB_le : pB ≤ maximalIdeal B :=
    Ideal.map_le_iff_le_comap.mpr (le_of_eq (IsLocalRing.maximalIdeal_comap (algebraMap A B)).symm)
  have hpB_ne_top : pB ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal B).ne_top hpB_le
  haveI : Nontrivial (B ⧸ pB) := Ideal.Quotient.nontrivial_iff.mpr hpB_ne_top
  let r : ℕ := (maximalIdeal A).spanFinrank
  let s : ℕ := (maximalIdeal (B ⧸ pB)).spanFinrank
  have hlower : ((r + s : ℕ) : WithBot ℕ∞) ≤ ringKrullDim B := by
    have hhtA : Order.height (⟨maximalIdeal A, (maximalIdeal.isMaximal A).isPrime⟩ : PrimeSpectrum A) = r := by
      rw [← PrimeSpectrum.height_eq_orderHeight, ← WithBot.coe_inj]
      dsimp only
      rw [IsLocalRing.maximalIdeal_height_eq_ringKrullDim, ← hA.spanFinrank_maximalIdeal]
      rfl
    obtain ⟨lA, hlA_last, hlA_len⟩ := Order.exists_series_of_height_eq_coe _ hhtA
    have hhtF : Order.height
        (⟨maximalIdeal (B ⧸ pB), (maximalIdeal.isMaximal _).isPrime⟩ : PrimeSpectrum (B ⧸ pB)) = s := by
      rw [← PrimeSpectrum.height_eq_orderHeight, ← WithBot.coe_inj]
      dsimp only
      rw [IsLocalRing.maximalIdeal_height_eq_ringKrullDim, ← hF.spanFinrank_maximalIdeal]
      rfl
    obtain ⟨lF, hlF_last, hlF_len⟩ := Order.exists_series_of_height_eq_coe _ hhtF
    have hmono : StrictMono (PrimeSpectrum.comap (Ideal.Quotient.mk pB)) := fun q₁ q₂ hlt => by
      refine lt_of_le_of_ne (fun x hx => hlt.le hx) fun heq => hlt.ne ?_
      ext1
      exact Ideal.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective (congr_arg PrimeSpectrum.asIdeal heq)
    let lB : LTSeries (PrimeSpectrum B) :=
      lF.map (PrimeSpectrum.comap (Ideal.Quotient.mk pB)) hmono
    have hhead_le : pB ≤ lB.head.asIdeal := fun x hx => by
      change Ideal.Quotient.mk pB x ∈ lF.head.asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
      exact lF.head.asIdeal.zero_mem
    have hhead_over : lB.head.asIdeal.LiesOver (maximalIdeal A) := by
      constructor
      refine (maximalIdeal.isMaximal A).eq_of_le (Ideal.IsPrime.comap (algebraMap A B)).ne_top ?_
      exact Ideal.map_le_iff_le_comap.mp hhead_le
    haveI : lB.head.asIdeal.LiesOver lA.last.asIdeal := by simpa [hlA_last] using hhead_over
    obtain ⟨l_down, hdown_len, hdown_last, _⟩ := Ideal.exists_ltSeries_of_hasGoingDown lA lB.head.asIdeal
    have hlen : (l_down.smash lB hdown_last).length = r + s := by
      simp [RelSeries.smash_length, hdown_len, hlA_len, lB, hlF_len]
    simpa [RelSeries.smash_length, hdown_len, hlA_len, lB, hlF_len, ringKrullDim] using
      Order.LTSeries.length_le_krullDim (l_down.smash lB hdown_last)
  have hupper : (maximalIdeal B).spanFinrank ≤ r + s := by
    let fgA := (maximalIdeal A).fg_of_isNoetherianRing
    let fgF := (maximalIdeal (B ⧸ pB)).fg_of_isNoetherianRing
    let gA := (maximalIdeal A).generators
    let gF := (maximalIdeal (B ⧸ pB)).generators
    let lift : (B ⧸ pB) → B := Function.surjInv Ideal.Quotient.mk_surjective
    let gF' := lift '' gF
    have hcomap : (maximalIdeal (B ⧸ pB)).comap (Ideal.Quotient.mk pB) = maximalIdeal B :=
      IsLocalRing.eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective)
    have hspan_eq : Ideal.span ((algebraMap A B '' gA) ∪ gF') = maximalIdeal B := by
      refine le_antisymm (Ideal.span_le.mpr ?_) fun b hb => ?_
      · rintro x (⟨a, ha, rfl⟩ | ⟨z, hz, rfl⟩)
        · exact hpB_le (Ideal.mem_map_of_mem _ ((maximalIdeal A).span_generators ▸ Submodule.subset_span ha))
        · rw [← hcomap]; change Ideal.Quotient.mk pB (lift z) ∈ maximalIdeal (B ⧸ pB)
          rw [Function.surjInv_eq Ideal.Quotient.mk_surjective]
          exact (maximalIdeal (B ⧸ pB)).span_generators ▸ Submodule.subset_span hz
      · have hmk : Ideal.Quotient.mk pB b ∈ maximalIdeal (B ⧸ pB) := by rwa [← hcomap] at hb
        rw [← (maximalIdeal (B ⧸ pB)).span_generators] at hmk
        have himg : Ideal.Quotient.mk pB '' gF' = (maximalIdeal (B ⧸ pB)).generators := by
          rw [Set.image_image]; ext z; simp [lift, gF, Function.surjInv_eq Ideal.Quotient.mk_surjective]
        rw [← himg] at hmk
        change Ideal.Quotient.mk pB b ∈ Ideal.span (Ideal.Quotient.mk pB '' gF') at hmk
        rw [← Ideal.map_span (Ideal.Quotient.mk pB) gF'] at hmk
        obtain ⟨y, hy, hyb⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hmk
        have hdiff : b - y ∈ pB := by rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hyb, sub_self]
        change b - y ∈ (maximalIdeal A).map (algebraMap A B) at hdiff
        rw [← (maximalIdeal A).span_generators, Ideal.map_span] at hdiff
        have hb_mem : (b - y) + y ∈ Ideal.span ((algebraMap A B '' gA) ∪ gF') :=
          Ideal.add_mem _ (Ideal.span_mono Set.subset_union_left hdiff) (Ideal.span_mono Set.subset_union_right hy)
        simpa using hb_mem
    have hfinA := Submodule.FG.finite_generators fgA
    have hfinF := Submodule.FG.finite_generators fgF
    have hfin := (hfinA.image (algebraMap A B)).union (hfinF.image lift)
    calc (maximalIdeal B).spanFinrank
        = (Ideal.span ((algebraMap A B '' gA) ∪ gF')).spanFinrank := by rw [hspan_eq]
      _ ≤ ((algebraMap A B '' gA) ∪ gF').ncard := Submodule.spanFinrank_span_le_ncard_of_finite hfin
      _ ≤ (algebraMap A B '' gA).ncard + gF'.ncard := Set.ncard_union_le _ _
      _ ≤ gA.ncard + gF.ncard := add_le_add (Set.ncard_image_le hfinA) (Set.ncard_image_le hfinF)
      _ = r + s := by rw [Submodule.FG.generators_ncard fgA, Submodule.FG.generators_ncard fgF]
  exact IsRegularLocalRing.of_spanFinrank_maximalIdeal_le B (le_trans (Nat.cast_le.mpr hupper) hlower)

theorem OMA.solution : type_of% @OMA.S_mo_503638.main := by
  intro R _ _ _ hExc d hRd
  obtain ⟨_, hG, _⟩ := hExc
  let Rhat := AdicCompletion (IsLocalRing.maximalIdeal R) R
  let S := Localization.Away (algebraMap R Rhat d)
  haveI : IsNoetherianRing Rhat := isNoetherianRing_adicCompletion R (IsLocalRing.maximalIdeal R)
  haveI : IsNoetherianRing S :=
    IsLocalization.isNoetherianRing (Submonoid.powers (algebraMap R Rhat d)) S ‹_›
  rw [isRegularRing_iff]
  intro Q₀ hQ₀
  let Q : Ideal Rhat := Q₀.comap (algebraMap Rhat S)
  have hQ : Q.IsPrime := Ideal.IsPrime.comap _
  have hdisj_Q : Disjoint (Submonoid.powers (algebraMap R Rhat d) : Set Rhat) Q := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ hmem
    have hunit : IsUnit (algebraMap Rhat S (algebraMap R Rhat d ^ n)) := by
      rw [map_pow]
      exact (IsLocalization.Away.algebraMap_isUnit (S := S) (algebraMap R Rhat d)).pow n
    exact hQ₀.ne_top (Ideal.eq_top_of_isUnit_mem Q₀ hmem hunit)
  let p : Ideal R := Q.comap (algebraMap R Rhat)
  have hp : p.IsPrime := Ideal.IsPrime.comap _
  have hdisj_p : Disjoint (Submonoid.powers d : Set R) p := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ hmem
    have hmem' : algebraMap R Rhat d ^ n ∈ Q := by simpa [p] using hmem
    exact Set.disjoint_left.mp hdisj_Q ⟨n, rfl⟩ hmem'
  let Rd := Localization.Away d
  let p₀ : Ideal Rd := p.map (algebraMap R Rd)
  have hp₀ : p₀.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers d) Rd p hp hdisj_p
  let A := Localization.AtPrime p
  let B := Localization.AtPrime Q
  have hloc_A : IsLocalization.AtPrime (Localization.AtPrime p₀) p := by
    convert IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
      (Submonoid.powers d) (Localization.AtPrime p₀) p₀
    exact (IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers d) Rd hp hdisj_p).symm
  haveI : IsRegularLocalRing A := IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p₀) A).toRingEquiv
  have hloc_B : IsLocalization.AtPrime (Localization.AtPrime Q₀) Q := by
    convert IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
      (Submonoid.powers (algebraMap R Rhat d)) (Localization.AtPrime Q₀) Q₀
  have hQ_over : Q.LiesOver p := ⟨rfl⟩
  letI : Algebra A B := Localization.AtPrime.algebraOfLiesOver p Q
  haveI : Localization.AtPrime.IsLiesOverAlgebra p Q := ⟨rfl⟩
  haveI : IsLocalHom (algebraMap A B) := by
    change IsLocalHom (Localization.localRingHom p Q (algebraMap R Rhat) rfl)
    infer_instance
  haveI : IsRegularRing (p.ResidueField ⊗[p.ResidueField] p.Fiber Rhat) := hG p p.ResidueField
  let e_lid_alg := Algebra.TensorProduct.lid p.ResidueField (p.Fiber Rhat)
  let e_lid : (p.ResidueField ⊗[p.ResidueField] p.Fiber Rhat) ≃+* p.Fiber Rhat :=
    { toFun := e_lid_alg, invFun := e_lid_alg.symm,
      left_inv := e_lid_alg.left_inv, right_inv := e_lid_alg.right_inv,
      map_mul' := e_lid_alg.map_mul', map_add' := e_lid_alg.map_add' }
  have hF_reg : IsRegularRing (p.Fiber Rhat) := by
    convert IsRegularRing.of_ringEquiv (R := p.ResidueField ⊗[p.ResidueField] p.Fiber Rhat) e_lid
  let q_F : PrimeSpectrum (p.Fiber Rhat) :=
    PrimeSpectrum.preimageEquivFiber R Rhat ⟨p, hp⟩ ⟨⟨Q, hQ⟩, rfl⟩
  have hqF_comap : q_F.asIdeal.comap Algebra.TensorProduct.includeRight.toRingHom = Q := by
    have hinv := (PrimeSpectrum.preimageEquivFiber R Rhat ⟨p, hp⟩).left_inv ⟨⟨Q, hQ⟩, rfl⟩
    exact congr_arg (fun z => z.1.asIdeal) hinv
  haveI hloc_qF : IsRegularLocalRing (Localization.AtPrime q_F.asIdeal) :=
    isRegularRing_iff.mp hF_reg q_F.asIdeal
  let r_F : Ideal Rhat := q_F.asIdeal.comap Algebra.TensorProduct.includeRight.toRingHom
  have hr_F : r_F = Q.comap (RingEquiv.refl Rhat : Rhat →+* Rhat) := by
    change r_F = Q.comap (RingHom.id Rhat); rw [Ideal.comap_id]; exact hqF_comap
  let Sr := Localization.AtPrime r_F
  let e_loc : Sr ≃+* B := Localization.localRingEquiv r_F Q (RingEquiv.refl Rhat) hr_F
  have he_map : ((p.map (algebraMap R Rhat)).map (algebraMap Rhat Sr)).map (e_loc : Sr →+* B) =
      (maximalIdeal A).map (algebraMap A B) := by
    have hcomp : (e_loc : Sr →+* B).comp (algebraMap Rhat Sr) = algebraMap Rhat B :=
      RingHom.ext fun x => Localization.localRingHom_to_map r_F Q (RingEquiv.refl Rhat) hr_F x
    rw [Ideal.map_map, hcomp, Ideal.map_map, ← IsScalarTower.algebraMap_eq R Rhat B,
      ← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map, ← IsScalarTower.algebraMap_eq R A B]
  let e_fib : Localization.AtPrime q_F.asIdeal ≃+* (B ⧸ (maximalIdeal A).map (algebraMap A B)) :=
    (Ideal.Fiber.algEquivAux₂ p q_F.asIdeal).toRingEquiv.trans (Ideal.quotientEquiv _ _ e_loc he_map.symm)
  have hFib_loc : IsRegularLocalRing (B ⧸ (maximalIdeal A).map (algebraMap A B)) := by
    convert IsRegularLocalRing.of_ringEquiv (R := Localization.AtPrime q_F.asIdeal) e_fib
  have hB_reg : IsRegularLocalRing B := regularLocalRing_of_fiber_and_goingDown A B inferInstance hFib_loc
  exact IsRegularLocalRing.of_ringEquiv (IsLocalization.algEquiv Q.primeCompl B (Localization.AtPrime Q₀)).toRingEquiv
