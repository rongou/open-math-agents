import OMAStatements.S_mo_253135

open scoped BigOperators MonoidAlgebra
open Module Submodule
namespace OrbitPartition

/-- Each character value is a sum of roots of unity. -/
private theorem character_integral {G V : Type} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (g : G) : IsIntegral ℤ (ρ.character g) := by
  let f := ρ g
  change IsIntegral ℤ (LinearMap.trace ℂ V f)
  rw [End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits f.charpoly)]
  apply IsIntegral.multiset_sum
  intro z hz
  have he := (End.hasEigenvalue_iff_isRoot_charpoly f z).2 (Polynomial.isRoot_of_mem_roots hz)
  obtain ⟨x, hx⟩ := he.exists_hasEigenvector
  have hf : f ^ orderOf g = 1 := by
    change ρ g ^ orderOf g = 1
    rw [← map_pow, pow_orderOf_eq_one, map_one]
  have hz' : z ^ orderOf g = 1 := by
    apply smul_left_injective ℂ hx.2
    simpa [hf] using (hx.pow_apply (orderOf g)).symm
  refine ⟨Polynomial.X ^ orderOf g - 1,
    (Polynomial.monic_X_pow_sub_C (1 : ℤ) (orderOf_pos g).ne'), ?_⟩
  simp [hz']

/-- The character-weighted group algebra element acts by the integral scalar
equal to the group order divided by the irreducible degree. -/
private theorem degree_dvd {G V : Type} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) [ρ.IsIrreducible] [Nontrivial V] :
    finrank ℂ V ∣ Fintype.card G := by
  classical
  let A := integralClosure ℤ ℂ
  let z : A[G] := ∑ g : G, MonoidAlgebra.single g ⟨ρ.character g⁻¹, character_integral ρ g⁻¹⟩
  let F : A[G] →+* End ℂ V :=
    ρ.asAlgebraHom.toRingHom.comp (MonoidAlgebra.mapRingHom G (integralClosure ℤ ℂ).val.toRingHom)
  have hz : F z = ∑ g : G, ρ.character g⁻¹ • ρ g := by
    simp [F, z, Representation.asAlgebraHom, MonoidAlgebra.lift_single]
  have hcomm (h : G) : F z * ρ h = ρ h * F z := by
    rw [hz, Finset.sum_mul, Finset.mul_sum]
    refine (Equiv.sum_comp (Equiv.mulLeft h) (fun g : G ↦ ρ.character g⁻¹ • ρ g * ρ h)).symm.trans ?_
    refine (Finset.sum_congr rfl fun g _ ↦ ?_).trans
      ((Equiv.sum_comp (Equiv.mulRight h) (fun g : G ↦ ρ h * (ρ.character g⁻¹ • ρ g))).trans rfl)
    rw [smul_mul_assoc, mul_smul_comm, ← map_mul, ← map_mul]
    change ρ.character (h * g)⁻¹ • ρ (h * g * h) = ρ.character (g * h)⁻¹ • ρ (h * (g * h))
    simp only [mul_inv_rev, mul_assoc]
    rw [ρ.char_mul_comm (g⁻¹) (h⁻¹)]
  let T : Representation.IntertwiningMap ρ ρ :=
    { toLinearMap := F z
      isIntertwining' := hcomm }
  obtain ⟨a, ha⟩ := Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
    |>.2 T
  have heq : algebraMap ℂ (End ℂ V) a = F z := by
    exact congrArg Representation.IntertwiningMap.toLinearMap ha
  have hint : IsIntegral ℤ a := by
    have : Module.Finite A A[G] := Module.Finite.of_basis (MonoidAlgebra.basis G A)
    have hi : IsIntegral ℤ z := isIntegral_trans z (IsIntegral.of_finite A z)
    refine (isIntegral_algebraMap_iff (FaithfulSMul.algebraMap_injective ℂ (End ℂ V))).1 ?_
    rw [heq]
    exact map_isIntegral_int F hi
  have hG : (Nat.card G : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  let : Invertible (Nat.card G : ℂ) := invertibleOfNonzero hG
  have hsum : ∑ g : G, ρ.character g * ρ.character g⁻¹ = (Fintype.card G : ℂ) := by
    have e : Nonempty (Representation.Equiv ρ ρ) := ⟨Representation.Equiv.refl ρ⟩
    have h := Representation.char_orthonormal ρ ρ
    rw [if_pos e, inv_mul_eq_iff_eq_mul₀ hG] at h
    rwa [mul_one, ← Fintype.card_eq_nat_card] at h
  have htrace := congrArg (LinearMap.trace ℂ V) heq
  rw [hz, map_sum] at htrace
  have hmul : a * (finrank ℂ V : ℂ) = (Fintype.card G : ℂ) := by
    rw [← hsum]
    simpa [Algebra.algebraMap_eq_smul_one, LinearMap.trace_one, Representation.character,
      smul_eq_mul, mul_comm] using htrace
  have hd : (finrank ℂ V : ℂ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℂ) (M := V)).ne'
  let q : ℚ := (Fintype.card G : ℚ) / (finrank ℂ V : ℚ)
  have hq : (q : ℂ) = a := by
    simpa [q, Rat.cast_div, eq_comm] using (eq_div_iff hd).2 hmul
  have hqint : IsIntegral ℤ q :=
    (isIntegral_algebraMap_iff (algebraMap ℚ ℂ).injective).1 (by simpa [hq] using hint)
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.1 hqint
  have hm' : (m : ℂ) = a := by
    rw [← hq, ← hm]
    simp
  rw [← hm'] at hmul
  have hn : m * (finrank ℂ V : ℤ) = (Fintype.card G : ℤ) := by exact_mod_cast hmul
  exact_mod_cast (show (finrank ℂ V : ℤ) ∣ (Fintype.card G : ℤ) from ⟨m, by rw [← hn, mul_comm]⟩)

end OrbitPartition
namespace OrbitPartition

private def choiceSpan {ι κ W : Type} [AddCommGroup W] [Module ℂ W]
    (f : ι → κ → W) (s : Finset ι) : Submodule ℂ W :=
  span ℂ {x | ∃ i ∈ s, ∃ j, f i j = x}

private theorem choiceSpan_union {ι κ W : Type} [AddCommGroup W] [Module ℂ W]
    [DecidableEq ι] (f : ι → κ → W) (s t : Finset ι) :
    choiceSpan f (s ∪ t) = choiceSpan f s ⊔ choiceSpan f t := by
  rw [choiceSpan, choiceSpan, choiceSpan, ← span_union]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, Finset.mem_union, Set.mem_union]
  aesop

private theorem choiceSpan_map {ι κ W W' : Type} [AddCommGroup W] [Module ℂ W]
    [AddCommGroup W'] [Module ℂ W'] (f : ι → κ → W) (s : Finset ι) (L : W →ₗ[ℂ] W') :
    choiceSpan (fun i j ↦ L (f i j)) s = (choiceSpan f s).map L := by
  rw [choiceSpan, choiceSpan, ← span_image]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  aesop

private theorem quotient_rank {W : Type} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (P S : Submodule ℂ W) :
    finrank ℂ ((P ⊔ S : Submodule ℂ W)) =
      finrank ℂ P + finrank ℂ (S.map P.mkQ) := by
  let T : Submodule ℂ W := P ⊔ S
  have hr : LinearMap.range (P.mkQ.comp T.subtype) = S.map P.mkQ := by
    rw [LinearMap.range_comp, range_subtype, show T = P ⊔ S from rfl, Submodule.map_sup]
    have hzero : P.map P.mkQ = ⊥ := by simp
    rw [hzero, bot_sup_eq]
  have hk : LinearMap.ker (P.mkQ.comp T.subtype) = P.comap T.subtype := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  have hdim := LinearMap.finrank_range_add_finrank_ker (P.mkQ.comp T.subtype)
  rw [hr, hk, (Submodule.comapSubtypeEquivOfLe (show P ≤ T from le_sup_left)).finrank_eq,
    add_comm] at hdim
  exact hdim.symm

/-- A family of sets of vectors admits independent representatives if the choices over
each subset of indices span a space of dimension at least the size of that subset. -/
private theorem rado {ι κ : Type} [Nonempty κ] [DecidableEq ι] (n : ℕ) :
    ∀ {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      (f : ι → κ → W) (s : Finset ι), s.card = n →
      (∀ t ⊆ s, t.card ≤ finrank ℂ (choiceSpan f t)) →
      ∃ c : ι → κ, LinearIndepOn ℂ (fun i ↦ f i (c i)) (s : Set ι) := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ _ _ f s hs hr
    by_cases hempty : s = ∅
    · subst s
      exact ⟨fun _ ↦ Classical.choice ‹Nonempty κ›, by simp⟩
    have split (t : Finset ι) (ht : t ⊆ s) (ht0 : t.Nonempty) (P : Submodule ℂ W)
        (a : ι → κ) (ha : LinearIndepOn ℂ (fun i ↦ f i (a i)) (t : Set ι))
        (hmem : ∀ i ∈ t, f i (a i) ∈ P)
        (hq : ∀ u ⊆ s \ t, u.card ≤ finrank ℂ ((choiceSpan f u).map P.mkQ)) :
        ∃ c : ι → κ, LinearIndepOn ℂ (fun i ↦ f i (c i)) (s : Set ι) := by
      have hlt : (s \ t).card < n := by
        rw [← hs, Finset.card_sdiff_of_subset ht]
        have := Finset.card_pos.mpr ht0
        have := Finset.card_le_card ht
        omega
      obtain ⟨b, hb⟩ := ih (s \ t).card hlt (fun i j ↦ P.mkQ (f i j)) (s \ t) rfl
        (fun u hu ↦ by rw [choiceSpan_map]; exact hq u hu)
      let c : ι → κ := fun i ↦ if i ∈ t then a i else b i
      have hca : LinearIndepOn ℂ (fun i ↦ f i (c i)) (t : Set ι) :=
        ha.congr (by intro i hi; simp [c, show i ∈ t from hi])
      have hcb : LinearIndepOn ℂ (P.mkQ ∘ fun i ↦ f i (c i)) (↑(s \ t) : Set ι) :=
        hb.congr (by intro i hi; simp [c, (Finset.mem_sdiff.mp hi).2])
      have htP : span ℂ ((fun i ↦ f i (c i)) '' (t : Set ι)) ≤ P := by
        rintro x hx
        refine (span_le.mpr ?_) hx
        rintro _ ⟨i, hi, rfl⟩
        simpa [c, show i ∈ t from hi] using hmem i hi
      have hd : Disjoint (span ℂ ((fun i ↦ f i (c i)) '' (↑(s \ t) : Set ι))) P := by
        rw [Set.image_eq_range, ← Submodule.ker_mkQ P]
        exact Submodule.range_ker_disjoint (f := P.mkQ) hcb
      refine ⟨c, ?_⟩
      have hu := hca.union hcb.of_comp (hd.symm.mono_left htP)
      simpa only [← Finset.coe_union, Finset.union_sdiff_of_subset ht] using hu
    -- A subset attaining equality uses its entire span, so the remaining choices lie in a quotient.
    by_cases hex : ∃ t : Finset ι, t ⊂ s ∧ t.Nonempty ∧ finrank ℂ (choiceSpan f t) = t.card
    · obtain ⟨t, hts, ht0, heq⟩ := hex
      have ht : t ⊆ s := Finset.ssubset_iff_subset_ne.mp hts |>.1
      have hn : t.card < n := hs ▸ Finset.card_lt_card hts
      obtain ⟨a, ha⟩ := ih t.card hn f t rfl (fun u hu ↦ hr u (hu.trans ht))
      refine split t ht ht0 (choiceSpan f t) a ha
        (fun i hi ↦ subset_span ⟨i, hi, a i, rfl⟩) ?_
      intro u hu
      have hdis : Disjoint t u := Finset.disjoint_left.mpr
        fun i hiT hiU ↦ (Finset.mem_sdiff.mp (hu hiU)).2 hiT
      have hh := hr (t ∪ u) (Finset.union_subset ht (hu.trans Finset.sdiff_subset))
      rwa [Finset.card_union_of_disjoint hdis, choiceSpan_union, quotient_rank,
        heq, Nat.add_le_add_iff_left] at hh
    · -- When every proper nonempty subset has slack, quotienting by one chosen line suffices.
      obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      have hti : ({i} : Finset ι) ⊆ s := Finset.singleton_subset_iff.mpr hi
      obtain ⟨j, hj⟩ : ∃ j, f i j ≠ 0 := by
        by_contra! h
        have hz : choiceSpan f {i} = ⊥ := by
          apply le_antisymm _ bot_le
          apply span_le.mpr
          rintro _ ⟨k, hk, j, rfl⟩
          simpa [Finset.mem_singleton.mp hk] using h j
        have hh := hr {i} hti
        simp [hz] at hh
      let P := ℂ ∙ f i j
      refine split {i} hti (Finset.singleton_nonempty i) P (fun _ ↦ j)
        (by simpa using ((linearIndepOn_singleton_iff ℂ).mpr hj :
          LinearIndepOn ℂ (fun k ↦ f k j) {i})) ?_ ?_
      · intro k hk
        rw [Finset.mem_singleton.mp hk]
        exact subset_span (Set.mem_singleton _)
      · intro u hu
        by_cases hu0 : u = ∅
        · simp [hu0]
        have hus : u ⊆ s := hu.trans Finset.sdiff_subset
        have hne : u ≠ s := by
          intro e
          exact (Finset.mem_sdiff.mp (hu (e ▸ hi))).2 (Finset.mem_singleton_self i)
        have hlt : u.card < finrank ℂ (choiceSpan f u) := by
          refine lt_of_le_of_ne (hr u hus) (fun e ↦ ?_)
          exact hex ⟨u, Finset.ssubset_iff_subset_ne.mpr ⟨hus, hne⟩,
            Finset.nonempty_iff_ne_empty.mpr hu0, e.symm⟩
        have hb := Submodule.finrank_mono (le_sup_right : choiceSpan f u ≤ P ⊔ choiceSpan f u)
        rw [quotient_rank, finrank_span_singleton hj] at hb
        omega

end OrbitPartition
namespace OrbitPartition

private theorem orbit_span {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) [ρ.IsIrreducible] (v : V) (hv : v ≠ 0) :
    span ℂ (Set.range fun g ↦ ρ g v) = ⊤ := by
  let S : Subrepresentation ρ :=
    { toSubmodule := span ℂ (Set.range fun g ↦ ρ g v)
      apply_mem_toSubmodule := by
        intro g x hx
        refine (show span ℂ (Set.range fun h ↦ ρ h v) ≤
          (span ℂ (Set.range fun h ↦ ρ h v)).comap (ρ g) from span_le.mpr ?_) hx
        rintro _ ⟨h, rfl⟩
        exact subset_span ⟨g * h, by simp [map_mul, Module.End.mul_apply]⟩ }
  have hvS : v ∈ S.toSubmodule := subset_span ⟨1, by simp⟩
  have hS : S = ⊤ := (eq_bot_or_eq_top S).resolve_left (by
    intro e
    rw [e] at hvS
    exact hv hvS)
  exact congrArg Subrepresentation.toSubmodule hS

/-- Double-counting the intersections of a subset with all translates of a
basis bounds its cardinality in terms of its rank. -/
private theorem orbit_density {G V : Type} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) [ρ.IsIrreducible] (v : V) (hv : v ≠ 0)
    (s : Finset G) :
    s.card * finrank ℂ V ≤ Fintype.card G *
      finrank ℂ (span ℂ ((fun g ↦ ρ g v) '' (s : Set G))) := by
  classical
  let w : G → V := fun g ↦ ρ g v
  obtain ⟨B, -, -, hBs, hBi⟩ := exists_linearIndepOn_extension
    (v := w) (s := ∅) (t := Set.univ) (by simp : LinearIndepOn ℂ w ∅) (Set.empty_subset _)
  let b := B.toFinite.toFinset
  have hbB : (b : Set G) = B := Set.Finite.coe_toFinset _
  have hb : b.card = finrank ℂ V := by
    have hspan : span ℂ (w '' B) = ⊤ := by
      apply top_unique
      rw [← orbit_span ρ v hv, ← Set.image_univ]
      exact span_le.mpr hBs
    have h := finrank_span_eq_card hBi
    rw [← Set.image_eq_range, hspan, finrank_top, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq, ← hbB, Set.ncard_coe_finset] at h
    exact h.symm
  let R := finrank ℂ (span ℂ (w '' (s : Set G)))
  have hbound (g : G) : (b.filter fun h ↦ g * h ∈ s).card ≤ R := by
    let u := b.filter fun h ↦ g * h ∈ s
    have hsub : (u : Set G) ⊆ B := by rw [← hbB]; exact Finset.filter_subset _ _
    have hi : Function.Injective (ρ g) := by
      apply Function.HasLeftInverse.injective
      refine ⟨ρ g⁻¹, fun x ↦ ?_⟩
      change (ρ g⁻¹ * ρ g) x = x
      rw [← map_mul, inv_mul_cancel, map_one]
      rfl
    have hind : LinearIndependent ℂ (fun h : (u : Set G) ↦ w (g * h.1)) := by
      have hm := (hBi.mono hsub).map' (ρ g) (LinearMap.ker_eq_bot.mpr hi)
      simpa only [Function.comp_def, w, map_mul, Module.End.mul_apply] using hm
    have hrank := finrank_span_eq_card hind
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset] at hrank
    change u.card ≤ R
    rw [← hrank]
    exact Submodule.finrank_mono (span_mono (by
      rintro _ ⟨h, rfl⟩
      exact ⟨g * h.1, (Finset.mem_filter.mp h.2).2, rfl⟩))
  have hcount : ∑ g : G, (b.filter fun h ↦ g * h ∈ s).card = b.card * s.card := by
    have hb' (g : G) : (b.filter fun h ↦ g * h ∈ s).card =
        ∑ h ∈ b, if g * h ∈ s then 1 else 0 := (Finset.sum_boole _ _).symm
    simp_rw [hb']
    rw [Finset.sum_comm]
    have he (h : G) : (∑ g : G, if g * h ∈ s then 1 else 0) = s.card := by
      rw [show (∑ g : G, if g * h ∈ s then 1 else 0) =
        ∑ x : G, if x ∈ s then 1 else 0 from
          Equiv.sum_comp (Equiv.mulRight h) (fun x : G ↦ if x ∈ s then 1 else 0)]
      simp
    simp [he]
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset G)) (fun g _ ↦ hbound g)
  rw [hcount, Finset.sum_const, Finset.card_univ, smul_eq_mul, hb, mul_comm (finrank ℂ V)] at h
  exact h

/-- The choices in distinct coordinates span independent copies of the original span. -/
private theorem coordinate_rank {ι κ V : Type} [Fintype κ] [DecidableEq κ]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (w : ι → V) (s : Finset ι) :
    Fintype.card κ * finrank ℂ (span ℂ (w '' (s : Set ι))) ≤
      finrank ℂ (choiceSpan (fun i (j : κ) ↦ Pi.single j (w i)) s) := by
  let S := span ℂ (w '' (s : Set ι))
  let T := choiceSpan (fun i (j : κ) ↦ Pi.single j (w i)) s
  have hs (j : κ) : S ≤ T.comap (LinearMap.single ℂ (fun _ : κ ↦ V) j) := by
    apply span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    exact subset_span ⟨i, hi, j, rfl⟩
  let L : (κ → S) →ₗ[ℂ] (κ → V) :=
    LinearMap.pi fun j ↦ S.subtype.comp (LinearMap.proj j)
  let L' := L.codRestrict T (fun x ↦ by
    change (fun j ↦ (x j : V)) ∈ T
    have he : (∑ j : κ, LinearMap.single ℂ (fun _ : κ ↦ V) j (x j : V)) =
        (fun j ↦ (x j : V)) := by
      exact LinearMap.sum_single_apply (fun _ : κ ↦ V) (fun j ↦ (x j : V))
    rw [← he]
    exact T.sum_mem fun j _ ↦ hs j (x j).2)
  have hL : Function.Injective L' := by
    intro x y h
    funext j
    apply Subtype.ext
    exact congrFun (congrArg Subtype.val h) j
  have h := LinearMap.finrank_le_finrank_of_injective hL
  simpa [Module.finrank_pi_fintype, S, T] using h

end OrbitPartition

open OrbitPartition in
theorem OMA.solution : type_of% @OMA.S_mo_253135.main := by
  classical
  intro G V _ _ _ _ _ ρ _ v hv
  let : Nontrivial V := ⟨⟨v, 0, hv⟩⟩
  let d := finrank ℂ V
  let k := Fintype.card G / d
  let w : G → V := fun g ↦ ρ g v
  have hd : 0 < d := Module.finrank_pos
  have hk : k * d = Fintype.card G := Nat.div_mul_cancel (degree_dvd ρ)
  have hkpos : 0 < k := by
    apply Nat.pos_of_ne_zero
    intro h
    exact Fintype.card_ne_zero (α := G) (by simpa [h] using hk.symm)
  let : Nonempty (Fin k) := ⟨⟨0, hkpos⟩⟩
  let f : G → Fin k → Fin k → V := fun g j ↦ Pi.single j (w g)
  have hr (s : Finset G) : s.card ≤ finrank ℂ (choiceSpan f s) := by
    have h := orbit_density ρ v hv s
    rw [← hk, mul_assoc, mul_comm d, ← mul_assoc] at h
    have h' := Nat.le_of_mul_le_mul_right h hd
    exact h'.trans (by simpa [f] using (coordinate_rank (κ := Fin k) w s))
  obtain ⟨c, hc⟩ := rado (Fintype.card G) f Finset.univ Finset.card_univ (fun s _ ↦ hr s)
  have hc' : LinearIndependent ℂ (fun g ↦ f g (c g)) := by
    simpa only [Finset.coe_univ, linearIndepOn_univ_iff] using hc
  refine ⟨c, ?_⟩
  have hi (j : Fin k) : LinearIndepOn ℂ w {g | c g = j} := by
    let I := {g | c g = j}
    have h := hc'.comp (Subtype.val : I → G) Subtype.val_injective
    have hf : (fun g : I ↦ f g.1 (c g.1)) =
        (LinearMap.single ℂ (fun _ : Fin k ↦ V) j : V →ₗ[ℂ] _) ∘ (w ∘ Subtype.val) := by
      funext g
      change (Pi.single (c g.1) (w g.1) : Fin k → V) =
        (Pi.single j (w g.1) : Fin k → V)
      rw [show c g.1 = j from g.2]
    change LinearIndependent ℂ (fun g : I ↦ f g.1 (c g.1)) at h
    rw [hf] at h
    exact h.of_comp
  -- Every fiber has size at most the dimension, and their sizes sum to the group order.
  let u (j : Fin k) := Finset.univ.filter fun g ↦ c g = j
  have hu (j : Fin k) : (u j : Set G) = {g | c g = j} := by ext; simp [u]
  have hdim (j : Fin k) : finrank ℂ (span ℂ (w '' {g | c g = j})) = (u j).card := by
    have h := finrank_span_eq_card (hi j)
    rw [← Set.image_eq_range, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at h
    calc
      _ = ({g | c g = j} : Set G).ncard := h
      _ = (u j).card := by rw [← hu j, Set.ncard_coe_finset]
  have hle (j : Fin k) : (u j).card ≤ d := by
    rw [← hdim]
    exact Submodule.finrank_le _
  have hsum : ∑ j : Fin k, (u j).card = ∑ _j : Fin k, d := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hk]
    simp [u, Finset.sum_card_fiberwise_eq_card_filter]
  intro j
  refine ⟨hi j, Submodule.eq_top_of_finrank_eq ?_⟩
  rw [hdim]
  exact (Finset.sum_eq_sum_iff_of_le (fun j _ ↦ hle j)).mp hsum j (Finset.mem_univ _)
