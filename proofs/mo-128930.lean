import OMAStatements.S_mo_128930

open scoped commutatorElement Pointwise

lemma Group.FG.of_injective_comm {A P : Type*} [CommGroup A] [CommGroup P] [Group.FG P]
    (f : A →* P) (hf : Function.Injective f) : Group.FG A := by
  have hP : Module.Finite ℤ (Additive P) :=
    Module.Finite.iff_addGroup_fg.mpr (GroupFG.iff_add_fg.mp inferInstance)
  haveI : IsNoetherian ℤ (Additive P) := isNoetherian_of_isNoetherianRing_of_finite ℤ _
  let f' : Additive A →+ Additive P := MonoidHom.toAdditive f
  have hf' : Function.Injective f' := hf
  have hA : Module.Finite ℤ (Additive A) :=
    Module.Finite.of_injective f'.toIntLinearMap hf'
  exact GroupFG.iff_add_fg.mpr (Module.Finite.iff_addGroup_fg.mp hA)

lemma quotient_fg {A : Type*} [CommGroup A] {B : Subgroup A} {a : A}
    (h : Subgroup.zpowers a ⊔ B = ⊤) : Group.FG (A ⧸ B) := by
  refine ⟨{(QuotientGroup.mk' B a : A ⧸ B)}, ?_⟩
  simp only [Finset.coe_singleton]
  rw [eq_top_iff]
  intro x _
  induction x using QuotientGroup.induction_on with
  | H x =>
    have hx : x ∈ Subgroup.zpowers a ⊔ B := by rw [h]; trivial
    obtain ⟨y, hy, z, hz, hyz⟩ := Subgroup.mem_sup.mp hx
    have hy' : y ∈ Subgroup.closure {a} := by
      rwa [Subgroup.zpowers_eq_closure] at hy
    have hmem : (QuotientGroup.mk' B y : A ⧸ B) ∈ Subgroup.closure {QuotientGroup.mk' B a} := by
      refine Subgroup.closure_induction (p := fun y _ => (QuotientGroup.mk' B y : A ⧸ B) ∈ Subgroup.closure {QuotientGroup.mk' B a}) ?_ ?_ ?_ ?_ hy'
      · intro y hy
        apply Subgroup.subset_closure
        simp only [Set.mem_singleton_iff] at hy ⊢
        exact congrArg (QuotientGroup.mk' B) hy
      · simp
      · intro y z hy hz hyz hzz
        rw [map_mul]
        exact Subgroup.mul_mem _ hyz hzz
      · intro y hy hyy
        rw [map_inv]
        exact Subgroup.inv_mem _ hyy
    have hmk : (x : A ⧸ B) = QuotientGroup.mk' B y := by
      rw [← hyz]
      change ((y * z : A) : A ⧸ B) = QuotientGroup.mk' B y
      rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff z).mpr hz, mul_one]
      rfl
    rw [hmk]
    exact hmem

lemma not_sup_zpowers_pow_top_of_infinite_quotient
    {A : Type*} [CommGroup A] {B : Subgroup A} {a : A} {k : ℕ}
    (hinf : Infinite (A ⧸ B)) (hk : 1 < k) :
    Subgroup.zpowers (a ^ k) ⊔ B ≠ ⊤ := by
  intro H
  let q : A ⧸ B := QuotientGroup.mk' B a
  have hqk_top : Subgroup.zpowers (q ^ k) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    induction x using QuotientGroup.induction_on with
    | H x =>
      have hx : x ∈ Subgroup.zpowers (a ^ k) ⊔ B := by rw [H]; trivial
      obtain ⟨y, hy, z, hz, hyz⟩ := Subgroup.mem_sup.mp hx
      obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
      refine Subgroup.mem_zpowers_iff.mpr ⟨m, ?_⟩
      have hmk : (x : A ⧸ B) = QuotientGroup.mk' B ((a ^ k) ^ m) := by
        rw [← hyz]
        simp [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff z).mpr hz]
      rw [hmk]
      simp [q, map_zpow, QuotientGroup.mk'_apply]
  have hq_mem : q ∈ Subgroup.zpowers (q ^ k) := by
    rw [hqk_top]; trivial
  obtain ⟨m', hm'⟩ := Subgroup.mem_zpowers_iff.mp hq_mem
  have hqeq : q = q ^ ((k : ℤ) * m') := by
    calc q = (q ^ k) ^ m' := hm'.symm
         _ = q ^ ((k : ℤ) * m') := by rw [← zpow_natCast, ← zpow_mul]
  have hqpow : q ^ ((k : ℤ) * m' - 1) = 1 := by
    rw [zpow_sub, zpow_one, ← hqeq, mul_inv_cancel]
  by_cases hz : (k : ℤ) * m' - 1 = 0
  · have : (k : ℤ) * m' = 1 := sub_eq_zero.mp hz
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp this with h | h
    · have : (k : ℤ) = 1 := h.1
      omega
    · have : (k : ℤ) = -1 := h.1
      omega
  · have hqfin : IsOfFinOrder q := isOfFinOrder_iff_zpow_eq_one.mpr ⟨_, hz, hqpow⟩
    have hqkfin : IsOfFinOrder (q ^ k) := hqfin.pow
    haveI : Finite (Subgroup.zpowers (q ^ k)) := Set.finite_coe_iff.mpr (finite_zpowers.mpr hqkfin)
    have : Finite (A ⧸ B) := Finite.of_surjective (fun x : Subgroup.zpowers (q ^ k) => (x : A ⧸ B)) (by
      intro y
      have hy : y ∈ Subgroup.zpowers (q ^ k) := by rw [hqk_top]; trivial
      exact ⟨⟨y, hy⟩, rfl⟩)
    exact hinf.false

lemma not_sup_zpowers_pow_top_of_finite_quotient
    {A : Type*} [CommGroup A] {B : Subgroup A} {a : A} {k : ℕ}
    (hfin : Finite (A ⧸ B)) (hproper : B ≠ ⊤) (hdvd : Nat.card (A ⧸ B) ∣ k) :
    Subgroup.zpowers (a ^ k) ⊔ B ≠ ⊤ := by
  intro H
  have hq : (QuotientGroup.mk' B (a ^ k) : A ⧸ B) = 1 := by
    rw [map_pow]
    obtain ⟨c, hc⟩ := hdvd
    rw [hc, pow_mul, pow_card_eq_one', one_pow]
  have hak : a ^ k ∈ B := (QuotientGroup.eq_one_iff _).mp (by simpa using hq)
  have hle : Subgroup.zpowers (a ^ k) ≤ B := Subgroup.zpowers_le.mpr hak
  have hsup : Subgroup.zpowers (a ^ k) ⊔ B = B := sup_eq_right.mpr hle
  exact hproper (by rw [← H, hsup])

lemma finite_of_finite_supplements {A : Type*} [CommGroup A]
    (S : Finset (Subgroup A)) (hproper : ∀ B ∈ S, B ≠ ⊤)
    (hcov : ∀ H : Subgroup A, H ≠ ⊥ → ∃ B ∈ S, H ⊔ B = ⊤) : Finite A := by
  classical
  let T : Finset (Subgroup A) := S.filter (fun B => ∃ a : A, a ≠ 1 ∧ Subgroup.zpowers a ⊔ B = ⊤)
  have hT : ∀ B : T, ∃ a : A, a ≠ 1 ∧ Subgroup.zpowers a ⊔ B.1 = ⊤ := by
    intro B
    exact (Finset.mem_filter.mp B.2).2
  choose g hg using hT
  have hInter : ⨅ B : T, B.1 = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    by_contra hne
    have hxz : Subgroup.zpowers x ≠ ⊥ := Subgroup.zpowers_ne_bot.mpr hne
    obtain ⟨B, hBS, hsup⟩ := hcov _ hxz
    have hBT : B ∈ T := Finset.mem_filter.mpr ⟨hBS, ⟨x, hne, hsup⟩⟩
    have hxB : x ∈ B := Subgroup.mem_iInf.mp hx ⟨B, hBT⟩
    have hle : Subgroup.zpowers x ≤ B := Subgroup.zpowers_le.mpr hxB
    have hsupB : Subgroup.zpowers x ⊔ B = B := sup_eq_right.mpr hle
    exact hproper B hBS (by rw [← hsup, hsupB])
  let P := ∀ B : T, A ⧸ B.1
  haveI : ∀ B : T, Group.FG (A ⧸ B.1) := fun B => quotient_fg (hg B).2
  haveI : Group.FG P := inferInstance
  let f : A →* P := MonoidHom.pi (fun B : T => QuotientGroup.mk' B.1)
  have hf : Function.Injective f := by
    intro x y hxy
    have hxy' : ∀ B : T, (QuotientGroup.mk' B.1 x : A ⧸ B.1) = QuotientGroup.mk' B.1 y :=
      fun B => congrFun hxy B
    have hmem : x⁻¹ * y ∈ ⨅ B : T, B.1 := by
      apply Subgroup.mem_iInf.mpr
      intro B
      exact QuotientGroup.eq.mp (hxy' B)
    rw [hInter] at hmem
    have : x⁻¹ * y = 1 := Subgroup.mem_bot.mp hmem
    exact inv_mul_eq_one.mp this
  have hFG : Group.FG A := Group.FG.of_injective_comm f hf
  by_contra hAinf
  haveI : Infinite A := not_finite_iff_infinite.mp hAinf
  have hnT : ¬ IsMulTorsion A := by
    intro ht
    exact hAinf (CommGroup.finite_of_fg_isMulTorsion A ht)
  obtain ⟨a, ha⟩ := (not_isMulTorsion_iff A).mp hnT
  let FinT : Finset (Subgroup A) := T.filter (fun B => Finite (A ⧸ B))
  let k : ℕ := 2 * ∏ B ∈ FinT, Nat.card (A ⧸ B)
  have hk1 : 1 < k := by
    have hpos : 0 < ∏ B ∈ FinT, Nat.card (A ⧸ B) := by
      apply Finset.prod_pos
      intro B hB
      haveI := (Finset.mem_filter.mp hB).2
      exact Nat.card_pos
    dsimp [k]
    omega
  have hak_ne : a ^ k ≠ 1 := by
    intro h
    exact ha (isOfFinOrder_iff_pow_eq_one.mpr ⟨k, by omega, h⟩)
  have hcyc : Subgroup.zpowers (a ^ k) ≠ ⊥ := Subgroup.zpowers_ne_bot.mpr hak_ne
  obtain ⟨B, hBS, hsup⟩ := hcov _ hcyc
  have hBT : B ∈ T := Finset.mem_filter.mpr ⟨hBS, ⟨a ^ k, hak_ne, hsup⟩⟩
  by_cases hfinB : Finite (A ⧸ B)
  · have hdvd : Nat.card (A ⧸ B) ∣ k := by
      have hmem : B ∈ FinT := Finset.mem_filter.mpr ⟨hBT, hfinB⟩
      have hd := Finset.dvd_prod_of_mem (fun B => Nat.card (A ⧸ B)) hmem
      exact dvd_trans hd (dvd_mul_left _ _)
    exact not_sup_zpowers_pow_top_of_finite_quotient hfinB (hproper B hBS) hdvd hsup
  · have hinfB : Infinite (A ⧸ B) := not_finite_iff_infinite.mp hfinB
    exact not_sup_zpowers_pow_top_of_infinite_quotient hinfB hk1 hsup

lemma centralizer_singleton_finiteIndex {G : Type*} [Group G] (hcomm : Finite (commutator G)) (f : G) :
    (Subgroup.centralizer {f}).FiniteIndex := by
  classical
  have hcommset : (commutator G : Set G).Finite := Set.finite_coe_iff.mpr hcomm
  have hprod : ((commutator G : Set G) * ({f} : Set G)).Finite := hcommset.mul (Set.finite_singleton f)
  have horbit : (MulAction.orbit (ConjAct G) f).Finite := by
    apply Set.Finite.subset hprod
    intro y hy
    obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp hy
    refine Set.mem_mul.mpr ⟨⁅ConjAct.ofConjAct g, f⁆, ?_, f, Set.mem_singleton f, ?_⟩
    · exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    · simp [ConjAct.smul_def, commutatorElement_def, mul_assoc]
  have hidx := MulAction.index_stabilizer (ConjAct G) f
  have hcidx : (Subgroup.centralizer {f}).index = (MulAction.stabilizer (ConjAct G) f).index := by
    rw [Subgroup.centralizer_eq_comap_stabilizer f]
    exact Subgroup.index_comap_of_surjective _ ConjAct.toConjAct.surjective
  have hpos : 0 < (MulAction.orbit (ConjAct G) f).ncard :=
    (Set.ncard_pos horbit).mpr ⟨f, MulAction.mem_orbit_self f⟩
  refine ⟨?_⟩
  rw [hcidx, hidx]
  exact hpos.ne'

lemma exists_maximal_commutative_subgroup {G : Type*} [Group G] :
    ∃ A : Subgroup G, IsMulCommutative A ∧ ∀ B : Subgroup G, IsMulCommutative B → A ≤ B → B ≤ A := by
  let s : Set (Subgroup G) := {A | IsMulCommutative A}
  have hbot : (⊥ : Subgroup G) ∈ s := by
    refine IsMulCommutative.of_setLike_mul_comm ?_
    intro a ha b hb
    rw [Subgroup.mem_bot.mp ha, Subgroup.mem_bot.mp hb]
  have hub : ∀ c ⊆ s, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ s, ∀ z ∈ c, z ≤ ub := by
    intro c hcs hc y hy
    refine ⟨sSup c, ?_, fun z hz => le_sSup hz⟩
    have hne : c.Nonempty := ⟨y, hy⟩
    have hdir : DirectedOn (· ≤ ·) c := hc.directedOn
    refine IsMulCommutative.of_setLike_mul_comm ?_
    intro a ha b hb
    obtain ⟨A, hA, haA⟩ := (Subgroup.mem_sSup_of_directedOn hne hdir).mp ha
    obtain ⟨B, hB, hbB⟩ := (Subgroup.mem_sSup_of_directedOn hne hdir).mp hb
    have hAcomm : IsMulCommutative A := hcs hA
    have hBcomm : IsMulCommutative B := hcs hB
    haveI := hAcomm
    haveI := hBcomm
    rcases hc.total hA hB with hAB | hBA
    · exact setLike_mul_comm (hAB haA) hbB
    · exact setLike_mul_comm haA (hBA hbB)
  obtain ⟨A, _, hmax⟩ := zorn_le_nonempty₀ s hub ⊥ hbot
  exact ⟨A, hmax.1, fun B hB hAB => hmax.2 hB hAB⟩

lemma exists_infinite_abelian_subgroup_of_finite_commutator
    {G : Type*} [Group G] [Infinite G] (hcomm : Finite (commutator G)) :
    ∃ H : Subgroup G, Infinite H ∧ IsMulCommutative H := by
  obtain ⟨A, hAcomm, hmax⟩ := exists_maximal_commutative_subgroup (G := G)
  have hcent : Subgroup.centralizer (A : Set G) = A := by
    apply le_antisymm ?_ ?_
    · intro x hx
      let B := Subgroup.closure ((A : Set G) ∪ {x})
      have hBcomm : IsMulCommutative B := by
        refine Subgroup.isMulCommutative_closure ?_
        intro a ha b hb
        simp only [Set.mem_union, Set.mem_singleton_iff] at ha hb
        rcases ha with haA | rfl
        · rcases hb with hbA | rfl
          · exact setLike_mul_comm haA hbA
          · exact Subgroup.mem_centralizer_iff.mp hx a haA
        · rcases hb with hbA | rfl
          · exact (Subgroup.mem_centralizer_iff.mp hx b hbA).symm
          · rfl
      have hAB : A ≤ B := fun a ha => Subgroup.subset_closure (Set.mem_union_left _ ha)
      have hBA : B ≤ A := hmax B hBcomm hAB
      exact hBA (Subgroup.subset_closure (Set.mem_union_right _ (Set.mem_singleton x)))
    · intro a ha
      refine Subgroup.mem_centralizer_iff.mpr ?_
      intro b hb
      exact (setLike_mul_comm ha hb).symm
  by_cases hAfin : Finite A
  · exfalso
    have hCidx : A.FiniteIndex := by
      rw [← hcent, Subgroup.centralizer_eq_iInf, ← iInf_subtype'']
      exact Subgroup.finiteIndex_iInf (fun f => centralizer_singleton_finiteIndex hcomm f)
    have hGfin : Finite G := Subgroup.finite_iff_finite_and_finiteIndex A |>.mpr ⟨hAfin, hCidx⟩
    exact not_finite_iff_infinite.mpr inferInstance hGfin
  · exact ⟨A, not_finite_iff_infinite.mp hAfin, hAcomm⟩

lemma exists_infinite_abelian_subgroup_of_solvable {G : Type*} [Group G] [Infinite G]
    (hsol : Group.IsSolvable G) : ∃ H : Subgroup G, Infinite H ∧ IsMulCommutative H := by
  classical
  obtain ⟨n, hn⟩ := hsol.solvable
  have hfin_exists : ∃ n, Finite (derivedSeries G n) := ⟨n, by rw [hn]; exact inferInstance⟩
  let m := Nat.find hfin_exists
  have hm : Finite (derivedSeries G m) := Nat.find_spec hfin_exists
  have hmpos : 0 < m := by
    by_contra h
    have hm0 : m = 0 := Nat.eq_zero_of_not_pos h
    have hfinTop : Finite (derivedSeries G 0) := hm0 ▸ hm
    rw [derivedSeries_zero] at hfinTop
    exact not_finite_iff_infinite.mpr inferInstance (Finite.of_equiv (↥(⊤ : Subgroup G)) Subgroup.topEquiv.toEquiv)
  let k := m - 1
  have hklt : k < m := Nat.sub_lt hmpos Nat.one_pos
  have hk : Infinite (derivedSeries G k) := by
    by_contra hfin
    exact Nat.find_min hfin_exists hklt (not_infinite_iff_finite.mp hfin)
  have hkm : k + 1 = m := Nat.sub_add_cancel hmpos
  have hkcomm : Finite (commutator ↥(derivedSeries G k)) := by
    have hfincomm : Finite ↥⁅derivedSeries G k, derivedSeries G k⁆ := by
      rw [← derivedSeries_succ, hkm]
      exact hm
    have hmap := Subgroup.map_subtype_commutator (derivedSeries G k)
    have hfinmap : Finite ((commutator ↥(derivedSeries G k)).map (derivedSeries G k).subtype) := by
      rw [hmap]
      exact hfincomm
    exact Finite.of_equiv _ (Subgroup.equivMapOfInjective _ _ (Subgroup.subtype_injective _)).symm.toEquiv
  haveI : Infinite (derivedSeries G k) := hk
  obtain ⟨H', hHinf, hHcomm⟩ := exists_infinite_abelian_subgroup_of_finite_commutator (G := derivedSeries G k) hkcomm
  refine ⟨H'.map (derivedSeries G k).subtype, ?_, ?_⟩
  · exact Infinite.of_injective (Subgroup.equivMapOfInjective H' _ (Subgroup.subtype_injective _)).toFun
      (Subgroup.equivMapOfInjective H' _ (Subgroup.subtype_injective _)).injective
  · refine IsMulCommutative.of_setLike_mul_comm ?_
    intro x hx y hy
    obtain ⟨x', hx', rfl⟩ := Subgroup.mem_map.mp hx
    obtain ⟨y', hy', rfl⟩ := Subgroup.mem_map.mp hy
    exact congrArg (derivedSeries G k).subtype (setLike_mul_comm hx' hy')

lemma inter_mul_mul_inter {G : Type*} [Group G] {A H L : Subgroup G} (hH : H ≤ A) :
    (A : Set G) ∩ ((H : Set G) * (L : Set G)) = (H : Set G) * ((A ⊓ L : Subgroup G) : Set G) := by
  ext x
  constructor
  · rintro ⟨hxA, hxHL⟩
    obtain ⟨h, hh, l, hl, rfl⟩ := Set.mem_mul.mp hxHL
    refine Set.mem_mul.mpr ⟨h, hh, l, ?_, rfl⟩
    exact Subgroup.mem_inf.mpr ⟨by simpa [mul_assoc] using A.mul_mem (A.inv_mem (hH hh)) hxA, hl⟩
  · rintro ⟨h, hh, l, hl, rfl⟩
    exact ⟨A.mul_mem (hH hh) (Subgroup.mem_inf.mp hl).1,
      Set.mem_mul.mpr ⟨h, hh, l, (Subgroup.mem_inf.mp hl).2, rfl⟩⟩

lemma false_of_comm_subgroup_of_finite_cover {X : Type*} [Group X] {A : Subgroup X}
    [Infinite A] [IsMulCommutative A]
    (S : Finset (Subgroup X)) (hproper : ∀ L ∈ S, L ≠ ⊤)
    (hcov : ∀ H : Subgroup X, H ≠ ⊥ → H ≤ A → ∃ L ∈ S, (H : Set X) * (L : Set X) = Set.univ) :
    False := by
  classical
  letI : CommGroup A := { (inferInstance : Group A) with mul_comm := mul_comm' }
  let T : Finset (Subgroup A) := (S.image (fun L => L.comap A.subtype)).filter (· ≠ ⊤)
  have hproperT : ∀ B ∈ T, B ≠ ⊤ := fun B hB => (Finset.mem_filter.mp hB).2
  have hcovT : ∀ H' : Subgroup A, H' ≠ ⊥ → ∃ B ∈ T, H' ⊔ B = ⊤ := by
    intro H' hH'
    let H := H'.map A.subtype
    have hHne : H ≠ ⊥ := by
      intro h
      exact hH' ((Subgroup.map_eq_bot_iff_of_injective H' (Subgroup.subtype_injective A)).mp h)
    have hHA : H ≤ A := Subgroup.map_subtype_le H'
    obtain ⟨L, hLS, hsup⟩ := hcov H hHne hHA
    let B := L.comap A.subtype
    have hBproper : B ≠ ⊤ := by
      intro hBtop
      have hAL : A ≤ L := by
        intro a ha
        have : (⟨a, ha⟩ : A) ∈ B := by rw [hBtop]; trivial
        exact this
      have hHL : (H : Set X) * (L : Set X) = (L : Set X) := by
        ext x
        constructor
        · rintro ⟨h, hh, l, hl, rfl⟩
          exact L.mul_mem (hAL (hHA hh)) hl
        · intro hx
          exact ⟨1, H.one_mem, x, hx, one_mul x⟩
      have hLuniv : (L : Set X) = Set.univ := by rw [← hHL, hsup]
      exact hproper L hLS (Subgroup.coe_eq_univ.mp hLuniv)
    have hBT : B ∈ T := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_image.mpr ⟨L, hLS, rfl⟩, hBproper⟩
    refine ⟨B, hBT, ?_⟩
    rw [eq_top_iff]
    intro x _
    have hxA : (x : X) ∈ A := x.2
    have hxHL : (x : X) ∈ (H : Set X) * (L : Set X) := by rw [hsup]; trivial
    have hxinter : (x : X) ∈ (A : Set X) ∩ ((H : Set X) * (L : Set X)) := ⟨hxA, hxHL⟩
    rw [inter_mul_mul_inter hHA] at hxinter
    obtain ⟨h, hh, l, hl, hhl⟩ := Set.mem_mul.mp hxinter
    obtain ⟨h0, hh0, h0eq⟩ := Subgroup.mem_map.mp hh
    have hlA : l ∈ A := (Subgroup.mem_inf.mp hl).1
    have hlL : l ∈ L := (Subgroup.mem_inf.mp hl).2
    let l0 : A := ⟨l, hlA⟩
    have hprod : x ∈ (H' : Set A) * (B : Set A) := by
      refine Set.mem_mul.mpr ⟨h0, hh0, l0, hlL, ?_⟩
      exact Subtype.ext (by simpa [← h0eq] using hhl)
    -- product implies join in abelian A
    have hjoin : (H' : Set A) * (B : Set A) = ((H' ⊔ B : Subgroup A) : Set A) := by
      rw [Subgroup.mul_normal]
    rw [hjoin] at hprod
    exact hprod
  have hfin := finite_of_finite_supplements T hproperT hcovT
  exact not_finite_iff_infinite.mpr inferInstance hfin

lemma finite_of_solvable_of_finite_supplement_cover {X : Type*} [Group X]
    (hsol : Group.IsSolvable X)
    (S : Finset (Subgroup X)) (hproper : ∀ L ∈ S, L ≠ ⊤)
    (hcov : ∀ H : Subgroup X, H ≠ ⊥ → ∃ L ∈ S, (H : Set X) * (L : Set X) = Set.univ) :
    Finite X := by
  by_contra hX
  haveI : Infinite X := not_finite_iff_infinite.mp hX
  obtain ⟨A, hAinf, hAcomm⟩ := exists_infinite_abelian_subgroup_of_solvable hsol
  haveI : Infinite A := hAinf
  haveI := hAcomm
  exact false_of_comm_subgroup_of_finite_cover (A := A) S hproper (fun H hH _ => hcov H hH)

lemma product_subgroupOf_comap_eq_univ {G : Type*} [Group G] {A H L : Subgroup G} (hH : H ≤ A)
    (h : (H : Set G) * (L : Set G) = Set.univ) :
    ((H.subgroupOf A) : Set A) * ((L.comap A.subtype) : Set A) = Set.univ := by
  ext x
  constructor
  · intro _
    trivial
  · intro _
    have hxA : (x : G) ∈ A := x.2
    have hxHL : (x : G) ∈ (H : Set G) * (L : Set G) := by rw [h]; trivial
    have hxinter : (x : G) ∈ (A : Set G) ∩ ((H : Set G) * (L : Set G)) := ⟨hxA, hxHL⟩
    rw [inter_mul_mul_inter hH] at hxinter
    obtain ⟨h0, hh0, l, hl, hhl⟩ := Set.mem_mul.mp hxinter
    let h' : A := ⟨h0, hH hh0⟩
    have hh' : h' ∈ H.subgroupOf A := hh0
    let l' : A := ⟨l, (Subgroup.mem_inf.mp hl).1⟩
    have hl' : l' ∈ L.comap A.subtype := (Subgroup.mem_inf.mp hl).2
    exact Set.mem_mul.mpr ⟨h', hh', l', hl', Subtype.ext hhl⟩

lemma finite_M_of_claim_hyps {G : Type*} [Group G]
    (hsol : Group.IsSolvable G)
    (hS : ∀ H : Subgroup G, H ≠ ⊥ → ∃ K : Subgroup G, OMA.S_mo_128930.IsSupplement H K)
    (M : Subgroup G) (hF : Set.Finite {K : Subgroup G | OMA.S_mo_128930.IsSupplement M K}) :
    Finite M := by
  classical
  let Fset : Finset (Subgroup G) := hF.toFinset
  have hFmem : ∀ K, K ∈ Fset ↔ OMA.S_mo_128930.IsSupplement M K := fun K => hF.mem_toFinset
  let S : Finset (Subgroup M) := Fset.image (fun K => K.comap M.subtype)
  have hproper : ∀ L ∈ S, L ≠ ⊤ := by
    intro L hL
    obtain ⟨K, hKF, rfl⟩ := Finset.mem_image.mp hL
    have hKsup := (hFmem K).mp hKF
    intro htop
    have hMK : M ≤ K := by
      intro m hm
      have : (⟨m, hm⟩ : M) ∈ K.comap M.subtype := by rw [htop]; trivial
      exact this
    have hprod : (M : Set G) * (K : Set G) = (K : Set G) := by
      ext x
      constructor
      · rintro ⟨m, hm, k, hk, rfl⟩
        exact K.mul_mem (hMK hm) hk
      · intro hx
        exact ⟨1, M.one_mem, x, hx, one_mul x⟩
    have hKuniv : (K : Set G) = Set.univ := by rw [← hprod, hKsup.2]
    exact hKsup.1 (Subgroup.coe_eq_univ.mp hKuniv)
  have hcov : ∀ H' : Subgroup M, H' ≠ ⊥ → ∃ L ∈ S, (H' : Set M) * (L : Set M) = Set.univ := by
    intro H' hH'
    let H := H'.map M.subtype
    have hHne : H ≠ ⊥ := by
      intro h
      exact hH' ((Subgroup.map_eq_bot_iff_of_injective H' (Subgroup.subtype_injective M)).mp h)
    have hHM : H ≤ M := Subgroup.map_subtype_le H'
    obtain ⟨K, hKsup⟩ := hS H hHne
    have hKsupM : OMA.S_mo_128930.IsSupplement M K := by
      refine ⟨hKsup.1, ?_⟩
      apply Set.eq_univ_of_forall
      intro x
      have hx : x ∈ (H : Set G) * (K : Set G) := by rw [hKsup.2]; trivial
      obtain ⟨h, hh, k, hk, rfl⟩ := Set.mem_mul.mp hx
      exact Set.mem_mul.mpr ⟨h, hHM hh, k, hk, rfl⟩
    have hKF : K ∈ Fset := (hFmem K).mpr hKsupM
    let L := K.comap M.subtype
    have hLS : L ∈ S := Finset.mem_image.mpr ⟨K, hKF, rfl⟩
    refine ⟨L, hLS, ?_⟩
    have hprod := product_subgroupOf_comap_eq_univ hHM hKsup.2
    have hsub : H.subgroupOf M = H' := by
      exact Subgroup.comap_map_eq_self_of_injective (Subgroup.subtype_injective M) H'
    rwa [hsub] at hprod
  exact finite_of_solvable_of_finite_supplement_cover inferInstance S hproper hcov

lemma finiteIndex_of_mul_eq_univ_of_finite_left {G : Type*} [Group G] {M K : Subgroup G}
    (hM : Finite M) (h : (M : Set G) * (K : Set G) = Set.univ) : K.FiniteIndex := by
  apply Subgroup.finiteIndex_iff_finite_quotient.mpr
  apply Finite.of_surjective (fun m : M => (m : G ⧸ K))
  intro x
  induction x using QuotientGroup.induction_on with
  | H g =>
    have hg : g ∈ (M : Set G) * (K : Set G) := by rw [h]; trivial
    obtain ⟨m, hm, k, hk, rfl⟩ := Set.mem_mul.mp hg
    exact ⟨⟨m, hm⟩, QuotientGroup.eq.mpr (by simpa using hk)⟩

lemma eq_of_mul_eq_univ_of_disjoint {G : Type*} [Group G] {N A M : Subgroup G}
    (hAN : A ≤ N) (hdisj : N ⊓ M = ⊥) (hprod : (A : Set G) * (M : Set G) = Set.univ) :
    A = N := by
  have hN : (N : Set G) = (A : Set G) := by
    calc (N : Set G) = (N : Set G) ∩ Set.univ := by simp
         _ = (N : Set G) ∩ ((A : Set G) * (M : Set G)) := by rw [hprod]
         _ = (A : Set G) * ((N ⊓ M : Subgroup G) : Set G) := inter_mul_mul_inter hAN
         _ = (A : Set G) * (⊥ : Subgroup G) := by rw [hdisj]
         _ = (A : Set G) := by
              ext x
              simp [Set.mem_mul]
  exact Subgroup.ext (fun x => (Set.ext_iff.mp hN x).symm)

lemma finite_of_fg_comm_of_pow_range_bot_or_top {N : Type*} [CommGroup N] [Group.FG N]
    (h : ∀ n : ℕ, 1 < n → (powMonoidHom n (α := N)).range = ⊥ ∨ (powMonoidHom n (α := N)).range = ⊤) :
    Finite N := by
  by_cases hfin : Finite N
  · exact hfin
  exfalso
  haveI : Infinite N := not_finite_iff_infinite.mp hfin
  have h2bot : (powMonoidHom 2 (α := N)).range ≠ ⊥ := by
    intro hr
    apply hfin
    apply CommGroup.finite_of_fg_isMulTorsion N
    intro x
    have hx2 : x ^ 2 ∈ (powMonoidHom 2 (α := N)).range := ⟨x, rfl⟩
    rw [hr] at hx2
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by norm_num, Subgroup.mem_bot.mp hx2⟩
  have h2top : (powMonoidHom 2 (α := N)).range ≠ ⊤ := by
    intro hr
    obtain ⟨ι, j, hι, hj, p, hp, e, ⟨iso⟩⟩ := CommGroup.equiv_free_prod_prod_multiplicative_zmod N
    classical
    letI : Fintype ι := hι
    letI : Fintype j := hj
    have hjne : Nonempty j := by
      by_contra hje
      haveI : IsEmpty j := not_nonempty_iff.mp hje
      haveI : Finite (j → Multiplicative ℤ) := by
        haveI : Unique (j → Multiplicative ℤ) := Pi.uniqueOfIsEmpty _
        exact Finite.of_equiv Unit (Equiv.ofUnique _ _)
      haveI : ∀ i, Finite (Multiplicative (ZMod (p i ^ e i))) := fun i => by
        haveI : NeZero (p i ^ e i) := ⟨pow_ne_zero _ (hp i).ne_zero⟩
        exact inferInstance
      haveI : Finite ((i : ι) → Multiplicative (ZMod (p i ^ e i))) := Pi.finite
      haveI : Finite ((j → Multiplicative ℤ) × ((i : ι) → Multiplicative (ZMod (p i ^ e i)))) :=
        inferInstance
      exact hfin (Finite.of_equiv _ iso.toEquiv.symm)
    let j0 := hjne.some
    let x : (j → Multiplicative ℤ) × ((i : ι) → Multiplicative (ZMod (p i ^ e i))) :=
      (Pi.mulSingle j0 (Multiplicative.ofAdd 1), 1)
    have hsq : ∀ x : (j → Multiplicative ℤ) × ((i : ι) → Multiplicative (ZMod (p i ^ e i))),
        ∃ y, y ^ 2 = x := by
      intro x
      have hxrange : iso.symm x ∈ (powMonoidHom 2 (α := N)).range := by rw [hr]; trivial
      obtain ⟨y, hy⟩ := hxrange
      refine ⟨iso y, ?_⟩
      have hy' : y ^ 2 = iso.symm x := hy
      calc (iso y) ^ 2 = iso (y ^ 2) := (map_pow iso y 2).symm
           _ = iso (iso.symm x) := by rw [hy']
           _ = x := iso.apply_symm_apply x
    obtain ⟨y, hy⟩ := hsq x
    have hcomp := congrArg (fun z : (j → Multiplicative ℤ) × ((i : ι) → Multiplicative (ZMod (p i ^ e i))) =>
      Multiplicative.toAdd (z.1 j0)) hy
    simp [x, Pi.mulSingle_eq_same, Int.toAdd_pow] at hcomp
    omega
  rcases h 2 (by norm_num) with hbot | htop
  · exact h2bot hbot
  · exact h2top htop

lemma finite_of_bot_coatom {G : Type*} [Group G]
    (hsol : Group.IsSolvable G) (hM : IsCoatom (⊥ : Subgroup G)) : Finite G := by
  by_cases hs : Subsingleton G
  · haveI := hs
    exact Finite.of_subsingleton
  · haveI : Nontrivial G := not_subsingleton_iff_nontrivial.mp hs
    haveI : IsSimpleGroup G := by
      refine isSimpleGroup_iff G |>.mpr ⟨inferInstance, fun H _ => ?_⟩
      by_cases hH : H = ⊤
      · exact Or.inr hH
      · exact Or.inl ((hM.le_iff_eq hH).mp bot_le)
    have hcomm := (IsSimpleGroup.comm_iff_isSolvable).mpr hsol
    letI : CommGroup G := { (inferInstance : Group G) with mul_comm := hcomm }
    exact IsSimpleGroup.finite

lemma exists_finiteIndex_normal_subgroup_disjoint {G : Type*} [Group G]
    (hS : ∀ H : Subgroup G, H ≠ ⊥ → ∃ K : Subgroup G, OMA.S_mo_128930.IsSupplement H K)
    (M : Subgroup G) (hMfin : Finite M) (_hMne : M ≠ ⊥)
    (hF : Set.Finite {K : Subgroup G | OMA.S_mo_128930.IsSupplement M K}) :
    ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧ N ⊓ M = ⊥ := by
  classical
  let Fset : Finset (Subgroup G) := hF.toFinset
  have hFmem : ∀ K, K ∈ Fset ↔ OMA.S_mo_128930.IsSupplement M K := fun K => hF.mem_toFinset
  let K0 := ⨅ K ∈ Fset, K
  haveI hK0idx : K0.FiniteIndex := by
    exact Subgroup.finiteIndex_iInf' _ (fun K hK =>
      finiteIndex_of_mul_eq_univ_of_finite_left hMfin ((hFmem K).mp hK).2)
  have hdisj0 : K0 ⊓ M = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    intro x hx
    by_contra hxne
    have hxM : x ∈ M := (Subgroup.mem_inf.mp hx).2
    have hxK0 : x ∈ K0 := (Subgroup.mem_inf.mp hx).1
    let H := Subgroup.zpowers x
    have hHne : H ≠ ⊥ := Subgroup.zpowers_ne_bot.mpr hxne
    obtain ⟨K, hKsup⟩ := hS H hHne
    have hHM : H ≤ M := Subgroup.zpowers_le.mpr hxM
    have hMK : OMA.S_mo_128930.IsSupplement M K := by
      refine ⟨hKsup.1, ?_⟩
      apply Set.eq_univ_of_forall
      intro y
      have hy : y ∈ (H : Set G) * (K : Set G) := by rw [hKsup.2]; trivial
      obtain ⟨h, hh, k, hk, rfl⟩ := Set.mem_mul.mp hy
      exact Set.mem_mul.mpr ⟨h, hHM hh, k, hk, rfl⟩
    have hKF : K ∈ Fset := (hFmem K).mpr hMK
    have hK0leK : K0 ≤ K := by
      exact iInf_le_of_le K (iInf_le_of_le hKF le_rfl)
    have hxK : x ∈ K := hK0leK hxK0
    have hHleK : H ≤ K := Subgroup.zpowers_le.mpr hxK
    have hHK : (H : Set G) * (K : Set G) = (K : Set G) := by
      ext y
      constructor
      · rintro ⟨h, hh, k, hk, rfl⟩
        exact K.mul_mem (hHleK hh) hk
      · intro hy
        exact ⟨1, H.one_mem, y, hy, one_mul y⟩
    have hKuniv : (K : Set G) = Set.univ := by rw [← hHK, hKsup.2]
    exact hKsup.1 (Subgroup.coe_eq_univ.mp hKuniv)
  refine ⟨K0.normalCore, Subgroup.normalCore_normal _, ?_, ?_⟩
  · exact Subgroup.finiteIndex_normalCore K0
  · apply le_bot_iff.mp
    calc K0.normalCore ⊓ M ≤ K0 ⊓ M := inf_le_inf_right M (Subgroup.normalCore_le K0)
         _ = ⊥ := hdisj0

lemma eq_bot_or_eq_of_le_of_le_normalizer {G : Type*} [Group G] {N M A : Subgroup G}
    (hM : IsCoatom M) (hdisj : N ⊓ M = ⊥) (hAN : A ≤ N)
    (hAnorm : M ≤ Subgroup.normalizer A) : A = ⊥ ∨ A = N := by
  by_cases hA : A = ⊥
  · exact Or.inl hA
  · right
    have hsup : A ⊔ M = ⊤ := by
      rcases hM.le_iff.mp le_sup_right with h | h
      · exact h
      · exfalso
        have hAM : A ≤ M := by rw [← h]; exact le_sup_left
        have hAle : A ≤ N ⊓ M := le_inf hAN hAM
        rw [hdisj] at hAle
        exact hA (le_bot_iff.mp hAle)
    have hprod : (A : Set G) * (M : Set G) = Set.univ := by
      rw [← Subgroup.coe_mul_of_right_le_normalizer_left A M hAnorm, hsup]
      exact Subgroup.coe_top
    exact eq_of_mul_eq_univ_of_disjoint hAN hdisj hprod

lemma finite_of_coatom_of_finite_M {G : Type*} [Group G]
    (hsol : Group.IsSolvable G)
    (hS : ∀ H : Subgroup G, H ≠ ⊥ → ∃ K : Subgroup G, OMA.S_mo_128930.IsSupplement H K)
    {M : Subgroup G} (hM : IsCoatom M) (hMfin : Finite M) (hMne : M ≠ ⊥)
    (hF : Set.Finite {K : Subgroup G | OMA.S_mo_128930.IsSupplement M K}) : Finite G := by
  by_contra hGfin
  haveI : Infinite G := not_finite_iff_infinite.mp hGfin
  haveI := hsol
  haveI := hMfin
  obtain ⟨N, hNnormal, hNidx, hdisj⟩ := exists_finiteIndex_normal_subgroup_disjoint hS M hMfin hMne hF
  haveI : N.Normal := hNnormal
  haveI : N.FiniteIndex := hNidx
  have hNinf : Infinite N := by
    by_contra hNfin
    exact hGfin ((Subgroup.finite_iff_finite_and_finiteIndex N).mpr
      ⟨not_infinite_iff_finite.mp hNfin, hNidx⟩)
  haveI : Infinite N := hNinf
  have hNne : N ≠ ⊥ := by
    intro h
    exact not_finite_iff_infinite.mpr hNinf (h ▸ inferInstance)
  have hsimple : ∀ A : Subgroup G, A ≤ N → M ≤ Subgroup.normalizer A → A = ⊥ ∨ A = N :=
    fun A hAN hAnorm => eq_bot_or_eq_of_le_of_le_normalizer hM hdisj hAN hAnorm
  haveI : (⁅N, N⁆).Normal := Subgroup.commutator_normal N N
  have hCbot : ⁅N, N⁆ = ⊥ := by
    rcases hsimple ⁅N, N⁆ (Subgroup.commutator_le_right N N) Subgroup.le_normalizer_of_normal with h | h
    · exact h
    · exfalso
      have hlt := Group.IsSolvable.commutator_lt_of_ne_bot (H := N) hNne
      rw [h] at hlt
      exact lt_irrefl N hlt
  haveI : IsMulCommutative N := Subgroup.commutator_self_eq_bot_iff.mp hCbot
  obtain ⟨n, hnne⟩ := exists_ne (1 : N)
  let S : Set G := Set.range (fun m : M => (m : G) * (n : G) * (m : G)⁻¹)
  have hSfin : S.Finite := Set.finite_range _
  let A := Subgroup.closure S
  have hAN : A ≤ N := by
    refine (Subgroup.closure_le N).mpr ?_
    rintro g ⟨m, rfl⟩
    exact hNnormal.conj_mem (n : G) n.2 m
  have hnA : (n : G) ∈ A := by
    apply Subgroup.subset_closure
    exact ⟨1, by simp⟩
  have hAne : A ≠ ⊥ := by
    intro h
    have : (n : G) ∈ (⊥ : Subgroup G) := h ▸ hnA
    exact hnne (Subtype.ext (Subgroup.mem_bot.mp this))
  have hAnorm : M ≤ Subgroup.normalizer A := by
    rw [Subgroup.le_normalizer_closure_iff]
    intro m hm g hg
    obtain ⟨m', rfl⟩ := hg
    apply Subgroup.subset_closure
    refine ⟨⟨m * (m' : G), M.mul_mem hm m'.2⟩, ?_⟩
    simp [mul_assoc]
  have hAeq : A = N := by
    rcases hsimple A hAN hAnorm with h | h
    · exact absurd h hAne
    · exact h
  have hNFG : N.FG := Subgroup.fg_iff N |>.mpr ⟨S, hAeq, hSfin⟩
  haveI : Group.FG N := (Group.fg_iff_subgroup_fg N).mpr hNFG
  letI : CommGroup N := { (inferInstance : Group N) with mul_comm := mul_comm' }
  have hrange : ∀ k : ℕ, 1 < k →
      (powMonoidHom k (α := N)).range = ⊥ ∨ (powMonoidHom k (α := N)).range = ⊤ := by
    intro k hk
    let B := (powMonoidHom k (α := N)).range.map N.subtype
    have hBN : B ≤ N := Subgroup.map_subtype_le _
    have hBnorm : M ≤ Subgroup.normalizer B := by
      rw [Subgroup.le_normalizer_iff]
      intro m hm b hb
      obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.mp hb
      obtain ⟨z, hz⟩ := MonoidHom.mem_range.mp hy
      have hzk : z ^ k = y := hz
      let z' : N := ⟨m * (z : G) * m⁻¹, hNnormal.conj_mem (z : G) z.2 m⟩
      have hconj : ∀ x : G, MulAut.conj m x = m * x * m⁻¹ := fun x => rfl
      have hz' : ((z' ^ k : N) : G) = m * (y : G) * m⁻¹ := by
        calc ((z' ^ k : N) : G) = (z' : G) ^ k := by simp
             _ = (m * (z : G) * m⁻¹) ^ k := rfl
             _ = (MulAut.conj m (z : G)) ^ k := by rw [hconj]
             _ = MulAut.conj m ((z : G) ^ k) := (map_pow _ _ _).symm
             _ = m * (z : G) ^ k * m⁻¹ := hconj _
             _ = m * ((z ^ k : N) : G) * m⁻¹ := by simp
             _ = m * (y : G) * m⁻¹ := by rw [hzk]
      exact Subgroup.mem_map.mpr ⟨z' ^ k, MonoidHom.mem_range.mpr ⟨z', rfl⟩, hz'⟩
    rcases hsimple B hBN hBnorm with hB | hB
    · left
      exact (Subgroup.map_eq_bot_iff_of_injective _ (Subgroup.subtype_injective N)).mp hB
    · right
      ext x
      constructor
      · intro _
        trivial
      · intro _
        have hxB : (x : G) ∈ B := by rw [hB]; exact x.2
        obtain ⟨y, hy, hxy⟩ := Subgroup.mem_map.mp hxB
        have hyx : y = x := Subtype.ext hxy
        rwa [hyx] at hy
  have hNfin := finite_of_fg_comm_of_pow_range_bot_or_top (N := N) hrange
  exact not_finite_iff_infinite.mpr hNinf hNfin

theorem Task.claim_holds : OMA.S_mo_128930.Claim := by
  intro G _ hsol hS hM
  obtain ⟨M, hMatom, hF⟩ := hM
  have hMfin := finite_M_of_claim_hyps hsol hS M hF
  by_cases hMbot : M = ⊥
  · subst hMbot
    exact finite_of_bot_coatom hsol hMatom
  · exact finite_of_coatom_of_finite_M hsol hS hMatom hMfin hMbot hF

theorem OMA.solution : type_of% @OMA.S_mo_128930.main := Task.claim_holds
