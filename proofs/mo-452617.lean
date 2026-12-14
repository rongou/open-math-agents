import OMAStatements.S_mo_452617

/- Crux. For every field K, every n : ℕ, and every ideal
P : Ideal (Coord K n) with P ≠ ⊤, there are H : Polynomial ℚ,
e m₀ : ℕ, and T : Finset (Fin n) with 0 < e and
H.leadingCoeff * H.natDegree.factorial = e in ℚ, H.natDegree = T.card,
and H.eval m = filteredDimension P m in ℚ for every m : ℕ with m₀ ≤ m.
For every exponent a : Fin n →₀ ℕ with a i = 0 for all i ∉ T, and every
nonzero g ∈ P, the degree-lexicographic leading exponent of g is not
pointwise ≤ a. Thus the monomials supported in T all survive division
by the ideal. Counting standard monomials in disjoint translated
coordinate orthants proves the statement. -/

open OMA.S_mo_452617

open MvPolynomial MonomialOrder
open scoped MonomialOrder

private noncomputable def degreePiece {K σ : Type*} [Field K] (P : Ideal (MvPolynomial σ K)) (m : ℕ) :=
  (restrictTotalDegree σ K m).map (Ideal.Quotient.mkₐ K P).toLinearMap

private def standard {K σ : Type*} [Field K] [LinearOrder σ] [WellFoundedGT σ]
    (P : Ideal (MvPolynomial σ K)) (a : σ →₀ ℕ) : Prop :=
  ∀ g ∈ P, g ≠ 0 → ¬ degLex.degree g ≤ a

private lemma finite_exponents {σ : Type*} [Fintype σ] (m : ℕ) :
    {a : σ →₀ ℕ | a.degree ≤ m}.Finite := by
  apply ((Set.Finite.pi' fun _ : σ => Set.finite_le_nat m).preimage
    DFunLike.coe_injective.injOn).subset
  intro a ha
  rw [Set.mem_ofPred_eq, Finsupp.degree_eq_sum] at ha
  exact fun i => (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans ha

-- Division in degree-lexicographic order gives a basis of the filtered quotient.
private lemma degreePiece_finrank {K σ : Type*} [Field K] [Fintype σ]
    [LinearOrder σ] [WellFoundedGT σ] (P : Ideal (MvPolynomial σ K)) (m : ℕ) :
    Module.finrank K (degreePiece P m) =
      Nat.card {a : σ →₀ ℕ // a.degree ≤ m ∧ standard P a} := by
  classical
  let S : Set (σ →₀ ℕ) := {a | a.degree ≤ m ∧ standard P a}
  let V := MvPolynomial.restrictSupport K S
  let q := (Ideal.Quotient.mkₐ K P).toLinearMap
  have hVS : ∀ v ∈ V, v ∈ restrictTotalDegree σ K m := fun v hv =>
    fun a ha => (hv ha).1
  let l : V →ₗ[K] degreePiece P m :=
    (q.comp V.subtype).codRestrict _ fun v => ⟨v, hVS _ v.property, rfl⟩
  have hlinj : Function.Injective l := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    have hmem : (v : MvPolynomial σ K) ∈ P :=
      Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val hv)
    apply Subtype.ext
    by_contra hn
    have hsupp : ∀ a ∈ v.val.support, a ∈ S := v.property
    have hs := hsupp _ (degLex.degree_mem_support hn)
    exact hs.2 v hmem hn le_rfl
  have hlsurj : Function.Surjective l := by
    rintro ⟨_, f, hf, rfl⟩
    let B : Set (MvPolynomial σ K) := {g | g ∈ P ∧ g ≠ 0}
    obtain ⟨g, r, hfr, hg, hr⟩ := degLex.div_set (B := B)
      (fun b hb => (degLex.leadingCoeff_ne_zero_iff.mpr hb.2).isUnit) f
    let t := Finsupp.linearCombination (MvPolynomial σ K) (fun b : B => b.val) g
    change f = t + r at hfr
    have htP : t ∈ P := by
      change g.sum (fun b c => c * b.val) ∈ P
      exact P.sum_mem (fun b _ => P.mul_mem_left _ b.property.1)
    have htD : t ∈ restrictTotalDegree σ K m := by
      change g.sum (fun b c => c * b.val) ∈ restrictTotalDegree σ K m
      apply Submodule.sum_mem
      intro b hb
      change g b * b.val ∈ restrictTotalDegree σ K m
      rw [mul_comm, mem_restrictTotalDegree]
      change f ∈ restrictTotalDegree σ K m at hf
      rw [mem_restrictTotalDegree] at hf
      exact (degLex_totalDegree_monotone (hg b)).trans hf
    have hre : r = f - t := eq_sub_of_add_eq (by rw [add_comm, ← hfr])
    have hrD : r ∈ restrictTotalDegree σ K m := hre.symm ▸ sub_mem hf htD
    refine ⟨⟨r, fun a ha => ⟨hrD ha, fun b hb hb₀ => hr a ha b ⟨hb, hb₀⟩⟩⟩, ?_⟩
    apply Subtype.ext
    change q r = q f
    rw [hfr, map_add, show q t = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr htP, zero_add]
  have hfin : S.Finite := (finite_exponents m).subset (fun _ ha => ha.1)
  letI := hfin.fintype
  rw [← (LinearEquiv.ofBijective l ⟨hlinj, hlsurj⟩).finrank_eq]
  exact (Module.finrank_eq_card_basis (basisRestrictSupport K S)).trans
    Nat.card_eq_fintype_card.symm

open Filter Polynomial

private lemma finite_tuples {σ : Type*} [Fintype σ] (m : ℕ) :
    Finite {a : σ → ℕ // ∑ i, a i ≤ m} := by
  apply Set.Finite.to_subtype (s := {a : σ → ℕ | ∑ i, a i ≤ m})
  apply (Set.Finite.pi' fun _ : σ => Set.finite_le_nat m).subset
  intro a ha i
  exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans ha

private lemma card_tuples (σ : Type*) [Fintype σ] (m : ℕ) :
    Nat.card {a : σ → ℕ // ∑ i, a i ≤ m} =
      (m + Fintype.card σ).choose (Fintype.card σ) := by
  classical
  let e : {a : σ → ℕ // ∑ i, a i ≤ m} ≃
      {a : Option σ → ℕ // ∑ i, a i = m} :=
    { toFun := fun a => ⟨Option.elim' (m - ∑ i, a.val i) a.val, by
        simpa [Fintype.sum_option] using Nat.sub_add_cancel a.property⟩
      invFun := fun a => ⟨fun i => a.val (some i), by
        have h := a.property
        rw [Fintype.sum_option] at h
        change (∑ i : σ, a.val (some i)) ≤ m
        omega⟩
      left_inv := fun a => rfl
      right_inv := by
        intro a
        apply Subtype.ext
        funext i
        cases i with
        | some i => rfl
        | none =>
          have h := a.property
          rw [Fintype.sum_option] at h
          change m - (∑ i : σ, a.val (some i)) = a.val none
          omega }
  rw [Nat.card_congr (e.trans (Sym.equivNatSumOfFintype (Option σ) m).symm),
    Nat.card_eq_fintype_card, Sym.card_sym_eq_choose, Fintype.card_option]
  convert Nat.choose_symm_add (a := m) (b := Fintype.card σ) using 2 <;> omega

private lemma sum_preHilbertPoly {ι : Type*} [Fintype ι] (d k : ι → ℕ) (D : ℕ)
    (hle : ∀ i, d i ≤ D) (heq : ∃ i, d i = D) :
    let H := ∑ i, preHilbertPoly ℚ (d i) (k i)
    H.natDegree = D ∧
      H.leadingCoeff * (D.factorial : ℚ) =
        ((Finset.univ.filter fun i => d i = D).card : ℚ) := by
  classical
  dsimp only
  let H := ∑ i, preHilbertPoly ℚ (d i) (k i)
  have hb : H.natDegree ≤ D :=
    natDegree_sum_le_of_forall_le _ _ (fun i _ => by simpa [natDegree_preHilbertPoly] using hle i)
  have hc (i : ι) : (preHilbertPoly ℚ (d i) (k i)).coeff D =
      if d i = D then (D.factorial : ℚ)⁻¹ else 0 := by
    split_ifs with h
    · simp [h, coeff_preHilbertPoly_self]
    · apply coeff_eq_zero_of_natDegree_lt
      rw [natDegree_preHilbertPoly]
      exact lt_of_le_of_ne (hle i) h
  have hcoeff : H.coeff D = ((Finset.univ.filter fun i => d i = D).card : ℚ) *
      (D.factorial : ℚ)⁻¹ := by
    simp [H, finsetSum_coeff, hc, ← Finset.sum_filter]
  have hpos : 0 < (Finset.univ.filter fun i => d i = D).card := by
    obtain ⟨i, hi⟩ := heq
    exact Finset.card_pos.mpr ⟨i, by simp [hi]⟩
  have hD := natDegree_eq_of_le_of_coeff_ne_zero hb (by rw [hcoeff]; positivity)
  change H.natDegree = D ∧ _
  refine ⟨hD, ?_⟩
  rw [Polynomial.leadingCoeff, hD, hcoeff]
  have hf : (D.factorial : ℚ) ≠ 0 := by positivity
  simp [hf]

private lemma eventually_eval_eq {H J : ℚ[X]} (m₀ : ℕ)
    (h : ∀ m ≥ m₀, H.eval (m : ℚ) = J.eval (m : ℚ)) : H = J := by
  apply eq_of_infinite_eval_eq
  apply ((Set.Ici_infinite m₀).image Nat.cast_injective.injOn).mono
  rintro _ ⟨m, hm, rfl⟩
  exact h m hm

private lemma leadingCoeff_nonpos_of_eventually_eval_nonpos (P : ℚ[X]) (m₀ : ℕ)
    (h : ∀ m ≥ m₀, P.eval (m : ℚ) ≤ 0) : P.leadingCoeff ≤ 0 := by
  by_contra! hp
  by_cases hd : 0 < P.degree
  · have ht := (P.tendsto_atTop_of_leadingCoeff_nonneg hd hp.le).comp
      (tendsto_natCast_atTop_atTop (R := ℚ))
    have hev : ∀ᶠ m : ℕ in atTop, 0 < P.eval (m : ℚ) :=
      ht.eventually (eventually_gt_atTop 0)
    obtain ⟨m, hm, hpos⟩ := ((eventually_atTop.2 ⟨m₀, fun _ hm => hm⟩).and hev).exists
    exact (h _ hm).not_gt hpos
  · have hd0 : P.natDegree = 0 :=
      Nat.eq_zero_of_not_pos (fun hh => hd (natDegree_pos_iff_degree_pos.mp hh))
    have hm := h m₀ le_rfl
    rw [eq_C_of_natDegree_eq_zero hd0, Polynomial.eval_C] at hm
    exact hp.not_ge (by simpa [Polynomial.leadingCoeff, hd0] using hm)

private lemma eventually_eval_le {H J : ℚ[X]} (hJ : 0 < J.leadingCoeff) (m₀ : ℕ)
    (h : ∀ m ≥ m₀, J.eval (m : ℚ) ≤ H.eval (m : ℚ)) :
    J.degree ≤ H.degree ∧
      (J.degree = H.degree → J.leadingCoeff ≤ H.leadingCoeff) := by
  have hle := leadingCoeff_nonpos_of_eventually_eval_nonpos (J - H) m₀
    (fun m hm => by simpa [Polynomial.eval_sub] using sub_nonpos.mpr (h m hm))
  constructor
  · by_contra! hlt
    rw [leadingCoeff_sub_of_degree_lt hlt] at hle
    exact hJ.not_ge hle
  · intro hd
    by_contra! hc
    rw [leadingCoeff_sub_of_degree_eq hd (ne_of_gt hc)] at hle
    exact (sub_pos.mpr hc).not_ge hle

private lemma exists_clip_bound {σ : Type*} [Finite σ] (S : Set (σ → ℕ))
    (hS : ∀ ⦃a b⦄, a ≤ b → b ∈ S → a ∈ S) :
    ∃ B : ℕ, ∀ a, a ∈ S ↔ (fun i => min (a i) B) ∈ S := by
  classical
  letI := Fintype.ofFinite σ
  let M : Set (σ → ℕ) := {a | Minimal (· ∈ Sᶜ) a}
  have hM : M.Finite := WellQuasiOrderedLE.finite_of_isAntichain (setOfPred_minimal_antichain _)
  let B := hM.toFinset.sup fun a => Finset.univ.sup a
  refine ⟨B, fun a => ⟨hS (fun i => min_le_left _ _), ?_⟩⟩
  intro ha
  by_contra hn
  obtain ⟨b, hba, hb⟩ := (Set.isPWO_of_wellQuasiOrderedLE Sᶜ).exists_le_minimal hn
  have hbB (i : σ) : b i ≤ B := (Finset.le_sup (f := b) (Finset.mem_univ i)).trans
    (Finset.le_sup (f := fun a => Finset.univ.sup a) (hM.mem_toFinset.mpr hb))
  exact hb.1 (hS (fun i => le_min (hba i) (hbB i)) ha)

-- Each clipped exponent indexes one orthant, with a free coordinate at each cap.
private lemma orthant_hilbert {σ : Type*} [Fintype σ] (S : Set (σ → ℕ))
    (hS : ∀ ⦃a b⦄, a ≤ b → b ∈ S → a ∈ S) (h0 : 0 ∈ S) :
    ∃ (H : ℚ[X]) (e m₀ : ℕ) (T : Finset σ),
      0 < e ∧ H.leadingCoeff * (H.natDegree.factorial : ℚ) = e ∧
      H.natDegree = T.card ∧
      (∀ m ≥ m₀, H.eval (m : ℚ) =
        (Nat.card {a : σ → ℕ // (∑ i, a i ≤ m) ∧ a ∈ S} : ℚ)) ∧
      ∀ a : σ → ℕ, (∀ i ∉ T, a i = 0) → a ∈ S := by
  classical
  obtain ⟨B, hB⟩ := exists_clip_bound S hS
  let C := {b : σ → Fin (B + 1) // (fun i => (b i : ℕ)) ∈ S}
  let free (b : C) : Finset σ := Finset.univ.filter fun i => (b.val i : ℕ) = B
  let k (b : C) : ℕ := ∑ i, (b.val i : ℕ)
  let d (b : C) : ℕ := (free b).card
  haveI : Nonempty C := ⟨⟨fun _ => ⟨0, Nat.zero_lt_succ B⟩, h0⟩⟩
  let D := Finset.univ.sup d
  obtain ⟨b₀, -, hb₀⟩ := Finset.exists_mem_eq_sup _ (Finset.univ_nonempty (α := C)) d
  have hle (b : C) : d b ≤ D := Finset.le_sup (Finset.mem_univ b)
  let H := ∑ b : C, preHilbertPoly ℚ (d b) (k b)
  let e := (Finset.univ.filter fun b : C => d b = D).card
  have he : 0 < e := Finset.card_pos.mpr ⟨b₀, by simp [hb₀, D]⟩
  obtain ⟨hHD, hHe⟩ := sum_preHilbertPoly d k D hle ⟨b₀, hb₀.symm⟩
  refine ⟨H, e, Finset.univ.sup k, free b₀, he, ?_, hHD.trans hb₀, ?_, ?_⟩
  · rw [hHD]
    exact hHe
  · intro m hm
    have hkm (b : C) : k b ≤ m := (Finset.le_sup (Finset.mem_univ b)).trans hm
    let A (b : C) := {u : free b → ℕ // ∑ i, u i ≤ m - k b}
    haveI (b : C) : Finite (A b) := finite_tuples _
    let lift (b : C) (u : free b → ℕ) (i : σ) : ℕ :=
      (b.val i : ℕ) + if hi : i ∈ free b then u ⟨i, hi⟩ else 0
    let clip (a : σ → ℕ) (ha : a ∈ S) : C :=
      ⟨fun i => ⟨min (a i) B, Nat.lt_succ_of_le (min_le_right _ _)⟩, (hB a).mp ha⟩
    have hclip (b : C) (u : free b → ℕ) (h : lift b u ∈ S) : clip (lift b u) h = b := by
      apply Subtype.ext
      funext i
      apply Fin.ext
      have hb : (b.val i : ℕ) ≤ B := Nat.le_of_lt_succ (b.val i).isLt
      by_cases hi : i ∈ free b
      · have hiB : (b.val i : ℕ) = B := by simpa [free] using hi
        simp [clip, lift, hi, hiB]
      · simp [clip, lift, hi, min_eq_left hb]
    have hmem (b : C) (u : free b → ℕ) : lift b u ∈ S := by
      apply (hB _).mpr
      convert b.property using 1
      funext i
      have hb : (b.val i : ℕ) ≤ B := Nat.le_of_lt_succ (b.val i).isLt
      by_cases hi : i ∈ free b
      · have hiB : (b.val i : ℕ) = B := by simpa [free] using hi
        simp [lift, hi, hiB]
      · simp [lift, hi, min_eq_left hb]
    have hsum (b : C) (u : free b → ℕ) : (∑ i, lift b u i) = k b + ∑ i, u i := by
      simp only [lift, Finset.sum_add_distrib, k]
      congr 1
      calc
        _ = ∑ i ∈ free b, (if hi : i ∈ free b then u ⟨i, hi⟩ else 0) := by
          symm
          apply Finset.sum_subset (Finset.subset_univ _)
          intro i _ hi
          simp [hi]
        _ = _ := by
          rw [(free b).sum_subtype (p := (· ∈ free b)) (by simp)]
          apply Finset.sum_congr rfl
          intro i _
          simp [i.property]
    let E : (Σ b : C, A b) ≃ {a : σ → ℕ // (∑ i, a i ≤ m) ∧ a ∈ S} :=
      Equiv.ofBijective
        (fun ⟨b,u⟩ => ⟨lift b u.val, by
          refine ⟨?_, hmem _ _⟩
          rw [hsum]
          have hu := u.property
          have hb := hkm b
          omega⟩) (by
        constructor
        · rintro ⟨b,u⟩ ⟨b',u'⟩ h
          have ha : lift b u.val = lift b' u'.val := congrArg Subtype.val h
          have hb : b = b' := by
            rw [← hclip b u.val (hmem _ _), ← hclip b' u'.val (hmem _ _)]
            exact Subtype.ext (by simp only [clip, ha])
          subst b'
          congr 1
          apply Subtype.ext
          funext i
          have hi := congrFun ha i.val
          simpa [lift, i.property] using hi
        · rintro ⟨a, ha, haS⟩
          let b := clip a haS
          let u : free b → ℕ := fun i => a i.val - B
          have hl : lift b u = a := by
            funext i
            by_cases hi : i ∈ free b
            · have hmin : min (a i) B = B := by simpa [free, b, clip] using hi
              have hle : B ≤ a i := hmin ▸ min_le_left _ _
              simp [lift, b, clip, u, hi, hmin, Nat.add_sub_of_le hle]
            · have hmin : min (a i) B ≠ B := by simpa [free, b, clip] using hi
              have hle : a i ≤ B := by omega
              simp [lift, b, clip, hi, min_eq_left hle]
          have hu : ∑ i, u i ≤ m - k b := by
            have hh := hsum b u
            rw [hl] at hh
            omega
          exact ⟨⟨b, ⟨u, hu⟩⟩, Subtype.ext hl⟩)
    rw [← Nat.card_congr E, Nat.card_sigma, Nat.cast_sum]
    simp only [H, eval_finsetSum]
    apply Finset.sum_congr rfl
    intro b hb
    rw [preHilbertPoly_eq_choose_sub_add ℚ _ (hkm b), card_tuples]
    simp [d]
  · intro a ha
    apply (hB a).mpr
    apply hS _ b₀.property
    intro i
    change min (a i) B ≤ (b₀.val i : ℕ)
    by_cases hi : i ∈ free b₀
    · have h : (b₀.val i : ℕ) = B := by simpa [free] using hi
      rw [h]
      exact min_le_right _ _
    · simp [ha i hi]

open MvPolynomial
open scoped Polynomial

-- Localizing away from the nonzero constants reduces the prime to a prime in a PID.
private lemma polynomial_prime_principal {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R[X]] (P : Ideal R[X]) (hP : P.IsPrime) (hP₀ : P ≠ ⊥)
    (hC : ∀ r : R, Polynomial.C r ∈ P → r = 0) :
    ∃ f ∈ P, f ≠ 0 ∧ P = Ideal.span {f} := by
  classical
  obtain ⟨x, hx, hx₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP₀
  have hxP (y : R[X]) : y ≠ 0 → y ∈ P → ∃ f ∈ P, Prime f := by
    induction y using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => simp
    | h₂ u hu =>
      intro _ h
      exact (hP.ne_top (P.eq_top_of_isUnit_mem h hu)).elim
    | h₃ x f hx hf ih =>
      intro h0 hmem
      rcases hP.mem_or_mem hmem with h | h
      · exact ⟨f, h, hf⟩
      · exact ih hx h
  obtain ⟨f, hf, hprime⟩ := hxP x hx₀ hx
  let J : Ideal R[X] := Ideal.span {f}
  have hJP : J ≤ P := by rwa [Ideal.span_singleton_le_iff_mem]
  have hJ : J.IsPrime := Ideal.isPrime_span_singleton_of_prime hprime
  let M := (nonZeroDivisors R).map Polynomial.C
  let F := FractionRing R
  letI := Polynomial.algebra (R := R) (A := F)
  letI : IsLocalization M F[X] := Polynomial.isLocalization (nonZeroDivisors R) F
  let a := algebraMap R[X] F[X]
  have hdis : Disjoint (M : Set R[X]) (P : Set R[X]) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨r, hr, rfl⟩ h
    exact (mem_nonZeroDivisors_iff_ne_zero.mp hr) (hC r h)
  have hdisJ : Disjoint (M : Set R[X]) (J : Set R[X]) :=
    hdis.mono_right hJP
  have hinj : Function.Injective a :=
    Polynomial.map_injective _ (IsFractionRing.injective R F)
  have hmapJ := IsLocalization.isPrime_of_isPrime_disjoint M F[X] J hJ hdisJ
  have hmapP := IsLocalization.isPrime_of_isPrime_disjoint M F[X] P hP hdis
  have hmapJ₀ : J.map a ≠ ⊥ := by
    intro hz
    have hzJ := (Ideal.map_eq_bot_iff_of_injective hinj).mp hz
    simpa [J] using (hprime.ne_zero (by simpa [J] using hzJ))
  have hmap : J.map a = P.map a :=
    (hmapJ.isMaximal hmapJ₀).eq_of_le hmapP.ne_top (Ideal.map_mono hJP)
  refine ⟨f, hf, hprime.ne_zero, ?_⟩
  change P = J
  rw [← IsLocalization.under_map_of_isPrime_disjoint M F[X] hP hdis,
    ← IsLocalization.under_map_of_isPrime_disjoint M F[X] hJ hdisJ, hmap]

private lemma option_prime_principal {K α : Type*} [Field K] [Finite α]
    (Q : Ideal (MvPolynomial (Option α) K)) (hQ : Q.IsPrime) (hQ₀ : Q ≠ ⊥)
    (h : ∀ g : MvPolynomial α K, rename some g ∈ Q → g = 0) :
    ∃ f ∈ Q, f ≠ 0 ∧ Q = Ideal.span {f} := by
  classical
  let e := optionEquivLeft K α
  let P := Q.comap e.symm.toRingHom
  have hP : P.IsPrime := hQ.comap _
  have hmap : P.map e.symm.toRingHom = Q :=
    Ideal.map_comap_of_surjective _ e.symm.surjective _
  have hP₀ : P ≠ ⊥ := by
    intro he
    exact hQ₀ (by simpa [he] using hmap.symm)
  have hrename (g : MvPolynomial α K) : e (rename some g) = Polynomial.C g := by
    have he : e.toRingHom.comp (rename (R := K) (some : α → Option α)).toRingHom =
        (Polynomial.C : MvPolynomial α K →+* _) := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp [e]
      · intro i
        simp [e]
    exact DFunLike.congr_fun he g
  obtain ⟨f, hf, hf₀, hfP⟩ := polynomial_prime_principal P hP hP₀
    (fun g hg => h g (by simpa [P, Ideal.mem_comap, ← hrename] using hg))
  refine ⟨e.symm f, hf, fun hz => hf₀ (e.symm.injective (by simpa using hz)), ?_⟩
  rw [← hmap, hfP, Ideal.map_span, Set.image_singleton]
  rfl

private lemma rename_finrank_le {K α β : Type*} [Field K] [Finite β]
    (P : Ideal (MvPolynomial β K)) (s : α → β) (m : ℕ) :
    let Q := P.comap (rename (R := K) s).toRingHom
    Module.finrank K ((restrictTotalDegree α K m).map (Ideal.Quotient.mkₐ K Q).toLinearMap) ≤
      Module.finrank K ((restrictTotalDegree β K m).map (Ideal.Quotient.mkₐ K P).toLinearMap) := by
  intro Q
  let φ := Ideal.quotientMapₐ P (rename (R := K) s) (I := Q) le_rfl
  have hi : Function.Injective φ := Ideal.quotientMap_injective
  let f := (φ.toLinearMap.comp
    ((restrictTotalDegree α K m).map (Ideal.Quotient.mkₐ K Q).toLinearMap).subtype)
  have hf (x) : f x ∈ (restrictTotalDegree β K m).map
      (Ideal.Quotient.mkₐ K P).toLinearMap := by
    rcases x with ⟨_, p, hp, rfl⟩
    refine ⟨rename s p, ?_, rfl⟩
    change p ∈ restrictTotalDegree α K m at hp
    change rename s p ∈ restrictTotalDegree β K m
    rw [mem_restrictTotalDegree] at hp ⊢
    exact (totalDegree_rename_le s p).trans hp
  exact LinearMap.finrank_le_finrank_of_injective (f := f.codRestrict _ hf)
    (fun _ _ h => Subtype.ext (hi (congrArg Subtype.val h)))

private lemma degreePiece_count {K σ : Type*} [Field K] [Fintype σ]
    [LinearOrder σ] [WellFoundedGT σ] (P : Ideal (MvPolynomial σ K)) (m : ℕ) :
    Module.finrank K (degreePiece P m) =
      Nat.card {a : σ → ℕ // (∑ i, a i ≤ m) ∧ standard P (Finsupp.equivFunOnFinite.symm a)} := by
  rw [degreePiece_finrank]
  apply Nat.card_congr
  apply Finsupp.equivFunOnFinite.subtypeEquiv
  intro a
  simp [Finsupp.degree_eq_sum]

private lemma degreePiece_bot {K σ : Type*} [Field K] [Fintype σ]
    [LinearOrder σ] [WellFoundedGT σ] (m : ℕ) :
    Module.finrank K (degreePiece (⊥ : Ideal (MvPolynomial σ K)) m) =
      (m + Fintype.card σ).choose (Fintype.card σ) := by
  rw [degreePiece_count]
  simpa [standard] using card_tuples σ m

private lemma hilbert_witness {K : Type*} [Field K] {n : ℕ}
    (P : Ideal (Coord K n)) (hP : P ≠ ⊤) :
    ∃ (H : ℚ[X]) (e m₀ : ℕ) (T : Finset (Fin n)),
      0 < e ∧ H.leadingCoeff * (H.natDegree.factorial : ℚ) = e ∧
      H.natDegree = T.card ∧
      (∀ m ≥ m₀, H.eval (m : ℚ) = (filteredDimension P m : ℚ)) ∧
      ∀ a : Fin n →₀ ℕ, (∀ i ∉ T, a i = 0) → standard P a := by
  let S : Set (Fin n → ℕ) := {a | standard P (Finsupp.equivFunOnFinite.symm a)}
  have hd : ∀ ⦃a b⦄, a ≤ b → b ∈ S → a ∈ S :=
    fun _ _ h hs p hp hp₀ hle => hs p hp hp₀ (hle.trans h)
  have h0 : (0 : Fin n → ℕ) ∈ S := by
    intro g hg hg₀ hd
    have hzero : Finsupp.equivFunOnFinite.symm (0 : Fin n → ℕ) = 0 := by
      ext i
      rfl
    have hdeg : degLex.degree g = 0 := by
      change degLex.degree g ≤ Finsupp.equivFunOnFinite.symm 0 at hd
      rw [hzero] at hd
      exact le_antisymm hd (by simp)
    rw [degLex.eq_C_of_degree_eq_zero hdeg] at hg
    exact hP (P.eq_top_of_isUnit_mem hg
      ((degLex.leadingCoeff_ne_zero_iff.mpr hg₀).isUnit.map MvPolynomial.C))
  obtain ⟨H, e, m₀, T, he, hHe, hHT, hH, hT⟩ := orthant_hilbert S hd h0
  refine ⟨H, e, m₀, T, he, hHe, hHT, ?_, ?_⟩
  · intro m hm
    have hh := degreePiece_count P m
    change filteredDimension P m = _ at hh
    rw [hh]
    exact hH m hm
  · intro a ha
    simpa [S] using hT (Finsupp.equivFunOnFinite a) ha

private lemma tuple_count_avoiding {σ : Type*} [Fintype σ] (a : σ → ℕ) {m : ℕ}
    (hm : (∑ i, a i) ≤ m) :
    Nat.card {b : σ → ℕ // (∑ i, b i ≤ m) ∧ ¬a ≤ b} =
      (m + Fintype.card σ).choose (Fintype.card σ) -
        (m - (∑ i, a i) + Fintype.card σ).choose (Fintype.card σ) := by
  classical
  let B := {b : σ → ℕ // ∑ i, b i ≤ m}
  haveI : Finite B := finite_tuples _
  let p (b : B) := a ≤ b.val
  let E : {b : B // p b} ≃ {c : σ → ℕ // ∑ i, c i ≤ m - ∑ i, a i} :=
    { toFun := fun ⟨b, hb⟩ => ⟨fun i => b.val i - a i, by
        have h := b.property
        rw [Finset.sum_tsub_distrib Finset.univ (f := fun i => b.val i) (g := a)
          (fun i _ => hb i)]
        exact Nat.sub_le_sub_right h _⟩
      invFun := fun c => ⟨⟨fun i => c.val i + a i, by
        simp only [Finset.sum_add_distrib]
        exact (Nat.le_sub_iff_add_le hm).mp c.property⟩, fun i => Nat.le_add_left _ _⟩
      left_inv := by
        rintro ⟨b, hb⟩
        apply Subtype.ext
        apply Subtype.ext
        funext i
        exact Nat.sub_add_cancel (hb i)
      right_inv := by
        intro c
        apply Subtype.ext
        funext i
        exact Nat.add_sub_cancel _ _ }
  let E' : {b : σ → ℕ // (∑ i, b i ≤ m) ∧ ¬a ≤ b} ≃ {b : B // ¬p b} :=
    { toFun := fun ⟨b,hb,hna⟩ => ⟨⟨b,hb⟩,hna⟩
      invFun := fun ⟨⟨b,hb⟩,hna⟩ => ⟨b,hb,hna⟩
      left_inv := by rintro ⟨b,hb,hna⟩; rfl
      right_inv := by rintro ⟨⟨b,hb⟩,hna⟩; rfl }
  have hcard : Nat.card {b : B // ¬p b} = Nat.card B - Nat.card {b : B // p b} := by
    letI := Fintype.ofFinite B
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
  rw [Nat.card_congr E', hcard, Nat.card_congr E, show Nat.card B = _ from card_tuples σ m,
    card_tuples]

private lemma choose_sub_eq_sum (d m t : ℕ) (h : t ≤ m) :
    (m + (d + 1)).choose (d + 1) - (m - t + (d + 1)).choose (d + 1) =
      ∑ i ∈ Finset.range t, (m - i + d).choose d := by
  have eqn : (m + (d + 1)).choose (d + 1) =
      (m - t + (d + 1)).choose (d + 1) + ∑ i ∈ Finset.range t, (m - i + d).choose d := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le h)]
      have hpas : (m - t + (d+1)).choose (d+1) =
          (m - (t+1) + (d+1)).choose (d+1) + (m-t+d).choose d := by
        have hidx : m - t + (d+1) = (m - t + d) + 1 := by omega
        rw [hidx, Nat.choose_succ_succ']
        rw [show m - t + d = m - (t+1) + (d+1) by omega]
        omega
      omega
  omega

private lemma hypersurface_hilbert {K σ : Type*} [Field K] [Fintype σ]
    [LinearOrder σ] [WellFoundedGT σ] {d : ℕ} (hd : Fintype.card σ = d + 1)
    (g : MvPolynomial σ K) (hg : 0 < g.totalDegree) :
    ∃ H : ℚ[X], H.natDegree = d ∧
      H.leadingCoeff * (d.factorial : ℚ) = (g.totalDegree : ℚ) ∧
      ∀ m ≥ g.totalDegree, H.eval (m : ℚ) =
        (Module.finrank K (degreePiece (Ideal.span {g}) m) : ℚ) := by
  classical
  let t := g.totalDegree
  have hg₀ : g ≠ 0 := fun h => by simp [h] at hg
  let H := ∑ i : Fin t, preHilbertPoly ℚ d i
  obtain ⟨hHd,hHc⟩ := sum_preHilbertPoly (fun _ : Fin t => d) (fun i => i.val) d
    (fun _ => le_rfl) ⟨⟨0,hg⟩,rfl⟩
  refine ⟨H,hHd,by simpa [t] using hHc,?_⟩
  intro m hm
  have hst (b : σ →₀ ℕ) :
      standard (Ideal.span {g}) b ↔ ¬degLex.degree g ≤ b := by
    refine ⟨fun h => h g (Ideal.subset_span (by simp)) hg₀, ?_⟩
    intro h f hf hf₀ hfdeg
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hf
    rw [degLex.degree_mul hg₀ (right_ne_zero_of_mul hf₀)] at hfdeg
    exact h (le_self_add.trans hfdeg)
  have hdeg : (∑ i, (degLex.degree g) i) = t :=
    (Finsupp.degree_eq_sum _).symm.trans (degree_degLexDegree (f := g))
  rw [degreePiece_count]
  simp_rw [hst]
  change H.eval (m : ℚ) = (Nat.card {b : σ → ℕ //
    (∑ i, b i ≤ m) ∧ ¬(fun i => (degLex.degree g) i) ≤ b} : ℚ)
  rw [tuple_count_avoiding _ (hdeg.symm ▸ hm), hdeg, hd, choose_sub_eq_sum _ _ _ hm,
    Nat.cast_sum]
  simp only [H, eval_finsetSum, Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i hi
  rw [preHilbertPoly_eq_choose_sub_add]
  exact (Finset.mem_range.mp hi).le.trans hm

private lemma proper_mem_pos_degree {K σ : Type*} [Field K]
    (P : Ideal (MvPolynomial σ K)) (hP : P ≠ ⊤)
    {g : MvPolynomial σ K} (hg : g ∈ P) (hg₀ : g ≠ 0) : 0 < g.totalDegree := by
  by_contra! h
  let c := g.coeff 0
  have hcEq : g = MvPolynomial.C c := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h)
  have hc : c ≠ 0 := fun hz => hg₀ (hcEq.trans (by simp [hz]))
  exact hP (P.eq_top_of_isUnit_mem (hcEq ▸ hg) (hc.isUnit.map MvPolynomial.C))

private theorem prime_projection_bound {K : Type*} [Field K] {n : ℕ}
    (P : Ideal (Coord K n)) (hP : P.IsPrime) (hP₀ : P ≠ ⊥) :
    ∃ g ∈ P, 0 < (g : Coord K n).totalDegree ∧ g.totalDegree ≤ componentDegree P := by
  classical
  obtain ⟨H,e,m₀,T,he,hHe,hHT,hH,hT⟩ := hilbert_witness P hP.ne_top
  have hH₀ : H ≠ 0 := by
    intro hz
    have hh : (e : ℚ) = 0 := by simpa [hz] using hHe.symm
    exact (ne_of_gt he) (by exact_mod_cast hh)
  have hHdegree : H.degree = (T.card : WithBot ℕ) := by rw [degree_eq_natDegree hH₀,hHT]
  have hcomponent : componentDegree P = e := by
    unfold componentDegree
    have hset : {e' : ℕ | ∃ J : ℚ[X],
        J.leadingCoeff * (J.natDegree.factorial : ℚ) = (e' : ℚ) ∧
          ∃ m₁ : ℕ, ∀ m ≥ m₁, J.eval (m : ℚ) = (filteredDimension P m : ℚ)} = {e} := by
      ext e'
      constructor
      · rintro ⟨J,hJe,m₁,hJ⟩
        have heq : J = H := eventually_eval_eq (max m₀ m₁) (fun m hm =>
          (hJ m ((le_max_right _ _).trans hm)).trans (hH m ((le_max_left _ _).trans hm)).symm)
        subst J
        exact Set.mem_singleton_iff.mpr (by exact_mod_cast hJe.symm.trans hHe)
      · intro heq
        obtain rfl := Set.mem_singleton_iff.mp heq
        exact ⟨H,hHe,m₀,hH⟩
    rw [hset, csInf_singleton]
  -- Project to the surviving coordinates and one extra variable.
  obtain ⟨j, hj⟩ : ∃ j : Fin n, j ∉ T := by
    by_contra! h
    obtain ⟨p,hp,hp₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP₀
    exact hT (degLex.degree p) (fun i hi => (hi (h i)).elim) p hp hp₀ le_rfl
  let s : Option T → Fin n := Option.elim' j Subtype.val
  have hs : Function.Injective s := by
    intro i k h
    cases i <;> cases k
    · rfl
    · rename_i k
      change j = k.val at h
      exact (hj (h.symm ▸ k.property)).elim
    · rename_i i
      change i.val = j at h
      exact (hj (h ▸ i.property)).elim
    · exact congrArg Option.some (Subtype.ext h)
  letI := LinearOrder.lift' s hs
  let Q := P.comap (rename (R := K) s).toRingHom
  have hQ : Q.IsPrime := hP.comap _
  have hQc (g : MvPolynomial T K) (hg : rename Option.some g ∈ Q) : g = 0 := by
    let p := rename (R := K) (Subtype.val : T → Fin n) g
    have hp : p ∈ P := by
      change rename s (rename Option.some g) ∈ P at hg
      simpa [rename_rename, s, Function.comp_def, p] using hg
    by_contra hg₀
    have hp₀ : p ≠ 0 := fun hz => hg₀ (rename_injective _ Subtype.val_injective
      (by simpa [p] using hz))
    have hl := degLex.degree_mem_support hp₀
    change degLex.degree p ∈ (rename (Subtype.val : T → Fin n) g).support at hl
    rw [support_rename_of_injective Subtype.val_injective] at hl
    obtain ⟨a,ha,haeq⟩ := Finset.mem_image.mp hl
    have hin (i : Fin n) (hi : i ∉ T) : (degLex.degree p) i = 0 := by
      rw [← haeq]
      apply Finsupp.mapDomain_of_notMem_range
      rintro ⟨⟨k,hk⟩,rfl⟩
      exact hi hk
    exact hT (degLex.degree p) hin p hp hp₀ le_rfl
  have hcard : Fintype.card (Option T) = T.card + 1 := by simp
  -- A polynomial ring on the projected variables would grow too quickly.
  have hQ₀ : Q ≠ ⊥ := by
    intro hbot
    let J := preHilbertPoly ℚ (T.card + 1) 0
    have hJlc : 0 < J.leadingCoeff := by simp [J, leadingCoeff_preHilbertPoly]; positivity
    have hJ₀ : J ≠ 0 := fun h => by simp [h] at hJlc
    have hJdegree : J.degree = (T.card + 1 : ℕ) := by
      rw [degree_eq_natDegree hJ₀, natDegree_preHilbertPoly]
    have hle (m : ℕ) (hm : m ≥ m₀) : J.eval (m : ℚ) ≤ H.eval (m : ℚ) := by
      have hh := rename_finrank_le P s m
      change Module.finrank K (degreePiece Q m) ≤ filteredDimension P m at hh
      rw [hbot, degreePiece_bot, hcard] at hh
      rw [hH m hm, preHilbertPoly_eq_choose_sub_add ℚ _ (Nat.zero_le m), Nat.sub_zero]
      exact_mod_cast hh
    have hh := (eventually_eval_le hJlc m₀ hle).1
    rw [hJdegree,hHdegree] at hh
    exact (Nat.not_succ_le_self _) (WithBot.coe_le_coe.mp hh)
  obtain ⟨g,hg,hg₀,hQeq⟩ := option_prime_principal Q hQ hQ₀ hQc
  have hgd := proper_mem_pos_degree Q hQ.ne_top hg hg₀
  obtain ⟨J,hJd,hJc,hJ⟩ := hypersurface_hilbert hcard g hgd
  have hJlc : 0 < J.leadingCoeff :=
    pos_of_mul_pos_left (by rw [hJc]; exact_mod_cast hgd) (by positivity)
  have hJ₀ : J ≠ 0 := fun h => by simp [h] at hJlc
  have hJH : J.degree = H.degree := by
    rw [degree_eq_natDegree hJ₀, hJd, hHdegree]
  have hle (m : ℕ) (hm : m ≥ max m₀ g.totalDegree) : J.eval (m : ℚ) ≤ H.eval (m : ℚ) := by
    have hh := rename_finrank_le P s m
    change Module.finrank K (degreePiece Q m) ≤ filteredDimension P m at hh
    rw [hQeq] at hh
    rw [hJ m ((le_max_right _ _).trans hm), hH m ((le_max_left _ _).trans hm)]
    exact_mod_cast hh
  have hlc := (eventually_eval_le hJlc _ hle).2 hJH
  have hgdle : g.totalDegree ≤ e := by
    have hl := mul_le_mul_of_nonneg_right hlc (show (0 : ℚ) ≤ (T.card.factorial : ℚ) by positivity)
    rw [hJc, ← hHT, hHe] at hl
    exact_mod_cast hl
  have hm : rename s g ∈ P := hg
  have hne : rename s g ≠ 0 := fun hz => hg₀ ((rename_injective _ hs) (by simpa using hz))
  exact ⟨rename s g, hm, proper_mem_pos_degree P hP.ne_top hm hne,
    (totalDegree_rename_le _ _).trans (hcomponent.symm ▸ hgdle)⟩

theorem OMA.solution : type_of% @OMA.S_mo_452617.main := by
  classical
  intro K _ n I hI htop hbot
  let S := I.finite_minimalPrimes_of_isNoetherianRing.toFinset
  have hS (P : Ideal (Coord K n)) : P ∈ S ↔ P ∈ I.minimalPrimes :=
    Set.Finite.mem_toFinset _
  have hP (P : S) : ∃ g ∈ (P : Ideal (Coord K n)),
      0 < (g : Coord K n).totalDegree ∧ g.totalDegree ≤ componentDegree (P : Ideal (Coord K n)) := by
    have hp := (hS P).mp P.property
    exact prime_projection_bound P hp.1.1 (fun he => hbot (bot_unique (he ▸ hp.1.2)))
  choose g hg hgpos hgle using hP
  let G : Coord K n := ∏ P : S, g P
  have hGmem : G ∈ I := by
    rw [← hI.radical, ← Ideal.sInf_minimalPrimes]
    change G ∈ sInf I.minimalPrimes
    rw [Ideal.mem_sInf]
    intro P hp
    have hdiv : g ⟨P, (hS P).mpr hp⟩ ∣ G := Finset.dvd_prod_of_mem _ (Finset.mem_univ _)
    obtain ⟨a, ha⟩ := hdiv
    rw [ha]
    exact Ideal.mul_mem_right _ _ (hg ⟨P, (hS P).mpr hp⟩)
  let F : Coord K n →+* Coord (AlgebraicClosure K) n := MvPolynomial.map (algebraMap K (AlgebraicClosure K))
  have hFdeg (p : Coord K n) : (F p).totalDegree = p.totalDegree := by
    unfold MvPolynomial.totalDegree
    rw [MvPolynomial.support_map_of_injective _ (algebraMap K (AlgebraicClosure K)).injective]
  have hGdeg : G.totalDegree ≤ varietyDegree I := by
    unfold varietyDegree
    rw [← Finset.sum_attach]
    exact (MvPolynomial.totalDegree_finset_prod _ _).trans
      (Finset.sum_le_sum (fun P _ => hgle P))
  have hGne : G ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun P _ he => by simpa [he] using hgpos P)
  obtain ⟨P, hp⟩ := Ideal.nonempty_minimalPrimes htop
  have hGpos : 0 < G.totalDegree := by
    have hdiv : g ⟨P, (hS P).mpr hp⟩ ∣ G := Finset.dvd_prod_of_mem _ (Finset.mem_univ _)
    obtain ⟨a, ha⟩ := hdiv
    have hane : a ≠ 0 := fun he => hGne (by simp [ha, he])
    have hgne : g ⟨P, (hS P).mpr hp⟩ ≠ 0 := fun he => hGne (by simp [ha, he])
    rw [ha, MvPolynomial.totalDegree_mul_of_isDomain hgne hane]
    exact (hgpos ⟨P, (hS P).mpr hp⟩).trans_le (Nat.le_add_right _ _)
  have hFGpos : 0 < (F G).totalDegree := hFdeg G ▸ hGpos
  have hFGne : F G ≠ 0 := fun he => by simpa [he] using hFGpos
  obtain ⟨f, e, hsq, hdvd, hpow⟩ := exists_squarefree_dvd_pow_of_ne_zero hFGne
  refine ⟨f, hsq, ?_, ?_, ?_⟩
  · by_contra! hzero
    have heq : f.totalDegree = 0 := Nat.eq_zero_of_le_zero hzero
    obtain ⟨a, ha⟩ := hpow
    have hane : a ≠ 0 := fun he => (pow_ne_zero e hsq.ne_zero) (by simp [ha, he])
    have hpdeg : (f ^ e).totalDegree = 0 :=
      Nat.eq_zero_of_le_zero (by simpa [heq] using MvPolynomial.totalDegree_pow f e)
    rw [ha, MvPolynomial.totalDegree_mul_of_isDomain hFGne hane] at hpdeg
    omega
  · rw [Ideal.mem_radical_iff]
    obtain ⟨a, ha⟩ := hpow
    exact ⟨e, ha.symm ▸ Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem F hGmem)⟩
  · obtain ⟨a, ha⟩ := hdvd
    have hane : a ≠ 0 := fun he => hFGne (by simp [ha, he])
    have hle : f.totalDegree ≤ (F G).totalDegree := by
      rw [ha, MvPolynomial.totalDegree_mul_of_isDomain hsq.ne_zero hane]
      exact Nat.le_add_right _ _
    exact hle.trans ((hFdeg G).trans_le hGdeg)
