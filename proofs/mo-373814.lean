import OMAStatements.S_mo_373814

/- The crux. For every field k, natural number n ≥ 1, vertices j, r in Fin n,
and natural number p < j.val, the dual Koszul cochain complex is exact at
C^p, where C^p consists of families f indexed by p-element subsets S of
Fin n with f(S) homogeneous of degree r.val - (j.val - p) in k[X_a].
A negative homogeneous degree means the zero space. The differential
has (d f)(T) equal to the sum over a in T of X_a times f(T.erase a)
times (-1) to the number of b in T strictly below a. Exactness at p = 0
means injectivity, with zero incoming term. Complementing the indexing
subsets gives the deleting Koszul complex in total degree r.val + n - j.val.
-/

namespace OMA.BeilinsonProof
open scoped BigOperators

section Cube

variable {k ι : Type*} [Field k] [LinearOrder ι]

private def cubeSign (s : Finset ι) (a : ι) : k :=
  (-1) ^ (s.filter (· < a)).card

private noncomputable def cubeBoundary (w : ι → k) :
    (Finset ι →₀ k) →ₗ[k] (Finset ι →₀ k) :=
  Finsupp.linearCombination k fun s =>
    ∑ a ∈ s, Finsupp.single (s.erase a) (cubeSign s a * w a)

private noncomputable def cubeInsert (w : ι → k) (b : ι) :
    (Finset ι →₀ k) →ₗ[k] (Finset ι →₀ k) :=
  Finsupp.linearCombination k fun s =>
    if b ∈ s then 0 else Finsupp.single (insert b s) (w b)⁻¹

private lemma cubeBoundary_single (w : ι → k) (s : Finset ι) (c : k) :
    cubeBoundary w (Finsupp.single s c) =
      ∑ a ∈ s, Finsupp.single (s.erase a) (c * (cubeSign s a * w a)) := by
  rw [cubeBoundary, Finsupp.linearCombination_single, Finset.smul_sum]
  simp only [Finsupp.smul_single, smul_eq_mul]

private lemma cubeInsert_single (w : ι → k) (b : ι) (s : Finset ι) (c : k) :
    cubeInsert w b (Finsupp.single s c) =
      if b ∈ s then 0 else Finsupp.single (insert b s) (c * (w b)⁻¹) := by
  rw [cubeInsert, Finsupp.linearCombination_single]
  split_ifs <;> simp [Finsupp.smul_single]

private lemma cubeSign_min {s : Finset ι} {b : ι} (hb : ∀ a ∈ s, b ≤ a) :
    cubeSign (k := k) s b = 1 := by
  have hf : s.filter (· < b) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    exact fun a ha => not_lt_of_ge (hb a ha)
  simp [cubeSign, hf]

private lemma cubeSign_insert_of_lt {s : Finset ι} {a b : ι}
    (hb : b ∉ s) (hba : b < a) :
    cubeSign (k := k) (insert b s) a = -cubeSign s a := by
  have h : b ∉ s.filter (· < a) := fun hm => hb (Finset.mem_filter.mp hm).1
  rw [cubeSign, Finset.filter_insert, if_pos hba, Finset.card_insert_of_notMem h, pow_succ]
  simp [cubeSign]

private lemma cube_contraction_single (w : ι → k) {b : ι} (hw : w b ≠ 0)
    (s : Finset ι) (hb : ∀ a ∈ s, b ≤ a) (c : k) :
    cubeBoundary w (cubeInsert w b (Finsupp.single s c)) +
        cubeInsert w b (cubeBoundary w (Finsupp.single s c)) =
      Finsupp.single s c := by
  by_cases hbs : b ∈ s
  · rw [cubeInsert_single, if_pos hbs, map_zero, zero_add, cubeBoundary_single, map_sum]
    rw [Finset.sum_eq_single b]
    · rw [cubeInsert_single, if_neg (Finset.notMem_erase _ _), Finset.insert_erase hbs,
        cubeSign_min hb, one_mul, mul_assoc, mul_inv_cancel₀ hw, mul_one]
    · intro a ha hab
      rw [cubeInsert_single, if_pos (Finset.mem_erase.mpr ⟨Ne.symm hab, hbs⟩)]
    · exact fun h => (h hbs).elim
  · rw [cubeInsert_single, if_neg hbs, cubeBoundary_single, cubeBoundary_single, map_sum]
    rw [Finset.sum_insert hbs]
    have hb' : ∀ a ∈ insert b s, b ≤ a := by
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact le_rfl
      · exact hb a ha
    rw [cubeSign_min hb', Finset.erase_insert hbs, one_mul,
      mul_assoc, inv_mul_cancel₀ hw, mul_one]
    rw [add_assoc, add_eq_left]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro a ha
    have hba : b < a := lt_of_le_of_ne (hb a ha) (by
      intro e
      exact hbs (e ▸ ha))
    have hbe : b ∉ s.erase a := fun hm => hbs (Finset.mem_erase.mp hm).2
    rw [cubeSign_insert_of_lt hbs hba, Finset.erase_insert_of_ne hba.ne,
      cubeInsert_single, if_neg hbe]
    rw [← Finsupp.single_add]
    have hc : c * (w b)⁻¹ * (-cubeSign s a * w a) +
        c * (cubeSign s a * w a) * (w b)⁻¹ = 0 := by ring
    rw [hc, Finsupp.single_zero]

private lemma cube_contraction (w : ι → k) {b : ι} (hw : w b ≠ 0)
    (x : Finset ι →₀ k) (hb : ∀ s ∈ x.support, ∀ a ∈ s, b ≤ a) :
    cubeBoundary w (cubeInsert w b x) + cubeInsert w b (cubeBoundary w x) = x := by
  calc
    _ = ∑ s ∈ x.support,
        (cubeBoundary w (cubeInsert w b (Finsupp.single s (x s))) +
         cubeInsert w b (cubeBoundary w (Finsupp.single s (x s)))) := by
      rw [Finset.sum_add_distrib, ← map_sum, ← map_sum, ← map_sum, ← map_sum]
      change _ = cubeBoundary w (cubeInsert w b (x.sum Finsupp.single)) +
        cubeInsert w b (cubeBoundary w (x.sum Finsupp.single))
      rw [Finsupp.sum_single]
    _ = ∑ s ∈ x.support, Finsupp.single s (x s) :=
      Finset.sum_congr rfl fun s hs => cube_contraction_single w hw s (hb s hs) (x s)
    _ = x := Finsupp.sum_single x

private lemma cubeBoundary_supported (w : ι → k) {A B : Set (Finset ι)}
    {x : Finset ι →₀ k} (hx : x ∈ Finsupp.supported k k A)
    (h : ∀ s ∈ A, ∀ a ∈ s, s.erase a ∈ B) :
    cubeBoundary w x ∈ Finsupp.supported k k B := by
  rw [cubeBoundary, Finsupp.linearCombination_apply]
  apply Submodule.sum_mem
  intro s hs
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro a ha
  exact Finsupp.single_mem_supported k _ (h s ((Finsupp.mem_supported _ _).mp hx hs) a ha)

private lemma cubeInsert_supported (w : ι → k) (b : ι) {A B : Set (Finset ι)}
    {x : Finset ι →₀ k} (hx : x ∈ Finsupp.supported k k A)
    (h : ∀ s ∈ A, b ∉ s → insert b s ∈ B) :
    cubeInsert w b x ∈ Finsupp.supported k k B := by
  rw [cubeInsert, Finsupp.linearCombination_apply]
  apply Submodule.sum_mem
  intro s hs
  apply Submodule.smul_mem
  split_ifs with hb
  · exact Submodule.zero_mem _
  · exact Finsupp.single_mem_supported k _ (h s ((Finsupp.mem_supported _ _).mp hx hs) hb)

private lemma cubeBoundary_square_single (w : ι → k) (hw : ∀ b, w b ≠ 0)
    (s : Finset ι) (c : k) :
    cubeBoundary w (cubeBoundary w (Finsupp.single s c)) = 0 := by
  induction s using Finset.strongInductionOn generalizing c
  rename_i s ih
  by_cases hs : s.Nonempty
  · let b := s.min' hs
    have hb : b ∈ s := Finset.min'_mem s hs
    have hmin : ∀ a ∈ s, b ≤ a := fun a ha => Finset.min'_le s a ha
    let z := Finsupp.single (s.erase b) (c * w b)
    have hz : cubeInsert w b z = Finsupp.single s c := by
      rw [cubeInsert_single, if_neg (Finset.notMem_erase _ _), Finset.insert_erase hb,
        mul_assoc, mul_inv_cancel₀ (hw b), mul_one]
    have hzz : cubeBoundary w (cubeBoundary w z) = 0 :=
      ih _ (Finset.erase_ssubset hb) _
    have hzs : z ∈ Finsupp.supported k k {t | t ⊆ s} :=
      Finsupp.single_mem_supported k _ (Finset.erase_subset _ _)
    have hb1 := cube_contraction w (hw b) z
      (fun t ht a ha => hmin a ((Finsupp.mem_supported _ _).mp hzs ht ha))
    have hdxs := cubeBoundary_supported w hzs
      (B := {t | t ⊆ s}) (fun t ht a _ => (Finset.erase_subset a t).trans ht)
    have hb2 := cube_contraction w (hw b) (cubeBoundary w z)
      (fun t ht a ha => hmin a ((Finsupp.mem_supported _ _).mp hdxs ht ha))
    rw [hzz, map_zero, add_zero] at hb2
    rw [← hz]
    apply add_right_cancel (b := cubeBoundary w z)
    calc
      _ = cubeBoundary w (cubeBoundary w (cubeInsert w b z)) +
          cubeBoundary w (cubeInsert w b (cubeBoundary w z)) :=
        congrArg (fun t => cubeBoundary w (cubeBoundary w (cubeInsert w b z)) + t) hb2.symm
      _ = 0 + cubeBoundary w z := by rw [← map_add, hb1, zero_add]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, cubeBoundary_single]
    simp

private lemma cubeBoundary_square (w : ι → k) (hw : ∀ b, w b ≠ 0) (x : Finset ι →₀ k) :
    cubeBoundary w (cubeBoundary w x) = 0 := by
  have he : (cubeBoundary w).comp (cubeBoundary w) = 0 := by
    apply Finsupp.lhom_ext
    intro s c
    exact cubeBoundary_square_single w hw s c
  exact LinearMap.congr_fun he x

private lemma cube_exact (w : ι → k) (hw : ∀ b, w b ≠ 0) (Ω : Finset ι) (hΩ : Ω.Nonempty)
    (p : ℕ) (x : Finset ι →₀ k)
    (hx : x ∈ Finsupp.supported k k {s | s ⊆ Ω ∧ s.card = p})
    (hd : cubeBoundary w x = 0) :
    ∃ y ∈ Finsupp.supported k k {s | s ⊆ Ω ∧ s.card = p + 1}, cubeBoundary w y = x := by
  let b := Ω.min' hΩ
  have hb : b ∈ Ω := Finset.min'_mem Ω hΩ
  refine ⟨cubeInsert w b x, cubeInsert_supported w b hx ?_, ?_⟩
  · intro s hs hbs
    exact ⟨Finset.insert_subset hb hs.1, (Finset.card_insert_of_notMem hbs).trans
      (congrArg (· + 1) hs.2)⟩
  · have h := cube_contraction w (hw b) x
      (fun s hs a ha => Finset.min'_le Ω a (((Finsupp.mem_supported _ _).mp hx hs).1 ha))
    simpa [hd] using h


private abbrev StrandSpace (k ι : Type*) [Zero k] :=
  (ι →₀ ℕ) →₀ (Finset ι →₀ k)

private def StrandGraded (D q : ℕ) (x : StrandSpace k ι) : Prop :=
  ∀ β, x β ∈ Finsupp.supported k k {s | β.degree = D ∧ s ⊆ β.support ∧ s.card = q}

private noncomputable def strandsBoundary (w : ι → k) :
    StrandSpace k ι →ₗ[k] StrandSpace k ι :=
  Finsupp.mapRange.linearMap (cubeBoundary w)

private lemma strandsBoundary_apply (w : ι → k) (x : StrandSpace k ι) (β : ι →₀ ℕ) :
    strandsBoundary w x β = cubeBoundary w (x β) := rfl

private lemma strandsBoundary_square (w : ι → k) (hw : ∀ b, w b ≠ 0) (x : StrandSpace k ι) :
    strandsBoundary w (strandsBoundary w x) = 0 := by
  ext β s
  rw [strandsBoundary_apply, strandsBoundary_apply, cubeBoundary_square w hw]
  rfl

private lemma strandsBoundary_graded (w : ι → k) {D q : ℕ} {x : StrandSpace k ι}
    (hx : StrandGraded D (q + 1) x) : StrandGraded D q (strandsBoundary w x) := by
  intro β
  rw [strandsBoundary_apply]
  apply cubeBoundary_supported w (hx β)
  intro s hs a ha
  rcases hs with ⟨hβ, hs, hc⟩
  refine ⟨hβ, (Finset.erase_subset a s).trans hs, ?_⟩
  have := Finset.card_erase_add_one ha
  omega

private lemma strands_exact (w : ι → k) (hw : ∀ b, w b ≠ 0) {D q : ℕ} (hD : 0 < D)
    {x : StrandSpace k ι} (hx : StrandGraded D q x) (hd : strandsBoundary w x = 0) :
    ∃ y : StrandSpace k ι, StrandGraded D (q + 1) y ∧ strandsBoundary w y = x := by
  have hβD (β : ι →₀ ℕ) (hβ : β ∈ x.support) : β.degree = D := by
    have hxb : x β ≠ 0 := Finsupp.mem_support_iff.mp hβ
    obtain ⟨s, hs⟩ := Finsupp.support_nonempty_iff.mpr hxb
    exact ((Finsupp.mem_supported _ _).mp (hx β) hs).1
  have hnon (β : ι →₀ ℕ) (hβ : β ∈ x.support) : β.support.Nonempty := by
    apply Finsupp.support_nonempty_iff.mpr
    intro h
    have := hβD β hβ
    simp [h] at this
    omega
  let f (β : ι →₀ ℕ) := if hβ : β ∈ x.support then
    cubeInsert w (β.support.min' (hnon β hβ)) (x β) else 0
  let y : StrandSpace k ι := Finsupp.onFinset x.support f (by
    intro β hb
    by_contra h
    exact hb (dif_neg h))
  have hy (β : ι →₀ ℕ) : y β = f β := Finsupp.onFinset_apply
  refine ⟨y, ?_, ?_⟩
  · intro β
    rw [hy]
    unfold f
    split_ifs with hβ
    · apply cubeInsert_supported w _ (hx β)
      intro s hs hbs
      refine ⟨hs.1, Finset.insert_subset (Finset.min'_mem _ _) hs.2.1, ?_⟩
      rw [Finset.card_insert_of_notMem hbs, hs.2.2]
    · exact Submodule.zero_mem _
  · ext β s
    have hzero : cubeBoundary w (x β) = 0 := by
      change strandsBoundary w x β = 0
      rw [hd]
      rfl
    rw [strandsBoundary_apply, hy]
    unfold f
    split_ifs with hβ
    · have hh := cube_contraction w
        (hw (β.support.min' (hnon β hβ))) (x β)
        (fun t ht a ha => Finset.min'_le β.support a
          (((Finsupp.mem_supported _ _).mp (hx β) ht).2.1 ha))
      rw [hzero, map_zero, add_zero] at hh
      rw [hh]
    · rw [map_zero, Finsupp.notMem_support_iff.mp hβ]

private noncomputable def cubeExponent (s : Finset ι) : ι →₀ ℕ :=
  ∑ i ∈ s, Finsupp.single i 1

private lemma cubeExponent_apply (s : Finset ι) (i : ι) :
    cubeExponent s i = if i ∈ s then 1 else 0 := by
  simp [cubeExponent, Finsupp.single_apply, Finset.sum_ite_eq']

private lemma cubeExponent_degree (s : Finset ι) : (cubeExponent s).degree = s.card := by
  simp [cubeExponent, map_sum]

private lemma cubeExponent_erase {s : Finset ι} {i : ι} (hi : i ∈ s) :
    cubeExponent (s.erase i) + Finsupp.single i 1 = cubeExponent s :=
  Finset.sum_erase_add _ _ hi

private lemma le_add_cubeExponent (β : ι →₀ ℕ) (s : Finset ι) :
    s ⊆ (β + cubeExponent s).support := by
  intro i hi
  simp [Finsupp.mem_support_iff, cubeExponent_apply, hi]

private abbrev PolynomialSpace (k ι : Type*) [Zero k] :=
  (Finset ι × (ι →₀ ℕ)) →₀ k

private def PolynomialGraded (D q : ℕ) (x : PolynomialSpace k ι) : Prop :=
  x ∈ Finsupp.supported k k {t | t.1.card = q ∧ t.2.degree + q = D}

private noncomputable def weightIndex (t : Finset ι × (ι →₀ ℕ)) :
    (ι →₀ ℕ) × Finset ι :=
  (t.2 + cubeExponent t.1, t.1)

private lemma weightIndex_injective : Function.Injective (weightIndex (ι := ι)) := by
  rintro ⟨s, a⟩ ⟨t, b⟩ h
  have hst : s = t := congrArg Prod.snd h
  subst t
  have hab : a + cubeExponent s = b + cubeExponent s := congrArg Prod.fst h
  rw [add_right_cancel hab]

private noncomputable def unweightIndex (t : (ι →₀ ℕ) × Finset ι) :
    Finset ι × (ι →₀ ℕ) :=
  (t.2, t.1 - cubeExponent t.2)

private lemma weight_unweight (t : (ι →₀ ℕ) × Finset ι) (ht : t.2 ⊆ t.1.support) :
    weightIndex (unweightIndex t) = t := by
  rcases t with ⟨β, s⟩
  change s ⊆ β.support at ht
  have hle : cubeExponent s ≤ β := by
    intro i
    rw [cubeExponent_apply]
    split_ifs with hi
    · have := Finsupp.mem_support_iff.mp (ht hi)
      omega
    · exact Nat.zero_le _
  change (β - cubeExponent s + cubeExponent s, s) = (β, s)
  rw [tsub_add_cancel_of_le hle]

private noncomputable def toStrands : PolynomialSpace k ι →ₗ[k] StrandSpace k ι :=
  (Finsupp.curryLinearEquiv k).toLinearMap ∘ₗ Finsupp.lmapDomain k k weightIndex

private lemma toStrands_apply (x : PolynomialSpace k ι) (β : ι →₀ ℕ) (s : Finset ι) :
    toStrands x β s = Finsupp.mapDomain weightIndex x (β, s) := rfl

private lemma toStrands_single (t : Finset ι × (ι →₀ ℕ)) (c : k) :
    toStrands (Finsupp.single t c) =
      Finsupp.single (weightIndex t).1 (Finsupp.single t.1 c) := by
  change Finsupp.curry (Finsupp.mapDomain weightIndex (Finsupp.single t c)) = _
  rw [Finsupp.mapDomain_single, Finsupp.curry_single]
  rfl

private lemma toStrands_injective : Function.Injective (toStrands (k := k) (ι := ι)) :=
  (Finsupp.curryLinearEquiv k).injective.comp (Finsupp.mapDomain_injective weightIndex_injective)

private lemma toStrands_graded_iff (D q : ℕ) (x : PolynomialSpace k ι) :
    StrandGraded D q (toStrands x) ↔ PolynomialGraded D q x := by
  classical
  constructor
  · intro h
    apply (Finsupp.mem_supported _ _).mpr
    intro t ht
    obtain ⟨s, α⟩ := t
    have hs : s ∈ (toStrands x (α + cubeExponent s)).support := by
      rw [Finsupp.mem_support_iff, toStrands_apply]
      change Finsupp.mapDomain weightIndex x (weightIndex (s, α)) ≠ 0
      rw [Finsupp.mapDomain_apply weightIndex_injective]
      exact Finsupp.mem_support_iff.mp ht
    obtain ⟨hD, -, hq⟩ := (Finsupp.mem_supported _ _).mp (h _) hs
    refine ⟨hq, ?_⟩
    simpa [map_add, cubeExponent_degree, hq] using hD
  · intro h β
    apply (Finsupp.mem_supported _ _).mpr
    intro s hs
    have hmem : (β, s) ∈ (Finsupp.mapDomain weightIndex x).support := by
      rw [Finsupp.mem_support_iff, ← toStrands_apply]
      exact Finsupp.mem_support_iff.mp hs
    rw [Finsupp.mapDomain_support_of_injective weightIndex_injective] at hmem
    obtain ⟨⟨t, α⟩, ht, eq⟩ := Finset.mem_image.mp hmem
    change (α + cubeExponent t, t) = (β, s) at eq
    cases eq
    obtain ⟨hq, hD⟩ := (Finsupp.mem_supported _ _).mp h ht
    exact ⟨by simpa [map_add, cubeExponent_degree, hq] using hD,
      le_add_cubeExponent _ _, hq⟩

private lemma toStrands_exists {D q : ℕ} {y : StrandSpace k ι} (hy : StrandGraded D q y) :
    ∃ x : PolynomialSpace k ι, PolynomialGraded D q x ∧ toStrands x = y := by
  let original := (Finsupp.curryLinearEquiv k).symm y
  let x := Finsupp.mapDomain unweightIndex original
  have hxy : toStrands x = y := by
    apply (Finsupp.curryLinearEquiv k).symm.injective
    change Finsupp.uncurry (Finsupp.curry (Finsupp.mapDomain weightIndex x)) = original
    rw [Finsupp.uncurry_curry]
    change Finsupp.mapDomain weightIndex (Finsupp.mapDomain unweightIndex original) = original
    rw [← Finsupp.mapDomain_comp]
    refine (Finsupp.mapDomain_congr (g := id) ?_).trans Finsupp.mapDomain_id
    intro t ht
    apply weight_unweight
    have hs : t.2 ∈ (y t.1).support := by
      rw [Finsupp.mem_support_iff]
      have ht' := Finsupp.mem_support_iff.mp ht
      change y t.1 t.2 ≠ 0 at ht'
      exact ht'
    exact ((Finsupp.mem_supported _ _).mp (hy _) hs).2.1
  exact ⟨x, (toStrands_graded_iff _ _ _).mp (hxy ▸ hy), hxy⟩

private noncomputable def polynomialBoundary (w : ι → k) :
    PolynomialSpace k ι →ₗ[k] PolynomialSpace k ι :=
  Finsupp.linearCombination k fun t =>
    ∑ a ∈ t.1, Finsupp.single (t.1.erase a, t.2 + Finsupp.single a 1) (cubeSign t.1 a * w a)

private lemma polynomialBoundary_single (w : ι → k) (s : Finset ι) (α : ι →₀ ℕ) (c : k) :
    polynomialBoundary w (Finsupp.single (s, α) c) =
      ∑ a ∈ s, Finsupp.single (s.erase a, α + Finsupp.single a 1)
        (c * (cubeSign s a * w a)) := by
  rw [polynomialBoundary, Finsupp.linearCombination_single]
  simp only [Finset.smul_sum, Finsupp.smul_single, smul_eq_mul]

private lemma strandsBoundary_single (w : ι → k) (β : ι →₀ ℕ) (x : Finset ι →₀ k) :
    strandsBoundary w (Finsupp.single β x) = Finsupp.single β (cubeBoundary w x) := by
  change Finsupp.mapRange (cubeBoundary w) (map_zero (cubeBoundary w)) _ = _
  rw [Finsupp.mapRange_single]

private lemma toStrands_boundary (w : ι → k) (x : PolynomialSpace k ι) :
    toStrands (polynomialBoundary w x) = strandsBoundary w (toStrands x) := by
  have h : toStrands.comp (polynomialBoundary w) = (strandsBoundary w).comp toStrands := by
    apply Finsupp.lhom_ext
    rintro ⟨s, α⟩ c
    simp only [LinearMap.comp_apply, polynomialBoundary_single, map_sum, toStrands_single,
      strandsBoundary_single, cubeBoundary_single]
    change _ = (Finsupp.lsingle (R := k) (α + cubeExponent s)) (∑ a ∈ s, _)
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro a ha
    change Finsupp.single (α + Finsupp.single a 1 + cubeExponent (s.erase a))
      (Finsupp.single (s.erase a) (c * (cubeSign s a * w a))) =
      Finsupp.single (α + cubeExponent s) (Finsupp.single (s.erase a) (c * (cubeSign s a * w a)))
    rw [add_assoc, add_comm (Finsupp.single a 1), cubeExponent_erase ha]
  exact LinearMap.congr_fun h x

private lemma polynomialBoundary_square (w : ι → k) (hw : ∀ b, w b ≠ 0)
    (x : PolynomialSpace k ι) : polynomialBoundary w (polynomialBoundary w x) = 0 :=
  toStrands_injective (by simp only [toStrands_boundary, strandsBoundary_square w hw, map_zero])

private lemma polynomialBoundary_graded (w : ι → k) {D q : ℕ} {x : PolynomialSpace k ι}
    (hx : PolynomialGraded D (q + 1) x) : PolynomialGraded D q (polynomialBoundary w x) := by
  rw [← toStrands_graded_iff, toStrands_boundary]
  exact strandsBoundary_graded w ((toStrands_graded_iff _ _ _).mpr hx)

private lemma polynomial_exact (w : ι → k) (hw : ∀ b, w b ≠ 0) {D q : ℕ} (hD : 0 < D)
    {x : PolynomialSpace k ι} (hx : PolynomialGraded D q x) (hd : polynomialBoundary w x = 0) :
    ∃ y : PolynomialSpace k ι, PolynomialGraded D (q + 1) y ∧ polynomialBoundary w y = x := by
  have h : strandsBoundary w (toStrands x) = 0 := by rw [← toStrands_boundary, hd, map_zero]
  obtain ⟨z, hzg, hzd⟩ := strands_exact w hw hD ((toStrands_graded_iff _ _ _).mpr hx) h
  obtain ⟨y, hyg, rfl⟩ := toStrands_exists hzg
  exact ⟨y, hyg, toStrands_injective (by rw [toStrands_boundary, hzd])⟩

section Family

variable [Fintype ι]

private noncomputable def asFamily :
    PolynomialSpace k ι ≃ₗ[k] (Finset ι → MvPolynomial ι k) :=
  (Finsupp.curryLinearEquiv k).trans
    ((Finsupp.linearEquivFunOnFinite k ((ι →₀ ℕ) →₀ k) (Finset ι)).trans
      (LinearEquiv.piCongrRight fun _ => (AddMonoidAlgebra.coeffLinearEquiv k).symm))

private lemma asFamily_coeff (x : PolynomialSpace k ι) (s : Finset ι) (α : ι →₀ ℕ) :
    MvPolynomial.coeff α (asFamily x s) = x (s, α) := rfl

private lemma asFamily_single (s : Finset ι) (α : ι →₀ ℕ) (c : k) :
    asFamily (Finsupp.single (s, α) c) = Pi.single s (MvPolynomial.monomial α c) := by
  ext t β : 2
  rw [asFamily_coeff]
  by_cases h : t = s
  · subst t
    simp [MvPolynomial.coeff_monomial, Finsupp.single_apply, eq_comm]
  · rw [Pi.single_eq_of_ne h, MvPolynomial.coeff_zero, Finsupp.single_eq_of_ne]
    exact fun h' => h (congrArg Prod.fst h')

private noncomputable def familyBoundaryAt (w : ι → k) (t : Finset ι) :
    (Finset ι → MvPolynomial ι k) →ₗ[k] MvPolynomial ι k :=
  ∑ s, ∑ a ∈ s, if s.erase a = t then
    (cubeSign (k := k) s a * w a) •
      (LinearMap.mulLeft k (MvPolynomial.X a)).comp (LinearMap.proj s)
    else 0

private noncomputable def familyBoundary (w : ι → k) :
    (Finset ι → MvPolynomial ι k) →ₗ[k] (Finset ι → MvPolynomial ι k) :=
  LinearMap.pi (familyBoundaryAt w)

private lemma familyBoundary_apply (w : ι → k)
    (f : Finset ι → MvPolynomial ι k) (t : Finset ι) :
    familyBoundary w f t =
      ∑ s, ∑ a ∈ s, if s.erase a = t then
        (cubeSign (k := k) s a * w a) • (MvPolynomial.X a * f s) else 0 := by
  change familyBoundaryAt w t f = _
  simp only [familyBoundaryAt, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro s hs
  apply Finset.sum_congr rfl
  intro a ha
  split_ifs <;> rfl

private lemma asFamily_boundary (w : ι → k) (x : PolynomialSpace k ι) :
    asFamily (polynomialBoundary w x) = familyBoundary w (asFamily x) := by
  have h : (asFamily (k := k) (ι := ι)).toLinearMap.comp (polynomialBoundary w) =
      (familyBoundary w).comp asFamily.toLinearMap := by
    apply Finsupp.lhom_ext
    rintro ⟨s, α⟩ c
    ext t : 1
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, polynomialBoundary_single,
      map_sum, asFamily_single, Finset.sum_apply, familyBoundary_apply]
    rw [Finset.sum_eq_single s]
    · apply Finset.sum_congr rfl
      intro a ha
      by_cases hst : s.erase a = t
      · subst t
        have hX : MvPolynomial.X a * MvPolynomial.monomial α c =
            MvPolynomial.monomial (Finsupp.single a 1 + α) c := by
          rw [MvPolynomial.monomial_single_add, pow_one]
        rw [if_pos rfl, Pi.single_eq_same, Pi.single_eq_same, hX, MvPolynomial.smul_monomial,
          add_comm α (Finsupp.single a 1), mul_comm c, smul_eq_mul]
      · rw [if_neg hst, Pi.single_eq_of_ne (Ne.symm hst)]
    · intro s' hmem hs'
      apply Finset.sum_eq_zero
      intro a ha
      rw [Pi.single_eq_of_ne hs']
      split_ifs <;> simp
    · exact fun h => (h (Finset.mem_univ _)).elim
  exact LinearMap.congr_fun h x

private def FamilyGraded (D q : ℕ) (f : Finset ι → MvPolynomial ι k) : Prop :=
  ∀ s α, MvPolynomial.coeff α (f s) ≠ 0 → s.card = q ∧ α.degree + q = D

private lemma asFamily_graded_iff (D q : ℕ) (x : PolynomialSpace k ι) :
    FamilyGraded D q (asFamily x) ↔ PolynomialGraded D q x := by
  constructor
  · intro h
    apply (Finsupp.mem_supported _ _).mpr
    rintro ⟨s, α⟩ hs
    apply h s α
    rw [asFamily_coeff]
    exact Finsupp.mem_support_iff.mp hs
  · intro h s α hs
    exact (Finsupp.mem_supported _ _).mp h (Finsupp.mem_support_iff.mpr hs :
      (s, α) ∈ x.support)

private lemma familyBoundary_square (w : ι → k) (hw : ∀ b, w b ≠ 0)
    (f : Finset ι → MvPolynomial ι k) : familyBoundary w (familyBoundary w f) = 0 := by
  obtain ⟨x, rfl⟩ := asFamily.surjective f
  rw [← asFamily_boundary, ← asFamily_boundary, polynomialBoundary_square w hw, map_zero]

private lemma familyBoundary_graded (w : ι → k) {D q : ℕ} {f : Finset ι → MvPolynomial ι k}
    (hf : FamilyGraded D (q + 1) f) : FamilyGraded D q (familyBoundary w f) := by
  obtain ⟨x, rfl⟩ := asFamily.surjective f
  rw [← asFamily_boundary, asFamily_graded_iff]
  exact polynomialBoundary_graded w ((asFamily_graded_iff _ _ _).mp hf)

private lemma family_exact (w : ι → k) (hw : ∀ b, w b ≠ 0) {D q : ℕ} (hD : 0 < D)
    {f : Finset ι → MvPolynomial ι k} (hf : FamilyGraded D q f) (hd : familyBoundary w f = 0) :
    ∃ g : Finset ι → MvPolynomial ι k, FamilyGraded D (q + 1) g ∧ familyBoundary w g = f := by
  obtain ⟨x, rfl⟩ := asFamily.surjective f
  have hx : polynomialBoundary w x = 0 := asFamily.injective (by
    rw [asFamily_boundary, hd, map_zero])
  obtain ⟨y, hyg, hyd⟩ := polynomial_exact w hw hD ((asFamily_graded_iff _ _ _).mp hf) hx
  exact ⟨asFamily y, (asFamily_graded_iff _ _ _).mpr hyg, by rw [← asFamily_boundary, hyd]⟩

end Family

end Cube
end OMA.BeilinsonProof

namespace OMA.BeilinsonProof

open CategoryTheory CategoryTheory.Abelian
open OMA.S_mo_373814
open MulOpposite
open scoped BigOperators

universe u

section Grids

variable {R : Type u} [Ring R] {ι : Type} [Fintype ι] [DecidableEq ι]

private def grid (e : R) (q : ℕ) : Submodule R (Finset ι → R) :=
  Submodule.pi Set.univ fun s =>
    if s.card = q then (LinearMap.mulRight R e - LinearMap.id).ker else ⊥

private lemma grid_mem_iff (e : R) (q : ℕ) (x : Finset ι → R) :
    x ∈ grid e q ↔ (∀ s, x s * e = x s) ∧ ∀ s, s.card ≠ q → x s = 0 := by
  simp only [grid, Submodule.mem_pi, Set.mem_univ, true_implies]
  constructor
  · intro h
    constructor
    · intro s
      specialize h s
      split_ifs at h with hs
      · simpa [LinearMap.mem_ker, sub_eq_zero] using h
      · have hx : x s = 0 := h
        simp [hx]
    · intro s hs
      simpa [hs] using h s
  · rintro ⟨h₁, h₂⟩ s
    split_ifs with hs
    · simpa [LinearMap.mem_ker, sub_eq_zero] using h₁ s
    · simpa using h₂ s hs

private lemma grid_mul_self {e : R} {q : ℕ} (x : grid (ι := ι) e q) (s : Finset ι) :
    x.val s * e = x.val s :=
  ((grid_mem_iff _ _ _).mp x.property).1 s

private lemma grid_apply_of_ne {e : R} {q : ℕ} (x : grid (ι := ι) e q)
    {s : Finset ι} (hs : s.card ≠ q) : x.val s = 0 :=
  ((grid_mem_iff _ _ _).mp x.property).2 s hs

private noncomputable def gridProjector (e : R) (q : ℕ) (he : e * e = e) :
    (Finset ι → R) →ₗ[R] grid (ι := ι) e q :=
  (LinearMap.pi fun s => if s.card = q then (LinearMap.mulRight R e).comp (LinearMap.proj s)
    else 0).codRestrict _ fun x => by
      apply (grid_mem_iff _ _ _).mpr
      constructor
      · intro s
        by_cases hs : s.card = q <;> simp [hs, mul_assoc, he]
      · intro s hs
        simp [hs]

private lemma gridProjector_subtype (e : R) (q : ℕ) (he : e * e = e) (x : grid (ι := ι) e q) :
    gridProjector (ι := ι) e q he x.val = x := by
  apply Subtype.ext
  funext s
  change (if s.card = q then ((LinearMap.mulRight R e).comp (LinearMap.proj s)) else 0) x.val = x.val s
  by_cases hs : s.card = q
  · simpa [hs] using grid_mul_self x s
  · simpa [hs] using (grid_apply_of_ne x hs).symm

private lemma grid_projective (e : R) (q : ℕ) (he : e * e = e) :
    Projective (ModuleCat.of R (grid (ι := ι) e q)) := by
  let E : Retract (ModuleCat.of R (grid (ι := ι) e q)) (ModuleCat.of R (Finset ι → R)) :=
    ⟨ModuleCat.ofHom (grid e q).subtype, ModuleCat.ofHom (gridProjector e q he),
      ModuleCat.hom_ext (LinearMap.ext (gridProjector_subtype e q he))⟩
  exact E.projective

private lemma grid_finite (e : R) (q : ℕ) (he : e * e = e) :
    Module.Finite R (grid (ι := ι) e q) :=
  Module.Finite.of_surjective (gridProjector e q he) fun x => ⟨x.val, gridProjector_subtype e q he x⟩

private noncomputable def gridBoundaryAt (a : Finset ι → ι → R) (t : Finset ι) :
    (Finset ι → R) →ₗ[R] R :=
  ∑ s, ∑ b ∈ s, if s.erase b = t then (LinearMap.mulRight R (a s b)).comp (LinearMap.proj s) else 0

private noncomputable def gridBoundary (a : Finset ι → ι → R) :
    (Finset ι → R) →ₗ[R] (Finset ι → R) :=
  LinearMap.pi (gridBoundaryAt a)

private lemma gridBoundary_apply (a : Finset ι → ι → R) (x : Finset ι → R) (t : Finset ι) :
    gridBoundary a x t = ∑ s, ∑ b ∈ s, if s.erase b = t then x s * a s b else 0 := by
  change gridBoundaryAt a t x = _
  simp only [gridBoundaryAt, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro s hs
  apply Finset.sum_congr rfl
  intro b hb
  split_ifs <;> rfl

private noncomputable def gridDifferential (e e' : R) (q : ℕ) (a : Finset ι → ι → R)
    (ha : ∀ s b, a s b * e' = a s b) : grid (ι := ι) e (q + 1) →ₗ[R] grid (ι := ι) e' q :=
  ((gridBoundary a).comp (grid e (q + 1)).subtype).codRestrict _ fun x => by
    apply (grid_mem_iff _ _ _).mpr
    constructor
    · intro t
      change gridBoundary a x.val t * e' = gridBoundary a x.val t
      simp only [gridBoundary_apply, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro s hs
      apply Finset.sum_congr rfl
      intro b hb
      split_ifs <;> simp [mul_assoc, ha]
    · intro t ht
      change gridBoundary a x.val t = 0
      rw [gridBoundary_apply]
      apply Finset.sum_eq_zero
      intro s hs
      apply Finset.sum_eq_zero
      intro b hb
      split_ifs with h
      · have hq : s.card ≠ q + 1 := by
          have := Finset.card_erase_add_one hb
          rw [h] at this
          omega
        rw [grid_apply_of_ne x hq, zero_mul]
      · rfl

end Grids

section Entries

variable {k : Type u} [Field k] {n : ℕ}

private abbrev Poly (k : Type u) [Field k] (n : ℕ) := MvPolynomial (Fin n) k

private noncomputable def entry (i j : Fin n) (hij : i ≤ j) (f : Poly k n)
    (hf : f.IsHomogeneous (j.val - i.val)) : Beilinson k n :=
  ⟨Matrix.single i j f, by
    constructor
    · intro r s hrs
      apply Matrix.single_apply_of_ne
      rintro ⟨rfl, rfl⟩
      exact (not_lt_of_ge hij) hrs
    · intro r s
      by_cases h : i = r ∧ j = s
      · obtain ⟨rfl, rfl⟩ := h
        simpa using hf
      · rw [Matrix.single_apply_of_ne i j f r s h]
        exact MvPolynomial.isHomogeneous_zero _ _ _⟩

private noncomputable def vertexIdempotent (i : Fin n) : Beilinson k n :=
  entry i i le_rfl 1 (by simpa using MvPolynomial.isHomogeneous_one (σ := Fin n) k)

private lemma vertexIdempotent_mul (i : Fin n) :
    (vertexIdempotent (k := k) i) * vertexIdempotent i = vertexIdempotent i := by
  apply Subtype.ext
  change Matrix.single i i (1 : Poly k n) * Matrix.single i i 1 = Matrix.single i i 1
  rw [Matrix.single_mul_single_same, mul_one]

private lemma op_vertexIdempotent_mul (i : Fin n) :
    op (vertexIdempotent (k := k) i) * op (vertexIdempotent i) = op (vertexIdempotent i) := by
  rw [← op_mul, vertexIdempotent_mul]

private lemma entry_mul_vertex (i j : Fin n) (hij : i ≤ j) (f : Poly k n)
    (hf : f.IsHomogeneous (j.val - i.val)) :
    entry i j hij f hf * vertexIdempotent j = entry i j hij f hf := by
  apply Subtype.ext
  change Matrix.single i j f * Matrix.single j j 1 = Matrix.single i j f
  rw [Matrix.single_mul_single_same, mul_one]

private lemma vertex_mul_entry (i j : Fin n) (hij : i ≤ j) (f : Poly k n)
    (hf : f.IsHomogeneous (j.val - i.val)) :
    vertexIdempotent i * entry i j hij f hf = entry i j hij f hf := by
  apply Subtype.ext
  change Matrix.single i i 1 * Matrix.single i j f = Matrix.single i j f
  rw [Matrix.single_mul_single_same, one_mul]

private lemma entry_left_apply (a : Beilinson k n) (i j : Fin n) (hij : i ≤ j) (f : Poly k n)
    (hf : f.IsHomogeneous (j.val - i.val)) (r : Fin n) :
    (a * entry i j hij f hf).val r j = a.val r i * f :=
  Matrix.mul_single_apply_same f i j r a.val

private lemma entry_right_apply (a : Beilinson k n) (i j : Fin n) (hij : i ≤ j) (f : Poly k n)
    (hf : f.IsHomogeneous (j.val - i.val)) (r : Fin n) :
    (entry i j hij f hf * a).val i r = f * a.val j r :=
  Matrix.single_mul_apply_same f i j r a.val

private lemma vertex_left_ext {c : Fin n} {a b : Beilinson k n}
    (ha : a * vertexIdempotent c = a) (hb : b * vertexIdempotent c = b)
    (h : ∀ r, a.val r c = b.val r c) : a = b := by
  apply Subtype.ext
  apply Matrix.ext
  intro r s
  by_cases hs : s = c
  · subst s
    exact h r
  · have ha' := congrArg (fun x : Beilinson k n => x.val r s) ha
    have hb' := congrArg (fun x : Beilinson k n => x.val r s) hb
    change (a.val * Matrix.single c c (1 : Poly k n)) r s = a.val r s at ha'
    change (b.val * Matrix.single c c (1 : Poly k n)) r s = b.val r s at hb'
    rw [Matrix.mul_single_apply_of_ne 1 c c r s hs] at ha' hb'
    rw [← ha', ← hb']

private lemma vertex_right_ext {c : Fin n} {a b : (Beilinson k n)ᵐᵒᵖ}
    (ha : a * op (vertexIdempotent c) = a) (hb : b * op (vertexIdempotent c) = b)
    (h : ∀ r, (unop a).val c r = (unop b).val c r) : a = b := by
  apply unop_injective
  apply Subtype.ext
  apply Matrix.ext
  intro r s
  by_cases hr : r = c
  · subst r
    exact h s
  · have ha' := congrArg (fun x : (Beilinson k n)ᵐᵒᵖ => (unop x).val r s) ha
    have hb' := congrArg (fun x : (Beilinson k n)ᵐᵒᵖ => (unop x).val r s) hb
    change (Matrix.single c c (1 : Poly k n) * (unop a).val) r s = (unop a).val r s at ha'
    change (Matrix.single c c (1 : Poly k n) * (unop b).val) r s = (unop b).val r s at hb'
    rw [Matrix.single_mul_apply_of_ne 1 c c r s hr] at ha' hb'
    rw [← ha', ← hb']

end Entries

end OMA.BeilinsonProof

namespace OMA.BeilinsonProof
open CategoryTheory CategoryTheory.Abelian
open OMA.S_mo_373814
open MulOpposite
open scoped BigOperators
universe u

section Coordinates

variable {k : Type u} [Field k] {n : ℕ}

private lemma poly_homogeneous_iff {f : Poly k n} {m : ℕ} :
    f.IsHomogeneous m ↔ ∀ α, MvPolynomial.coeff α f ≠ 0 → α.degree = m := by
  simp only [MvPolynomial.IsHomogeneous, MvPolynomial.IsWeightedHomogeneous,
    Finsupp.degree_eq_weight_one]
  rfl

private lemma poly_eq_zero {f : Poly k n}
    (h : ∀ α, MvPolynomial.coeff α f ≠ 0 → False) : f = 0 := by
  apply MvPolynomial.ext
  intro α
  rw [MvPolynomial.coeff_zero]
  by_contra hh
  exact h α hh

private noncomputable abbrev LeftGrid (k : Type u) [Field k] {n : ℕ} (c : Fin n) (q : ℕ) :=
  grid (ι := Fin n) (vertexIdempotent (k := k) c) q

private noncomputable abbrev RightGrid (k : Type u) [Field k] {n : ℕ} (c : Fin n) (q : ℕ) :=
  grid (ι := Fin n) (op (vertexIdempotent (k := k) c)) q

private noncomputable def leftRead {c : Fin n} {q : ℕ} (x : LeftGrid k c q) (r : Fin n)
    (s : Finset (Fin n)) : Poly k n :=
  (x.val s).val r c

private noncomputable def rightRead {c : Fin n} {q : ℕ} (x : RightGrid k c q) (r : Fin n)
    (s : Finset (Fin n)) : Poly k n :=
  (unop (x.val s)).val c r

private lemma leftRead_graded {c : Fin n} {q : ℕ} (x : LeftGrid k c q) (r : Fin n)
    (s : Finset (Fin n)) (α : Fin n →₀ ℕ)
    (h : MvPolynomial.coeff α (leftRead x r s) ≠ 0) :
    s.card = q ∧ r.val + α.degree = c.val := by
  have hs : s.card = q := by
    by_contra hn
    exact h (by simp [leftRead, grid_apply_of_ne x hn])
  have hrc : r ≤ c := by
    by_contra hn
    exact h (by rw [leftRead, (x.val s).property.1 r c (lt_of_not_ge hn), MvPolynomial.coeff_zero])
  have he := poly_homogeneous_iff.mp ((x.val s).property.2 r c) α h
  exact ⟨hs, by have : r.val ≤ c.val := hrc; omega⟩

private lemma rightRead_graded {c : Fin n} {q : ℕ} (x : RightGrid k c q) (r : Fin n)
    (s : Finset (Fin n)) (α : Fin n →₀ ℕ)
    (h : MvPolynomial.coeff α (rightRead x r s) ≠ 0) :
    s.card = q ∧ c.val + α.degree = r.val := by
  have hs : s.card = q := by
    by_contra hn
    exact h (by simp [rightRead, grid_apply_of_ne x hn])
  have hcr : c ≤ r := by
    by_contra hn
    exact h (by rw [rightRead, (unop (x.val s)).property.1 c r (lt_of_not_ge hn),
      MvPolynomial.coeff_zero])
  have he := poly_homogeneous_iff.mp ((unop (x.val s)).property.2 c r) α h
  exact ⟨hs, by have : c.val ≤ r.val := hcr; omega⟩

private lemma leftRead_injective {c : Fin n} {q : ℕ} :
    Function.Injective (leftRead (k := k) (c := c) (q := q)) := by
  intro x y h
  apply Subtype.ext
  funext s
  exact vertex_left_ext (grid_mul_self x s) (grid_mul_self y s)
    (fun r => congrFun (congrFun h r) s)

private lemma rightRead_injective {c : Fin n} {q : ℕ} :
    Function.Injective (rightRead (k := k) (c := c) (q := q)) := by
  intro x y h
  apply Subtype.ext
  funext s
  exact vertex_right_ext (grid_mul_self x s) (grid_mul_self y s)
    (fun r => congrFun (congrFun h r) s)

private noncomputable def leftColumn (c : Fin n) (f : Fin n → Poly k n)
    (hf : ∀ r α, MvPolynomial.coeff α (f r) ≠ 0 → r.val + α.degree = c.val) :
    Beilinson k n :=
  ⟨Matrix.of fun r s => if s = c then f r else 0, by
    constructor
    · intro r s h
      change (if s = c then f r else 0) = 0
      split_ifs with hs
      · subst s
        exact poly_eq_zero fun α ha => by
          have := hf r α ha
          have : c.val < r.val := h
          omega
      · rfl
    · intro r s
      change (if s = c then f r else 0).IsHomogeneous _
      split_ifs with hs
      · subst s
        exact poly_homogeneous_iff.mpr fun α ha => by
          have := hf r α ha
          omega
      · exact MvPolynomial.isHomogeneous_zero _ _ _⟩

private noncomputable def rightRow (c : Fin n) (f : Fin n → Poly k n)
    (hf : ∀ r α, MvPolynomial.coeff α (f r) ≠ 0 → c.val + α.degree = r.val) :
    Beilinson k n :=
  ⟨Matrix.of fun r s => if r = c then f s else 0, by
    constructor
    · intro r s h
      change (if r = c then f s else 0) = 0
      split_ifs with hr
      · subst r
        exact poly_eq_zero fun α ha => by
          have := hf s α ha
          have : s.val < c.val := h
          omega
      · rfl
    · intro r s
      change (if r = c then f s else 0).IsHomogeneous _
      split_ifs with hr
      · subst r
        exact poly_homogeneous_iff.mpr fun α ha => by
          have := hf s α ha
          omega
      · exact MvPolynomial.isHomogeneous_zero _ _ _⟩

private lemma leftColumn_mul (c : Fin n) (f : Fin n → Poly k n)
    (hf : ∀ r α, MvPolynomial.coeff α (f r) ≠ 0 → r.val + α.degree = c.val) :
    leftColumn c f hf * vertexIdempotent c = leftColumn c f hf := by
  apply Subtype.ext
  apply Matrix.ext
  intro r s
  change ((leftColumn c f hf).val * Matrix.single c c (1 : Poly k n)) r s =
    (if s = c then f r else 0)
  split_ifs with hs
  · subst s
    rw [Matrix.mul_single_apply_same, mul_one]
    change (if c = c then f r else 0) = f r
    simp
  · rw [Matrix.mul_single_apply_of_ne 1 c c r s hs]

private lemma rightRow_mul (c : Fin n) (f : Fin n → Poly k n)
    (hf : ∀ r α, MvPolynomial.coeff α (f r) ≠ 0 → c.val + α.degree = r.val) :
    vertexIdempotent c * rightRow c f hf = rightRow c f hf := by
  apply Subtype.ext
  apply Matrix.ext
  intro r s
  change (Matrix.single c c (1 : Poly k n) * (rightRow c f hf).val) r s =
    (if r = c then f s else 0)
  split_ifs with hr
  · subst r
    rw [Matrix.single_mul_apply_same, one_mul]
    change (if c = c then f s else 0) = f s
    simp
  · rw [Matrix.single_mul_apply_of_ne 1 c c r s hr]

private noncomputable def leftWrite (c : Fin n) (q : ℕ)
    (f : Fin n → Finset (Fin n) → Poly k n)
    (hf : ∀ r s α, MvPolynomial.coeff α (f r s) ≠ 0 → s.card = q ∧ r.val + α.degree = c.val) :
    LeftGrid k c q :=
  ⟨fun s => leftColumn c (fun r => f r s) (fun r α h => (hf r s α h).2),
    (grid_mem_iff _ _ _).mpr ⟨fun _ => leftColumn_mul _ _ _, fun s hs => by
      apply Subtype.ext
      apply Matrix.ext
      intro r t
      change (if t = c then f r s else 0) = 0
      split_ifs
      · exact poly_eq_zero (fun α h => hs (hf r s α h).1)
      · rfl⟩⟩

private noncomputable def rightWrite (c : Fin n) (q : ℕ)
    (f : Fin n → Finset (Fin n) → Poly k n)
    (hf : ∀ r s α, MvPolynomial.coeff α (f r s) ≠ 0 → s.card = q ∧ c.val + α.degree = r.val) :
    RightGrid k c q :=
  ⟨fun s => op (rightRow c (fun r => f r s) (fun r α h => (hf r s α h).2)),
    (grid_mem_iff _ _ _).mpr ⟨fun _ => congrArg op (rightRow_mul _ _ _), fun s hs => by
      apply unop_injective
      apply Subtype.ext
      apply Matrix.ext
      intro t r
      change (if t = c then f r s else 0) = 0
      split_ifs
      · exact poly_eq_zero (fun α h => hs (hf r s α h).1)
      · rfl⟩⟩

private lemma leftRead_write (c : Fin n) (q : ℕ)
    (f : Fin n → Finset (Fin n) → Poly k n)
    (hf : ∀ r s α, MvPolynomial.coeff α (f r s) ≠ 0 → s.card = q ∧ r.val + α.degree = c.val) :
    leftRead (leftWrite c q f hf) = f := by
  funext r s
  change (if c = c then f r s else 0) = f r s
  simp

private lemma rightRead_write (c : Fin n) (q : ℕ)
    (f : Fin n → Finset (Fin n) → Poly k n)
    (hf : ∀ r s α, MvPolynomial.coeff α (f r s) ≠ 0 → s.card = q ∧ c.val + α.degree = r.val) :
    rightRead (rightWrite c q f hf) = f := by
  funext r s
  change (if c = c then f r s else 0) = f r s
  simp

end Coordinates

end OMA.BeilinsonProof

namespace OMA.BeilinsonProof
open CategoryTheory CategoryTheory.Abelian
open OMA.S_mo_373814 MulOpposite
open scoped BigOperators
universe u

section Differentials

variable {k : Type u} [Field k] {n : ℕ}

private lemma step_le {i j : Fin n} (h : j.val = i.val + 1) : i ≤ j := by
  change i.val ≤ j.val
  omega

private lemma arrow_homogeneous {i j : Fin n} (h : j.val = i.val + 1) (a : Fin n) (b : k) :
    (MvPolynomial.C b * MvPolynomial.X a).IsHomogeneous (j.val - i.val) := by
  rw [show j.val - i.val = 1 by omega]
  exact MvPolynomial.isHomogeneous_C_mul_X b a

private noncomputable def arrow (i j : Fin n) (h : j.val = i.val + 1) (a : Fin n) (b : k) :
    Beilinson k n :=
  entry i j (step_le h) (MvPolynomial.C b * MvPolynomial.X a) (arrow_homogeneous h a b)

private noncomputable def leftD (i j : Fin n) (h : j.val = i.val + 1) (q : ℕ) (w : Fin n → k) :
    LeftGrid k i (q + 1) →ₗ[Beilinson k n] LeftGrid k j q :=
  gridDifferential _ _ q (fun s a => arrow i j h a (cubeSign s a * w a))
    (fun s a => entry_mul_vertex _ _ _ _ _)

private noncomputable def rightD (i j : Fin n) (h : j.val = i.val + 1) (q : ℕ) (w : Fin n → k) :
    RightGrid k j (q + 1) →ₗ[(Beilinson k n)ᵐᵒᵖ] RightGrid k i q :=
  gridDifferential _ _ q (fun s a => op (arrow i j h a (cubeSign s a * w a)))
    (fun s a => congrArg op (vertex_mul_entry _ _ _ _ _))

private noncomputable def atEntry (r c : Fin n) : Beilinson k n →+ Poly k n where
  toFun x := x.val r c
  map_zero' := rfl
  map_add' _ _ := rfl

private noncomputable def atOpEntry (r c : Fin n) : (Beilinson k n)ᵐᵒᵖ →+ Poly k n where
  toFun x := (unop x).val r c
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma leftRead_d (i j : Fin n) (h : j.val = i.val + 1) (q : ℕ) (w : Fin n → k)
    (x : LeftGrid k i (q + 1)) (r : Fin n) :
    leftRead (leftD i j h q w x) r = familyBoundary w (leftRead x r) := by
  funext t
  change atEntry r j (gridBoundary (fun s a => arrow i j h a (cubeSign s a * w a)) x.val t) = _
  simp only [gridBoundary_apply, familyBoundary_apply, map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  apply Finset.sum_congr rfl
  intro a ha
  split_ifs
  · change ((x.val s) * entry i j _ _ _).val r j = _
    rw [entry_left_apply]
    simp only [leftRead, MvPolynomial.smul_eq_C_mul]
    ac_rfl
  · exact map_zero _

private lemma rightRead_d (i j : Fin n) (h : j.val = i.val + 1) (q : ℕ) (w : Fin n → k)
    (x : RightGrid k j (q + 1)) (r : Fin n) :
    rightRead (rightD i j h q w x) r = familyBoundary w (rightRead x r) := by
  funext t
  change atOpEntry i r (gridBoundary (fun s a => op (arrow i j h a (cubeSign s a * w a))) x.val t) = _
  simp only [gridBoundary_apply, familyBoundary_apply, map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  apply Finset.sum_congr rfl
  intro a ha
  split_ifs
  · change (arrow i j h a (cubeSign s a * w a) * unop (x.val s)).val i r = _
    unfold arrow
    rw [entry_right_apply]
    simp only [rightRead, MvPolynomial.smul_eq_C_mul, mul_assoc]
  · exact map_zero _

private lemma leftRead_zero (c : Fin n) (q : ℕ) :
    leftRead (0 : LeftGrid k c q) = 0 := rfl

private lemma rightRead_zero (c : Fin n) (q : ℕ) :
    rightRead (0 : RightGrid k c q) = 0 := rfl

private lemma left_square (i j l : Fin n) (hij : j.val = i.val + 1)
    (hjl : l.val = j.val + 1) (q : ℕ) (w : Fin n → k) (hw : ∀ a, w a ≠ 0)
    (x : LeftGrid k i (q + 2)) :
    leftD j l hjl q w (leftD i j hij (q + 1) w x) = 0 := by
  apply leftRead_injective
  funext r
  rw [leftRead_d, leftRead_d, familyBoundary_square w hw, leftRead_zero]
  rfl

private lemma right_square (i j l : Fin n) (hij : j.val = i.val + 1)
    (hjl : l.val = j.val + 1) (q : ℕ) (w : Fin n → k) (hw : ∀ a, w a ≠ 0)
    (x : RightGrid k l (q + 2)) :
    rightD i j hij q w (rightD j l hjl (q + 1) w x) = 0 := by
  apply rightRead_injective
  funext r
  rw [rightRead_d, rightRead_d, familyBoundary_square w hw, rightRead_zero]
  rfl

private lemma left_family_lift {c : Fin n} {p : ℕ} (w : Fin n → k) (hw : ∀ a, w a ≠ 0)
    (x : LeftGrid k c p) (hz : ∀ r, c.val + p ≤ r.val → leftRead x r = 0)
    (hd : ∀ r, familyBoundary w (leftRead x r) = 0) :
    ∃ f : Fin n → Finset (Fin n) → Poly k n,
      (∀ r s α, MvPolynomial.coeff α (f r s) ≠ 0 →
        s.card = p + 1 ∧ r.val + α.degree + 1 = c.val) ∧
      ∀ r, familyBoundary w (f r) = leftRead x r := by
  classical
  have hrow (r : Fin n) : ∃ f : Finset (Fin n) → Poly k n,
      (∀ s α, MvPolynomial.coeff α (f s) ≠ 0 →
        s.card = p + 1 ∧ r.val + α.degree + 1 = c.val) ∧
      familyBoundary w f = leftRead x r := by
    by_cases hr : r.val < c.val + p
    · have hg : FamilyGraded (c.val + p - r.val) p (leftRead x r) := by
        intro s α hα
        obtain ⟨hs, hdeg⟩ := leftRead_graded x r s α hα
        exact ⟨hs, by omega⟩
      obtain ⟨f, hf, hdf⟩ := family_exact w hw (by omega) hg (hd r)
      refine ⟨f, ?_, hdf⟩
      intro s α hα
      obtain ⟨hs, hdeg⟩ := hf s α hα
      exact ⟨hs, by omega⟩
    · refine ⟨0, ?_, by rw [map_zero, hz r (by omega)]⟩
      intro s α hα
      exact (hα (MvPolynomial.coeff_zero α)).elim
  choose f hf hd using hrow
  exact ⟨f, hf, hd⟩

private lemma right_family_lift {c : Fin n} {p : ℕ} (hc : c.val < p)
    (w : Fin n → k) (hw : ∀ a, w a ≠ 0) (x : RightGrid k c p)
    (hd : ∀ r, familyBoundary w (rightRead x r) = 0) :
    ∃ f : Fin n → Finset (Fin n) → Poly k n,
      (∀ r s α, MvPolynomial.coeff α (f r s) ≠ 0 →
        s.card = p + 1 ∧ c.val + 1 + α.degree = r.val) ∧
      ∀ r, familyBoundary w (f r) = rightRead x r := by
  classical
  have hrow (r : Fin n) : ∃ f : Finset (Fin n) → Poly k n,
      (∀ s α, MvPolynomial.coeff α (f s) ≠ 0 →
        s.card = p + 1 ∧ c.val + 1 + α.degree = r.val) ∧
      familyBoundary w f = rightRead x r := by
    have hg : FamilyGraded (r.val + p - c.val) p (rightRead x r) := by
      intro s α hα
      obtain ⟨hs, hdeg⟩ := rightRead_graded x r s α hα
      exact ⟨hs, by omega⟩
    obtain ⟨f, hf, hdf⟩ := family_exact w hw (by omega) hg (hd r)
    refine ⟨f, ?_, hdf⟩
    intro s α hα
    obtain ⟨hs, hdeg⟩ := hf s α hα
    exact ⟨hs, by omega⟩
  choose f hf hd using hrow
  exact ⟨f, hf, hd⟩

private lemma left_positive_rows {c : Fin n} {p : ℕ} (hp : 0 < p) (x : LeftGrid k c p)
    (r : Fin n) (hr : c.val + p ≤ r.val) : leftRead x r = 0 := by
  funext s
  apply poly_eq_zero
  intro α hα
  have := (leftRead_graded x r s α hα).2
  omega

private lemma left_lift_cycle (i c j : Fin n) (hic : c.val = i.val + 1)
    (hcj : j.val = c.val + 1) (q : ℕ) (w : Fin n → k) (hw : ∀ a, w a ≠ 0)
    (x : LeftGrid k c (q + 1)) (hx : leftD c j hcj q w x = 0) :
    ∃ y, leftD i c hic (q + 1) w y = x := by
  obtain ⟨f, hf, hdf⟩ := left_family_lift w hw x (left_positive_rows (by omega) x) fun r => by
    rw [← leftRead_d c j hcj q w, hx, leftRead_zero]
    rfl
  have hwrite : ∀ r s α, MvPolynomial.coeff α (f r s) ≠ 0 →
      s.card = q + 1 + 1 ∧ r.val + α.degree = i.val := by
    intro r s α hα
    obtain ⟨hs, hd⟩ := hf r s α hα
    exact ⟨hs, by omega⟩
  refine ⟨leftWrite i (q + 1 + 1) f hwrite, leftRead_injective ?_⟩
  funext r
  rw [leftRead_d, leftRead_write, hdf]

private lemma right_lift_cycle (i c j : Fin n) (hic : c.val = i.val + 1)
    (hcj : j.val = c.val + 1) (q : ℕ) (hc : c.val < q + 1)
    (w : Fin n → k) (hw : ∀ a, w a ≠ 0) (x : RightGrid k c (q + 1))
    (hx : rightD i c hic q w x = 0) :
    ∃ y, rightD c j hcj (q + 1) w y = x := by
  obtain ⟨f, hf, hdf⟩ := right_family_lift hc w hw x fun r => by
    rw [← rightRead_d i c hic q w, hx, rightRead_zero]
    rfl
  have hwrite : ∀ r s α, MvPolynomial.coeff α (f r s) ≠ 0 →
      s.card = q + 1 + 1 ∧ j.val + α.degree = r.val := by
    intro r s α hα
    simpa only [hcj] using hf r s α hα
  refine ⟨rightWrite j (q + 1 + 1) f hwrite, rightRead_injective ?_⟩
  funext r
  rw [rightRead_d, rightRead_write, hdf]

private lemma left_d_injective (c j : Fin n) (hc : c.val = 0) (hcj : j.val = c.val + 1)
    (q : ℕ) (w : Fin n → k) (hw : ∀ a, w a ≠ 0) :
    Function.Injective (leftD c j hcj q w) := by
  apply (LinearMap.ker_eq_bot).mp
  rw [Submodule.eq_bot_iff]
  intro x hx
  have hx' : leftD c j hcj q w x = 0 := hx
  obtain ⟨f, hf, hdf⟩ := left_family_lift w hw x (left_positive_rows (by omega) x) fun r => by
    rw [← leftRead_d c j hcj q w, hx', leftRead_zero]
    rfl
  apply leftRead_injective
  funext r
  have hz : f r = 0 := by
    funext s
    apply poly_eq_zero
    intro α hα
    have := (hf r s α hα).2
    omega
  rw [← hdf, hz, map_zero, leftRead_zero]
  rfl

private lemma right_d_injective (i c : Fin n) (hic : c.val = i.val + 1)
    (q : ℕ) (hq : q + 1 = n) (w : Fin n → k) (hw : ∀ a, w a ≠ 0) :
    Function.Injective (rightD i c hic q w) := by
  apply (LinearMap.ker_eq_bot).mp
  rw [Submodule.eq_bot_iff]
  intro x hx
  have hx' : rightD i c hic q w x = 0 := hx
  obtain ⟨f, hf, hdf⟩ := right_family_lift (by have := c.isLt; omega) w hw x fun r => by
    rw [← rightRead_d i c hic q w, hx', rightRead_zero]
    rfl
  apply rightRead_injective
  funext r
  have hz : f r = 0 := by
    funext s
    apply poly_eq_zero
    intro α hα
    have hcard := (hf r s α hα).1
    have hbound := Finset.card_le_univ s
    rw [Fintype.card_fin] at hbound
    omega
  rw [← hdf, hz, map_zero, rightRead_zero]
  rfl

end Differentials

end OMA.BeilinsonProof

namespace OMA.BeilinsonProof
open CategoryTheory CategoryTheory.Abelian
open OMA.S_mo_373814 MulOpposite
open scoped BigOperators
universe u

section Augmentation

variable {k : Type u} [Field k] {n : ℕ}

private noncomputable abbrev LeftTerm (c : Fin n) (q : ℕ) :=
  ModuleCat.of (Beilinson k n) (LeftGrid k c q)

private noncomputable abbrev RightTerm (c : Fin n) (q : ℕ) :=
  ModuleCat.of (Beilinson k n)ᵐᵒᵖ (RightGrid k c q)

private noncomputable def leftAug (j : Fin n) :
    LeftTerm (k := k) j 0 ⟶ vertexSimple k j := by
  letI : Module (Beilinson k n) k := Module.compHom k (vertexCharacter j)
  exact ModuleCat.ofHom {
    toFun x := vertexCharacter j (x.val ∅)
    map_add' x y := (vertexCharacter j).map_add (x.val ∅) (y.val ∅)
    map_smul' a x := (vertexCharacter j).map_mul a (x.val ∅) }

private lemma leftAug_apply (j : Fin n) (x : LeftGrid k j 0) :
    leftAug j x = MvPolynomial.coeff 0 (leftRead x j ∅) := rfl

private lemma vertexCharacter_entry (j : Fin n) (b : k) :
    vertexCharacter j (entry j j le_rfl (MvPolynomial.C b) (by
      simpa using (MvPolynomial.isHomogeneous_C (σ := Fin n) b))) = b := by
  change MvPolynomial.constantCoeff (Matrix.single j j (MvPolynomial.C b) j j) = b
  simp

private lemma leftAug_surjective (j : Fin n) : Function.Surjective (leftAug (k := k) j) := by
  classical
  intro b
  change k at b
  let e : Beilinson k n := entry j j le_rfl (MvPolynomial.C b)
    (by simpa using (MvPolynomial.isHomogeneous_C (σ := Fin n) b))
  let x : LeftGrid k j 0 := ⟨fun s => if s = ∅ then e else 0,
    (grid_mem_iff _ _ _).mpr ⟨fun s => by
      split_ifs
      · exact entry_mul_vertex _ _ _ _ _
      · exact zero_mul _,
    fun s hs => if_neg (fun he => hs (by simp [he]))⟩⟩
  refine ⟨x, ?_⟩
  change vertexCharacter j (if (∅ : Finset (Fin n)) = ∅ then e else 0) = b
  rw [if_pos rfl, vertexCharacter_entry]

private lemma leftAug_cycle {j : Fin n} {x : LeftGrid k j 0} (hx : leftAug j x = 0)
    (r : Fin n) (hr : j.val ≤ r.val) : leftRead x r = 0 := by
  funext s
  apply poly_eq_zero
  intro α hα
  obtain ⟨hs, hd⟩ := leftRead_graded x r s α hα
  have hrs : r = j := Fin.ext (by omega)
  have hα0 : α = 0 := (Finsupp.degree_eq_zero_iff α).mp (by omega)
  have hs0 := Finset.card_eq_zero.mp hs
  subst r
  subst α
  subst s
  exact hα ((leftAug_apply j x).symm.trans hx)

private lemma familyBoundary_degree_zero (x : Finset (Fin n) → Poly k n)
    (hx : ∀ s, s ≠ ∅ → x s = 0) (w : Fin n → k) : familyBoundary w x = 0 := by
  funext t
  rw [familyBoundary_apply]
  apply Finset.sum_eq_zero
  intro s hs
  apply Finset.sum_eq_zero
  intro a ha
  rw [hx s (Finset.ne_empty_of_mem ha)]
  split_ifs <;> simp

private lemma leftAug_lift (i j : Fin n) (hij : j.val = i.val + 1) (w : Fin n → k)
    (hw : ∀ a, w a ≠ 0) (x : LeftGrid k j 0) (hx : leftAug j x = 0) :
    ∃ y, leftD i j hij 0 w y = x := by
  obtain ⟨f, hf, hdf⟩ := left_family_lift w hw x
    (fun r hr => leftAug_cycle hx r (by omega)) fun r => by
      apply familyBoundary_degree_zero
      intro s hs
      apply poly_eq_zero
      intro α hα
      exact hs (Finset.card_eq_zero.mp (leftRead_graded x r s α hα).1)
  have hwrite : ∀ r s α, MvPolynomial.coeff α (f r s) ≠ 0 →
      s.card = 1 ∧ r.val + α.degree = i.val := by
    intro r s α hα
    obtain ⟨hs, hd⟩ := hf r s α hα
    exact ⟨hs, by omega⟩
  refine ⟨leftWrite i 1 f hwrite, leftRead_injective ?_⟩
  funext r
  rw [leftRead_d, leftRead_write, hdf]

private lemma vertexCharacter_arrowRight_mul (i j : Fin n) (hij : j.val = i.val + 1)
    (a : Fin n) (b : k) (x : Beilinson k n) :
    vertexCharacter j (x * arrow i j hij a b) = 0 := by
  rw [map_mul]
  suffices vertexCharacter j (arrow i j hij a b) = 0 by rw [this, mul_zero]
  change MvPolynomial.constantCoeff
      (Matrix.single i j (MvPolynomial.C b * MvPolynomial.X a) j j) = 0
  rw [Matrix.single_apply_of_ne, map_zero]
  intro h
  have := congrArg Fin.val h.1
  omega

private lemma leftAug_d (i j : Fin n) (hij : j.val = i.val + 1) (w : Fin n → k)
    (x : LeftGrid k i 1) : leftAug j (leftD i j hij 0 w x) = 0 := by
  change vertexCharacter j
      (gridBoundary (fun s a => arrow i j hij a (cubeSign s a * w a)) x.val ∅) = 0
  simp only [gridBoundary_apply, map_sum]
  apply Finset.sum_eq_zero
  intro s hs
  apply Finset.sum_eq_zero
  intro a ha
  split_ifs
  · exact vertexCharacter_arrowRight_mul i j hij a _ _
  · exact map_zero _

private lemma leftAug_injective (j : Fin n) (hj : j.val = 0) :
    Function.Injective (leftAug (k := k) j) := by
  change Function.Injective (leftAug (k := k) j).hom
  apply (LinearMap.ker_eq_bot).mp
  rw [Submodule.eq_bot_iff]
  intro x hx
  apply leftRead_injective
  funext r
  rw [leftAug_cycle (show leftAug j x = 0 from hx) r (by omega), leftRead_zero]
  rfl

end Augmentation

end OMA.BeilinsonProof

namespace OMA.BeilinsonProof
open CategoryTheory CategoryTheory.Abelian
open OMA.S_mo_373814 MulOpposite
open scoped BigOperators
universe u

section GridDuality

variable {R : Type u} [Ring R] {ι : Type} [Fintype ι] [DecidableEq ι]

private noncomputable def gridVector {e : R} (he : e * e = e) (q : ℕ) (s : Finset ι) :
    grid (ι := ι) e q :=
  gridProjector e q he (Pi.single s 1)

private lemma gridVector_apply {e : R} (he : e * e = e) (q : ℕ) (s t : Finset ι) :
    (gridVector he q s).val t = if t = s ∧ s.card = q then e else 0 := by
  change (if t.card = q then ((LinearMap.mulRight R e).comp (LinearMap.proj (R := R) (φ := fun _ : Finset ι => R) t)) else 0)
    (Pi.single s 1) = _
  by_cases h : t = s
  · subst t
    by_cases hq : s.card = q <;> simp [hq]
  · by_cases hq : t.card = q <;> simp [h, hq, Pi.single_eq_of_ne]

private lemma gridVector_card_ne {e : R} (he : e * e = e) (q : ℕ) (s : Finset ι)
    (hs : s.card ≠ q) : gridVector he q s = 0 := by
  apply Subtype.ext
  funext t
  simp [gridVector_apply, hs]

private lemma gridVector_fix {e : R} (he : e * e = e) (q : ℕ) (s : Finset ι) :
    e • gridVector he q s = gridVector he q s := by
  apply Subtype.ext
  funext t
  change e * (gridVector he q s).val t = (gridVector he q s).val t
  rw [gridVector_apply]
  split_ifs <;> simp [he]

private lemma gridVector_sum {e : R} (he : e * e = e) (q : ℕ) (x : grid (ι := ι) e q) :
    (∑ s, x.val s • gridVector he q s) = x := by
  apply Subtype.ext
  funext t
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
    gridVector_apply]
  rw [Finset.sum_eq_single t]
  · by_cases ht : t.card = q
    · simpa [ht] using grid_mul_self x t
    · simp [ht, grid_apply_of_ne x ht]
  · intro s hs hst
    simp [Ne.symm hst]
  · simp

private lemma grid_eval {e : R} (he : e * e = e) (q : ℕ) {M : Type*} [AddCommGroup M]
    [Module R M] (f : grid (ι := ι) e q →ₗ[R] M) (x : grid (ι := ι) e q) :
    f x = ∑ s, x.val s • f (gridVector he q s) := by
  conv_lhs => rw [← gridVector_sum he q x]
  simp

private noncomputable def gridDualInv {e : R} (q q' : ℕ) (y : grid (ι := ι) (op e) q') :
    grid (ι := ι) e q →ₗ[R] R :=
  ∑ s, (LinearMap.mulRight R (unop (y.val sᶜ))).comp
    ((LinearMap.proj s).comp (grid e q).subtype)

private lemma gridDualInv_apply {e : R} (q q' : ℕ) (y : grid (ι := ι) (op e) q')
    (x : grid (ι := ι) e q) :
    gridDualInv q q' y x = ∑ s, x.val s * unop (y.val sᶜ) := by
  simp [gridDualInv, LinearMap.sum_apply]

private noncomputable def gridDual {e : R} (he : e * e = e) (q q' : ℕ)
    (hcard : ∀ s : Finset ι, s.card = q ↔ sᶜ.card = q') :
    (grid (ι := ι) e q →ₗ[R] R) ≃+ grid (ι := ι) (op e) q' where
  toFun f := ⟨fun t => op (f (gridVector he q tᶜ)), (grid_mem_iff _ _ _).mpr
    ⟨fun t => by
      rw [← op_mul]
      exact congrArg op (by rw [← smul_eq_mul, ← f.map_smul, gridVector_fix]),
      fun t ht => by
        rw [gridVector_card_ne he q _ (fun hc => ht (by simpa using (hcard tᶜ).mp hc)),
          map_zero, op_zero]⟩⟩
  invFun := gridDualInv q q'
  left_inv f := by
    ext x
    rw [gridDualInv_apply]
    change ∑ s, x.val s * f (gridVector he q (sᶜ)ᶜ) = f x
    simp only [compl_compl]
    exact (grid_eval he q f x).symm
  right_inv y := by
    apply Subtype.ext
    funext t
    change op (gridDualInv q q' y (gridVector he q tᶜ)) = y.val t
    rw [gridDualInv_apply, Finset.sum_eq_single tᶜ]
    · rw [gridVector_apply, compl_compl]
      by_cases ht : t.card = q'
      · have ht' : tᶜ.card = q := (hcard tᶜ).mpr (by simpa)
        simp only [true_and, if_pos (show tᶜ = tᶜ from rfl), eq_self, ht']
        rw [op_mul, op_unop]
        exact grid_mul_self y t
      · rw [grid_apply_of_ne y ht, unop_zero, mul_zero, op_zero]
    · intro s hs hst
      simp [gridVector_apply, hst]
    · simp
  map_add' f g := by
    apply Subtype.ext
    funext t
    rfl

private lemma gridDual_apply {e : R} (he : e * e = e) (q q' : ℕ)
    (hcard : ∀ s : Finset ι, s.card = q ↔ sᶜ.card = q')
    (f : grid (ι := ι) e q →ₗ[R] R) (t : Finset ι) :
    (gridDual he q q' hcard f).val t = op (f (gridVector he q tᶜ)) := rfl

end GridDuality

section Complement

variable {k : Type u} [Field k] {n : ℕ}

private def vertexWeight (a : Fin n) : k := (-1) ^ a.val

private lemma vertexWeight_ne (a : Fin n) : vertexWeight (k := k) a ≠ 0 :=
  pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)

private lemma subset_card_complement {q q' : ℕ} (h : q + q' = n) (s : Finset (Fin n)) :
    s.card = q ↔ sᶜ.card = q' := by
  have hc := Finset.card_compl s
  rw [Fintype.card_fin] at hc
  have hb := Finset.card_le_univ s
  rw [Fintype.card_fin] at hb
  omega

private lemma cubeSign_complement (s : Finset (Fin n)) (a : Fin n) :
    cubeSign (k := k) s a * vertexWeight a = cubeSign sᶜ a := by
  have hs : (s.filter (· < a)).card + (sᶜ.filter (· < a)).card = a.val := by
    have hI : (Finset.univ.filter (· < a) : Finset (Fin n)) = Finset.Iio a := by
      ext b
      simp
    rw [← Fin.card_Iio, ← hI]
    have hd : Disjoint (s.filter (· < a)) (sᶜ.filter (· < a)) := by
      exact Finset.disjoint_left.mpr fun b hb hc =>
        (Finset.mem_compl.mp (Finset.mem_filter.mp hc).1) (Finset.mem_filter.mp hb).1
    rw [← Finset.card_union_of_disjoint hd]
    congr 1
    ext b
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_compl, Finset.mem_univ, true_and]
    by_cases hb : b ∈ s <;> simp [hb]
  unfold cubeSign vertexWeight
  rw [← hs, pow_add, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  simp

end Complement

end OMA.BeilinsonProof

namespace OMA.BeilinsonProof
open CategoryTheory CategoryTheory.Abelian
open OMA.S_mo_373814 MulOpposite
universe u

section Homological

variable {R : Type u} [Ring R]

private noncomputable def extPrecomp {M N : ModuleCat.{u} R} {p q r : ℕ}
    (a : Ext M N p) (h : p + q = r) :
    Ext N (regular R) q →ₗ[Rᵐᵒᵖ] Ext M (regular R) r where
  __ := a.precomp (regular R) h
  map_smul' z x := by
    change a.comp (x.comp (Ext.mk₀ (rightMultiplication (unop z))) (add_zero q)) h =
      (a.comp x h).comp (Ext.mk₀ (rightMultiplication (unop z))) (add_zero r)
    exact (Ext.comp_assoc_of_third_deg_zero a x _ h).symm

private lemma connecting_surjective (S : ShortComplex (ModuleCat.{u} R)) (hS : S.ShortExact)
    [Projective S.X₂] (Y : ModuleCat.{u} R) (q : ℕ) :
    Function.Surjective (hS.extClass.precomp Y (show 1 + q = q + 1 by omega)) := by
  intro x
  exact Ext.contravariant_sequence_exact₃ hS Y x (Ext.eq_zero_of_projective _) (by omega)

private lemma connecting_injective (S : ShortComplex (ModuleCat.{u} R)) (hS : S.ShortExact)
    [Projective S.X₂] (Y : ModuleCat.{u} R) {q : ℕ} (hq : 0 < q) :
    Function.Injective (hS.extClass.precomp Y (show 1 + q = q + 1 by omega)) := by
  apply (AddMonoidHom.ker_eq_bot_iff _).mp
  rw [AddSubgroup.eq_bot_iff_forall]
  intro x hx
  obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₁ hS Y x (by omega) hx
  have hzero : y = 0 := by
    cases q with
    | zero => omega
    | succ q => exact Ext.eq_zero_of_projective _
  simpa [hzero] using hy.symm

private noncomputable def connecting_equiv (S : ShortComplex (ModuleCat.{u} R))
    (hS : S.ShortExact) [Projective S.X₂] {q : ℕ} (hq : 0 < q) :
    Ext S.X₁ (regular R) q ≃ₗ[Rᵐᵒᵖ] Ext S.X₃ (regular R) (q + 1) :=
  LinearEquiv.ofBijective (extPrecomp hS.extClass (by omega))
    ⟨connecting_injective S hS _ hq, connecting_surjective S hS _ q⟩

private lemma hom_of_surj_comp_eq_zero {M N P : ModuleCat.{u} R}
    (f : M ⟶ N) (g : N ⟶ P) (hf : Function.Surjective f) (h : f ≫ g = 0) :
    g = 0 := by
  letI : Epi f := (ModuleCat.epi_iff_surjective _).mpr hf
  exact (cancel_epi f).mp (h.trans (by simp))

private noncomputable def rangeTerm {M N : ModuleCat.{u} R} (f : M ⟶ N) :=
  ModuleCat.of R (LinearMap.range f.hom)

private noncomputable def toRange {M N : ModuleCat.{u} R} (f : M ⟶ N) : M ⟶ rangeTerm f :=
  ModuleCat.ofHom f.hom.rangeRestrict

private noncomputable def fromRange {M N : ModuleCat.{u} R} (f : M ⟶ N) : rangeTerm f ⟶ N :=
  ModuleCat.ofHom (LinearMap.range f.hom).subtype

private lemma toRange_surjective {M N : ModuleCat.{u} R} (f : M ⟶ N) :
    Function.Surjective (toRange f) :=
  fun x => let ⟨y, hy⟩ := x.property; ⟨y, Subtype.ext hy⟩

private lemma fromRange_injective {M N : ModuleCat.{u} R} (f : M ⟶ N) :
    Function.Injective (fromRange f) := Subtype.val_injective

private lemma range_factor {M N : ModuleCat.{u} R} (f : M ⟶ N) :
    toRange f ≫ fromRange f = f := rfl

private noncomputable def rangeSequence {M N P : ModuleCat.{u} R} (f : M ⟶ N)
    (g : N ⟶ P) (h : Function.Exact f g) : ShortComplex (ModuleCat.{u} R) :=
  ShortComplex.mk (fromRange f) g (hom_of_surj_comp_eq_zero (toRange f) _ (toRange_surjective _) (by
    rw [← Category.assoc, range_factor]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (h _).mpr ⟨x, rfl⟩))

private lemma rangeSequence_shortExact {M N P : ModuleCat.{u} R} (f : M ⟶ N)
    (g : N ⟶ P) (h : Function.Exact f g) (hg : Function.Surjective g) :
    (rangeSequence f g h).ShortExact :=
  ModuleCat.shortComplex_shortExact _ (fun x => (h x).trans ⟨
    fun ⟨y, hy⟩ => ⟨⟨x, y, hy⟩, rfl⟩,
    fun ⟨y, hy⟩ => hy ▸ y.property⟩) (fromRange_injective f) hg

end Homological

end OMA.BeilinsonProof

namespace OMA.BeilinsonProof
open CategoryTheory CategoryTheory.Abelian
open OMA.S_mo_373814 MulOpposite
universe u

section LeftResolution

variable {k : Type u} [Field k] {n : ℕ}

private def leftVertex (j : Fin n) (p : ℕ) : Fin n :=
  ⟨j.val - p, by have := j.isLt; omega⟩

private lemma leftVertex_zero (j : Fin n) : leftVertex j 0 = j :=
  Fin.ext (Nat.sub_zero j.val)

private lemma leftVertex_adjacent (j : Fin n) (p : ℕ) (hp : p < j.val) :
    (leftVertex j p).val = (leftVertex j (p + 1)).val + 1 := by
  change j.val - p = j.val - (p + 1) + 1
  omega

private noncomputable def leftStep (j : Fin n) (p : ℕ) (hp : p < j.val) :
    LeftTerm (k := k) (leftVertex j (p + 1)) (p + 1) ⟶
      LeftTerm (k := k) (leftVertex j p) p :=
  ModuleCat.ofHom (leftD _ _ (leftVertex_adjacent j p hp) p fun _ => 1)

private lemma leftStep_square (j : Fin n) (p : ℕ) (hp : p + 1 < j.val)
    (x : LeftTerm (k := k) (leftVertex j (p + 2)) (p + 2)) :
    leftStep j p (by omega) (leftStep j (p + 1) hp x) = 0 :=
  left_square _ _ _ (leftVertex_adjacent j (p + 1) hp) (leftVertex_adjacent j p (by omega))
    p _ (by simp) x

private lemma leftStep_exact (j : Fin n) (p : ℕ) (hp : p + 1 < j.val) :
    Function.Exact (leftStep (k := k) j (p + 1) hp) (leftStep j p (by omega)) :=
  fun x => ⟨left_lift_cycle _ _ _ (leftVertex_adjacent j (p + 1) hp)
    (leftVertex_adjacent j p (by omega)) p _ (by simp) x,
    fun ⟨y, hy⟩ => hy ▸ leftStep_square j p hp y⟩

private lemma leftStep_top_injective (j : Fin n) (p : ℕ) (hp : p + 1 = j.val) :
    Function.Injective (leftStep (k := k) j p (by omega)) :=
  left_d_injective _ _ (show j.val - (p + 1) = 0 by omega)
    (leftVertex_adjacent j p (by omega)) p _ (by simp)

private noncomputable def leftAugZero (j : Fin n) :
    LeftTerm (k := k) (leftVertex j 0) 0 ⟶ vertexSimple k j :=
  leftAug j

private noncomputable def leftSyzygy (j : Fin n) (p : ℕ) (hp : p ≤ j.val) :
    ModuleCat.{u} (Beilinson k n) :=
  match p with
  | 0 => vertexSimple k j
  | q + 1 => rangeTerm (leftStep j q (by omega))

private noncomputable def leftOnto (j : Fin n) (p : ℕ) (hp : p ≤ j.val) :
    LeftTerm (k := k) (leftVertex j p) p ⟶ leftSyzygy j p hp :=
  match p with
  | 0 => leftAugZero j
  | q + 1 => toRange (leftStep j q (by omega))

private lemma leftOnto_surjective (j : Fin n) (p : ℕ) (hp : p ≤ j.val) :
    Function.Surjective (leftOnto (k := k) j p hp) := by
  cases p with
  | zero =>
    change Function.Surjective (leftAugZero (k := k) j)
    exact leftAug_surjective j
  | succ p => exact toRange_surjective _

private lemma leftOnto_exact (j : Fin n) (p : ℕ) (hp : p < j.val) :
    Function.Exact (leftStep (k := k) j p hp) (leftOnto j p (by omega)) := by
  cases p with
  | zero =>
    intro x
    change leftAug j x = 0 ↔ _
    have h : j.val = (leftVertex j 1).val + 1 := leftVertex_adjacent j 0 hp
    exact ⟨leftAug_lift _ _ h _ (by simp) x,
      fun ⟨y, hy⟩ => hy ▸ leftAug_d _ _ h _ y⟩
  | succ p =>
    intro x
    have he := leftStep_exact (k := k) j p hp x
    change (leftStep j p (by omega)).hom.rangeRestrict x = 0 ↔ _
    rw [← he]
    constructor
    · exact congrArg Subtype.val
    · intro hx
      apply Subtype.ext
      exact hx

private lemma leftOnto_top_injective (j : Fin n) {m : ℕ} (hm : m = j.val) :
    Function.Injective (leftOnto (k := k) j m (by omega)) := by
  cases m with
  | zero => exact leftAug_injective j hm.symm
  | succ p =>
    intro x y h
    apply leftStep_top_injective j p hm
    exact congrArg Subtype.val h

private noncomputable def leftSequence (j : Fin n) (p : ℕ) (hp : p < j.val) :
    ShortComplex (ModuleCat.{u} (Beilinson k n)) :=
  rangeSequence (leftStep j p hp) (leftOnto j p (by omega)) (leftOnto_exact j p hp)

private lemma leftSequence_shortExact (j : Fin n) (p : ℕ) (hp : p < j.val) :
    (leftSequence (k := k) j p hp).ShortExact :=
  rangeSequence_shortExact _ _ _ (leftOnto_surjective j p (by omega))

end LeftResolution

end OMA.BeilinsonProof

namespace OMA.BeilinsonProof
open CategoryTheory CategoryTheory.Abelian
open OMA.S_mo_373814 MulOpposite
universe u

section RightResolution

variable {k : Type u} [Field k] {n : ℕ}

private def rightVertex (j : Fin n) (p : ℕ) : Fin n :=
  ⟨min p j.val, lt_of_le_of_lt (Nat.min_le_right _ _) j.isLt⟩

private lemma rightVertex_val (j : Fin n) (p : ℕ) (hp : p ≤ j.val) :
    (rightVertex j p).val = p := Nat.min_eq_left hp

private lemma rightVertex_adjacent (j : Fin n) (p : ℕ) (hp : p < j.val) :
    (rightVertex j (p + 1)).val = (rightVertex j p).val + 1 := by
  rw [rightVertex_val j (p + 1) (by omega), rightVertex_val j p (by omega)]

private noncomputable abbrev rightResolvent (j : Fin n) (p : ℕ) :=
  RightTerm (k := k) (rightVertex j p) (n - j.val + p)

private noncomputable def rightStep (j : Fin n) (p : ℕ) (hp : p < j.val) :
    rightResolvent (k := k) j (p + 1) ⟶ rightResolvent (k := k) j p :=
  ModuleCat.ofHom (rightD _ _ (rightVertex_adjacent j p hp) (n - j.val + p) vertexWeight)

private lemma rightStep_square (j : Fin n) (p : ℕ) (hp : p + 1 < j.val)
    (x : rightResolvent (k := k) j (p + 2)) :
    rightStep j p (by omega) (rightStep j (p + 1) hp x) = 0 :=
  right_square _ _ _ (rightVertex_adjacent j p (by omega)) (rightVertex_adjacent j (p + 1) hp)
    (n - j.val + p) _ vertexWeight_ne x

private lemma rightStep_exact (j : Fin n) (p : ℕ) (hp : p + 1 < j.val) :
    Function.Exact (rightStep (k := k) j (p + 1) hp) (rightStep j p (by omega)) := by
  have hpos : (rightVertex j (p + 1)).val < n - j.val + p + 1 := by
    rw [rightVertex_val j (p + 1) (by omega)]
    have := j.isLt
    omega
  intro x
  exact ⟨right_lift_cycle _ _ _ (rightVertex_adjacent j p (by omega))
    (rightVertex_adjacent j (p + 1) hp) (n - j.val + p) hpos _ vertexWeight_ne x,
    fun ⟨y, hy⟩ => hy ▸ rightStep_square j p hp y⟩

private lemma rightStep_top_injective (j : Fin n) (p : ℕ) (hp : p + 1 = j.val) :
    Function.Injective (rightStep (k := k) j p (by omega)) :=
  right_d_injective _ _ (rightVertex_adjacent j p (by omega)) (n - j.val + p)
    (by have := j.isLt; omega) _ vertexWeight_ne

end RightResolution

end OMA.BeilinsonProof

namespace OMA.BeilinsonProof
open CategoryTheory CategoryTheory.Abelian
open OMA.S_mo_373814 MulOpposite
open scoped BigOperators
universe u

section Transpose

private lemma gridBoundary_insert {R : Type u} [Ring R] {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Finset ι → ι → R) (x : Finset ι → R) (t : Finset ι) :
    gridBoundary b x t = ∑ a ∈ tᶜ, x (insert a t) * b (insert a t) a := by
  classical
  rw [gridBoundary_apply]
  simp only [← Finset.sum_filter, Finset.filter_mem_eq_inter]
  calc
    _ = ∑ s : Finset ι, ∑ a : ι,
        if a ∈ s ∧ s.erase a = t then x s * b s a else 0 := by
      apply Finset.sum_congr rfl
      intro s hs
      rw [← Finset.sum_filter]
      congr 1
      ext a
      simp
    _ = _ := by
      rw [Finset.sum_comm]
      rw [show tᶜ = Finset.univ.filter (fun a => a ∉ t) by ext a; simp, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro a ha
      by_cases hat : a ∉ t
      · rw [if_pos hat, Finset.sum_eq_single (insert a t)]
        · rw [if_pos ⟨Finset.mem_insert_self _ _, Finset.erase_insert hat⟩]
        · intro s hs hst
          rw [if_neg]
          rintro ⟨has, he⟩
          exact hst (by rw [← he, Finset.insert_erase has])
        · simp
      · rw [if_neg hat]
        apply Finset.sum_eq_zero
        intro s hs
        rw [if_neg]
        rintro ⟨_, he⟩
        exact hat (he ▸ Finset.notMem_erase a s)

variable {k : Type u} [Field k] {n : ℕ}

set_option maxHeartbeats 800000 in
private lemma leftD_vector (i j : Fin n) (h : j.val = i.val + 1) (q : ℕ)
    (s : Finset (Fin n)) (hs : s.card = q + 1) :
    leftD i j h q (fun _ => (1 : k)) (gridVector (vertexIdempotent_mul i) (q + 1) s) =
      ∑ a ∈ s, arrow i j h a (cubeSign (k := k) s a) •
        gridVector (vertexIdempotent_mul j) q (s.erase a) := by
  apply Subtype.ext
  funext t
  change gridBoundary (fun v a => arrow i j h a (cubeSign v a * 1)) _ t =
    (show LeftGrid k j q from ∑ a ∈ s, arrow i j h a (cubeSign (k := k) s a) •
      gridVector (vertexIdempotent_mul j) q (s.erase a)).val t
  simp only [gridBoundary_apply, Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul,
    Pi.smul_apply, smul_eq_mul, mul_one, Submodule.subtype_apply, gridVector_apply]
  rw [Finset.sum_eq_single s]
  · apply Finset.sum_congr rfl
    intro a ha
    have hc : (s.erase a).card = q := by have := Finset.card_erase_add_one ha; omega
    simp only [eq_self, hs, hc, and_true, if_true]
    by_cases ht : s.erase a = t
    · rw [if_pos ht, if_pos ht.symm]
      let b : k := cubeSign s a
      have hL : vertexIdempotent i * arrow i j h a b = arrow i j h a b :=
        vertex_mul_entry i j (step_le h) _ (arrow_homogeneous h a b)
      have hR : arrow i j h a b * vertexIdempotent j = arrow i j h a b :=
        entry_mul_vertex i j (step_le h) _ (arrow_homogeneous h a b)
      exact hL.trans hR.symm
    · rw [if_neg ht, if_neg (Ne.symm ht), mul_zero]
  · intro v hv hvs
    apply Finset.sum_eq_zero
    intro a ha
    simp [hvs, Ne.symm hvs]
  · simp

private lemma arrow_weight_complement (i j : Fin n) (h : j.val = i.val + 1)
    (s : Finset (Fin n)) (a : Fin n) :
    arrow i j h a (cubeSign s a * vertexWeight a : k) =
      arrow i j h a (cubeSign sᶜ a) := by
  rw [cubeSign_complement]

private lemma dual_leftD (i j : Fin n) (h : j.val = i.val + 1)
    (q q' : ℕ) (hc : q + (q' + 1) = n)
    (f : LeftGrid k j q →ₗ[Beilinson k n] Beilinson k n) :
    gridDual (vertexIdempotent_mul i) (q + 1) q'
        (subset_card_complement (by omega)) (f.comp (leftD i j h q fun _ => 1)) =
      rightD i j h q' vertexWeight
        (gridDual (vertexIdempotent_mul j) q (q' + 1) (subset_card_complement hc) f) := by
  apply Subtype.ext
  funext t
  by_cases ht : t.card = q'
  · have hqc : (q + 1) + q' = n := by omega
    have ht' : tᶜ.card = q + 1 := (subset_card_complement hqc tᶜ).mpr (by simpa)
    rw [gridDual_apply]
    change op (f (leftD i j h q (fun _ => 1) (gridVector (vertexIdempotent_mul i) (q + 1) tᶜ))) =
      gridBoundary (fun s a => op (arrow i j h a (cubeSign s a * vertexWeight a)))
        (gridDual (vertexIdempotent_mul j) q (q' + 1) (subset_card_complement hc) f).val t
    rw [leftD_vector i j h q tᶜ ht', gridBoundary_insert]
    simp only [map_sum, LinearMap.map_smul, smul_eq_mul, Finset.op_sum, gridDual_apply]
    apply Finset.sum_congr rfl
    intro a ha
    have he : (insert a t)ᶜ = tᶜ.erase a := by
      ext b
      simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_erase, not_or]
    rw [arrow_weight_complement, he]
    have hs : cubeSign (k := k) (tᶜ.erase a) a = cubeSign tᶜ a := by
      unfold cubeSign
      rw [Finset.filter_erase, Finset.erase_eq_of_notMem (by simp)]
    rw [hs, op_mul]
  · rw [grid_apply_of_ne _ ht, grid_apply_of_ne _ ht]

end Transpose

end OMA.BeilinsonProof

namespace OMA.BeilinsonProof
open CategoryTheory CategoryTheory.Abelian
open OMA.S_mo_373814 MulOpposite
universe u

section RightResolution

variable {k : Type u} [Field k] {n : ℕ}

private noncomputable def rightAugSubmodule (j : Fin n) :
    Submodule (Beilinson k n)ᵐᵒᵖ (rightResolvent (k := k) j 0) :=
  if h : 0 < j.val then LinearMap.range (rightStep j 0 h).hom else ⊥

private noncomputable abbrev rightTopExt (j : Fin n) :=
  ModuleCat.of (Beilinson k n)ᵐᵒᵖ
    ((rightResolvent (k := k) j 0) ⧸ rightAugSubmodule (k := k) j)

set_option maxHeartbeats 800000 in
private noncomputable def rightAug (j : Fin n) :
    rightResolvent (k := k) j 0 ⟶ rightTopExt (k := k) j :=
  ModuleCat.ofHom (R := (Beilinson k n)ᵐᵒᵖ) (rightAugSubmodule (k := k) j).mkQ

private lemma rightAug_surjective (j : Fin n) :
    Function.Surjective (rightAug (k := k) j) :=
  Submodule.mkQ_surjective _

set_option maxHeartbeats 800000 in
private lemma rightAug_exact (j : Fin n) (h : 0 < j.val) :
    Function.Exact (rightStep (k := k) j 0 h) (rightAug j) := by
  intro x
  change (rightAugSubmodule j).mkQ x = 0 ↔ _
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, rightAugSubmodule, dif_pos h]
  exact Iff.rfl

private lemma rightTopExt_finite (j : Fin n) : Module.Finite (Beilinson k n)ᵐᵒᵖ
    (rightTopExt (k := k) j) := by
  haveI : Module.Finite (Beilinson k n)ᵐᵒᵖ (rightResolvent (k := k) j 0) :=
    grid_finite _ _ (op_vertexIdempotent_mul _)
  exact Module.Finite.of_surjective (rightAug j).hom (rightAug_surjective j)

end RightResolution

end OMA.BeilinsonProof

namespace OMA.BeilinsonProof
open CategoryTheory CategoryTheory.Abelian OMA.S_mo_373814 MulOpposite
universe u

section Generic

variable {R : Type u} [Ring R]

private lemma hom_cancel {M N P : ModuleCat.{u} R} (f : M ⟶ N)
    (hf : Function.Surjective f) {g h : N ⟶ P} (he : f ≫ g = f ≫ h) : g = h := by
  letI : Epi f := (ModuleCat.epi_iff_surjective _).mpr hf
  exact (cancel_epi f).mp he

private lemma hom_pointwise {M N : ModuleCat.{u} R} {f g : M ⟶ N}
    (h : ∀ x : M, f x = g x) : f = g :=
  ModuleCat.hom_ext (LinearMap.ext h)

private lemma hom_exact_extend {K L P Q Y : ModuleCat.{u} R}
    (a : Q ⟶ L) (b : L ⟶ P) (c : K ⟶ Q) (hc : c ≫ a = 0)
    (ha : Function.Surjective a)
    (h : ∀ f : Q ⟶ Y, c ≫ f = 0 → ∃ g : P ⟶ Y, (a ≫ b) ≫ g = f)
    (f : L ⟶ Y) : ∃ g : P ⟶ Y, b ≫ g = f := by
  obtain ⟨g, hg⟩ := h (a ≫ f) (by rw [← Category.assoc, hc]; simp)
  exact ⟨g, hom_cancel a ha (by rw [← Category.assoc, hg])⟩

private noncomputable def extIsoPrecomp {M N : ModuleCat.{u} R} (f : M ≅ N) (d : ℕ) :
    Ext N (regular R) d ≃ₗ[Rᵐᵒᵖ] Ext M (regular R) d :=
  LinearEquiv.ofLinear (extPrecomp (Ext.mk₀ f.hom) (zero_add d))
    (extPrecomp (Ext.mk₀ f.inv) (zero_add d))
    (by ext x; change (Ext.mk₀ f.hom).comp ((Ext.mk₀ f.inv).comp x (zero_add d)) (zero_add d) = x
        rw [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, f.hom_inv_id]
        simp)
    (by ext x; change (Ext.mk₀ f.inv).comp ((Ext.mk₀ f.hom).comp x (zero_add d)) (zero_add d) = x
        rw [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, f.inv_hom_id]
        simp)

private noncomputable def pointwiseIso {M N : ModuleCat.{u} R} (f : M ⟶ N)
    (hf : Function.Bijective f) : M ≅ N :=
  (LinearEquiv.ofBijective f.hom hf).toModuleIso

private lemma ext_shift_zero (S : ShortComplex (ModuleCat.{u} R)) (hS : S.ShortExact)
    [Projective S.X₂] (Y : ModuleCat.{u} R) (q : ℕ)
    (h : ∀ x : Ext S.X₁ Y q, x = 0) (x : Ext S.X₃ Y (q + 1)) : x = 0 := by
  obtain ⟨y, hy⟩ := connecting_surjective S hS Y q x
  rw [← hy, h y]
  simp

private lemma ext_hom_precomp {M N Y : ModuleCat.{u} R} (f : M ⟶ N) (x : Ext N Y 0) :
    Ext.homEquiv₀ ((Ext.mk₀ f).comp x (zero_add 0)) = f ≫ Ext.homEquiv₀ x := by
  apply Ext.homEquiv₀.symm.injective
  change _ = Ext.mk₀ _
  rw [← Ext.mk₀_comp_mk₀, Ext.mk₀_homEquiv₀_apply]
  simp

private lemma ext_hom_postcomp {M N Y : ModuleCat.{u} R} (f : N ⟶ Y) (x : Ext M N 0) :
    Ext.homEquiv₀ (x.comp (Ext.mk₀ f) (add_zero 0)) = Ext.homEquiv₀ x ≫ f := by
  apply Ext.homEquiv₀.symm.injective
  change _ = Ext.mk₀ _
  rw [← Ext.mk₀_comp_mk₀, Ext.mk₀_homEquiv₀_apply]
  simp

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private noncomputable def extGridDual {e : R} (he : e * e = e) (q q' : ℕ)
    (hcard : ∀ s : Finset ι, s.card = q ↔ sᶜ.card = q') :
    Ext (ModuleCat.of R (grid (ι := ι) e q)) (regular R) 0 ≃ₗ[Rᵐᵒᵖ] grid (ι := ι) (op e) q' where
  __ := Ext.addEquiv₀.trans (ModuleCat.homAddEquiv.trans (gridDual he q q' hcard))
  map_smul' a x := by
    apply Subtype.ext
    funext t
    change op ((Ext.homEquiv₀ (a • x)).hom (gridVector he q tᶜ)) =
      a * op ((Ext.homEquiv₀ x).hom (gridVector he q tᶜ))
    change op ((Ext.homEquiv₀ (x.comp (Ext.mk₀ (rightMultiplication (unop a))) (add_zero 0))).hom
      (gridVector he q tᶜ)) = _
    rw [ext_hom_postcomp]
    exact op_mul _ _

private lemma ext_postcomp_mono {M N Y : ModuleCat.{u} R} (d : ℕ) (f : N ⟶ Y)
    (g : Y ⟶ N) (h : f ≫ g = 𝟙 N) :
    Function.Injective ((Ext.mk₀ f).postcomp M (add_zero d)) := by
  intro x y he
  have hh (z : Ext M N d) :
      (z.comp (Ext.mk₀ f) (add_zero d)).comp (Ext.mk₀ g) (add_zero d) = z := by
    rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, h]
    simp
  exact (hh x).symm.trans ((congrArg (fun z => z.comp (Ext.mk₀ g) (add_zero d)) he).trans (hh y))

end Generic
end OMA.BeilinsonProof

namespace OMA.BeilinsonProof
open CategoryTheory CategoryTheory.Abelian
open OMA.S_mo_373814 MulOpposite
universe u

section Comparison

variable {R : Type u} [Ring R]

private lemma hom_descend (S : ShortComplex (ModuleCat.{u} R)) (hS : S.ShortExact)
    (Y : ModuleCat.{u} R) (f : S.X₂ ⟶ Y) (hf : S.f ≫ f = 0) :
    ∃ g : S.X₃ ⟶ Y, S.g ≫ g = f := by
  have h : (Ext.mk₀ S.f).comp (Ext.mk₀ f) (zero_add 0) = 0 := by
    rw [Ext.mk₀_comp_mk₀, hf, Ext.mk₀_zero]
  obtain ⟨g, hg⟩ := Ext.contravariant_sequence_exact₂ hS Y (Ext.mk₀ f) h
  refine ⟨Ext.homEquiv₀ g, ?_⟩
  apply Ext.homEquiv₀.symm.injective
  change Ext.mk₀ _ = Ext.mk₀ _
  rw [← Ext.mk₀_comp_mk₀, Ext.mk₀_homEquiv₀_apply, hg]

private lemma ext_one_eq_zero_of_hom_extend (S : ShortComplex (ModuleCat.{u} R))
    (hS : S.ShortExact) [Projective S.X₂] (Y : ModuleCat.{u} R)
    (h : ∀ f : S.X₁ ⟶ Y, ∃ g : S.X₂ ⟶ Y, S.f ≫ g = f)
    (x : Ext S.X₃ Y 1) : x = 0 := by
  obtain ⟨y, hy⟩ := connecting_surjective S hS Y 0 x
  obtain ⟨g, hg⟩ := h (Ext.homEquiv₀ y)
  have hg' : (Ext.mk₀ S.f).comp (Ext.mk₀ g) (zero_add 0) = y := by
    rw [Ext.mk₀_comp_mk₀, hg, Ext.mk₀_homEquiv₀_apply]
  rw [← hy]
  change hS.extClass.comp y (rfl : 1 + 0 = 1) = 0
  rw [← hg']
  rw [← Ext.comp_assoc_of_third_deg_zero hS.extClass (Ext.mk₀ S.f) (Ext.mk₀ g) (add_zero 1)]
  simp

private noncomputable def left_shift {k : Type u} [Field k] {n : ℕ} (j : Fin n)
    (p q : ℕ) (hq : 0 < q) (hp : p + q ≤ j.val) :
    Ext (leftSyzygy (k := k) j 0 (Nat.zero_le _)) (regular (Beilinson k n)) (p + q) ≃ₗ[(Beilinson k n)ᵐᵒᵖ]
      Ext (leftSyzygy (k := k) j p (by omega)) (regular (Beilinson k n)) q := by
  induction p generalizing q with
  | zero => rw [Nat.zero_add]
  | succ p ih =>
    have hp' : p < j.val := by omega
    let S := leftSequence (k := k) j p hp'
    haveI : Projective S.X₂ := grid_projective _ _ (vertexIdempotent_mul _)
    have e₁ := ih (q + 1) (by omega) (by omega)
    have e₂ := connecting_equiv S (leftSequence_shortExact j p hp') hq
    have e₃ : Ext (leftSyzygy (k := k) j 0 (Nat.zero_le _)) (regular (Beilinson k n)) (p + 1 + q) ≃ₗ[(Beilinson k n)ᵐᵒᵖ]
        Ext (leftSyzygy (k := k) j p (by omega)) (regular (Beilinson k n)) (q + 1) := by
      rw [show p + 1 + q = p + (q + 1) by omega]
      exact e₁
    exact e₃.trans e₂.symm

end Comparison

end OMA.BeilinsonProof

namespace OMA.BeilinsonProof
open CategoryTheory CategoryTheory.Abelian OMA.S_mo_373814 MulOpposite
universe u

section RightSeq

variable {k : Type u} [Field k] {n : ℕ}

private lemma rightAug_injective (j : Fin n) (hj : j.val = 0) :
    Function.Injective (rightAug (k := k) j) := by
  apply (LinearMap.ker_eq_bot).mp
  change LinearMap.ker (rightAugSubmodule (k := k) j).mkQ = ⊥
  rw [Submodule.ker_mkQ, rightAugSubmodule, dif_neg (by omega)]

private noncomputable def rightSyzygy (j : Fin n) (p : ℕ) (hp : p ≤ j.val) :
    ModuleCat.{u} (Beilinson k n)ᵐᵒᵖ :=
  match p with
  | 0 => rightTopExt (k := k) j
  | q + 1 => rangeTerm (rightStep j q (by omega))

private noncomputable def rightOnto (j : Fin n) (p : ℕ) (hp : p ≤ j.val) :
    rightResolvent (k := k) j p ⟶ rightSyzygy (k := k) j p hp :=
  match p with
  | 0 => rightAug j
  | q + 1 => toRange (rightStep j q (by omega))

private lemma rightOnto_surjective (j : Fin n) (p : ℕ) (hp : p ≤ j.val) :
    Function.Surjective (rightOnto (k := k) j p hp) := by
  cases p with
  | zero => exact rightAug_surjective j
  | succ p => exact toRange_surjective _

set_option maxHeartbeats 1000000 in
private lemma rightOnto_exact (j : Fin n) (p : ℕ) (hp : p < j.val) :
    Function.Exact (rightStep (k := k) j p hp) (rightOnto j p (by omega)) := by
  cases p with
  | zero => exact rightAug_exact j hp
  | succ p =>
    intro x
    have he := rightStep_exact (k := k) j p hp x
    change (rightStep j p (by omega)).hom.rangeRestrict x = 0 ↔ _
    rw [← he]
    constructor
    · exact congrArg Subtype.val
    · intro hx
      exact Subtype.ext hx

private lemma rightOnto_top_injective (j : Fin n) {m : ℕ} (hm : m = j.val) :
    Function.Injective (rightOnto (k := k) j m (by omega)) := by
  cases m with
  | zero => exact rightAug_injective j hm.symm
  | succ p =>
    intro x y h
    apply rightStep_top_injective j p hm
    exact congrArg Subtype.val h

private noncomputable def rightSequence (j : Fin n) (p : ℕ) (hp : p < j.val) :
    ShortComplex (ModuleCat.{u} (Beilinson k n)ᵐᵒᵖ) :=
  rangeSequence (rightStep j p hp) (rightOnto j p (by omega)) (rightOnto_exact j p hp)

private lemma rightSequence_shortExact (j : Fin n) (p : ℕ) (hp : p < j.val) :
    (rightSequence (k := k) j p hp).ShortExact :=
  rangeSequence_shortExact _ _ _ (rightOnto_surjective j p (by omega))

private lemma rightResolvent_projective (j : Fin n) (p : ℕ) :
    Projective (rightResolvent (k := k) j p) :=
  grid_projective _ _ (op_vertexIdempotent_mul _)

private lemma rightSyzygy_top_projective (j : Fin n) (p : ℕ) (hp : p = j.val) :
    Projective (rightSyzygy (k := k) j p (by omega)) := by
  letI := rightResolvent_projective (k := k) j p
  exact Projective.of_iso (pointwiseIso (rightOnto (k := k) j p (by omega))
    ⟨rightOnto_top_injective j hp, rightOnto_surjective j p (by omega)⟩) inferInstance

private lemma rightSyzygy_pd (j : Fin n) (p : ℕ) (hp : p ≤ j.val) :
    HasProjectiveDimensionLT (rightSyzygy (k := k) j p hp) (j.val - p + 1) := by
  induction hp using Nat.decreasingInduction with
  | of_succ p hp ih =>
    have hp' : p < j.val := by omega
    let S := rightSequence (k := k) j p hp'
    have hS := rightSequence_shortExact (k := k) j p hp'
    haveI : Projective S.X₂ := rightResolvent_projective j p
    have h : HasProjectiveDimensionLT S.X₁ (j.val - (p + 1) + 1) := ih
    have he : j.val - p + 1 = (j.val - (p + 1) + 1) + 1 := by omega
    rw [he]
    exact hS.hasProjectiveDimensionLT_X₃ _ h inferInstance
  | self =>
    rw [Nat.sub_self, Nat.zero_add]
    haveI := rightSyzygy_top_projective (k := k) j j.val rfl
    infer_instance

end RightSeq
end OMA.BeilinsonProof

namespace OMA.BeilinsonProof
open CategoryTheory CategoryTheory.Abelian
open OMA.S_mo_373814 MulOpposite
open scoped BigOperators
universe u

section TransposeRight

variable {k : Type u} [Field k] {n : ℕ}

set_option maxHeartbeats 800000 in
private lemma rightD_vector (i j : Fin n) (h : j.val = i.val + 1) (q : ℕ)
    (s : Finset (Fin n)) (hs : s.card = q + 1) :
    rightD (k := k) i j h q vertexWeight (gridVector (op_vertexIdempotent_mul j) (q + 1) s) =
      ∑ a ∈ s, op (arrow i j h a (cubeSign (k := k) s a * vertexWeight a)) •
        gridVector (op_vertexIdempotent_mul i) q (s.erase a) := by
  apply Subtype.ext
  funext t
  change gridBoundary (fun v a => op (arrow i j h a (cubeSign v a * vertexWeight a))) _ t =
    (show RightGrid k i q from ∑ a ∈ s, op (arrow i j h a (cubeSign (k := k) s a * vertexWeight a)) •
      gridVector (op_vertexIdempotent_mul i) q (s.erase a)).val t
  simp only [gridBoundary_apply, Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul,
    Pi.smul_apply, smul_eq_mul, mul_one, Submodule.subtype_apply, gridVector_apply]
  rw [Finset.sum_eq_single s]
  · apply Finset.sum_congr rfl
    intro a ha
    have hc : (s.erase a).card = q := by have := Finset.card_erase_add_one ha; omega
    simp only [eq_self, hs, hc, and_true, if_true]
    by_cases ht : s.erase a = t
    · rw [if_pos ht, if_pos ht.symm]
      let b : k := cubeSign s a * vertexWeight a
      have hL : vertexIdempotent i * arrow i j h a b = arrow i j h a b :=
        vertex_mul_entry i j (step_le h) _ (arrow_homogeneous h a b)
      have hR : arrow i j h a b * vertexIdempotent j = arrow i j h a b :=
        entry_mul_vertex i j (step_le h) _ (arrow_homogeneous h a b)
      rw [← op_mul, ← op_mul, hR, hL]
    · rw [if_neg ht, if_neg (Ne.symm ht), mul_zero]
  · intro v hv hvs
    apply Finset.sum_eq_zero
    intro a ha
    simp [hvs, Ne.symm hvs]
  · simp

private noncomputable def gridUnopTwice {R : Type u} [Ring R] {ι : Type} [Fintype ι]
    [DecidableEq ι] {e : R} {q : ℕ} :
    grid (ι := ι) (op (op e)) q ≃+ grid (ι := ι) e q where
  toFun x := ⟨fun s => unop (unop (x.val s)), (grid_mem_iff _ _ _).mpr
    ⟨fun s => (RingEquiv.opOp R).injective (grid_mul_self x s),
      fun s hs => (RingEquiv.opOp R).injective (grid_apply_of_ne x hs)⟩⟩
  invFun x := ⟨fun s => op (op (x.val s)), (grid_mem_iff _ _ _).mpr
    ⟨fun s => congrArg (RingEquiv.opOp R) (grid_mul_self x s),
      fun s hs => congrArg (RingEquiv.opOp R) (grid_apply_of_ne x hs)⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private noncomputable def rightGridDual (j : Fin n) (q q' : ℕ) (h : q + q' = n) :
    (RightGrid k j q →ₗ[(Beilinson k n)ᵐᵒᵖ] (Beilinson k n)ᵐᵒᵖ) ≃+ LeftGrid k j q' :=
  (gridDual (op_vertexIdempotent_mul j) q q' (subset_card_complement h)).trans gridUnopTwice

private lemma rightGridDual_apply (j : Fin n) (q q' : ℕ) (h : q + q' = n)
    (f : RightGrid k j q →ₗ[(Beilinson k n)ᵐᵒᵖ] (Beilinson k n)ᵐᵒᵖ) (t : Finset (Fin n)) :
    (rightGridDual j q q' h f).val t =
      unop (f (gridVector (op_vertexIdempotent_mul j) q tᶜ)) := rfl

private lemma dual_rightD (i j : Fin n) (h : j.val = i.val + 1)
    (q q' : ℕ) (hc : q + (q' + 1) = n)
    (f : RightGrid k i q →ₗ[(Beilinson k n)ᵐᵒᵖ] (Beilinson k n)ᵐᵒᵖ) :
    rightGridDual j (q + 1) q' (by omega) (f.comp (rightD i j h q vertexWeight)) =
      leftD i j h q' (fun _ => 1) (rightGridDual i q (q' + 1) hc f) := by
  apply Subtype.ext
  funext t
  by_cases ht : t.card = q'
  · have hqc : (q + 1) + q' = n := by omega
    have ht' : tᶜ.card = q + 1 := (subset_card_complement hqc tᶜ).mpr (by simpa)
    rw [rightGridDual_apply]
    change unop (f (rightD i j h q vertexWeight
      (gridVector (op_vertexIdempotent_mul j) (q + 1) tᶜ))) =
      gridBoundary (fun s a => arrow i j h a (cubeSign s a * 1))
        (rightGridDual i q (q' + 1) hc f).val t
    rw [rightD_vector i j h q tᶜ ht', gridBoundary_insert]
    simp only [map_sum, LinearMap.map_smul, smul_eq_mul, Finset.unop_sum, rightGridDual_apply, mul_one]
    apply Finset.sum_congr rfl
    intro a ha
    have he : (insert a t)ᶜ = tᶜ.erase a := by
      ext b
      simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_erase, not_or]
    have hs : cubeSign (k := k) (tᶜ.erase a) a = cubeSign tᶜ a := by
      unfold cubeSign
      rw [Finset.filter_erase, Finset.erase_eq_of_notMem (by simp)]
    have hc' : cubeSign (k := k) tᶜ a * vertexWeight a = cubeSign (insert a t) a := by
      rw [← hs, ← he, cubeSign_complement, compl_compl]
    rw [hc', he, unop_mul, unop_op]
  · rw [grid_apply_of_ne _ ht, grid_apply_of_ne _ ht]

end TransposeRight
end OMA.BeilinsonProof

namespace OMA.BeilinsonProof
open CategoryTheory CategoryTheory.Abelian OMA.S_mo_373814 MulOpposite
universe u

section LeftExt

variable {R : Type u} [Ring R] {ι : Type} [Fintype ι] [DecidableEq ι]

private noncomputable def gridReindex {e e' : R} {p q : ℕ} (he : e = e') (hp : p = q) :
    grid (ι := ι) e p ≃ₗ[R] grid (ι := ι) e' q where
  toFun x := ⟨x.val, by simpa only [← he, ← hp] using x.property⟩
  invFun x := ⟨x.val, by simpa only [he, hp] using x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {k : Type u} [Field k] {n : ℕ}

private lemma leftVertex_eq_rightVertex (j : Fin n) (p r : ℕ) (h : p + r = j.val) :
    leftVertex j p = rightVertex j r :=
  Fin.ext ((show j.val - p = r by omega).trans (rightVertex_val j r (by omega)).symm)

private lemma arrow_congr {i j i' j' : Fin n} (hi : i = i') (hj : j = j')
    (h : j.val = i.val + 1) (h' : j'.val = i'.val + 1) (a : Fin n) (b : k) :
    arrow i j h a b = arrow i' j' h' a b := by
  subst i'
  subst j'
  rfl

private noncomputable def leftDual (j : Fin n) (p r : ℕ) (h : p + r = j.val) :
    Ext (LeftTerm (k := k) (leftVertex j p) p) (regular (Beilinson k n)) 0
      ≃ₗ[(Beilinson k n)ᵐᵒᵖ] rightResolvent (k := k) j r :=
  (extGridDual (vertexIdempotent_mul (leftVertex j p)) p (n - j.val + r)
    (subset_card_complement (by have := j.isLt; omega))).trans
    (gridReindex (congrArg (fun i => op (vertexIdempotent (k := k) i))
      (leftVertex_eq_rightVertex j p r h)) rfl)

private lemma leftDual_apply (j : Fin n) (p r : ℕ) (h : p + r = j.val)
    (x : Ext (LeftTerm (k := k) (leftVertex j p) p) (regular (Beilinson k n)) 0)
    (t : Finset (Fin n)) :
    (leftDual (k := k) j p r h x).val t =
      op ((Ext.homEquiv₀ x).hom (gridVector (vertexIdempotent_mul (leftVertex j p)) p tᶜ)) := rfl

set_option maxHeartbeats 800000 in
private lemma dual_leftStep (j : Fin n) (p r : ℕ) (h : p + 1 + r = j.val)
    (x : Ext (LeftTerm (k := k) (leftVertex j p) p) (regular (Beilinson k n)) 0) :
    leftDual (k := k) j (p + 1) r h ((Ext.mk₀ (leftStep (k := k) j p (by omega))).comp x (zero_add 0)) =
      rightStep (k := k) j r (by omega) (leftDual (k := k) j p (r + 1) (by omega) x) := by
  apply Subtype.ext
  funext t
  rw [leftDual_apply, ext_hom_precomp]
  let d := n - j.val + r
  have e := dual_leftD (leftVertex j (p + 1)) (leftVertex j p)
    (leftVertex_adjacent j p (by omega)) p d (by have := j.isLt; omega) (Ext.homEquiv₀ x).hom
  have et := congrArg (fun z : RightGrid k (leftVertex j (p + 1)) d => z.val t) e
  change op ((Ext.homEquiv₀ x).hom (leftD (leftVertex j (p + 1)) (leftVertex j p)
    (leftVertex_adjacent j p (by omega)) p (fun _ => 1)
    (gridVector (vertexIdempotent_mul (leftVertex j (p + 1))) (p + 1) tᶜ))) =
    gridBoundary (fun s a => op (arrow (leftVertex j (p + 1)) (leftVertex j p)
      (leftVertex_adjacent j p (by omega)) a (cubeSign s a * vertexWeight a)))
      (fun s => op ((Ext.homEquiv₀ x).hom (gridVector (vertexIdempotent_mul (leftVertex j p)) p sᶜ))) t at et
  have ha : (fun (s : Finset (Fin n)) (a : Fin n) => op (arrow (leftVertex j (p + 1))
      (leftVertex j p) (leftVertex_adjacent j p (by omega)) a (cubeSign (k := k) s a * vertexWeight a))) =
      (fun s a => op (arrow (rightVertex j r) (rightVertex j (r + 1))
        (rightVertex_adjacent j r (by omega)) a (cubeSign s a * vertexWeight a))) := by
    funext s a
    exact congrArg op (arrow_congr (leftVertex_eq_rightVertex j (p + 1) r h)
      (leftVertex_eq_rightVertex j p (r + 1) (by omega)) _ _ _ _)
  rw [ha] at et
  exact et

private lemma left_middle_hom_exact (j : Fin n) (p : ℕ) (hp : p + 1 < j.val)
    (f : LeftTerm (k := k) (leftVertex j (p + 1)) (p + 1) ⟶ regular (Beilinson k n))
    (hf : leftStep (k := k) j (p + 1) hp ≫ f = 0) :
    ∃ g : LeftTerm (k := k) (leftVertex j p) p ⟶ regular (Beilinson k n),
      leftStep (k := k) j p (by omega) ≫ g = f := by
  let r := j.val - (p + 2)
  have h₁ : p + 1 + 1 + r = j.val := by omega
  have h₂ : r + 1 < j.val := by omega
  let y := leftDual (k := k) j (p + 1) (r + 1) (by omega) (Ext.mk₀ f)
  have hy : rightStep (k := k) j r (by omega) y = 0 := by
    rw [← dual_leftStep (k := k) j (p + 1) r h₁, Ext.mk₀_comp_mk₀, hf, Ext.mk₀_zero, map_zero]
  obtain ⟨z, hz⟩ := (rightStep_exact j r h₂ y).mp hy
  let e := leftDual (k := k) j p (r + 2) (by omega)
  refine ⟨Ext.homEquiv₀ (e.symm z), ?_⟩
  apply Ext.homEquiv₀.symm.injective
  apply (leftDual (k := k) j (p + 1) (r + 1) (by omega)).injective
  change leftDual (k := k) j (p + 1) (r + 1) (by omega)
    (Ext.mk₀ (leftStep (k := k) j p (by omega) ≫ Ext.homEquiv₀ (e.symm z))) = y
  rw [← Ext.mk₀_comp_mk₀, Ext.mk₀_homEquiv₀_apply, dual_leftStep]
  exact (congrArg (rightStep (k := k) j (r + 1) h₂) (e.apply_symm_apply z)).trans hz

set_option maxHeartbeats 700000 in
private lemma leftExt_zero_below (j : Fin n) (d : ℕ) (hd : d < j.val)
    (x : Ext (vertexSimple k j) (regular (Beilinson k n)) d) : x = 0 := by
  cases d with
  | zero =>
    let r := j.val - 1
    have hr : r + 1 = j.val := by omega
    let f := leftAugZero (k := k) j
    let g := leftStep (k := k) j 0 hd
    have hg : g ≫ f = 0 := hom_pointwise fun y =>
      (leftOnto_exact j 0 hd (g y)).mpr ⟨y, rfl⟩
    let z := (Ext.mk₀ f).comp x (zero_add 0)
    have hz : (Ext.mk₀ g).comp z (zero_add 0) = 0 := by
      dsimp only [z]
      rw [← Ext.comp_assoc_of_third_deg_zero (Ext.mk₀ g) (Ext.mk₀ f) x (zero_add 0), Ext.mk₀_comp_mk₀, hg]
      simp
    have hc : rightStep (k := k) j r (by omega) (leftDual (k := k) j 0 (r + 1) (by omega) z) = 0 := by
      rw [← dual_leftStep (k := k) j 0 r (by omega), hz, map_zero]
    have hdz : leftDual (k := k) j 0 (r + 1) (by omega) z = 0 :=
      (rightStep_top_injective j r hr) (hc.trans (map_zero (rightStep (k := k) j r (by omega)).hom).symm)
    have hzz : z = 0 := (leftDual (k := k) j 0 (r + 1) (by omega)).injective
      (hdz.trans (map_zero _).symm)
    apply Ext.homEquiv₀.injective
    rw [show Ext.homEquiv₀ (0 : Ext (vertexSimple k j) (regular (Beilinson k n)) 0) = 0 from map_zero Ext.addEquiv₀]
    apply hom_of_surj_comp_eq_zero f _ (leftOnto_surjective j 0 (Nat.zero_le _))
    rw [← ext_hom_precomp, show (Ext.mk₀ f).comp x (zero_add 0) = 0 from hzz]
    exact map_zero Ext.addEquiv₀
  | succ d =>
    let e := left_shift (k := k) j d 1 (by omega) (by omega)
    let S := leftSequence (k := k) j d (by omega)
    haveI : Projective S.X₂ := grid_projective _ _ (vertexIdempotent_mul _)
    change Ext (leftSyzygy (k := k) j 0 (Nat.zero_le _)) (regular (Beilinson k n)) (d + 1) at x
    apply e.injective
    change e x = e (0 : Ext (leftSyzygy (k := k) j 0 (Nat.zero_le _)) (regular (Beilinson k n)) (d + 1))
    rw [map_zero]
    apply ext_one_eq_zero_of_hom_extend S (leftSequence_shortExact j d (by omega))
    let a := leftOnto (k := k) j (d + 1) (by omega)
    let c := leftStep (k := k) j (d + 1) hd
    have hc : c ≫ a = 0 := hom_pointwise fun y =>
      (leftOnto_exact j (d + 1) hd (c y)).mpr ⟨y, rfl⟩
    exact hom_exact_extend a S.f c hc (leftOnto_surjective j (d + 1) _)
      (left_middle_hom_exact j d hd)

end LeftExt
end OMA.BeilinsonProof

namespace OMA.BeilinsonProof
open CategoryTheory CategoryTheory.Abelian OMA.S_mo_373814 MulOpposite
open scoped BigOperators
universe u

section Products
variable {R : Type u} [Ring R] {ι : Type} [Fintype ι] [DecidableEq ι]

private abbrev modulePi (M : ι → ModuleCat.{u} R) := ModuleCat.of R (∀ i, M i)

private def piPr (M : ι → ModuleCat.{u} R) (i : ι) : modulePi M ⟶ M i :=
  ModuleCat.ofHom (LinearMap.proj i)

private noncomputable def piIn (M : ι → ModuleCat.{u} R) (i : ι) : M i ⟶ modulePi M :=
  ModuleCat.ofHom (LinearMap.single R (fun i => M i) i)

private lemma pi_sum (M : ι → ModuleCat.{u} R) :
    (∑ i, piPr M i ≫ piIn M i) = 𝟙 (modulePi M) := by
  apply hom_pointwise
  intro x
  funext i
  change ((∑ j, piPr M j ≫ piIn M j).hom x) i = x i
  rw [ModuleCat.hom_sum]
  simp [LinearMap.sum_apply, piPr, piIn, Pi.single_apply, Finset.sum_ite_eq']

private lemma ext_pi_left {M : ι → ModuleCat.{u} R} {Y : ModuleCat.{u} R}
    {d : ℕ} (x : Ext (modulePi M) Y d)
    (h : ∀ i, (Ext.mk₀ (piIn M i)).comp x (zero_add d) = 0) : x = 0 := by
  have he : ∑ i, (Ext.mk₀ (piPr M i)).comp ((Ext.mk₀ (piIn M i)).comp x (zero_add d)) (zero_add d) = x := by
    simp_rw [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]
    have hh : ∑ i, Ext.mk₀ (piPr M i ≫ piIn M i) = Ext.mk₀ (𝟙 (modulePi M)) := by
      rw [← pi_sum M]
      exact (map_sum Ext.addEquiv₀.symm _ _).symm
    change ∑ i, (x.postcomp _ (zero_add d)) (Ext.mk₀ (piPr M i ≫ piIn M i)) = _
    rw [← map_sum, hh]
    simp
  simpa [h] using he.symm

private lemma ext_pi_right {M : ι → ModuleCat.{u} R} {X : ModuleCat.{u} R}
    {d : ℕ} (x : Ext X (modulePi M) d)
    (h : ∀ i, x.comp (Ext.mk₀ (piPr M i)) (add_zero d) = 0) : x = 0 := by
  have he : ∑ i, (x.comp (Ext.mk₀ (piPr M i)) (add_zero d)).comp (Ext.mk₀ (piIn M i)) (add_zero d) = x := by
    simp_rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]
    have hh : ∑ i, Ext.mk₀ (piPr M i ≫ piIn M i) = Ext.mk₀ (𝟙 (modulePi M)) := by
      rw [← pi_sum M]
      exact (map_sum Ext.addEquiv₀.symm _ _).symm
    change ∑ i, (x.precomp _ (add_zero d)) (Ext.mk₀ (piPr M i ≫ piIn M i)) = _
    rw [← map_sum, hh]
    simp
  simpa [h] using he.symm

end Products
end OMA.BeilinsonProof

namespace OMA.BeilinsonProof
open CategoryTheory CategoryTheory.Abelian OMA.S_mo_373814 MulOpposite
universe u

section TopGeneric
variable {R : Type u} [Ring R]

private noncomputable def extOneFromCover (S : ShortComplex (ModuleCat.{u} R)) (hS : S.ShortExact)
    {P : ModuleCat.{u} R} (e : P ≅ S.X₁) :
    Ext P (regular R) 0 →ₗ[Rᵐᵒᵖ] Ext S.X₃ (regular R) 1 :=
  (extPrecomp hS.extClass (add_zero 1)).comp (extIsoPrecomp e 0).symm.toLinearMap

private lemma extOneFromCover_surjective (S : ShortComplex (ModuleCat.{u} R)) (hS : S.ShortExact)
    [Projective S.X₂] {P : ModuleCat.{u} R} (e : P ≅ S.X₁) :
    Function.Surjective (extOneFromCover S hS e) :=
  (connecting_surjective S hS _ 0).comp (extIsoPrecomp e 0).symm.surjective

private lemma extOneFromCover_exact (S : ShortComplex (ModuleCat.{u} R)) (hS : S.ShortExact)
    {P : ModuleCat.{u} R} (e : P ≅ S.X₁) :
    Function.Exact (extPrecomp (Ext.mk₀ (e.hom ≫ S.f)) (zero_add 0))
      (extOneFromCover S hS e) := by
  intro x
  let y := (extIsoPrecomp e 0).symm x
  have hp (z : Ext S.X₂ (regular R) 0) :
      (extIsoPrecomp e 0) ((Ext.mk₀ S.f).comp z (zero_add 0)) =
        (Ext.mk₀ (e.hom ≫ S.f)).comp z (zero_add 0) := by
    change (Ext.mk₀ e.hom).comp ((Ext.mk₀ S.f).comp z (zero_add 0)) (zero_add 0) = _
    rw [← Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]
  change hS.extClass.comp y (add_zero 1) = 0 ↔ _
  constructor
  · intro h
    obtain ⟨z, hz⟩ := Ext.contravariant_sequence_exact₁ hS (regular R) y (add_zero 1) h
    exact ⟨z, (hp z).symm.trans ((congrArg (extIsoPrecomp e 0) hz).trans
      ((extIsoPrecomp e 0).apply_symm_apply x))⟩
  · rintro ⟨z, hz⟩
    have he : (Ext.mk₀ S.f).comp z (zero_add 0) = y :=
      (extIsoPrecomp e 0).injective ((hp z).trans
        (hz.trans ((extIsoPrecomp e 0).apply_symm_apply x).symm))
    rw [← he, ← Ext.comp_assoc_of_third_deg_zero hS.extClass (Ext.mk₀ S.f) z (add_zero 1)]
    simp

private noncomputable def exactQuotientEquiv {M P : ModuleCat.{u} R}
    (U : Submodule R M) (f : M →ₗ[R] P) (hf : Function.Surjective f)
    (he : U = LinearMap.ker f) : (M ⧸ U) ≃ₗ[R] P :=
  LinearEquiv.ofBijective (U.liftQ f he.le) ⟨LinearMap.ker_eq_bot.mp
    (Submodule.ker_liftQ_eq_bot' U f he), fun y => by
      obtain ⟨x, rfl⟩ := hf y
      exact ⟨Submodule.Quotient.mk x, rfl⟩⟩

end TopGeneric
end OMA.BeilinsonProof

namespace OMA.BeilinsonProof
open CategoryTheory CategoryTheory.Abelian OMA.S_mo_373814 MulOpposite
universe u

section LeftDim

variable {k : Type u} [Field k] {n : ℕ}

private noncomputable abbrev leftResolvent (j : Fin n) (p : ℕ) := LeftTerm (k := k) (leftVertex j p) p

private lemma leftResolvent_projective (j : Fin n) (p : ℕ) :
    Projective (leftResolvent (k := k) j p) :=
  grid_projective _ _ (vertexIdempotent_mul _)

private lemma leftSyzygy_top_projective (j : Fin n) (p : ℕ) (hp : p = j.val) :
    Projective (leftSyzygy (k := k) j p (by omega)) := by
  letI := leftResolvent_projective (k := k) j p
  exact Projective.of_iso (pointwiseIso (leftOnto (k := k) j p (by omega))
    ⟨leftOnto_top_injective j hp, leftOnto_surjective j p (by omega)⟩) inferInstance

private lemma leftSyzygy_pd (j : Fin n) (p : ℕ) (hp : p ≤ j.val) :
    HasProjectiveDimensionLT (leftSyzygy (k := k) j p hp) (j.val - p + 1) := by
  induction hp using Nat.decreasingInduction with
  | of_succ p hp ih =>
    have hp' : p < j.val := by omega
    let S := leftSequence (k := k) j p hp'
    have hS := leftSequence_shortExact (k := k) j p hp'
    haveI : Projective S.X₂ := leftResolvent_projective j p
    have h : HasProjectiveDimensionLT S.X₁ (j.val - (p + 1) + 1) := ih
    have he : j.val - p + 1 = (j.val - (p + 1) + 1) + 1 := by omega
    rw [he]
    exact hS.hasProjectiveDimensionLT_X₃ _ h inferInstance
  | self =>
    rw [Nat.sub_self, Nat.zero_add]
    haveI := leftSyzygy_top_projective (k := k) j j.val rfl
    infer_instance

private lemma leftExt_zero_above (j : Fin n) (p : ℕ) (hp : j.val < p)
    (x : Ext (vertexSimple k j) (regular (Beilinson k n)) p) : x = 0 := by
  haveI : HasProjectiveDimensionLT (vertexSimple k j) (j.val + 1) :=
    leftSyzygy_pd j 0 (Nat.zero_le _)
  exact x.eq_zero_of_hasProjectiveDimensionLT (j.val + 1) (by omega)

end LeftDim
end OMA.BeilinsonProof

namespace OMA.BeilinsonProof
open CategoryTheory CategoryTheory.Abelian OMA.S_mo_373814 MulOpposite
universe u

section Filtration
variable {k : Type u} [Field k] {n : ℕ}

private noncomputable def rowCut (d : ℕ) : Submodule (Beilinson k n) (Beilinson k n) where
  carrier := {a | ∀ (r c : Fin n), d < r.val → a.val r c = 0}
  zero_mem' := by
    intro r c hr
    change (0 : Matrix (Fin n) (Fin n) (Poly k n)) r c = 0
    simp
  add_mem' {a b} ha hb := by
    intro r c hr
    change a.val r c + b.val r c = 0
    rw [ha r c hr, hb r c hr, add_zero]
  smul_mem' a b hb := by
    intro r c hr
    change (a.val * b.val) r c = 0
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro t ht
    by_cases hrt : r ≤ t
    · have h : r.val ≤ t.val := hrt
      rw [hb t c (by omega), mul_zero]
    · rw [a.property.1 r t (lt_of_not_ge hrt), zero_mul]

private noncomputable abbrev rowTrunc (d : ℕ) := ModuleCat.of (Beilinson k n) (rowCut (k := k) (n := n) d)

private lemma rowCut_mono {a b : ℕ} (h : a ≤ b) :
    rowCut (k := k) (n := n) a ≤ rowCut b :=
  fun _ hx r c hr => hx r c (by omega)

private abbrev rowSpace (j : Fin n) :=
    ∀ c : {c : Fin n // j ≤ c}, MvPolynomial.homogeneousSubmodule (Fin n) k (c.val.val - j.val)

private noncomputable instance rowSpace_finite (j : Fin n) : Module.Finite k (rowSpace (k := k) j) := by
  classical
  letI (c : {c : Fin n // j ≤ c}) :
      Module.Finite k (MvPolynomial.homogeneousSubmodule (Fin n) k (c.val.val - j.val)) :=
    Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg (Fin n) k _)
  infer_instance

private noncomputable abbrev rowModule (j : Fin n) :=
  letI : Module (Beilinson k n) (rowSpace (k := k) j) := Module.compHom _ (vertexCharacter j)
  ModuleCat.of (Beilinson k n) (rowSpace (k := k) j)

private lemma row_mul_entry (j c : Fin n) (a : Beilinson k n) (x : rowTrunc (k := k) j.val) :
    (a.val * x.val.val) j c = a.val j j * x.val.val j c := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · intro l _ hlj
    rcases lt_or_gt_of_ne hlj with h | h
    · rw [a.property.1 _ _ h, zero_mul]
    · rw [x.property l c h, mul_zero]
  · simp

private noncomputable def rowProject (j : Fin n) : rowTrunc (k := k) j.val ⟶ rowModule (k := k) j := by
  letI : Module (Beilinson k n) (rowSpace (k := k) j) := Module.compHom _ (vertexCharacter j)
  exact ModuleCat.ofHom {
    toFun x := fun c => ⟨x.val.val j c.val, x.val.property.2 _ _⟩
    map_add' x y := rfl
    map_smul' a x := by
      funext c
      apply Subtype.ext
      change (a.val * x.val.val) j c.val = vertexCharacter j a • x.val.val j c.val
      rw [row_mul_entry, MvPolynomial.smul_eq_C_mul]
      congr 1
      apply MvPolynomial.ext
      intro α
      by_cases hα : α = 0
      · subst α
        simp [vertexCharacter, MvPolynomial.constantCoeff, MvPolynomial.coeff_C]
      · rw [MvPolynomial.coeff_C, if_neg (Ne.symm hα)]
        by_contra hh
        have hd := poly_homogeneous_iff.mp (a.property.2 j j) α hh
        exact hα ((Finsupp.degree_eq_zero_iff α).mp (by omega)) }

private lemma rowProject_surjective (j : Fin n) : Function.Surjective (rowProject (k := k) j) := by
  classical
  intro x
  let f (c : Fin n) : Poly k n := if h : j ≤ c then (x ⟨c, h⟩).val else 0
  have hf (c : Fin n) (α : Fin n →₀ ℕ) (hα : MvPolynomial.coeff α (f c) ≠ 0) :
      j.val + α.degree = c.val := by
    by_cases hc : j ≤ c
    · simp only [f, dif_pos hc] at hα
      have hdeg := poly_homogeneous_iff.mp (x ⟨c, hc⟩).property α hα
      change α.degree = c.val - j.val at hdeg
      have : j.val ≤ c.val := hc
      omega
    · exact (hα (by simp [f, hc])).elim
  let a := rightRow j f hf
  refine ⟨⟨a, ?_⟩, ?_⟩
  · intro r c hr
    change (if r = j then f c else 0) = 0
    exact if_neg (fun e => by subst r; omega)
  · funext c
    apply Subtype.ext
    change (if j = j then f c.val else 0) = _
    simp [f, c.property]

private noncomputable def rowIncl (d : ℕ) :
    rowTrunc (k := k) (n := n) d ⟶ rowTrunc (d + 1) :=
  ModuleCat.ofHom (Submodule.inclusion (rowCut_mono (Nat.le_succ d)))

private lemma rowIncl_injective (d : ℕ) : Function.Injective (rowIncl (k := k) (n := n) d) :=
  fun _ _ h => Subtype.ext (congrArg (fun z : rowTrunc (k := k) (n := n) (d + 1) => z.val) h)

private lemma rowSequence_exact (d : ℕ) (h : d + 1 < n) :
    Function.Exact (rowIncl (k := k) (n := n) d)
      (rowProject (k := k) (⟨d + 1, h⟩ : Fin n)) := by
  classical
  intro x
  constructor
  · intro hx
    refine ⟨⟨x.val, ?_⟩, rfl⟩
    intro r c hr
    by_cases hrr : d + 1 < r.val
    · exact x.property r c hrr
    · have he : r = (⟨d + 1, h⟩ : Fin n) := Fin.ext (show r.val = d + 1 by omega)
      subst r
      by_cases hc : (⟨d + 1, h⟩ : Fin n) ≤ c
      · exact congrArg (fun y : rowModule (k := k) (⟨d + 1, h⟩ : Fin n) => (y ⟨c, hc⟩).val) hx
      · exact x.val.property.1 _ _ (lt_of_not_ge hc)
  · rintro ⟨y, rfl⟩
    funext c
    apply Subtype.ext
    exact y.property _ c.val (Nat.lt_succ_self d)

private noncomputable def rowSequence (d : ℕ) (h : d + 1 < n) :
    ShortComplex (ModuleCat.{u} (Beilinson k n)) :=
  ShortComplex.mk (rowIncl (k := k) d) (rowProject (k := k) (⟨d + 1, h⟩ : Fin n))
    (hom_pointwise fun x => (rowSequence_exact d h _).mpr ⟨x, rfl⟩)

private lemma rowSequence_shortExact (d : ℕ) (h : d + 1 < n) :
    (rowSequence (k := k) d h).ShortExact :=
  ModuleCat.shortComplex_shortExact _ (rowSequence_exact d h)
    (rowIncl_injective d) (rowProject_surjective _)

private noncomputable def rowZeroIso (h : 0 < n) :
    rowTrunc (k := k) (n := n) 0 ≅ rowModule (k := k) (⟨0, h⟩ : Fin n) := by
  classical
  let j : Fin n := ⟨0, h⟩
  refine pointwiseIso (rowProject j) ⟨?_, rowProject_surjective j⟩
  intro x y he
  apply Subtype.ext
  apply Subtype.ext
  apply Matrix.ext
  intro r c
  by_cases hr : r = j
  · subst r
    exact congrArg (fun z : rowModule (k := k) j => (z ⟨c, Nat.zero_le _⟩).val) he
  · have hpos : 0 < r.val := by
      by_contra hn
      exact hr (Fin.ext (show r.val = 0 by omega))
    rw [x.property r c hpos, y.property r c hpos]

private noncomputable def rowProductIso (j : Fin n) :
    rowModule (k := k) j ≅
      ModuleCat.of (Beilinson k n) (Fin (Module.finrank k (rowSpace (k := k) j)) → vertexSimple k j) := by
  classical
  letI : Module (Beilinson k n) (rowSpace (k := k) j) := Module.compHom _ (vertexCharacter j)
  letI : Module (Beilinson k n) k := Module.compHom _ (vertexCharacter j)
  let b := Module.finBasis k (rowSpace (k := k) j)
  let e := b.equivFun
  let f : rowModule (k := k) j →ₗ[Beilinson k n]
      (Fin (Module.finrank k (rowSpace (k := k) j)) → vertexSimple k j) := {
    __ := e.toAddEquiv.toAddMonoidHom
    map_smul' a x := by
      change e (vertexCharacter j a • x) = _
      rw [map_smul]
      rfl }
  exact pointwiseIso (ModuleCat.ofHom f) e.bijective

end Filtration
end OMA.BeilinsonProof

namespace OMA.BeilinsonProof
open CategoryTheory CategoryTheory.Abelian OMA.S_mo_373814 MulOpposite
open scoped BigOperators
universe u

section Exact
variable {R : Type u} [Ring R]

private lemma extRestriction_exact (S : ShortComplex (ModuleCat.{u} R)) (hS : S.ShortExact) (q : ℕ) :
    Function.Exact (extPrecomp (Ext.mk₀ S.g) (zero_add q))
      (extPrecomp (Ext.mk₀ S.f) (zero_add q)) := by
  intro x
  change (Ext.mk₀ S.f).comp x (zero_add q) = 0 ↔ _
  refine ⟨Ext.contravariant_sequence_exact₂ hS (regular R) x, ?_⟩
  rintro ⟨y, rfl⟩
  change (Ext.mk₀ S.f).comp ((Ext.mk₀ S.g).comp y (zero_add q)) (zero_add q) = 0
  rw [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, S.zero]
  simp

private lemma extConnect_exact (S : ShortComplex (ModuleCat.{u} R)) (hS : S.ShortExact) (q : ℕ) :
    Function.Exact (extPrecomp (Ext.mk₀ S.f) (zero_add q))
      (extPrecomp hS.extClass (show 1 + q = q + 1 by omega)) := by
  intro x
  change hS.extClass.comp x (show 1 + q = q + 1 by omega) = 0 ↔ _
  refine ⟨Ext.contravariant_sequence_exact₁ hS (regular R) x (by omega), ?_⟩
  rintro ⟨y, rfl⟩
  change hS.extClass.comp ((Ext.mk₀ S.f).comp y (zero_add q)) (show 1 + q = q + 1 by omega) = 0
  rw [← Ext.comp_assoc_of_second_deg_zero]
  simp

private lemma extQuot_exact (S : ShortComplex (ModuleCat.{u} R)) (hS : S.ShortExact) (q : ℕ) :
    Function.Exact (extPrecomp hS.extClass (show 1 + q = q + 1 by omega))
      (extPrecomp (Ext.mk₀ S.g) (zero_add (q + 1))) := by
  intro x
  change (Ext.mk₀ S.g).comp x (zero_add (q + 1)) = 0 ↔ _
  refine ⟨fun h => Ext.contravariant_sequence_exact₃ hS (regular R) x h (by omega), ?_⟩
  rintro ⟨y, rfl⟩
  change (Ext.mk₀ S.g).comp (hS.extClass.comp y (show 1 + q = q + 1 by omega)) (zero_add (q + 1)) = 0
  have hh := Ext.comp_assoc (Ext.mk₀ S.g) hS.extClass y (zero_add 1)
    (show 1 + q = q + 1 by omega) (show 0 + 1 + q = q + 1 by omega)
  rw [← hh]
  simp

private lemma exact_linear_injective {A B C : Type u} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C) (h : Function.Exact f g) (hf : ∀ a, f a = 0) :
    Function.Injective g := by
  apply (LinearMap.ker_eq_bot).mp
  rw [Submodule.eq_bot_iff]
  intro x hx
  obtain ⟨y, hy⟩ := (h x).mp hx
  exact hy ▸ hf y

private lemma exact_linear_surjective {A B C : Type u} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C) (h : Function.Exact f g) (hg : ∀ b, g b = 0) :
    Function.Surjective f :=
  fun x => (h x).mp (hg x)

private lemma piIn_piPr {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : ι → ModuleCat.{u} R) (i j : ι) (h : i ≠ j) :
    piIn M i ≫ piPr M j = 0 := by
  apply hom_pointwise
  intro x
  exact Pi.single_eq_of_ne (Ne.symm h) _

private lemma piIn_piPr_self {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : ι → ModuleCat.{u} R) (i : ι) : piIn M i ≫ piPr M i = 𝟙 _ := by
  apply hom_pointwise
  intro x
  exact @Pi.single_eq_same _ (fun i => M i) _ _ i x

private noncomputable def extPiEquiv {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : ι → ModuleCat.{u} R) (q : ℕ) :
    Ext (modulePi M) (regular R) q ≃ₗ[Rᵐᵒᵖ] (∀ i, Ext (M i) (regular R) q) := by
  classical
  let F := LinearMap.pi fun i => extPrecomp (Ext.mk₀ (piIn M i)) (zero_add q)
  refine LinearEquiv.ofBijective F ⟨(LinearMap.ker_eq_bot).mp ?_, ?_⟩
  · rw [Submodule.eq_bot_iff]
    intro x hx
    exact ext_pi_left x fun i => congrFun (show F x = 0 from hx) i
  · intro x
    refine ⟨∑ j, (extPrecomp (Ext.mk₀ (piPr M j)) (zero_add q)) (x j), ?_⟩
    funext i
    change extPrecomp (Ext.mk₀ (piIn M i)) (zero_add q) (∑ j, _) = x i
    rw [map_sum, Finset.sum_eq_single i]
    · change (Ext.mk₀ (piIn M i)).comp ((Ext.mk₀ (piPr M i)).comp (x i) (zero_add q)) (zero_add q) = x i
      rw [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, piIn_piPr_self]
      simp
    · intro j _ hji
      change (Ext.mk₀ (piIn M i)).comp ((Ext.mk₀ (piPr M j)).comp (x j) (zero_add q)) (zero_add q) = 0
      rw [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, piIn_piPr M i j hji.symm]
      simp
    · simp

private noncomputable def regularExtEquiv :
    Ext (regular R) (regular R) 0 ≃ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ where
  toFun x := op (Ext.homEquiv₀ x (1 : R))
  invFun a := Ext.mk₀ (rightMultiplication (unop a))
  left_inv x := by
    apply Ext.homEquiv₀.injective
    change Ext.homEquiv₀ (Ext.homEquiv₀.symm (rightMultiplication (Ext.homEquiv₀ x (1 : R)))) = Ext.homEquiv₀ x
    rw [Equiv.apply_symm_apply]
    apply hom_pointwise
    intro r
    change r * Ext.homEquiv₀ x (1 : R) = Ext.homEquiv₀ x r
    rw [← smul_eq_mul, ← (Ext.homEquiv₀ x).hom.map_smul]
    simp
  right_inv a := by
    change op (Ext.homEquiv₀ (Ext.homEquiv₀.symm (rightMultiplication (unop a))) (1 : R)) = a
    rw [Equiv.apply_symm_apply]
    change op (1 * unop a) = a
    simp
  map_add' x y := by
    change op (Ext.addEquiv₀ (x + y) (1 : R)) = _
    rw [map_add]
    rfl
  map_smul' a x := by
    change op (Ext.homEquiv₀ (x.comp (Ext.mk₀ (rightMultiplication (unop a))) (add_zero 0)) (1 : R)) = _
    rw [ext_hom_postcomp]
    exact op_mul _ _

end Exact
end OMA.BeilinsonProof

namespace OMA.BeilinsonProof
open CategoryTheory CategoryTheory.Abelian OMA.S_mo_373814 MulOpposite
universe u

section RowExt
variable {k : Type u} [Field k] {n : ℕ}

private noncomputable abbrev rowExt (d q : ℕ) :=
  ModuleCat.of (Beilinson k n)ᵐᵒᵖ (Ext (rowTrunc (k := k) (n := n) d) (regular (Beilinson k n)) q)

private noncomputable abbrev layerExt (j : Fin n) (q : ℕ) :=
  ModuleCat.of (Beilinson k n)ᵐᵒᵖ (Ext (rowModule (k := k) j) (regular (Beilinson k n)) q)

private noncomputable def layerExtPi (j : Fin n) (q : ℕ) :=
  (extIsoPrecomp (rowProductIso (k := k) j) q).symm.trans
    (extPiEquiv (fun _ : Fin (Module.finrank k (rowSpace (k := k) j)) => vertexSimple k j) q)

private lemma layerExt_zero (j : Fin n) (q : ℕ) (hq : q ≠ j.val)
    (x : layerExt (k := k) j q) : x = 0 := by
  apply (layerExtPi (k := k) j q).injective
  rw [map_zero]
  funext i
  rcases lt_or_gt_of_ne hq with h | h
  · exact leftExt_zero_below j q h _
  · exact leftExt_zero_above j q h _

private noncomputable abbrev rowRestrict (d q : ℕ) (h : d + 1 < n) :
    rowExt (k := k) (n := n) (d + 1) q →ₗ[(Beilinson k n)ᵐᵒᵖ] rowExt (k := k) (n := n) d q :=
  extPrecomp (Ext.mk₀ (rowSequence (k := k) d h).f) (zero_add q)

private noncomputable abbrev layerMap (d q : ℕ) (h : d + 1 < n) :
    layerExt (k := k) ⟨d + 1, h⟩ q →ₗ[(Beilinson k n)ᵐᵒᵖ] rowExt (k := k) (n := n) (d + 1) q :=
  extPrecomp (Ext.mk₀ (rowSequence (k := k) d h).g) (zero_add q)

private noncomputable abbrev rowConnect (d q : ℕ) (h : d + 1 < n) :
    rowExt (k := k) (n := n) d q →ₗ[(Beilinson k n)ᵐᵒᵖ] layerExt (k := k) ⟨d + 1, h⟩ (q + 1) :=
  extPrecomp (rowSequence_shortExact (k := k) d h).extClass (show 1 + q = q + 1 by omega)

private noncomputable def rowFullIso (hn : 0 < n) :
    rowTrunc (k := k) (n := n) (n - 1) ≅ regular (Beilinson k n) :=
  pointwiseIso (ModuleCat.ofHom (rowCut (k := k) (n := n) (n - 1)).subtype)
    ⟨Subtype.val_injective, fun a => ⟨⟨a, fun r _ h => False.elim (by have := r.isLt; omega)⟩, rfl⟩⟩

private lemma rowExt_high (d q : ℕ) (hd : d < n) (hq : d < q)
    (x : rowExt (k := k) (n := n) d q) : x = 0 := by
  induction d with
  | zero =>
    let e := extIsoPrecomp (rowZeroIso (k := k) (by omega : 0 < n)) q
    apply e.symm.injective
    rw [map_zero]
    exact layerExt_zero ⟨0, hd⟩ q (by simpa using Nat.ne_of_gt hq) _
  | succ d ih =>
    have h := extRestriction_exact (rowSequence (k := k) d hd)
      (rowSequence_shortExact (k := k) d hd) q
    obtain ⟨y, hy⟩ := (h x).mp (ih (by omega) (by omega) (rowRestrict (k := k) d q hd x))
    change layerMap (k := k) d q hd y = x at hy
    rw [← hy, layerExt_zero ⟨d + 1, hd⟩ q (by exact Nat.ne_of_gt hq) y, map_zero]

private noncomputable def rowRestrictEquiv (d q : ℕ) (h : d + 1 < n) (hq : q < d) :
    rowExt (k := k) (n := n) (d + 1) q ≃ₗ[(Beilinson k n)ᵐᵒᵖ] rowExt (k := k) (n := n) d q :=
  LinearEquiv.ofBijective (rowRestrict (k := k) d q h) ⟨
    exact_linear_injective (layerMap (k := k) d q h) _ (extRestriction_exact _ (rowSequence_shortExact d h) q)
      (fun x => by rw [layerExt_zero ⟨d + 1, h⟩ q (by change q ≠ d + 1; omega) x, map_zero]),
    exact_linear_surjective _ (rowConnect (k := k) d q h) (extConnect_exact _ (rowSequence_shortExact d h) q)
      (fun x => layerExt_zero ⟨d + 1, h⟩ (q + 1) (by change q + 1 ≠ d + 1; omega) _)⟩

private noncomputable def rowExt_toFull (d q : ℕ) (hd : d ≤ n - 1) (hq : q < d) (hn : 0 < n) :
    Ext (regular (Beilinson k n)) (regular (Beilinson k n)) q ≃ₗ[(Beilinson k n)ᵐᵒᵖ]
      rowExt (k := k) (n := n) d q := by
  induction hd using Nat.decreasingInduction with
  | self => exact extIsoPrecomp (rowFullIso (k := k) hn) q
  | of_succ d hd ih =>
    exact (ih (by omega)).trans (rowRestrictEquiv (k := k) d q (by omega) hq)

private lemma rowExt_low (d q : ℕ) (hd : d < n) (hq : q < d) (hq' : 0 < q)
    (x : rowExt (k := k) (n := n) d q) : x = 0 := by
  let e := rowExt_toFull (k := k) (n := n) d q (by omega) hq (by omega)
  apply e.symm.injective
  rw [map_zero]
  cases q with
  | zero => omega
  | succ q => exact Ext.eq_zero_of_projective (e.symm x)

private lemma rowExt_full_zero (hn : 0 < n) (q : ℕ) (hq : 0 < q)
    (x : rowExt (k := k) (n := n) (n - 1) q) : x = 0 := by
  let e := extIsoPrecomp (rowFullIso (k := k) (n := n) hn) q
  apply e.symm.injective
  rw [map_zero]
  cases q with
  | zero => omega
  | succ q => exact Ext.eq_zero_of_projective (e.symm x)

end RowExt
end OMA.BeilinsonProof

namespace OMA.BeilinsonProof
open CategoryTheory CategoryTheory.Abelian OMA.S_mo_373814 MulOpposite
universe u

section LeftTop
variable {k : Type u} [Field k] {n : ℕ}

private noncomputable def leftTopCover (j : Fin n) (p : ℕ) (hp : p + 1 = j.val) :
    LeftTerm (k := k) (leftVertex j (p + 1)) (p + 1) ≅
      (leftSequence (k := k) j p (by omega)).X₁ :=
  pointwiseIso (leftOnto j (p + 1) (by omega))
    ⟨leftOnto_top_injective j hp, leftOnto_surjective j (p + 1) _⟩

private noncomputable def leftTopFromGrid (j : Fin n) (p : ℕ) (hp : p + 1 = j.val) :
    rightResolvent (k := k) j 0 →ₗ[(Beilinson k n)ᵐᵒᵖ]
      Ext (vertexSimple k j) (regular (Beilinson k n)) (p + 1) :=
  (left_shift (k := k) j p 1 (by omega) (by omega)).symm.toLinearMap.comp
    ((extOneFromCover (leftSequence j p (by omega)) (leftSequence_shortExact j p (by omega))
      (leftTopCover (k := k) j p hp)).comp (leftDual (k := k) j (p + 1) 0 (by omega)).symm.toLinearMap)

private lemma leftTopFromGrid_surjective (j : Fin n) (p : ℕ) (hp : p + 1 = j.val) :
    Function.Surjective (leftTopFromGrid (k := k) j p hp) := by
  haveI : Projective (leftSequence (k := k) j p (by omega)).X₂ :=
    grid_projective _ _ (vertexIdempotent_mul _)
  exact (left_shift (k := k) j p 1 (by omega) (by omega)).symm.surjective.comp
    ((extOneFromCover_surjective _ _ (leftTopCover (k := k) j p hp)).comp
      (leftDual (k := k) j (p + 1) 0 (by omega)).symm.surjective)

set_option maxHeartbeats 850000 in
private lemma leftTopFromGrid_exact (j : Fin n) (p : ℕ) (hp : p + 1 = j.val) :
    Function.Exact (rightStep (k := k) j 0 (by omega)) (leftTopFromGrid (k := k) j p hp) := by
  intro y
  let q := extOneFromCover (leftSequence (k := k) j p (by omega))
    (leftSequence_shortExact j p (by omega)) (leftTopCover (k := k) j p hp)
  let e := leftDual (k := k) j (p + 1) 0 (by omega)
  let s := left_shift (k := k) j p 1 (by omega) (by omega)
  change s.symm (q (e.symm y)) = 0 ↔ _
  have hz : s.symm (q (e.symm y)) = 0 ↔ q (e.symm y) = 0 :=
    (s.symm.map_eq_zero_iff : _)
  rw [hz]
  have he := extOneFromCover_exact (leftSequence (k := k) j p (by omega))
    (leftSequence_shortExact j p (by omega)) (leftTopCover (k := k) j p hp) (e.symm y)
  change q (e.symm y) = 0 ↔ ∃ z, (Ext.mk₀ (leftStep (k := k) j p (by omega))).comp z (zero_add 0) = e.symm y at he
  rw [he]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨leftDual (k := k) j p 1 (by omega) z, ?_⟩
    rw [← dual_leftStep (k := k) j p 0 (by omega), hz]
    exact e.apply_symm_apply y
  · rintro ⟨z, rfl⟩
    let t := leftDual (k := k) j p 1 (by omega)
    refine ⟨t.symm z, e.injective ?_⟩
    rw [show e ((Ext.mk₀ (leftStep (k := k) j p (by omega))).comp (t.symm z) (zero_add 0)) =
      rightStep (k := k) j 0 (by omega) (t (t.symm z)) from dual_leftStep (k := k) j p 0 (by omega) _,
      t.apply_symm_apply, e.apply_symm_apply]

private noncomputable def leftTopEquivAt (j : Fin n) (p : ℕ) (hp : p = j.val) :
    Ext (vertexSimple k j) (regular (Beilinson k n)) p ≃ₗ[(Beilinson k n)ᵐᵒᵖ]
      (rightTopExt (k := k) j) := by
  cases p with
  | zero =>
    let a := leftOnto (k := k) j 0 (Nat.zero_le _)
    let e := pointwiseIso a ⟨leftOnto_top_injective j hp, leftOnto_surjective j 0 _⟩
    let g := rightAug (k := k) j
    let h := LinearEquiv.ofBijective g.hom ⟨rightAug_injective j hp.symm, rightAug_surjective j⟩
    exact ((extIsoPrecomp e 0).trans (leftDual (k := k) j 0 0 (by omega))).trans h
  | succ p =>
    have hker : rightAugSubmodule (k := k) j = LinearMap.ker (leftTopFromGrid (k := k) j p hp) := by
      rw [rightAugSubmodule, dif_pos (by omega : 0 < j.val)]
      ext y
      exact ((leftTopFromGrid_exact j p hp) y).symm
    exact (exactQuotientEquiv (P := ModuleCat.of (Beilinson k n)ᵐᵒᵖ
      (Ext (vertexSimple k j) (regular (Beilinson k n)) (p + 1)))
      (rightAugSubmodule (k := k) j) (leftTopFromGrid (k := k) j p hp)
      (leftTopFromGrid_surjective j p hp) hker).symm

private noncomputable def leftTopEquiv (j : Fin n) :
    Ext (vertexSimple k j) (regular (Beilinson k n)) j.val ≃ₗ[(Beilinson k n)ᵐᵒᵖ]
      (rightTopExt (k := k) j) :=
  leftTopEquivAt j j.val rfl

private lemma rightStep_column_zero (j : Fin n) (h : 0 < j.val)
    (x : rightResolvent (k := k) j 1) (s : Finset (Fin n)) :
    rightRead (rightStep (k := k) j 0 h x) (rightVertex j 0) s = 0 := by
  have hj : rightVertex j 0 < rightVertex j 1 := by
    change (rightVertex j 0).val < (rightVertex j 1).val
    have he := rightVertex_adjacent j 0 h
    change (rightVertex j 1).val = (rightVertex j 0).val + 1 at he
    omega
  have hz : rightRead x (rightVertex j 0) = 0 := by
    funext t
    exact (unop (x.val t)).property.1 _ _ hj
  change rightRead (rightD _ _ (rightVertex_adjacent j 0 h) (n - j.val + 0) vertexWeight x)
    (rightVertex j 0) s = 0
  rw [rightRead_d, hz, map_zero]
  rfl

private lemma rightTopExt_nontrivial (j : Fin n) : Nontrivial (rightTopExt (k := k) j) := by
  classical
  obtain ⟨s, _, hs⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin n))) (n := n - j.val) (by simp)
  let c := rightVertex j 0
  let x : rightResolvent (k := k) j 0 :=
    gridVector (op_vertexIdempotent_mul c) (n - j.val + 0) s
  have hx : rightRead x c s = (1 : Poly k n) := by
    change (unop ((gridVector (op_vertexIdempotent_mul c) (n - j.val + 0) s).val s)).val c c = 1
    rw [gridVector_apply, if_pos ⟨rfl, hs⟩]
    simp [vertexIdempotent, entry]
  refine ⟨⟨rightAug j x, 0, ?_⟩⟩
  intro h
  by_cases hj : 0 < j.val
  · obtain ⟨y, hy⟩ := (rightAug_exact j hj x).mp h
    rw [← hy, rightStep_column_zero] at hx
    exact zero_ne_one hx
  · have hinj := rightAug_injective (k := k) j (by omega)
    have hx' : x = 0 := hinj (h.trans (map_zero (rightAug (k := k) j).hom).symm)
    rw [hx', rightRead_zero] at hx
    exact zero_ne_one hx

private lemma grade_vertex (j : Fin n) :
    grade (vertexSimple k j) = (j.val : ℕ∞) := by
  letI := rightTopExt_nontrivial (k := k) j
  have hnt : Nontrivial (Ext (vertexSimple k j) (regular (Beilinson k n)) j.val) :=
    (leftTopEquiv (k := k) j).symm.injective.nontrivial
  apply le_antisymm
  · exact sInf_le ⟨j.val, rfl, hnt⟩
  · apply le_sInf
    rintro _ ⟨p, rfl, hp⟩
    apply ENat.coe_le_coe.mpr
    by_contra h
    obtain ⟨x, y, hxy⟩ := hp.exists_pair_ne
    exact hxy ((leftExt_zero_below (k := k) j p (by omega) x).trans
      (leftExt_zero_below (k := k) j p (by omega) y).symm)

end LeftTop
end OMA.BeilinsonProof

namespace OMA.BeilinsonProof
open CategoryTheory CategoryTheory.Abelian OMA.S_mo_373814 MulOpposite
universe u

section RightExt
variable {k : Type u} [Field k] {n : ℕ}

private noncomputable abbrev rightRegular := regular (Beilinson k n)ᵐᵒᵖ

set_option maxHeartbeats 900000 in
private lemma right_middle_hom_exact (j : Fin n) (p : ℕ) (hp : p + 1 < j.val)
    (f : rightResolvent (k := k) j (p + 1) ⟶ rightRegular (k := k) (n := n))
    (hf : rightStep j (p + 1) hp ≫ f = 0) :
    ∃ g : rightResolvent (k := k) j p ⟶ rightRegular (k := k) (n := n),
      rightStep j p (by omega) ≫ g = f := by
  let d := j.val - (p + 2)
  let q := n - j.val + p
  have hq : q + (d + 1 + 1) = n := by have := j.isLt; omega
  let e := rightGridDual (k := k) (rightVertex j (p + 1)) (q + 1) (d + 1) (by omega)
  let y := e f.hom
  have hy : leftD (rightVertex j (p + 1)) (rightVertex j (p + 2))
      (rightVertex_adjacent j (p + 1) hp) d (fun _ => 1) y = 0 := by
    rw [← dual_rightD]
    have h : f.hom.comp (rightD _ _ (rightVertex_adjacent j (p + 1) hp) (q + 1) vertexWeight) = 0 :=
      congrArg ModuleCat.Hom.hom hf
    rw [h, map_zero]
  obtain ⟨z, hz⟩ := left_lift_cycle (rightVertex j p) (rightVertex j (p + 1))
    (rightVertex j (p + 2)) (rightVertex_adjacent j p (by omega))
    (rightVertex_adjacent j (p + 1) hp) d _ (by simp) y hy
  let e' := rightGridDual (k := k) (rightVertex j p) q (d + 1 + 1) hq
  refine ⟨ModuleCat.ofHom (e'.symm z), ModuleCat.hom_ext (e.injective ?_)⟩
  change rightGridDual _ (q + 1) (d + 1) (by omega)
    ((e'.symm z).comp (rightD _ _ (rightVertex_adjacent j p (by omega)) q vertexWeight)) = y
  rw [dual_rightD]
  exact (congrArg (leftD _ _ (rightVertex_adjacent j p (by omega)) (d + 1) (fun _ => 1))
    (e'.apply_symm_apply z)).trans hz

private lemma rightExt_zero_below (j : Fin n) (p d : ℕ) (hd : 0 < d) (hp : p + d < j.val)
    (x : Ext (rightSyzygy (k := k) j p (by omega)) (rightRegular (k := k) (n := n)) d) :
    x = 0 := by
  induction d generalizing p with
  | zero => omega
  | succ d ih =>
    let S := rightSequence (k := k) j p (by omega)
    have hS := rightSequence_shortExact (k := k) j p (by omega)
    haveI : Projective S.X₂ := rightResolvent_projective j p
    cases d with
    | zero =>
      apply ext_one_eq_zero_of_hom_extend S hS
      let a := rightOnto (k := k) j (p + 1) (by omega)
      let c := rightStep (k := k) j (p + 1) (by omega)
      have hc : c ≫ a = 0 := hom_pointwise fun y =>
        (rightOnto_exact j (p + 1) (by omega) (c y)).mpr ⟨y, rfl⟩
      exact hom_exact_extend a S.f c hc (rightOnto_surjective j (p + 1) _)
        (right_middle_hom_exact j p (by omega))
    | succ d =>
      exact ext_shift_zero S hS _ (d + 1) (ih (p + 1) (by omega) (by omega)) x

private lemma rightGrid_smul (j : Fin n) (q q' : ℕ) (h : q + q' = n)
    (a : Beilinson k n)
    (x : Ext (RightTerm (k := k) j q) (rightRegular (k := k) (n := n)) 0) :
    rightGridDual j q q' h (Ext.homEquiv₀ (op (op a) • x)).hom =
      a • rightGridDual j q q' h (Ext.homEquiv₀ x).hom := by
  apply Subtype.ext
  funext t
  rw [rightGridDual_apply]
  change unop ((Ext.homEquiv₀ (x.comp (Ext.mk₀ (rightMultiplication (op a))) (add_zero 0))).hom
    (gridVector (op_vertexIdempotent_mul j) q tᶜ)) =
    a * (rightGridDual j q q' h (Ext.homEquiv₀ x).hom).val t
  rw [ext_hom_postcomp, rightGridDual_apply]
  exact unop_mul _ _

private lemma vertexCharacter_idempotent_ne (j r : Fin n) (h : j ≠ r) :
    vertexCharacter j (vertexIdempotent (k := k) r) = 0 := by
  change MvPolynomial.constantCoeff (Matrix.single r r (1 : Poly k n) j j) = 0
  simp [Matrix.single, Ne.symm h]

set_option maxHeartbeats 900000 in
private lemma rightExt_top_one (j r : Fin n) (hr : r ≠ j) (p : ℕ) (hp : p + 1 = j.val)
    (x : Ext (rightSyzygy (k := k) j p (by omega)) (rightRegular (k := k) (n := n)) 1) :
    op (op (vertexIdempotent (k := k) r)) • x = 0 := by
  let S := rightSequence (k := k) j p (by omega)
  have hS := rightSequence_shortExact (k := k) j p (by omega)
  haveI : Projective S.X₂ := rightResolvent_projective j p
  let e : rightResolvent (k := k) j (p + 1) ≅ S.X₁ :=
    pointwiseIso (rightOnto j (p + 1) (by omega))
      ⟨rightOnto_top_injective j hp, rightOnto_surjective j (p + 1) _⟩
  let F := extOneFromCover S hS e
  obtain ⟨z, rfl⟩ := extOneFromCover_surjective S hS e x
  change (op (op (vertexIdempotent (k := k) r))) • F z = 0
  rw [← map_smul]
  apply (extOneFromCover_exact S hS e _).mpr
  let q := n - j.val + p
  have hq : q + 1 = n := by have := j.isLt; omega
  have hj : rightVertex j (p + 1) = j := Fin.ext (by rw [rightVertex_val j _ (by omega), hp])
  let g := rightGridDual (k := k) (rightVertex j (p + 1)) (q + 1) 0 (by omega)
  let y := g (Ext.homEquiv₀ (op (op (vertexIdempotent (k := k) r)) • z)).hom
  have hy : leftAug (rightVertex j (p + 1)) y = 0 := by
    change leftAug _ (rightGridDual _ (q + 1) 0 (by omega)
      (Ext.homEquiv₀ (op (op (vertexIdempotent (k := k) r)) • z)).hom) = 0
    rw [rightGrid_smul, map_smul]
    change vertexCharacter (rightVertex j (p + 1)) (vertexIdempotent (k := k) r) * _ = 0
    have hc : vertexCharacter (rightVertex j (p + 1)) (vertexIdempotent (k := k) r) = 0 :=
      (congrArg (fun v => vertexCharacter v (vertexIdempotent (k := k) r)) hj).trans
        (vertexCharacter_idempotent_ne j r hr.symm)
    rw [hc]
    exact zero_mul (_ : k)
  obtain ⟨u, hu⟩ := leftAug_lift (rightVertex j p) (rightVertex j (p + 1))
    (rightVertex_adjacent j p (by omega)) (fun _ => 1) (by simp) y hy
  let b := rightGridDual (k := k) (rightVertex j p) q 1 (by omega)
  let w : rightResolvent (k := k) j p ⟶ rightRegular (k := k) (n := n) :=
    ModuleCat.ofHom (b.symm u)
  refine ⟨Ext.mk₀ w, ?_⟩
  change (Ext.mk₀ (rightStep (k := k) j p (by omega))).comp (Ext.mk₀ w) (zero_add 0) = _
  apply Ext.homEquiv₀.injective
  rw [ext_hom_precomp, show Ext.homEquiv₀ (Ext.mk₀ w) = w from Ext.homEquiv₀.right_inv _]
  apply ModuleCat.hom_ext
  apply g.injective
  change rightGridDual _ (q + 1) 0 (by omega)
    ((b.symm u).comp (rightD _ _ (rightVertex_adjacent j p (by omega)) q vertexWeight)) = y
  rw [dual_rightD]
  exact (congrArg (leftD _ _ (rightVertex_adjacent j p (by omega)) 0 (fun _ => 1))
    (b.apply_symm_apply u)).trans hu

private lemma rightExt_top_annihilator (j r : Fin n) (hr : r ≠ j) (p d : ℕ)
    (hd : 0 < d) (hp : p + d = j.val)
    (x : Ext (rightSyzygy (k := k) j p (by omega)) (rightRegular (k := k) (n := n)) d) :
    op (op (vertexIdempotent (k := k) r)) • x = 0 := by
  induction d generalizing p with
  | zero => omega
  | succ d ih =>
    cases d with
    | zero => exact rightExt_top_one j r hr p hp x
    | succ d =>
      let S := rightSequence (k := k) j p (by omega)
      have hS := rightSequence_shortExact (k := k) j p (by omega)
      haveI : Projective S.X₂ := rightResolvent_projective j p
      obtain ⟨z, hz⟩ := connecting_surjective S hS _ (d + 1) x
      have he : extPrecomp hS.extClass (by omega) z = x := hz
      let G := extPrecomp hS.extClass (show 1 + (d + 1) = d + 1 + 1 by omega)
      let a := op (op (vertexIdempotent (k := k) r))
      have hzero : a • z = 0 := ih (p + 1) (by omega) (by omega) z
      have ha : a • G z = 0 :=
        (map_smul G a z).symm.trans ((congrArg G hzero).trans (map_zero G))
      exact (congrArg (fun w : Ext S.X₃ (rightRegular (k := k) (n := n)) (d + 1 + 1) =>
        a • w) he.symm).trans ha

end RightExt
end OMA.BeilinsonProof

namespace OMA.BeilinsonProof
open CategoryTheory CategoryTheory.Abelian OMA.S_mo_373814 MulOpposite
universe u

section SelfExt
variable {k : Type u} [Field k] {n : ℕ}

set_option maxHeartbeats 900000 in
private lemma rightExt_resolvent (i j : Fin n) (p d : ℕ) (hp : p ≤ j.val) (hd : p < d)
    (x : Ext (rightTopExt (k := k) i) (rightResolvent (k := k) j p) d) : x = 0 := by
  classical
  let R := (Beilinson k n)ᵐᵒᵖ
  let e := op (vertexIdempotent (k := k) (rightVertex j p))
  let q := n - j.val + p
  let M : Finset (Fin n) → ModuleCat.{u} R := fun _ => regular R
  let f : rightResolvent (k := k) j p ⟶ modulePi M :=
    ModuleCat.ofHom (grid e q).subtype
  let g : modulePi M ⟶ rightResolvent (k := k) j p :=
    ModuleCat.ofHom (gridProjector e q (op_vertexIdempotent_mul _))
  have hfg : f ≫ g = 𝟙 _ := hom_pointwise (gridProjector_subtype e q (op_vertexIdempotent_mul _))
  apply ext_postcomp_mono d f g hfg
  rw [map_zero]
  change x.comp (Ext.mk₀ f) (add_zero d) = 0
  apply ext_pi_right
  intro s
  let z := (x.comp (Ext.mk₀ f) (add_zero d)).comp (Ext.mk₀ (piPr M s)) (add_zero d)
  change z = 0
  rcases lt_trichotomy d i.val with hlt | heq | hgt
  · exact rightExt_zero_below i 0 d (by omega) (by omega) z
  · have hne : rightVertex j p ≠ i := by
      intro he
      have := congrArg Fin.val he
      rw [rightVertex_val j p hp] at this
      omega
    have hz := rightExt_top_annihilator i (rightVertex j p) hne 0 d (by omega) (by omega) z
    have hf : (f ≫ piPr M s) ≫ rightMultiplication e = f ≫ piPr M s :=
      hom_pointwise fun a => grid_mul_self a s
    change z.comp (Ext.mk₀ (rightMultiplication e)) (add_zero d) = 0 at hz
    dsimp only [z] at hz ⊢
    rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
      Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, ← Category.assoc, hf] at hz
    rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]
    exact hz
  · haveI : HasProjectiveDimensionLT (rightTopExt (k := k) i) (i.val + 1) :=
      rightSyzygy_pd i 0 (Nat.zero_le _)
    exact z.eq_zero_of_hasProjectiveDimensionLT (i.val + 1) (by omega)

set_option maxHeartbeats 900000 in
private lemma rightExt_syzygy (i j : Fin n) (p : ℕ) (hp : p ≤ j.val) :
    ∀ d : ℕ, p < d →
    ∀ x : Ext (rightTopExt (k := k) i) (rightSyzygy (k := k) j p hp) d, x = 0 := by
  induction hp using Nat.decreasingInduction with
  | self =>
    intro d hd x
    let e := pointwiseIso (rightOnto (k := k) j j.val (Nat.le_refl _))
      ⟨rightOnto_top_injective j rfl, rightOnto_surjective j j.val _⟩
    apply ext_postcomp_mono d e.inv e.hom e.inv_hom_id
    rw [map_zero]
    exact rightExt_resolvent i j j.val d (Nat.le_refl _) hd _
  | of_succ p hp ih =>
    intro d hd x
    let S := rightSequence (k := k) j p (by omega)
    have hS := rightSequence_shortExact (k := k) j p (by omega)
    obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₃ (rightTopExt (k := k) i) hS x rfl
      (ih (d + 1) (by omega) (x.comp hS.extClass rfl))
    have hyzero : y = 0 := rightExt_resolvent i j p d (by omega) hd y
    exact hy.symm.trans ((congrArg (fun w : Ext (rightTopExt (k := k) i) S.X₂ d =>
      w.comp (Ext.mk₀ S.g) (add_zero d)) hyzero).trans
      (Ext.zero_comp (rightTopExt (k := k) i) d (Ext.mk₀ S.g) d (add_zero d)))

private noncomputable abbrev topProduct := modulePi (fun i : Fin n => rightTopExt (k := k) i)

private lemma topProduct_pd : HasProjectiveDimensionLT (topProduct (k := k) (n := n)) n := by
  classical
  apply HasProjectiveDimensionLT.mk
  intro d hd Y x
  apply ext_pi_left
  intro i
  haveI : HasProjectiveDimensionLT (rightTopExt (k := k) i) (i.val + 1) :=
    rightSyzygy_pd i 0 (Nat.zero_le _)
  exact Ext.eq_zero_of_hasProjectiveDimensionLT _ (i.val + 1) (by have := i.isLt; omega)

private lemma topProduct_self_ext (d : ℕ) (hd : 0 < d)
    (x : Ext (topProduct (k := k) (n := n)) (topProduct (k := k) (n := n)) d) : x = 0 := by
  classical
  apply ext_pi_left
  intro i
  apply ext_pi_right
  intro j
  exact rightExt_syzygy i j 0 (Nat.zero_le _) d hd _

end SelfExt
end OMA.BeilinsonProof

namespace OMA.BeilinsonProof
open CategoryTheory CategoryTheory.Abelian OMA.S_mo_373814 MulOpposite
universe u

section CoreGeneric
variable {R : Type u} [Ring R] {T X Y Z : ModuleCat.{u} R}

private lemma inAdd_of_equiv (e : X ≃ₗ[R] Y) (h : InAdd T Y) : InAdd T X := by
  obtain ⟨m, f, r, he⟩ := h
  refine ⟨m, ModuleCat.ofHom e.toLinearMap ≫ f, r ≫ ModuleCat.ofHom e.symm.toLinearMap, ?_⟩
  apply hom_pointwise
  intro x
  change e.symm (r (f (e x))) = x
  rw [show r (f (e x)) = e x from congrArg (fun h : Y ⟶ Y => h (e x)) he, e.symm_apply_apply]

private lemma hasCore_of_equiv (e : X ≃ₗ[R] Y) {d : ℕ} (h : HasAddCoresolution T d Y) :
    HasAddCoresolution T d X := by
  cases d with
  | zero => exact inAdd_of_equiv e h
  | succ d =>
    obtain ⟨N, Q, f, g, hN, hf, he, hg, hQ⟩ := h
    refine ⟨N, Q, ModuleCat.ofHom e.toLinearMap ≫ f, g, hN, hf.comp e.injective, ?_, hg, hQ⟩
    intro y
    rw [he y]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨e.symm x, congrArg f (e.apply_symm_apply x)⟩
    · rintro ⟨x, rfl⟩
      exact ⟨e x, rfl⟩

private lemma inAdd_of_finite_copies {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : ι → ModuleCat.{u} R) (i : ι) (m : ℕ) :
    InAdd (modulePi M) (ModuleCat.of R (Fin m → M i)) := by
  refine ⟨m, ModuleCat.ofHom (LinearMap.pi fun t =>
    (piIn M i).hom.comp (LinearMap.proj t)), ModuleCat.ofHom (LinearMap.pi fun t =>
    (piPr M i).hom.comp (LinearMap.proj t)), ?_⟩
  apply hom_pointwise
  intro x
  funext t
  exact @Pi.single_eq_same _ (fun i => M i) _ _ i (x t)

private lemma core_prepend (f : X →ₗ[R] Y) (g : Y →ₗ[R] Z) (hY : InAdd T Y)
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (hZ : ∃ d, HasAddCoresolution T d Z) : ∃ d, HasAddCoresolution T d X := by
  obtain ⟨d, hd⟩ := hZ
  exact ⟨d + 1, Y, Z, ModuleCat.ofHom f, ModuleCat.ofHom g, hY, hf, hfg, hg, hd⟩

end CoreGeneric

section Core
variable {k : Type u} [Field k] {n : ℕ}

private lemma layerExt_inAdd (j : Fin n) :
    InAdd (topProduct (k := k) (n := n)) (layerExt (k := k) j j.val) := by
  classical
  let e := (layerExtPi (k := k) j j.val).trans (LinearEquiv.piCongrRight fun _ => leftTopEquiv j)
  exact inAdd_of_equiv e (inAdd_of_finite_copies (fun i : Fin n => rightTopExt (k := k) i) j _)

private lemma rowExt_zero_inAdd (hn : 0 < n) :
    InAdd (topProduct (k := k) (n := n)) (rowExt (k := k) (n := n) 0 0) :=
  inAdd_of_equiv (extIsoPrecomp (rowZeroIso (k := k) hn) 0).symm (layerExt_inAdd ⟨0, hn⟩)

private lemma layerMap_surjective (d : ℕ) (h : d + 1 < n) :
    Function.Surjective (layerMap (k := k) d (d + 1) h) :=
  exact_linear_surjective _ (rowRestrict (k := k) d (d + 1) h)
    (extRestriction_exact _ (rowSequence_shortExact d h) (d + 1))
    (fun x => rowExt_high d (d + 1) (by omega) (by omega) _)

private noncomputable abbrev diagonalRow (d : ℕ) := rowExt (k := k) (n := n) d d

set_option maxHeartbeats 900000 in
private lemma diagonalRow_hasCore (d : ℕ) (hd : d ≤ n - 1) (hpos : 0 < d) :
    ∃ t, HasAddCoresolution (topProduct (k := k) (n := n)) t (diagonalRow (k := k) (n := n) d) := by
  induction hd using Nat.decreasingInduction with
  | self =>
    refine ⟨0, 0, 0, 0, ?_⟩
    apply hom_pointwise
    intro x
    change 0 = x
    exact (rowExt_full_zero (k := k) (by omega : 0 < n) (n - 1) hpos x).symm
  | of_succ d hd ih =>
    have hn : d + 1 < n := by omega
    have h := extQuot_exact (rowSequence (k := k) d hn) (rowSequence_shortExact (k := k) d hn) d
    apply core_prepend (rowConnect (k := k) d d hn) (layerMap (k := k) d (d + 1) hn)
      (layerExt_inAdd ⟨d + 1, hn⟩) _ h (layerMap_surjective d hn) (ih (by omega))
    exact exact_linear_injective (rowRestrict (k := k) d d hn) _
      (extConnect_exact _ (rowSequence_shortExact d hn) d)
      (fun x => by rw [rowExt_low (d + 1) d hn (by omega) hpos x, map_zero])

set_option maxHeartbeats 1200000 in
private lemma regular_hasCore (hn : 0 < n) :
    ∃ t, HasAddCoresolution (topProduct (k := k) (n := n)) t (regular (Beilinson k n)ᵐᵒᵖ) := by
  by_cases h : 1 < n
  · let f := rowRestrict (k := k) 0 0 h
    let g := rowConnect (k := k) 0 0 h
    let D := ModuleCat.of (Beilinson k n)ᵐᵒᵖ (LinearMap.range g)
    let e := (regularExtEquiv (R := Beilinson k n)).symm.trans
      (rowExt_toFull (k := k) 1 0 (by omega) (by omega) hn)
    have hf : Function.Injective f := exact_linear_injective (layerMap (k := k) 0 0 h) _
      (extRestriction_exact _ (rowSequence_shortExact 0 h) 0)
      (fun x => by rw [layerExt_zero ⟨1, h⟩ 0 (by change 0 ≠ 1; omega) x, map_zero])
    have hfg : Function.Exact f g :=
      extConnect_exact (rowSequence (k := k) 0 h) (rowSequence_shortExact (k := k) 0 h) 0
    have hfg' : Function.Exact f g.rangeRestrict := by
      intro x
      rw [← hfg x]
      exact ⟨congrArg Subtype.val, fun hh => Subtype.ext (show g x = 0 from hh)⟩
    have hD : ∃ t, HasAddCoresolution (topProduct (k := k) (n := n)) t D := by
      have hg := extQuot_exact (rowSequence (k := k) 0 h) (rowSequence_shortExact (k := k) 0 h) 0
      have hg' : Function.Exact g.range.subtype (layerMap (k := k) 0 1 h) := by
        intro x
        change layerMap (k := k) 0 1 h x = 0 ↔ _
        rw [show layerMap (k := k) 0 1 h x = 0 ↔ ∃ y, g y = x from hg x]
        exact ⟨fun ⟨y, hy⟩ => ⟨⟨x, ⟨y, hy⟩⟩, rfl⟩, fun ⟨⟨y, hy⟩, he⟩ => he ▸ hy⟩
      exact core_prepend g.range.subtype (layerMap (k := k) 0 1 h) (layerExt_inAdd ⟨1, h⟩)
        Subtype.val_injective hg' (layerMap_surjective 0 h) (diagonalRow_hasCore 1 (by omega) (by omega))
    obtain ⟨t, ht⟩ := core_prepend f g.rangeRestrict (rowExt_zero_inAdd (k := k) hn)
      hf hfg' (LinearMap.surjective_rangeRestrict g) hD
    exact ⟨t, hasCore_of_equiv e ht⟩
  · have he : n - 1 = 0 := by omega
    let e := (regularExtEquiv (R := Beilinson k n)).symm.trans
      (extIsoPrecomp (rowFullIso (k := k) hn) 0)
    refine ⟨0, ?_⟩
    apply inAdd_of_equiv (Y := rowExt (k := k) (n := n) (n - 1) 0) e
    rw [he]
    exact rowExt_zero_inAdd (k := k) hn

end Core
end OMA.BeilinsonProof

namespace OMA.BeilinsonProof
open CategoryTheory CategoryTheory.Abelian OMA.S_mo_373814 MulOpposite
universe u

private lemma inAdd_transport {R : Type u} [Ring R] {T T' M : ModuleCat.{u} R}
    (e : T ≃ₗ[R] T') (h : InAdd T' M) : InAdd T M := by
  obtain ⟨m, f, r, he⟩ := h
  let F := LinearEquiv.piCongrRight (fun _ : Fin m => e)
  refine ⟨m, f ≫ ModuleCat.ofHom F.symm.toLinearMap, ModuleCat.ofHom F.toLinearMap ≫ r, ?_⟩
  apply hom_pointwise
  intro x
  change r (F (F.symm (f x))) = x
  rw [F.apply_symm_apply]
  exact congrArg (fun h : M ⟶ M => h x) he

private lemma core_transport {R : Type u} [Ring R] {T T' M : ModuleCat.{u} R}
    (e : T ≃ₗ[R] T') (d : ℕ) (h : HasAddCoresolution T' d M) : HasAddCoresolution T d M := by
  induction d generalizing M with
  | zero => exact inAdd_transport e h
  | succ d ih =>
    obtain ⟨N, Q, f, g, hN, hf, hfg, hg, hQ⟩ := h
    exact ⟨N, Q, f, g, inAdd_transport e hN, hf, hfg, hg, ih hQ⟩

private noncomputable def tiltingEquiv {k : Type u} [Field k] (n : ℕ) :
    W k n ≃ₗ[(Beilinson k n)ᵐᵒᵖ] topProduct (k := k) (n := n) := by
  change (∀ j : Fin n, Ext (vertexSimple k j) (regular (Beilinson k n)) (grade (vertexSimple k j)).toNat)
    ≃ₗ[(Beilinson k n)ᵐᵒᵖ] (∀ j : Fin n, rightTopExt (k := k) j)
  apply LinearEquiv.piCongrRight
  intro j
  rw [grade_vertex, ENat.toNat_coe]
  exact leftTopEquiv j

end OMA.BeilinsonProof

open OMA.BeilinsonProof CategoryTheory CategoryTheory.Abelian OMA.S_mo_373814 MulOpposite in
theorem OMA.solution : type_of% @OMA.S_mo_373814.main := by
  intro k _ n hn
  let F := tiltingEquiv (k := k) n
  let e : W k n ≅ topProduct (k := k) (n := n) :=
    LinearEquiv.toModuleIso F
  refine ⟨?_, ?_, ?_, ?_⟩
  · letI : ∀ i : Fin n, Module.Finite (Beilinson k n)ᵐᵒᵖ (rightTopExt (k := k) i) :=
      fun i => rightTopExt_finite i
    haveI : Module.Finite (Beilinson k n)ᵐᵒᵖ (topProduct (k := k) (n := n)) := by
      change Module.Finite _ (∀ i : Fin n, rightTopExt (k := k) i)
      infer_instance
    exact Module.Finite.of_surjective F.symm.toLinearMap F.symm.surjective
  · haveI := topProduct_pd (k := k) (n := n)
    have h := hasProjectiveDimensionLT_of_iso e.symm n
    exact ne_top_of_lt (projectiveDimension_lt_iff.mpr h)
  · intro d hd
    have hz (x : Ext (W k n) (W k n) d) : x = 0 := by
      apply ext_postcomp_mono d e.hom e.inv e.hom_inv_id
      rw [map_zero]
      change x.comp (Ext.mk₀ e.hom) (add_zero d) = 0
      let z := x.comp (Ext.mk₀ e.hom) (add_zero d)
      have hz := topProduct_self_ext d hd ((Ext.mk₀ e.inv).comp z (zero_add d))
      have he := congrArg (fun w => (Ext.mk₀ e.hom).comp w (zero_add d)) hz
      rw [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, e.hom_inv_id] at he
      simpa using he
    exact ⟨fun x y => (hz x).trans (hz y).symm⟩
  · obtain ⟨d, hd⟩ := regular_hasCore (k := k) hn
    exact ⟨d, core_transport F d hd⟩

