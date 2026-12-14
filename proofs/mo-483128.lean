import OMAStatements.S_mo_483128

/- Crux: There exist a continuous self-map f of the unit interval and sequences
   a, b : ℕ → [0,1] such that, for every j : ℕ, a j < b j,
   a j < f (a j), f (b j) < b j, and, for every i j : ℕ with i < j,
   b j < a i. -/

open Set Topology
open scoped BigOperators
open OMA.S_mo_483128

private abbrev intervalANR : CompactANR where
  carrier := unitInterval
  compact := inferInstance
  neighborhoodRetract := by
    intro Y _ e he
    obtain ⟨r, hr⟩ := (ContinuousMap.id unitInterval).exists_extension' he
    exact ⟨univ, fun _ => mem_univ _, isOpen_univ,
      r.comp ((ContinuousMap.id Y).restrict univ), fun x => congrFun hr x⟩

private noncomputable def oscillatingValue (x : ℝ) : ℝ :=
  x + x * (1 - x) * Real.cos (Real.pi / x)

private lemma continuous_oscillatingValue : Continuous oscillatingValue := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst x
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨min 1 (ε / 3), lt_min (by norm_num) (by positivity), ?_⟩
    intro y hy
    simp only [Real.dist_eq, sub_zero] at hy
    have hy₁ : |y| < 1 := hy.trans_le (min_le_left _ _)
    have hyε : |y| < ε / 3 := hy.trans_le (min_le_right _ _)
    have hs : |1 - y| ≤ 2 := by
      calc
        |1 - y| ≤ |(1 : ℝ)| + |y| := abs_sub _ _
        _ ≤ 2 := by norm_num; linarith
    have hc : |Real.cos (Real.pi / y)| ≤ 1 :=
      abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
    simp only [Real.dist_eq, oscillatingValue, zero_mul, zero_add, sub_zero]
    calc
      |y + y * (1 - y) * Real.cos (Real.pi / y)| ≤
          |y| + |y * (1 - y) * Real.cos (Real.pi / y)| := abs_add_le _ _
      _ ≤ |y| + |y| * 2 * 1 := by rw [abs_mul, abs_mul]; gcongr
      _ < ε := by linarith
  · unfold oscillatingValue
    exact continuousAt_id.add ((continuousAt_id.mul (continuousAt_const.sub continuousAt_id)).mul
      (Real.continuous_cos.continuousAt.comp (continuousAt_const.div continuousAt_id hx)))

private lemma oscillatingValue_mem (x : unitInterval) : oscillatingValue (x : ℝ) ∈ Icc 0 1 := by
  have h : 0 ≤ (x : ℝ) * (1 - (x : ℝ)) := mul_nonneg x.2.1 (sub_nonneg.mpr x.2.2)
  have hlo := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (Real.pi / x)) h
  have hhi := mul_le_mul_of_nonneg_left (Real.cos_le_one (Real.pi / x)) h
  constructor <;> unfold oscillatingValue <;>
    nlinarith [sq_nonneg (x : ℝ), sq_nonneg ((x : ℝ) - 1)]

private noncomputable def oscillatingMap : C(unitInterval, unitInterval) :=
  ⟨fun x => ⟨oscillatingValue x, oscillatingValue_mem x⟩,
    (continuous_oscillatingValue.comp continuous_subtype_val).subtype_mk _⟩

private noncomputable def reciprocalPoint (n : ℕ) : unitInterval :=
  ⟨1 / ((n : ℝ) + 2), by
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    exact ⟨by positivity, (div_le_iff₀ (by positivity)).2 (by linarith)⟩⟩

private lemma reciprocalPoint_pos (n : ℕ) : 0 < (reciprocalPoint n : ℝ) := by
  change 0 < 1 / ((n : ℝ) + 2)
  positivity

private lemma reciprocalPoint_lt_one (n : ℕ) : (reciprocalPoint n : ℝ) < 1 := by
  change 1 / ((n : ℝ) + 2) < 1
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  exact (div_lt_iff₀ (by positivity)).2 (by linarith)

private lemma reciprocalPoint_antitone : StrictAnti reciprocalPoint := by
  intro i j hij
  change 1 / ((j : ℝ) + 2) < 1 / ((i : ℝ) + 2)
  have hc : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

private lemma reciprocalPoint_cos (n : ℕ) :
    Real.cos (Real.pi / (reciprocalPoint n : ℝ)) = (-1) ^ (n + 2) := by
  change Real.cos (Real.pi / (1 / ((n : ℝ) + 2))) = _
  rw [div_div_eq_mul_div, div_one, mul_comm]
  simpa only [Nat.cast_add, Nat.cast_ofNat] using Real.cos_nat_mul_pi (n + 2)

private lemma oscillating_intervals :
    ∃ (f : C(unitInterval, unitInterval)) (a b : ℕ → unitInterval),
      (∀ j, a j < b j ∧ a j < f (a j) ∧ f (b j) < b j) ∧
        ∀ ⦃i j : ℕ⦄, i < j → b j < a i := by
  refine ⟨oscillatingMap, fun j => reciprocalPoint (2 * j + 2),
    fun j => reciprocalPoint (2 * j + 1), ?_, ?_⟩
  · intro j
    refine ⟨reciprocalPoint_antitone (by omega), ?_, ?_⟩
    · set n := 2 * j + 2
      have hc : Real.cos (Real.pi / (reciprocalPoint n : ℝ)) = 1 := by
        rw [reciprocalPoint_cos, show n + 2 = 2 * (j + 2) by omega, pow_mul]
        norm_num
      change (reciprocalPoint n : ℝ) < oscillatingValue (reciprocalPoint n)
      unfold oscillatingValue
      rw [hc, mul_one]
      exact lt_add_of_pos_right _ (mul_pos (reciprocalPoint_pos n)
        (sub_pos.mpr (reciprocalPoint_lt_one n)))
    · set n := 2 * j + 1
      have hc : Real.cos (Real.pi / (reciprocalPoint n : ℝ)) = -1 := by
        rw [reciprocalPoint_cos, show n + 2 = 2 * (j + 1) + 1 by omega, pow_add, pow_mul]
        norm_num
      change oscillatingValue (reciprocalPoint n) < (reciprocalPoint n : ℝ)
      unfold oscillatingValue
      rw [hc, mul_neg_one]
      exact add_lt_of_neg_right _ (neg_neg_of_pos (mul_pos (reciprocalPoint_pos n)
        (sub_pos.mpr (reciprocalPoint_lt_one n))))
  · intro i j hij
    exact reciprocalPoint_antitone (by omega)

private noncomputable abbrev relations : AddSubgroup IndexExpression :=
  AddSubgroup.closure {r | IndexRelation r}

private lemma relation_mem {r : IndexExpression} (h : IndexRelation r) : r ∈ relations :=
  AddSubgroup.subset_closure h

private lemma interval_admissible (f : C(unitInterval, unitInterval)) {a b : unitInterval}
    (hab : a < b) (ha : a < f a) (hb : f b < b) :
    Admissible (X := intervalANR) f (Ioo a b) := by
  refine ⟨isOpen_Ioo, ?_⟩
  intro x hx
  change x ∈ frontier (Ioo a b) at hx
  rw [frontier_Ioo hab, mem_insert_iff, mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · exact ne_of_gt ha
  · exact ne_of_lt hb

private noncomputable def intervalHomotopy (f : C(unitInterval, unitInterval)) (p : unitInterval) :
    C(unitInterval × unitInterval, unitInterval) :=
  ⟨fun z => ⟨(1 - (z.1 : ℝ)) * (f z.2 : ℝ) + (z.1 : ℝ) * (p : ℝ), by
    have ht : 0 ≤ 1 - (z.1 : ℝ) := sub_nonneg.mpr z.1.2.2
    refine ⟨add_nonneg (mul_nonneg ht (f z.2).2.1) (mul_nonneg z.1.2.1 p.2.1), ?_⟩
    calc
      _ ≤ (1 - (z.1 : ℝ)) * 1 + (z.1 : ℝ) * 1 := add_le_add
        (mul_le_mul_of_nonneg_left (f z.2).2.2 ht)
        (mul_le_mul_of_nonneg_left p.2.2 z.1.2.1)
      _ = 1 := by ring⟩, by fun_prop⟩

private lemma index_inward_interval (f : C(unitInterval, unitInterval)) {a b : unitInterval}
    (hab : a < b) (ha : a < f a) (hb : f b < b) :
    HasIndex ⟨intervalANR, f, Ioo a b, interval_admissible f hab ha hb⟩ 1 := by
  obtain ⟨p, hap, hpb⟩ := exists_between hab
  let H := intervalHomotopy f p
  have hH (t : unitInterval) : Admissible (homotopySlice (X := intervalANR) H t) (Ioo a b) := by
    apply interval_admissible _ hab
    · change (a : ℝ) < (1 - (t : ℝ)) * (f a : ℝ) + (t : ℝ) * (p : ℝ)
      have ht := sub_nonneg.mpr t.2.2
      calc
        (a : ℝ) < min (f a : ℝ) (p : ℝ) := lt_min ha hap
        _ = (1 - (t : ℝ)) * min (f a : ℝ) (p : ℝ) +
            (t : ℝ) * min (f a : ℝ) (p : ℝ) := by ring
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ht)
          (mul_le_mul_of_nonneg_left (min_le_right _ _) t.2.1)
    · change (1 - (t : ℝ)) * (f b : ℝ) + (t : ℝ) * (p : ℝ) < (b : ℝ)
      have ht := sub_nonneg.mpr t.2.2
      calc
        _ ≤ (1 - (t : ℝ)) * max (f b : ℝ) (p : ℝ) +
            (t : ℝ) * max (f b : ℝ) (p : ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ht)
            (mul_le_mul_of_nonneg_left (le_max_right _ _) t.2.1)
        _ = max (f b : ℝ) (p : ℝ) := by ring
        _ < (b : ℝ) := max_lt hb hpb
  have h0 : homotopySlice (X := intervalANR) H 0 = f := by
    ext x
    simp [homotopySlice, H, intervalHomotopy]
  have h1 : homotopySlice (X := intervalANR) H 1 = ContinuousMap.const unitInterval p := by
    ext x
    simp [homotopySlice, H, intervalHomotopy]
  have hconst := interval_admissible (ContinuousMap.const unitInterval p) hab hap hpb
  have hs0 : (⟨intervalANR, homotopySlice H 0, Ioo a b, hH 0⟩ : AdmissibleTriple) =
      ⟨intervalANR, f, Ioo a b, interval_admissible f hab ha hb⟩ := by congr
  have hs1 : (⟨intervalANR, homotopySlice H 1, Ioo a b, hH 1⟩ : AdmissibleTriple) =
      ⟨intervalANR, ContinuousMap.const unitInterval p, Ioo a b, hconst⟩ := by congr
  have hrel := relation_mem (IndexRelation.homotopy (X := intervalANR) H (Ioo a b) hH)
  rw [hs0, hs1] at hrel
  have hnorm := relation_mem (IndexRelation.normalization (X := intervalANR) p (Ioo a b)
    hconst ⟨hap, hpb⟩)
  change _ ∈ relations
  convert relations.add_mem hrel hnorm using 1
  abel

private lemma index_finite_union (f : C(unitInterval, unitInterval)) (a b : ℕ → unitInterval)
    (hin : ∀ j, a j < b j ∧ a j < f (a j) ∧ f (b j) < b j)
    (hsep : ∀ ⦃i j : ℕ⦄, i < j → b j < a i) (k : ℕ) :
    ∃ (U : Set intervalANR.carrier) (hU : Admissible f U),
      HasIndex ⟨intervalANR, f, U, hU⟩ (k : ℤ) := by
  let V : Fin k → Set intervalANR.carrier := fun i => Ioo (a i) (b i)
  let U := ⋃ i, V i
  have hV (i : Fin k) : Admissible f (V i) :=
    interval_admissible f (hin i).1 (hin i).2.1 (hin i).2.2
  have hopen : IsOpen U := isOpen_iUnion fun i => (hV i).1
  have hcl : closure U ⊆ ⋃ i : Fin k, Icc (a i) (b i) :=
    closure_minimal (iUnion_mono fun _ => Ioo_subset_Icc_self)
      (isClosed_iUnion_of_finite fun _ => isClosed_Icc)
  have hU : Admissible f U := by
    refine ⟨hopen, ?_⟩
    intro x hx
    have hxU : x ∉ U := by simpa only [hopen.interior_eq] using hx.2
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcl hx.1)
    apply (hV i).2 x
    change x ∈ frontier (Ioo (a i) (b i))
    rw [frontier, closure_Ioo (hin i).1.ne, interior_Ioo]
    exact ⟨hi, fun hxi => hxU (mem_iUnion.mpr ⟨i, hxi⟩)⟩
  refine ⟨U, hU, ?_⟩
  have hdis : Pairwise fun i j => Disjoint (V i) (V j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    change a i < x ∧ x < b i at hxi
    change a j < x ∧ x < b j at hxj
    rcases lt_or_gt_of_ne hij with h | h
    · exact (hxi.1.trans (hxj.2.trans (hsep h))).false
    · exact (hxj.1.trans (hxi.2.trans (hsep h))).false
  have hrel := relation_mem (IndexRelation.additivity hU k V hV
    (fun i => subset_iUnion V i) hdis (fun _ hx _ => mem_iUnion.mp hx))
  have hsum : (∑ i : Fin k, (indexSymbol ⟨intervalANR, f, V i, hV i⟩ - integerSymbol 1))
      ∈ relations := by
    apply relations.sum_mem
    intro i _
    exact index_inward_interval f (hin i).1 (hin i).2.1 (hin i).2.2
  have hconstant : (∑ _i : Fin k, integerSymbol 1) = integerSymbol (k : ℤ) := by
    ext s
    cases s <;> simp [integerSymbol]
  rw [Finset.sum_sub_distrib, hconstant] at hsum
  change _ ∈ relations
  convert relations.add_mem hrel hsum using 1
  abel

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_483128.main) := by
  intro h
  obtain ⟨f, a, b, hin, hsep⟩ := oscillating_intervals
  obtain ⟨M, hM⟩ := h intervalANR f
  obtain ⟨U, hU, hindex⟩ := index_finite_union f a b hin hsep M.toNat
  have hlt := hM U hU (M.toNat : ℤ) hindex
  rw [abs_of_nonneg (Int.natCast_nonneg _)] at hlt
  omega
