import OMAStatements.S_mo_198808

open OMA.S_mo_198808

namespace OMA.P_mo_198808

open Equiv Equiv.Perm Finset

lemma gc_eq (G X : Type*) [Group G] [Fintype G] [Finite X] [MulAction G X] :
    groupoidCardinality G X = (Nat.card X : ℚ) / (Nat.card G : ℚ) := by
  classical
  unfold groupoidCardinality
  have key : ∀ x : X, ((Nat.card (MulAction.stabilizer G x) : ℚ))⁻¹ =
      (Nat.card (MulAction.orbit G x) : ℚ) / Nat.card G := by
    intro x
    rw [← Subgroup.card_mul_index (MulAction.stabilizer G x), MulAction.index_stabilizer]
    have : (Nat.card (MulAction.stabilizer G x) : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.card_pos (α := MulAction.stabilizer G x)).ne'
    have h2 : (Nat.card (MulAction.orbit G x) : ℚ) ≠ 0 := by
      have : Nonempty (MulAction.orbit G x) := ⟨⟨x, MulAction.mem_orbit_self x⟩⟩
      exact_mod_cast (Nat.card_pos (α := MulAction.orbit G x)).ne'
    rw [← Nat.card_coe_set_eq]
    push_cast
    field_simp
  letI := Fintype.ofFinite (MulAction.orbitRel.Quotient G X)
  rw [Finset.sum_congr rfl (fun q _ => key q.out), ← Finset.sum_div,
    Nat.card_congr (MulAction.selfEquivSigmaOrbits G X), Nat.card_sigma]
  push_cast
  congr 1

lemma orbitLength_eq {n : ℕ} (σ : Permutation n) (i : Fin n) :
    orbitLength σ i = if i ∈ σ.support then (σ.cycleOf i).support.card else 1 := by
  classical
  unfold orbitLength
  split_ifs with hi
  · congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [mem_support_cycleOf_iff]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨⟨k, by simp [zpow_natCast]⟩, hi⟩
    · rintro ⟨h, -⟩
      exact h.exists_nat_pow_eq
  · rw [Finset.card_eq_one]
    refine ⟨i, ?_⟩
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rw [Equiv.Perm.notMem_support] at hi
    constructor
    · rintro ⟨k, rfl⟩
      exact pow_apply_eq_self_of_apply_eq_self hi k
    · rintro rfl
      exact ⟨0, rfl⟩

lemma orbitLength_conj {n : ℕ} (σ τ : Permutation n) (i : Fin n) :
    orbitLength (τ * σ * τ⁻¹) i = orbitLength σ (τ⁻¹ i) := by
  classical
  unfold orbitLength
  rw [← Finset.card_map (τ⁻¹ : Permutation n).toEmbedding]
  congr 1
  ext j
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨a, ⟨k, rfl⟩, rfl⟩
    exact ⟨k, by simp [conj_pow, Perm.mul_apply]⟩
  · rintro ⟨k, rfl⟩
    exact ⟨τ ((σ ^ k) (τ⁻¹ i)), ⟨k, by simp [conj_pow, Perm.mul_apply]⟩, by simp⟩

lemma le_palette {n : ℕ} (colors : ℕ → ℕ) {k : ℕ} (hk : k ≤ n) :
    colors k ≤ palette n colors :=
  Finset.le_sup (f := colors) (Finset.mem_range.2 (Nat.lt_succ_of_le hk))

lemma const_of_sameCycle {n : ℕ} {σ : Permutation n} {β : Type*} (c : Fin n → β)
    (hc : ∀ i, c (σ i) = c i) {i j : Fin n} (h : σ.SameCycle i j) : c j = c i := by
  obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Perm.mul_apply, hc, ih]

lemma card_cycleOf_le {n : ℕ} (σ : Permutation n) (i : Fin n) :
    (σ.cycleOf i).support.card ≤ n := by
  simpa using Finset.card_le_univ (σ.cycleOf i).support

abbrev TT (n : ℕ) (colors : ℕ → ℕ) (σ : Permutation n) :=
  (∀ c : σ.cycleFactorsFinset, Fin (colors c.1.support.card)) ×
    (∀ i : {i : Fin n // i ∉ σ.support}, Fin (colors 1))

abbrev Col (n : ℕ) (colors : ℕ → ℕ) (σ : Permutation n) :=
  {c : Fin n → Fin (palette n colors) //
    ∀ i : Fin n, c (σ i) = c i ∧ (c i).val < colors (orbitLength σ i)}

def colorOf {n : ℕ} (colors : ℕ → ℕ) (σ : Permutation n) (t : TT n colors σ) (i : Fin n) :
    Fin (palette n colors) :=
  if hi : i ∈ σ.support then
    ⟨(t.1 ⟨σ.cycleOf i, cycleOf_mem_cycleFactorsFinset_iff.2 hi⟩).val,
      lt_of_lt_of_le (Fin.isLt _) (le_palette colors (card_cycleOf_le σ i))⟩
  else ⟨(t.2 ⟨i, hi⟩).val, lt_of_lt_of_le (Fin.isLt _) (le_palette colors i.pos)⟩

lemma colorOf_spec {n : ℕ} (colors : ℕ → ℕ) (σ : Permutation n) (t : TT n colors σ) (i : Fin n) :
    colorOf colors σ t (σ i) = colorOf colors σ t i ∧
      (colorOf colors σ t i).val < colors (orbitLength σ i) := by
  refine ⟨?_, ?_⟩
  · by_cases hi : i ∈ σ.support
    · have hi' : σ i ∈ σ.support := apply_mem_support.2 hi
      have key : ∀ a b (ha : a ∈ σ.cycleFactorsFinset) (hb : b ∈ σ.cycleFactorsFinset),
          a = b → (t.1 ⟨a, ha⟩).val = (t.1 ⟨b, hb⟩).val := by
        rintro a b ha hb rfl; rfl
      apply Fin.ext
      simp only [colorOf, dif_pos hi, dif_pos hi']
      exact key _ _ _ _ (cycleOf_self_apply σ i)
    · have : σ i = i := notMem_support.1 hi
      rw [this]
  · rw [orbitLength_eq]
    by_cases hi : i ∈ σ.support
    · simp only [colorOf, dif_pos hi, if_pos hi]
      exact Fin.isLt _
    · simp only [colorOf, dif_neg hi, if_neg hi]
      exact Fin.isLt _

lemma colorOf_inj {n : ℕ} (colors : ℕ → ℕ) (σ : Permutation n) :
    Function.Injective (colorOf colors σ) := by
  intro t t' h
  have h' : ∀ i, colorOf colors σ t i = colorOf colors σ t' i := fun i => congrFun h i
  refine Prod.ext ?_ ?_
  · funext ⟨cyc, hc⟩
    obtain ⟨a, ha⟩ := (mem_cycleFactorsFinset_iff.1 hc).1.nonempty_support
    have haS := mem_cycleFactorsFinset_support_le hc ha
    obtain rfl := cycle_is_cycleOf ha hc
    have := h' a
    simp only [colorOf, dif_pos haS, Fin.mk.injEq] at this
    exact Fin.ext this
  · funext ⟨i, hi⟩
    have := h' i
    simp only [colorOf, dif_neg hi, Fin.mk.injEq] at this
    exact Fin.ext this

lemma colorOf_surj {n : ℕ} (colors : ℕ → ℕ) (σ : Permutation n) (c : Col n colors σ) :
    ∃ t, colorOf colors σ t = c.1 := by
  classical
  have hpt : ∀ cyc : σ.cycleFactorsFinset, ∃ a, a ∈ cyc.1.support :=
    fun cyc => (mem_cycleFactorsFinset_iff.1 cyc.2).1.nonempty_support
  choose pt hpt using hpt
  have hptS : ∀ cyc, pt cyc ∈ σ.support :=
    fun cyc => mem_cycleFactorsFinset_support_le cyc.2 (hpt cyc)
  have hcyc : ∀ cyc : σ.cycleFactorsFinset, cyc.1 = σ.cycleOf (pt cyc) :=
    fun cyc => cycle_is_cycleOf (hpt cyc) cyc.2
  refine ⟨(fun cyc => ⟨(c.1 (pt cyc)).val, ?_⟩, fun i => ⟨(c.1 i.1).val, ?_⟩), ?_⟩
  · have := (c.2 (pt cyc)).2
    rw [orbitLength_eq, if_pos (hptS cyc), ← hcyc] at this
    exact this
  · have := (c.2 i.1).2
    rw [orbitLength_eq, if_neg i.2] at this
    exact this
  · funext i
    by_cases hi : i ∈ σ.support
    · apply Fin.ext
      simp only [colorOf, dif_pos hi]
      congr 1
      apply const_of_sameCycle c.1 (fun j => (c.2 j).1)
      have := hpt ⟨σ.cycleOf i, cycleOf_mem_cycleFactorsFinset_iff.2 hi⟩
      exact (mem_support_cycleOf_iff.1 this).1
    · apply Fin.ext
      simp only [colorOf, dif_neg hi]

lemma card_col {n : ℕ} (colors : ℕ → ℕ) (σ : Permutation n) :
    Nat.card (Col n colors σ) =
      (σ.cycleType.map colors).prod * colors 1 ^ (n - σ.support.card) := by
  classical
  have hb : Function.Bijective
      (fun t : TT n colors σ => (⟨colorOf colors σ t, colorOf_spec colors σ t⟩ : Col n colors σ)) := by
    refine ⟨fun t t' h => colorOf_inj colors σ (congrArg Subtype.val h), fun c => ?_⟩
    obtain ⟨t, ht⟩ := colorOf_surj colors σ c
    exact ⟨t, Subtype.ext ht⟩
  rw [← Nat.card_eq_of_bijective _ hb, Nat.card_eq_fintype_card]
  simp only [TT, Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, Finset.prod_const,
    Finset.card_univ]
  congr 1
  · rw [Finset.prod_coe_sort (f := fun c : Equiv.Perm (Fin n) => colors c.support.card),
      Finset.prod_eq_multiset_prod, cycleType_def, Multiset.map_map]
    rfl
  · congr 1
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]

lemma card_objects (n : ℕ) (F : Type*) [Fintype F] [MulAction (Permutation n) F]
    (colors : ℕ → ℕ) :
    Nat.card (Objects n F colors) =
      ∑ σ : Permutation n, Nat.card {x : F // σ • x = x} * Nat.card (Col n colors σ) := by
  unfold Objects
  rw [Nat.card_sigma]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  rw [Nat.card_congr (Equiv.subtypeProdEquivProd (p := fun x : F => σ • x = x)
    (q := fun c : Fin n → Fin (palette n colors) =>
      ∀ i, c (σ i) = c i ∧ (c i).val < colors (orbitLength σ i))), Nat.card_prod]

noncomputable def act {n : ℕ} {F : Type*} [MulAction (Permutation n) F] {colors : ℕ → ℕ}
    (τ : Permutation n) (u : Objects n F colors) : Objects n F colors :=
  ⟨τ * u.1 * τ⁻¹, ⟨(τ • u.2.1.1, fun i => u.2.1.2 (τ⁻¹ i)), by
    refine ⟨?_, fun i => ⟨?_, ?_⟩⟩
    · show (τ * u.1 * τ⁻¹) • τ • u.2.1.1 = τ • u.2.1.1
      rw [mul_smul, mul_smul, inv_smul_smul, u.2.2.1]
    · show u.2.1.2 (τ⁻¹ ((τ * u.1 * τ⁻¹) i)) = u.2.1.2 (τ⁻¹ i)
      simpa [Perm.mul_apply] using (u.2.2.2 (τ⁻¹ i)).1
    · show (u.2.1.2 (τ⁻¹ i)).val < colors (orbitLength (τ * u.1 * τ⁻¹) i)
      rw [orbitLength_conj]
      exact (u.2.2.2 _).2⟩⟩

noncomputable def instMA (n : ℕ) (F : Type*) [MulAction (Permutation n) F] (colors : ℕ → ℕ) :
    MulAction (Permutation n) (Objects n F colors) where
  smul := act
  one_smul u := by
    apply Sigma.subtype_ext
    · show 1 * u.1 * 1⁻¹ = u.1
      simp
    · refine Prod.ext (one_smul _ _) (funext fun i => ?_)
      show u.2.1.2 ((1 : Permutation n)⁻¹ i) = u.2.1.2 i
      simp
  mul_smul a b u := by
    apply Sigma.subtype_ext
    · show a * b * u.1 * (a * b)⁻¹ = a * (b * u.1 * b⁻¹) * a⁻¹
      group
    · refine Prod.ext (mul_smul a b _) (funext fun i => ?_)
      show u.2.1.2 ((a * b)⁻¹ i) = u.2.1.2 (b⁻¹ (a⁻¹ i))
      rw [mul_inv_rev, Perm.mul_apply]

lemma fin (n : ℕ) (F : Type*) [Fintype F] [MulAction (Permutation n) F] (colors : ℕ → ℕ) :
    Finite (Objects n F colors) := by
  unfold Objects
  infer_instance

end OMA.P_mo_198808

theorem OMA.solution : type_of% @OMA.S_mo_198808.main := by
  intro n F _ _ colors
  refine ⟨OMA.P_mo_198808.fin n F colors, OMA.P_mo_198808.instMA n F colors, ?_, ?_⟩
  · intro τ u
    refine ⟨rfl, rfl, fun i => ?_⟩
    show u.2.1.2 (τ⁻¹ (τ i)) = u.2.1.2 i
    simp
  · rw [OMA.P_mo_198808.gc_eq, OMA.P_mo_198808.card_objects]
    unfold cycleContribution
    rw [Nat.card_eq_fintype_card (α := Permutation n), Fintype.card_perm, Fintype.card_fin]
    congr 1
    push_cast
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    rw [OMA.P_mo_198808.card_col]
    push_cast
    ring
