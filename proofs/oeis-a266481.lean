import OMAStatements.S_oeis_a266481

namespace OEISA266481

open OMA.S_oeis_a266481
open scoped BigOperators Classical
open Finset PowerSeries Function

/-! ### Uniqueness of formal power series `N`-th roots with constant term `1` -/

private lemma coeff_pow_sub_of_eq_lt {P Q : PowerSeries ℝ}
    (hP0 : constantCoeff P = 1) (hQ0 : constantCoeff Q = 1)
    (n : ℕ) (hn : 1 ≤ n) (hlt : ∀ k < n, coeff k P = coeff k Q) :
    ∀ m : ℕ, coeff n (P ^ m) - coeff n (Q ^ m) =
      (m : ℝ) * (coeff n P - coeff n Q) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have hpow_lt : ∀ k < n, coeff k (P ^ m) = coeff k (Q ^ m) := by
      intro k hk
      clear ih
      induction m generalizing k with
      | zero => rfl
      | succ m ihm =>
        rw [pow_succ, pow_succ, coeff_mul, coeff_mul,
            Nat.sum_antidiagonal_eq_sum_range_succ
              (fun i j => coeff i (P ^ m) * coeff j P),
            Nat.sum_antidiagonal_eq_sum_range_succ
              (fun i j => coeff i (Q ^ m) * coeff j Q)]
        refine sum_congr rfl fun i hi => ?_
        have hik : i ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hi)
        rw [ihm i (lt_of_le_of_lt hik hk), hlt (k - i) (lt_of_le_of_lt (Nat.sub_le k i) hk)]
    have hPm0 : constantCoeff (P ^ m) = 1 := by rw [map_pow, hP0, one_pow]
    have hQm0 : constantCoeff (Q ^ m) = 1 := by rw [map_pow, hQ0, one_pow]
    obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [pow_succ, pow_succ, coeff_mul, coeff_mul,
        Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => coeff i (P ^ m) * coeff j P),
        Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => coeff i (Q ^ m) * coeff j Q),
        ← sum_sub_distrib,
        sum_range_succ, sum_range_succ']
    have hmid : ∑ i ∈ range n',
        (coeff (i + 1) (P ^ m) * coeff (n' + 1 - (i + 1)) P -
         coeff (i + 1) (Q ^ m) * coeff (n' + 1 - (i + 1)) Q) = 0 := by
      refine sum_eq_zero fun i hi => ?_
      have hi' : i < n' := mem_range.1 hi
      rw [hpow_lt (i + 1) (by omega), hlt (n' + 1 - (i + 1)) (by omega), sub_self]
    rw [hmid, zero_add, Nat.sub_zero, Nat.sub_self, coeff_zero_eq_constantCoeff,
        hP0, hQ0, hPm0, hQm0, one_mul, one_mul, mul_one, mul_one, ih]
    push_cast
    ring

private lemma pow_root_unique {P Q : PowerSeries ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hP0 : constantCoeff P = 1) (hQ0 : constantCoeff Q = 1)
    (hpow : P ^ N = Q ^ N) : P = Q := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      rw [coeff_zero_eq_constantCoeff, hP0, hQ0]
    | succ n =>
      have hdiff := coeff_pow_sub_of_eq_lt hP0 hQ0 (n + 1) (Nat.succ_pos n) ih N
      rw [hpow, sub_self] at hdiff
      have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
      rcases mul_eq_zero.1 hdiff.symm with h0 | h0
      · exact absurd h0 hNne
      · linarith

/-! ### Set partitions and the combinatorial exponential formula -/

private def SetPartitions {α : Type*} [DecidableEq α] (U : Finset α) : Finset (Finset (Finset α)) :=
  U.powerset.powerset.filter (fun P =>
    (∀ S ∈ P, S.Nonempty) ∧
    (∀ S ∈ P, ∀ T ∈ P, S ≠ T → Disjoint S T) ∧
    P.biUnion id = U)

private lemma mem_setPartitions_iff {α : Type*} [DecidableEq α] {U : Finset α}
    {P : Finset (Finset α)} :
    P ∈ SetPartitions U ↔
      (∀ S ∈ P, S.Nonempty) ∧
      (∀ S ∈ P, ∀ T ∈ P, S ≠ T → Disjoint S T) ∧
      P.biUnion id = U := by
  unfold SetPartitions
  simp only [mem_filter, mem_powerset, and_iff_right_iff_imp]
  rintro ⟨_, _, hunion⟩ S hSP
  rw [mem_powerset, ← hunion]
  intro x hx
  exact mem_biUnion.2 ⟨S, hSP, hx⟩

private lemma disjoint_image_of_inj {α β : Type*} [DecidableEq β] {f : α → β}
    (hf : Injective f) {s t : Finset α} (h : Disjoint s t) :
    Disjoint (s.image f) (t.image f) := by
  rw [disjoint_left]
  intro y hy1 hy2
  rcases mem_image.1 hy1 with ⟨a, ha, rfl⟩
  rcases mem_image.1 hy2 with ⟨b, hb, hab⟩
  exact disjoint_left.1 h ha (hf hab ▸ hb)

private lemma setPartitions_sum_card {α : Type*} [DecidableEq α] {U : Finset α}
    {P : Finset (Finset α)} (hP : P ∈ SetPartitions U) :
    ∑ S ∈ P, S.card = U.card := by
  rcases (mem_setPartitions_iff.1 hP) with ⟨_, hdisj, hunion⟩
  have h1 : (P.biUnion id).card = ∑ S ∈ P, (id S).card :=
    card_biUnion (fun S hS T hT hne => hdisj S hS T hT hne)
  rw [hunion] at h1
  exact h1.symm

private lemma sum_setPartitions_eq_subtype {γ : Type*} [DecidableEq γ] (W : Finset γ)
    {R : Type*} [CommSemiring R] (w : ℕ → R) :
    ∑ P ∈ SetPartitions W, ∏ S ∈ P, w S.card =
    ∑ P ∈ SetPartitions (univ : Finset W), ∏ S ∈ P, w S.card := by
  refine sum_bij (fun P _ => P.image (fun S => univ.filter (fun x : W => x.1 ∈ S)))
    ?_ ?_ ?_ ?_
  · intro P hP
    rcases mem_setPartitions_iff.1 hP with ⟨hne, hdisj, hunion⟩
    rw [mem_setPartitions_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro T hT
      rcases mem_image.1 hT with ⟨S, hSP, rfl⟩
      rcases hne S hSP with ⟨x, hxS⟩
      have hxW : x ∈ W := by rw [← hunion]; exact mem_biUnion.2 ⟨S, hSP, hxS⟩
      exact ⟨⟨x, hxW⟩, mem_filter.2 ⟨mem_univ _, hxS⟩⟩
    · intro T₁ hT₁ T₂ hT₂ hneT
      rcases mem_image.1 hT₁ with ⟨S₁, hS₁, rfl⟩
      rcases mem_image.1 hT₂ with ⟨S₂, hS₂, rfl⟩
      have hneS : S₁ ≠ S₂ := fun h => hneT (by rw [h])
      rw [disjoint_left]
      intro x hx1 hx2
      exact disjoint_left.1 (hdisj S₁ hS₁ S₂ hS₂ hneS)
        (mem_filter.1 hx1).2 (mem_filter.1 hx2).2
    · ext x
      simp only [mem_biUnion, mem_image, id_eq, mem_univ, iff_true]
      have hxW : x.1 ∈ P.biUnion id := hunion.symm ▸ x.2
      rcases mem_biUnion.1 hxW with ⟨S, hSP, hxS⟩
      exact ⟨_, ⟨S, hSP, rfl⟩, mem_filter.2 ⟨mem_univ _, hxS⟩⟩
  · intro P₁ hP₁ P₂ hP₂ heq
    have hsub1 : ∀ S ∈ P₁, S ⊆ W := fun S hS => by
      rw [← (mem_setPartitions_iff.1 hP₁).2.2]; intro x hx; exact mem_biUnion.2 ⟨S, hS, hx⟩
    have hsub2 : ∀ S ∈ P₂, S ⊆ W := fun S hS => by
      rw [← (mem_setPartitions_iff.1 hP₂).2.2]; intro x hx; exact mem_biUnion.2 ⟨S, hS, hx⟩
    ext S
    constructor
    · intro hS
      have hmem : univ.filter (fun x : W => x.1 ∈ S) ∈
          P₂.image (fun S => univ.filter (fun x : W => x.1 ∈ S)) := by
        rw [← heq]; exact mem_image_of_mem _ hS
      rcases mem_image.1 hmem with ⟨S', hS', hEq⟩
      have hSS' : S = S' := by
        ext x
        constructor
        · intro hx
          have hxW := hsub1 S hS hx
          have : (⟨x, hxW⟩ : W) ∈ univ.filter (fun y : W => y.1 ∈ S') := by
            rw [hEq]; exact mem_filter.2 ⟨mem_univ _, hx⟩
          exact (mem_filter.1 this).2
        · intro hx
          have hxW := hsub2 S' hS' hx
          have : (⟨x, hxW⟩ : W) ∈ univ.filter (fun y : W => y.1 ∈ S) := by
            rw [← hEq]; exact mem_filter.2 ⟨mem_univ _, hx⟩
          exact (mem_filter.1 this).2
      rwa [hSS']
    · intro hS
      have hmem : univ.filter (fun x : W => x.1 ∈ S) ∈
          P₁.image (fun S => univ.filter (fun x : W => x.1 ∈ S)) := by
        rw [heq]; exact mem_image_of_mem _ hS
      rcases mem_image.1 hmem with ⟨S', hS', hEq⟩
      have hSS' : S = S' := by
        ext x
        constructor
        · intro hx
          have hxW := hsub2 S hS hx
          have : (⟨x, hxW⟩ : W) ∈ univ.filter (fun y : W => y.1 ∈ S') := by
            rw [hEq]; exact mem_filter.2 ⟨mem_univ _, hx⟩
          exact (mem_filter.1 this).2
        · intro hx
          have hxW := hsub1 S' hS' hx
          have : (⟨x, hxW⟩ : W) ∈ univ.filter (fun y : W => y.1 ∈ S) := by
            rw [← hEq]; exact mem_filter.2 ⟨mem_univ _, hx⟩
          exact (mem_filter.1 this).2
      rwa [hSS']
  · intro Q hQ
    rcases mem_setPartitions_iff.1 hQ with ⟨hne, hdisj, hunion⟩
    refine ⟨Q.image (fun T => T.image Subtype.val), ?_, ?_⟩
    · rw [mem_setPartitions_iff]
      refine ⟨?_, ?_, ?_⟩
      · intro S hS
        rcases mem_image.1 hS with ⟨T, hTQ, rfl⟩
        rcases hne T hTQ with ⟨x, hxT⟩
        exact ⟨x.1, mem_image_of_mem _ hxT⟩
      · intro S₁ hS₁ S₂ hS₂ hneS
        rcases mem_image.1 hS₁ with ⟨T₁, hT₁, rfl⟩
        rcases mem_image.1 hS₂ with ⟨T₂, hT₂, rfl⟩
        have hneT : T₁ ≠ T₂ := fun h => hneS (by rw [h])
        rw [disjoint_left]
        intro x hx1 hx2
        rcases mem_image.1 hx1 with ⟨a, ha, rfl⟩
        rcases mem_image.1 hx2 with ⟨b, hb, hab⟩
        have hba : a = b := Subtype.ext hab.symm
        exact disjoint_left.1 (hdisj T₁ hT₁ T₂ hT₂ hneT) ha (hba ▸ hb)
      · ext x
        simp only [mem_biUnion, mem_image, id_eq]
        constructor
        · rintro ⟨_, ⟨T, _, rfl⟩, hxT⟩
          rcases mem_image.1 hxT with ⟨y, _, rfl⟩
          exact y.2
        · intro hx
          have hmem : (⟨x, hx⟩ : W) ∈ Q.biUnion id := by rw [hunion]; exact mem_univ _
          rcases mem_biUnion.1 hmem with ⟨T, hTQ, hxT⟩
          exact ⟨T.image Subtype.val, ⟨T, hTQ, rfl⟩, mem_image.2 ⟨⟨x, hx⟩, hxT, rfl⟩⟩
    · ext T
      simp only [mem_image]
      constructor
      · rintro ⟨_, ⟨T', hT', rfl⟩, rfl⟩
        have heqT : univ.filter (fun x : W => x.1 ∈ T'.image Subtype.val) = T' := by
          ext x; simp
        rwa [heqT]
      · intro hT
        refine ⟨T.image Subtype.val, ⟨T, hT, rfl⟩, ?_⟩
        ext x; simp
  · intro P hP
    have hsub : ∀ S ∈ P, S ⊆ W := fun S hS => by
      rw [← (mem_setPartitions_iff.1 hP).2.2]; intro x hx; exact mem_biUnion.2 ⟨S, hS, hx⟩
    have hinj : Set.InjOn (fun S => univ.filter (fun x : W => x.1 ∈ S)) (P : Set (Finset γ)) := by
      intro S₁ hS₁ S₂ hS₂ hEq
      dsimp only at hEq
      ext x
      constructor
      · intro hx
        have : (⟨x, hsub S₁ hS₁ hx⟩ : W) ∈ univ.filter (fun y : W => y.1 ∈ S₂) := by
          rw [← hEq]; exact mem_filter.2 ⟨mem_univ _, hx⟩
        exact (mem_filter.1 this).2
      · intro hx
        have : (⟨x, hsub S₂ hS₂ hx⟩ : W) ∈ univ.filter (fun y : W => y.1 ∈ S₁) := by
          rw [hEq]; exact mem_filter.2 ⟨mem_univ _, hx⟩
        exact (mem_filter.1 this).2
    rw [prod_image hinj]
    refine prod_congr rfl fun S hS => ?_
    congr 1
    symm
    refine card_bij (fun x _ => x.1) (fun x hx => (mem_filter.1 hx).2)
      (fun _ _ _ _ h => Subtype.ext h) (fun y hy => ⟨⟨y, hsub S hS hy⟩,
        mem_filter.2 ⟨mem_univ _, hy⟩, rfl⟩)

private lemma sum_setPartitions_congr {α β : Type*} [DecidableEq α] [DecidableEq β]
    {U : Finset α} {V : Finset β} (e : U ≃ V) {R : Type*} [CommSemiring R] (w : ℕ → R) :
    ∑ P ∈ SetPartitions U, ∏ S ∈ P, w S.card =
    ∑ Q ∈ SetPartitions V, ∏ T ∈ Q, w T.card := by
  rw [sum_setPartitions_eq_subtype U w, sum_setPartitions_eq_subtype V w]
  refine sum_bij (fun P _ => P.image (fun S => S.image e)) ?_ ?_ ?_ ?_
  · intro P hP
    rcases mem_setPartitions_iff.1 hP with ⟨hne, hdisj, hunion⟩
    rw [mem_setPartitions_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro T hT
      rcases mem_image.1 hT with ⟨S, hSP, rfl⟩
      exact (hne S hSP).image e
    · intro T₁ hT₁ T₂ hT₂ hneT
      rcases mem_image.1 hT₁ with ⟨S₁, hS₁, rfl⟩
      rcases mem_image.1 hT₂ with ⟨S₂, hS₂, rfl⟩
      have hneS : S₁ ≠ S₂ := fun h => hneT (by rw [h])
      exact disjoint_image_of_inj e.injective (hdisj S₁ hS₁ S₂ hS₂ hneS)
    · ext y
      simp only [mem_biUnion, mem_image, id_eq, mem_univ, iff_true]
      have hx : e.symm y ∈ P.biUnion id := by rw [hunion]; exact mem_univ _
      rcases mem_biUnion.1 hx with ⟨S, hSP, hxS⟩
      exact ⟨S.image e, ⟨S, hSP, rfl⟩, mem_image.2 ⟨e.symm y, hxS, e.apply_symm_apply y⟩⟩
  · intro P₁ _ P₂ _ heq
    ext S
    have hinjS : Injective (fun T : Finset U => T.image e) :=
      image_injective e.injective
    constructor
    · intro hS
      have hm : S.image e ∈ P₂.image (fun T => T.image e) := by
        rw [← heq]; exact mem_image_of_mem _ hS
      rcases mem_image.1 hm with ⟨S', hS', hEq⟩
      rwa [← hinjS hEq]
    · intro hS
      have hm : S.image e ∈ P₁.image (fun T => T.image e) := by
        rw [heq]; exact mem_image_of_mem _ hS
      rcases mem_image.1 hm with ⟨S', hS', hEq⟩
      rwa [← hinjS hEq]
  · intro Q hQ
    rcases mem_setPartitions_iff.1 hQ with ⟨hne, hdisj, hunion⟩
    refine ⟨Q.image (fun T => T.image e.symm), ?_, ?_⟩
    · rw [mem_setPartitions_iff]
      refine ⟨?_, ?_, ?_⟩
      · intro S hS
        rcases mem_image.1 hS with ⟨T, hTQ, rfl⟩
        exact (hne T hTQ).image e.symm
      · intro S₁ hS₁ S₂ hS₂ hneS
        rcases mem_image.1 hS₁ with ⟨T₁, hT₁, rfl⟩
        rcases mem_image.1 hS₂ with ⟨T₂, hT₂, rfl⟩
        exact disjoint_image_of_inj e.symm.injective
          (hdisj T₁ hT₁ T₂ hT₂ (fun h => hneS (by rw [h])))
      · ext x
        simp only [mem_biUnion, mem_image, id_eq, mem_univ, iff_true]
        have hy : e x ∈ Q.biUnion id := by rw [hunion]; exact mem_univ _
        rcases mem_biUnion.1 hy with ⟨T, hTQ, hyT⟩
        exact ⟨T.image e.symm, ⟨T, hTQ, rfl⟩, mem_image.2 ⟨e x, hyT, e.symm_apply_apply x⟩⟩
    · ext T
      simp only [mem_image]
      constructor
      · rintro ⟨_, ⟨T', hT', rfl⟩, rfl⟩
        have : (T'.image e.symm).image e = T' := by
          rw [image_image]
          simp
        rwa [this]
      · intro hT
        refine ⟨T.image e.symm, ⟨T, hT, rfl⟩, ?_⟩
        rw [image_image]
        simp
  · intro P _
    rw [prod_image (fun S₁ _ S₂ _ h => image_injective e.injective h)]
    refine prod_congr rfl fun S _ => ?_
    rw [Finset.card_image_of_injective _ e.injective]

private lemma sum_setPartitions_eq_of_card {α : Type*} [DecidableEq α] {U : Finset α} {k : ℕ}
    (hk : U.card = k) {R : Type*} [CommSemiring R] (w : ℕ → R) :
    ∑ P ∈ SetPartitions U, ∏ S ∈ P, w S.card =
    ∑ P ∈ SetPartitions (univ : Finset (Fin k)), ∏ S ∈ P, w S.card := by
  have hc : Fintype.card U = Fintype.card (univ : Finset (Fin k)) := by
    simp [hk]
  exact sum_setPartitions_congr (Fintype.equivOfCardEq hc) w

private noncomputable def expSeq (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ P ∈ SetPartitions (univ : Finset (Fin n)), ∏ S ∈ P, w S.card

private noncomputable def expPS (w : ℕ → ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n => expSeq w n / (n.factorial : ℝ)

private lemma expSeq_zero (w : ℕ → ℝ) : expSeq w 0 = 1 := by
  unfold expSeq
  have h0 : SetPartitions (univ : Finset (Fin 0)) = {∅} := by
    ext P
    rw [mem_setPartitions_iff, mem_singleton]
    constructor
    · rintro ⟨hne, _, _⟩
      ext S
      simp only [notMem_empty, iff_false]
      intro hS
      rcases hne S hS with ⟨x, _⟩
      exact Fin.elim0 x
    · rintro rfl
      refine ⟨by simp, by simp, ?_⟩
      ext x; exact Fin.elim0 x
  rw [h0]; simp

private lemma expPS_constantCoeff (w : ℕ → ℝ) : constantCoeff (expPS w) = 1 := by
  simp [expPS, expSeq_zero]

private lemma expSeq_scale (w : ℕ → ℝ) (r : ℝ) (n : ℕ) :
    expSeq (fun k => r ^ k * w k) n = r ^ n * expSeq w n := by
  unfold expSeq
  rw [mul_sum]
  refine sum_congr rfl fun P hP => ?_
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, setPartitions_sum_card hP,
      Finset.card_univ, Fintype.card_fin]

private lemma expSeq_add (w₁ w₂ : ℕ → ℝ) (n : ℕ) :
    expSeq (fun k => w₁ k + w₂ k) n =
      ∑ j ∈ range (n + 1), (Nat.choose n j : ℝ) * expSeq w₁ j * expSeq w₂ (n - j) := by
  unfold expSeq
  have h1 : ∀ P ∈ SetPartitions (univ : Finset (Fin n)),
      ∏ S ∈ P, (w₁ S.card + w₂ S.card) =
      ∑ P₁ ∈ P.powerset, (∏ S ∈ P₁, w₁ S.card) * (∏ S ∈ P \ P₁, w₂ S.card) := by
    intro P _
    rw [prod_add]
  rw [sum_congr rfl h1]
  have hsig :
      (∑ P ∈ SetPartitions (univ : Finset (Fin n)),
        ∑ P₁ ∈ P.powerset, (∏ S ∈ P₁, w₁ S.card) * (∏ S ∈ P \ P₁, w₂ S.card)) =
      ∑ x ∈ (SetPartitions (univ : Finset (Fin n))).sigma (fun P => P.powerset),
        (∏ S ∈ x.2, w₁ S.card) * (∏ S ∈ x.1 \ x.2, w₂ S.card) :=
    (sum_sigma (SetPartitions (univ : Finset (Fin n))) (fun P => P.powerset)
      (fun x => (∏ S ∈ x.2, w₁ S.card) * (∏ S ∈ x.1 \ x.2, w₂ S.card))).symm
  rw [hsig]
  let rhsIdx := (univ : Finset (Finset (Fin n))).sigma fun U =>
    SetPartitions U ×ˢ SetPartitions (univ \ U)
  have hbij :
      (∑ x ∈ (SetPartitions (univ : Finset (Fin n))).sigma (fun P => P.powerset),
        (∏ S ∈ x.2, w₁ S.card) * (∏ S ∈ x.1 \ x.2, w₂ S.card)) =
      ∑ y ∈ rhsIdx, (∏ S ∈ y.2.1, w₁ S.card) * (∏ S ∈ y.2.2, w₂ S.card) := by
    refine sum_bij (fun x _ => ⟨x.2.biUnion id, (x.2, x.1 \ x.2)⟩) ?_ ?_ ?_ ?_
    · rintro ⟨P, P₁⟩ hx
      rcases mem_sigma.1 hx with ⟨hP, hP₁⟩
      have hsub : P₁ ⊆ P := mem_powerset.1 hP₁
      rcases mem_setPartitions_iff.1 hP with ⟨hne, hdisj, hunion⟩
      refine mem_sigma.2 ⟨mem_univ _, mem_product.2 ⟨?_, ?_⟩⟩
      · rw [mem_setPartitions_iff]
        exact ⟨fun S hS => hne S (hsub hS),
               fun S hS T hT => hdisj S (hsub hS) T (hsub hT), rfl⟩
      · rw [mem_setPartitions_iff]
        refine ⟨fun S hS => hne S (mem_sdiff.1 hS).1,
                fun S hS T hT => hdisj S (mem_sdiff.1 hS).1 T (mem_sdiff.1 hT).1, ?_⟩
        ext a
        simp only [mem_biUnion, mem_sdiff, id_eq, mem_univ, true_and]
        constructor
        · rintro ⟨S, ⟨hSP, hSnP₁⟩, haS⟩
          rintro ⟨T, hTP₁, haT⟩
          have hneST : S ≠ T := fun h => hSnP₁ (h ▸ hTP₁)
          exact disjoint_left.1 (hdisj S hSP T (hsub hTP₁) hneST) haS haT
        · intro hnot
          have haU : a ∈ P.biUnion id := by rw [hunion]; exact mem_univ a
          rcases mem_biUnion.1 haU with ⟨S, hSP, haS⟩
          refine ⟨S, ⟨hSP, fun hSP₁ => hnot ⟨S, hSP₁, haS⟩⟩, haS⟩
    · rintro ⟨P, P₁⟩ hx ⟨Q, Q₁⟩ hy heq
      have hsubP : P₁ ⊆ P := mem_powerset.1 (mem_sigma.1 hx).2
      have hsubQ : Q₁ ⊆ Q := mem_powerset.1 (mem_sigma.1 hy).2
      have hfst : P₁.biUnion id = Q₁.biUnion id := congrArg Sigma.fst heq
      have hsnd : (P₁, P \ P₁) = (Q₁, Q \ Q₁) := by
        have := (Sigma.ext_iff.1 heq).2
        simpa [hfst] using this
      have h1' : P₁ = Q₁ := congrArg Prod.fst hsnd
      have h2' : P \ P₁ = Q \ Q₁ := congrArg Prod.snd hsnd
      have hPQ : P = Q := by
        rw [← sdiff_union_of_subset hsubP, ← sdiff_union_of_subset hsubQ, h2', h1']
      exact Sigma.ext hPQ (heq_of_eq h1')
    · rintro ⟨U, ⟨P₁, P₂⟩⟩ hy
      rcases mem_sigma.1 hy with ⟨_, hprod⟩
      dsimp only at hprod
      rcases mem_product.1 hprod with ⟨hP₁, hP₂⟩
      dsimp only at hP₁ hP₂
      rcases mem_setPartitions_iff.1 hP₁ with ⟨hne₁, hdisj₁, hu₁⟩
      rcases mem_setPartitions_iff.1 hP₂ with ⟨hne₂, hdisj₂, hu₂⟩
      have hdisj12 : Disjoint P₁ P₂ := by
        rw [disjoint_left]
        intro S hS₁ hS₂
        rcases hne₁ S hS₁ with ⟨a, ha⟩
        have ha1 : a ∈ U := by rw [← hu₁]; exact mem_biUnion.2 ⟨S, hS₁, ha⟩
        have ha2 : a ∈ univ \ U := by rw [← hu₂]; exact mem_biUnion.2 ⟨S, hS₂, ha⟩
        exact (mem_sdiff.1 ha2).2 ha1
      refine ⟨⟨P₁ ∪ P₂, P₁⟩, ?_, ?_⟩
      · refine mem_sigma.2 ⟨?_, mem_powerset.2 subset_union_left⟩
        dsimp only
        rw [mem_setPartitions_iff]
        refine ⟨?_, ?_, ?_⟩
        · intro S hS
          rcases mem_union.1 hS with h | h
          · exact hne₁ S h
          · exact hne₂ S h
        · intro S hS T hT hneST
          rcases mem_union.1 hS with hS | hS <;> rcases mem_union.1 hT with hT | hT
          · exact hdisj₁ S hS T hT hneST
          · rw [disjoint_left]
            intro a haS haT
            have h1 : a ∈ U := by rw [← hu₁]; exact mem_biUnion.2 ⟨S, hS, haS⟩
            have h2 : a ∈ univ \ U := by rw [← hu₂]; exact mem_biUnion.2 ⟨T, hT, haT⟩
            exact (mem_sdiff.1 h2).2 h1
          · rw [disjoint_left]
            intro a haS haT
            have h1 : a ∈ U := by rw [← hu₁]; exact mem_biUnion.2 ⟨T, hT, haT⟩
            have h2 : a ∈ univ \ U := by rw [← hu₂]; exact mem_biUnion.2 ⟨S, hS, haS⟩
            exact (mem_sdiff.1 h2).2 h1
          · exact hdisj₂ S hS T hT hneST
        · rw [union_biUnion, hu₁, hu₂, union_sdiff_of_subset (subset_univ U)]
      · refine Sigma.ext hu₁ (heq_of_eq ?_)
        ext <;> simp [union_sdiff_cancel_left hdisj12]
    · intro x _; rfl
  rw [hbij]
  dsimp only [rhsIdx]
  rw [sum_sigma]
  have hU_eval : ∀ U : Finset (Fin n),
      (∑ x ∈ SetPartitions U ×ˢ SetPartitions (univ \ U),
        (∏ S ∈ x.1, w₁ S.card) * (∏ S ∈ x.2, w₂ S.card)) =
      (∑ P ∈ SetPartitions (univ : Finset (Fin U.card)), ∏ S ∈ P, w₁ S.card) *
      (∑ P ∈ SetPartitions (univ : Finset (Fin (n - U.card))), ∏ S ∈ P, w₂ S.card) := by
    intro U
    rw [sum_product]
    dsimp only
    rw [← sum_mul_sum]
    have hcard_c : (univ \ U).card = n - U.card := by
      rw [card_sdiff, inter_univ, Finset.card_univ, Fintype.card_fin]
    rw [sum_setPartitions_eq_of_card rfl w₁, sum_setPartitions_eq_of_card hcard_c w₂]
  simp_rw [hU_eval]
  have hgroup :
      (∑ U : Finset (Fin n),
        (∑ P ∈ SetPartitions (univ : Finset (Fin U.card)), ∏ S ∈ P, w₁ S.card) *
        (∑ P ∈ SetPartitions (univ : Finset (Fin (n - U.card))), ∏ S ∈ P, w₂ S.card)) =
      ∑ j ∈ range (n + 1),
        ∑ U ∈ (univ : Finset (Fin n)).powersetCard j,
          (∑ P ∈ SetPartitions (univ : Finset (Fin j)), ∏ S ∈ P, w₁ S.card) *
          (∑ P ∈ SetPartitions (univ : Finset (Fin (n - j))), ∏ S ∈ P, w₂ S.card) := by
    have hEqJ : ∀ j : ℕ,
        (∑ U ∈ (univ : Finset (Fin n)).powersetCard j,
          (∑ P ∈ SetPartitions (univ : Finset (Fin j)), ∏ S ∈ P, w₁ S.card) *
          (∑ P ∈ SetPartitions (univ : Finset (Fin (n - j))), ∏ S ∈ P, w₂ S.card)) =
        ∑ U ∈ (univ : Finset (Fin n)).powersetCard j,
          (∑ P ∈ SetPartitions (univ : Finset (Fin U.card)), ∏ S ∈ P, w₁ S.card) *
          (∑ P ∈ SetPartitions (univ : Finset (Fin (n - U.card))), ∏ S ∈ P, w₂ S.card) := by
      intro j
      refine sum_congr rfl fun U hU => ?_
      rw [(mem_powersetCard.1 hU).2]
    simp_rw [hEqJ]
    symm
    rw [← sum_biUnion]
    · refine sum_congr ?_ fun U _ => rfl
      ext U
      simp only [mem_univ, mem_biUnion, mem_range, mem_powersetCard,
        subset_univ, true_and, iff_true]
      exact ⟨U.card, Nat.lt_succ_of_le (by simpa using card_le_univ U), rfl⟩
    · intro j₁ _ j₂ _ hne
      change Disjoint _ _
      rw [disjoint_left]
      intro U h1 h2
      exact hne ((mem_powersetCard.1 h1).2.symm.trans (mem_powersetCard.1 h2).2)
  rw [hgroup]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_const, nsmul_eq_mul, card_powersetCard, Finset.card_univ, Fintype.card_fin]
  ring

private lemma expPS_add (w₁ w₂ : ℕ → ℝ) :
    expPS (fun k => w₁ k + w₂ k) = expPS w₁ * expPS w₂ := by
  ext n
  rw [coeff_mul]
  simp only [expPS, PowerSeries.coeff_mk]
  rw [expSeq_add w₁ w₂ n, sum_div]
  rw [Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (expSeq w₁ i / (i.factorial : ℝ)) * (expSeq w₂ j / (j.factorial : ℝ))) n]
  refine sum_congr rfl fun j hj => ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hj)
  have hfac : (Nat.choose n j : ℝ) * (j.factorial : ℝ) * ((n - j).factorial : ℝ) = (n.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn
  have hnf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hjf : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have hnjf : ((n - j).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n - j)
  field_simp [hnf, hjf, hnjf]
  calc (Nat.choose n j : ℝ) * expSeq w₁ j * expSeq w₂ (n - j) * (j.factorial : ℝ) * ((n - j).factorial : ℝ)
      = ((Nat.choose n j : ℝ) * (j.factorial : ℝ) * ((n - j).factorial : ℝ)) * (expSeq w₁ j * expSeq w₂ (n - j)) := by
        ring
    _ = (n.factorial : ℝ) * (expSeq w₁ j * expSeq w₂ (n - j)) := by rw [hfac]
    _ = expSeq w₁ j * expSeq w₂ (n - j) * (n.factorial : ℝ) := by ring

private lemma expPS_pow (w : ℕ → ℝ) (N : ℕ) :
    (expPS w) ^ N = expPS (fun k => (N : ℝ) * w k) := by
  induction N with
  | zero =>
    ext n
    cases n with
    | zero => simp [expPS, expSeq_zero]
    | succ n =>
      simp only [pow_zero, coeff_one, Nat.succ_ne_zero, ↓reduceIte, expPS, PowerSeries.coeff_mk,
        zero_mul, Nat.cast_zero]
      have h0 : expSeq (fun _ => (0 : ℝ)) (n + 1) = 0 := by
        unfold expSeq
        refine sum_eq_zero fun P hP => ?_
        have hPne : P.Nonempty := by
          by_contra hempty
          rw [not_nonempty_iff_eq_empty] at hempty
          have hu := (mem_setPartitions_iff.1 hP).2.2
          rw [hempty, biUnion_empty] at hu
          have : (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) ∈ (∅ : Finset (Fin (n + 1))) := by
            rw [hu]; exact mem_univ _
          exact notMem_empty _ this
        rcases hPne with ⟨S, hSP⟩
        exact prod_eq_zero hSP rfl
      rw [h0, zero_div]
  | succ N ih =>
    rw [pow_succ, ih, ← expPS_add]
    congr 1
    funext k
    push_cast
    ring

/-! ### Two-arrow labelled digraphs and connected-component decomposition -/

private abbrev Cfg (V : Type*) (N : ℕ) := V → (Fin N ⊕ V) × (Fin N ⊕ V)

private def adj {V : Type*} {N : ℕ} (f : Cfg V N) (u v : V) : Prop :=
  (f u).1 = Sum.inr v ∨ (f u).2 = Sum.inr v ∨ (f v).1 = Sum.inr u ∨ (f v).2 = Sum.inr u

private def conn {V : Type*} {N : ℕ} (f : Cfg V N) : V → V → Prop :=
  Relation.ReflTransGen (adj f)

private lemma adj_symm {V : Type*} {N : ℕ} (f : Cfg V N) {u v : V} (h : adj f u v) : adj f v u := by
  rcases h with h | h | h | h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

private lemma conn_symm {V : Type*} {N : ℕ} (f : Cfg V N) {u v : V} (h : conn f u v) : conn f v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih => exact Relation.ReflTransGen.head (adj_symm f hab) ih

private noncomputable def ConnCfg (V : Type*) [Fintype V] [DecidableEq V] (N : ℕ) : Finset (Cfg V N) :=
  univ.filter (fun f => ∀ u v : V, conn f u v)

private lemma mem_connCfg {V : Type*} [Fintype V] [DecidableEq V] {N : ℕ} {f : Cfg V N} :
    f ∈ ConnCfg V N ↔ ∀ u v : V, conn f u v := by
  simp [ConnCfg]

private lemma card_connCfg_congr {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (e : V ≃ W) (N : ℕ) :
    (ConnCfg V N).card = (ConnCfg W N).card := by
  let mapSlot (x : Fin N ⊕ V) : Fin N ⊕ W := x.map id e
  let unmapSlot (y : Fin N ⊕ W) : Fin N ⊕ V := y.map id e.symm
  have hml : ∀ x, unmapSlot (mapSlot x) = x := fun x => by cases x <;> simp [mapSlot, unmapSlot]
  have hmr : ∀ y, mapSlot (unmapSlot y) = y := fun y => by cases y <;> simp [mapSlot, unmapSlot]
  let φ (f : Cfg V N) : Cfg W N := fun w => (mapSlot (f (e.symm w)).1, mapSlot (f (e.symm w)).2)
  let ψ (g : Cfg W N) : Cfg V N := fun v => (unmapSlot (g (e v)).1, unmapSlot (g (e v)).2)
  have hadj_iff : ∀ f u v, adj (φ f) (e u) (e v) ↔ adj f u v := by
    intro f u v
    simp only [adj, φ, mapSlot, Equiv.symm_apply_apply]
    constructor
    · rintro (h | h | h | h)
      · cases hf : (f u).1 <;> simp [hf] at h; exact Or.inl (by rw [h])
      · cases hf : (f u).2 <;> simp [hf] at h; exact Or.inr (Or.inl (by rw [h]))
      · cases hf : (f v).1 <;> simp [hf] at h; exact Or.inr (Or.inr (Or.inl (by rw [h])))
      · cases hf : (f v).2 <;> simp [hf] at h; exact Or.inr (Or.inr (Or.inr (by rw [h])))
    · rintro (h | h | h | h)
      · exact Or.inl (by rw [h]; rfl)
      · exact Or.inr (Or.inl (by rw [h]; rfl))
      · exact Or.inr (Or.inr (Or.inl (by rw [h]; rfl)))
      · exact Or.inr (Or.inr (Or.inr (by rw [h]; rfl)))
  have hconn_iff : ∀ f u v, conn (φ f) (e u) (e v) ↔ conn f u v := by
    intro f u v
    constructor
    · intro h
      have h' : ∀ a b, conn (φ f) a b → conn f (e.symm a) (e.symm b) := by
        intro a b hab
        induction hab with
        | refl => exact Relation.ReflTransGen.refl
        | @tail x y _ hstep ih =>
          have hxy : adj f (e.symm x) (e.symm y) :=
            (hadj_iff f (e.symm x) (e.symm y)).1 (by simpa using hstep)
          exact Relation.ReflTransGen.tail ih hxy
      simpa using h' (e u) (e v) h
    · intro h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        exact Relation.ReflTransGen.tail ih ((hadj_iff f _ _).2 hstep)
  refine card_bij (fun f _ => φ f) ?_ ?_ ?_
  · intro f hf
    refine mem_connCfg.2 fun w₁ w₂ => ?_
    simpa using (hconn_iff f (e.symm w₁) (e.symm w₂)).2 (mem_connCfg.1 hf _ _)
  · intro f₁ _ f₂ _ heq
    funext v
    have h := congrFun heq (e v)
    simp only [φ, Equiv.symm_apply_apply, Prod.mk.injEq] at h
    exact Prod.ext (by rw [← hml (f₁ v).1, ← hml (f₂ v).1, h.1])
                   (by rw [← hml (f₁ v).2, ← hml (f₂ v).2, h.2])
  · intro g hg
    refine ⟨ψ g, mem_connCfg.2 fun u v => ?_, ?_⟩
    · have hφψ : φ (ψ g) = g := by
        funext w; simp [φ, ψ, hmr]
      rw [← hconn_iff (ψ g) u v, hφψ]
      exact mem_connCfg.1 hg (e u) (e v)
    · funext w; simp [φ, ψ, hmr]

private noncomputable def connCount (N k : ℕ) : ℕ :=
  (ConnCfg (Fin k) N).card

private noncomputable def compClass {n N : ℕ} (f : Cfg (Fin n) N) (u : Fin n) : Finset (Fin n) :=
  univ.filter (fun v => conn f u v)

private noncomputable def compPart {n N : ℕ} (f : Cfg (Fin n) N) : Finset (Finset (Fin n)) :=
  univ.image (compClass f)

private lemma compPart_mem {n N : ℕ} (f : Cfg (Fin n) N) :
    compPart f ∈ SetPartitions (univ : Finset (Fin n)) := by
  rw [mem_setPartitions_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro S hS
    rcases mem_image.1 hS with ⟨u, _, rfl⟩
    exact ⟨u, mem_filter.2 ⟨mem_univ _, Relation.ReflTransGen.refl⟩⟩
  · intro S hS T hT hne
    rcases mem_image.1 hS with ⟨u, _, rfl⟩
    rcases mem_image.1 hT with ⟨v, _, rfl⟩
    rw [disjoint_left]
    intro w hwu hwv
    have h1 : conn f u w := (mem_filter.1 hwu).2
    have h2 : conn f v w := (mem_filter.1 hwv).2
    have huv : conn f u v := Relation.ReflTransGen.trans h1 (conn_symm f h2)
    apply hne
    ext z
    simp only [compClass, mem_filter, mem_univ, true_and]
    exact ⟨fun h => Relation.ReflTransGen.trans (conn_symm f huv) h,
           fun h => Relation.ReflTransGen.trans huv h⟩
  · ext u
    simp only [mem_biUnion, compPart, mem_image, mem_univ, true_and,
      id_eq, iff_true]
    exact ⟨compClass f u, ⟨u, rfl⟩, mem_filter.2 ⟨mem_univ _, Relation.ReflTransGen.refl⟩⟩

private lemma cfg_pow_eq_expSeq (N n : ℕ) :
    ((N + n) ^ (2 * n) : ℝ) = expSeq (fun k => (connCount N k : ℝ)) n := by
  have hcard_cfg : Fintype.card (Cfg (Fin n) N) = (N + n) ^ (2 * n) := by
    simp only [Cfg, Fintype.card_fun, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    rw [pow_mul', sq, mul_pow]
  have hnat : Fintype.card (Cfg (Fin n) N) =
      ∑ P ∈ SetPartitions (univ : Finset (Fin n)), ∏ S ∈ P, connCount N S.card := by
    rw [← Finset.card_univ]
    have hsplit : (univ : Finset (Cfg (Fin n) N)).card =
        ∑ P ∈ SetPartitions (univ : Finset (Fin n)),
          ((univ : Finset (Cfg (Fin n) N)).filter (fun f => compPart f = P)).card := by
      rw [← card_biUnion]
      · congr 1
        ext f
        simp only [mem_univ, mem_biUnion, mem_filter, true_and, true_iff]
        exact ⟨compPart f, compPart_mem f, rfl⟩
      · intro P₁ _ P₂ _ hne
        change Disjoint _ _
        rw [disjoint_left]
        intro f h1 h2
        exact hne ((mem_filter.1 h1).2.symm.trans (mem_filter.1 h2).2)
    rw [hsplit]
    refine sum_congr rfl fun P hP => ?_
    rcases mem_setPartitions_iff.1 hP with ⟨hneP, hdisjP, hunionP⟩
    have hprod_eq : (∏ S ∈ P, connCount N S.card) =
        (Fintype.piFinset (fun S : P => ConnCfg S.1 N)).card := by
      rw [Fintype.card_piFinset, ← prod_coe_sort P (fun S => connCount N S.card)]
      refine prod_congr rfl fun S _ => ?_
      have heq : Fintype.card (Fin S.1.card) = Fintype.card S.1 := by simp
      exact card_connCfg_congr (Fintype.equivOfCardEq heq) N
    rw [hprod_eq]
    have hmem_uniq : ∀ u : Fin n, ∃! S : P, u ∈ S.1 := by
      intro u
      have hu : u ∈ P.biUnion id := by rw [hunionP]; exact mem_univ u
      rcases mem_biUnion.1 hu with ⟨S, hSP, huS⟩
      refine ⟨⟨S, hSP⟩, huS, fun T huT => Subtype.ext ?_⟩
      by_contra hne
      exact disjoint_left.1 (hdisjP T.1 T.2 S hSP hne) huT huS
    let blockOf (u : Fin n) : P := Classical.choose (hmem_uniq u)
    have hmem_blockOf : ∀ u : Fin n, u ∈ (blockOf u).1 := fun u =>
      (Classical.choose_spec (hmem_uniq u)).1
    have hblockOf_eq : ∀ (u : Fin n) (S : P), u ∈ S.1 → blockOf u = S := fun u S hu =>
      ((Classical.choose_spec (hmem_uniq u)).2 S hu).symm
    let restrictSlot (f : Cfg (Fin n) N) (hf : compPart f = P) (S : P) (u : S.1)
        (x : Fin N ⊕ Fin n) (hx : ∀ v, x = Sum.inr v → adj f u.1 v) : Fin N ⊕ S.1 :=
      match x with
      | Sum.inl r => Sum.inl r
      | Sum.inr v => Sum.inr ⟨v, by
          have hcompS : compClass f u.1 = S.1 := by
            have hmem1 : compClass f u.1 ∈ P := by
              have h0 : compClass f u.1 ∈ compPart f := mem_image_of_mem _ (mem_univ u.1)
              rwa [hf] at h0
            by_contra hne
            have hdu := disjoint_left.1 (hdisjP _ hmem1 S.1 S.2 hne)
              (mem_filter.2 ⟨mem_univ _, Relation.ReflTransGen.refl⟩) u.2
            exact hdu
          rw [← hcompS]
          exact mem_filter.2 ⟨mem_univ _, Relation.ReflTransGen.single (hx v rfl)⟩⟩
    refine card_bij
      (fun f hf => fun S : P => fun u : S.1 =>
        (restrictSlot f (mem_filter.1 hf).2 S u (f u.1).1 (fun v hv => Or.inl hv),
         restrictSlot f (mem_filter.1 hf).2 S u (f u.1).2 (fun v hv => Or.inr (Or.inl hv))))
      ?_ ?_ ?_
    · intro f hf
      have hfP : compPart f = P := (mem_filter.1 hf).2
      rw [Fintype.mem_piFinset]
      intro S
      refine mem_connCfg.2 fun u v => ?_
      have hcompS : compClass f u.1 = S.1 := by
        have hmem1 : compClass f u.1 ∈ P := by
          have h0 : compClass f u.1 ∈ compPart f := mem_image_of_mem _ (mem_univ u.1)
          rwa [hfP] at h0
        by_contra hne
        exact disjoint_left.1 (hdisjP _ hmem1 S.1 S.2 hne)
          (mem_filter.2 ⟨mem_univ _, Relation.ReflTransGen.refl⟩) u.2
      have hconn_uv : conn f u.1 v.1 := by
        have hv' : v.1 ∈ compClass f u.1 := by rw [hcompS]; exact v.2
        exact (mem_filter.1 hv').2
      have hpath : ∀ a b : Fin n, conn f u.1 a → conn f a b →
          ∀ (ha : a ∈ S.1) (hb : b ∈ S.1),
            conn (fun x : S.1 =>
              (restrictSlot f hfP S x (f x.1).1 (fun w hw => Or.inl hw),
               restrictSlot f hfP S x (f x.1).2 (fun w hw => Or.inr (Or.inl hw))))
              ⟨a, ha⟩ ⟨b, hb⟩ := by
        intro a b hua hab
        induction hab with
        | refl => intro ha hb; exact Relation.ReflTransGen.refl
        | @tail x y hab' hstep ih =>
          intro ha hy
          have hux : conn f u.1 x := Relation.ReflTransGen.trans hua hab'
          have hx : x ∈ S.1 := by rw [← hcompS]; exact mem_filter.2 ⟨mem_univ _, hux⟩
          refine Relation.ReflTransGen.tail (ih ha hx) ?_
          rcases hstep with h1 | h2 | h3 | h4
          · left; simp only [restrictSlot, h1]
          · right; left; simp only [restrictSlot, h2]
          · right; right; left; simp only [restrictSlot, h3]
          · right; right; right; simp only [restrictSlot, h4]
      exact hpath u.1 v.1 Relation.ReflTransGen.refl hconn_uv u.2 v.2
    · intro f₁ hf₁ f₂ hf₂ heq
      funext u
      let S := blockOf u
      have huS : u ∈ S.1 := hmem_blockOf u
      have h := congrFun (congrFun heq S) ⟨u, huS⟩
      simp only [Prod.mk.injEq] at h
      have hslot : ∀ (x y : Fin N ⊕ Fin n) hx hy,
          restrictSlot f₁ (mem_filter.1 hf₁).2 S ⟨u, huS⟩ x hx =
          restrictSlot f₂ (mem_filter.1 hf₂).2 S ⟨u, huS⟩ y hy → x = y := by
        intro x y hx hy he
        cases x <;> cases y <;> simp [restrictSlot] at he ⊢ <;> exact he
      exact Prod.ext (hslot _ _ _ _ h.1) (hslot _ _ _ _ h.2)
    · intro gs hgs
      rw [Fintype.mem_piFinset] at hgs
      let liftSlot (S : P) (x : Fin N ⊕ S.1) : Fin N ⊕ Fin n := x.map id Subtype.val
      let f : Cfg (Fin n) N := fun u =>
        let S := blockOf u
        let g := gs S ⟨u, hmem_blockOf u⟩
        (liftSlot S g.1, liftSlot S g.2)
      have hf_on_S : ∀ (S : P) (u : S.1),
          f u.1 = (liftSlot S (gs S u).1, liftSlot S (gs S u).2) := by
        intro S u
        have hb : blockOf u.1 = S := hblockOf_eq u.1 S u.2
        have hgen : ∀ (T : P) (ht : u.1 ∈ T.1), T = S →
            (liftSlot T (gs T ⟨u.1, ht⟩).1, liftSlot T (gs T ⟨u.1, ht⟩).2) =
            (liftSlot S (gs S u).1, liftSlot S (gs S u).2) := by
          rintro _ ht rfl; rfl
        exact hgen (blockOf u.1) (hmem_blockOf u.1) hb
      have hadj_same : ∀ u v : Fin n, adj f u v → blockOf u = blockOf v := by
        intro u v h
        rcases h with h | h | h | h
        · dsimp only [f, liftSlot] at h
          cases h1 : (gs (blockOf u) ⟨u, hmem_blockOf u⟩).1 with
          | inl _ => simp [h1] at h
          | inr w =>
            simp [h1] at h
            rw [← h]
            exact (hblockOf_eq w.1 (blockOf u) w.2).symm
        · dsimp only [f, liftSlot] at h
          cases h1 : (gs (blockOf u) ⟨u, hmem_blockOf u⟩).2 with
          | inl _ => simp [h1] at h
          | inr w =>
            simp [h1] at h
            rw [← h]
            exact (hblockOf_eq w.1 (blockOf u) w.2).symm
        · dsimp only [f, liftSlot] at h
          cases h1 : (gs (blockOf v) ⟨v, hmem_blockOf v⟩).1 with
          | inl _ => simp [h1] at h
          | inr w =>
            simp [h1] at h
            rw [← h]
            exact hblockOf_eq w.1 (blockOf v) w.2
        · dsimp only [f, liftSlot] at h
          cases h1 : (gs (blockOf v) ⟨v, hmem_blockOf v⟩).2 with
          | inl _ => simp [h1] at h
          | inr w =>
            simp [h1] at h
            rw [← h]
            exact hblockOf_eq w.1 (blockOf v) w.2
      have hconn_same : ∀ u v : Fin n, conn f u v → blockOf u = blockOf v := by
        intro u v h
        induction h with
        | refl => rfl
        | tail _ hstep ih => exact ih.trans (hadj_same _ _ hstep)
      have hconn_within : ∀ (S : P) (u v : S.1), conn f u.1 v.1 := by
        intro S u v
        have hconnS := mem_connCfg.1 (hgs S) u v
        induction hconnS with
        | refl => exact Relation.ReflTransGen.refl
        | @tail x y _ hstep ih =>
          refine Relation.ReflTransGen.tail ih ?_
          rcases hstep with h | h | h | h
          · left; rw [hf_on_S S x, h]; rfl
          · right; left; rw [hf_on_S S x, h]; rfl
          · right; right; left; rw [hf_on_S S y, h]; rfl
          · right; right; right; rw [hf_on_S S y, h]; rfl
      have hfP : compPart f = P := by
        ext S
        simp only [compPart, mem_image, mem_univ, true_and]
        constructor
        · rintro ⟨u, rfl⟩
          have heqC : compClass f u = (blockOf u).1 := by
            ext v
            simp only [compClass, mem_filter, mem_univ, true_and]
            constructor
            · intro h
              rw [hconn_same u v h]
              exact hmem_blockOf v
            · intro hv
              exact hconn_within (blockOf u) ⟨u, hmem_blockOf u⟩ ⟨v, hv⟩
          rw [heqC]
          exact (blockOf u).2
        · intro hSP
          rcases hneP S hSP with ⟨u, huS⟩
          refine ⟨u, ?_⟩
          have hb : blockOf u = ⟨S, hSP⟩ := hblockOf_eq u ⟨S, hSP⟩ huS
          ext v
          simp only [compClass, mem_filter, mem_univ, true_and]
          constructor
          · intro h
            have hbv : blockOf v = ⟨S, hSP⟩ := (hconn_same u v h).symm.trans hb
            have hv := hmem_blockOf v
            rwa [hbv] at hv
          · intro hvS
            exact hconn_within ⟨S, hSP⟩ ⟨u, huS⟩ ⟨v, hvS⟩
      refine ⟨f, mem_filter.2 ⟨mem_univ _, hfP⟩, ?_⟩
      funext S u
      have hfu := hf_on_S S u
      ext
      · cases h1 : (gs S u).1 <;> simp [restrictSlot, hfu, liftSlot, h1]
      · cases h2 : (gs S u).2 <;> simp [restrictSlot, hfu, liftSlot, h2]
  have hnatR : ((Fintype.card (Cfg (Fin n) N) : ℕ) : ℝ) =
      expSeq (fun k => (connCount N k : ℝ)) n := by
    rw [hnat, expSeq]
    push_cast
    rfl
  rw [hcard_cfg] at hnatR
  simpa [Nat.cast_pow, Nat.cast_add] using hnatR

private lemma F_eq_expPS (N : ℕ) (_hN : 1 ≤ N) :
    F N = expPS (fun k => (connCount N k : ℝ) / (N : ℝ) ^ k) := by
  ext n
  simp only [F, expPS, PowerSeries.coeff_mk]
  have h1 : expSeq (fun k => (connCount N k : ℝ) / (N : ℝ) ^ k) n =
      ((N : ℝ) + n) ^ (2 * n) / (N : ℝ) ^ n := by
    have hrew : (fun k => (connCount N k : ℝ) / (N : ℝ) ^ k) =
        (fun k => ((N : ℝ)⁻¹) ^ k * (connCount N k : ℝ)) := by
      funext k; rw [inv_pow, div_eq_inv_mul]
    rw [hrew, expSeq_scale, ← cfg_pow_eq_expSeq, inv_pow, div_eq_inv_mul, mul_comm]
  rw [h1]

private lemma G_eq_expPS {G : ℕ → PowerSeries ℝ}
    (hG : ∀ N : ℕ, 1 ≤ N → constantCoeff (G N) = 1 ∧ G N ^ N = F N)
    (N : ℕ) (hN : 1 ≤ N) :
    G N = expPS (fun k => (connCount N k : ℝ) / (N : ℝ) ^ (k + 1)) := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  refine pow_root_unique hN (hG N hN).1 (expPS_constantCoeff _) ?_
  rw [(hG N hN).2, F_eq_expPS N hN, expPS_pow]
  congr 1
  funext k
  rw [pow_succ']
  field_simp [hN0]

/-! ### Templates, tree edge bound, and limit as `N → ∞` -/

private abbrev Template (V : Type*) := V → Option V × Option V

private def tAdj {V : Type*} (τ : Template V) (u v : V) : Prop :=
  (τ u).1 = some v ∨ (τ u).2 = some v ∨ (τ v).1 = some u ∨ (τ v).2 = some u

private def tConn {V : Type*} (τ : Template V) : V → V → Prop :=
  Relation.ReflTransGen (tAdj τ)

private lemma tAdj_symm {V : Type*} (τ : Template V) {u v : V} (h : tAdj τ u v) : tAdj τ v u := by
  rcases h with h | h | h | h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

private lemma tConn_symm {V : Type*} (τ : Template V) {u v : V} (h : tConn τ u v) : tConn τ v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih => exact Relation.ReflTransGen.head (tAdj_symm τ hab) ih

private noncomputable def ConnTemplates (V : Type*) [Fintype V] [DecidableEq V] : Finset (Template V) :=
  univ.filter (fun τ => ∀ u v : V, tConn τ u v)

private lemma mem_connTemplates {V : Type*} [Fintype V] [DecidableEq V] {τ : Template V} :
    τ ∈ ConnTemplates V ↔ ∀ u v : V, tConn τ u v := by
  simp [ConnTemplates]

private def extCount {V : Type*} [Fintype V] (τ : Template V) : ℕ :=
  (univ.filter (fun v : V => (τ v).1 = none)).card +
  (univ.filter (fun v : V => (τ v).2 = none)).card

private def intSlots {V : Type*} [Fintype V] (τ : Template V) : Finset (V × Bool) :=
  univ.filter (fun x => if x.2 then (τ x.1).2.isSome else (τ x.1).1.isSome)

private lemma extCount_add_intSlots {V : Type*} [Fintype V] [DecidableEq V] (τ : Template V) :
    extCount τ + (intSlots τ).card = 2 * Fintype.card V := by
  have h1 : (intSlots τ).card =
      (univ.filter (fun v : V => (τ v).1.isSome)).card +
      (univ.filter (fun v : V => (τ v).2.isSome)).card := by
    have hsplit : intSlots τ =
        ((univ.filter (fun v : V => (τ v).1.isSome)).image (fun v => (v, false))) ∪
        ((univ.filter (fun v : V => (τ v).2.isSome)).image (fun v => (v, true))) := by
      ext ⟨v, b⟩
      cases b <;> simp [intSlots]
    rw [hsplit, card_union_of_disjoint]
    · rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),
          Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
    · rw [disjoint_left]
      intro x h1 h2
      rcases mem_image.1 h1 with ⟨_, _, rfl⟩
      rcases mem_image.1 h2 with ⟨_, _, h⟩
      exact Bool.noConfusion (congrArg Prod.snd h)
  have hc1 : (univ.filter (fun v : V => (τ v).1 = none)).card +
      (univ.filter (fun v : V => (τ v).1.isSome)).card = Fintype.card V := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset V))
      (p := fun v => (τ v).1 = none)
    have heq : univ.filter (fun v : V => (τ v).1.isSome) =
        univ.filter (fun v : V => ¬ (τ v).1 = none) := by
      ext v
      simp only [mem_filter, mem_univ, true_and]
      cases h1 : (τ v).1 <;> simp
    rw [heq, h, Finset.card_univ]
  have hc2 : (univ.filter (fun v : V => (τ v).2 = none)).card +
      (univ.filter (fun v : V => (τ v).2.isSome)).card = Fintype.card V := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset V))
      (p := fun v => (τ v).2 = none)
    have heq : univ.filter (fun v : V => (τ v).2.isSome) =
        univ.filter (fun v : V => ¬ (τ v).2 = none) := by
      ext v
      simp only [mem_filter, mem_univ, true_and]
      cases h2 : (τ v).2 <;> simp
    rw [heq, h, Finset.card_univ]
  unfold extCount
  rw [h1]
  omega

/-- Adding `m` edges to `k` vertices leaves at least `k - m` connected components.
Hence any connected graph on `k` vertices has at least `k - 1` edges. -/
private lemma connected_edges_ge {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (V × V)) (hconn : ∀ u v : V, Relation.ReflTransGen (fun a b => (a, b) ∈ E ∨ (b, a) ∈ E) u v) :
    Fintype.card V ≤ E.card + 1 := by
  let compOf (F : Finset (V × V)) (u : V) : Finset V :=
    univ.filter (fun v => Relation.ReflTransGen (fun a b => (a, b) ∈ F ∨ (b, a) ∈ F) u v)
  let comps (F : Finset (V × V)) : Finset (Finset V) := univ.image (compOf F)
  have hcomp_bound : ∀ F : Finset (V × V), Fintype.card V ≤ (comps F).card + F.card := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      have heq : comps ∅ = univ.image (fun u : V => ({u} : Finset V)) := by
        refine image_congr fun u _ => ?_
        ext v
        simp only [compOf, mem_filter, mem_univ, true_and, mem_singleton]
        constructor
        · intro h
          induction h with
          | refl => rfl
          | tail _ hstep _ => simp at hstep
        · rintro rfl; exact Relation.ReflTransGen.refl
      rw [heq, Finset.card_image_of_injective _ singleton_injective, Finset.card_univ,
          card_empty, add_zero]
    | @insert e F he ih =>
      rw [card_insert_of_notMem he]
      have hdrop : (comps F).card ≤ (comps (insert e F)).card + 1 := by
        let φ : Finset V → Finset V := fun C =>
          if h : C.Nonempty then compOf (insert e F) (Classical.choose h) else ∅
        have hstep_sub : ∀ a b, Relation.ReflTransGen (fun x y => (x, y) ∈ F ∨ (y, x) ∈ F) a b →
            Relation.ReflTransGen (fun x y => (x, y) ∈ insert e F ∨ (y, x) ∈ insert e F) a b := by
          intro a b h
          induction h with
          | refl => exact Relation.ReflTransGen.refl
          | tail _ hxy ih' =>
            refine Relation.ReflTransGen.tail ih' ?_
            rcases hxy with h1 | h2
            · exact Or.inl (mem_insert_of_mem h1)
            · exact Or.inr (mem_insert_of_mem h2)
        have hsymm : ∀ (G : Finset (V × V)) a b,
            Relation.ReflTransGen (fun x y => (x, y) ∈ G ∨ (y, x) ∈ G) a b →
            Relation.ReflTransGen (fun x y => (x, y) ∈ G ∨ (y, x) ∈ G) b a := by
          intro G a b h
          induction h with
          | refl => exact Relation.ReflTransGen.refl
          | tail _ hst ih' => exact Relation.ReflTransGen.head hst.symm ih'
        have hnew_reach : ∀ a b,
            Relation.ReflTransGen (fun x y => (x, y) ∈ insert e F ∨ (y, x) ∈ insert e F) a b →
            Relation.ReflTransGen (fun x y => (x, y) ∈ F ∨ (y, x) ∈ F) a b ∨
            ((Relation.ReflTransGen (fun x y => (x, y) ∈ F ∨ (y, x) ∈ F) a e.1 ∨
              Relation.ReflTransGen (fun x y => (x, y) ∈ F ∨ (y, x) ∈ F) a e.2) ∧
             (Relation.ReflTransGen (fun x y => (x, y) ∈ F ∨ (y, x) ∈ F) b e.1 ∨
              Relation.ReflTransGen (fun x y => (x, y) ∈ F ∨ (y, x) ∈ F) b e.2)) := by
          intro a b h
          induction h with
          | refl => exact Or.inl Relation.ReflTransGen.refl
          | @tail x y _ hst ih' =>
            rcases hst with h1 | h2
            · rcases mem_insert.1 h1 with hxy | hxy
              · have hx : x = e.1 := congrArg Prod.fst hxy
                have hy : y = e.2 := congrArg Prod.snd hxy
                right
                subst hx; subst hy
                refine ⟨?_, Or.inr Relation.ReflTransGen.refl⟩
                rcases ih' with hax | ⟨ha, _⟩
                · exact Or.inl hax
                · exact ha
              · rcases ih' with hax | ⟨ha, hx⟩
                · exact Or.inl (Relation.ReflTransGen.tail hax (Or.inl hxy))
                · right
                  refine ⟨ha, ?_⟩
                  rcases hx with hx1 | hx2
                  · exact Or.inl (Relation.ReflTransGen.head (Or.inr hxy) hx1)
                  · exact Or.inr (Relation.ReflTransGen.head (Or.inr hxy) hx2)
            · rcases mem_insert.1 h2 with hyx | hyx
              · have hy : y = e.1 := congrArg Prod.fst hyx
                have hx : x = e.2 := congrArg Prod.snd hyx
                right
                subst hx; subst hy
                refine ⟨?_, Or.inl Relation.ReflTransGen.refl⟩
                rcases ih' with hax | ⟨ha, _⟩
                · exact Or.inr hax
                · exact ha
              · rcases ih' with hax | ⟨ha, hx⟩
                · exact Or.inl (Relation.ReflTransGen.tail hax (Or.inr hyx))
                · right
                  refine ⟨ha, ?_⟩
                  rcases hx with hx1 | hx2
                  · exact Or.inl (Relation.ReflTransGen.head (Or.inl hyx) hx1)
                  · exact Or.inr (Relation.ReflTransGen.head (Or.inl hyx) hx2)
        have hcomp_eq : ∀ u v : V,
            compOf (insert e F) u = compOf (insert e F) v →
            compOf F u = compOf F v ∨
            (compOf F u = compOf F e.1 ∧ compOf F v = compOf F e.2) ∨
            (compOf F u = compOf F e.2 ∧ compOf F v = compOf F e.1) := by
          intro u v heq
          have hv : v ∈ compOf (insert e F) u := by
            rw [heq]; exact mem_filter.2 ⟨mem_univ _, Relation.ReflTransGen.refl⟩
          have hreach := (mem_filter.1 hv).2
          have hclass : ∀ x y, Relation.ReflTransGen (fun a b => (a, b) ∈ F ∨ (b, a) ∈ F) x y →
              compOf F x = compOf F y := by
            intro x y hxy
            ext z
            simp only [compOf, mem_filter, mem_univ, true_and]
            exact ⟨fun h => Relation.ReflTransGen.trans (hsymm F _ _ hxy) h,
                   fun h => Relation.ReflTransGen.trans hxy h⟩
          rcases hnew_reach u v hreach with huv | ⟨hu, hv⟩
          · exact Or.inl (hclass u v huv)
          · rcases hu with hu1 | hu2 <;> rcases hv with hv1 | hv2
            · exact Or.inl ((hclass u e.1 hu1).trans (hclass v e.1 hv1).symm)
            · exact Or.inr (Or.inl ⟨hclass u e.1 hu1, hclass v e.2 hv2⟩)
            · exact Or.inr (Or.inr ⟨hclass u e.2 hu2, hclass v e.1 hv1⟩)
            · exact Or.inl ((hclass u e.2 hu2).trans (hclass v e.2 hv2).symm)
        have hcard_erase : ((comps F).erase (compOf F e.2)).card ≤ (comps (insert e F)).card := by
          refine card_le_card_of_injOn φ ?_ ?_
          · intro C hC
            have hCF : C ∈ comps F := (mem_erase.1 hC).2
            rcases mem_image.1 hCF with ⟨u, _, rfl⟩
            have hneC : (compOf F u).Nonempty :=
              ⟨u, mem_filter.2 ⟨mem_univ _, Relation.ReflTransGen.refl⟩⟩
            simp only [φ, hneC, ↓reduceDIte]
            exact mem_image_of_mem _ (mem_univ _)
          · intro C₁ hC₁ C₂ hC₂ heqφ
            have hne₁ : C₁ ≠ compOf F e.2 := (mem_erase.1 hC₁).1
            have hne₂ : C₂ ≠ compOf F e.2 := (mem_erase.1 hC₂).1
            rcases mem_image.1 (mem_erase.1 hC₁).2 with ⟨u₁, _, rfl⟩
            rcases mem_image.1 (mem_erase.1 hC₂).2 with ⟨u₂, _, rfl⟩
            have hne1 : (compOf F u₁).Nonempty :=
              ⟨u₁, mem_filter.2 ⟨mem_univ _, Relation.ReflTransGen.refl⟩⟩
            have hne2 : (compOf F u₂).Nonempty :=
              ⟨u₂, mem_filter.2 ⟨mem_univ _, Relation.ReflTransGen.refl⟩⟩
            simp only [φ, hne1, hne2, ↓reduceDIte] at heqφ
            set v₁ := Classical.choose hne1
            set v₂ := Classical.choose hne2
            have hv₁ : compOf F v₁ = compOf F u₁ := by
              have hr := (mem_filter.1 (Classical.choose_spec hne1)).2
              ext z; simp only [compOf, mem_filter, mem_univ, true_and]
              exact ⟨fun h => Relation.ReflTransGen.trans hr h,
                     fun h => Relation.ReflTransGen.trans (hsymm F _ _ hr) h⟩
            have hv₂ : compOf F v₂ = compOf F u₂ := by
              have hr := (mem_filter.1 (Classical.choose_spec hne2)).2
              ext z; simp only [compOf, mem_filter, mem_univ, true_and]
              exact ⟨fun h => Relation.ReflTransGen.trans hr h,
                     fun h => Relation.ReflTransGen.trans (hsymm F _ _ hr) h⟩
            rcases hcomp_eq v₁ v₂ heqφ with h | ⟨_, h2⟩ | ⟨h1, _⟩
            · rw [← hv₁, ← hv₂, h]
            · exact absurd (hv₂.symm.trans h2) hne₂
            · exact absurd (hv₁.symm.trans h1) hne₁
        have hmem2 : compOf F e.2 ∈ comps F := mem_image_of_mem _ (mem_univ _)
        have hce := card_erase_add_one hmem2
        omega
      omega
  have h1 : (comps E).card ≤ 1 := by
    by_cases hV : Nonempty V
    · obtain ⟨u₀⟩ := hV
      have hsub : comps E ⊆ {compOf E u₀} := by
        intro C hC
        rcases mem_image.1 hC with ⟨u, _, rfl⟩
        rw [mem_singleton]
        ext v
        simp only [compOf, mem_filter, mem_univ, true_and]
        exact ⟨fun _ => hconn u₀ v, fun _ => hconn u v⟩
      exact le_trans (card_le_card hsub) (by simp)
    · rw [not_nonempty_iff] at hV
      have : comps E = ∅ := by simp [comps]
      rw [this]; simp
  have hb := hcomp_bound E
  omega

private lemma extCount_le_succ {k : ℕ} (τ : Template (Fin k))
    (hτ : τ ∈ ConnTemplates (Fin k)) : extCount τ ≤ k + 1 := by
  let E : Finset (Fin k × Fin k) :=
    (intSlots τ).image (fun x => (x.1, (if x.2 then (τ x.1).2 else (τ x.1).1).getD x.1))
  have hEcard : E.card ≤ (intSlots τ).card := card_image_le
  have hconnE : ∀ u v : Fin k,
      Relation.ReflTransGen (fun a b => (a, b) ∈ E ∨ (b, a) ∈ E) u v := by
    intro u v
    have htc := mem_connTemplates.1 hτ u v
    induction htc with
    | refl => exact Relation.ReflTransGen.refl
    | @tail a b _ hab ih =>
      refine Relation.ReflTransGen.tail ih ?_
      rcases hab with h1 | h2 | h3 | h4
      · left
        refine mem_image.2 ⟨(a, false), mem_filter.2 ⟨mem_univ _, by simp [h1]⟩, ?_⟩
        simp [h1]
      · left
        refine mem_image.2 ⟨(a, true), mem_filter.2 ⟨mem_univ _, by simp [h2]⟩, ?_⟩
        simp [h2]
      · right
        refine mem_image.2 ⟨(b, false), mem_filter.2 ⟨mem_univ _, by simp [h3]⟩, ?_⟩
        simp [h3]
      · right
        refine mem_image.2 ⟨(b, true), mem_filter.2 ⟨mem_univ _, by simp [h4]⟩, ?_⟩
        simp [h4]
  have hge := connected_edges_ge E hconnE
  rw [Fintype.card_fin] at hge
  have hsum := extCount_add_intSlots τ
  rw [Fintype.card_fin] at hsum
  omega

private def sumToOpt {α β : Type*} : α ⊕ β → Option β
  | Sum.inl _ => none
  | Sum.inr b => some b

private def sumGetInl {α β : Type*} : (x : α ⊕ β) → (∀ b, x ≠ Sum.inr b) → α
  | Sum.inl a, _ => a
  | Sum.inr b, h => absurd rfl (h b)

private lemma sumGetInl_eq_of_eq {α β : Type*} {x : α ⊕ β} {a : α} (h : x = Sum.inl a)
    (hx : ∀ b, x ≠ Sum.inr b) : sumGetInl x hx = a := by
  subst h; rfl

private def optFill {α β : Type*} {p : α → Prop} (g : {a // p a} → β) (a : α) :
    (o : Option α) → (o = none → p a) → β ⊕ α
  | none, h => Sum.inl (g ⟨a, h rfl⟩)
  | some w, _ => Sum.inr w

private lemma sumToOpt_optFill {α β : Type*} {p : α → Prop} (g : {a // p a} → β) (a : α)
    (o : Option α) (h : o = none → p a) : sumToOpt (optFill g a o h) = o := by
  cases o <;> rfl

private lemma optFill_eq_inl {α β : Type*} {p : α → Prop} (g : {a // p a} → β) (a : α)
    {o : Option α} (ho : o = none) (h : o = none → p a) :
    optFill g a o h = Sum.inl (g ⟨a, h ho⟩) := by
  subst ho; rfl

private def toTemplate {V : Type*} {N : ℕ} (f : Cfg V N) : Template V :=
  fun v => (sumToOpt (f v).1, sumToOpt (f v).2)

private lemma connCount_eq_sum_templates (N k : ℕ) :
    connCount N k = ∑ τ ∈ ConnTemplates (Fin k), N ^ extCount τ := by
  unfold connCount
  have hadj_iff : ∀ (f : Cfg (Fin k) N) u v, adj f u v ↔ tAdj (toTemplate f) u v := by
    intro f u v
    simp only [adj, tAdj, toTemplate]
    have hs : ∀ (x : Fin N ⊕ Fin k) (w : Fin k), x = Sum.inr w ↔ sumToOpt x = some w := by
      intro x w; cases x <;> simp [sumToOpt]
    simp only [hs]
  have hconn_iff : ∀ (f : Cfg (Fin k) N),
      f ∈ ConnCfg (Fin k) N ↔ toTemplate f ∈ ConnTemplates (Fin k) := by
    intro f
    rw [mem_connCfg, mem_connTemplates]
    have hEq : adj f = tAdj (toTemplate f) := funext fun u => funext fun v => propext (hadj_iff f u v)
    simp only [conn, tConn, hEq]
  have hpart : (ConnCfg (Fin k) N).card =
      ∑ τ ∈ ConnTemplates (Fin k),
        ((ConnCfg (Fin k) N).filter (fun f => toTemplate f = τ)).card := by
    rw [← card_biUnion]
    · congr 1
      ext f
      simp only [mem_biUnion, mem_filter]
      constructor
      · intro hf; exact ⟨toTemplate f, (hconn_iff f).1 hf, hf, rfl⟩
      · rintro ⟨_, _, hf, _⟩; exact hf
    · intro τ₁ _ τ₂ _ hne
      change Disjoint _ _
      rw [disjoint_left]
      intro f h1 h2
      exact hne ((mem_filter.1 h1).2.symm.trans (mem_filter.1 h2).2)
  rw [hpart]
  refine sum_congr rfl fun τ hτ => ?_
  let S₁ := univ.filter (fun v : Fin k => (τ v).1 = none)
  let S₂ := univ.filter (fun v : Fin k => (τ v).2 = none)
  have hpow : N ^ extCount τ = Fintype.card ((S₁ → Fin N) × (S₂ → Fin N)) := by
    simp only [extCount, Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, pow_add]
    dsimp only [S₁, S₂]
  rw [hpow, ← Finset.card_univ]
  refine card_bij
    (fun f hf =>
      (fun v : S₁ => sumGetInl (f v.1).1 (fun w hw => by
          have hte := congrArg Prod.fst (congrFun (mem_filter.1 hf).2 v.1)
          have hv1 : (τ v.1).1 = none := (mem_filter.1 v.2).2
          simp [toTemplate, sumToOpt, hw, hv1] at hte),
       fun v : S₂ => sumGetInl (f v.1).2 (fun w hw => by
          have hte := congrArg Prod.snd (congrFun (mem_filter.1 hf).2 v.1)
          have hv2 : (τ v.1).2 = none := (mem_filter.1 v.2).2
          simp [toTemplate, sumToOpt, hw, hv2] at hte)))
    (fun _ _ => mem_univ _) ?_ ?_
  · intro f₁ hf₁ f₂ hf₂ heq
    have ht1 := (mem_filter.1 hf₁).2
    have ht2 := (mem_filter.1 hf₂).2
    funext v
    have hv1 : sumToOpt (f₁ v).1 = (τ v).1 := congrArg Prod.fst (congrFun ht1 v)
    have hv1' : sumToOpt (f₂ v).1 = (τ v).1 := congrArg Prod.fst (congrFun ht2 v)
    have hv2 : sumToOpt (f₁ v).2 = (τ v).2 := congrArg Prod.snd (congrFun ht1 v)
    have hv2' : sumToOpt (f₂ v).2 = (τ v).2 := congrArg Prod.snd (congrFun ht2 v)
    apply Prod.ext
    · cases h1 : (f₁ v).1 with
      | inl r₁ =>
        cases h1' : (f₂ v).1 with
        | inl r₂ =>
          have hnone : (τ v).1 = none := by rw [← hv1, h1]; rfl
          have hmem : v ∈ S₁ := mem_filter.2 ⟨mem_univ _, hnone⟩
          have h' := congrFun (congrArg Prod.fst heq) ⟨v, hmem⟩
          dsimp only at h'
          rw [sumGetInl_eq_of_eq h1, sumGetInl_eq_of_eq h1'] at h'
          rw [h']
        | inr w₂ =>
          simp only [h1, h1', sumToOpt] at hv1 hv1'
          have hcontra := hv1.trans hv1'.symm
          cases hcontra
      | inr w₁ =>
        cases h1' : (f₂ v).1 with
        | inl r₂ =>
          simp only [h1, h1', sumToOpt] at hv1 hv1'
          have hcontra := hv1.trans hv1'.symm
          cases hcontra
        | inr w₂ =>
          simp only [h1, h1', sumToOpt] at hv1 hv1'
          have hsome : some w₁ = some w₂ := hv1.trans hv1'.symm
          rw [Option.some.inj hsome]
    · cases h2 : (f₁ v).2 with
      | inl r₁ =>
        cases h2' : (f₂ v).2 with
        | inl r₂ =>
          have hnone : (τ v).2 = none := by rw [← hv2, h2]; rfl
          have hmem : v ∈ S₂ := mem_filter.2 ⟨mem_univ _, hnone⟩
          have h' := congrFun (congrArg Prod.snd heq) ⟨v, hmem⟩
          dsimp only at h'
          rw [sumGetInl_eq_of_eq h2, sumGetInl_eq_of_eq h2'] at h'
          rw [h']
        | inr w₂ =>
          simp only [h2, h2', sumToOpt] at hv2 hv2'
          have hcontra := hv2.trans hv2'.symm
          cases hcontra
      | inr w₁ =>
        cases h2' : (f₂ v).2 with
        | inl r₂ =>
          simp only [h2, h2', sumToOpt] at hv2 hv2'
          have hcontra := hv2.trans hv2'.symm
          cases hcontra
        | inr w₂ =>
          simp only [h2, h2', sumToOpt] at hv2 hv2'
          have hsome : some w₁ = some w₂ := hv2.trans hv2'.symm
          rw [Option.some.inj hsome]
  · rintro ⟨g₁, g₂⟩ _
    let f : Cfg (Fin k) N := fun v =>
      (optFill g₁ v (τ v).1 (fun h => mem_filter.2 ⟨mem_univ _, h⟩),
       optFill g₂ v (τ v).2 (fun h => mem_filter.2 ⟨mem_univ _, h⟩))
    have htf : toTemplate f = τ := by
      funext v
      exact Prod.ext (sumToOpt_optFill _ _ _ _) (sumToOpt_optFill _ _ _ _)
    refine ⟨f, mem_filter.2 ⟨(hconn_iff f).2 (htf ▸ hτ), htf⟩, ?_⟩
    apply Prod.ext
    · funext ⟨v, hv⟩
      exact sumGetInl_eq_of_eq (optFill_eq_inl g₁ v (mem_filter.1 hv).2 _) _
    · funext ⟨v, hv⟩
      exact sumGetInl_eq_of_eq (optFill_eq_inl g₂ v (mem_filter.1 hv).2 _) _

private noncomputable def treeCount (k : ℕ) : ℕ :=
  ((ConnTemplates (Fin k)).filter (fun τ => extCount τ = k + 1)).card

private lemma tendsto_connCount_div (k : ℕ) :
    Filter.Tendsto (fun N : ℕ => (connCount N k : ℝ) / (N : ℝ) ^ (k + 1))
      Filter.atTop (nhds (treeCount k : ℝ)) := by
  have hrewrite : ∀ N : ℕ, 1 ≤ N →
      (connCount N k : ℝ) / (N : ℝ) ^ (k + 1) =
      ∑ τ ∈ ConnTemplates (Fin k),
        if extCount τ = k + 1 then (1 : ℝ) else ((N : ℝ) ^ (k + 1 - extCount τ))⁻¹ := by
    intro N hN
    have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    rw [connCount_eq_sum_templates, Nat.cast_sum, sum_div]
    refine sum_congr rfl fun τ hτ => ?_
    have hle := extCount_le_succ τ hτ
    push_cast
    split_ifs with heq
    · rw [heq, div_self (pow_ne_zero _ hN0)]
    · have hadd : extCount τ + (k + 1 - extCount τ) = k + 1 := by omega
      conv_lhs => rw [← hadd, pow_add]
      field_simp [pow_ne_zero _ hN0]
  have hlim : Filter.Tendsto
      (fun N : ℕ => ∑ τ ∈ ConnTemplates (Fin k),
        if extCount τ = k + 1 then (1 : ℝ) else ((N : ℝ) ^ (k + 1 - extCount τ))⁻¹)
      Filter.atTop
      (nhds (∑ τ ∈ ConnTemplates (Fin k), if extCount τ = k + 1 then (1 : ℝ) else 0)) := by
    refine tendsto_finsetSum _ fun τ hτ => ?_
    split_ifs with heq
    · exact tendsto_const_nhds
    · have hle := extCount_le_succ τ hτ
      have hpos : 1 ≤ k + 1 - extCount τ := by omega
      have hpow : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (k + 1 - extCount τ))
          Filter.atTop Filter.atTop :=
        (Filter.tendsto_pow_atTop (by omega)).comp tendsto_natCast_atTop_atTop
      exact tendsto_inv_atTop_zero.comp hpow
  have hsum_eq : (∑ τ ∈ ConnTemplates (Fin k), if extCount τ = k + 1 then (1 : ℝ) else 0) =
      (treeCount k : ℝ) := by
    simp [treeCount]
  rw [hsum_eq] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  exact (hrewrite N hN).symm

private lemma A_eq_sum_partitions {G : ℕ → PowerSeries ℝ}
    (hG : ∀ N : ℕ, 1 ≤ N → constantCoeff (G N) = 1 ∧ G N ^ N = F N)
    {A : ℕ → ℤ}
    (hA : ∀ n : ℕ, Filter.Tendsto (fun N : ℕ => (n.factorial : ℝ) * coeff n (G N))
      Filter.atTop (nhds (A n : ℝ))) (n : ℕ) :
    A n = ((∑ P ∈ SetPartitions (univ : Finset (Fin n)), ∏ S ∈ P, treeCount S.card : ℕ) : ℤ) := by
  have hlim_exp : Filter.Tendsto
      (fun N : ℕ => expSeq (fun k => (connCount N k : ℝ) / (N : ℝ) ^ (k + 1)) n)
      Filter.atTop (nhds (expSeq (fun k => (treeCount k : ℝ)) n)) := by
    unfold expSeq
    refine tendsto_finsetSum _ fun P _ => tendsto_finsetProd _ fun S _ => ?_
    exact tendsto_connCount_div S.card
  have hlim_G : Filter.Tendsto (fun N : ℕ => (n.factorial : ℝ) * coeff n (G N))
      Filter.atTop (nhds (expSeq (fun k => (treeCount k : ℝ)) n)) := by
    refine hlim_exp.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    rw [G_eq_expPS hG N hN, expPS, PowerSeries.coeff_mk]
    have hnf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    field_simp [hnf]
  have hEqR : (A n : ℝ) = expSeq (fun k => (treeCount k : ℝ)) n :=
    tendsto_nhds_unique (hA n) hlim_G
  have hEqR' : (A n : ℝ) =
      (((∑ P ∈ SetPartitions (univ : Finset (Fin n)), ∏ S ∈ P, treeCount S.card : ℕ) : ℤ) : ℝ) := by
    rw [hEqR, expSeq]
    push_cast
    rfl
  exact Int.cast_injective hEqR'

/-! ### Prime-order permutation fixed-point lemma and modular congruences -/

private lemma sum_zmod_eq_sum_fixed {α : Type*} [DecidableEq α] {p : ℕ} [Fact p.Prime]
    (s : Finset α) (φ : α → α) (hmap : ∀ x ∈ s, φ x ∈ s) (hpow : ∀ x ∈ s, φ^[p] x = x)
    (w : α → ZMod p) (hw : ∀ x ∈ s, w (φ x) = w x) :
    ∑ x ∈ s, w x = ∑ x ∈ s.filter (fun x => φ x = x), w x := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hiter_mem : ∀ k, ∀ x ∈ s, φ^[k] x ∈ s := by
    intro k
    induction k with
    | zero => intro x hx; exact hx
    | succ k ih => intro x hx; rw [iterate_succ_apply']; exact hmap _ (ih x hx)
  have hiter_w : ∀ k, ∀ x ∈ s, w (φ^[k] x) = w x := by
    intro k
    induction k with
    | zero => intro x _; rfl
    | succ k ih => intro x hx; rw [iterate_succ_apply', hw _ (hiter_mem k x hx), ih x hx]
  let nonfix := s.filter (fun x => φ x ≠ x)
  have hsplit : ∑ x ∈ s, w x =
      (∑ x ∈ s.filter (fun x => φ x = x), w x) + ∑ x ∈ nonfix, w x := by
    rw [← sum_filter_add_sum_filter_not s (fun x => φ x = x)]
  rw [hsplit]
  suffices hzero : ∑ x ∈ nonfix, w x = 0 by rw [hzero, add_zero]
  let orb (x : α) : Finset α := (range p).image (fun k => φ^[k] x)
  have horb_mem : ∀ x ∈ nonfix, ∀ y ∈ orb x, y ∈ nonfix := by
    intro x hx y hy
    rcases mem_image.1 hy with ⟨k, _, rfl⟩
    have hxs : x ∈ s := (mem_filter.1 hx).1
    have hxne : φ x ≠ x := (mem_filter.1 hx).2
    refine mem_filter.2 ⟨hiter_mem k x hxs, fun hfix => hxne ?_⟩
    have h1 : φ^[p - k % p] (φ (φ^[k] x)) = φ^[p - k % p] (φ^[k] x) := congrArg (φ^[p - k % p]) hfix
    have hiter_mod : ∀ m, ∀ z ∈ s, φ^[m] z = φ^[m % p] z := by
      intro m
      induction m using Nat.strong_induction_on with
      | h m ih =>
        intro z hz
        by_cases hm : m < p
        · rw [Nat.mod_eq_of_lt hm]
        · have hsub : m - p < m := by omega
          have hrew : m = (m - p) + p := by omega
          have hmod : (m - p) % p = m % p := by
            have := Nat.add_mod_right (m - p) p
            rw [← hrew] at this
            exact this.symm
          conv_lhs => rw [hrew, iterate_add_apply, hpow z hz]
          rw [ih (m - p) hsub z hz, hmod]
    have hadd1 : φ^[p - k % p] (φ (φ^[k] x)) = φ (φ^[p - k % p + k] x) := by
      rw [← iterate_succ_apply, iterate_succ_apply',
          ← iterate_add_apply]
    have hadd2 : φ^[p - k % p] (φ^[k] x) = φ^[p - k % p + k] x := by
      rw [← iterate_add_apply]
    have hmod0 : (p - k % p + k) % p = 0 := by
      have hk : k % p < p := Nat.mod_lt k hp_pos
      have hdiv := Nat.div_add_mod k p
      have hmul : p * (k / p + 1) = p * (k / p) + p := by ring
      have : p - k % p + k = p * (k / p + 1) := by omega
      rw [this, Nat.mul_mod_right]
    rw [hadd1, hadd2, hiter_mod _ x hxs, hmod0] at h1
    simpa using h1
  have horb_card : ∀ x ∈ nonfix, (orb x).card = p := by
    intro x hx
    have hxs : x ∈ s := (mem_filter.1 hx).1
    have hxne : φ x ≠ x := (mem_filter.1 hx).2
    have hiter_mod : ∀ m, φ^[m] x = φ^[m % p] x := by
      intro m
      induction m using Nat.strong_induction_on with
      | h m ih =>
        by_cases hm : m < p
        · rw [Nat.mod_eq_of_lt hm]
        · have hsub : m - p < m := by omega
          have hrew : m = (m - p) + p := by omega
          have hmod : (m - p) % p = m % p := by
            have := Nat.add_mod_right (m - p) p
            rw [← hrew] at this
            exact this.symm
          conv_lhs => rw [hrew, iterate_add_apply, hpow x hxs]
          rw [ih (m - p) hsub, hmod]
    have hinj : Set.InjOn (fun k => φ^[k] x) (range p : Set ℕ) := by
      suffices hlt_ne : ∀ a b : ℕ, a < b → b < p → φ^[a] x ≠ φ^[b] x by
        intro a ha b hb heq
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · exact hlt_ne a b hlt (mem_range.1 hb) heq
        · exact hlt_ne b a hlt (mem_range.1 ha) heq.symm
      intro a b hlt hbp heq
      set d := b - a
      have hd0 : 0 < d := by omega
      have hdp : d < p := by omega
      have hfix_d : φ^[d] x = x := by
        have h1 : φ^[p - a] (φ^[b] x) = φ^[p - a] (φ^[a] x) := congrArg (φ^[p - a]) heq.symm
        rw [← iterate_add_apply, ← iterate_add_apply] at h1
        have hpa : p - a + a = p := by omega
        have hpb : p - a + b = p + d := by omega
        rw [hpa, hpb, hpow x hxs, hiter_mod (p + d), Nat.add_mod_left, Nat.mod_eq_of_lt hdp] at h1
        exact h1
      have hfix_mul : ∀ t : ℕ, φ^[t * d] x = x := by
        intro t
        induction t with
        | zero => simp
        | succ t iht =>
          rw [Nat.succ_mul, iterate_add_apply, hfix_d, iht]
      have hinv : ∃ t : ℕ, (t * d) % p = 1 := by
        let dZ : ZMod p := (d : ZMod p)
        have hdZ : dZ ≠ 0 := by
          intro h0
          rw [ZMod.natCast_eq_zero_iff] at h0
          exact Nat.not_dvd_of_pos_of_lt hd0 hdp h0
        refine ⟨(dZ⁻¹).val, ?_⟩
        have hmul : (((dZ⁻¹).val * d : ℕ) : ZMod p) = 1 := by
          push_cast
          rw [ZMod.natCast_zmod_val, inv_mul_cancel₀ hdZ]
        have hval := congrArg ZMod.val hmul
        rw [ZMod.val_natCast, ZMod.val_one] at hval
        exact hval
      rcases hinv with ⟨t, ht⟩
      have h1 := hfix_mul t
      rw [hiter_mod (t * d), ht] at h1
      exact hxne (by simpa using h1)
    rw [card_image_of_injOn hinj, card_range]
  have horb_eq_or_disj : ∀ x ∈ nonfix, ∀ y ∈ nonfix, orb x = orb y ∨ Disjoint (orb x) (orb y) := by
    intro x hx y hy
    by_cases hdisj : Disjoint (orb x) (orb y)
    · exact Or.inr hdisj
    · left
      rw [not_disjoint_iff] at hdisj
      rcases hdisj with ⟨z, hzx, hzy⟩
      rcases mem_image.1 hzx with ⟨a, _, rfl⟩
      rcases mem_image.1 hzy with ⟨b, _, hba⟩
      have hxs : x ∈ s := (mem_filter.1 hx).1
      have hys : y ∈ s := (mem_filter.1 hy).1
      have hiter_mod : ∀ (u : α), u ∈ s → ∀ m, φ^[m] u = φ^[m % p] u := by
        intro u hu m
        induction m using Nat.strong_induction_on with
        | h m ih =>
          by_cases hm : m < p
          · rw [Nat.mod_eq_of_lt hm]
          · have hsub : m - p < m := by omega
            have hrew : m = (m - p) + p := by omega
            have hmod : (m - p) % p = m % p := by
              have := Nat.add_mod_right (m - p) p
              rw [← hrew] at this
              exact this.symm
            conv_lhs => rw [hrew, iterate_add_apply, hpow u hu]
            rw [ih (m - p) hsub, hmod]
      have hsub : ∀ u v, u ∈ s → v ∈ s → ∀ c d, φ^[c] u = φ^[d] v → orb u ⊆ orb v := by
        intro u v hu hv c d hcd w hw
        rcases mem_image.1 hw with ⟨k, _, rfl⟩
        have hstep : φ^[k + (p - c % p) + c] u = φ^[k + (p - c % p) + d] v := by
          rw [iterate_add_apply, hcd, ← iterate_add_apply]
        have hmod : (k + (p - c % p) + c) % p = k % p := by
          have hc : c % p < p := Nat.mod_lt c hp_pos
          have hdiv := Nat.div_add_mod c p
          have hmul : p * (c / p + 1) = p * (c / p) + p := by ring
          have : k + (p - c % p) + c = k + p * (c / p + 1) := by omega
          rw [this, Nat.add_mul_mod_self_left]
        rw [hiter_mod u hu, hmod, ← hiter_mod u hu k] at hstep
        rw [hstep, hiter_mod v hv]
        exact mem_image.2 ⟨(k + (p - c % p) + d) % p,
          mem_range.2 (Nat.mod_lt _ hp_pos), rfl⟩
      exact Subset.antisymm (hsub x y hxs hys a b hba.symm) (hsub y x hys hxs b a hba)
  let orbs := nonfix.image orb
  have hunion : orbs.biUnion id = nonfix := by
    ext x
    simp only [mem_biUnion, orbs, mem_image, id_eq]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, hx⟩; exact horb_mem y hy x hx
    · intro hx; exact ⟨orb x, ⟨x, hx, rfl⟩, mem_image.2 ⟨0, mem_range.2 hp_pos, rfl⟩⟩
  rw [← hunion, sum_biUnion]
  · refine sum_eq_zero fun O hO => ?_
    rcases mem_image.1 hO with ⟨x, hx, rfl⟩
    have hconst : ∀ y ∈ orb x, w y = w x := by
      intro y hy
      rcases mem_image.1 hy with ⟨k, _, rfl⟩
      exact hiter_w k x (mem_filter.1 hx).1
    dsimp only [id_eq]
    rw [sum_congr rfl hconst, sum_const, horb_card x hx, nsmul_eq_mul,
        ZMod.natCast_self, zero_mul]
  · intro O₁ hO₁ O₂ hO₂ hne
    rcases mem_image.1 hO₁ with ⟨x, hx, rfl⟩
    rcases mem_image.1 hO₂ with ⟨y, hy, rfl⟩
    exact (horb_eq_or_disj x hx y hy).resolve_left hne

private lemma treeCount_one : treeCount 1 = 1 := by
  unfold treeCount
  have h1 : (ConnTemplates (Fin 1)).filter (fun τ => extCount τ = 1 + 1) =
      {fun _ => (none, none)} := by
    ext τ
    simp only [ConnTemplates, mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨_, hext⟩
      funext v
      have hv : v = 0 := Fin.eq_zero v
      subst hv
      unfold extCount at hext
      have h1le : (univ.filter (fun u : Fin 1 => (τ u).1 = none)).card ≤ 1 := by
        simpa using card_le_univ (univ.filter (fun u : Fin 1 => (τ u).1 = none))
      have h2le : (univ.filter (fun u : Fin 1 => (τ u).2 = none)).card ≤ 1 := by
        simpa using card_le_univ (univ.filter (fun u : Fin 1 => (τ u).2 = none))
      have hc1 : (univ.filter (fun u : Fin 1 => (τ u).1 = none)).card = 1 := by omega
      have hc2 : (univ.filter (fun u : Fin 1 => (τ u).2 = none)).card = 1 := by omega
      have hp1 : (τ 0).1 = none := by
        rcases card_pos.1 (by rw [hc1]; exact Nat.one_pos) with ⟨u, hu⟩
        rw [Fin.eq_zero u] at hu
        exact (mem_filter.1 hu).2
      have hp2 : (τ 0).2 = none := by
        rcases card_pos.1 (by rw [hc2]; exact Nat.one_pos) with ⟨u, hu⟩
        rw [Fin.eq_zero u] at hu
        exact (mem_filter.1 hu).2
      exact Prod.ext hp1 hp2
    · rintro rfl
      refine ⟨fun u v => by rw [Fin.eq_zero u, Fin.eq_zero v]; exact Relation.ReflTransGen.refl, ?_⟩
      simp [extCount]
  rw [h1]; simp

private lemma treeCount_mul_dvd {p r : ℕ} [Fact p.Prime] (hr : 1 ≤ r) :
    (treeCount (p * r) : ZMod p) = 0 := by
  have hp : p.Prime := Fact.out
  have hp_pos : 0 < p := hp.pos
  have hk_pos : 0 < p * r := Nat.mul_pos hp_pos (by omega)
  let σ : Equiv.Perm (Fin (p * r)) :=
    { toFun := fun x => ⟨(x.1 + r) % (p * r), Nat.mod_lt _ hk_pos⟩
      invFun := fun x => ⟨(x.1 + (p - 1) * r) % (p * r), Nat.mod_lt _ hk_pos⟩
      left_inv := fun x => Fin.ext (by
        dsimp only
        have h1 : ((x.1 + r) % (p * r) + (p - 1) * r) % (p * r) =
            (x.1 + r + (p - 1) * r) % (p * r) := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have h2 : x.1 + r + (p - 1) * r = x.1 + p * r := by
          have hp1 : 1 + (p - 1) = p := by omega
          have hpr : r + (p - 1) * r = p * r := by
            calc r + (p - 1) * r = (1 + (p - 1)) * r := by ring
              _ = p * r := by rw [hp1]
          omega
        rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt x.2])
      right_inv := fun x => Fin.ext (by
        dsimp only
        have h1 : ((x.1 + (p - 1) * r) % (p * r) + r) % (p * r) =
            (x.1 + (p - 1) * r + r) % (p * r) := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have h2 : x.1 + (p - 1) * r + r = x.1 + p * r := by
          have hp1 : (p - 1) + 1 = p := by omega
          have hpr : (p - 1) * r + r = p * r := by
            calc (p - 1) * r + r = ((p - 1) + 1) * r := by ring
              _ = p * r := by rw [hp1]
          omega
        rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt x.2]) }
  have hσ_val : ∀ y : Fin (p * r), (σ y).1 = (y.1 + r) % (p * r) := fun _ => rfl
  have hσ_iter : ∀ t (x : Fin (p * r)), (σ^[t] x).1 = (x.1 + t * r) % (p * r) := by
    intro t
    induction t with
    | zero => intro x; simp [Nat.mod_eq_of_lt x.2]
    | succ t ih =>
      intro x
      rw [iterate_succ_apply', hσ_val, ih x, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      congr 1; ring
  have hσ_pow : ∀ x : Fin (p * r), σ^[p] x = x := fun x => Fin.ext (by
    rw [hσ_iter, Nat.add_mod_right, Nat.mod_eq_of_lt x.2])
  have hσ_nofix : ∀ x : Fin (p * r), σ x ≠ x := by
    intro x h
    have hv : (x.1 + r) % (p * r) = x.1 := by
      have := congrArg Fin.val h
      rwa [hσ_val] at this
    have hx := x.2
    have hp2 : 2 ≤ p := hp.two_le
    have hpr : 2 * r ≤ p * r := Nat.mul_le_mul_right r hp2
    by_cases hlt : x.1 + r < p * r
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have hsub : (x.1 + r) % (p * r) = x.1 + r - p * r := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hsub] at hv
      omega
  let act (τ : Template (Fin (p * r))) : Template (Fin (p * r)) :=
    fun v => ((τ (σ.symm v)).1.map σ, (τ (σ.symm v)).2.map σ)
  have hact_iter : ∀ t (τ : Template (Fin (p * r))) (v : Fin (p * r)),
      act^[t] τ v = ((τ ((σ.symm)^[t] v)).1.map (σ^[t]), (τ ((σ.symm)^[t] v)).2.map (σ^[t])) := by
    intro t
    induction t with
    | zero => intro τ v; simp
    | succ t ih =>
      intro τ v
      rw [iterate_succ_apply']
      dsimp only [act]
      rw [ih τ (σ.symm v)]
      rw [Option.map_map, Option.map_map]
      have hEq1 : (⇑σ ∘ (⇑σ)^[t]) = (⇑σ)^[t + 1] := funext fun x => (iterate_succ_apply' σ t x).symm
      rw [hEq1, ← iterate_succ_apply σ.symm t]
  have hσinv_pow : ∀ x : Fin (p * r), (σ.symm)^[p] x = x := by
    intro x
    have h1 : ∀ t (y : Fin (p * r)), σ^[t] ((σ.symm)^[t] y) = y := by
      intro t
      induction t with
      | zero => intro y; rfl
      | succ t ih => intro y; rw [iterate_succ_apply', iterate_succ_apply, ih, σ.apply_symm_apply]
    have := h1 p x
    rwa [hσ_pow] at this
  have hact_pow : ∀ τ, act^[p] τ = τ := by
    intro τ
    funext v
    rw [hact_iter p τ v, hσinv_pow v]
    have hEq : (σ^[p] : Fin (p * r) → Fin (p * r)) = id := funext hσ_pow
    simp [hEq]
  let Tset := (ConnTemplates (Fin (p * r))).filter (fun τ => extCount τ = p * r + 1)
  have hact_mem : ∀ τ ∈ Tset, act τ ∈ Tset := by
    intro τ hτ
    rcases mem_filter.1 hτ with ⟨hconn, hext⟩
    have hadj_iff : ∀ u v, tAdj (act τ) (σ u) (σ v) ↔ tAdj τ u v := by
      intro u v
      simp only [tAdj, act, Equiv.symm_apply_apply]
      have hm : ∀ (o : Option (Fin (p * r))) (w : Fin (p * r)),
          o.map σ = some (σ w) ↔ o = some w := by
        intro o w; cases o <;> simp
      simp only [hm]
    refine mem_filter.2 ⟨mem_connTemplates.2 fun u v => ?_, ?_⟩
    · have htc := mem_connTemplates.1 hconn (σ.symm u) (σ.symm v)
      have hpush : ∀ a b, tConn τ a b → tConn (act τ) (σ a) (σ b) := by
        intro a b hab
        induction hab with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hst ih => exact Relation.ReflTransGen.tail ih ((hadj_iff _ _).2 hst)
      simpa using hpush (σ.symm u) (σ.symm v) htc
    · rw [← hext]
      unfold extCount
      congr 1
      · refine card_bij (fun v _ => σ.symm v) ?_ (fun _ _ _ _ h => σ.symm.injective h) ?_
        · intro v hv
          have h1 := (mem_filter.1 hv).2
          simp only [act, Option.map_eq_none_iff] at h1
          exact mem_filter.2 ⟨mem_univ _, h1⟩
        · intro v hv
          refine ⟨σ v, mem_filter.2 ⟨mem_univ _, ?_⟩, σ.symm_apply_apply v⟩
          simp [act, (mem_filter.1 hv).2]
      · refine card_bij (fun v _ => σ.symm v) ?_ (fun _ _ _ _ h => σ.symm.injective h) ?_
        · intro v hv
          have h1 := (mem_filter.1 hv).2
          simp only [act, Option.map_eq_none_iff] at h1
          exact mem_filter.2 ⟨mem_univ _, h1⟩
        · intro v hv
          refine ⟨σ v, mem_filter.2 ⟨mem_univ _, ?_⟩, σ.symm_apply_apply v⟩
          simp [act, (mem_filter.1 hv).2]
  have hsum := sum_zmod_eq_sum_fixed (p := p) Tset act hact_mem (fun τ _ => hact_pow τ)
    (fun _ => (1 : ZMod p)) (fun _ _ => rfl)
  have hfix_empty : Tset.filter (fun τ => act τ = τ) = ∅ := by
    rw [filter_eq_empty_iff]
    intro τ hτ hfix
    have hext : extCount τ = p * r + 1 := (mem_filter.1 hτ).2
    have hint_card : (intSlots τ).card = p * r - 1 := by
      have htot := extCount_add_intSlots τ
      rw [Fintype.card_fin] at htot
      omega
    let slotAct (x : Fin (p * r) × Bool) : Fin (p * r) × Bool := (σ x.1, x.2)
    have hslot_mem : ∀ x ∈ intSlots τ, slotAct x ∈ intSlots τ := by
      intro x hx
      have h1 := (mem_filter.1 hx).2
      have hfeq := congrFun hfix (σ x.1)
      simp only [act, Equiv.symm_apply_apply] at hfeq
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      cases hb : x.2
      · simp only [slotAct, hb, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
        rw [← congrArg Prod.fst hfeq]
        simpa using h1
      · simp only [slotAct, hb, ↓reduceIte] at h1 ⊢
        rw [← congrArg Prod.snd hfeq]
        simpa using h1
    have hslot_pow : ∀ x ∈ intSlots τ, slotAct^[p] x = x := by
      intro x _
      have hit : ∀ t (y : Fin (p * r) × Bool), slotAct^[t] y = (σ^[t] y.1, y.2) := by
        intro t
        induction t with
        | zero => intro y; rfl
        | succ t ih => intro y; rw [iterate_succ_apply', ih]; simp [slotAct, iterate_succ_apply']
      rw [hit p x, hσ_pow x.1]
    have hslot_sum := sum_zmod_eq_sum_fixed (p := p) (intSlots τ) slotAct hslot_mem hslot_pow
      (fun _ => (1 : ZMod p)) (fun _ _ => rfl)
    have hslot_nofix : (intSlots τ).filter (fun x => slotAct x = x) = ∅ := by
      rw [filter_eq_empty_iff]
      intro x _ hx
      exact hσ_nofix x.1 (congrArg Prod.fst hx)
    rw [hslot_nofix, sum_empty, sum_const, nsmul_eq_mul, mul_one, hint_card] at hslot_sum
    have hpr_sub : ((p * r - 1 : ℕ) : ZMod p) = -1 := by
      have hle : 1 ≤ p * r := hk_pos
      have h1 : (((p * r - 1 : ℕ) + 1 : ℕ) : ZMod p) = ((p * r : ℕ) : ZMod p) := by
        rw [Nat.sub_add_cancel hle]
      push_cast at h1
      rw [ZMod.natCast_self, zero_mul] at h1
      exact eq_neg_of_add_eq_zero_left h1
    rw [hpr_sub] at hslot_sum
    have h01 : (0 : ZMod p) = 1 := by
      have := congrArg Neg.neg hslot_sum
      simpa using this.symm
    exact zero_ne_one h01
  rw [hfix_empty, sum_empty, sum_const, nsmul_eq_mul, mul_one] at hsum
  exact hsum

private lemma partition_sum_zmod_eq_one {p : ℕ} [Fact p.Prime] (m : ℕ) :
    (∑ P ∈ SetPartitions (univ : Finset (Fin (p * m))),
      ∏ S ∈ P, (treeCount S.card : ZMod p)) = 1 := by
  have hp : p.Prime := Fact.out
  have hcard_eq : Fintype.card (univ : Finset (Fin (p * m))) =
      Fintype.card (univ : Finset (Fin m × ZMod p)) := by
    simp [mul_comm]
  rw [sum_setPartitions_congr (Fintype.equivOfCardEq hcard_eq) (fun k => (treeCount k : ZMod p))]
  let g (i : Fin m) : Equiv.Perm (Fin m × ZMod p) :=
    { toFun := fun x => if x.1 = i then (x.1, x.2 + 1) else x
      invFun := fun x => if x.1 = i then (x.1, x.2 - 1) else x
      left_inv := fun ⟨j, t⟩ => by dsimp only; split_ifs <;> simp
      right_inv := fun ⟨j, t⟩ => by dsimp only; split_ifs <;> simp }
  have hg_iter : ∀ (i : Fin m) (a : ℕ) (x : Fin m × ZMod p),
      (g i)^[a] x = if x.1 = i then (x.1, x.2 + (a : ZMod p)) else x := by
    intro i a
    induction a with
    | zero => intro ⟨j, t⟩; simp
    | succ a ih =>
      intro ⟨j, t⟩
      rw [iterate_succ_apply', ih]
      by_cases hj : j = i
      · simp only [hj, ↓reduceIte, g, Equiv.coe_fn_mk, Nat.cast_succ, add_assoc]
      · simp only [hj, ↓reduceIte, g, Equiv.coe_fn_mk]
  have hg_pow : ∀ (i : Fin m) (x : Fin m × ZMod p), (g i)^[p] x = x := by
    intro i ⟨j, t⟩
    rw [hg_iter]
    by_cases hj : j = i <;> simp [hj]
  let actP (i : Fin m) (P : Finset (Finset (Fin m × ZMod p))) :
      Finset (Finset (Fin m × ZMod p)) :=
    P.image (fun S => S.image (g i))
  have hactP_iter : ∀ (i : Fin m) (a : ℕ) P,
      (actP i)^[a] P = P.image (fun S => S.image ((g i)^[a])) := by
    intro i a
    induction a with
    | zero => intro P; simp
    | succ a ih =>
      intro P
      rw [iterate_succ_apply', ih]
      dsimp only [actP]
      rw [image_image]
      refine image_congr fun S _ => ?_
      dsimp only [comp_apply]
      rw [image_image]
      refine image_congr fun x _ => ?_
      rw [comp_apply, iterate_succ_apply']
  have hactP_pow : ∀ (i : Fin m) P, (actP i)^[p] P = P := by
    intro i P
    rw [hactP_iter]
    have heq : ((g i)^[p] : Fin m × ZMod p → Fin m × ZMod p) = id := funext (hg_pow i)
    simp [heq]
  have hactP_comm : ∀ (i j : Fin m) P, actP i (actP j P) = actP j (actP i P) := by
    intro i j P
    dsimp only [actP]
    rw [image_image, image_image]
    refine image_congr fun S _ => ?_
    dsimp only [comp_apply]
    rw [image_image, image_image]
    refine image_congr fun ⟨k, t⟩ _ => ?_
    simp only [comp_apply, g, Equiv.coe_fn_mk]
    by_cases h1 : k = i
    · subst h1
      by_cases h2 : k = j
      · subst h2; simp
      · simp [h2, Ne.symm h2]
    · by_cases h2 : k = j
      · subst h2; simp [h1, Ne.symm h1]
      · simp [h1, h2]
  have hactP_mem : ∀ (i : Fin m) P, P ∈ SetPartitions (univ : Finset (Fin m × ZMod p)) →
      actP i P ∈ SetPartitions (univ : Finset (Fin m × ZMod p)) := by
    intro i P hP
    rcases mem_setPartitions_iff.1 hP with ⟨hne, hdisj, hunion⟩
    rw [mem_setPartitions_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro T hT
      rcases mem_image.1 hT with ⟨S, hSP, rfl⟩
      exact (hne S hSP).image _
    · intro T₁ hT₁ T₂ hT₂ hneT
      rcases mem_image.1 hT₁ with ⟨S₁, hS₁, rfl⟩
      rcases mem_image.1 hT₂ with ⟨S₂, hS₂, rfl⟩
      exact disjoint_image_of_inj (g i).injective
        (hdisj S₁ hS₁ S₂ hS₂ (fun h => hneT (by rw [h])))
    · ext x
      simp only [mem_biUnion, actP, mem_image, id_eq, mem_univ, iff_true]
      have hx : (g i).symm x ∈ P.biUnion id := by rw [hunion]; exact mem_univ _
      rcases mem_biUnion.1 hx with ⟨S, hSP, hxS⟩
      exact ⟨S.image (g i), ⟨S, hSP, rfl⟩,
        mem_image.2 ⟨(g i).symm x, hxS, (g i).apply_symm_apply x⟩⟩
  let wP (P : Finset (Finset (Fin m × ZMod p))) : ZMod p := ∏ S ∈ P, (treeCount S.card : ZMod p)
  have hwP : ∀ (i : Fin m) P, wP (actP i P) = wP P := by
    intro i P
    dsimp only [wP, actP]
    rw [prod_image (fun S₁ _ S₂ _ h => image_injective (g i).injective h)]
    refine prod_congr rfl fun S _ => ?_
    rw [Finset.card_image_of_injective _ (g i).injective]
  have hstep : ∀ k : ℕ, k ≤ m →
      ∑ P ∈ SetPartitions (univ : Finset (Fin m × ZMod p)), wP P =
      ∑ P ∈ (SetPartitions (univ : Finset (Fin m × ZMod p))).filter
        (fun P => ∀ i : Fin m, i.1 < k → actP i P = P), wP P := by
    intro k hk
    induction k with
    | zero =>
      congr 1
      ext P
      simp
    | succ k ih =>
      rw [ih (by omega)]
      let i₀ : Fin m := ⟨k, by omega⟩
      let s_k := (SetPartitions (univ : Finset (Fin m × ZMod p))).filter
        (fun P => ∀ i : Fin m, i.1 < k → actP i P = P)
      have hmap_k : ∀ P ∈ s_k, actP i₀ P ∈ s_k := by
        intro P hP
        rcases mem_filter.1 hP with ⟨hPP, hfix⟩
        refine mem_filter.2 ⟨hactP_mem i₀ P hPP, fun i hi => ?_⟩
        rw [hactP_comm, hfix i hi]
      have hred := sum_zmod_eq_sum_fixed (p := p) s_k (actP i₀) hmap_k
        (fun P _ => hactP_pow i₀ P) wP (fun P _ => hwP i₀ P)
      rw [hred]
      congr 1
      ext P
      simp only [s_k, mem_filter]
      constructor
      · rintro ⟨⟨hPP, hlt⟩, h0⟩
        refine ⟨hPP, fun i hi => ?_⟩
        by_cases heq : i.1 = k
        · have : i = i₀ := Fin.ext heq
          rw [this]; exact h0
        · exact hlt i (by omega)
      · rintro ⟨hPP, hlt⟩
        exact ⟨⟨hPP, fun i hi => hlt i (by omega)⟩, hlt i₀ (by dsimp only [i₀]; omega)⟩
  rw [hstep m le_rfl]
  let fixedAll := (SetPartitions (univ : Finset (Fin m × ZMod p))).filter
    (fun P => ∀ i : Fin m, i.1 < m → actP i P = P)
  let singletons : Finset (Finset (Fin m × ZMod p)) :=
    (univ : Finset (Fin m × ZMod p)).image (fun x => {x})
  have hsing_mem : singletons ∈ fixedAll := by
    refine mem_filter.2 ⟨?_, ?_⟩
    · rw [mem_setPartitions_iff]
      refine ⟨?_, ?_, ?_⟩
      · intro S hS; rcases mem_image.1 hS with ⟨x, _, rfl⟩; exact singleton_nonempty x
      · intro S hS T hT hne
        rcases mem_image.1 hS with ⟨x, _, rfl⟩
        rcases mem_image.1 hT with ⟨y, _, rfl⟩
        exact disjoint_singleton.2 (fun h => hne (by rw [h]))
      · ext ⟨a, b⟩; simp [singletons]
    · intro i _
      ext S
      simp only [actP, singletons, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        exact ⟨g i x, by simp⟩
      · rintro ⟨x, rfl⟩
        exact ⟨{(g i).symm x}, ⟨(g i).symm x, rfl⟩, by simp⟩
  have hsing_w : wP singletons = 1 := by
    dsimp only [wP]
    refine prod_eq_one fun S hS => ?_
    rcases mem_image.1 hS with ⟨x, _, rfl⟩
    simp [treeCount_one]
  have hother_zero : ∀ P ∈ fixedAll, P ≠ singletons → wP P = 0 := by
    intro P hP hne
    rcases mem_filter.1 hP with ⟨hPP, hfix⟩
    rcases mem_setPartitions_iff.1 hPP with ⟨hneP, hdisjP, hunionP⟩
    have hex_big : ∃ S ∈ P, 2 ≤ S.card := by
      by_contra hall
      push Not at hall
      apply hne
      ext S
      constructor
      · intro hSP
        have h1 := card_pos.2 (hneP S hSP)
        have h2 := hall S hSP
        rcases card_eq_one.1 (by omega : S.card = 1) with ⟨x, rfl⟩
        exact mem_image_of_mem _ (mem_univ x)
      · intro hS
        rcases mem_image.1 hS with ⟨x, _, rfl⟩
        have hx : x ∈ P.biUnion id := by rw [hunionP]; exact mem_univ x
        rcases mem_biUnion.1 hx with ⟨T, hTP, hxT⟩
        have h1 := card_pos.2 (hneP T hTP)
        have h2 := hall T hTP
        rcases card_eq_one.1 (by omega : T.card = 1) with ⟨y, rfl⟩
        have hxy : x = y := mem_singleton.1 hxT
        rwa [hxy]
    rcases hex_big with ⟨S, hSP, hScard⟩
    have hfull_fiber : ∀ j : Fin m, (∃ t : ZMod p, (j, t) ∈ S) → ∀ t' : ZMod p, (j, t') ∈ S := by
      intro j ⟨t, hjt⟩ t'
      have hne_other : ∃ y ∈ S, y ≠ (j, t) := by
        rcases one_lt_card.1 (by omega : 1 < S.card) with ⟨a, ha, b, hb, hab⟩
        by_cases ha' : a = (j, t)
        · exact ⟨b, hb, fun hb' => hab (ha'.trans hb'.symm)⟩
        · exact ⟨a, ha, ha'⟩
      rcases hne_other with ⟨⟨j₂, t₂⟩, hyS, hyne⟩
      have hfix_j : actP j P = P := hfix j j.2
      have hS_step : ∀ a : ℕ, (S.image ((g j)^[a])) ∈ P := by
        intro a
        have hia : (actP j)^[a] P = P := by
          induction a with
          | zero => rfl
          | succ a iha => rw [iterate_succ_apply', iha, hfix_j]
        rw [← hia, hactP_iter]
        exact mem_image_of_mem _ hSP
      have hS_inv_a : ∀ a : ℕ, S.image ((g j)^[a]) = S → ∀ b : ℕ, S.image ((g j)^[b * a]) = S := by
        intro a ha b
        induction b with
        | zero => simp
        | succ b ihb =>
          rw [Nat.succ_mul, iterate_add, image_comp, ha, ihb]
      by_cases hj2 : j₂ = j
      · rw [hj2] at hyS hyne
        have hdt : t₂ - t ≠ 0 := fun h => hyne (Prod.ext rfl (sub_eq_zero.1 h))
        let d : ℕ := (t₂ - t).val
        have hd_cast : (d : ZMod p) = t₂ - t := ZMod.natCast_zmod_val _
        have hmem_img : (j, t₂) ∈ S.image ((g j)^[d]) := by
          refine mem_image.2 ⟨(j, t), hjt, ?_⟩
          rw [hg_iter, if_pos rfl, hd_cast, add_sub_cancel]
        have hS_d : S.image ((g j)^[d]) = S := by
          by_contra hne'
          exact disjoint_left.1 (hdisjP _ (hS_step d) S hSP hne') hmem_img hyS
        let qZ : ZMod p := (t' - t) * (t₂ - t)⁻¹
        have hqmul : ((qZ.val * d : ℕ) : ZMod p) = t' - t := by
          push_cast
          rw [ZMod.natCast_zmod_val, hd_cast]
          dsimp only [qZ]
          rw [mul_assoc, inv_mul_cancel₀ hdt, mul_one]
        have hS_q := hS_inv_a d hS_d qZ.val
        rw [← hS_q]
        refine mem_image.2 ⟨(j, t), hjt, ?_⟩
        rw [hg_iter, if_pos rfl, hqmul, add_sub_cancel]
      · have hmem_img : (j₂, t₂) ∈ S.image ((g j)^[1]) := by
          refine mem_image.2 ⟨(j₂, t₂), hyS, ?_⟩
          rw [hg_iter, if_neg hj2]
        have hS_1 : S.image ((g j)^[1]) = S := by
          by_contra hne'
          exact disjoint_left.1 (hdisjP _ (hS_step 1) S hSP hne') hmem_img hyS
        let q : ℕ := (t' - t).val
        have hS_q := hS_inv_a 1 hS_1 q
        rw [mul_one] at hS_q
        rw [← hS_q]
        refine mem_image.2 ⟨(j, t), hjt, ?_⟩
        rw [hg_iter, if_pos rfl, ZMod.natCast_zmod_val, add_sub_cancel]
    let J : Finset (Fin m) := S.image Prod.fst
    have hS_prod : S = J ×ˢ (univ : Finset (ZMod p)) := by
      ext ⟨j, t⟩
      simp only [mem_product, J, mem_image, mem_univ, and_true]
      constructor
      · intro h; exact ⟨(j, t), h, rfl⟩
      · rintro ⟨⟨j', t'⟩, h', rfl⟩; exact hfull_fiber j' ⟨t', h'⟩ t
    have hScard_eq : S.card = p * J.card := by
      rw [hS_prod, card_product, Finset.card_univ, ZMod.card, mul_comm]
    have hJpos : 1 ≤ J.card := card_pos.2 ((hneP S hSP).image Prod.fst)
    dsimp only [wP]
    refine prod_eq_zero hSP ?_
    rw [hScard_eq]
    exact treeCount_mul_dvd hJpos
  rw [← add_sum_erase _ _ hsing_mem, hsing_w]
  have hzero : ∑ P ∈ fixedAll.erase singletons, wP P = 0 :=
    sum_eq_zero fun P hP =>
      hother_zero P (mem_erase.1 hP).2 (mem_erase.1 hP).1
  rw [hzero, add_zero]

private theorem main_proof :
    ∀ G : ℕ → PowerSeries ℝ,
      (∀ N : ℕ, 1 ≤ N → constantCoeff (G N) = 1 ∧ G N ^ N = F N) →
      ∀ A : ℕ → ℤ,
        (∀ n : ℕ, Filter.Tendsto (fun N : ℕ => (n.factorial : ℝ) * coeff n (G N))
          Filter.atTop (nhds (A n : ℝ))) →
        ∀ p n : ℕ, p.Prime → A (p * n) ≡ 1 [ZMOD p] := by
  intro G hG A hA p n hp
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.intCast_eq_intCast_iff, Int.cast_one]
  rw [A_eq_sum_partitions hG hA (p * n)]
  push_cast
  exact partition_sum_zmod_eq_one n

end OEISA266481

theorem OMA.solution : type_of% @OMA.S_oeis_a266481.main :=
  OEISA266481.main_proof
