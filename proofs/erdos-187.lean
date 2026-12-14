import OMAStatements.S_erdos_187

open OMA.S_erdos_187
open Filter

namespace OMA.P_erdos_187

/-! ### Part 1: Van der Waerden / Hales-Jewett bound (Conjunct 2) -/

private lemma exists_vdw_bound (L : ℕ) :
    ∃ W : ℕ, 0 < W ∧ ∀ (c : ℤ → Bool) (M : ℕ), 0 < M →
      ∃ d : ℕ, M ≤ d ∧ d ≤ M * W ∧ HasMonoAP c d L := by
  classical
  obtain ⟨ι, hι_fin, hι⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin L) Bool
  cases isEmpty_or_nonempty ι with
  | inl hEmpty =>
    refine ⟨1, Nat.one_pos, fun c M hM => ?_⟩
    obtain ⟨l, _⟩ := hι (fun _ => false)
    exact False.elim (IsEmpty.false l.proper.choose)
  | inr hNonempty =>
    refine ⟨Fintype.card ι, Fintype.card_pos, fun c M hM => ?_⟩
    obtain ⟨l, b, hl⟩ := hι (fun v => c ((M : ℤ) * ∑ i : ι, ((v i : Fin L) : ℤ)))
    set s : Finset ι := Finset.univ.filter (fun i => l.idxFun i = none) with hs
    have hs_pos : 0 < s.card := by
      refine Finset.card_pos.mpr ⟨l.proper.choose, ?_⟩
      rw [hs, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, l.proper.choose_spec⟩
    have hs_le : s.card ≤ Fintype.card ι := Finset.card_le_univ s
    refine ⟨M * s.card, Nat.le_mul_of_pos_right M hs_pos, Nat.mul_le_mul_left M hs_le, ?_⟩
    let a0 : ℤ := ∑ i ∈ sᶜ, ((l.idxFun i).map (fun x : Fin L => (x : ℤ))).getD 0
    refine ⟨(M : ℤ) * a0, b, fun k hk => ?_⟩
    have hsum : ∑ i : ι, ((l ⟨k, hk⟩ i : Fin L) : ℤ) = a0 + (k : ℤ) * (s.card : ℤ) := by
      rw [← Finset.sum_add_sum_compl s, add_comm]
      congr 1
      · apply Finset.sum_congr rfl
        intro i hi
        rw [hs, Finset.compl_filter, Finset.mem_filter] at hi
        obtain ⟨y, hy⟩ := Option.ne_none_iff_exists.mp hi.2
        simp [← hy, Option.map_some, Option.getD]
      · have hconst : ∑ i ∈ s, ((l ⟨k, hk⟩ i : Fin L) : ℤ) = ∑ _i ∈ s, (k : ℤ) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [hs, Finset.mem_filter] at hi
          rw [l.apply_none ⟨k, hk⟩ i hi.2]
        rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have h1 := hl ⟨k, hk⟩
    dsimp only at h1
    rw [hsum] at h1
    convert h1 using 2
    push_cast
    ring

private noncomputable def vdwW (L : ℕ) : ℕ :=
  (exists_vdw_bound L).choose

private lemma vdwW_pos (L : ℕ) : 0 < vdwW L :=
  (exists_vdw_bound L).choose_spec.1

private lemma vdwW_spec (L : ℕ) (c : ℤ → Bool) (M : ℕ) (hM : 0 < M) :
    ∃ d : ℕ, M ≤ d ∧ d ≤ M * vdwW L ∧ HasMonoAP c d L :=
  (exists_vdw_bound L).choose_spec.2 c M hM

private noncomputable def vdwSeq : ℕ → ℕ
  | 0 => 1
  | k + 1 => vdwSeq k * vdwW k + 1

private lemma vdwSeq_pos : ∀ k, 0 < vdwSeq k
  | 0 => Nat.one_pos
  | _ + 1 => Nat.succ_pos _

private lemma vdwSeq_strictMono : StrictMono vdwSeq := by
  refine strictMono_nat_of_lt_succ (fun k => ?_)
  dsimp [vdwSeq]
  have h1 : vdwSeq k ≤ vdwSeq k * vdwW k := Nat.le_mul_of_pos_right _ (vdwW_pos k)
  omega

private lemma vdwSeq_tendsto : Tendsto vdwSeq atTop atTop :=
  vdwSeq_strictMono.tendsto_atTop

private noncomputable def vdwFun (d : ℕ) : ℕ :=
  sSup {k : ℕ | vdwSeq k ≤ d}

private lemma vdwFun_bddAbove (d : ℕ) : BddAbove {k : ℕ | vdwSeq k ≤ d} := by
  refine ⟨d, fun k hk => ?_⟩
  have hle : k ≤ vdwSeq k := vdwSeq_strictMono.id_le k
  exact le_trans hle hk

private lemma vdwFun_eq_on_interval (k d : ℕ) (h1 : vdwSeq k ≤ d) (h2 : d < vdwSeq (k + 1)) :
    vdwFun d = k := by
  apply le_antisymm
  · apply csSup_le ⟨k, h1⟩
    intro m hm
    change vdwSeq m ≤ d at hm
    by_contra hlt
    have hge : k + 1 ≤ m := by omega
    have hle : vdwSeq (k + 1) ≤ vdwSeq m := vdwSeq_strictMono.monotone hge
    omega
  · exact le_csSup (vdwFun_bddAbove d) h1

private lemma exists_working_tendsto : ∃ f : ℕ → ℕ, Works f ∧ Tendsto f atTop atTop := by
  refine ⟨vdwFun, ?_, ?_⟩
  · intro c
    rw [Set.infinite_iff_exists_gt]
    intro N
    obtain ⟨d, hd1, hd2, hap⟩ := vdwW_spec (N + 1) c (vdwSeq (N + 1)) (vdwSeq_pos (N + 1))
    have hd_lt : d < vdwSeq (N + 2) := by
      rw [vdwSeq]
      omega
    have hfd : vdwFun d = N + 1 := vdwFun_eq_on_interval (N + 1) d hd1 hd_lt
    have hd_gt : N < d := by
      have h1 : N + 1 ≤ vdwSeq (N + 1) := vdwSeq_strictMono.id_le (N + 1)
      omega
    refine ⟨d, ⟨by omega, ?_⟩, hd_gt⟩
    rw [hfd]
    exact hap
  · rw [tendsto_atTop_atTop]
    intro b
    refine ⟨vdwSeq b, fun d hd => ?_⟩
    exact le_csSup (vdwFun_bddAbove d) hd

/-! ### Part 2: Finite Asymmetric Lovasz Local Lemma on 2-colorings -/

private def IsMonoOn {V : Type*} (S : Finset V) (c : V → Bool) : Prop :=
  ∃ b : Bool, ∀ v ∈ S, c v = b

private instance {V : Type*} (S : Finset V) (c : V → Bool) : Decidable (IsMonoOn S c) :=
  Fintype.decidableExistsFintype

private def BadSet {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) : Finset (V → Bool) :=
  Finset.univ.filter (IsMonoOn S)

private def GoodSet {V ι : Type*} [Fintype V] [DecidableEq V] (S : ι → Finset V) (T : Finset ι) :
    Finset (V → Bool) :=
  Finset.univ.filter (fun c => ∀ j ∈ T, ¬ IsMonoOn (S j) c)

private lemma mem_badSet {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (c : V → Bool) :
    c ∈ BadSet S ↔ IsMonoOn S c := by
  simp [BadSet]

private lemma mem_goodSet {V ι : Type*} [Fintype V] [DecidableEq V]
    (S : ι → Finset V) (T : Finset ι) (c : V → Bool) :
    c ∈ GoodSet S T ↔ ∀ j ∈ T, ¬ IsMonoOn (S j) c := by
  simp [GoodSet]

private lemma card_good_inter_bad_of_disjoint {V ι : Type*} [Fintype V] [DecidableEq V]
    (S : ι → Finset V) (T : Finset ι) (i : ι)
    (hS : (S i).Nonempty)
    (hdisj : ∀ j ∈ T, Disjoint (S i) (S j)) :
    ((GoodSet S T ∩ BadSet (S i)).card : ℝ) * (2 : ℝ) ^ (S i).card =
      2 * ((GoodSet S T).card : ℝ) := by
  classical
  let e : (V → Bool) ≃ ({v : V // v ∈ S i} → Bool) × ({v : V // v ∉ S i} → Bool) :=
    { toFun := fun c => (fun v => c v.1, fun v => c v.1)
      invFun := fun fg v => if hv : v ∈ S i then fg.1 ⟨v, hv⟩ else fg.2 ⟨v, hv⟩
      left_inv := fun c => by funext v; by_cases hv : v ∈ S i <;> simp [hv]
      right_inv := fun ⟨f, g⟩ => by
        ext v
        · simp [v.2]
        · simp [v.2] }
  let P₁ : ({v : V // v ∈ S i} → Bool) → Prop := fun f => ∃ b : Bool, ∀ v, f v = b
  let P₂ : ({v : V // v ∉ S i} → Bool) → Prop := fun g =>
    ∀ j, (hj : j ∈ T) → ¬ ∃ b : Bool, ∀ v : V, (hv : v ∈ S j) →
      g ⟨v, fun hmem => Finset.disjoint_left.mp (hdisj j hj) hmem hv⟩ = b
  have he_bad : ∀ c : V → Bool, c ∈ BadSet (S i) ↔ P₁ (e c).1 := by
    intro c
    rw [mem_badSet]
    simp only [IsMonoOn, P₁, e, Equiv.coe_fn_mk, Subtype.forall]
  have he_good : ∀ c : V → Bool, c ∈ GoodSet S T ↔ P₂ (e c).2 := by
    intro c
    rw [mem_goodSet]
    simp only [IsMonoOn, P₂, e, Equiv.coe_fn_mk]
  let A₁ : Finset ({v : V // v ∈ S i} → Bool) := Finset.univ.filter P₁
  let A₂ : Finset ({v : V // v ∉ S i} → Bool) := Finset.univ.filter P₂
  have hcard_inter : (GoodSet S T ∩ BadSet (S i)).card = A₁.card * A₂.card := by
    rw [← Finset.card_product]
    refine Finset.card_bij (fun c _ => e c) ?_ ?_ ?_
    · intro c hc
      rw [Finset.mem_inter] at hc
      rw [Finset.mem_product]
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (he_bad c).mp hc.2⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_univ _, (he_good c).mp hc.1⟩⟩
    · intro c₁ _ c₂ _ h
      exact e.injective h
    · intro p hp
      rw [Finset.mem_product] at hp
      refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
      rw [Finset.mem_inter, he_good, he_bad, e.apply_symm_apply]
      exact ⟨(Finset.mem_filter.mp hp.2).2, (Finset.mem_filter.mp hp.1).2⟩
  have hcard_good : (GoodSet S T).card = Fintype.card ({v : V // v ∈ S i} → Bool) * A₂.card := by
    rw [← Finset.card_univ, ← Finset.card_product]
    refine Finset.card_bij (fun c _ => e c) ?_ ?_ ?_
    · intro c hc
      rw [Finset.mem_product]
      exact ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (he_good c).mp hc⟩⟩
    · intro c₁ _ c₂ _ h
      exact e.injective h
    · intro p hp
      rw [Finset.mem_product] at hp
      refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
      rw [he_good, e.apply_symm_apply]
      exact (Finset.mem_filter.mp hp.2).2
  have hA₁ : A₁.card = 2 := by
    have hconst : A₁ = {fun _ => false, fun _ => true} := by
      ext f
      simp only [A₁, Finset.mem_filter, Finset.mem_univ, true_and, P₁, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨b, hb⟩
        cases b
        · left; exact funext hb
        · right; exact funext hb
      · rintro (rfl | rfl)
        · exact ⟨false, fun _ => rfl⟩
        · exact ⟨true, fun _ => rfl⟩
    rw [hconst, Finset.card_pair]
    intro heq
    obtain ⟨v, hv⟩ := hS
    have := congrFun heq ⟨v, hv⟩
    simp at this
  have hU : Fintype.card ({v : V // v ∈ S i} → Bool) = 2 ^ (S i).card := by
    simp
  rw [hcard_inter, hcard_good, hA₁, hU]
  push_cast
  ring

private lemma card_good_insert {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι]
    (S : ι → Finset V) (T : Finset ι) (j : ι) :
    (GoodSet S (insert j T)).card + (GoodSet S T ∩ BadSet (S j)).card = (GoodSet S T).card := by
  have h1 : GoodSet S (insert j T) = GoodSet S T \ BadSet (S j) := by
    ext c
    rw [Finset.mem_sdiff, mem_goodSet, mem_goodSet, mem_badSet]
    simp only [Finset.mem_insert, forall_eq_or_imp, and_comm]
  rw [h1, Finset.card_sdiff_add_card_inter]

private lemma lovasz_local_lemma_aux {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι]
    (S : ι → Finset V) (x : ι → ℝ)
    (hS : ∀ i, (S i).Nonempty)
    (hx0 : ∀ i, 0 ≤ x i)
    (hx1 : ∀ i, x i < 1)
    (hLLL : ∀ i, (2 : ℝ) / (2 : ℝ) ^ (S i).card ≤
      x i * ∏ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ ¬ Disjoint (S i) (S j)), (1 - x j)) :
    ∀ n : ℕ, ∀ T : Finset ι, T.card ≤ n → ∀ i : ι, i ∉ T →
      ((GoodSet S T ∩ BadSet (S i)).card : ℝ) ≤ x i * ((GoodSet S T).card : ℝ) := by
  classical
  intro n
  induction n with
  | zero =>
    intro T hT i _
    have hTe : T = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hT)
    subst hTe
    have hpow : (0 : ℝ) < (2 : ℝ) ^ (S i).card := by positivity
    have hdisj : ∀ j ∈ (∅ : Finset ι), Disjoint (S i) (S j) := by simp
    have hmul := card_good_inter_bad_of_disjoint S ∅ i (hS i) hdisj
    have hprob : ((GoodSet S ∅ ∩ BadSet (S i)).card : ℝ) =
        ((2 : ℝ) / (2 : ℝ) ^ (S i).card) * ((GoodSet S ∅).card : ℝ) := by
      rw [div_mul_eq_mul_div, eq_div_iff (ne_of_gt hpow)]
      linarith
    rw [hprob]
    have hprod_le : ∏ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ ¬ Disjoint (S i) (S j)), (1 - x j) ≤ 1 := by
      apply Finset.prod_le_one
      · intro j _; linarith [hx1 j]
      · intro j _; linarith [hx0 j]
    have h2 : (2 : ℝ) / (2 : ℝ) ^ (S i).card ≤ x i := by
      calc (2 : ℝ) / (2 : ℝ) ^ (S i).card
          ≤ x i * ∏ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ ¬ Disjoint (S i) (S j)), (1 - x j) := hLLL i
        _ ≤ x i * 1 := mul_le_mul_of_nonneg_left hprod_le (hx0 i)
        _ = x i := mul_one _
    exact mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)
  | succ n ih =>
    intro T hT i hiT
    let Γ : Finset ι := Finset.univ.filter (fun j => j ≠ i ∧ ¬ Disjoint (S i) (S j))
    let T₁ : Finset ι := T ∩ Γ
    let T₂ : Finset ι := T \ Γ
    have hT_eq : T = T₂ ∪ T₁ := by
      ext j
      simp [T₁, T₂]
      tauto
    have hT₂_sub : T₂ ⊆ T := Finset.sdiff_subset
    have hdisj : ∀ j ∈ T₂, Disjoint (S i) (S j) := by
      intro j hj
      rw [Finset.mem_sdiff] at hj
      by_contra hnd
      apply hj.2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ j, ?_, hnd⟩
      rintro rfl
      exact hiT hj.1
    have hstep1 : ((GoodSet S T ∩ BadSet (S i)).card : ℝ) ≤
        ((GoodSet S T₂ ∩ BadSet (S i)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.inter_subset_inter_right (fun c hc => by
        rw [mem_goodSet] at hc ⊢
        exact fun j hj => hc j (hT₂_sub hj)))
    have hpow : (0 : ℝ) < (2 : ℝ) ^ (S i).card := by positivity
    have hstep2 : ((GoodSet S T₂ ∩ BadSet (S i)).card : ℝ) =
        ((2 : ℝ) / (2 : ℝ) ^ (S i).card) * ((GoodSet S T₂).card : ℝ) := by
      have hmul := card_good_inter_bad_of_disjoint S T₂ i (hS i) hdisj
      rw [div_mul_eq_mul_div, eq_div_iff (ne_of_gt hpow)]
      linarith
    have hstep3 : (∏ j ∈ T₁, (1 - x j)) * ((GoodSet S T₂).card : ℝ) ≤
        ((GoodSet S (T₂ ∪ T₁)).card : ℝ) := by
      have hsub : ∀ U : Finset ι, U ⊆ T₁ →
          (∏ j ∈ U, (1 - x j)) * ((GoodSet S T₂).card : ℝ) ≤
            ((GoodSet S (T₂ ∪ U)).card : ℝ) := by
        intro U
        induction U using Finset.induction_on with
        | empty =>
          intro _
          simp
        | @insert a U haU ihU =>
          intro hsubU
          have hsubU' : U ⊆ T₁ := Finset.Subset.trans (Finset.subset_insert a U) hsubU
          have haT₁ : a ∈ T₁ := hsubU (Finset.mem_insert_self a U)
          have haT : a ∈ T := (Finset.mem_inter.mp haT₁).1
          have haNotT₂ : a ∉ T₂ := by
            intro haT₂
            exact (Finset.mem_sdiff.mp haT₂).2 (Finset.mem_inter.mp haT₁).2
          have haNot : a ∉ T₂ ∪ U := by
            rw [Finset.mem_union]
            tauto
          have hsub_ssub : T₂ ∪ U ⊂ T := by
            rw [Finset.ssubset_iff_of_subset]
            · exact ⟨a, haT, haNot⟩
            · intro j hj
              rw [Finset.mem_union] at hj
              rcases hj with hj | hj
              · exact hT₂_sub hj
              · exact (Finset.mem_inter.mp (hsubU' hj)).1
          have hcard_lt : (T₂ ∪ U).card ≤ n := by
            have := Finset.card_lt_card hsub_ssub
            omega
          have hih := ih (T₂ ∪ U) hcard_lt a haNot
          have hins := card_good_insert S (T₂ ∪ U) a
          have hinsR : ((GoodSet S (insert a (T₂ ∪ U))).card : ℝ) =
              ((GoodSet S (T₂ ∪ U)).card : ℝ) - ((GoodSet S (T₂ ∪ U) ∩ BadSet (S a)).card : ℝ) := by
            have : ((GoodSet S (insert a (T₂ ∪ U))).card : ℝ) +
                ((GoodSet S (T₂ ∪ U) ∩ BadSet (S a)).card : ℝ) = ((GoodSet S (T₂ ∪ U)).card : ℝ) := by
              exact_mod_cast hins
            linarith
          have hge : (1 - x a) * ((GoodSet S (T₂ ∪ U)).card : ℝ) ≤
              ((GoodSet S (T₂ ∪ insert a U)).card : ℝ) := by
            rw [Finset.union_insert, hinsR]
            linarith
          rw [Finset.prod_insert haU, mul_assoc]
          calc (1 - x a) * ((∏ j ∈ U, (1 - x j)) * ((GoodSet S T₂).card : ℝ))
              ≤ (1 - x a) * ((GoodSet S (T₂ ∪ U)).card : ℝ) :=
                mul_le_mul_of_nonneg_left (ihU hsubU') (by linarith [hx1 a])
            _ ≤ ((GoodSet S (T₂ ∪ insert a U)).card : ℝ) := hge
      exact hsub T₁ (Finset.Subset.refl T₁)
    rw [← hT_eq] at hstep3
    have hprod_ge : ∏ j ∈ Γ, (1 - x j) ≤ ∏ j ∈ T₁, (1 - x j) := by
      have hT₁_sub : T₁ ⊆ Γ := Finset.inter_subset_right
      rw [← Finset.prod_sdiff hT₁_sub]
      have hle1 : ∏ j ∈ Γ \ T₁, (1 - x j) ≤ 1 := by
        apply Finset.prod_le_one
        · intro j _; linarith [hx1 j]
        · intro j _; linarith [hx0 j]
      have hnn : 0 ≤ ∏ j ∈ T₁, (1 - x j) := Finset.prod_nonneg (fun j _ => by linarith [hx1 j])
      calc (∏ j ∈ Γ \ T₁, (1 - x j)) * ∏ j ∈ T₁, (1 - x j)
          ≤ 1 * ∏ j ∈ T₁, (1 - x j) := mul_le_mul_of_nonneg_right hle1 hnn
        _ = ∏ j ∈ T₁, (1 - x j) := one_mul _
    calc ((GoodSet S T ∩ BadSet (S i)).card : ℝ)
        ≤ ((GoodSet S T₂ ∩ BadSet (S i)).card : ℝ) := hstep1
      _ = ((2 : ℝ) / (2 : ℝ) ^ (S i).card) * ((GoodSet S T₂).card : ℝ) := hstep2
      _ ≤ (x i * ∏ j ∈ Γ, (1 - x j)) * ((GoodSet S T₂).card : ℝ) :=
          mul_le_mul_of_nonneg_right (hLLL i) (Nat.cast_nonneg _)
      _ = x i * ((∏ j ∈ Γ, (1 - x j)) * ((GoodSet S T₂).card : ℝ)) := by ring
      _ ≤ x i * ((∏ j ∈ T₁, (1 - x j)) * ((GoodSet S T₂).card : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hprod_ge (Nat.cast_nonneg _)) (hx0 i)
      _ ≤ x i * ((GoodSet S T).card : ℝ) :=
          mul_le_mul_of_nonneg_left hstep3 (hx0 i)

private lemma lovasz_local_lemma {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι]
    (S : ι → Finset V) (x : ι → ℝ)
    (hS : ∀ i, (S i).Nonempty)
    (hx0 : ∀ i, 0 ≤ x i)
    (hx1 : ∀ i, x i < 1)
    (hLLL : ∀ i, (2 : ℝ) / (2 : ℝ) ^ (S i).card ≤
      x i * ∏ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ ¬ Disjoint (S i) (S j)), (1 - x j)) :
    ∃ c : V → Bool, ∀ i : ι, ¬ IsMonoOn (S i) c := by
  have haux := lovasz_local_lemma_aux S x hS hx0 hx1 hLLL
  have hpos : ∀ T : Finset ι, 0 < ((GoodSet S T).card : ℝ) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      have : (GoodSet S ∅).card = Fintype.card (V → Bool) := by
        simp [GoodSet]
      rw [this]
      have : 0 < Fintype.card (V → Bool) := Fintype.card_pos
      exact_mod_cast this
    | @insert a T haT ih =>
      have hstep := haux T.card T le_rfl a haT
      have hins := card_good_insert S T a
      have hinsR : ((GoodSet S (insert a T)).card : ℝ) =
          ((GoodSet S T).card : ℝ) - ((GoodSet S T ∩ BadSet (S a)).card : ℝ) := by
        have : ((GoodSet S (insert a T)).card : ℝ) + ((GoodSet S T ∩ BadSet (S a)).card : ℝ) =
            ((GoodSet S T).card : ℝ) := by exact_mod_cast hins
        linarith
      have hge : (1 - x a) * ((GoodSet S T).card : ℝ) ≤ ((GoodSet S (insert a T)).card : ℝ) := by
        rw [hinsR]
        linarith
      have hmul_pos : 0 < (1 - x a) * ((GoodSet S T).card : ℝ) :=
        mul_pos (by linarith [hx1 a]) ih
      linarith
  have hcard_pos : 0 < (GoodSet S Finset.univ).card := by
    exact_mod_cast hpos Finset.univ
  obtain ⟨c, hc⟩ := Finset.card_pos.mp hcard_pos
  rw [mem_goodSet] at hc
  exact ⟨c, fun i => hc i (Finset.mem_univ i)⟩

/-! ### Part 3: Analytic inequalities and Beck coloring (Conjunct 1) -/

private noncomputable def beckL (ε : ℝ) (d : ℕ) : ℕ :=
  Nat.floor ((1 + ε) * Real.logb 2 d) + 1

private noncomputable def beckX (ε : ℝ) (d : ℕ) : ℝ :=
  (d : ℝ) ^ (-(1 + ε / 2))

private lemma exp_neg_two_mul_le_one_sub {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.exp (-2 * t) ≤ 1 - t := by
  have h1 : 0 < 1 + 2 * t := by linarith
  have h2 : 1 + 2 * t ≤ Real.exp (2 * t) := by
    linarith [Real.add_one_le_exp (2 * t)]
  have h3 : (Real.exp (2 * t))⁻¹ ≤ (1 + 2 * t)⁻¹ :=
    inv_anti₀ h1 h2
  have h4 : (1 + 2 * t)⁻¹ ≤ 1 - t := by
    rw [← one_div, div_le_iff₀ h1]
    nlinarith
  have h5 : Real.exp (-2 * t) = (Real.exp (2 * t))⁻¹ := by
    rw [← Real.exp_neg]
    ring_nf
  linarith

private lemma log_le_rpow_div {x α : ℝ} (hx : 0 < x) (hα : 0 < α) :
    Real.log x ≤ x ^ α / α := by
  have h1 : Real.log (x ^ α) ≤ x ^ α - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx α)
  rw [Real.log_rpow hx] at h1
  rw [le_div_iff₀ hα]
  linarith

private lemma summable_beckL_mul_beckX (ε : ℝ) (hε : 0 < ε) :
    Summable (fun d : ℕ => (beckL ε d : ℝ) * beckX ε d) := by
  have hsum_p : Summable (fun d : ℕ => ((d : ℝ) ^ (1 + ε / 4))⁻¹) := by
    exact Real.summable_nat_rpow_inv.mpr (by linarith)
  let C : ℝ := (1 + ε) / (Real.log 2 * (ε / 4)) + 1
  have hC : 0 ≤ C := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  have hsum_C : Summable (fun d : ℕ => C * ((d : ℝ) ^ (1 + ε / 4))⁻¹) :=
    hsum_p.mul_left C
  refine Summable.of_nonneg_of_le (fun d => ?_) (fun d => ?_) hsum_C
  · have hX : 0 ≤ beckX ε d := by
      unfold beckX
      exact Real.rpow_nonneg (Nat.cast_nonneg d) _
    exact mul_nonneg (Nat.cast_nonneg _) hX
  · by_cases hd0 : d = 0
    · subst hd0
      have hX0 : beckX ε 0 = 0 := by
        unfold beckX
        rw [Nat.cast_zero, Real.zero_rpow (by linarith)]
      have hR0 : ((0 : ℝ) ^ (1 + ε / 4))⁻¹ = 0 := by
        rw [Real.zero_rpow (by linarith), inv_zero]
      simp [hX0, hR0]
    · have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd0
      have hdpos : (0 : ℝ) < (d : ℝ) := by linarith
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlogb_nn : 0 ≤ Real.logb 2 (d : ℝ) := by
        rw [Real.logb]
        exact div_nonneg (Real.log_nonneg hd1) (le_of_lt hlog2)
      have hL_le : (beckL ε d : ℝ) ≤ (1 + ε) * Real.logb 2 (d : ℝ) + 1 := by
        unfold beckL
        push_cast
        have hfl : (Nat.floor ((1 + ε) * Real.logb 2 (d : ℝ)) : ℝ) ≤ (1 + ε) * Real.logb 2 (d : ℝ) :=
          Nat.floor_le (mul_nonneg (by linarith) hlogb_nn)
        linarith
      have hlog_le : Real.log (d : ℝ) ≤ (d : ℝ) ^ (ε / 4) / (ε / 4) :=
        log_le_rpow_div hdpos (by linarith)
      have hone_le : (1 : ℝ) ≤ (d : ℝ) ^ (ε / 4) :=
        Real.one_le_rpow hd1 (by linarith)
      have hL_bound : (beckL ε d : ℝ) ≤ C * (d : ℝ) ^ (ε / 4) := by
        have h1 : (1 + ε) * Real.logb 2 (d : ℝ) = ((1 + ε) / Real.log 2) * Real.log (d : ℝ) := by
          rw [Real.logb]
          ring
        have h2 : ((1 + ε) / Real.log 2) * Real.log (d : ℝ) ≤
            ((1 + ε) / Real.log 2) * ((d : ℝ) ^ (ε / 4) / (ε / 4)) :=
          mul_le_mul_of_nonneg_left hlog_le (by positivity)
        have h3 : ((1 + ε) / Real.log 2) * ((d : ℝ) ^ (ε / 4) / (ε / 4)) + 1 ≤
            C * (d : ℝ) ^ (ε / 4) := by
          dsimp [C]
          have : ((1 + ε) / Real.log 2) * ((d : ℝ) ^ (ε / 4) / (ε / 4)) =
              ((1 + ε) / (Real.log 2 * (ε / 4))) * (d : ℝ) ^ (ε / 4) := by ring
          linarith
        linarith
      have hX_nn : 0 ≤ beckX ε d := Real.rpow_nonneg (Nat.cast_nonneg d) _
      have hmul_rpow : (d : ℝ) ^ (ε / 4) * beckX ε d = ((d : ℝ) ^ (1 + ε / 4))⁻¹ := by
        unfold beckX
        rw [← Real.rpow_add hdpos, ← Real.rpow_neg (le_of_lt hdpos)]
        congr 1
        ring
      calc (beckL ε d : ℝ) * beckX ε d
          ≤ (C * (d : ℝ) ^ (ε / 4)) * beckX ε d := mul_le_mul_of_nonneg_right hL_bound hX_nn
        _ = C * ((d : ℝ) ^ (ε / 4) * beckX ε d) := by ring
        _ = C * ((d : ℝ) ^ (1 + ε / 4))⁻¹ := by rw [hmul_rpow]

private lemma exists_tail_bound {g : ℕ → ℝ} (hg : ∀ n, 0 ≤ g n) (hsum : Summable g)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ D : ℕ, ∀ Ds : Finset ℕ, (∀ d ∈ Ds, D ≤ d) → ∑ d ∈ Ds, g d ≤ δ := by
  have hhas : Tendsto (fun N => ∑ n ∈ Finset.range N, g n) atTop (nhds (∑' n, g n)) :=
    (hasSum_iff_tendsto_nat_of_nonneg hg (∑' n, g n)).mp hsum.hasSum
  rw [Metric.tendsto_atTop] at hhas
  obtain ⟨D, hD⟩ := hhas δ hδ
  refine ⟨D, fun Ds hDs => ?_⟩
  have hdisj : Disjoint (Finset.range D) Ds := by
    rw [Finset.disjoint_left]
    intro x hx₀ hxDs
    rw [Finset.mem_range] at hx₀
    have h2 : D ≤ x := hDs x hxDs
    omega
  have hle_tsum : ∑ d ∈ Finset.range D ∪ Ds, g d ≤ ∑' n, g n :=
    hsum.sum_le_tsum (Finset.range D ∪ Ds) (fun n _ => hg n)
  rw [Finset.sum_union hdisj] at hle_tsum
  have hdist := hD D le_rfl
  rw [Real.dist_eq] at hdist
  have hdiff : (∑' n, g n) - ∑ d ∈ Finset.range D, g d < δ := by
    have := abs_lt.mp hdist
    linarith
  linarith

private lemma beck_lll_analytic (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ)
    (hδ1 : 2 * δ ≤ 1)
    (hδ2 : 2 * δ * ((1 + ε) / Real.log 2) ≤ ε / 4)
    (d : ℕ) (hd2 : 2 ≤ d) (hd_big : (2 * Real.exp 1) ^ (4 / ε) ≤ (d : ℝ)) :
    (2 : ℝ) / (2 : ℝ) ^ (beckL ε d) ≤ beckX ε d * Real.exp (-2 * (beckL ε d : ℝ) * δ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hlogd_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by linarith)
  have hlogb_nn : 0 ≤ Real.logb 2 (d : ℝ) := by
    rw [Real.logb]
    exact div_nonneg hlogd_nn (le_of_lt hlog2)
  have hL_le : (beckL ε d : ℝ) ≤ ((1 + ε) / Real.log 2) * Real.log (d : ℝ) + 1 := by
    unfold beckL
    push_cast
    have h1 : (Nat.floor ((1 + ε) * Real.logb 2 (d : ℝ)) : ℝ) ≤ (1 + ε) * Real.logb 2 (d : ℝ) :=
      Nat.floor_le (mul_nonneg (by linarith) hlogb_nn)
    have h2 : (1 + ε) * Real.logb 2 (d : ℝ) = ((1 + ε) / Real.log 2) * Real.log (d : ℝ) := by
      rw [Real.logb]
      ring
    linarith
  have hexp_arg : -(ε / 4) * Real.log (d : ℝ) - 1 ≤ -2 * (beckL ε d : ℝ) * δ := by
    have h2 : 2 * (beckL ε d : ℝ) * δ ≤
        2 * (((1 + ε) / Real.log 2) * Real.log (d : ℝ) + 1) * δ := by
      gcongr
    have h3 : 2 * (((1 + ε) / Real.log 2) * Real.log (d : ℝ) + 1) * δ =
        (2 * δ * ((1 + ε) / Real.log 2)) * Real.log (d : ℝ) + 2 * δ := by ring
    have h4 : (2 * δ * ((1 + ε) / Real.log 2)) * Real.log (d : ℝ) ≤ (ε / 4) * Real.log (d : ℝ) :=
      mul_le_mul_of_nonneg_right hδ2 hlogd_nn
    linarith
  have hexp_ge : Real.exp (-1) * (d : ℝ) ^ (-(ε / 4)) ≤ Real.exp (-2 * (beckL ε d : ℝ) * δ) := by
    have h1 : Real.exp (-(ε / 4) * Real.log (d : ℝ) - 1) ≤ Real.exp (-2 * (beckL ε d : ℝ) * δ) :=
      Real.exp_le_exp.mpr hexp_arg
    have h2 : Real.exp (-(ε / 4) * Real.log (d : ℝ) - 1) = Real.exp (-1) * (d : ℝ) ^ (-(ε / 4)) := by
      rw [sub_eq_add_neg, Real.exp_add, mul_comm, Real.rpow_def_of_pos hd_pos]
      congr 2
      ring
    linarith
  have hLHS : (2 : ℝ) / (2 : ℝ) ^ (beckL ε d) ≤ 2 * (d : ℝ) ^ (-(1 + ε)) := by
    have hL_gt : (1 + ε) * Real.logb 2 (d : ℝ) < (beckL ε d : ℝ) := by
      unfold beckL
      push_cast
      exact Nat.lt_floor_add_one _
    have h2pow : (d : ℝ) ^ (1 + ε) ≤ (2 : ℝ) ^ (beckL ε d) := by
      have h1 : (2 : ℝ) ^ ((1 + ε) * Real.logb 2 (d : ℝ)) ≤ (2 : ℝ) ^ ((beckL ε d : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_of_lt hL_gt)
      rw [Real.rpow_natCast] at h1
      have h2 : (2 : ℝ) ^ ((1 + ε) * Real.logb 2 (d : ℝ)) = (d : ℝ) ^ (1 + ε) := by
        rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            Real.rpow_logb (by norm_num) (by norm_num) hd_pos]
      linarith
    rw [Real.rpow_neg (le_of_lt hd_pos), div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (Real.rpow_pos_of_pos hd_pos _) h2pow) (by norm_num)
  have hD2_bound : 2 * Real.exp 1 ≤ (d : ℝ) ^ (ε / 4) := by
    have h1 : ((2 * Real.exp 1) ^ (4 / ε)) ^ (ε / 4) ≤ (d : ℝ) ^ (ε / 4) :=
      Real.rpow_le_rpow (by positivity) hd_big (by linarith)
    rw [← Real.rpow_mul (by positivity)] at h1
    have hmul1 : (4 / ε) * (ε / 4) = 1 := by field_simp [ne_of_gt hε]
    rw [hmul1, Real.rpow_one] at h1
    exact h1
  have hcompare : 2 * (d : ℝ) ^ (-(1 + ε)) ≤ beckX ε d * (Real.exp (-1) * (d : ℝ) ^ (-(ε / 4))) := by
    unfold beckX
    have h1 : (d : ℝ) ^ (-(1 + ε / 2)) * (Real.exp (-1) * (d : ℝ) ^ (-(ε / 4))) =
        Real.exp (-1) * (d : ℝ) ^ (-(1 + 3 * ε / 4)) := by
      rw [mul_left_comm, ← Real.rpow_add hd_pos]
      congr 2
      ring
    rw [h1]
    have h2 : (d : ℝ) ^ (-(1 + 3 * ε / 4)) = (d : ℝ) ^ (-(1 + ε)) * (d : ℝ) ^ (ε / 4) := by
      rw [← Real.rpow_add hd_pos]
      congr 1
      ring
    rw [h2, ← mul_assoc]
    have h3 : (2 : ℝ) ≤ Real.exp (-1) * (d : ℝ) ^ (ε / 4) := by
      have hmul := mul_le_mul_of_nonneg_left hD2_bound (le_of_lt (Real.exp_pos (-1)))
      have hexp_cancel : Real.exp (-1) * (2 * Real.exp 1) = 2 := by
        rw [mul_left_comm, ← Real.exp_add]
        simp
      linarith
    calc 2 * (d : ℝ) ^ (-(1 + ε))
        ≤ (Real.exp (-1) * (d : ℝ) ^ (ε / 4)) * (d : ℝ) ^ (-(1 + ε)) :=
          mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg (le_of_lt hd_pos) _)
      _ = Real.exp (-1) * (d : ℝ) ^ (-(1 + ε)) * (d : ℝ) ^ (ε / 4) := by ring
  have hX_nn : 0 ≤ beckX ε d := Real.rpow_nonneg (Nat.cast_nonneg d) _
  calc (2 : ℝ) / (2 : ℝ) ^ (beckL ε d)
      ≤ 2 * (d : ℝ) ^ (-(1 + ε)) := hLHS
    _ ≤ beckX ε d * (Real.exp (-1) * (d : ℝ) ^ (-(ε / 4))) := hcompare
    _ ≤ beckX ε d * Real.exp (-2 * (beckL ε d : ℝ) * δ) := mul_le_mul_of_nonneg_left hexp_ge hX_nn

private noncomputable def beckAP (ε : ℝ) (p : ℤ × ℕ) : Finset ℤ :=
  (Finset.range (beckL ε p.2)).image (fun i : ℕ => p.1 + (i : ℤ) * (p.2 : ℤ))

private lemma beck_lll_ineq (ε : ℝ) (hε : 0 < ε) :
    ∃ D : ℕ, 2 ≤ D ∧
      ∀ (ℬ : Finset (ℤ × ℕ)), (∀ p ∈ ℬ, D ≤ p.2) →
        ∃ c : ℤ → Bool, ∀ p ∈ ℬ, ¬ ∃ b : Bool, ∀ i < beckL ε p.2, c (p.1 + (i : ℤ) * (p.2 : ℤ)) = b := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let δ : ℝ := min (1 / 2) (ε * Real.log 2 / (8 * (1 + ε)))
  have hδ : 0 < δ := by
    dsimp [δ]
    exact lt_min (by norm_num) (by positivity)
  have hδ1 : 2 * δ ≤ 1 := by
    have : δ ≤ 1 / 2 := min_le_left _ _
    linarith
  have hδ2 : 2 * δ * ((1 + ε) / Real.log 2) ≤ ε / 4 := by
    have hle : δ ≤ ε * Real.log 2 / (8 * (1 + ε)) := min_le_right _ _
    have hpos : 0 < (1 + ε) / Real.log 2 := by positivity
    calc 2 * δ * ((1 + ε) / Real.log 2)
        ≤ 2 * (ε * Real.log 2 / (8 * (1 + ε))) * ((1 + ε) / Real.log 2) := by
          gcongr
      _ = ε / 4 := by
          field_simp [ne_of_gt hlog2, show 1 + ε ≠ 0 by linarith]
          ring
  have hgnn : ∀ d : ℕ, 0 ≤ (beckL ε d : ℝ) * beckX ε d := fun d =>
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg d) _)
  obtain ⟨D₁, hD₁⟩ := exists_tail_bound hgnn (summable_beckL_mul_beckX ε hε) hδ
  let D₂ : ℕ := Nat.ceil ((2 * Real.exp 1) ^ (4 / ε)) + 2
  let D : ℕ := max D₁ D₂
  have hD_ge2 : 2 ≤ D := le_trans (by omega : 2 ≤ D₂) (le_max_right D₁ D₂)
  refine ⟨D, hD_ge2, fun ℬ hℬ => ?_⟩
  let V : Finset ℤ := ℬ.biUnion (beckAP ε)
  let S : {p : ℤ × ℕ // p ∈ ℬ} → Finset {v : ℤ // v ∈ V} := fun p =>
    Finset.univ.filter (fun v => (v : ℤ) ∈ beckAP ε p.1)
  have hS_card : ∀ p : {p : ℤ × ℕ // p ∈ ℬ}, (S p).card = beckL ε p.1.2 := by
    intro p
    have hd_pos : 0 < p.1.2 := lt_of_lt_of_le (by omega) (le_trans hD_ge2 (hℬ p.1 p.2))
    have hcard_ap : (beckAP ε p.1).card = beckL ε p.1.2 := by
      unfold beckAP
      rw [Finset.card_image_of_injective]
      · exact Finset.card_range _
      · intro i j hij
        have : (i : ℤ) * (p.1.2 : ℤ) = (j : ℤ) * (p.1.2 : ℤ) := by linarith
        have hne : (p.1.2 : ℤ) ≠ 0 := by exact_mod_cast ne_of_gt hd_pos
        exact_mod_cast mul_right_cancel₀ hne this
    rw [← hcard_ap]
    refine Finset.card_bij (fun v _ => (v : ℤ)) ?_ ?_ ?_
    · intro v hv
      exact (Finset.mem_filter.mp hv).2
    · intro v₁ _ v₂ _ h
      exact Subtype.ext h
    · intro z hz
      have hzV : z ∈ V := Finset.mem_biUnion.mpr ⟨p.1, p.2, hz⟩
      exact ⟨⟨z, hzV⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩, rfl⟩
  have hS_ne : ∀ p : {p : ℤ × ℕ // p ∈ ℬ}, (S p).Nonempty := by
    intro p
    rw [← Finset.card_pos, hS_card p]
    unfold beckL
    omega
  let x : {p : ℤ × ℕ // p ∈ ℬ} → ℝ := fun p => beckX ε p.1.2
  have hx0 : ∀ p, 0 ≤ x p := fun p => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hx_half : ∀ p, x p ≤ 1 / 2 := by
    intro p
    have hd2 : (2 : ℝ) ≤ (p.1.2 : ℝ) := by
      exact_mod_cast le_trans hD_ge2 (hℬ p.1 p.2)
    have hpow : (2 : ℝ) ≤ (p.1.2 : ℝ) ^ (1 + ε / 2) := by
      calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ ≤ (p.1.2 : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one, Real.rpow_one]; exact hd2
        _ ≤ (p.1.2 : ℝ) ^ (1 + ε / 2) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    dsimp [x, beckX]
    rw [Real.rpow_neg (by linarith)]
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    norm_num
    exact hpow
  have hx1 : ∀ p, x p < 1 := fun p => lt_of_le_of_lt (hx_half p) (by norm_num)
  have hLLL : ∀ p : {p : ℤ × ℕ // p ∈ ℬ},
      (2 : ℝ) / (2 : ℝ) ^ (S p).card ≤
        x p * ∏ q ∈ Finset.univ.filter (fun q => q ≠ p ∧ ¬ Disjoint (S p) (S q)), (1 - x q) := by
    intro p
    set Γ := Finset.univ.filter (fun q : {p : ℤ × ℕ // p ∈ ℬ} => q ≠ p ∧ ¬ Disjoint (S p) (S q))
    have hprod_ge : Real.exp (-2 * ∑ q ∈ Γ, x q) ≤ ∏ q ∈ Γ, (1 - x q) := by
      rw [Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_le_prod (fun q _ => le_of_lt (Real.exp_pos _)) (fun q _ => ?_)
      exact exp_neg_two_mul_le_one_sub (hx0 q) (hx_half q)
    let Ds : Finset ℕ := ℬ.image Prod.snd
    have hsum_le : ∑ q ∈ Γ, x q ≤ (beckL ε p.1.2 : ℝ) * ∑ d' ∈ Ds, (beckL ε d' : ℝ) * beckX ε d' := by
      have hfiber : ∑ q ∈ Γ, x q = ∑ d' ∈ Ds, ∑ q ∈ Γ.filter (fun q => q.1.2 = d'), x q :=
        (Finset.sum_fiberwise_of_maps_to (s := Γ) (t := Ds) (g := fun q => q.1.2)
          (fun q _ => Finset.mem_image.mpr ⟨q.1, q.2, rfl⟩) x).symm
      rw [hfiber, Finset.mul_sum]
      refine Finset.sum_le_sum (fun d' hd' => ?_)
      have hconst : ∑ q ∈ Γ.filter (fun q => q.1.2 = d'), x q =
          ((Γ.filter (fun q => q.1.2 = d')).card : ℝ) * beckX ε d' := by
        have : ∑ q ∈ Γ.filter (fun q => q.1.2 = d'), x q =
            ∑ _q ∈ Γ.filter (fun q => q.1.2 = d'), beckX ε d' := by
          apply Finset.sum_congr rfl
          intro q hq
          dsimp [x]
          rw [(Finset.mem_filter.mp hq).2]
        rw [this, Finset.sum_const, nsmul_eq_mul]
      rw [hconst]
      have hcard_fiber : (Γ.filter (fun q => q.1.2 = d')).card ≤ beckL ε p.1.2 * beckL ε d' := by
        have hsub : (Γ.filter (fun q => q.1.2 = d')).image (fun q => q.1.1) ⊆
            (beckAP ε p.1 ×ˢ Finset.range (beckL ε d')).image (fun vj : ℤ × ℕ => vj.1 - (vj.2 : ℤ) * (d' : ℤ)) := by
          intro a' ha'
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ha'
          rw [Finset.mem_filter] at hq
          have hqΓ := (Finset.mem_filter.mp hq.1).2
          have hqd' : q.1.2 = d' := hq.2
          rw [Finset.not_disjoint_iff] at hqΓ
          obtain ⟨v, hv1, hv2⟩ := hqΓ.2
          have hv1' : (v : ℤ) ∈ beckAP ε p.1 := (Finset.mem_filter.mp hv1).2
          have hv2' : (v : ℤ) ∈ beckAP ε q.1 := (Finset.mem_filter.mp hv2).2
          unfold beckAP at hv2'
          obtain ⟨j, hj, hvj⟩ := Finset.mem_image.mp hv2'
          rw [hqd'] at hj hvj
          refine Finset.mem_image.mpr ⟨((v : ℤ), j), Finset.mem_product.mpr ⟨hv1', hj⟩, ?_⟩
          linarith
        have hinj : Set.InjOn (fun q : {p : ℤ × ℕ // p ∈ ℬ} => q.1.1)
            (Γ.filter (fun q => q.1.2 = d') : Set _) := by
          intro q₁ hq₁ q₂ hq₂ heq
          have hd₁ : q₁.1.2 = d' := (Finset.mem_filter.mp hq₁).2
          have hd₂ : q₂.1.2 = d' := (Finset.mem_filter.mp hq₂).2
          exact Subtype.ext (Prod.ext heq (hd₁.trans hd₂.symm))
        calc (Γ.filter (fun q => q.1.2 = d')).card
            = ((Γ.filter (fun q => q.1.2 = d')).image (fun q => q.1.1)).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ ((beckAP ε p.1 ×ˢ Finset.range (beckL ε d')).image
                (fun vj : ℤ × ℕ => vj.1 - (vj.2 : ℤ) * (d' : ℤ))).card := Finset.card_le_card hsub
          _ ≤ (beckAP ε p.1 ×ˢ Finset.range (beckL ε d')).card := Finset.card_image_le
          _ = (beckAP ε p.1).card * (Finset.range (beckL ε d')).card := Finset.card_product _ _
          _ = beckL ε p.1.2 * beckL ε d' := by
              rw [Finset.card_range]
              have hd_pos : 0 < p.1.2 := lt_of_lt_of_le (by omega) (le_trans hD_ge2 (hℬ p.1 p.2))
              have hcard_ap : (beckAP ε p.1).card = beckL ε p.1.2 := by
                unfold beckAP
                rw [Finset.card_image_of_injective]
                · exact Finset.card_range _
                · intro i j hij
                  have : (i : ℤ) * (p.1.2 : ℤ) = (j : ℤ) * (p.1.2 : ℤ) := by linarith
                  have hne : (p.1.2 : ℤ) ≠ 0 := by exact_mod_cast ne_of_gt hd_pos
                  exact_mod_cast mul_right_cancel₀ hne this
              rw [hcard_ap]
      have hcard_fiberR : ((Γ.filter (fun q => q.1.2 = d')).card : ℝ) ≤
          (beckL ε p.1.2 : ℝ) * (beckL ε d' : ℝ) := by exact_mod_cast hcard_fiber
      have hX_nn : 0 ≤ beckX ε d' := Real.rpow_nonneg (Nat.cast_nonneg d') _
      calc ((Γ.filter (fun q => q.1.2 = d')).card : ℝ) * beckX ε d'
          ≤ ((beckL ε p.1.2 : ℝ) * (beckL ε d' : ℝ)) * beckX ε d' :=
            mul_le_mul_of_nonneg_right hcard_fiberR hX_nn
        _ = (beckL ε p.1.2 : ℝ) * ((beckL ε d' : ℝ) * beckX ε d') := by ring
    have hDs_ge : ∀ d' ∈ Ds, D₁ ≤ d' := by
      intro d' hd'
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hd'
      exact le_trans (le_max_left D₁ D₂) (hℬ q hq)
    have htail : ∑ d' ∈ Ds, (beckL ε d' : ℝ) * beckX ε d' ≤ δ := hD₁ Ds hDs_ge
    have hsum_δ : ∑ q ∈ Γ, x q ≤ (beckL ε p.1.2 : ℝ) * δ :=
      le_trans hsum_le (mul_le_mul_of_nonneg_left htail (Nat.cast_nonneg _))
    have hd_geD : D ≤ p.1.2 := hℬ p.1 p.2
    have hd_ge_ceil : (2 * Real.exp 1) ^ (4 / ε) ≤ (p.1.2 : ℝ) := by
      have h1 : D₂ ≤ p.1.2 := le_trans (le_max_right D₁ D₂) hd_geD
      have h2 : Nat.ceil ((2 * Real.exp 1) ^ (4 / ε)) ≤ p.1.2 := by omega
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast h2)
    have hanal := beck_lll_analytic ε δ hε hδ hδ1 hδ2 p.1.2 (le_trans hD_ge2 hd_geD) hd_ge_ceil
    have hexp_mono : Real.exp (-2 * (beckL ε p.1.2 : ℝ) * δ) ≤ Real.exp (-2 * ∑ q ∈ Γ, x q) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [hS_card p]
    calc (2 : ℝ) / (2 : ℝ) ^ (beckL ε p.1.2)
        ≤ beckX ε p.1.2 * Real.exp (-2 * (beckL ε p.1.2 : ℝ) * δ) := hanal
      _ ≤ x p * Real.exp (-2 * ∑ q ∈ Γ, x q) := mul_le_mul_of_nonneg_left hexp_mono (hx0 p)
      _ ≤ x p * ∏ q ∈ Γ, (1 - x q) := mul_le_mul_of_nonneg_left hprod_ge (hx0 p)
  obtain ⟨c0, hc0⟩ := lovasz_local_lemma S x hS_ne hx0 hx1 hLLL
  let c : ℤ → Bool := fun z => if hz : z ∈ V then c0 ⟨z, hz⟩ else false
  refine ⟨c, fun p hp => ?_⟩
  rintro ⟨b, hb⟩
  apply hc0 ⟨p, hp⟩
  refine ⟨b, fun v hv => ?_⟩
  have hv_ap : (v : ℤ) ∈ beckAP ε p := (Finset.mem_filter.mp hv).2
  unfold beckAP at hv_ap
  obtain ⟨i, hi, hvi⟩ := Finset.mem_image.mp hv_ap
  rw [Finset.mem_range] at hi
  have hcb := hb i hi
  rw [hvi] at hcb
  simpa [c, v.2] using hcb

private lemma exists_beck_coloring (ε : ℝ) (hε : 0 < ε) :
    ∃ D : ℕ, 2 ≤ D ∧ ∃ c : ℤ → Bool, ∀ d ≥ D, ¬ HasMonoAP c d (beckL ε d) := by
  obtain ⟨D, hD2, hfin⟩ := beck_lll_ineq ε hε
  refine ⟨D, hD2, ?_⟩
  let ι := {p : ℤ × ℕ // D ≤ p.2}
  let F : ι → Set (ℤ → Bool) := fun p =>
    {c : ℤ → Bool | ¬ ∃ b : Bool, ∀ i < beckL ε p.1.2, c (p.1.1 + (i : ℤ) * (p.1.2 : ℤ)) = b}
  have hF_closed : ∀ p : ι, IsClosed (F p) := by
    intro p
    have hcompl : (F p)ᶜ = ⋃ b : Bool, ⋂ i : Fin (beckL ε p.1.2),
        {c : ℤ → Bool | c (p.1.1 + (i : ℤ) * (p.1.2 : ℤ)) = b} := by
      ext c
      simp only [F, Set.mem_compl_iff, not_not, Set.mem_iUnion, Set.mem_iInter, Set.mem_ofPred]
      refine exists_congr (fun b => ?_)
      exact ⟨fun h i => h i.1 i.2, fun h i hi => h ⟨i, hi⟩⟩
    rw [← isOpen_compl_iff, hcompl]
    refine isOpen_iUnion (fun b => isOpen_iInter_of_finite (fun i => ?_))
    have hcont : Continuous (fun c : ℤ → Bool => c (p.1.1 + (i : ℤ) * (p.1.2 : ℤ))) :=
      continuous_apply _
    exact (isOpen_discrete {b}).preimage hcont
  have hne : (⋂ p : ι, F p).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub : Set.univ ∩ ⋂ p : ι, F p = ∅ := by simp [hemp]
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subfamily_closed F hF_closed hsub
    let ℬ : Finset (ℤ × ℕ) := t.image Subtype.val
    have hℬ : ∀ p ∈ ℬ, D ≤ p.2 := by
      intro p hp
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
      exact q.2
    obtain ⟨c, hc⟩ := hfin ℬ hℬ
    have hc_mem : c ∈ Set.univ ∩ ⋂ p ∈ t, F p := by
      refine ⟨Set.mem_univ c, Set.mem_iInter₂.mpr (fun p hp => ?_)⟩
      exact hc p.1 (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
    rw [ht] at hc_mem
    exact hc_mem
  obtain ⟨c, hc⟩ := hne
  refine ⟨c, fun d hd hap => ?_⟩
  obtain ⟨a, b, hb⟩ := hap
  have hmem := Set.mem_iInter.mp hc ⟨(a, d), hd⟩
  exact hmem ⟨b, hb⟩

private lemma beck_upper_bound :
    ∀ f : ℕ → ℕ, Works f → ∀ ε : ℝ, 0 < ε →
      ∃ᶠ d : ℕ in atTop, (f d : ℝ) ≤ (1 + ε) * Real.logb 2 d := by
  intro f hf ε hε
  by_contra hnot
  rw [Filter.not_frequently] at hnot
  rw [Filter.eventually_atTop] at hnot
  obtain ⟨D₀, hD₀⟩ := hnot
  obtain ⟨D₁, hD₁_ge2, c, hc⟩ := exists_beck_coloring ε hε
  have hinf := hf c
  rw [Set.infinite_iff_exists_gt] at hinf
  obtain ⟨d, ⟨_, hap⟩, hd_gt⟩ := hinf (max D₀ D₁)
  have hd0 : D₀ ≤ d := le_trans (le_max_left D₀ D₁) (le_of_lt hd_gt)
  have hd1 : D₁ ≤ d := le_trans (le_max_right D₀ D₁) (le_of_lt hd_gt)
  have hlt : (1 + ε) * Real.logb 2 (d : ℝ) < (f d : ℝ) := lt_of_not_ge (hD₀ d hd0)
  have hL_le : beckL ε d ≤ f d := by
    unfold beckL
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast le_trans hD₁_ge2 hd1
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogb_nn : 0 ≤ Real.logb 2 (d : ℝ) := by
      rw [Real.logb]
      exact div_nonneg (Real.log_nonneg (by linarith)) (le_of_lt hlog2)
    have hfl : Nat.floor ((1 + ε) * Real.logb 2 (d : ℝ)) < f d :=
      (Nat.floor_lt (mul_nonneg (by linarith) hlogb_nn)).mpr hlt
    omega
  apply hc d hd1
  obtain ⟨a, b, hb⟩ := hap
  exact ⟨a, b, fun i hi => hb i (lt_of_lt_of_le hi hL_le)⟩

end OMA.P_erdos_187

theorem OMA.solution : type_of% @OMA.S_erdos_187.main := by
  exact ⟨OMA.P_erdos_187.beck_upper_bound, OMA.P_erdos_187.exists_working_tendsto⟩
