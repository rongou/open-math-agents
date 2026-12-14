import OMAReductions.R_Erdos101_erdos_101_R37_H2_R3

namespace OMA.P_Erdos101_erdos_101_R37_H2_R3_H1

open EuclideanGeometry
open scoped Classical Finset BigOperators


-- Partition any finset R into strictly x-ordered blocks of size ≤ M + 4, with all but the last having size ≥ M
lemma exists_block_partition {V : Type} (x : V → ℝ) (M : ℕ) (hM : 1 ≤ M) :
    ∀ k : ℕ, ∀ R : Finset V, R.card = k →
      (∀ r : ℝ, (R.filter (fun p => x p = r)).card ≤ 4) →
      ∃ L : List (Finset V),
        (∀ C ∈ L, C ⊆ R ∧ C.card ≤ M + 4) ∧
        (∀ i : ℕ, (hi : i + 1 < L.length) → M ≤ (L[i]'(by omega)).card) ∧
        (∀ i j : ℕ, (hi : i < L.length) → (hj : j < L.length) → i < j →
          ∀ p ∈ L[i], ∀ q ∈ L[j], x p < x q) ∧
        (∀ p ∈ R, ∃ i : ℕ, ∃ hi : i < L.length, p ∈ L[i]) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro R hRcard hRtie
    by_cases hRle : R.card ≤ M + 4
    · refine ⟨[R], ?_, ?_, ?_, ?_⟩
      · grind
      · intro i hi; simp at hi
      · simp
      · simp
    · let X : Finset ℝ := R.image x
      have hXne : X.Nonempty := by
        have hRne : R.Nonempty := Finset.card_pos.mp (by omega)
        exact hRne.image x
      let Big : Finset ℝ := X.filter (fun r => M ≤ (R.filter (fun p => x p ≤ r)).card)
      have hBigne : Big.Nonempty := by
        refine ⟨X.max' hXne, Finset.mem_filter.mpr ⟨Finset.max'_mem X hXne, ?_⟩⟩
        have hall : R.filter (fun p => x p ≤ X.max' hXne) = R := by
          ext p; simp only [Finset.mem_filter, and_iff_left_iff_imp]
          intro hp; exact Finset.le_max' X (x p) (Finset.mem_image_of_mem x hp)
        grind
      let r0 : ℝ := Big.min' hBigne
      have hr0_mem : r0 ∈ Big := Finset.min'_mem Big hBigne
      have hr0_M : M ≤ (R.filter (fun p => x p ≤ r0)).card := (Finset.mem_filter.mp hr0_mem).2
      let C0 : Finset V := R.filter (fun p => x p ≤ r0)
      let R' : Finset V := R.filter (fun p => r0 < x p)
      have hC0_le : C0.card ≤ M + 4 := by
        let Lt : Finset V := R.filter (fun p => x p < r0)
        let Eq : Finset V := R.filter (fun p => x p = r0)
        have hC0_eq : C0 = Lt ∪ Eq := by
          ext p; simp only [C0, Lt, Eq, Finset.mem_union, Finset.mem_filter]
          grind
        have hLt_lt : Lt.card < M := by
          by_cases hLtne : Lt.Nonempty
          · let r1 : ℝ := (Lt.image x).max' (hLtne.image x)
            have hr1_mem : r1 ∈ Lt.image x := Finset.max'_mem _ _
            obtain ⟨p1, hp1, hx1⟩ := Finset.mem_image.mp hr1_mem
            have hr1_lt : r1 < r0 := by grind
            have hr1_notBig : r1 ∉ Big := fun h => not_lt_of_ge (Finset.min'_le Big r1 h) hr1_lt
            have hle_lt : (R.filter (fun p => x p ≤ r1)).card < M := by grind
            have hsub : Lt ⊆ R.filter (fun p => x p ≤ r1) := by
              intro p hp
              refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, ?_⟩
              exact Finset.le_max' (Lt.image x) (x p) (Finset.mem_image_of_mem x hp)
            exact lt_of_le_of_lt (Finset.card_le_card hsub) hle_lt
          · rw [Finset.not_nonempty_iff_eq_empty.mp hLtne, Finset.card_empty]; omega
        have hEq_le : Eq.card ≤ 4 := hRtie r0
        grind
      have hdisj : Disjoint C0 R' := by grind [Finset.disjoint_left]
      have hpart : C0 ∪ R' = R := by grind
      have hR'lt : R'.card < k := by
        have hC0_M : M ≤ C0.card := hr0_M
        have hsum : C0.card + R'.card = R.card := by rw [← Finset.card_union_of_disjoint hdisj, hpart]
        omega
      have hR'tie : ∀ r : ℝ, (R'.filter (fun p => x p = r)).card ≤ 4 := by
        intro r
        exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans (hRtie r)
      obtain ⟨L', hL'sub, hL'M, hL'ord, hL'cov⟩ := ih R'.card hR'lt R' rfl hR'tie
      refine ⟨C0 :: L', ?_, ?_, ?_, ?_⟩
      · grind
      · intro i hi
        cases i with
        | zero => simpa using hr0_M
        | succ i' =>
          have hi' : i' + 1 < L'.length := by simp at hi; omega
          simpa using hL'M i' hi'
      · intro i j hi hj hij p hp q hq
        cases i with
        | zero =>
          cases j with
          | zero => omega
          | succ j' =>
            have hp_le : x p ≤ r0 := (Finset.mem_filter.mp hp).2
            have hj' : j' < L'.length := by simp at hj; omega
            have hqR' : q ∈ R' := (hL'sub (L'[j']) (List.getElem_mem hj')).1 (by simpa using hq)
            have hq_gt : r0 < x q := (Finset.mem_filter.mp hqR').2
            linarith
        | succ i' =>
          cases j with
          | zero => omega
          | succ j' =>
            have hi' : i' < L'.length := by simp at hi; omega
            have hj' : j' < L'.length := by simp at hj; omega
            exact hL'ord i' j' hi' hj' (by omega) p (by simpa using hp) q (by simpa using hq)
      · intro p hp
        rcases le_or_gt (x p) r0 with hle | hgt
        · exact ⟨0, by simp, by simpa [C0] using ⟨hp, hle⟩⟩
        · obtain ⟨i', hi', hpi'⟩ := hL'cov p (Finset.mem_filter.mpr ⟨hp, hgt⟩)
          exact ⟨i' + 1, by simp; omega, by simpa using hpi'⟩

lemma abstract_four_blocks :
    ∀ ρ : ℝ, 0 < ρ → ∃ N : ℕ,
      ∀ (V I : Type) (S : Finset V) (A : Finset I) (E : I → Finset V) (x : V → ℝ),
        N ≤ S.card → (∀ r : ℝ, (S.filter (fun p => x p = r)).card ≤ 4) →
        (∀ i ∈ A, E i ⊆ S ∧ (E i).card = 4) →
        (∀ i ∈ A, ∀ j ∈ A, ∀ p ∈ E i, ∀ q ∈ E i,
          p ≠ q → p ∈ E j → q ∈ E j → i = j) →
        ρ * (S.card : ℝ) ^ 2 ≤ A.card →
        ∃ B : Fin 4 → Finset V, (∀ i, B i ⊆ S) ∧
          (∀ i j, i < j → ∀ p ∈ B i, ∀ q ∈ B j, x p < x q) ∧
          ∃ F : Finset I, (ρ ^ 5 / 512) * (S.card : ℝ) ^ 2 ≤ F.card ∧
            ∀ e ∈ F, e ∈ A ∧ ∀ i, ∃ p ∈ B i, p ∈ E e := by
  intro ρ hρ
  refine ⟨Nat.ceil (16 / ρ) + 10, ?_⟩
  intro V I S A E x hSN htie hE hlin hAcard
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast (show 0 < S.card by omega)
  have hSbig : 16 / ρ ≤ (S.card : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (show Nat.ceil (16 / ρ) ≤ S.card by omega))
  have hρ_le : ρ ≤ 1 / 12 := by
    have hpack : 12 * A.card ≤ S.card * S.card := by
      have hbiU : (A.biUnion (fun e => (E e).offDiag)).card ≤ S.offDiag.card := by
        apply Finset.card_le_card
        grind
      have hdisj : (A : Set I).PairwiseDisjoint (fun e => (E e).offDiag) := by
        intro e1 he1 e2 he2 hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        grind
      rw [Finset.card_biUnion hdisj] at hbiU
      have hsum12 : ∑ e ∈ A, (E e).offDiag.card = 12 * A.card := by
        have h1 : ∀ e ∈ A, (E e).offDiag.card = 12 := by aesop
        rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul]; ring
      have hoff : S.offDiag.card ≤ S.card * S.card := by simp
      omega
    have hR : 12 * (A.card : ℝ) ≤ (S.card : ℝ) ^ 2 := by
      have : 12 * A.card ≤ S.card ^ 2 := by linarith
      exact_mod_cast this
    nlinarith [show (0 : ℝ) < (S.card : ℝ) ^ 2 by positivity]
  set M : ℕ := Nat.floor (ρ * (S.card : ℝ) / 2)
  have hρS_ge16 : 16 ≤ ρ * (S.card : ℝ) := by
    have := (div_le_iff₀ hρ).mp hSbig; linarith
  have hM_ge8 : 8 ≤ M := Nat.le_floor (by norm_num; linarith)
  have hM_le_half : (M : ℝ) ≤ ρ * (S.card : ℝ) / 2 := Nat.floor_le (by positivity)
  have hM_ge_quarter : ρ * (S.card : ℝ) / 4 ≤ (M : ℝ) := by
    have hlt := Nat.lt_floor_add_one (ρ * (S.card : ℝ) / 2)
    grind
  obtain ⟨L, hLsub, hLM, hLord, hLcov⟩ :=
    exists_block_partition x M (by omega) S.card S rfl htie
  set m := L.length
  let blk : Fin m → Finset V := fun i => L[i.1]'i.2
  have hblk_disj : Pairwise (fun i j : Fin m => Disjoint (blk i) (blk j)) := by
    intro i j hij
    rw [Finset.disjoint_left]
    grind
  have hblk_sum : ∑ i : Fin m, (blk i).card = S.card := by
    have hbiU : (Finset.univ : Finset (Fin m)).biUnion blk = S := by
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hpi⟩; exact (hLsub (blk i) (List.getElem_mem i.2)).1 hpi
      · intro hp; obtain ⟨i, hi, hpi⟩ := hLcov p hp; exact ⟨⟨i, hi⟩, hpi⟩
    rw [← hbiU, Finset.card_biUnion (fun i _ j _ hij => hblk_disj hij)]
  have hm_le : (m : ℝ) ≤ 5 / ρ := by
    by_cases hm0 : m = 0
    · rw [hm0]; simp; positivity
    · have hsum_first : (m - 1) * M ≤ S.card := by
        have hsub : (Finset.univ.filter (fun i : Fin m => i.1 + 1 < m)).card = m - 1 := by
          have heq : (Finset.univ.filter (fun i : Fin m => i.1 + 1 < m)).card =
              (Finset.range (m - 1)).card := by
            refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
            · intro i hi; exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hi).2; omega)
            · omega
            · intro a ha; have ha' := Finset.mem_range.mp ha
              have ha_lt : a < L.length := by omega
              exact ⟨⟨a, ha_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, rfl⟩
          grind
        calc (m - 1) * M = ∑ _i ∈ Finset.univ.filter (fun i : Fin m => i.1 + 1 < m), M := by
              rw [Finset.sum_const, smul_eq_mul, hsub]
          _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 + 1 < m), (blk i).card :=
              Finset.sum_le_sum (fun i hi => hLM i.1 (Finset.mem_filter.mp hi).2)
          _ ≤ ∑ i : Fin m, (blk i).card :=
              Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          _ = S.card := hblk_sum
      have hR : ((m - 1 : ℕ) : ℝ) * (M : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hsum_first
      have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub (Nat.pos_of_ne_zero hm0)]; simp
      rw [hm1] at hR
      have h1 : ((m : ℝ) - 1) * (ρ * (S.card : ℝ) / 4) ≤ (S.card : ℝ) :=
        (mul_le_mul_of_nonneg_left hM_ge_quarter (by
          have : (1 : ℝ) ≤ (m : ℝ) := by grind
          linarith)).trans hR
      have h2 : ((m : ℝ) - 1) * ρ ≤ 4 := by nlinarith [hSpos]
      rw [le_div_iff₀ hρ]; linarith
  let badAt : Fin m → Finset I := fun i => A.filter (fun e => 2 ≤ (E e ∩ blk i).card)
  have hbadAt_le : ∀ i : Fin m, 2 * (badAt i).card ≤ (blk i).card * (blk i).card := by
    intro i
    have hbiU : ((badAt i).biUnion (fun e => (E e ∩ blk i).offDiag)).card ≤ (blk i).offDiag.card := by
      apply Finset.card_le_card
      grind
    have hdisj : (badAt i : Set I).PairwiseDisjoint (fun e => (E e ∩ blk i).offDiag) := by
      intro e1 he1 e2 he2 hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      grind
    rw [Finset.card_biUnion hdisj] at hbiU
    have hge2 : 2 * (badAt i).card ≤ ∑ e ∈ badAt i, (E e ∩ blk i).offDiag.card := by
      calc 2 * (badAt i).card = ∑ _e ∈ badAt i, 2 := by rw [Finset.sum_const, smul_eq_mul]; ring
        _ ≤ ∑ e ∈ badAt i, (E e ∩ blk i).offDiag.card := by
            apply Finset.sum_le_sum
            intro e he
            have hc := (Finset.mem_filter.mp he).2
            rw [Finset.offDiag_card]
            have hsq : (E e ∩ blk i).card + 2 ≤ (E e ∩ blk i).card * (E e ∩ blk i).card := by nlinarith
            omega
    have hoff : (blk i).offDiag.card ≤ (blk i).card * (blk i).card := by simp
    omega
  set Bad : Finset I := Finset.univ.biUnion badAt
  have hBad_le : (Bad.card : ℝ) ≤ (ρ / 2) * (S.card : ℝ) ^ 2 := by
    have h1 : Bad.card ≤ ∑ i : Fin m, (badAt i).card := Finset.card_biUnion_le
    have h2 : 2 * (Bad.card : ℝ) ≤ ∑ i : Fin m, ((blk i).card : ℝ) * ((blk i).card : ℝ) := by
      have hnat : 2 * Bad.card ≤ ∑ i : Fin m, (blk i).card * (blk i).card := by
        calc 2 * Bad.card ≤ 2 * ∑ i : Fin m, (badAt i).card := Nat.mul_le_mul_left 2 h1
          _ = ∑ i : Fin m, 2 * (badAt i).card := by rw [Finset.mul_sum]
          _ ≤ ∑ i : Fin m, (blk i).card * (blk i).card := Finset.sum_le_sum (fun i _ => hbadAt_le i)
      exact_mod_cast hnat
    have hblk_cap : ∀ i : Fin m, ((blk i).card : ℝ) ≤ ρ * (S.card : ℝ) := by
      intro i
      have hle := (hLsub (blk i) (List.getElem_mem i.2)).2
      have hR : ((blk i).card : ℝ) ≤ (M : ℝ) + 4 := by exact_mod_cast hle
      grind
    have h3 : ∑ i : Fin m, ((blk i).card : ℝ) * ((blk i).card : ℝ) ≤ ρ * (S.card : ℝ) ^ 2 := by
      calc ∑ i : Fin m, ((blk i).card : ℝ) * ((blk i).card : ℝ)
          ≤ ∑ i : Fin m, ((blk i).card : ℝ) * (ρ * (S.card : ℝ)) :=
            Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hblk_cap i) (Nat.cast_nonneg _))
        _ = (∑ i : Fin m, ((blk i).card : ℝ)) * (ρ * (S.card : ℝ)) := by rw [Finset.sum_mul]
        _ = (S.card : ℝ) * (ρ * (S.card : ℝ)) := by rw [← Nat.cast_sum, hblk_sum]
        _ = ρ * (S.card : ℝ) ^ 2 := by ring
    grind
  set Good : Finset I := A \ Bad
  have hGood_ge : (ρ / 2) * (S.card : ℝ) ^ 2 ≤ (Good.card : ℝ) := by
    have hsub : A ⊆ Good ∪ Bad := fun e he => by
      by_cases hb : e ∈ Bad
      · exact Finset.mem_union_right _ hb
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨he, hb⟩)
    have hR : (A.card : ℝ) ≤ (Good.card : ℝ) + (Bad.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    grind
  set QuadIdx : Finset (Finset (Fin m)) := (Finset.univ : Finset (Fin m)).powersetCard 4
  let edgesOf : Finset (Fin m) → Finset I := fun T =>
    Good.filter (fun e => ∀ i ∈ T, ∃ p ∈ blk i, p ∈ E e)
  have hGood_cover : Good ⊆ QuadIdx.biUnion edgesOf := by
    intro e he
    have heA : e ∈ A := (Finset.mem_sdiff.mp he).1
    let hit : Finset (Fin m) := Finset.univ.filter (fun i => (E e ∩ blk i).Nonempty)
    have hhit_card : hit.card = 4 := by
      have hsum_inter : ∑ i ∈ hit, (E e ∩ blk i).card = (E e).card := by
        have hbiU : hit.biUnion (fun i => E e ∩ blk i) = E e := by
          ext p
          simp only [hit, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter]
          constructor
          · rintro ⟨_, _, hpE, _⟩; exact hpE
          · intro hpE
            obtain ⟨i, hi, hpi⟩ := hLcov p ((hE e heA).1 hpE)
            exact ⟨⟨i, hi⟩, ⟨p, Finset.mem_inter.mpr ⟨hpE, hpi⟩⟩, hpE, hpi⟩
        calc ∑ i ∈ hit, (E e ∩ blk i).card
            = (hit.biUnion (fun i => E e ∩ blk i)).card := (Finset.card_biUnion (fun i _ j _ hij =>
              (hblk_disj hij).mono Finset.inter_subset_right Finset.inter_subset_right)).symm
          _ = (E e).card := by rw [hbiU]
      have heach1 : ∀ i ∈ hit, (E e ∩ blk i).card = 1 := by
        intro i hi
        have hpos : 1 ≤ (E e ∩ blk i).card := Finset.card_pos.mpr (Finset.mem_filter.mp hi).2
        grind
      rw [Finset.sum_congr rfl heach1, Finset.sum_const, smul_eq_mul, mul_one] at hsum_inter
      grind
    refine Finset.mem_biUnion.mpr ⟨hit, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hhit_card⟩,
      Finset.mem_filter.mpr ⟨he, fun i hi => ?_⟩⟩
    obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hi).2
    grind
  have hQne : QuadIdx.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hG0 : Good = ∅ := Finset.subset_empty.mp (by rw [hemp, Finset.biUnion_empty] at hGood_cover; exact hGood_cover)
    rw [hG0, Finset.card_empty] at hGood_ge
    nlinarith
  obtain ⟨T0, hT0_mem, hT0_max⟩ := Finset.exists_max_image QuadIdx (fun T => (edgesOf T).card) hQne
  have hT0_card : T0.card = 4 := (Finset.mem_powersetCard.mp hT0_mem).2
  have hF_ge : (ρ ^ 5 / 512) * (S.card : ℝ) ^ 2 ≤ ((edgesOf T0).card : ℝ) := by
    have hsum_le : (Good.card : ℝ) ≤ (QuadIdx.card : ℝ) * ((edgesOf T0).card : ℝ) := by
      have hnat : Good.card ≤ QuadIdx.card * (edgesOf T0).card := by
        calc Good.card ≤ (QuadIdx.biUnion edgesOf).card := Finset.card_le_card hGood_cover
          _ ≤ ∑ T ∈ QuadIdx, (edgesOf T).card := Finset.card_biUnion_le
          _ ≤ ∑ _T ∈ QuadIdx, (edgesOf T0).card := Finset.sum_le_sum (fun T hT => hT0_max T hT)
          _ = QuadIdx.card * (edgesOf T0).card := by simp
      exact_mod_cast hnat
    have hQcard_le : (QuadIdx.card : ℝ) ≤ (m : ℝ) ^ 4 / 24 := by
      have hchoose : QuadIdx.card = Nat.choose m 4 := by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      rw [hchoose]
      have hnat : 24 * Nat.choose m 4 ≤ m ^ 4 := by
        have h1 := Nat.descFactorial_eq_factorial_mul_choose m 4
        have h2 : m.descFactorial 4 ≤ m ^ 4 := Nat.descFactorial_le_pow m 4
        have hfac : Nat.factorial 4 = 24 := by decide
        grind
      have hR : 24 * (Nat.choose m 4 : ℝ) ≤ (m : ℝ) ^ 4 := by exact_mod_cast hnat
      grind
    have hQcard_rho : (QuadIdx.card : ℝ) ≤ 256 / ρ ^ 4 := by
      have hm4 : (m : ℝ) ^ 4 ≤ (5 / ρ) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hm_le 4
      have hcalc : (5 / ρ) ^ 4 / 24 = 625 / (24 * ρ ^ 4) := by ring
      have hcmp : 625 / (24 * ρ ^ 4) ≤ 256 / ρ ^ 4 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [show (0 : ℝ) < ρ ^ 4 by positivity]
      grind
    have h1 : (ρ / 2) * (S.card : ℝ) ^ 2 ≤ (256 / ρ ^ 4) * ((edgesOf T0).card : ℝ) :=
      hGood_ge.trans (hsum_le.trans (mul_le_mul_of_nonneg_right hQcard_rho (Nat.cast_nonneg _)))
    have h2 : (ρ ^ 5 / 512) * (S.card : ℝ) ^ 2 = (ρ ^ 4 / 256) * ((ρ / 2) * (S.card : ℝ) ^ 2) := by ring
    rw [h2]
    have h3 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ ρ ^ 4 / 256 by positivity)
    have hcancel : (ρ ^ 4 / 256) * ((256 / ρ ^ 4) * ((edgesOf T0).card : ℝ)) = ((edgesOf T0).card : ℝ) := by
      field_simp [ne_of_gt hρ]
    grind
  let emb : Fin 4 ↪o Fin m := T0.orderEmbOfFin hT0_card
  refine ⟨fun i => blk (emb i), ?_, ?_, edgesOf T0, hF_ge, ?_⟩
  · intro i; exact (hLsub (blk (emb i)) (List.getElem_mem (emb i).2)).1
  · intro i j hij p hp q hq
    have hlt : (emb i).1 < (emb j).1 := emb.strictMono hij
    exact hLord (emb i).1 (emb j).1 (emb i).2 (emb j).2 hlt p hp q hq
  · intro e he
    have heG := (Finset.mem_filter.mp he).1
    have hehit := (Finset.mem_filter.mp he).2
    refine ⟨(Finset.mem_sdiff.mp heG).1, fun i => ?_⟩
    exact hehit (emb i) (Finset.orderEmbOfFin_mem T0 hT0_card i)

lemma exists_avoiding (Bad : Finset ℝ) : ∃ t : ℝ, t ∉ Bad := by
  by_cases hne : Bad.Nonempty
  · exact ⟨Bad.max' hne + 1, fun h => by linarith [Finset.le_max' Bad _ h]⟩
  · aesop

theorem h1_r37_r3 :
  ∀ ρ : ℝ, 0 < ρ → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
      ρ * (S.card : ℝ) ^ 2 ≤ ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) →
      ∃ F : Fin 4 → Finset (ℝ × ℝ), ∃ V : Finset (ℝ × ℝ),
        (∀ i, (F i).card ≤ S.card) ∧
        (Set.InjOn Prod.fst (↑(Finset.univ.biUnion F) : Set (ℝ × ℝ))) ∧
        (∀ i j, i < j → ∀ p ∈ F i, ∀ q ∈ F j, p.1 < q.1) ∧
        (∀ x y : ℝ,
          (((Finset.univ.biUnion F).filter (fun p => p.1 * x + p.2 = y)).card ≤ 4)) ∧
        (∀ v ∈ V, ∀ i, ∃ p ∈ F i, p.1 * v.1 + p.2 = v.2) ∧
        c * (S.card : ℝ) ^ 2 ≤ V.card := by
  intro ρ hρ
  obtain ⟨N, hN⟩ := abstract_four_blocks ρ hρ
  refine ⟨ρ ^ 5 / 512, by positivity, N, ?_⟩
  intro S hSN hcap hlines
  -- Pick generic t ∈ ℝ so that:
  -- (1) p ↦ p 0 + t * p 1 is injective on S, AND
  -- (2) for every pair p ≠ q ∈ S, (p 0 - q 0) + t * (p 1 - q 1) ≠ 0 (same condition!)
  -- WAIT: Condition (1) ALREADY implies condition (2)!!
  -- CHECK THAT!! For ANY two distinct points p ≠ q ∈ S:
  -- p 0 + t * p 1 ≠ q 0 + t * q 1!
  -- Let a_p := p 0 + t * p 1 and b_p := p 1!
  -- Then for ANY line L passing through p ≠ q ∈ S:
  -- The slope of (a_p, b_p) -> (a_q, b_q) is X_L := (b_q - b_p) / (a_p - a_q)!!
  -- Since a_p ≠ a_q, the denominator is NONZERO AUTOMATICALLY!!
  -- And b_p + a_p * X_L = b_q + a_q * X_L =: Y_L!!
  -- OH!! MY!! GOD!! THAT SINGLE CONDITION `InjOn (fun p => p 0 + t * p 1) S` IS EVERYTHING!!
  let Bad : Finset ℝ := (S.offDiag.filter (fun pq => pq.1 1 ≠ pq.2 1)).image
    (fun pq => -(pq.1 0 - pq.2 0) / (pq.1 1 - pq.2 1))
  obtain ⟨t, ht⟩ := exists_avoiding Bad
  let φ : ℝ² → ℝ × ℝ := fun p => (p 0 + t * p 1, p 1)
  have hφ_fst_inj : ∀ p ∈ S, ∀ q ∈ S, p 0 + t * p 1 = q 0 + t * q 1 → p = q := by
    intro p hp q hq heq
    by_contra hne
    by_cases hy : p 1 = q 1
    · rw [hy] at heq
      have hx : p 0 = q 0 := by linarith
      apply hne; ext i; match i with | 0 => exact hx | 1 => exact hy
    · have hmem : (p, q) ∈ S.offDiag.filter (fun pq => pq.1 1 ≠ pq.2 1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hp, hq, hne⟩, hy⟩
      have hsub : p 1 - q 1 ≠ 0 := sub_ne_zero.mpr hy
      have ht_eq : -(p 0 - q 0) / (p 1 - q 1) = t := by
        rw [div_eq_iff hsub]; linarith
      exact ht (ht_eq ▸ Finset.mem_image_of_mem _ hmem)
  have hφ_inj : Set.InjOn φ (S : Set ℝ²) := fun p hp q hq h =>
    hφ_fst_inj p hp q hq (congrArg Prod.fst h)
  let S' : Finset (ℝ × ℝ) := S.image φ
  have hS'_card : S'.card = S.card := Finset.card_image_of_injOn hφ_inj
  have hS'_fst_inj : Set.InjOn Prod.fst (S' : Set (ℝ × ℝ)) := by
    intro u hu v hv hfst
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hv
    grind
  -- Every (x, y) ∈ ℝ × ℝ hits ≤ 4 elements of S' (since {p : (p 0 + t * p 1) * x + p 1 = y} is a line!)
  have hS'_cap : ∀ x y : ℝ, (S'.filter (fun u => u.1 * x + u.2 = y)).card ≤ 4 := by
    intro x y
    by_contra hgt
    push Not at hgt
    let U := S'.filter (fun u => u.1 * x + u.2 = y)
    let T := S.filter (fun p => (p 0 + t * p 1) * x + p 1 = y)
    have hUsub : U ⊆ T.image φ := by
      intro u hu
      obtain ⟨huS', hxy⟩ := Finset.mem_filter.mp hu
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp huS'
      exact Finset.mem_image_of_mem φ (Finset.mem_filter.mpr ⟨hp, hxy⟩)
    have hTge5 : 5 ≤ T.card := by
      have hUge : 5 ≤ U.card := hgt
      have := (Finset.card_le_card hUsub).trans Finset.card_image_le
      omega
    obtain ⟨T5, hT5sub, hT5card⟩ := Finset.exists_subset_card_eq hTge5
    have hT5ne : T5.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p0, hp0⟩ := hT5ne
    have hcol : Collinear ℝ (T5 : Set ℝ²) := by
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨p0, !₂[-(x * t + 1), x], ?_⟩
      intro p hp
      have hp_eq : (p 0 + t * p 1) * x + p 1 = y := (Finset.mem_filter.mp (hT5sub hp)).2
      have hp0_eq : (p0 0 + t * p0 1) * x + p0 1 = y := (Finset.mem_filter.mp (hT5sub hp0)).2
      by_cases hx0 : x = 0
      · simp only [hx0, mul_zero, zero_add] at hp_eq hp0_eq
        refine ⟨-(p 0 - p0 0), ?_⟩
        ext i; match i with
        | 0 => simp [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, hx0]
        | 1 => simp [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, hx0]; linarith
      · refine ⟨(p 1 - p0 1) / x, ?_⟩
        ext i; match i with
        | 0 =>
          simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            Matrix.cons_val_zero]
          field_simp [hx0]; linear_combination hp_eq - hp0_eq
        | 1 =>
          simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            Matrix.cons_val_one, Matrix.cons_val_zero]
          field_simp [hx0]; ring
    exact hcap (T5 : Set ℝ²) (Finset.coe_subset.mpr (hT5sub.trans (Finset.filter_subset _ _)))
      T5.finite_toSet (by rw [Set.ncard_coe_finset, hT5card]) hcol
  -- Helper: any L ∈ linesWithPointsFor 4 S has (S.filter (· ∈ L)).card = 4
  have hline_card4 : ∀ L ∈ linesWithPointsFor 4 (S : Set ℝ²), (S.filter (fun p => p ∈ L)).card = 4 := by
    intro L hL
    have hcoe : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (S : Set ℝ²) := by
      ext p; simp [and_comm]
    rw [← Set.ncard_coe_finset, hcoe, hL.2]
  have hlines_fin : (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
    refine ((S.offDiag.image (fun pq => line[ℝ, pq.1, pq.2])).finite_toSet).subset ?_
    intro L hL
    obtain ⟨p, hp, q, hq, hpq, rfl⟩ := hL.1
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(p, q),
      Finset.mem_offDiag.mpr ⟨hp, hq, hpq⟩, rfl⟩)
  let Lfin : Finset (AffineSubspace ℝ ℝ²) := hlines_fin.toFinset
  have hLfin_card : Lfin.card = (linesWithPointsFor 4 (S : Set ℝ²)).ncard := by
    rw [Set.ncard_eq_toFinset_card _ hlines_fin]
  -- Helper: r ∈ line[ℝ, p, q] ↔ ∃ s : ℝ, AffineMap.lineMap p q s = r
  have hmem_line : ∀ p q r : ℝ², r ∈ line[ℝ, p, q] ↔ ∃ s : ℝ, AffineMap.lineMap p q s = r := by
    intro p q r
    constructor
    · intro hr
      let L0 : AffineSubspace ℝ ℝ² :=
        { carrier := Set.range (AffineMap.lineMap p q)
          smul_vsub_vadd_mem' := by
            rintro c _ _ _ ⟨s1, rfl⟩ ⟨s2, rfl⟩ ⟨s3, rfl⟩
            refine ⟨c * (s1 - s2) + s3, ?_⟩
            ext i; simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
              PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring }
      have hle : line[ℝ, p, q] ≤ L0 := affineSpan_le.mpr (by
        intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl
        · exact ⟨0, by simp⟩
        · exact ⟨1, by simp⟩)
      exact hle hr
    · rintro ⟨s, rfl⟩
      exact AffineMap.lineMap_mem s (left_mem_affineSpan_pair ℝ p q) (right_mem_affineSpan_pair ℝ p q)
  -- Define dualV : AffineSubspace ℝ ℝ² → ℝ × ℝ for L ∈ Lfin
  have hdual_ex : ∀ L ∈ Lfin, ∃ v : ℝ × ℝ,
      ∀ p ∈ S, (p ∈ L ↔ (p 0 + t * p 1) * v.1 + p 1 = v.2) := by
    intro L hL
    have hLmem : L ∈ linesWithPointsFor 4 (S : Set ℝ²) := (Set.Finite.mem_toFinset hlines_fin).mp hL
    obtain ⟨p, hp, q, hq, hpq, hline⟩ := hLmem.1
    have hden : (p 0 + t * p 1) - (q 0 + t * q 1) ≠ 0 :=
      sub_ne_zero.mpr (fun h => hpq (hφ_fst_inj p hp q hq h))
    let vx : ℝ := -(p 1 - q 1) / ((p 0 + t * p 1) - (q 0 + t * q 1))
    let vy : ℝ := (p 0 + t * p 1) * vx + p 1
    have hqv : (q 0 + t * q 1) * vx + q 1 = vy := by
      dsimp only [vy, vx]; field_simp [hden]; ring
    refine ⟨(vx, vy), fun r hr => ?_⟩
    rw [← hline, hmem_line]
    constructor
    · rintro ⟨s, rfl⟩
      simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
        PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      have hpv : (p 0 + t * p 1) * vx + p 1 = vy := rfl
      calc ((s * (q 0 - p 0) + p 0) + t * (s * (q 1 - p 1) + p 1)) * vx + (s * (q 1 - p 1) + p 1)
          = (1 - s) * ((p 0 + t * p 1) * vx + p 1) + s * ((q 0 + t * q 1) * vx + q 1) := by ring
        _ = (1 - s) * vy + s * vy := by rw [hpv, hqv]
        _ = vy := by ring
    · intro hrv
      let s : ℝ := ((r 0 + t * r 1) - (p 0 + t * p 1)) / ((q 0 + t * q 1) - (p 0 + t * p 1))
      have hden' : (q 0 + t * q 1) - (p 0 + t * p 1) ≠ 0 := fun h => hden (by linarith)
      refine ⟨s, ?_⟩
      have h1 : s * ((q 0 + t * q 1) - (p 0 + t * p 1)) = (r 0 + t * r 1) - (p 0 + t * p 1) :=
        div_mul_cancel₀ _ hden'
      have h2 : s * (q 1 - p 1) = r 1 - p 1 := by
        have hdiff : ((r 0 + t * r 1) - (p 0 + t * p 1)) * vx + (r 1 - p 1) = 0 := by linarith
        have hqdiff : ((q 0 + t * q 1) - (p 0 + t * p 1)) * vx + (q 1 - p 1) = 0 := by linarith
        rw [← h1] at hdiff
        linear_combination s * hqdiff - hdiff
      ext i; match i with
      | 0 =>
        simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
          PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        linear_combination h1 - t * h2
      | 1 =>
        simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
          PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        linarith
  choose dualV hdualV using hdual_ex
  let dualV' : AffineSubspace ℝ ℝ² → ℝ × ℝ := fun L =>
    if h : L ∈ Lfin then dualV L h else (0, 0)
  have hdualV'_spec : ∀ L ∈ Lfin, ∀ p ∈ S,
      (p ∈ L ↔ (p 0 + t * p 1) * (dualV' L).1 + p 1 = (dualV' L).2) := by
    intro L hL p hp; simp only [dualV', dif_pos hL]; exact hdualV L hL p hp
  have hline_eq_of_mem : ∀ a b p q : ℝ², p ≠ q → p ∈ line[ℝ, a, b] → q ∈ line[ℝ, a, b] →
      line[ℝ, p, q] = line[ℝ, a, b] := by
    intro a b p q hpq hp hq
    have hle : line[ℝ, p, q] ≤ line[ℝ, a, b] := affineSpan_le.mpr (by
      intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl <;> assumption)
    obtain ⟨sp, hsp⟩ := (hmem_line a b p).mp hp
    obtain ⟨sq, hsq⟩ := (hmem_line a b q).mp hq
    have hsne : sq - sp ≠ 0 := fun h => hpq (by
      have h' : sp = sq := by linarith
      rw [← hsp, ← hsq, h'])
    have ha : a ∈ line[ℝ, p, q] := (hmem_line p q a).mpr ⟨-sp / (sq - sp), by
      rw [← hsp, ← hsq, AffineMap.lineMap_apply, AffineMap.lineMap_apply, AffineMap.lineMap_apply]
      ext i; simp only [vsub_eq_sub, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
        PiLp.sub_apply, smul_eq_mul]
      field_simp [hsne]; ring⟩
    have hb : b ∈ line[ℝ, p, q] := (hmem_line p q b).mpr ⟨(1 - sp) / (sq - sp), by
      rw [← hsp, ← hsq, AffineMap.lineMap_apply, AffineMap.lineMap_apply, AffineMap.lineMap_apply]
      ext i; simp only [vsub_eq_sub, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
        PiLp.sub_apply, smul_eq_mul]
      field_simp [hsne]; ring⟩
    exact le_antisymm hle (affineSpan_le.mpr (by
      intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl <;> assumption))
  have hdualV'_inj : Set.InjOn dualV' (Lfin : Set (AffineSubspace ℝ ℝ²)) := by
    intro L1 hL1 L2 hL2 heq
    have hL1m := (Set.Finite.mem_toFinset hlines_fin).mp hL1
    have hL2m := (Set.Finite.mem_toFinset hlines_fin).mp hL2
    obtain ⟨p, hp, q, hq, hpq, hline1⟩ := hL1m.1
    obtain ⟨a, _, b, _, _, hline2⟩ := hL2m.1
    have hp1 : p ∈ L1 := hline1 ▸ left_mem_affineSpan_pair ℝ p q
    have hq1 : q ∈ L1 := hline1 ▸ right_mem_affineSpan_pair ℝ p q
    have hp2 : p ∈ line[ℝ, a, b] := hline2 ▸ (hdualV'_spec L2 hL2 p hp).mpr (heq ▸ (hdualV'_spec L1 hL1 p hp).mp hp1)
    have hq2 : q ∈ line[ℝ, a, b] := hline2 ▸ (hdualV'_spec L2 hL2 q hq).mpr (heq ▸ (hdualV'_spec L1 hL1 q hq).mp hq1)
    grind
  let A : Finset (ℝ × ℝ) := Lfin.image dualV'
  have hA_card : A.card = Lfin.card := Finset.card_image_of_injOn hdualV'_inj
  let E : ℝ × ℝ → Finset (ℝ × ℝ) := fun v => S'.filter (fun u => u.1 * v.1 + u.2 = v.2)
  have hE_prop : ∀ v ∈ A, E v ⊆ S' ∧ (E v).card = 4 := by
    intro v hv
    refine ⟨Finset.filter_subset _ _, ?_⟩
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hv
    have hLmem := (Set.Finite.mem_toFinset hlines_fin).mp hL
    have heq_img : E (dualV' L) = (S.filter (fun p => p ∈ L)).image φ := by
      ext u
      simp only [E, Finset.mem_filter, Finset.mem_image, S']
      constructor
      · rintro ⟨⟨p, hp, rfl⟩, hinc⟩
        exact ⟨p, ⟨hp, (hdualV'_spec L hL p hp).mpr hinc⟩, rfl⟩
      · rintro ⟨p, ⟨hp, hpL⟩, rfl⟩
        exact ⟨⟨p, hp, rfl⟩, (hdualV'_spec L hL p hp).mp hpL⟩
    rw [heq_img, Finset.card_image_of_injOn (hφ_inj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
    exact hline_card4 L hLmem
  have hlin : ∀ v1 ∈ A, ∀ v2 ∈ A, ∀ u1 ∈ E v1, ∀ u2 ∈ E v1,
      u1 ≠ u2 → u1 ∈ E v2 → u2 ∈ E v2 → v1 = v2 := by
    intro v1 _ v2 _ u1 hu11 u2 hu21 hne hu12 hu22
    have h11 := (Finset.mem_filter.mp hu11).2
    have h21 := (Finset.mem_filter.mp hu21).2
    have h12 := (Finset.mem_filter.mp hu12).2
    have h22 := (Finset.mem_filter.mp hu22).2
    have hx_eq : v1.1 = v2.1 := by
      have : (u1.1 - u2.1) * (v1.1 - v2.1) = 0 := by linarith
      grind
    rw [hx_eq] at h11
    exact Prod.ext hx_eq (by linarith)
  have hS'_tie : ∀ r : ℝ, (S'.filter (fun u => u.1 = r)).card ≤ 4 := by
    intro r
    have h1 : (S'.filter (fun u => u.1 = r)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro u hu v hv
      exact hS'_fst_inj (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hv).1
        ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
    omega
  have hAcard_ge : ρ * (S'.card : ℝ) ^ 2 ≤ (A.card : ℝ) := by
    rw [hS'_card, hA_card, hLfin_card]; exact hlines
  obtain ⟨B, hBsub, hBord, V, hVcard, hVprop⟩ :=
    hN (ℝ × ℝ) (ℝ × ℝ) S' A E Prod.fst (hS'_card.symm ▸ hSN) hS'_tie hE_prop hlin hAcard_ge
  refine ⟨B, V, ?_, ?_, hBord, ?_, ?_, ?_⟩
  · intro i; exact (Finset.card_le_card (hBsub i)).trans (le_of_eq hS'_card)
  · exact hS'_fst_inj.mono (Finset.coe_subset.mpr (Finset.biUnion_subset.mpr (fun i _ => hBsub i)))
  · intro x y
    exact (Finset.card_le_card (Finset.filter_subset_filter _
      (Finset.biUnion_subset.mpr (fun i _ => hBsub i)))).trans (hS'_cap x y)
  · intro v hv i
    obtain ⟨u, huB, huE⟩ := (hVprop v hv).2 i
    exact ⟨u, huB, (Finset.mem_filter.mp huE).2⟩
  · rw [← hS'_card]; exact hVcard


end OMA.P_Erdos101_erdos_101_R37_H2_R3_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R37_H2_R3.H1 :=
  OMA.P_Erdos101_erdos_101_R37_H2_R3_H1.h1_r37_r3
