import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1

/-!
# Reduction of the five-color pentad case

Choose score-minimizing matchings for the five colors of the large blocks.
The first case retains vertices of residual degree at least eight.
With residual degree at most seven, Fournier closes the case where the residual
degree-seven vertices induce a forest. The remaining case has one pentad and a
triangle-free degree-seven subset of minimum induced degree two. This subset
lies outside the pentad and has at least four vertices.
-/

section

namespace E19H3R1H2Proof

open Finset
open scoped Classical

/- ### Part 1: Basic Linear-Space, Support, and Score Definitions -/

private abbrev L3 (L : Finset (Finset (Fin 12))) : Finset (Finset (Fin 12)) :=
  L.filter fun b => 3 ≤ b.card

private abbrev L2 (L : Finset (Finset (Fin 12))) : Finset (Finset (Fin 12)) :=
  L.filter fun e => e.card = 2

private abbrev deg2 (L : Finset (Finset (Fin 12))) (v : Fin 12) : ℕ :=
  (L.filter fun e => e.card = 2 ∧ v ∈ e).card

private abbrev colBlocks {k : ℕ} (L : Finset (Finset (Fin 12)))
    (c3 : ↑(L3 L) → Fin k) (c : Fin k) : Finset (Finset (Fin 12)) :=
  (L3 L).filter fun b => ∃ hb : b ∈ L3 L, c3 ⟨b, hb⟩ = c

private abbrev supp {k : ℕ} (L : Finset (Finset (Fin 12)))
    (c3 : ↑(L3 L) → Fin k) (c : Fin k) : Finset (Fin 12) :=
  (colBlocks L c3 c).biUnion id

private abbrev freeSet {k : ℕ} (L : Finset (Finset (Fin 12)))
    (c3 : ↑(L3 L) → Fin k) (c : Fin k) : Finset (Fin 12) :=
  Finset.univ \ supp L c3 c

private lemma mem_colBlocks_iff {k : ℕ} (L : Finset (Finset (Fin 12)))
    (c3 : ↑(L3 L) → Fin k) (c : Fin k) (b : Finset (Fin 12)) :
    b ∈ colBlocks L c3 c ↔ ∃ hb : b ∈ L3 L, c3 ⟨b, hb⟩ = c := by
  simp only [colBlocks, Finset.mem_filter]
  exact ⟨fun ⟨_, h⟩ => h, fun ⟨hb, hc⟩ => ⟨hb, hb, hc⟩⟩

private lemma mem_supp_iff {k : ℕ} (L : Finset (Finset (Fin 12)))
    (c3 : ↑(L3 L) → Fin k) (c : Fin k) (v : Fin 12) :
    v ∈ supp L c3 c ↔ ∃ (b : Finset (Fin 12)) (hb : b ∈ L3 L), v ∈ b ∧ c3 ⟨b, hb⟩ = c := by
  simp only [supp, mem_colBlocks_iff, Finset.mem_biUnion, id_eq]
  constructor
  · rintro ⟨b, ⟨hb, hc⟩, hvb⟩; exact ⟨b, hb, hvb, hc⟩
  · rintro ⟨b, hb, hvb, hc⟩; exact ⟨b, ⟨hb, hc⟩, hvb⟩

private lemma deg2_le_9 (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hw12 : ((L3 L).biUnion id).card = 12) (v : Fin 12) : deg2 L v ≤ 9 :=
  E19H3R1Analytic.deg_L2_le_9_of_full_support_12 L hsize hlin hcov hw12 v

private lemma deg2_add_S3 (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (v : Fin 12) :
    deg2 L v + ∑ a ∈ (L3 L).filter (fun b => v ∈ b), (a.card - 1) = 11 := by
  have h := E19H4Analytic.deg_L2_add_sum_L3_12 L hsize hlin hcov v
  have hfilt : (L.filter fun b => 3 ≤ b.card ∧ v ∈ b) = (L3 L).filter (fun b => v ∈ b) := by
    ext b; simp only [L3, Finset.mem_filter]; tauto
  rwa [hfilt] at h

private lemma deg2_le_7_of_mem_five (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {B5 : Finset (Fin 12)} (hB5L : B5 ∈ L) (hB5c : B5.card = 5)
    {v : Fin 12} (hvB : v ∈ B5) : deg2 L v ≤ 7 := by
  have hsum := deg2_add_S3 L hsize hlin hcov v
  have hmem : B5 ∈ (L3 L).filter (fun b => v ∈ b) :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hB5L, by omega⟩, hvB⟩
  have hle : B5.card - 1 ≤ ∑ a ∈ (L3 L).filter (fun b => v ∈ b), (a.card - 1) :=
    Finset.single_le_sum (f := fun a : Finset (Fin 12) => a.card - 1)
      (fun a _ => Nat.zero_le (a.card - 1)) hmem
  omega

private lemma indep_L2_of_block (L : Finset (Finset (Fin 12)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    {B : Finset (Fin 12)} (hBL : B ∈ L) (hB3 : 3 ≤ B.card) :
    ∀ e ∈ L2 L, ¬ (e ⊆ B) := by
  intro e he heB
  obtain ⟨heL, he2⟩ := Finset.mem_filter.mp he
  have hne : e ≠ B := fun h => by rw [h] at he2; omega
  have h1 := hlin e heL B hBL hne
  have hinter : e ∩ B = e := Finset.inter_eq_left.mpr heB
  rw [hinter, he2] at h1
  omega

/-- Valid pre-`5`-matching on `L`: pairwise edge-disjoint matchings `N c ⊆ L_2` disjoint from `supp c`. -/
private structure Pre5Match (L : Finset (Finset (Fin 12))) (c3 : ↑(L3 L) → Fin 5)
    (N : Fin 5 → Finset (Finset (Fin 12))) : Prop where
  sub : ∀ c, N c ⊆ L2 L
  match_ : ∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂
  disj_supp : ∀ c, ∀ e ∈ N c, Disjoint (supp L c3 c) e
  disj_col : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N c₁) (N c₂)

private abbrev hits (N : Fin 5 → Finset (Finset (Fin 12))) (v : Fin 12) : ℕ :=
  (Finset.univ.filter fun c : Fin 5 => ∃ e ∈ N c, v ∈ e).card

private abbrev hitsOther (N : Fin 5 → Finset (Finset (Fin 12))) (c : Fin 5) (v : Fin 12) : ℕ :=
  (Finset.univ.filter fun c' : Fin 5 => c' ≠ c ∧ ∃ e ∈ N c', v ∈ e).card

private abbrev remDeg (L : Finset (Finset (Fin 12))) (N : Fin 5 → Finset (Finset (Fin 12)))
    (v : Fin 12) : ℕ :=
  ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card

private abbrev tightSet (L : Finset (Finset (Fin 12))) (N : Fin 5 → Finset (Finset (Fin 12))) :
    Finset (Fin 12) :=
  Finset.univ.filter fun v => 5 + remDeg L N v = 12

private lemma remDeg_add_hits {L : Finset (Finset (Fin 12))} {c3 : ↑(L3 L) → Fin 5}
    {N : Fin 5 → Finset (Finset (Fin 12))} (hN : Pre5Match L c3 N) (v : Fin 12) :
    remDeg L N v + hits N v = deg2 L v := by
  set E_v := L.filter fun e => e.card = 2 ∧ v ∈ e
  set U := Finset.univ.biUnion N
  have hEU : (E_v ∩ U).card + (E_v \ U).card = E_v.card := Finset.card_inter_add_card_sdiff E_v U
  have hinter_eq : (E_v ∩ U).card = hits N v := by
    let f : Fin 5 → Finset (Finset (Fin 12)) := fun c => (N c).filter (fun e => v ∈ e)
    have hdisj : ∀ c₁ ∈ (Finset.univ : Finset (Fin 5)), ∀ c₂ ∈ (Finset.univ : Finset (Fin 5)),
        c₁ ≠ c₂ → Disjoint (f c₁) (f c₂) := by
      intro c₁ _ c₂ _ hne
      exact Finset.disjoint_left.mpr fun e he₁ he₂ =>
        Finset.disjoint_left.mp (hN.disj_col c₁ c₂ hne)
          (Finset.mem_filter.mp he₁).1 (Finset.mem_filter.mp he₂).1
    have hunion : E_v ∩ U = Finset.univ.biUnion f := by
      ext e
      simp only [E_v, U, f, Finset.mem_inter, Finset.mem_filter, Finset.mem_biUnion,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨heL, he2, hve⟩, c, hec⟩; exact ⟨c, hec, hve⟩
      · rintro ⟨c, hec, hve⟩
        have heL2 := (Finset.mem_filter.mp (hN.sub c hec))
        exact ⟨⟨heL2.1, heL2.2, hve⟩, c, hec⟩
    have hsum : (E_v ∩ U).card = ∑ c : Fin 5, (f c).card := by
      rw [hunion]; exact Finset.card_biUnion (fun a ha b hb hab => hdisj a ha b hb hab)
    have hpt : ∀ c : Fin 5, (f c).card =
        if (∃ e ∈ N c, v ∈ e) then 1 else 0 := by
      intro c
      split_ifs with hex
      · obtain ⟨e, hec, hve⟩ := hex
        have heq : f c = {e} := by
          ext e'; simp only [f, Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨he'c, hve'⟩
            by_contra hne
            exact Finset.disjoint_left.mp (hN.match_ c e' he'c e hec hne) hve' hve
          · rintro rfl; exact ⟨hec, hve⟩
        rw [heq, Finset.card_singleton]
      · have hemp : f c = ∅ := by
          ext e'; simp only [f, Finset.mem_filter, Finset.notMem_empty, iff_false]
          rintro ⟨he'c, hve'⟩; exact hex ⟨e', he'c, hve'⟩
        rw [hemp, Finset.card_empty]
    rw [hsum]
    simp only [hpt, Finset.sum_boole, Nat.cast_id, hits]
  rw [hinter_eq] at hEU
  exact (Nat.add_comm _ _).trans hEU

private lemma hits_eq_hitsOther_add {N : Fin 5 → Finset (Finset (Fin 12))}
    (c : Fin 5) (v : Fin 12) :
    hits N v = hitsOther N c v + (if ∃ e ∈ N c, v ∈ e then 1 else 0) := by
  have hpart := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun c' : Fin 5 => ∃ e ∈ N c', v ∈ e) (p := fun c' => c' ≠ c)
  have h1 : (Finset.univ.filter fun c' : Fin 5 => ∃ e ∈ N c', v ∈ e).filter (fun c' => c' ≠ c) =
      Finset.univ.filter fun c' : Fin 5 => c' ≠ c ∧ ∃ e ∈ N c', v ∈ e := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  have h2 : ((Finset.univ.filter fun c' : Fin 5 => ∃ e ∈ N c', v ∈ e).filter (fun c' => ¬ c' ≠ c)).card =
      if ∃ e ∈ N c, v ∈ e then 1 else 0 := by
    split_ifs with hex
    · have heq : (Finset.univ.filter fun c' : Fin 5 => ∃ e ∈ N c', v ∈ e).filter (fun c' => ¬ c' ≠ c) = {c} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, not_not, Finset.mem_singleton]
        exact ⟨fun ⟨_, hxc⟩ => hxc, fun hxc => ⟨hxc ▸ hex, hxc⟩⟩
      rw [heq, Finset.card_singleton]
    · have heq : (Finset.univ.filter fun c' : Fin 5 => ∃ e ∈ N c', v ∈ e).filter (fun c' => ¬ c' ≠ c) = ∅ := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, not_not,
          Finset.notMem_empty, iff_false]
        rintro ⟨hx, rfl⟩; exact hex hx
      rw [heq, Finset.card_empty]
  rw [h1, h2] at hpart
  exact hpart.symm

private abbrev req6W (L : Finset (Finset (Fin 12))) (W : Finset (Fin 12)) (v : Fin 12) : ℕ :=
  if v ∈ W then deg2 L v - 6 else 0

private abbrev remNeed (L : Finset (Finset (Fin 12))) (W : Finset (Fin 12))
    (N : Fin 5 → Finset (Finset (Fin 12))) (v : Fin 12) : ℕ :=
  req6W L W v - hits N v

private abbrev needOther (L : Finset (Finset (Fin 12))) (W : Finset (Fin 12))
    (N : Fin 5 → Finset (Finset (Fin 12))) (c : Fin 5) (v : Fin 12) : ℕ :=
  req6W L W v - hitsOther N c v

private abbrev deficit6W (L : Finset (Finset (Fin 12))) (W : Finset (Fin 12))
    (N : Fin 5 → Finset (Finset (Fin 12))) : ℕ :=
  ∑ v : Fin 12, remNeed L W N v

private def weightFn : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 20
  | _ => 400

private abbrev psiVal (L : Finset (Finset (Fin 12))) (W : Finset (Fin 12))
    (N : Fin 5 → Finset (Finset (Fin 12))) : ℕ :=
  ∑ v : Fin 12, weightFn (remNeed L W N v)

private abbrev totEdges (N : Fin 5 → Finset (Finset (Fin 12))) : ℕ :=
  ∑ c : Fin 5, (N c).card

private abbrev scoreVal (L : Finset (Finset (Fin 12))) (W : Finset (Fin 12))
    (N : Fin 5 → Finset (Finset (Fin 12))) : ℕ :=
  1000000 * deficit6W L W N + 100 * psiVal L W N + totEdges N

private lemma exists_min_score_Pre5Match (L : Finset (Finset (Fin 12))) (c3 : ↑(L3 L) → Fin 5)
    (W : Finset (Fin 12)) :
    ∃ N : Fin 5 → Finset (Finset (Fin 12)), Pre5Match L c3 N ∧
      ∀ N' : Fin 5 → Finset (Finset (Fin 12)), Pre5Match L c3 N' →
        scoreVal L W N ≤ scoreVal L W N' := by
  let box : Finset (Fin 5 → Finset (Finset (Fin 12))) :=
    (Fintype.piFinset fun _ : Fin 5 => (L2 L).powerset).filter (fun N => Pre5Match L c3 N)
  have hempty : (fun _ : Fin 5 => (∅ : Finset (Finset (Fin 12)))) ∈ box := by
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun _ => Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩
    exact ⟨fun _ => Finset.empty_subset _, fun _ _ h => (Finset.notMem_empty _ h).elim,
      fun _ _ h => (Finset.notMem_empty _ h).elim, fun _ _ _ => Finset.disjoint_empty_left _⟩
  obtain ⟨N, hNbox, hNmin⟩ := Finset.exists_min_image box (scoreVal L W) ⟨_, hempty⟩
  refine ⟨N, (Finset.mem_filter.mp hNbox).2, fun N' hN' => ?_⟩
  apply hNmin
  refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun c => Finset.mem_powerset.mpr (hN'.sub c), hN'⟩

private lemma totEdges_lt_40 (L : Finset (Finset (Fin 12))) (c3 : ↑(L3 L) → Fin 5)
    {N : Fin 5 → Finset (Finset (Fin 12))} (hN : Pre5Match L c3 N) :
    totEdges N ≤ 30 := by
  have h1 : ∀ c : Fin 5, (N c).card ≤ 6 := by
    intro c
    have hsum : ∑ e ∈ N c, e.card = 2 * (N c).card := by
      calc ∑ e ∈ N c, e.card = ∑ _e ∈ N c, 2 := Finset.sum_congr rfl fun e he =>
            (Finset.mem_filter.mp (hN.sub c he)).2
        _ = 2 * (N c).card := by simp [mul_comm]
    have hbi : ∑ e ∈ N c, e.card = ((N c).biUnion id).card := by
      symm
      exact Finset.card_biUnion (fun e₁ he₁ e₂ he₂ hne => hN.match_ c e₁ he₁ e₂ he₂ hne)
    have hle12 : ((N c).biUnion id).card ≤ 12 := by
      calc ((N c).biUnion id).card ≤ (Finset.univ : Finset (Fin 12)).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = 12 := by simp
    omega
  calc totEdges N = ∑ c : Fin 5, (N c).card := rfl
    _ ≤ ∑ _c : Fin 5, 6 := Finset.sum_le_sum fun c _ => h1 c
    _ = 30 := by decide

private lemma psiVal_le_4800 (L : Finset (Finset (Fin 12))) (W : Finset (Fin 12))
    (N : Fin 5 → Finset (Finset (Fin 12))) :
    psiVal L W N ≤ 4800 := by
  have hw : ∀ n, weightFn n ≤ 400 := by
    intro n; rcases n with _ | _ | _ | _ <;> simp [weightFn]
  calc psiVal L W N = ∑ v : Fin 12, weightFn (remNeed L W N v) := rfl
    _ ≤ ∑ _v : Fin 12, 400 := Finset.sum_le_sum fun v _ => hw _
    _ = 4800 := by decide

private lemma pre5Match_replace {L : Finset (Finset (Fin 12))} {c3 : ↑(L3 L) → Fin 5}
    {N : Fin 5 → Finset (Finset (Fin 12))} (hN : Pre5Match L c3 N) (c : Fin 5)
    (M : Finset (Finset (Fin 12)))
    (hMsub : M ⊆ L2 L)
    (hMmatch : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hMsupp : ∀ e ∈ M, Disjoint (supp L c3 c) e)
    (hMdisj : ∀ c' : Fin 5, c' ≠ c → Disjoint M (N c')) :
    Pre5Match L c3 (Function.update N c M) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c'; by_cases h : c' = c
    · subst h; simpa using hMsub
    · simpa [h] using hN.sub c'
  · intro c'; by_cases h : c' = c
    · subst h; simpa using hMmatch
    · simpa [h] using hN.match_ c'
  · intro c'; by_cases h : c' = c
    · subst h; simpa using hMsupp
    · simpa [h] using hN.disj_supp c'
  · intro c₁ c₂ h12
    by_cases h1 : c₁ = c
    · subst h1; simpa [h12.symm] using hMdisj c₂ h12.symm
    · by_cases h2 : c₂ = c
      · subst h2; simpa [h1] using (hMdisj c₁ h1).symm
      · simpa [h1, h2] using hN.disj_col c₁ c₂ h12

private lemma hitsOther_update {N : Fin 5 → Finset (Finset (Fin 12))}
    (c : Fin 5) (M : Finset (Finset (Fin 12))) (v : Fin 12) :
    hitsOther (Function.update N c M) c v = hitsOther N c v := by
  dsimp only [hitsOther]
  congr 1
  ext c'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hne, e, he, hve⟩; rw [Function.update_of_ne hne] at he; exact ⟨hne, e, he, hve⟩
  · rintro ⟨hne, e, he, hve⟩; exact ⟨hne, e, by rw [Function.update_of_ne hne]; exact he, hve⟩

private lemma remNeed_update_eq {L : Finset (Finset (Fin 12))} {W : Finset (Fin 12)}
    {N : Fin 5 → Finset (Finset (Fin 12))} (c : Fin 5) (M : Finset (Finset (Fin 12))) (v : Fin 12) :
    remNeed L W (Function.update N c M) v =
      needOther L W N c v - (if ∃ e ∈ M, v ∈ e then 1 else 0) := by
  have h1 := hits_eq_hitsOther_add (N := Function.update N c M) c v
  simp only [hitsOther_update, Function.update_self] at h1
  dsimp only [remNeed, needOther]
  rw [h1, Nat.sub_sub]

private abbrev Residual (L : Finset (Finset (Fin 12)))
    (N : Fin 5 → Finset (Finset (Fin 12))) : Finset (Finset (Fin 12)) :=
  L2 L \ Finset.univ.biUnion N

private abbrev Uset (L : Finset (Finset (Fin 12))) (c3 : ↑(L3 L) → Fin 5)
    (N : Fin 5 → Finset (Finset (Fin 12))) (v : Fin 12) : Finset (Fin 5) :=
  Finset.univ.filter fun c : Fin 5 => v ∈ freeSet L c3 c ∧ ¬ ∃ e ∈ N c, v ∈ e

private lemma score_drop_absurd {L : Finset (Finset (Fin 12))} {c3 : ↑(L3 L) → Fin 5}
    {W : Finset (Fin 12)} {N N' : Fin 5 → Finset (Finset (Fin 12))}
    (hN : Pre5Match L c3 N) (hN' : Pre5Match L c3 N')
    (hmin : ∀ N'', Pre5Match L c3 N'' → scoreVal L W N ≤ scoreVal L W N'')
    (hlt : deficit6W L W N' < deficit6W L W N) : False := by
  have hsc := hmin N' hN'
  have hpsi := psiVal_le_4800 L W N'
  have htot := totEdges_lt_40 L c3 hN'
  dsimp only [scoreVal] at hsc
  omega

private lemma d3_add_hits_le_3_of_remNeed_eq_1 (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hw12 : ((L3 L).biUnion id).card = 12)
    {B5 : Finset (Fin 12)} {c3 : ↑(L3 L) → Fin 5}
    {N : Fin 5 → Finset (Finset (Fin 12))} (hN : Pre5Match L c3 N)
    {v : Fin 12} (hrem : remNeed L (Finset.univ \ B5) N v = 1) :
    v ∈ Finset.univ \ B5 ∧ 7 ≤ deg2 L v ∧ deg2 L v ≤ 9 ∧ hits N v = deg2 L v - 7 ∧
      hits N v ≤ 2 ∧ ((L3 L).filter fun b => v ∈ b).card + hits N v ≤ 3 := by
  set W := Finset.univ \ B5
  have hvW : v ∈ W := by
    by_contra hnv
    dsimp only [remNeed, req6W] at hrem; rw [if_neg hnv] at hrem; omega
  have h9 := deg2_le_9 L hsize hlin hcov hw12 v
  have h7 : 7 ≤ deg2 L v := by
    dsimp only [remNeed, req6W] at hrem; rw [if_pos hvW] at hrem; omega
  have hhits : hits N v = deg2 L v - 7 := by
    dsimp only [remNeed, req6W] at hrem; rw [if_pos hvW] at hrem; omega
  have hhits2 : hits N v ≤ 2 := by omega
  have hsum := deg2_add_S3 L hsize hlin hcov v
  have h2d3 : 2 * ((L3 L).filter fun b => v ∈ b).card ≤
      ∑ a ∈ (L3 L).filter (fun b => v ∈ b), (a.card - 1) := by
    calc 2 * ((L3 L).filter fun b => v ∈ b).card
        = ∑ _a ∈ (L3 L).filter (fun b => v ∈ b), 2 := by simp [mul_comm]
      _ ≤ ∑ a ∈ (L3 L).filter (fun b => v ∈ b), (a.card - 1) :=
          Finset.sum_le_sum fun a ha => by
            have ha3 := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2; omega
  refine ⟨hvW, h7, h9, hhits, hhits2, ?_⟩
  omega

private lemma two_le_U_card (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hw12 : ((L3 L).biUnion id).card = 12)
    {B5 : Finset (Fin 12)} {c3 : ↑(L3 L) → Fin 5}
    {N : Fin 5 → Finset (Finset (Fin 12))} (hN : Pre5Match L c3 N)
    {v : Fin 12} (hrem : remNeed L (Finset.univ \ B5) N v = 1) :
    2 ≤ (Uset L c3 N v).card := by
  obtain ⟨hvW, h7, h9, hhits, hhits2, hd3_hits⟩ :=
    d3_add_hits_le_3_of_remNeed_eq_1 L hsize hlin hcov hw12 hN hrem
  let suppCols := Finset.univ.filter fun c : Fin 5 => v ∈ supp L c3 c
  let hitCols := Finset.univ.filter fun c : Fin 5 => ∃ e ∈ N c, v ∈ e
  have hsupp_le : suppCols.card ≤ ((L3 L).filter fun b => v ∈ b).card := by
    let blks := (L3 L).filter fun b => v ∈ b
    have hsub : suppCols ⊆ blks.attach.image (fun x => c3 ⟨x.1, (Finset.mem_filter.mp x.2).1⟩) := by
      intro c hc
      obtain ⟨b, hbL3, hvb, hbc⟩ := (mem_supp_iff L c3 c v).mp (Finset.mem_filter.mp hc).2
      have hbm : b ∈ blks := Finset.mem_filter.mpr ⟨hbL3, hvb⟩
      exact Finset.mem_image.mpr ⟨⟨b, hbm⟩, Finset.mem_attach _ _, hbc⟩
    calc suppCols.card
        ≤ (blks.attach.image (fun x => c3 ⟨x.1, (Finset.mem_filter.mp x.2).1⟩)).card :=
          Finset.card_le_card hsub
      _ ≤ blks.attach.card := Finset.card_image_le
      _ = blks.card := Finset.card_attach
  have hcompl : Finset.univ \ Uset L c3 N v = suppCols ∪ hitCols := by
    ext c
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter, Finset.mem_union,
      freeSet, suppCols, hitCols]
    by_cases hs : v ∈ supp L c3 c <;> by_cases ht : ∃ e ∈ N c, v ∈ e <;> simp [hs, ht]
  have hcompl_le : (Finset.univ \ Uset L c3 N v).card ≤ 3 := by
    rw [hcompl]
    calc (suppCols ∪ hitCols).card ≤ suppCols.card + hitCols.card := Finset.card_union_le _ _
      _ ≤ ((L3 L).filter fun b => v ∈ b).card + hits N v := Nat.add_le_add_right hsupp_le _
      _ ≤ 3 := hd3_hits
  have hU_compl : (Uset L c3 N v).card + (Finset.univ \ Uset L c3 N v).card = 5 := by
    have h := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin 5)) (Uset L c3 N v)
    rw [Finset.univ_inter, Finset.card_fin] at h
    omega
  omega

private lemma insert_Ec_drop_absurd {L : Finset (Finset (Fin 12))} {c3 : ↑(L3 L) → Fin 5}
    {W : Finset (Fin 12)} {N : Fin 5 → Finset (Finset (Fin 12))}
    (hN : Pre5Match L c3 N)
    (hmin : ∀ N', Pre5Match L c3 N' → scoreVal L W N ≤ scoreVal L W N')
    (c : Fin 5) {x y : Fin 12} (hxy : x ≠ y)
    (heL2 : ({x, y} : Finset (Fin 12)) ∈ L2 L)
    (hxfree : x ∈ freeSet L c3 c) (hyfree : y ∈ freeSet L c3 c)
    (hnotOther : ∀ c' : Fin 5, c' ≠ c → ({x, y} : Finset (Fin 12)) ∉ N c')
    (hxun : ¬ ∃ e ∈ N c, x ∈ e) (hyun : ¬ ∃ e ∈ N c, y ∈ e)
    (hxneed : 1 ≤ needOther L W N c x) : False := by
  let M := insert ({x, y} : Finset (Fin 12)) (N c)
  have hMsub : M ⊆ L2 L := Finset.insert_subset_iff.mpr ⟨heL2, hN.sub c⟩
  have hMmatch : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂ := by
    intro e₁ he₁ e₂ he₂ hne
    have hdisj_xy : ∀ e ∈ N c, Disjoint ({x, y} : Finset (Fin 12)) e := fun e he => by
      rw [Finset.disjoint_left]; intro z hz hze
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hxun ⟨e, he, hze⟩
      · exact hyun ⟨e, he, hze⟩
    rcases Finset.mem_insert.mp he₁ with rfl | h1 <;> rcases Finset.mem_insert.mp he₂ with rfl | h2
    · exact absurd rfl hne
    · exact hdisj_xy e₂ h2
    · exact (hdisj_xy e₁ h1).symm
    · exact hN.match_ c e₁ h1 e₂ h2 hne
  have hMsupp : ∀ e ∈ M, Disjoint (supp L c3 c) e := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | heNc
    · rw [Finset.disjoint_right]; intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact (Finset.mem_sdiff.mp hxfree).2
      · exact (Finset.mem_sdiff.mp hyfree).2
    · exact hN.disj_supp c e heNc
  have hMdisj : ∀ c' : Fin 5, c' ≠ c → Disjoint M (N c') := by
    intro c' hc'
    rw [Finset.disjoint_left]; intro e he he'
    rcases Finset.mem_insert.mp he with rfl | heNc
    · exact hnotOther c' hc' he'
    · exact Finset.disjoint_left.mp (hN.disj_col c c' hc'.symm) heNc he'
  let N' := Function.update N c M
  have hN' := pre5Match_replace hN c M hMsub hMmatch hMsupp hMdisj
  have hle_all : ∀ v : Fin 12, remNeed L W N' v ≤ remNeed L W N v := by
    intro v
    have h1 := hits_eq_hitsOther_add (N := N) c v
    have h2 := hits_eq_hitsOther_add (N := N') c v
    dsimp only [N'] at h2
    simp only [hitsOther_update, Function.update_self] at h2
    have hsub : (if ∃ e ∈ N c, v ∈ e then 1 else 0) ≤ (if ∃ e ∈ M, v ∈ e then 1 else 0) := by
      split_ifs with h1' h2'
      · exact le_rfl
      · exfalso; obtain ⟨e, he, hve⟩ := h1'; exact h2' ⟨e, Finset.mem_insert_of_mem he, hve⟩
      · exact Nat.zero_le 1
      · exact le_rfl
    dsimp only [remNeed, N']
    omega
  have hx_lt : remNeed L W N' x < remNeed L W N x := by
    have h1 := remNeed_update_eq (L := L) (W := W) (N := N) c M x
    have h2 := hits_eq_hitsOther_add (N := N) c x
    have hxrem : remNeed L W N x = needOther L W N c x := by
      dsimp only [remNeed, needOther]
      rw [h2, if_neg hxun, Nat.add_zero]
    rw [h1, if_pos ⟨{x, y}, Finset.mem_insert_self _ _, by simp⟩, hxrem]
    omega
  have hdef_lt : deficit6W L W N' < deficit6W L W N :=
    Finset.sum_lt_sum (fun v _ => hle_all v) ⟨x, Finset.mem_univ x, hx_lt⟩
  exact score_drop_absurd hN hN' hmin hdef_lt

private lemma need_of_tight_outside (L : Finset (Finset (Fin 12)))
    {c3 : ↑(L3 L) → Fin 5} {N : Fin 5 → Finset (Finset (Fin 12))}
    (hN : Pre5Match L c3 N) {P : Finset (Fin 12)} {x : Fin 12}
    (hx : x ∈ tightSet L N) (hxP : x ∉ P) :
    remNeed L (Finset.univ \ P) N x = 1 := by
  have hd := (Finset.mem_filter.mp hx).2
  have hs := remDeg_add_hits hN x
  have hxW : x ∈ Finset.univ \ P := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxP⟩
  dsimp only [remNeed, req6W]
  rw [if_pos hxW]
  omega

private lemma tight_unused_disjoint (L : Finset (Finset (Fin 12)))
    {c3 : ↑(L3 L) → Fin 5} {N : Fin 5 → Finset (Finset (Fin 12))}
    (hN : Pre5Match L c3 N) {P : Finset (Fin 12)}
    (hmin : ∀ N', Pre5Match L c3 N' →
      scoreVal L (Finset.univ \ P) N ≤ scoreVal L (Finset.univ \ P) N')
    {x y : Fin 12} (hx : x ∈ tightSet L N) (hxP : x ∉ P)
    (hxy : x ≠ y) (he : ({x, y} : Finset (Fin 12)) ∈ Residual L N) :
    Disjoint (Uset L c3 N x) (Uset L c3 N y) := by
  refine Finset.disjoint_left.mpr fun c hcx hcy => ?_
  obtain ⟨hxf, hxu⟩ := (Finset.mem_filter.mp hcx).2
  obtain ⟨hyf, hyu⟩ := (Finset.mem_filter.mp hcy).2
  have hr := need_of_tight_outside L hN hx hxP
  have hneed : 1 ≤ needOther L (Finset.univ \ P) N c x := by
    have hs := hits_eq_hitsOther_add (N := N) c x
    rw [if_neg hxu, Nat.add_zero] at hs
    unfold remNeed at hr
    unfold needOther
    rw [hs] at hr
    omega
  obtain ⟨heL, heN⟩ := Finset.mem_sdiff.mp he
  exact insert_Ec_drop_absurd hN hmin c hxy heL hxf hyf
    (fun d _ hed => heN (Finset.mem_biUnion.mpr ⟨d, Finset.mem_univ _, hed⟩))
    hxu hyu hneed

private lemma tight_five_unused (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {c3 : ↑(L3 L) → Fin 5} {N : Fin 5 → Finset (Finset (Fin 12))}
    (hN : Pre5Match L c3 N) {P : Finset (Fin 12)} (hPL : P ∈ L) (hP5 : P.card = 5)
    {x : Fin 12} (hx : x ∈ tightSet L N) (hxP : x ∈ P) :
    4 ≤ (Uset L c3 N x).card := by
  have hx7 := (Finset.mem_filter.mp hx).2
  have hdeg := deg2_le_7_of_mem_five L hsize hlin hcov hPL hP5 hxP
  have hsum := remDeg_add_hits hN x
  have h7 : deg2 L x = 7 := by omega
  have hhit : hits N x = 0 := by omega
  have hnohit (c : Fin 5) : ¬ ∃ e ∈ N c, x ∈ e := by
    intro hex
    have hc : c ∈ Finset.univ.filter (fun c : Fin 5 => ∃ e ∈ N c, x ∈ e) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex⟩
    have hpos : 0 < hits N x := Finset.card_pos.mpr ⟨c, hc⟩
    omega
  have hPL3 : P ∈ L3 L := Finset.mem_filter.mpr ⟨hPL, by omega⟩
  let S := (L3 L).filter fun b => x ∈ b
  have hPS : P ∈ S := Finset.mem_filter.mpr ⟨hPL3, hxP⟩
  have hs := deg2_add_S3 L hsize hlin hcov x
  have hS : S = {P} := by
    ext b
    simp only [Finset.mem_singleton]
    constructor
    · intro hb
      by_contra hne
      have hbS : b ∈ S.erase P := Finset.mem_erase.mpr ⟨hne, hb⟩
      have hb3 := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
      have hsplit := Finset.add_sum_erase S (fun a => a.card - 1) hPS
      have hbound : b.card - 1 ≤ ∑ a ∈ S.erase P, (a.card - 1) :=
        Finset.single_le_sum (fun a _ => Nat.zero_le (a.card - 1)) hbS
      change deg2 L x + (∑ a ∈ S, (a.card - 1)) = 11 at hs
      omega
    · rintro rfl
      exact hPS
  have hsub : Finset.univ.erase (c3 ⟨P, hPL3⟩) ⊆ Uset L c3 N x := by
    intro c hc
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hnohit c⟩
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => ?_⟩
    obtain ⟨b, hb, hxb, hbc⟩ := (mem_supp_iff L c3 c x).mp h
    have hbm : b ∈ S := Finset.mem_filter.mpr ⟨hb, hxb⟩
    rw [hS, Finset.mem_singleton] at hbm
    subst b
    exact Finset.ne_of_mem_erase hc hbc.symm
  have h := Finset.card_le_card hsub
  have hc := Finset.card_erase_add_one (Finset.mem_univ (c3 ⟨P, hPL3⟩))
  rw [Finset.card_fin] at hc
  omega

private lemma tight_edge_avoids_five (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hw12 : ((L3 L).biUnion id).card = 12)
    {c3 : ↑(L3 L) → Fin 5} {N : Fin 5 → Finset (Finset (Fin 12))}
    (hN : Pre5Match L c3 N) {P : Finset (Fin 12)} (hPL : P ∈ L) (hP5 : P.card = 5)
    (hmin : ∀ N', Pre5Match L c3 N' →
      scoreVal L (Finset.univ \ P) N ≤ scoreVal L (Finset.univ \ P) N')
    {x y : Fin 12} (hx : x ∈ tightSet L N) (hy : y ∈ tightSet L N)
    (hxy : x ≠ y) (he : ({x, y} : Finset (Fin 12)) ∈ Residual L N) : x ∉ P := by
  intro hxP
  by_cases hyP : y ∈ P
  · exact indep_L2_of_block L hlin hPL (by omega) _ (Finset.mem_sdiff.mp he).1
      (by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption)
  · have hd := tight_unused_disjoint L hN hmin hy hyP hxy.symm
      (by simpa only [Finset.pair_comm y x] using he)
    have h4 := tight_five_unused L hsize hlin hcov hN hPL hP5 hx hxP
    have h2 := two_le_U_card L hsize hlin hcov hw12 hN (need_of_tight_outside L hN hy hyP)
    have hu := Finset.card_le_card (Finset.subset_univ (Uset L c3 N y ∪ Uset L c3 N x))
    rw [Finset.card_union_of_disjoint hd, Finset.card_fin] at hu
    omega

private lemma no_tight_triangle (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hw12 : ((L3 L).biUnion id).card = 12)
    {c3 : ↑(L3 L) → Fin 5} {N : Fin 5 → Finset (Finset (Fin 12))}
    (hN : Pre5Match L c3 N) {P : Finset (Fin 12)} (hPL : P ∈ L) (hP5 : P.card = 5)
    (hmin : ∀ N', Pre5Match L c3 N' →
      scoreVal L (Finset.univ \ P) N ≤ scoreVal L (Finset.univ \ P) N')
    {x y z : Fin 12} (hx : x ∈ tightSet L N) (hy : y ∈ tightSet L N) (hz : z ∈ tightSet L N)
    (hxy : ({x, y} : Finset (Fin 12)) ∈ Residual L N)
    (hyz : ({y, z} : Finset (Fin 12)) ∈ Residual L N)
    (hxz : ({x, z} : Finset (Fin 12)) ∈ Residual L N) : False := by
  have ne_of_res {u v : Fin 12} (h : ({u, v} : Finset (Fin 12)) ∈ Residual L N) : u ≠ v := by
    intro huv
    subst v
    have he := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).2
    simp at he
  have hnx := tight_edge_avoids_five L hsize hlin hcov hw12 hN hPL hP5 hmin hx hy (ne_of_res hxy) hxy
  have hny := tight_edge_avoids_five L hsize hlin hcov hw12 hN hPL hP5 hmin hy hz (ne_of_res hyz) hyz
  have hnz := tight_edge_avoids_five L hsize hlin hcov hw12 hN hPL hP5 hmin hz hx (ne_of_res hxz).symm
    (by simpa only [Finset.pair_comm z x] using hxz)
  have dxy := tight_unused_disjoint L hN hmin hx hnx (ne_of_res hxy) hxy
  have dxz := tight_unused_disjoint L hN hmin hx hnx (ne_of_res hxz) hxz
  have dyz := tight_unused_disjoint L hN hmin hy hny (ne_of_res hyz) hyz
  have d : Disjoint (Uset L c3 N x ∪ Uset L c3 N y) (Uset L c3 N z) := by
    rw [Finset.disjoint_left]
    intro c hc hz'
    rcases Finset.mem_union.mp hc with h | h
    · exact Finset.disjoint_left.mp dxz h hz'
    · exact Finset.disjoint_left.mp dyz h hz'
  have hu := Finset.card_le_card
    (Finset.subset_univ ((Uset L c3 N x ∪ Uset L c3 N y) ∪ Uset L c3 N z))
  rw [Finset.card_union_of_disjoint d, Finset.card_union_of_disjoint dxy, Finset.card_fin] at hu
  have h2 (v : Fin 12) (hv : v ∈ tightSet L N) (hnv : v ∉ P) : 2 ≤ (Uset L c3 N v).card :=
    two_le_U_card L hsize hlin hcov hw12 hN (need_of_tight_outside L hN hv hnv)
  have := h2 x hx hnx
  have := h2 y hy hny
  have := h2 z hz hnz
  omega

private lemma cycle_witness_outside_fives (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hw12 : ((L3 L).biUnion id).card = 12)
    {c3 : ↑(L3 L) → Fin 5} {N : Fin 5 → Finset (Finset (Fin 12))}
    (hN : Pre5Match L c3 N) {P : Finset (Fin 12)} (hPL : P ∈ L) (hP5 : P.card = 5)
    (hmin : ∀ N', Pre5Match L c3 N' →
      scoreVal L (Finset.univ \ P) N ≤ scoreVal L (Finset.univ \ P) N')
    {B : Finset (Fin 12)} (hBT : B ⊆ tightSet L N)
    (hBdeg : ∀ x ∈ B, 2 ≤ ((Residual L N).filter fun e => x ∈ e ∧ e ⊆ B).card)
    (Q : Finset (Fin 12)) (hQL : Q ∈ L) (hQ5 : Q.card = 5) : Disjoint B Q := by
  refine Finset.disjoint_left.mpr fun x hx hxQ => ?_
  obtain ⟨e, he⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (hBdeg x hx))
  obtain ⟨heR, hxe, heB⟩ := Finset.mem_filter.mp he
  have he2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp heR).1).2
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp he2
  have hp (x y : Fin 12) (hxy : x ≠ y) (hxe : ({x, y} : Finset (Fin 12)) ∈ Residual L N)
      (hxB : x ∈ B) (hyB : y ∈ B) (hxQ : x ∈ Q) : False := by
    have hyP := tight_edge_avoids_five L hsize hlin hcov hw12 hN hPL hP5 hmin
      (hBT hyB) (hBT hxB) hxy.symm (by simpa only [Finset.pair_comm y x] using hxe)
    have hd := tight_unused_disjoint L hN hmin (hBT hyB) hyP hxy.symm
      (by simpa only [Finset.pair_comm y x] using hxe)
    have ha := tight_five_unused L hsize hlin hcov hN hQL hQ5 (hBT hxB) hxQ
    have hb := two_le_U_card L hsize hlin hcov hw12 hN
      (need_of_tight_outside L hN (hBT hyB) hyP)
    have hcard := Finset.card_le_card (Finset.subset_univ (Uset L c3 N y ∪ Uset L c3 N x))
    rw [Finset.card_union_of_disjoint hd, Finset.card_fin] at hcard
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton] at hxe
  rcases hxe with hxu | hxv
  · subst x
    exact hp u v huv heR hx (heB (by simp)) hxQ
  · subst x
    exact hp v u huv.symm (by simpa only [Finset.pair_comm v u] using heR) hx (heB (by simp)) hxQ

private lemma card_four_of_triangle_free_obstruction (E : Finset (Finset (Fin 12)))
    (hE2 : ∀ e ∈ E, e.card = 2) {B : Finset (Fin 12)} (hB : B.Nonempty)
    (hdeg : ∀ x ∈ B, 2 ≤ (E.filter fun e => x ∈ e ∧ e ⊆ B).card)
    (htriangle : ∀ x y z, x ∈ B → y ∈ B → z ∈ B →
      ({x, y} : Finset (Fin 12)) ∈ E → ({y, z} : Finset (Fin 12)) ∈ E →
      ({x, z} : Finset (Fin 12)) ∈ E → False) : 4 ≤ B.card := by
  by_contra hlt
  obtain ⟨x, hx⟩ := hB
  have choose_two (u : Fin 12) (hu : u ∈ B) :
      ∃ v ∈ B, ∃ w ∈ B, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
        ({u, v} : Finset (Fin 12)) ∈ E ∧ ({u, w} : Finset (Fin 12)) ∈ E := by
    let S := E.filter fun e => u ∈ e ∧ e ⊆ B
    obtain ⟨e, he⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (hdeg u hu))
    have he' : e ∈ S := he
    have hposs : 0 < (S.erase e).card := by
      have hc := Finset.card_erase_add_one he'
      have hd := hdeg u hu
      change 2 ≤ S.card at hd
      omega
    obtain ⟨f, hf⟩ := Finset.card_pos.mp hposs
    have hf' : f ∈ S := Finset.mem_of_mem_erase hf
    have present (a : Finset (Fin 12)) (ha : a ∈ S) :
        ∃ t ∈ B, u ≠ t ∧ a = {u, t} ∧ ({u, t} : Finset (Fin 12)) ∈ E := by
      obtain ⟨haE, hua, hab⟩ := Finset.mem_filter.mp ha
      obtain ⟨a₁, a₂, hn, rfl⟩ := Finset.card_eq_two.mp (hE2 a haE)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hua
      rcases hua with h₁ | h₂
      · subst u
        exact ⟨a₂, hab (by simp), hn, rfl, haE⟩
      · subst u
        exact ⟨a₁, hab (by simp), hn.symm, Finset.pair_comm _ _,
          by simpa only [Finset.pair_comm a₂ a₁] using haE⟩
    obtain ⟨v, hv, huv, hev, hvE⟩ := present e he'
    obtain ⟨w, hw, huw, hfw, hwE⟩ := present f hf'
    have hvw : v ≠ w := by
      intro h
      subst w
      exact Finset.ne_of_mem_erase hf (hfw.trans hev.symm)
    exact ⟨v, hv, w, hw, huv, huw, hvw, hvE, hwE⟩
  obtain ⟨y, hy, z, hz, hxy, hxz, hyz, hxyE, hxzE⟩ := choose_two x hx
  have heq : ({x, y, z} : Finset (Fin 12)) = B := by
    apply Finset.eq_of_subset_of_card_le
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl <;> assumption
    · have hc : ({x, y, z} : Finset (Fin 12)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz]
      omega
  obtain ⟨v, hv, w, hw, hyv, hyw, hvw, hyvE, hywE⟩ := choose_two y hy
  have hv' : v = x ∨ v = z := by
    rw [← heq] at hv
    simpa only [Finset.mem_insert, Finset.mem_singleton, hyv.symm, false_or] using hv
  have hw' : w = x ∨ w = z := by
    rw [← heq] at hw
    simpa only [Finset.mem_insert, Finset.mem_singleton, hyw.symm, false_or] using hw
  have hyzE : ({y, z} : Finset (Fin 12)) ∈ E := by
    rcases hv' with rfl | rfl
    · rcases hw' with rfl | rfl
      · exact (hvw rfl).elim
      · exact hywE
    · exact hyvE
  exact htriangle x y z hx hy hz hxyE hyzE hxzE

end E19H3R1H2Proof

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1

open Finset E19H3R1H2Proof
open scoped Classical

/-- A residual obstruction after the five-color matching step with residual degree at least eight. -/
def H1 : Prop := ∀ (L : Finset (Finset (Fin 12))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∀ b ∈ L, b.card ≤ 5) →
    (L.filter fun b => b.card = 5).card ≤ 2 →
    36 ≤ L.card →
    5 ≤ (L3 L).card →
    (L3 L).card ≤ 11 →
    ((L3 L).biUnion id).card = 12 →
    (¬ ∃ c4 : ↑(L3 L) → Fin 4,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c4 A ≠ c4 B) →
    ∀ (B5 : Finset (Fin 12)), B5 ∈ L → B5.card = 5 →
    ∀ (c3 : ↑(L3 L) → Fin 5),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
    ∀ (N : Fin 5 → Finset (Finset (Fin 12))), Pre5Match L c3 N →
    (∀ N', Pre5Match L c3 N' → scoreVal L (Finset.univ \ B5) N ≤ scoreVal L (Finset.univ \ B5) N') →
    (∃ v, 8 ≤ remDeg L N v) →
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- A residual obstruction after the five-color matching step. -/
def H2 : Prop := ∀ (L : Finset (Finset (Fin 12))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∀ b ∈ L, b.card ≤ 5) →
    (L.filter fun b => b.card = 5).card = 1 →
    36 ≤ L.card →
    5 ≤ (L3 L).card →
    (L3 L).card ≤ 11 →
    ((L3 L).biUnion id).card = 12 →
    (¬ ∃ c4 : ↑(L3 L) → Fin 4,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c4 A ≠ c4 B) →
    ∀ (B5 : Finset (Fin 12)), B5 ∈ L → B5.card = 5 →
    ∀ (c3 : ↑(L3 L) → Fin 5),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
    ∀ (N : Fin 5 → Finset (Finset (Fin 12))), Pre5Match L c3 N →
    (∀ N', Pre5Match L c3 N' → scoreVal L (Finset.univ \ B5) N ≤ scoreVal L (Finset.univ \ B5) N') →
    (∀ v, remNeed L (Finset.univ \ B5) N v ≤ 1) →
    (∀ v, remDeg L N v ≤ 7) →
    (∃ B : Finset (Fin 12), 4 ≤ B.card ∧ B ⊆ tightSet L N ∧ Disjoint B B5 ∧
      (∀ x y z, x ∈ B → y ∈ B → z ∈ B →
        ({x, y} : Finset (Fin 12)) ∈ Residual L N → ({y, z} : Finset (Fin 12)) ∈ Residual L N →
        ({x, z} : Finset (Fin 12)) ∈ Residual L N → False) ∧
      ∀ x ∈ B, 2 ≤ ((Residual L N).filter fun e => x ∈ e ∧ e ⊆ B).card) →
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H2 := by
  intro hHigh hHard L hsize hlin hcov hle5 hex5 hn5 h36 hm5 hm11 hw12 hno4 h5col _
  obtain ⟨B5, hB5L, hB5c⟩ := hex5
  obtain ⟨c3, hc3⟩ := h5col
  have hB5L3 : B5 ∈ L3 L := Finset.mem_filter.mpr ⟨hB5L, by omega⟩
  obtain ⟨N, hN, hmin⟩ := exists_min_score_Pre5Match L c3 (Finset.univ \ B5)
  by_cases hHighDeg : ∃ v, 8 ≤ remDeg L N v
  · exact hHigh L hsize hlin hcov hle5 hn5 h36 hm5 hm11 hw12 hno4
      B5 hB5L hB5c c3 hc3 N hN hmin hHighDeg
  have hdeg (v : Fin 12) : remDeg L N v ≤ 7 := by
    by_contra hn
    exact hHighDeg ⟨v, by omega⟩
  have hrem1 (v : Fin 12) : remNeed L (Finset.univ \ B5) N v ≤ 1 := by
    have hsum := remDeg_add_hits hN v
    have hd := hdeg v
    dsimp only [remNeed, req6W]
    split_ifs <;> omega
  by_cases hbad : ∃ B : Finset (Fin 12), B.Nonempty ∧ B ⊆ tightSet L N ∧
      ∀ x ∈ B, 2 ≤ ((Residual L N).filter fun e => x ∈ e ∧ e ⊆ B).card
  · obtain ⟨B, hBne, hBT, hBdeg⟩ := hbad
    have htriangle (x y z : Fin 12) (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ B) :
        ({x, y} : Finset (Fin 12)) ∈ Residual L N →
        ({y, z} : Finset (Fin 12)) ∈ Residual L N →
        ({x, z} : Finset (Fin 12)) ∈ Residual L N → False :=
      no_tight_triangle L hsize hlin hcov hw12 hN hB5L hB5c hmin (hBT hx) (hBT hy) (hBT hz)
    have h2E (e : Finset (Fin 12)) (he : e ∈ Residual L N) : e.card = 2 :=
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).2
    have hB4 := card_four_of_triangle_free_obstruction (Residual L N) h2E hBne hBdeg htriangle
    have hdisj := cycle_witness_outside_fives L hsize hlin hcov hw12 hN hB5L hB5c hmin hBT hBdeg
    have hB5_unique : (L.filter fun b => b.card = 5).card = 1 := by
      have hb5 : B5 ∈ L.filter (fun b => b.card = 5) := Finset.mem_filter.mpr ⟨hB5L, hB5c⟩
      have hpos := Finset.card_pos.mpr ⟨B5, hb5⟩
      by_contra hne
      have hex : 0 < ((L.filter fun b => b.card = 5).erase B5).card := by
        have := Finset.card_erase_add_one hb5
        omega
      obtain ⟨Q, hQ⟩ := Finset.card_pos.mp hex
      have hQB5 := Finset.ne_of_mem_erase hQ
      obtain ⟨hQL, hQ5⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_erase hQ)
      have hc := Finset.card_union_add_card_inter B5 Q
      have hi := hlin B5 hB5L Q hQL hQB5.symm
      have hdisj' : Disjoint B (B5 ∪ Q) := Finset.disjoint_left.mpr fun v hv h => by
        rcases Finset.mem_union.mp h with h | h
        · exact Finset.disjoint_left.mp (hdisj B5 hB5L hB5c) hv h
        · exact Finset.disjoint_left.mp (hdisj Q hQL hQ5) hv h
      have hu := Finset.card_le_card (Finset.subset_univ (B ∪ (B5 ∪ Q)))
      rw [Finset.card_union_of_disjoint hdisj', Finset.card_fin] at hu
      omega
    exact hHard L hsize hlin hcov hle5 hB5_unique h36 hm5 hm11 hw12 hno4 B5 hB5L hB5c
      c3 hc3 N hN hmin hrem1 hdeg ⟨B, hB4, hBT, hdisj B5 hB5L hB5c, htriangle, hBdeg⟩
  refine E19H3R1Analytic.color_of_match_absorb_fournier_12 L hsize 5 (by decide) c3 N hc3 hN.match_
    ?_ (fun v => by change 5 + remDeg L N v ≤ 12; have := hdeg v; omega) ?_
  · intro A e he
    exact Finset.disjoint_left.mpr fun v hvA hve =>
      Finset.disjoint_left.mp (hN.disj_supp (c3 A) e he)
        ((mem_supp_iff L c3 (c3 A) v).mpr ⟨A.1, A.2, hvA, rfl⟩) hve
  · intro B hBT hBne
    by_contra h
    push Not at h
    exact hbad ⟨B, hBne, hBT, fun x hx => by
      have hc := h x hx
      change 1 < ((Residual L N).filter fun e => x ∈ e ∧ e ⊆ B).card at hc
      exact hc⟩

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1

end
