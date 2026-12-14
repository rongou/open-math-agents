import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1

-- Reused by lts-wiki: OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 states the same proposition as OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2,
-- solved in proofs/Erdos19.erdos_19.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.lean (LTS 3a94032). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a940323db2da627117089ffd0895be86517d379/proofs/Erdos19.erdos_19.R1.H1.R1.H1.R1.H3.R1.H4.R1.H2.lean (via LTS Wiki)

-- Credit: @MBimrose

/-!
Thirteen colors for the three high points case.

Counting and the two-color interchange argument are adapted from the merged
proofs/Erdos19.erdos_19.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.lean (Apache-2.0).

In a minimal counterexample every pair meets a high point. The triples use at least
eight incidences with the three high points, so two centers have degree nine and the
remaining center has degree at most ten. Give distinct colors to the triples on the
ten low points, and distinct colors to the other triples and high-high pairs, using
Hall to combine the two assignments. Extend across the high-low pairs one center at
a time, treating the possible degree-ten center first.
-/

section

open Finset
open scoped Classical

namespace E19ThreeCenters

abbrev Block := Finset (Fin 13)
abbrev Space := Finset Block

structure IsLinSpace (L : Space) : Prop where
  hcard : ∀ a ∈ L, 2 ≤ a.card
  hinter : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1
  hcover : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e

def IsProper (S : Space) (k : ℕ) (c : Block → Fin k) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b

def Colorable (S : Space) (k : ℕ) : Prop :=
  ∃ c : Block → Fin k, IsProper S k c

def inc (S : Space) (v : Fin 13) : Space := S.filter (fun b => v ∈ b)
def deg (S : Space) (v : Fin 13) : ℕ := (inc S v).card
def bdeg (S : Space) (a : Block) : ℕ :=
  ((S.erase a).filter fun b => (a ∩ b).Nonempty).card
def L3 (S : Space) : Space := S.filter (fun b => 3 ≤ b.card)
def E2 (S : Space) : Space := S.filter (fun b => b.card = 2)

lemma pair_eq_block_of_card_le_one {S : Space}
    (hinter : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1)
    {i j : Fin 13} (hij : i ≠ j) {a b : Block} (ha : a ∈ S) (hb : b ∈ S)
    (hai : i ∈ a) (haj : j ∈ a) (hbi : i ∈ b) (hbj : j ∈ b) : a = b := by
  by_contra hne
  have h1 := hinter a ha b hb hne
  have hsub : ({i, j} : Block) ⊆ a ∩ b := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact mem_inter.mpr ⟨by assumption, by assumption⟩
  have h2 : 2 ≤ (a ∩ b).card := by
    have : ({i, j} : Block).card = 2 := card_pair hij
    exact this ▸ card_le_card hsub
  omega

lemma unique_block_of_pair {L : Space} (hL : IsLinSpace L) {i j : Fin 13} (hij : i ≠ j)
    {a b : Block} (ha : a ∈ L) (hb : b ∈ L)
    (hai : i ∈ a) (haj : j ∈ a) (hbi : i ∈ b) (hbj : j ∈ b) : a = b :=
  pair_eq_block_of_card_le_one hL.hinter hij ha hb hai haj hbi hbj

lemma biUnion_inc_erase {L : Space} (hL : IsLinSpace L) (v : Fin 13) :
    (inc L v).biUnion (fun b => b.erase v) = univ.erase v := by
  ext w
  simp only [mem_biUnion, inc, mem_filter, mem_erase, mem_univ, and_true]
  constructor
  · rintro ⟨_, _, hwv, _⟩; exact hwv
  · intro hwv
    obtain ⟨e, heL, hve, hwe⟩ := hL.hcover v w hwv.symm
    exact ⟨e, ⟨heL, hve⟩, hwv, hwe⟩

lemma pairwiseDisjoint_inc_erase {S : Space}
    (hinter : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1) (v : Fin 13) :
    Set.PairwiseDisjoint (inc S v : Set Block) (fun b => b.erase v) := by
  intro a ha b hb hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro w hwa hwb
  simp only [mem_coe, inc, mem_filter] at ha hb
  rw [mem_erase] at hwa hwb
  exact hne (pair_eq_block_of_card_le_one hinter hwa.1.symm ha.1 hb.1 ha.2 hwa.2 hb.2 hwb.2)

lemma sum_inc_card_sub_one_eq_12 {L : Space} (hL : IsLinSpace L) (v : Fin 13) :
    ∑ b ∈ inc L v, (b.card - 1) = 12 := by
  have h1 : ∑ b ∈ inc L v, (b.erase v).card = ((inc L v).biUnion (fun b => b.erase v)).card :=
    (card_biUnion (pairwiseDisjoint_inc_erase hL.hinter v)).symm
  rw [biUnion_inc_erase hL v, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin] at h1
  have h2 : ∀ b ∈ inc L v, (b.erase v).card = b.card - 1 := fun b hb =>
    card_erase_of_mem (mem_filter.mp hb).2
  rw [sum_congr rfl h2] at h1
  exact h1

lemma sum_inc_card_sub_one_le_12 {S : Space}
    (hinter : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1) (v : Fin 13) :
    ∑ b ∈ inc S v, (b.card - 1) ≤ 12 := by
  have h1 : ∑ b ∈ inc S v, (b.erase v).card = ((inc S v).biUnion (fun b => b.erase v)).card :=
    (card_biUnion (pairwiseDisjoint_inc_erase hinter v)).symm
  have h2 : ∀ b ∈ inc S v, (b.erase v).card = b.card - 1 := fun b hb =>
    card_erase_of_mem (mem_filter.mp hb).2
  rw [sum_congr rfl h2] at h1
  rw [h1]
  have hsub : (inc S v).biUnion (fun b => b.erase v) ⊆ univ.erase v := by
    intro w hw
    rw [mem_biUnion] at hw
    obtain ⟨b, _, hwb⟩ := hw
    exact mem_erase.mpr ⟨(mem_erase.mp hwb).1, mem_univ w⟩
  calc ((inc S v).biUnion (fun b => b.erase v)).card
      ≤ (univ.erase v).card := card_le_card hsub
    _ = 12 := by rw [card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]

lemma sum_pairs_eq_156 {L : Space} (hL : IsLinSpace L) :
    ∑ b ∈ L, b.card * (b.card - 1) = 156 := by
  have h1 : ∑ v : Fin 13, ∑ b ∈ inc L v, (b.card - 1) = 156 := by
    simp_rw [sum_inc_card_sub_one_eq_12 hL]
    simp
  rw [← h1]
  trans ∑ v : Fin 13, ∑ b ∈ L, (if v ∈ b then b.card - 1 else 0)
  · rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, smul_eq_mul]
  · refine sum_congr rfl fun v _ => ?_
    rw [inc, sum_filter]

lemma bdeg_le_sum_deg_sub_one {S : Space} (a : Block) (ha : a ∈ S) :
    bdeg S a ≤ ∑ v ∈ a, (deg S v - 1) := by
  have hsub : (S.erase a).filter (fun b => (a ∩ b).Nonempty) ⊆
      a.biUnion (fun v => (inc S v).erase a) := by
    intro b hb
    rw [mem_filter, mem_erase] at hb
    obtain ⟨v, hv⟩ := hb.2
    rw [mem_inter] at hv
    rw [mem_biUnion]
    exact ⟨v, hv.1, mem_erase.mpr ⟨hb.1.1, mem_filter.mpr ⟨hb.1.2, hv.2⟩⟩⟩
  calc bdeg S a
      ≤ (a.biUnion (fun v => (inc S v).erase a)).card := card_le_card hsub
    _ ≤ ∑ v ∈ a, ((inc S v).erase a).card := card_biUnion_le
    _ = ∑ v ∈ a, (deg S v - 1) := by
        refine sum_congr rfl fun v hv => ?_
        rw [deg, card_erase_of_mem (show a ∈ inc S v from mem_filter.mpr ⟨ha, hv⟩)]

lemma deg_eq_E2_add_L3 {S : Space} (h2 : ∀ b ∈ S, 2 ≤ b.card) (v : Fin 13) :
    deg S v = deg (E2 S) v + deg (L3 S) v := by
  have hdisj : Disjoint (inc (E2 S) v) (inc (L3 S) v) := by
    rw [disjoint_left]; intro b hb1 hb2
    have h1 := (mem_filter.mp (mem_filter.mp hb1).1).2
    have h3 := (mem_filter.mp (mem_filter.mp hb2).1).2
    omega
  have hun : inc (E2 S) v ∪ inc (L3 S) v = inc S v := by
    ext b; simp only [mem_union, inc, E2, L3, mem_filter]
    constructor
    · rintro (⟨⟨h, _⟩, hv⟩ | ⟨⟨h, _⟩, hv⟩) <;> exact ⟨h, hv⟩
    · rintro ⟨hb, hv⟩; have := h2 b hb; by_cases h : b.card = 2
      · exact Or.inl ⟨⟨hb, h⟩, hv⟩
      · exact Or.inr ⟨⟨hb, by omega⟩, hv⟩
  rw [deg, deg, deg, ← card_union_of_disjoint hdisj, hun]

lemma deg_E2_add_two_L3_le_12 {S : Space} (h2 : ∀ b ∈ S, 2 ≤ b.card)
    (hinter : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1) (v : Fin 13) :
    deg (E2 S) v + 2 * deg (L3 S) v ≤ 12 := by
  have h12 := sum_inc_card_sub_one_le_12 hinter v
  have hdisj : Disjoint (inc (E2 S) v) (inc (L3 S) v) := by
    rw [disjoint_left]; intro b hb1 hb2
    have h1 := (mem_filter.mp (mem_filter.mp hb1).1).2
    have h3 := (mem_filter.mp (mem_filter.mp hb2).1).2
    omega
  have hun : inc (E2 S) v ∪ inc (L3 S) v = inc S v := by
    ext b; simp only [mem_union, inc, E2, L3, mem_filter]
    constructor
    · rintro (⟨⟨h, _⟩, hv⟩ | ⟨⟨h, _⟩, hv⟩) <;> exact ⟨h, hv⟩
    · rintro ⟨hb, hv⟩; have := h2 b hb; by_cases h : b.card = 2
      · exact Or.inl ⟨⟨hb, h⟩, hv⟩
      · exact Or.inr ⟨⟨hb, by omega⟩, hv⟩
  rw [← hun, sum_union hdisj] at h12
  have he2 : deg (E2 S) v ≤ ∑ b ∈ inc (E2 S) v, (b.card - 1) := by
    calc deg (E2 S) v = ∑ _b ∈ inc (E2 S) v, 1 := by rw [deg, sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ b ∈ inc (E2 S) v, (b.card - 1) := sum_le_sum fun b hb => by
          have := (mem_filter.mp (mem_filter.mp hb).1).2; omega
  have hl3 : 2 * deg (L3 S) v ≤ ∑ b ∈ inc (L3 S) v, (b.card - 1) := by
    calc 2 * deg (L3 S) v = ∑ _b ∈ inc (L3 S) v, 2 := by
          rw [deg, sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ b ∈ inc (L3 S) v, (b.card - 1) := sum_le_sum fun b hb => by
          have := (mem_filter.mp (mem_filter.mp hb).1).2; omega
  omega

lemma deg_add_deg_L3_le_twelve {S : Space} (h2 : ∀ b ∈ S, 2 ≤ b.card)
    (hinter : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1) (v : Fin 13) :
    deg S v + deg (L3 S) v ≤ 12 := by
  have h1 := deg_eq_E2_add_L3 h2 v
  have h2' := deg_E2_add_two_L3_le_12 h2 hinter v
  omega

private lemma total_bound {L : Space} (hL : IsLinSpace L)
    (hm : 20 ≤ (L3 L).card) (hs : ∀ b ∈ L, b.card ≤ 3) : L.card ≤ 38 := by
  have h := sum_pairs_eq_156 hL
  have heq : ∀ b ∈ L, b.card * (b.card - 1) = 2 + (if 3 ≤ b.card then 4 else 0) := by
    intro b hb
    have := hL.hcard b hb
    have := hs b hb
    interval_cases b.card <;> decide
  rw [sum_congr rfl heq, sum_add_distrib] at h
  simp [sum_ite, L3] at h hm
  omega

lemma sum_pairs_in_subset {S : Space}
    (hinter : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1) (Q : Block) :
    ∑ b ∈ S, (b ∩ Q).card * ((b ∩ Q).card - 1) ≤ Q.card * (Q.card - 1) := by
  have h1 : ∀ v ∈ Q, ∑ b ∈ inc S v, ((b ∩ Q).card - 1) ≤ Q.card - 1 := by
    intro v hv
    have hdisj : Set.PairwiseDisjoint (inc S v : Set Block) (fun b => (b ∩ Q).erase v) := by
      intro a ha b hb hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro w hwa hwb
      simp only [mem_coe, inc, mem_filter] at ha hb
      rw [mem_erase, mem_inter] at hwa hwb
      exact hne (pair_eq_block_of_card_le_one hinter hwa.1.symm ha.1 hb.1 ha.2 hwa.2.1 hb.2 hwb.2.1)
    have hcard : ∑ b ∈ inc S v, ((b ∩ Q).erase v).card =
        ((inc S v).biUnion (fun b => (b ∩ Q).erase v)).card :=
      (card_biUnion hdisj).symm
    have heq : ∀ b ∈ inc S v, ((b ∩ Q).erase v).card = (b ∩ Q).card - 1 := fun b hb =>
      card_erase_of_mem (mem_inter.mpr ⟨(mem_filter.mp hb).2, hv⟩)
    rw [sum_congr rfl heq] at hcard
    rw [hcard]
    have hsub : (inc S v).biUnion (fun b => (b ∩ Q).erase v) ⊆ Q.erase v := by
      intro w hw
      rw [mem_biUnion] at hw
      obtain ⟨b, _, hwb⟩ := hw
      rw [mem_erase, mem_inter] at hwb
      exact mem_erase.mpr ⟨hwb.1, hwb.2.2⟩
    exact (card_le_card hsub).trans_eq (card_erase_of_mem hv)
  calc ∑ b ∈ S, (b ∩ Q).card * ((b ∩ Q).card - 1)
      = ∑ b ∈ S, ∑ v ∈ Q, (if v ∈ b then (b ∩ Q).card - 1 else 0) := by
        refine sum_congr rfl fun b _ => ?_
        rw [← sum_filter, show Q.filter (fun v => v ∈ b) = b ∩ Q by
          ext x; simp [and_comm], sum_const, smul_eq_mul]
    _ = ∑ v ∈ Q, ∑ b ∈ inc S v, ((b ∩ Q).card - 1) := by
        rw [sum_comm]
        refine sum_congr rfl fun v _ => ?_
        rw [inc, sum_filter]
    _ ≤ ∑ _v ∈ Q, (Q.card - 1) := sum_le_sum h1
    _ = Q.card * (Q.card - 1) := by rw [sum_const, smul_eq_mul]

lemma kempe_color_hits_partner {M : Space} {u v : Fin 13} (_huv : u ≠ v)
    (heM : ({u, v} : Block) ∉ M)
    (hnotcol : ¬ Colorable (insert ({u, v} : Block) M) 13)
    {c : Block → Fin 13} (hc : IsProper M 13 c)
    {γa γb : Fin 13}
    (hfree_u : ∀ x ∈ M, u ∈ x → c x ≠ γa)
    (hfree_v : ∀ y ∈ M, v ∈ y → c y ≠ γb) :
    γa ≠ γb ∧
    ∃ X ∈ M, c X = γb ∧ u ∈ X ∧
    ∃ Y ∈ M, c Y = γa ∧ v ∈ Y ∧
    ∃ z ∈ X.erase u, ∃ Z ∈ M, c Z = γa ∧ z ∈ Z := by
  have hne_ab : γa ≠ γb := by
    intro heq; subst heq
    apply hnotcol
    refine ⟨fun x => if x = {u, v} then γa else c x, ?_⟩
    intro x hx y hy hne hint
    rcases mem_insert.mp hx with rfl | hxM <;> rcases mem_insert.mp hy with rfl | hyM
    · exact (hne rfl).elim
    · simp only [↓reduceIte, if_neg (Ne.symm hne)]
      intro hcy; obtain ⟨w, hw⟩ := hint
      rw [mem_inter, mem_insert, mem_singleton] at hw
      rcases hw.1 with hw_eq | hw_eq <;> subst w
      · exact hfree_u y hyM hw.2 hcy.symm
      · exact hfree_v y hyM hw.2 hcy.symm
    · simp only [if_neg hne, ↓reduceIte]
      intro hcx; obtain ⟨w, hw⟩ := hint
      rw [mem_inter, mem_insert, mem_singleton] at hw
      rcases hw.2 with hw_eq | hw_eq <;> subst w
      · exact hfree_u x hxM hw.1 hcx
      · exact hfree_v x hxM hw.1 hcx
    · have hxne : x ≠ {u, v} := fun h => heM (h ▸ hxM)
      have hyne : y ≠ {u, v} := fun h => heM (h ▸ hyM)
      simp only [if_neg hxne, if_neg hyne]
      exact hc x hxM y hyM hne hint
  have hexX : ∃ X ∈ M, c X = γb ∧ u ∈ X := by
    by_contra hno; push Not at hno
    apply hnotcol
    refine ⟨fun x => if x = {u, v} then γb else c x, ?_⟩
    intro x hx y hy hne hint
    rcases mem_insert.mp hx with rfl | hxM <;> rcases mem_insert.mp hy with rfl | hyM
    · exact (hne rfl).elim
    · simp only [↓reduceIte, if_neg (Ne.symm hne)]
      intro hcy; obtain ⟨w, hw⟩ := hint; rw [mem_inter, mem_insert, mem_singleton] at hw
      rcases hw.1 with hw_eq | hw_eq <;> subst w
      · exact hno y hyM hcy.symm hw.2
      · exact hfree_v y hyM hw.2 hcy.symm
    · simp only [if_neg hne, ↓reduceIte]
      intro hcx; obtain ⟨w, hw⟩ := hint; rw [mem_inter, mem_insert, mem_singleton] at hw
      rcases hw.2 with hw_eq | hw_eq <;> subst w
      · exact hno x hxM hcx hw.1
      · exact hfree_v x hxM hw.1 hcx
    · have hxne : x ≠ {u, v} := fun h => heM (h ▸ hxM)
      have hyne : y ≠ {u, v} := fun h => heM (h ▸ hyM)
      simp only [if_neg hxne, if_neg hyne]
      exact hc x hxM y hyM hne hint
  have hexY : ∃ Y ∈ M, c Y = γa ∧ v ∈ Y := by
    by_contra hno; push Not at hno
    apply hnotcol
    refine ⟨fun x => if x = {u, v} then γa else c x, ?_⟩
    intro x hx y hy hne hint
    rcases mem_insert.mp hx with rfl | hxM <;> rcases mem_insert.mp hy with rfl | hyM
    · exact (hne rfl).elim
    · simp only [↓reduceIte, if_neg (Ne.symm hne)]
      intro hcy; obtain ⟨w, hw⟩ := hint; rw [mem_inter, mem_insert, mem_singleton] at hw
      rcases hw.1 with hw_eq | hw_eq <;> subst w
      · exact hfree_u y hyM hw.2 hcy.symm
      · exact hno y hyM hcy.symm hw.2
    · simp only [if_neg hne, ↓reduceIte]
      intro hcx; obtain ⟨w, hw⟩ := hint; rw [mem_inter, mem_insert, mem_singleton] at hw
      rcases hw.2 with hw_eq | hw_eq <;> subst w
      · exact hfree_u x hxM hw.1 hcx
      · exact hno x hxM hcx hw.1
    · have hxne : x ≠ {u, v} := fun h => heM (h ▸ hxM)
      have hyne : y ≠ {u, v} := fun h => heM (h ▸ hyM)
      simp only [if_neg hxne, if_neg hyne]
      exact hc x hxM y hyM hne hint
  obtain ⟨X, hXM, hcX, huX⟩ := hexX
  obtain ⟨Y, hYM, hcY, hvY⟩ := hexY
  let step : Block → Block → Prop := fun P Q =>
    P ∈ M ∧ Q ∈ M ∧ P ≠ Q ∧ (c P = γa ∨ c P = γb) ∧ (c Q = γa ∨ c Q = γb) ∧ (P ∩ Q).Nonempty
  let Reach : Block → Prop := Relation.ReflTransGen step X
  have hReachY : Reach Y := by
    by_contra hnotY
    let swap : Fin 13 → Fin 13 := fun γ => if γ = γa then γb else if γ = γb then γa else γ
    let c' : Block → Fin 13 := fun P =>
      if P = {u, v} then γb else if Reach P then swap (c P) else c P
    have hR_col : ∀ P, Reach P → c P = γa ∨ c P = γb := by
      intro P hP
      induction hP with
      | refl => exact Or.inr hcX
      | tail _ hst _ => exact hst.2.2.2.2.1
    have hR_edge : ∀ P Q, P ∈ M → Q ∈ M → P ≠ Q → (c P = γa ∨ c P = γb) → (c Q = γa ∨ c Q = γb) →
        (P ∩ Q).Nonempty → (Reach P ↔ Reach Q) := by
      intro P Q hPM hQM hPQ hcP hcQ hint
      exact ⟨fun h => Relation.ReflTransGen.tail h ⟨hPM, hQM, hPQ, hcP, hcQ, hint⟩,
             fun h => Relation.ReflTransGen.tail h ⟨hQM, hPM, hPQ.symm, hcQ, hcP, inter_comm P Q ▸ hint⟩⟩
    have hswap_inj : Function.Injective swap := by
      intro x y hxy; dsimp only [swap] at hxy
      by_cases hx1 : x = γa <;> by_cases hx2 : x = γb <;>
        by_cases hy1 : y = γa <;> by_cases hy2 : y = γb <;> simp_all
    have hswap_ab : ∀ x, (x = γa ∨ x = γb) → (swap x = γa ∨ swap x = γb) := by
      rintro x (rfl | rfl) <;> simp [swap, hne_ab, hne_ab.symm]
    apply hnotcol
    refine ⟨c', ?_⟩
    have hcheck_e : ∀ P ∈ M, (({u, v} : Block) ∩ P).Nonempty → c' P ≠ γb := by
      intro P hPM hint
      have hneP : P ≠ {u, v} := fun h => heM (h ▸ hPM)
      simp only [c', if_neg hneP]
      obtain ⟨w, hw⟩ := hint
      rw [mem_inter, mem_insert, mem_singleton] at hw
      rcases hw.1 with hw_eq | hw_eq <;> subst w
      · by_cases hRP : Reach P
        · rw [if_pos hRP]
          rcases hR_col P hRP with hPa | hPb
          · exact (hfree_u P hPM hw.2 hPa).elim
          · simp [swap, hPb, hne_ab.symm, hne_ab]
        · rw [if_neg hRP]
          intro hPb
          have hPX : P = X := by
            by_contra hnePX
            exact hc P hPM X hXM hnePX ⟨u, mem_inter.mpr ⟨hw.2, huX⟩⟩ (hPb.trans hcX.symm)
          subst hPX
          exact hRP Relation.ReflTransGen.refl
      · by_cases hRP : Reach P
        · rw [if_pos hRP]
          rcases hR_col P hRP with hPa | hPb
          · have hPY : P = Y := by
              by_contra hnePY
              exact hc P hPM Y hYM hnePY ⟨v, mem_inter.mpr ⟨hw.2, hvY⟩⟩ (hPa.trans hcY.symm)
            subst hPY
            exact (hnotY hRP).elim
          · exact (hfree_v P hPM hw.2 hPb).elim
        · rw [if_neg hRP]
          exact hfree_v P hPM hw.2
    intro P hP Q hQ hne hint
    rcases mem_insert.mp hP with rfl | hPM <;> rcases mem_insert.mp hQ with rfl | hQM
    · exact (hne rfl).elim
    · simp only [c', ↓reduceIte]
      exact (hcheck_e Q hQM hint).symm
    · simp only [c', ↓reduceIte]
      exact hcheck_e P hPM (inter_comm P {u, v} ▸ hint)
    · have hPne : P ≠ {u, v} := fun h => heM (h ▸ hPM)
      have hQne : Q ≠ {u, v} := fun h => heM (h ▸ hQM)
      simp only [c', if_neg hPne, if_neg hQne]
      have hdiff := hc P hPM Q hQM hne hint
      by_cases hRP : Reach P <;> by_cases hRQ : Reach Q
      · simp only [hRP, hRQ, ↓reduceIte]; exact fun h => hdiff (hswap_inj h)
      · simp only [hRP, hRQ, ↓reduceIte]
        intro heq
        have hcQ : c Q = γa ∨ c Q = γb := heq ▸ hswap_ab (c P) (hR_col P hRP)
        exact hRQ ((hR_edge P Q hPM hQM hne (hR_col P hRP) hcQ hint).mp hRP)
      · simp only [hRP, hRQ, ↓reduceIte]
        intro heq
        have hcP : c P = γa ∨ c P = γb := heq.symm ▸ hswap_ab (c Q) (hR_col Q hRQ)
        exact hRP ((hR_edge P Q hPM hQM hne hcP (hR_col Q hRQ) hint).mpr hRQ)
      · simp only [hRP, hRQ, ↓reduceIte]; exact hdiff
  have hXY : X ≠ Y := fun h => hne_ab (hcY.symm.trans (h ▸ hcX))
  rcases Relation.ReflTransGen.cases_head hReachY with hEq | ⟨Z, hXZ, _⟩
  · exact (hXY hEq).elim
  · obtain ⟨_, hZM, hXZne, _, hcZ, ⟨z, hz⟩⟩ := hXZ
    rw [mem_inter] at hz
    have hcZa : c Z = γa := by
      rcases hcZ with h | h
      · exact h
      · exact (hc X hXM Z hZM hXZne ⟨z, mem_inter.mpr hz⟩ (hcX.trans h.symm)).elim
    exact ⟨hne_ab, X, hXM, hcX, huX, Y, hYM, hcY, hvY, z,
      mem_erase.mpr ⟨fun hzu => hfree_u Z hZM (hzu ▸ hz.2) hcZa, hz.1⟩, Z, hZM, hcZa, hz.2⟩

lemma min_core_bdeg_ge_13 {S' : Space} (hnot : ¬ Colorable S' 13)
    (hmin : ∀ e ∈ S', Colorable (S'.erase e) 13) {e : Block} (he : e ∈ S') :
    13 ≤ bdeg S' e := by
  by_contra hlt
  push Not at hlt
  obtain ⟨c, hc⟩ := hmin e he
  set N := (S'.erase e).filter (fun b => (e ∩ b).Nonempty)
  have hcard : (N.image c).card < (univ : Finset (Fin 13)).card := by
    rw [card_univ, Fintype.card_fin]
    exact card_image_le.trans_lt hlt
  obtain ⟨γ, _, hγ⟩ := exists_mem_notMem_of_card_lt_card hcard
  apply hnot
  refine ⟨fun x => if x = e then γ else c x, ?_⟩
  intro x hx y hy hne hint
  by_cases hxe : x = e
  · subst hxe
    simp only [↓reduceIte, if_neg (Ne.symm hne)]
    intro heq
    exact hγ (mem_image.mpr ⟨y, mem_filter.mpr ⟨mem_erase.mpr ⟨hne.symm, hy⟩, hint⟩, heq.symm⟩)
  · by_cases hye : y = e
    · subst hye
      simp only [if_neg hne, ↓reduceIte]
      intro heq
      exact hγ (mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_erase.mpr ⟨hne, hx⟩, inter_comm x y ▸ hint⟩, heq⟩)
    · simp only [if_neg hxe, if_neg hye]
      exact hc x (mem_erase.mpr ⟨hxe, hx⟩) y (mem_erase.mpr ⟨hye, hy⟩) hne hint

/-- If both endpoints had degree at most eight, each endpoint would have at least
six missing colors after deletion of the pair. Every one of these colors covers at
least seven points, hence requires three blocks. A color present at both endpoints
requires two blocks. This would leave at least 38 blocks after deletion. -/
lemma must_hit_high {L S' : Space} (hL : IsLinSpace L)
    (hS'L : S' ⊆ L) (hnot : ¬ Colorable S' 13)
    (hmin : ∀ e ∈ S', Colorable (S'.erase e) 13)
    {u v : Fin 13} (huv : u ≠ v) (heS' : ({u, v} : Block) ∈ S')
    (h38 : S'.card ≤ 38) (hs3 : ∀ b ∈ L, b.card ≤ 3) :
    9 ≤ deg S' u ∨ 9 ≤ deg S' v := by
  by_contra hn
  push Not at hn
  let du := deg S' u
  let dv := deg S' v
  let p := 14 - du
  let q := 14 - dv
  let r := du + dv - 15
  have hinterS' : ∀ a ∈ S', ∀ b ∈ S', a ≠ b → (a ∩ b).card ≤ 1 :=
    fun a ha b hb hne => hL.hinter a (hS'L ha) b (hS'L hb) hne
  have h13 : 13 ≤ bdeg S' {u, v} := min_core_bdeg_ge_13 hnot hmin heS'
  have hbd : bdeg S' {u, v} ≤ (du - 1) + (dv - 1) := by
    have := bdeg_le_sum_deg_sub_one ({u, v} : Block) heS'
    rw [sum_pair huv] at this; exact this
  have hdu_pos : 1 ≤ du := card_pos.mpr ⟨{u, v}, mem_filter.mpr ⟨heS', mem_insert_self u {v}⟩⟩
  have hdv_pos : 1 ≤ dv := card_pos.mpr ⟨{u, v}, mem_filter.mpr ⟨heS', mem_insert_of_mem (mem_singleton_self v)⟩⟩
  have hsum15 : 15 ≤ du + dv := by omega
  have hdu12 : du ≤ 12 := by
    have h12 := sum_inc_card_sub_one_le_12 hinterS' u
    have hge : du ≤ ∑ b ∈ inc S' u, (b.card - 1) := by
      calc du = ∑ _b ∈ inc S' u, 1 := by dsimp only [du, deg]; rw [sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ b ∈ inc S' u, (b.card - 1) := sum_le_sum fun b hb => by
            have := hL.hcard b (hS'L (mem_filter.mp hb).1); omega
    omega
  have hdv12 : dv ≤ 12 := by
    have h12 := sum_inc_card_sub_one_le_12 hinterS' v
    have hge : dv ≤ ∑ b ∈ inc S' v, (b.card - 1) := by
      calc dv = ∑ _b ∈ inc S' v, 1 := by dsimp only [dv, deg]; rw [sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ b ∈ inc S' v, (b.card - 1) := sum_le_sum fun b hb => by
            have := hL.hcard b (hS'L (mem_filter.mp hb).1); omega
    omega
  set M := S'.erase ({u, v} : Block)
  have heM : ({u, v} : Block) ∉ M := notMem_erase _ _
  have hnot_ins : ¬ Colorable (insert ({u, v} : Block) M) 13 := by
    rw [insert_erase heS']; exact hnot
  obtain ⟨c, hc⟩ := hmin ({u, v} : Block) heS'
  set A : Finset (Fin 13) := univ.filter (fun γ => ∀ x ∈ M, u ∈ x → c x ≠ γ)
  set B : Finset (Fin 13) := univ.filter (fun γ => ∀ y ∈ M, v ∈ y → c y ≠ γ)
  set C : Finset (Fin 13) := univ \ (A ∪ B)
  have hA_card : A.card = p := by
    have hincM : inc M u = (inc S' u).erase ({u, v} : Block) := by
      ext x; simp [inc, M, mem_filter, mem_erase]; tauto
    have hused_eq : univ \ A = (inc M u).image c := by
      ext γ; simp only [A, mem_sdiff, mem_univ, true_and, mem_filter, mem_image, inc]
      push Not; constructor
      · rintro ⟨x, hxM, hux, hcx⟩; exact ⟨x, ⟨hxM, hux⟩, hcx⟩
      · rintro ⟨x, ⟨hxM, hux⟩, hcx⟩; exact ⟨x, hxM, hux, hcx⟩
    have hinj : Set.InjOn c (inc M u : Set Block) := by
      intro x hx y hy heq; by_contra hne
      have hx' := mem_filter.mp (mem_coe.mp hx)
      have hy' := mem_filter.mp (mem_coe.mp hy)
      exact hc x hx'.1 y hy'.1 hne ⟨u, mem_inter.mpr ⟨hx'.2, hy'.2⟩⟩ heq
    have hucard : (univ \ A).card = du - 1 := by
      rw [hused_eq, card_image_of_injOn hinj, hincM,
        card_erase_of_mem (show ({u, v} : Block) ∈ inc S' u from mem_filter.mpr ⟨heS', mem_insert_self u {v}⟩)]
      rfl
    have hAsdiff : (univ \ A).card = 13 - A.card := by
      rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
    have hA13 : A.card ≤ 13 := (card_le_univ A).trans_eq (Fintype.card_fin 13)
    omega
  have hB_card : B.card = q := by
    have hincM : inc M v = (inc S' v).erase ({u, v} : Block) := by
      ext x; simp [inc, M, mem_filter, mem_erase]; tauto
    have hused_eq : univ \ B = (inc M v).image c := by
      ext γ; simp only [B, mem_sdiff, mem_univ, true_and, mem_filter, mem_image, inc]
      push Not; constructor
      · rintro ⟨x, hxM, hvx, hcx⟩; exact ⟨x, ⟨hxM, hvx⟩, hcx⟩
      · rintro ⟨x, ⟨hxM, hvx⟩, hcx⟩; exact ⟨x, hxM, hvx, hcx⟩
    have hinj : Set.InjOn c (inc M v : Set Block) := by
      intro x hx y hy heq; by_contra hne
      have hx' := mem_filter.mp (mem_coe.mp hx)
      have hy' := mem_filter.mp (mem_coe.mp hy)
      exact hc x hx'.1 y hy'.1 hne ⟨v, mem_inter.mpr ⟨hx'.2, hy'.2⟩⟩ heq
    have hvcard : (univ \ B).card = dv - 1 := by
      rw [hused_eq, card_image_of_injOn hinj, hincM,
        card_erase_of_mem (show ({u, v} : Block) ∈ inc S' v from
          mem_filter.mpr ⟨heS', mem_insert_of_mem (mem_singleton_self v)⟩)]
      rfl
    have hBsdiff : (univ \ B).card = 13 - B.card := by
      rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
    have hB13 : B.card ≤ 13 := (card_le_univ B).trans_eq (Fintype.card_fin 13)
    omega
  have hAB_disj : Disjoint A B := by
    rw [disjoint_left]; intro γ hγA hγB
    exact (kempe_color_hits_partner huv heM hnot_ins hc (mem_filter.mp hγA).2 (mem_filter.mp hγB).2).1 rfl
  have hC_card : C.card = r := by
    have h1 : C.card = 13 - (A ∪ B).card := by
      rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
    rw [card_union_of_disjoint hAB_disj, hA_card, hB_card] at h1
    omega
  have hMγ_vol : ∀ γ : Fin 13, ((M.filter (fun x => c x = γ)).biUnion id).card =
      ∑ x ∈ M.filter (fun x => c x = γ), x.card := by
    intro γ; rw [card_biUnion]
    · rfl
    · intro x hx y hy hne
      dsimp only [Function.onFun, id]
      rw [disjoint_iff_inter_eq_empty]
      by_contra hne_emp
      have hint := nonempty_iff_ne_empty.mpr hne_emp
      have hx' := mem_filter.mp (mem_coe.mp hx)
      have hy' := mem_filter.mp (mem_coe.mp hy)
      exact hc x hx'.1 y hy'.1 hne hint (hx'.2.trans hy'.2.symm)
  have hvol_A : ∀ γa ∈ A, q + 1 ≤ ∑ x ∈ M.filter (fun x => c x = γa), x.card := by
    intro γa hγa
    have hfa := (mem_filter.mp hγa).2
    have hBpos : 0 < B.card := by omega
    obtain ⟨γb0, hγb0⟩ := card_pos.mp hBpos
    obtain ⟨_, _, _, _, _, Y0, hY0M, hcY0, hvY0, _⟩ :=
      kempe_color_hits_partner huv heM hnot_ins hc hfa (mem_filter.mp hγb0).2
    rw [← hMγ_vol γa]
    set Vγ := (M.filter (fun x => c x = γa)).biUnion id
    have hv_in : v ∈ Vγ := mem_biUnion.mpr ⟨Y0, mem_filter.mpr ⟨hY0M, hcY0⟩, hvY0⟩
    have hpick : ∀ γb ∈ B, ∃ z ∈ Vγ, ∃ X ∈ M, c X = γb ∧ u ∈ X ∧ z ∈ X.erase u := by
      intro γb hγb
      obtain ⟨_, X, hXM, hcX, huX, _, _, _, _, z, hzX, Z, hZM, hcZ, hzZ⟩ :=
        kempe_color_hits_partner huv heM hnot_ins hc hfa (mem_filter.mp hγb).2
      exact ⟨z, mem_biUnion.mpr ⟨Z, mem_filter.mpr ⟨hZM, hcZ⟩, hzZ⟩, X, hXM, hcX, huX, hzX⟩
    let zf : Fin 13 → Fin 13 := fun γb => if h : γb ∈ B then Classical.choose (hpick γb h) else v
    have hzf_mem : ∀ γb ∈ B, zf γb ∈ Vγ.erase v := by
      intro γb hγb; dsimp only [zf]; rw [dif_pos hγb]
      obtain ⟨hzV, X, hXM, _, huX, hzX⟩ := Classical.choose_spec (hpick γb hγb)
      refine mem_erase.mpr ⟨fun hzv => ?_, hzV⟩
      have hvX : v ∈ X := hzv ▸ mem_of_mem_erase hzX
      have hXeq : X = {u, v} := unique_block_of_pair hL huv (hS'L (mem_of_mem_erase hXM)) (hS'L heS')
        huX hvX (mem_insert_self u {v}) (mem_insert_of_mem (mem_singleton_self v))
      exact heM (hXeq ▸ hXM)
    have hzf_inj : Set.InjOn zf (B : Set (Fin 13)) := by
      intro b1 hb1 b2 hb2 heq
      have hb1' := mem_coe.mp hb1; have hb2' := mem_coe.mp hb2
      dsimp only [zf] at heq; rw [dif_pos hb1', dif_pos hb2'] at heq
      obtain ⟨_, X1, hX1M, hcX1, huX1, hzX1⟩ := Classical.choose_spec (hpick b1 hb1')
      obtain ⟨_, X2, hX2M, hcX2, huX2, hzX2⟩ := Classical.choose_spec (hpick b2 hb2')
      have hzu : Classical.choose (hpick b1 hb1') ≠ u := (mem_erase.mp hzX1).1
      have hXeq : X1 = X2 := unique_block_of_pair hL hzu.symm
        (hS'L (mem_of_mem_erase hX1M)) (hS'L (mem_of_mem_erase hX2M))
        huX1 (mem_of_mem_erase hzX1) huX2 (heq ▸ mem_of_mem_erase hzX2)
      exact hcX1.symm.trans ((congrArg c hXeq).trans hcX2)
    have hle : q ≤ (Vγ.erase v).card := by
      rw [← hB_card, ← card_image_of_injOn hzf_inj]
      exact card_le_card (image_subset_iff.mpr hzf_mem)
    rw [card_erase_of_mem hv_in] at hle
    have := card_pos.mpr ⟨v, hv_in⟩
    omega
  have hvol_B : ∀ γb ∈ B, p + 1 ≤ ∑ x ∈ M.filter (fun x => c x = γb), x.card := by
    intro γb hγb
    have hfb := (mem_filter.mp hγb).2
    have hApos : 0 < A.card := by omega
    obtain ⟨γa0, hγa0⟩ := card_pos.mp hApos
    have heM_sym : ({v, u} : Block) ∉ M := by rw [pair_comm]; exact heM
    have hnot_sym : ¬ Colorable (insert ({v, u} : Block) M) 13 := by rw [pair_comm]; exact hnot_ins
    obtain ⟨_, _, _, _, _, X0, hX0M, hcX0, huX0, _⟩ :=
      kempe_color_hits_partner huv.symm heM_sym hnot_sym hc hfb (mem_filter.mp hγa0).2
    rw [← hMγ_vol γb]
    set Vγ := (M.filter (fun x => c x = γb)).biUnion id
    have hu_in : u ∈ Vγ := mem_biUnion.mpr ⟨X0, mem_filter.mpr ⟨hX0M, hcX0⟩, huX0⟩
    have hpick : ∀ γa ∈ A, ∃ z ∈ Vγ, ∃ Y ∈ M, c Y = γa ∧ v ∈ Y ∧ z ∈ Y.erase v := by
      intro γa hγa
      obtain ⟨_, Y, hYM, hcY, hvY, _, _, _, _, z, hzY, Z, hZM, hcZ, hzZ⟩ :=
        kempe_color_hits_partner huv.symm heM_sym hnot_sym hc hfb (mem_filter.mp hγa).2
      exact ⟨z, mem_biUnion.mpr ⟨Z, mem_filter.mpr ⟨hZM, hcZ⟩, hzZ⟩, Y, hYM, hcY, hvY, hzY⟩
    let zf : Fin 13 → Fin 13 := fun γa => if h : γa ∈ A then Classical.choose (hpick γa h) else u
    have hzf_mem : ∀ γa ∈ A, zf γa ∈ Vγ.erase u := by
      intro γa hγa; dsimp only [zf]; rw [dif_pos hγa]
      obtain ⟨hzV, Y, hYM, _, hvY, hzY⟩ := Classical.choose_spec (hpick γa hγa)
      refine mem_erase.mpr ⟨fun hzu => ?_, hzV⟩
      have huY : u ∈ Y := hzu ▸ mem_of_mem_erase hzY
      have hYeq : Y = {u, v} := unique_block_of_pair hL huv (hS'L (mem_of_mem_erase hYM)) (hS'L heS')
        huY hvY (mem_insert_self u {v}) (mem_insert_of_mem (mem_singleton_self v))
      exact heM (hYeq ▸ hYM)
    have hzf_inj : Set.InjOn zf (A : Set (Fin 13)) := by
      intro a1 ha1 a2 ha2 heq
      have ha1' := mem_coe.mp ha1; have ha2' := mem_coe.mp ha2
      dsimp only [zf] at heq; rw [dif_pos ha1', dif_pos ha2'] at heq
      obtain ⟨_, Y1, hY1M, hcY1, hvY1, hzY1⟩ := Classical.choose_spec (hpick a1 ha1')
      obtain ⟨_, Y2, hY2M, hcY2, hvY2, hzY2⟩ := Classical.choose_spec (hpick a2 ha2')
      have hzv : Classical.choose (hpick a1 ha1') ≠ v := (mem_erase.mp hzY1).1
      have hYeq : Y1 = Y2 := unique_block_of_pair hL hzv.symm
        (hS'L (mem_of_mem_erase hY1M)) (hS'L (mem_of_mem_erase hY2M))
        hvY1 (mem_of_mem_erase hzY1) hvY2 (heq ▸ mem_of_mem_erase hzY2)
      exact hcY1.symm.trans ((congrArg c hYeq).trans hcY2)
    have hle : p ≤ (Vγ.erase u).card := by
      rw [← hA_card, ← card_image_of_injOn hzf_inj]
      exact card_le_card (image_subset_iff.mpr hzf_mem)
    rw [card_erase_of_mem hu_in] at hle
    have := card_pos.mpr ⟨u, hu_in⟩
    omega
  have hvol_C : ∀ γc ∈ C, 4 ≤ ∑ x ∈ M.filter (fun x => c x = γc), x.card := by
    intro γc hγc
    rw [mem_sdiff, mem_union] at hγc
    have hnotA : γc ∉ A := fun h => hγc.2 (Or.inl h)
    have hnotB : γc ∉ B := fun h => hγc.2 (Or.inr h)
    simp only [A, B, mem_filter, mem_univ, true_and] at hnotA hnotB
    push Not at hnotA hnotB
    obtain ⟨X, hXM, huX, hcX⟩ := hnotA
    obtain ⟨Y, hYM, hvY, hcY⟩ := hnotB
    have hXY : X ≠ Y := by
      intro heq; subst heq
      have hXeq : X = {u, v} := unique_block_of_pair hL huv (hS'L (mem_of_mem_erase hXM)) (hS'L heS')
        huX hvY (mem_insert_self u {v}) (mem_insert_of_mem (mem_singleton_self v))
      exact heM (hXeq ▸ hXM)
    have hsub : ({X, Y} : Space) ⊆ M.filter (fun x => c x = γc) := by
      intro x hx; rw [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_filter.mpr ⟨hXM, hcX⟩
      · exact mem_filter.mpr ⟨hYM, hcY⟩
    have hX2 := hL.hcard X (hS'L (mem_of_mem_erase hXM))
    have hY2 := hL.hcard Y (hS'L (mem_of_mem_erase hYM))
    calc 4 ≤ X.card + Y.card := by omega
      _ = ∑ x ∈ ({X, Y} : Space), x.card := (sum_pair hXY).symm
      _ ≤ ∑ x ∈ M.filter (fun x => c x = γc), x.card :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
  have huniv_eq : (A ∪ B) ∪ C = univ := by
    ext γ; simp only [C, mem_union, mem_sdiff, mem_univ, true_and]; tauto
  have hABC_disj : Disjoint (A ∪ B) C := disjoint_sdiff
  have hvol3 (g : Fin 13) : ∑ x ∈ M.filter (fun x => c x = g), x.card ≤
      (M.filter (fun x => c x = g)).card * 3 := by
    simpa using sum_le_sum (s := M.filter (fun x => c x = g))
      (g := fun _ => 3) (fun x hx => hs3 x (hS'L (mem_of_mem_erase (mem_filter.mp hx).1)))
  have h6p : 6 ≤ p := by dsimp [p, du]; omega
  have h6q : 6 ≤ q := by dsimp [q, dv]; omega
  have hbound (U : Block) (n : ℕ) (hh : ∀ g ∈ U, n ≤ (M.filter (fun x => c x = g)).card) :
      U.card * n ≤ ∑ g ∈ U, (M.filter (fun x => c x = g)).card := by
    simpa using sum_le_sum hh
  have ha := hbound A 3 (fun g hg => by have := hvol_A g hg; have := hvol3 g; omega)
  have hb := hbound B 3 (fun g hg => by have := hvol_B g hg; have := hvol3 g; omega)
  have hc' := hbound C 2 (fun g hg => by have := hvol_C g hg; have := hvol3 g; omega)
  have hcount := sum_card_fiberwise_eq_card_filter M (univ : Block) c
  simp only [mem_univ, filter_true] at hcount
  rw [← huniv_eq, sum_union hABC_disj, sum_union hAB_disj] at hcount
  have htot := congrArg Finset.card huniv_eq
  rw [card_union_of_disjoint hABC_disj, card_union_of_disjoint hAB_disj, card_univ,
    Fintype.card_fin] at htot
  have hM : M.card = S'.card - 1 := card_erase_of_mem heS'
  omega

private lemma incCount (K : Space) (V : Block) :
    ∑ v ∈ V, deg K v = ∑ b ∈ K, (b ∩ V).card := by
  calc ∑ v ∈ V, deg K v = ∑ v ∈ V, ∑ b ∈ K, (if v ∈ b then 1 else 0) := by
         exact sum_congr rfl fun v _ => by rw [deg, inc, card_filter]
       _ = ∑ b ∈ K, ∑ v ∈ V, (if v ∈ b then 1 else 0) := sum_comm
       _ = _ := sum_congr rfl fun b _ => by
         rw [← card_filter]; congr 1; ext v; simp [and_comm]

private lemma degMono {J K : Space} (h : J ⊆ K) (v : Fin 13) : deg J v ≤ deg K v :=
  card_le_card (filter_subset_filter _ h)

private lemma pencil {L K : Space} (hL : IsLinSpace L) (hKL : K ⊆ L)
    (v : Fin 13) (V : Block) (hv : v ∉ V)
    (hh : ∀ b ∈ K, v ∈ b → (b ∩ V).Nonempty) : deg K v ≤ V.card := by
  classical
  let f : (inc K v) → Fin 13 := fun b => (hh b.1 (mem_filter.mp b.2).1 (mem_filter.mp b.2).2).choose
  have hf (b : (inc K v)) : f b ∈ b.1 ∩ V :=
    (hh b.1 (mem_filter.mp b.2).1 (mem_filter.mp b.2).2).choose_spec
  have hi : Function.Injective f := by
    intro b d he
    apply Subtype.ext
    apply unique_block_of_pair hL (i := v) (j := f b)
    · intro eq; exact hv (eq ▸ (mem_inter.mp (hf b)).2)
    · exact hKL (mem_filter.mp b.2).1
    · exact hKL (mem_filter.mp d.2).1
    · exact (mem_filter.mp b.2).2
    · exact (mem_inter.mp (hf b)).1
    · exact (mem_filter.mp d.2).2
    · exact he ▸ (mem_inter.mp (hf d)).1
  have he := card_image_of_injective (inc K v).attach hi
  have hs : (inc K v).attach.image f ⊆ V := image_subset_iff.mpr fun b _ => (mem_inter.mp (hf b)).2
  simpa [he, deg] using card_le_card hs

private lemma hitCount {K : Space} {V : Block} (h : ∀ a ∈ K, (a ∩ V).Nonempty) :
    K.card ≤ ∑ v ∈ V, deg K v := by
  rw [incCount]
  simpa using sum_le_sum (f := fun _ => 1) (g := fun a => (a ∩ V).card) (fun a ha => card_pos.mpr (h a ha))

private lemma lowPencil {L D : Space} (hL : IsLinSpace L) (hDL : D ⊆ L) {W : Block}
    (hW : W.card = 10) (hd : ∀ b ∈ D, b ⊆ W ∧ 3 ≤ b.card) (v : Fin 13) :
    deg D v ≤ 4 := by
  by_cases hv : v ∈ W
  · have hdj := pairwiseDisjoint_inc_erase (S := D)
      (fun a ha b hb => hL.hinter a (hDL ha) b (hDL hb)) v
    have hu : (inc D v).biUnion (fun a => a.erase v) ⊆ W.erase v := by
      intro x hx
      obtain ⟨a,ha,hx⟩ := mem_biUnion.mp hx
      exact mem_erase.mpr ⟨(mem_erase.mp hx).1, (hd a (mem_filter.mp ha).1).1 (mem_of_mem_erase hx)⟩
    have hz := card_le_card hu
    rw [card_biUnion hdj, card_erase_of_mem hv, hW] at hz
    have hl : (inc D v).card * 2 ≤ ∑ a ∈ inc D v, (a.erase v).card := by
      simpa using sum_le_sum (s := inc D v) (f := fun _ => 2) (g := fun a => (a.erase v).card)
        (fun a ha => by rw [card_erase_of_mem (mem_filter.mp ha).2]; have := (hd a (mem_filter.mp ha).1).2; omega)
    change (inc D v).card ≤ 4
    omega
  · have he : inc D v = ∅ := eq_empty_iff_forall_notMem.mpr fun a ha =>
        hv ((hd a (mem_filter.mp ha).1).1 (mem_filter.mp ha).2)
    simp [deg,he]

private lemma orderedCenters {L S : Space} (hL : IsLinSpace L) (hs : S ⊆ L)
    (hc : ∀ b ∈ L, b.card ≤ 3) (ht : 20 ≤ (L3 L).card)
    {H : Block} (hH : H.card = 3) (hh : ∀ h ∈ H, 9 ≤ deg S h) :
    ∃ x y z : Fin 13, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ H = {x,y,z} ∧
      deg S x ≤ 10 ∧ deg S y ≤ 9 ∧ deg S z ≤ 9 := by
  let W := univ \ H
  have hW : W.card = 10 := by simp [W, card_sdiff_of_subset, hH]
  have hlin := sum_pairs_in_subset (S := L3 L)
    (fun a ha b hb => hL.hinter a (mem_filter.mp ha).1 b (mem_filter.mp hb).1) W
  have hpt : ∀ b ∈ L3 L, 6 ≤ (b ∩ W).card * ((b ∩ W).card - 1) + 4 * (b ∩ H).card := by
    intro b hb
    have h3 := (mem_filter.mp hb).2
    have hle := hc b (mem_filter.mp hb).1
    have he : b ∩ W = b \ H := by ext i; simp [W]
    have hd := card_sdiff_add_card_inter b H
    rw [he]
    have hdiff : (b \ H).card ≤ 3 := (card_le_card sdiff_subset).trans hle
    interval_cases hx : (b \ H).card <;> omega
  have hsum := sum_le_sum hpt
  rw [sum_const, smul_eq_mul, sum_add_distrib, ← mul_sum, ← incCount] at hsum
  rw [hW] at hlin
  have h8 : 8 ≤ ∑ v ∈ H, deg (L3 L) v := by omega
  have hdegree (v : Fin 13) : deg S v + deg (L3 L) v ≤ 12 :=
    (Nat.add_le_add_right (degMono hs v) _).trans (deg_add_deg_L3_le_twelve hL.hcard hL.hinter v)
  obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := card_eq_three.mp hH
  rw [sum_insert (by simp [hxy,hxz]), sum_pair hyz] at h8
  have hdx := hh x (by simp)
  have hdy := hh y (by simp)
  have hdz := hh z (by simp)
  have hx := hdegree x
  have hy := hdegree y
  have hz := hdegree z
  by_cases cy : 10 ≤ deg S y
  · exact ⟨y,x,z,hxy.symm,hyz,hxz,by ext i; simp [or_left_comm],by omega,by omega,by omega⟩
  by_cases cz : 10 ≤ deg S z
  · exact ⟨z,x,y,hxz.symm,hyz.symm,hxy,by ext i; simp [or_left_comm,or_comm],by omega,by omega,by omega⟩
  exact ⟨x,y,z,hxy,hxz,hyz,rfl,by omega,by omega,by omega⟩

private lemma assignColors {ι : Type} [DecidableEq ι] 
    (I : Finset ι) (C : Block) (ban : ι → Block)
    (hh : ∀ X ⊆ I, X.Nonempty → ∀ B ⊆ C, (∀ x ∈ X, B ⊆ ban x) → X.card + B.card ≤ C.card) :
    ∃ f : ι → Fin 13, Set.InjOn f I ∧ ∀ x ∈ I, f x ∈ C \ ban x := by
  classical
  let av : I → Block := fun x => C \ ban x
  have hall : ∀ s : Finset I, s.card ≤ (s.biUnion av).card := by
    intro s
    by_cases hs : s.Nonempty
    · let X := s.image Subtype.val
      let B := C \ s.biUnion av
      have hx : X ⊆ I := image_subset_iff.mpr (fun x _ => x.2)
      have hb : s.biUnion av ⊆ C := biUnion_subset.mpr fun _ _ => sdiff_subset
      have his := hh X hx (hs.image _) B sdiff_subset (by
        intro x hx g hg
        obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
        by_contra hn
        exact (mem_sdiff.mp hg).2 (mem_biUnion.mpr ⟨w,hw,mem_sdiff.mpr ⟨(mem_sdiff.mp hg).1,hn⟩⟩))
      have hxc : X.card = s.card := card_image_of_injective _ Subtype.val_injective
      have hbc : B.card = C.card - (s.biUnion av).card := card_sdiff_of_subset hb
      omega
    · simp [not_nonempty_iff_eq_empty.mp hs]
  obtain ⟨f, hi, hf⟩ := (all_card_le_biUnion_card_iff_exists_injective av).mp hall
  let g : ι → Fin 13 := fun x => if h : x ∈ I then f ⟨x,h⟩ else 0
  refine ⟨g, ?_, fun x hx => by simpa [g,hx,av] using hf ⟨x,hx⟩⟩
  intro x hx y hy eq
  exact congrArg Subtype.val (hi (by simpa [g,mem_coe.mp hx,mem_coe.mp hy] using eq))

private lemma injColors (I : Space) (hi : I.card ≤ 13) : ∃ c : Block → Fin 13, Set.InjOn c I := by
  obtain ⟨c,h,_⟩ := assignColors I univ (fun _ => ∅) (by
    intro X hx hX B _ hB
    obtain ⟨x,hx'⟩ := hX
    have := subset_empty.mp (hB x hx')
    have := card_le_card hx
    simp_all
    omega)
  exact ⟨c,h⟩

private lemma initColor {L D E : Space} (hL : IsLinSpace L) {W H : Block}
    (hDL : D ⊆ L) (hEL : E ⊆ L) (hD : ∀ a ∈ D, a ⊆ W ∧ a.card = 3)
    (hE : ∀ e ∈ E, (e ∩ H).Nonempty ∧ (e ∩ W).card ≤ 2)
    (hWH : Disjoint W H) (hH : H.card = 3) (hW : W.card = 10) (hEc : E.card ≤ 13) :
    ∃ c : Block → Fin 13, IsProper (D ∪ E) 13 c ∧ Set.InjOn c D ∧ Set.InjOn c E := by
  classical
  obtain ⟨c0,h0⟩ := injColors E hEc
  have hdeg (v : Fin 13) := lowPencil hL hDL hW (fun a ha => ⟨(hD a ha).1, (hD a ha).2.ge⟩) v
  have hDc : D.card ≤ 13 := by
    have h1 : ∑ v ∈ W, deg D v ≤ W.card * 4 := by simpa using sum_le_sum (fun v (_ : v ∈ W) => hdeg v)
    rw [incCount] at h1
    have eq (a) (ha : a ∈ D) : (a ∩ W).card = 3 := by rw [inter_eq_left.mpr (hD a ha).1,(hD a ha).2]
    rw [sum_congr rfl eq,sum_const,smul_eq_mul,hW] at h1
    omega
  let ban (a : Block) := (E.filter (fun e => (a ∩ e).Nonempty)).image c0
  obtain ⟨f,hi,hf⟩ := assignColors D univ ban (by
    intro X hX hn B _ hb
    rw [card_univ,Fintype.card_fin]
    let F := E.filter (fun e => ∀ a ∈ X, (a ∩ e).Nonempty)
    have hFE : F ⊆ E := filter_subset _ _
    have hbf : B.card ≤ F.card := by
      apply (card_le_card (t := F.image c0) ?_).trans card_image_le
      intro g hg
      obtain ⟨a,ha⟩ := hn
      obtain ⟨e,he,eq⟩ := mem_image.mp (hb a ha hg)
      have heE := (mem_filter.mp he).1
      refine mem_image.mpr ⟨e,mem_filter.mpr ⟨heE,?_⟩,eq⟩
      intro b hbx
      obtain ⟨j,hj,ej⟩ := mem_image.mp (hb b hbx hg)
      have ej' : e = j := h0 heE (mem_filter.mp hj).1 (eq.trans ej.symm)
      exact ej' ▸ (mem_filter.mp hj).2
    have hcap (e) (he : e ∈ F) : X.card ≤ 8 := by
      have hit (a) (ha : a ∈ X) : (a ∩ (e ∩ W)).Nonempty := by
        obtain ⟨u,hu⟩ := (mem_filter.mp he).2 a ha
        exact ⟨u,mem_inter.mpr ⟨(mem_inter.mp hu).1,mem_inter.mpr ⟨(mem_inter.mp hu).2,
          (hD a (hX ha)).1 (mem_inter.mp hu).1⟩⟩⟩
      have hc1 := hitCount hit
      have hc2 : ∑ v ∈ e ∩ W, deg X v ≤ (e ∩ W).card * 4 := by
        simpa using sum_le_sum (fun v (_ : v ∈ e ∩ W) => (degMono hX v).trans (hdeg v))
      have := (hE e (hFE he)).2
      omega
    by_cases hx4 : X.card ≤ 4
    · obtain ⟨a,ha⟩ := hn
      have h1 := hitCount (K := F) (V := a) (fun e he => inter_comm a e ▸ (mem_filter.mp he).2 a ha)
      have h2 : ∑ v ∈ a, deg F v ≤ a.card * 3 := by
        apply (sum_le_sum (g := fun _ => 3) ?_).trans_eq (by simp)
        intro v hv
        rw [← hH]
        exact pencil hL (hFE.trans hEL) v H (disjoint_left.mp hWH ((hD a (hX ha)).1 hv))
          (fun b hb _ => (hE b (hFE hb)).1)
      have := (hD a (hX ha)).2
      omega
    by_cases hnF : F.Nonempty
    · obtain ⟨e,he⟩ := hnF
      have h8 := hcap e he
      have h3 : F.card ≤ 3 := by
        have hu := hitCount (K := F) (V := H) (fun b hb => (hE b (hFE hb)).1)
        have hlim (v) (hv : v ∈ H) : deg F v ≤ 1 := by
          by_contra! hh
          obtain ⟨p,hp,q,hq,hpq⟩ := one_lt_card.mp (show 1 < (inc F v).card from hh)
          have hp' := (mem_filter.mp hp).1
          have hq' := (mem_filter.mp hq).1
          have hdis : Disjoint (p ∩ W) (q ∩ W) := by
            rw [disjoint_left]
            intro w hw hw'
            apply hpq
            exact unique_block_of_pair hL (i := v) (j := w)
              (fun he => disjoint_left.mp hWH (he ▸ (mem_inter.mp hw).2) hv)
              (hEL (hFE hp')) (hEL (hFE hq')) (mem_filter.mp hp).2 (mem_inter.mp hw).1
              (mem_filter.mp hq).2 (mem_inter.mp hw').1
          have hit (b) (hb : b ∈ F) (a) (ha : a ∈ X) : (a ∩ (b ∩ W)).Nonempty := by
            obtain ⟨u,hu⟩ := (mem_filter.mp hb).2 a ha
            exact ⟨u,mem_inter.mpr ⟨(mem_inter.mp hu).1,mem_inter.mpr ⟨(mem_inter.mp hu).2,
              (hD a (hX ha)).1 (mem_inter.mp hu).1⟩⟩⟩
          have ha := hitCount (hit p hp')
          have hc2 : ∑ w ∈ p ∩ W, deg X w ≤ (p ∩ W).card * 2 := by
            apply (sum_le_sum (g := fun _ => 2) ?_).trans_eq (by simp)
            intro w hw
            exact (pencil hL (hX.trans hDL) w (q ∩ W) (disjoint_left.mp hdis hw)
              (fun b hb _ => hit q hq' b hb)).trans (hE q (hFE hq')).2
          have := (hE p (hFE hp')).2
          omega
        have := sum_le_sum hlim
        simp [hH] at this
        omega
      omega
    · have := card_le_card hX
      have : F.card = 0 := by simp [not_nonempty_iff_eq_empty.mp hnF]
      omega)
  let c (a : Block) := if a ∈ D then f a else c0 a
  have hcd (a) (ha : a ∈ D) : c a = f a := if_pos ha
  have hce (a) (ha : a ∈ E) : c a = c0 a := by
    apply if_neg; intro hd
    obtain ⟨v,hv⟩ := (hE a ha).1
    exact disjoint_left.mp hWH ((hD a hd).1 (mem_inter.mp hv).1) (mem_inter.mp hv).2
  have hind : Set.InjOn c D := fun a ha b hb q => hi ha hb ((hcd a ha).symm.trans (q.trans (hcd b hb)))
  have hine : Set.InjOn c E := fun a ha b hb q => h0 ha hb ((hce a ha).symm.trans (q.trans (hce b hb)))
  have hcross (a) (ha : a ∈ D) (b) (hb : b ∈ E) (hint : (a ∩ b).Nonempty) : c a ≠ c b := by
    rw [hcd a ha,hce b hb]
    intro eq
    exact (mem_sdiff.mp (hf a ha)).2 (mem_image.mpr ⟨b,mem_filter.mpr ⟨hb,hint⟩,eq.symm⟩)
  refine ⟨c,?_,hind,hine⟩
  intro a ha b hb hne hint
  rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
  · exact fun eq => hne (hind ha hb eq)
  · exact hcross a ha b hb hint
  · exact (hcross b hb a ha (inter_comm a b ▸ hint)).symm
  · exact fun eq => hne (hine ha hb eq)

private def hitColors (M : Space) (c : Block → Fin 13) (v : Fin 13) := (inc M v).image c

private lemma smallSupport {D E : Space} {W : Block}
    {c : Block → Fin 13} (hi : Set.InjOn c D) (hj : Set.InjOn c E)
    (hD : ∀ a ∈ D, a.card ≤ 3) (hE : ∀ a ∈ E, (a ∩ W).card ≤ 2)
    (g : Fin 13) (X : Block) (hx : X ⊆ W) (hh : ∀ x ∈ X, g ∈ hitColors (D ∪ E) c x) :
    X.card ≤ 5 := by
  let J (K : Space) := K.filter (fun b => c b = g)
  have h1 (K : Space) (hin : Set.InjOn c K) : (J K).card ≤ 1 := by
    rw [card_le_one]
    intro a ha b hb
    exact hin (mem_filter.mp ha).1 (mem_filter.mp hb).1 ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  have hs : X ⊆ ((J D).biUnion (fun b => b ∩ W)) ∪ ((J E).biUnion (fun b => b ∩ W)) := by
    intro x hm
    obtain ⟨b,hb,eq⟩ := mem_image.mp (hh x hm)
    rcases mem_union.mp (mem_filter.mp hb).1 with hd | he
    · exact mem_union_left _ (mem_biUnion.mpr ⟨b,mem_filter.mpr ⟨hd,eq⟩,mem_inter.mpr ⟨(mem_filter.mp hb).2,hx hm⟩⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨b,mem_filter.mpr ⟨he,eq⟩,mem_inter.mpr ⟨(mem_filter.mp hb).2,hx hm⟩⟩)
  have bound (K : Space) (n : ℕ) (hk : Set.InjOn c K) (hb : ∀ a ∈ K, (a ∩ W).card ≤ n) :
      ((J K).biUnion (fun b => b ∩ W)).card ≤ n := by
    have h := card_biUnion_le (s := J K) (t := fun b => b ∩ W)
    have hh' : ∑ b ∈ J K, (b ∩ W).card ≤ (J K).card * n := by
      simpa using sum_le_sum (s := J K) (fun b hb' => hb b (mem_filter.mp hb').1)
    exact (h.trans hh').trans (by simpa using Nat.mul_le_mul_right n (h1 K hk))
  have := (card_le_card hs).trans (card_union_le _ _)
  have := bound D 3 hi (fun b hb => (card_le_card inter_subset_left).trans (hD b hb))
  have := bound E 2 hj hE
  omega

/-- In a Hall obstruction, every candidate leaf must see all blocked colors.
At most two of these can come from blocks meeting the other centers. Five
blocked colors on three leaves would require at least nine incidences with the
low-only triples of those colors. Linearity allows at most eight. -/
private lemma colorRow {L S M D : Space} {H W N : Block} {h : Fin 13}
    (hL : IsLinSpace L) (hSL : S ⊆ L) (hMS : M ⊆ S) (hDS : D ⊆ S)
    (hH : H.card = 3) (hW : W.card = 10) (hdis : Disjoint W H) (hh : h ∈ H)
    (hD : ∀ b ∈ D, b ⊆ W ∧ 3 ≤ b.card)
    (hout : ∀ b ∈ M \ D, (b ∩ H).Nonempty)
    (hNW : N ⊆ W) (hNS : ∀ w ∈ N, ({h,w} : Block) ∈ S ∧ ({h,w} : Block) ∉ M)
    {c : Block → Fin 13} (hc : IsProper M 13 c) (hi : Set.InjOn c D)
    (hdeg : deg S h ≤ 10) (hmdeg : deg M h ≤ 5)
    (hfirst : deg S h ≤ 9 ∨ (deg M h ≤ 4 ∧ ∀ g X, X ⊆ W →
       (∀ w ∈ X, g ∈ hitColors M c w) → X.card ≤ 5)) :
    ∃ c' : Block → Fin 13, IsProper (M ∪ N.image (fun w => {h,w})) 13 c' ∧ ∀ a ∈ M, c' a = c a := by
  classical
  let row (w : Fin 13) : Block := {h,w}
  have hwH (w) (hw : w ∈ N) : w ∉ H := disjoint_left.mp hdis (hNW hw)
  have hwne (w) (hw : w ∈ N) : w ≠ h := fun eq => hwH w hw (eq ▸ hh)
  have hrinj : Set.InjOn row N := by
    intro x hx y hy eq
    have hm : x ∈ row y := eq ▸ (show x ∈ row x from mem_insert_of_mem (mem_singleton_self x))
    change x ∈ ({h,y} : Block) at hm
    simpa [hwne x hx] using hm
  let C : Block := univ \ hitColors M c h
  have hcC : 13 ≤ C.card + deg M h := by
    have he : C.card = 13 - (hitColors M c h).card := by simp [C,card_sdiff_of_subset]
    have hl : (hitColors M c h).card ≤ deg M h := card_image_le
    omega
  have hcount : deg M h + N.card ≤ deg S h := by
    have hsub : inc M h ∪ N.image row ⊆ inc S h := by
      intro b hb
      rcases mem_union.mp hb with h1 | h2
      · exact mem_filter.mpr ⟨hMS (mem_filter.mp h1).1,(mem_filter.mp h1).2⟩
      · obtain ⟨w,hw,rfl⟩ := mem_image.mp h2
        exact mem_filter.mpr ⟨(hNS w hw).1,mem_insert_self _ _⟩
    have hdj : Disjoint (inc M h) (N.image row) := by
      rw [disjoint_left]; intro b hb hb'
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hb'
      exact (hNS w hw).2 (mem_filter.mp hb).1
    simpa only [deg,card_union_of_disjoint hdj,card_image_of_injOn hrinj] using card_le_card hsub
  obtain ⟨f,hf,hav⟩ := assignColors N C (hitColors M c) (by
    intro X hX hn B hBC hb
    by_contra! hfail
    have hNX := card_le_card hX
    have hb5 : 5 ≤ B.card := by
      rcases hfirst with h9 | ⟨h4,hcov⟩
      · omega
      · by_contra! hsmall
        have hbpos : 0 < B.card := by omega
        obtain ⟨g,hg⟩ := card_pos.mp hbpos
        have := hcov g X (hX.trans hNW) (fun w hw => hb w hw hg)
        omega
    let K := D.filter (fun a => c a ∈ B)
    have hk : K.card ≤ B.card := by
      have he := card_image_of_injOn (hi.mono (show (K : Set Block) ⊆ D from fun _ hx => (mem_filter.mp hx).1))
      have hs : K.image c ⊆ B := image_subset_iff.mpr fun _ ha => (mem_filter.mp ha).2
      simpa [he] using card_le_card hs
    have hpoint (w) (hw : w ∈ X) : B.card ≤ deg K w + 2 := by
      have hs : B ⊆ (inc K w).image c ∪ (inc (M \ D) w).image c := by
        intro g hg
        obtain ⟨b,hb',eq⟩ := mem_image.mp (hb w hw hg)
        obtain ⟨hm,hw'⟩ := mem_filter.mp hb'
        by_cases hd : b ∈ D
        · exact mem_union_left _ (mem_image.mpr ⟨b,mem_filter.mpr ⟨mem_filter.mpr ⟨hd,eq ▸ hg⟩,hw'⟩,eq⟩)
        · exact mem_union_right _ (mem_image.mpr ⟨b,mem_filter.mpr ⟨mem_sdiff.mpr ⟨hm,hd⟩,hw'⟩,eq⟩)
      have he : deg (M \ D) w ≤ 2 := by
        have h := pencil hL ((sdiff_subset.trans hMS).trans hSL) w (H.erase h)
          (fun hx => hwH w (hX hw) (mem_of_mem_erase hx)) (by
            intro b hb1 hbw
            obtain ⟨z,hz⟩ := hout b hb1
            have hzh : z ≠ h := by
              intro hez
              subst z
              have eq := unique_block_of_pair hL (hwne w (hX hw)).symm
                (hSL (hMS (mem_sdiff.mp hb1).1)) (hSL (hNS w (hX hw)).1)
                (mem_inter.mp hz).1 hbw (mem_insert_self h {w}) (mem_insert_of_mem (mem_singleton_self w))
              exact (hNS w (hX hw)).2 (eq ▸ (mem_sdiff.mp hb1).1)
            exact ⟨z,mem_inter.mpr ⟨(mem_inter.mp hz).1,mem_erase.mpr ⟨hzh,(mem_inter.mp hz).2⟩⟩⟩)
        rwa [card_erase_of_mem hh,hH] at h
      exact ((card_le_card hs).trans (card_union_le _ _)).trans
        (Nat.add_le_add card_image_le (card_image_le.trans he))
    obtain ⟨w,hw⟩ := hn
    have h6 : B.card ≤ 6 := by
      have h1 := hpoint w hw
      have h2 := (degMono (show K ⊆ D from filter_subset _ _) w).trans
        (lowPencil hL (hDS.trans hSL) hW hD w)
      omega
    obtain ⟨Y,hYX,hY⟩ := exists_subset_card_eq (show 3 ≤ X.card by omega)
    have hsum : Y.card * B.card ≤ (∑ v ∈ Y, deg K v) + Y.card * 2 := by
      simpa [sum_add_distrib] using sum_le_sum (fun v (hv : v ∈ Y) => hpoint v (hYX hv))
    rw [incCount,hY] at hsum
    have hlin := sum_pairs_in_subset (S := K)
      (fun a ha b hb => hL.hinter a (hSL (hDS (mem_filter.mp ha).1)) b (hSL (hDS (mem_filter.mp hb).1))) Y
    rw [hY] at hlin
    have he (a : Block) (_ : a ∈ K) : 2 * (a ∩ Y).card ≤ 2 + (a ∩ Y).card * ((a ∩ Y).card - 1) := by
      have hu := (card_le_card (inter_subset_right (s₁ := a) (s₂ := Y))).trans_eq hY
      interval_cases (a ∩ Y).card <;> decide
    have hh' := sum_le_sum he
    rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul] at hh'
    omega)
  let c' (a : Block) := if a ∈ M then c a else if w : ∃ v ∈ N, row v = a then f w.choose else 0
  have hM (a) (ha : a ∈ M) : c' a = c a := if_pos ha
  have hR (v) (hv : v ∈ N) : c' (row v) = f v := by
    have hex : ∃ w ∈ N, row w = row v := ⟨v,hv,rfl⟩
    simp only [c',if_neg (show row v ∉ M from (hNS v hv).2),dif_pos hex]
    rw [hrinj hex.choose_spec.1 hv hex.choose_spec.2]
  have hcross (a) (ha : a ∈ M) (v) (hv : v ∈ N) (hint : (row v ∩ a).Nonempty) : c' (row v) ≠ c' a := by
    rw [hM a ha,hR v hv]
    obtain ⟨w,hw⟩ := hint
    obtain ⟨hr,hwa⟩ := mem_inter.mp hw
    rcases mem_insert.mp hr with rfl | hwv
    · exact fun eq => (mem_sdiff.mp (mem_sdiff.mp (hav v hv)).1).2 (mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,hwa⟩,eq.symm⟩)
    · obtain rfl := mem_singleton.mp hwv
      exact fun eq => (mem_sdiff.mp (hav w hv)).2 (mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,hwa⟩,eq.symm⟩)
  refine ⟨c',?_,hM⟩
  intro a ha b hb hab hint
  rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
  · simpa [hM a ha,hM b hb] using hc a ha b hb hab hint
  · obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
    exact (hcross a ha v hv (by simpa only [inter_comm (row v) a] using hint)).symm
  · obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
    exact hcross b hb v hv hint
  · obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
    exact fun eq => hab (congrArg row (hf hu hv ((hR u hu).symm.trans (eq.trans (hR v hv)))))

end E19ThreeCenters
end

open Finset E19ThreeCenters in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
  classical
  intro L hs hl hp _ ht S hSL hd hH h3 _
  let space : IsLinSpace L := ⟨hs,hl,hp⟩
  change Colorable S 13
  by_contra hnot
  have h38 := (card_le_card hSL).trans (total_bound space ht h3)
  let H : Block := univ.filter (fun v => 9 ≤ deg S v)
  let W := univ \ H
  change H.card = 3 at hH
  have hW : W.card = 10 := by simp [W,card_sdiff_of_subset,hH]
  have dis : Disjoint W H := disjoint_sdiff_self_left
  have hhi (v) (hv : v ∈ H) : 9 ≤ deg S v := (mem_filter.mp hv).2
  have hmeet (a) (ha : a ∈ S) (ha' : a.card = 2) : (a ∩ H).Nonempty := by
    obtain ⟨u,v,huv,rfl⟩ := card_eq_two.mp ha'
    rcases must_hit_high space hSL hnot hd huv ha h38 h3 with h | h
    · exact ⟨u,mem_inter.mpr ⟨mem_insert_self _ _,mem_filter.mpr ⟨mem_univ _,h⟩⟩⟩
    · exact ⟨v,mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self _),mem_filter.mpr ⟨mem_univ _,h⟩⟩⟩
  let D := S.filter (fun a => a ⊆ W)
  let E := S.filter (fun a => (a ∩ H).Nonempty ∧ (3 ≤ a.card ∨ a ⊆ H))
  have hDS : D ⊆ S := filter_subset _ _
  have hES : E ⊆ S := filter_subset _ _
  have hD (a) (ha : a ∈ D) : a ⊆ W ∧ a.card = 3 := by
    refine ⟨(mem_filter.mp ha).2,?_⟩
    have h2 := hs a (hSL (hDS ha))
    have ht' := h3 a (hSL (hDS ha))
    by_contra hn
    obtain ⟨v,hv⟩ := hmeet a (hDS ha) (by omega)
    exact disjoint_left.mp dis ((mem_filter.mp ha).2 (mem_inter.mp hv).1) (mem_inter.mp hv).2
  have hE (a) (ha : a ∈ E) : (a ∩ H).Nonempty ∧ (a ∩ W).card ≤ 2 := by
    have ha' := (mem_filter.mp ha).2.1
    refine ⟨ha',?_⟩
    have hw : a ∩ W = a \ H := by ext i; simp [W]
    have := card_sdiff_add_card_inter a H
    have := card_pos.mpr ha'
    have := h3 a (hSL (hES ha))
    rw [hw]; omega
  have h2s : ∀ a ∈ S, 2 ≤ a.card := fun a ha => hs a (hSL ha)
  have hls : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1 :=
    fun a ha b hb => hl a (hSL ha) b (hSL hb)
  have hsum (v) := deg_add_deg_L3_le_twelve h2s hls v
  have hEc : E.card ≤ 13 := by
    have hsub : E ⊆ H.biUnion (inc (L3 S)) ∪ H.powersetCard 2 := by
      intro a ha
      obtain ⟨hh,he⟩ := (mem_filter.mp ha).2
      by_cases h3' : 3 ≤ a.card
      · obtain ⟨v,hv⟩ := hh
        exact mem_union_left _ (mem_biUnion.mpr ⟨v,(mem_inter.mp hv).2,
          mem_filter.mpr ⟨mem_filter.mpr ⟨hES ha,h3'⟩,(mem_inter.mp hv).1⟩⟩)
      · exact mem_union_right _ (mem_powersetCard.mpr ⟨he.resolve_left h3',by have := h2s a (hES ha); omega⟩)
    have hcap : ∑ v ∈ H, (inc (L3 S) v).card ≤ H.card * 3 := by
      apply (sum_le_sum (g := fun _ => 3) ?_).trans_eq (by simp)
      intro v hv
      change deg (L3 S) v ≤ 3
      have := hhi v hv
      have := hsum v
      omega
    have hb := (card_le_card hsub).trans (card_union_le _ _)
    have hu := card_biUnion_le (s := H) (t := inc (L3 S))
    rw [card_powersetCard,hH] at hb
    rw [hH] at hcap
    norm_num at hb
    omega
  have hedeg (h) (hh : h ∈ H) : deg E h ≤ deg (L3 S) h + 2 := by
    let J := E \ L3 S
    have hj : deg J h ≤ 2 := by
      have hz := pencil space ((sdiff_subset.trans hES).trans hSL) h (H.erase h) (notMem_erase _ _) (by
        intro a ha hha
        obtain ⟨haE,ha3⟩ := mem_sdiff.mp ha
        have hlt : ¬ 3 ≤ a.card := fun hc => ha3 (mem_filter.mpr ⟨hES haE,hc⟩)
        have hsub := (mem_filter.mp haE).2.2.resolve_left hlt
        have h2 := h2s a (hES haE)
        have hpos : 0 < (a.erase h).card := by rw [card_erase_of_mem hha]; omega
        obtain ⟨v,hv⟩ := card_pos.mp hpos
        exact ⟨v,mem_inter.mpr ⟨mem_of_mem_erase hv,mem_erase.mpr ⟨(mem_erase.mp hv).1,hsub (mem_of_mem_erase hv)⟩⟩⟩)
      rwa [card_erase_of_mem hh,hH] at hz
    have hsub : inc E h ⊆ inc (L3 S) h ∪ inc J h := by
      intro a ha
      by_cases h : a ∈ L3 S
      · exact mem_union_left _ (mem_filter.mpr ⟨h,(mem_filter.mp ha).2⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp ha).1,h⟩,(mem_filter.mp ha).2⟩)
    exact ((card_le_card hsub).trans (card_union_le _ _)).trans (Nat.add_le_add_left hj _)
  let N (h : Fin 13) := W.filter (fun w => ({h,w} : Block) ∈ S)
  let R (h : Fin 13) := (N h).image (fun w => ({h,w} : Block))
  let M (P : Block) := (D ∪ E) ∪ P.biUnion R
  have hmS (P) : M P ⊆ S := by
    intro a ha
    rcases mem_union.mp ha with h | h
    · exact union_subset hDS hES h
    · obtain ⟨v,_,hv⟩ := mem_biUnion.mp h
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
      exact (mem_filter.mp hw).2
  have hdm (P) : D ⊆ M P := (subset_union_left.trans subset_union_left)
  have hzero : M ∅ = D ∪ E := by simp [M]
  have step (P : Block) (h : Fin 13) (hh : h ∈ H) (hn : h ∉ P)
      (hdeg : deg S h ≤ 10) (c : Block → Fin 13) (hc : IsProper (M P) 13 c)
      (hi : Set.InjOn c D)
      (hfirst : deg S h ≤ 9 ∨ (P = ∅ ∧ Set.InjOn c E)) :
      ∃ c' : Block → Fin 13, IsProper (M (insert h P)) 13 c' ∧ Set.InjOn c' D := by
    have hMP (a) (ha : a ∈ M P) (ha' : h ∈ a) : a ∈ E := by
      rcases mem_union.mp ha with he | hr
      · rcases mem_union.mp he with hd | he
        · exact (disjoint_left.mp dis ((hD a hd).1 ha') hh).elim
        · exact he
      · obtain ⟨v,hv,hv'⟩ := mem_biUnion.mp hr
        obtain ⟨w,hw,rfl⟩ := mem_image.mp hv'
        rcases mem_insert.mp ha' with heq | heq
        · exact (hn (heq ▸ hv)).elim
        · exact (disjoint_left.mp dis (mem_filter.mp hw).1 ((mem_singleton.mp heq) ▸ hh)).elim
    have hdeg' : deg (M P) h ≤ deg (L3 S) h + 2 :=
      (card_le_card (t := inc E h) (fun a ha => mem_filter.mpr ⟨hMP a (mem_filter.mp ha).1
        (mem_filter.mp ha).2,(mem_filter.mp ha).2⟩)).trans (hedeg h hh)
    have h9 := hhi h hh
    have h12 := hsum h
    obtain ⟨c',hc',heq⟩ := colorRow (H := H) (W := W) (N := N h) space hSL (hmS P) hDS hH hW dis hh
      (fun a ha => ⟨(hD a ha).1,(hD a ha).2.ge⟩) (by
        intro b hb
        have hnb : ¬ b ⊆ W := fun h => (mem_sdiff.mp hb).2 (mem_filter.mpr ⟨hmS P (mem_sdiff.mp hb).1,h⟩)
        obtain ⟨w,hw,hwn⟩ := not_subset.mp hnb
        exact ⟨w,mem_inter.mpr ⟨hw,by simpa [W] using hwn⟩⟩)
      (filter_subset _ _) (by
        intro w hw
        have hwW := (mem_filter.mp hw).1
        refine ⟨(mem_filter.mp hw).2,?_⟩
        intro hm
        have he := (mem_filter.mp (hMP _ hm (mem_insert_self _ _))).2.2
        have hne : h ≠ w := fun eq => disjoint_left.mp dis hwW (eq ▸ hh)
        rcases he with h3' | hH'
        · rw [card_pair hne] at h3'; omega
        · exact disjoint_left.mp dis hwW (hH' (mem_insert_of_mem (mem_singleton_self w))))
      hc hi hdeg (by omega) (by
        by_cases hh9 : deg S h ≤ 9
        · exact Or.inl hh9
        · obtain ⟨rfl,hin⟩ := hfirst.resolve_left hh9
          refine Or.inr ⟨by omega,?_⟩
          rw [hzero]
          exact smallSupport hi hin (fun a ha => (hD a ha).2.le) (fun a ha => (hE a ha).2))
    have hstep : M (insert h P) = M P ∪ R h := by
      ext a; simp [M, or_assoc, or_comm]
    refine ⟨c',hstep ▸ hc',?_⟩
    intro a ha b hb he
    exact hi ha hb ((heq a (hdm P ha)).symm.trans (he.trans (heq b (hdm P hb))))
  obtain ⟨x,y,z,hxy,hxz,hyz,heH,hx,hy,hz⟩ := orderedCenters space hSL h3 ht hH hhi
  obtain ⟨c0,hc0,hd0,he0⟩ := initColor space (hDS.trans hSL) (hES.trans hSL) hD hE dis hH hW hEc
  obtain ⟨c1,hc1,hd1⟩ := step ∅ x (by simp [heH]) (notMem_empty _) hx c0
    (hzero ▸ hc0) hd0 (Or.inr ⟨rfl,he0⟩)
  obtain ⟨c2,hc2,hd2⟩ := step {x} y (by simp [heH]) (by simp [hxy.symm]) (by omega)
    c1 hc1 hd1 (Or.inl hy)
  obtain ⟨c3,hc3,_⟩ := step {y,x} z (by simp [heH]) (by simp [hyz.symm,hxz.symm]) (by omega)
    c2 hc2 hd2 (Or.inl hz)
  apply hnot
  refine ⟨c3,?_⟩
  have hfull : S ⊆ M {z,y,x} := by
    intro a ha
    by_cases hw : a ⊆ W
    · exact hdm _ (mem_filter.mpr ⟨ha,hw⟩)
    obtain ⟨u,hu,hu'⟩ := not_subset.mp hw
    have huH : u ∈ H := by simpa [W] using hu'
    by_cases hE' : 3 ≤ a.card ∨ a ⊆ H
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨ha,⟨u,mem_inter.mpr ⟨hu,huH⟩⟩,hE'⟩))
    push Not at hE'
    have h2 : a.card = 2 := by have := h2s a ha; omega
    obtain ⟨v,hv,hv'⟩ := not_subset.mp hE'.2
    have huv : u ≠ v := fun eq => hv' (eq ▸ huH)
    have heq : ({u,v} : Block) = a := eq_of_subset_of_card_le
      (by intro w hw; simp only [mem_insert,mem_singleton] at hw; rcases hw with rfl | rfl <;> assumption)
      (by rw [card_pair huv,h2])
    refine mem_union_right _ (mem_biUnion.mpr ⟨u,?_,mem_image.mpr ⟨v,mem_filter.mpr ⟨?_,heq ▸ ha⟩,heq⟩⟩)
    · simpa [heH,or_assoc,or_comm,or_left_comm] using huH
    · simp [W,hv']
  exact fun a ha b hb => hc3 a (hfull ha) b (hfull hb)

