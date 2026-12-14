import OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R2_H2_R1
import Mathlib.Tactic

/-!
# Sumner's conjecture for oriented paths (2n - 2 vertices)

Every oriented path on `n ≥ 2` vertices embeds in every tournament on `2n - 2` vertices.

Proof outline:
1. Take a local median order `σ : Fin m ≃ V` of the tournament `G` (maximizing the number of
   forward arcs). It satisfies `G.Adj (σ a) (σ (a + 1))` and, for all `a < b`, at least half of
   the vertices in `(a, b]` are out-neighbors of `σ a`.
2. Decompose the path's `n - 1` arc directions (`List Bool`) into maximal runs of backward
   (`false`) arcs separated by forward (`true`) arcs, with run sizes `r₀, r₁, …, r_{s-1} ≥ 1`.
3. Embed the runs sequentially left-to-right along `σ`: each backward run of size `r'` sits as
   a descending consecutive block `[q - r' + 1, q]` where `q ≥ end + r' - 1` is an out-neighbor
   of the previous run's last vertex `p = end - r`. By half-dominance on `[p, p + 2(r + r' - 2) + 1]`,
   a valid `q` always exists within total budget `budget runs = r₀ + ∑ (rⱼ + 2 rⱼ₊₁ - 2)`.
4. For non-monotone paths, `budget (runsOf ds) + budget (runsOf (ds.map (!))) ≤ 4n - 4`, so
   either the path embeds in `G` or its reversal embeds in `G^rev`, always within `2n - 2` vertices.
-/

namespace OMA.SumnerOrientedPaths

open SimpleGraph Digraph SumnerUniversalTournamentConjecture

/- ## Section 1: Basic tournament helpers -/

lemma ne_of_tourn_adj {V : Type*} {G : Digraph V} (hG : G.IsTournament)
    {u v : V} (h : G.Adj u v) : u ≠ v :=
  fun heq => hG.1 u (heq ▸ h)

lemma tourn_adj_iff_not_rev {V : Type*} {G : Digraph V} (hG : G.IsTournament)
    {u v : V} (hne : u ≠ v) : G.Adj u v ↔ ¬ G.Adj v u :=
  hG.2 u v hne

lemma isTournament_rev {V : Type*} {G : Digraph V} (hG : G.IsTournament) :
    (⟨fun u v => G.Adj v u⟩ : Digraph V).IsTournament :=
  ⟨fun v => hG.1 v, fun u v huv => hG.2 v u huv.symm⟩

/- ## Section 2: Local median order via maximum forward-arc ordering -/

lemma card_filter_split {α : Type*} [DecidableEq α] (A : Finset α)
    (p : α → Prop) [DecidablePred p] :
    A.card = (A.filter fun x => ¬ p x).card + (A.filter p).card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter] at hx1 hx2
    exact hx1.2 hx2.2

def fwdScore {V : Type*} {m : ℕ} (G : Digraph V) [DecidableRel G.Adj] (σ : Fin m ≃ V) : ℕ :=
  ((Finset.univ : Finset (Fin m × Fin m)).filter
    fun p => p.1 < p.2 ∧ G.Adj (σ p.1) (σ p.2)).card

/-- Cyclic shift on `[a, b]` sending `b ↦ a`, `k ↦ k + 1` for `a ≤ k < b`, and fixing others. -/
def shiftRightEquiv {m : ℕ} (a b : Fin m) (hab : a < b) : Fin m ≃ Fin m where
  toFun k :=
    if h1 : k = b then a
    else if h2 : a ≤ k ∧ k < b then ⟨k.1 + 1, by omega⟩
    else k
  invFun k :=
    if h1 : k = a then b
    else if h2 : a < k ∧ k ≤ b then ⟨k.1 - 1, by omega⟩
    else k
  left_inv k := by
    by_cases hk1 : k = b
    · subst hk1; simp
    · by_cases hk2 : a ≤ k ∧ k < b
      · have hne : (⟨k.1 + 1, by omega⟩ : Fin m) ≠ a := by
          intro heq
          have : k.1 + 1 = a.1 := congrArg Fin.val heq
          have : a.1 ≤ k.1 := hk2.1
          omega
        have hlt : a < (⟨k.1 + 1, by omega⟩ : Fin m) := by
          change a.1 < k.1 + 1; have : a.1 ≤ k.1 := hk2.1; omega
        have hle : (⟨k.1 + 1, by omega⟩ : Fin m) ≤ b := by
          change k.1 + 1 ≤ b.1; have : k.1 < b.1 := hk2.2; omega
        have hcond : a < (⟨k.1 + 1, by omega⟩ : Fin m) ∧ (⟨k.1 + 1, by omega⟩ : Fin m) ≤ b :=
          ⟨hlt, hle⟩
        simp only [dif_neg hk1, dif_pos hk2, dif_neg hne, dif_pos hcond]
        ext; simp
      · have hne : k ≠ a := by
          intro h; subst h; exact hk2 ⟨le_refl _, hab⟩
        have hnot : ¬ (a < k ∧ k ≤ b) := by
          intro ⟨h1, h2⟩
          apply hk2
          exact ⟨le_of_lt h1, lt_of_le_of_ne h2 hk1⟩
        simp only [dif_neg hk1, dif_neg hk2, dif_neg hne, dif_neg hnot]
  right_inv k := by
    by_cases hk1 : k = a
    · subst hk1; simp
    · by_cases hk2 : a < k ∧ k ≤ b
      · have hne : (⟨k.1 - 1, by omega⟩ : Fin m) ≠ b := by
          intro heq
          have : k.1 - 1 = b.1 := congrArg Fin.val heq
          have : k.1 ≤ b.1 := hk2.2
          have : a.1 < k.1 := hk2.1
          omega
        have hle : a ≤ (⟨k.1 - 1, by omega⟩ : Fin m) := by
          change a.1 ≤ k.1 - 1; have : a.1 < k.1 := hk2.1; omega
        have hlt : (⟨k.1 - 1, by omega⟩ : Fin m) < b := by
          change k.1 - 1 < b.1; have : k.1 ≤ b.1 := hk2.2; have : a.1 < k.1 := hk2.1; omega
        have hcond : a ≤ (⟨k.1 - 1, by omega⟩ : Fin m) ∧ (⟨k.1 - 1, by omega⟩ : Fin m) < b :=
          ⟨hle, hlt⟩
        simp only [dif_neg hk1, dif_pos hk2, dif_neg hne, dif_pos hcond]
        ext; have : a.1 < k.1 := hk2.1; change (k.1 - 1) + 1 = k.1; omega
      · have hne : k ≠ b := by
          intro h; subst h; exact hk2 ⟨hab, le_refl _⟩
        have hnot : ¬ (a ≤ k ∧ k < b) := by
          intro ⟨h1, h2⟩
          apply hk2
          exact ⟨lt_of_le_of_ne h1 (Ne.symm hk1), le_of_lt h2⟩
        simp only [dif_neg hk1, dif_neg hk2, dif_neg hne, dif_neg hnot]

lemma shiftRightEquiv_lt_iff {m : ℕ} (a b : Fin m) (hab : a < b) (i j : Fin m) (hij : i < j) :
    shiftRightEquiv a b hab i < shiftRightEquiv a b hab j ↔ ¬ (j = b ∧ a ≤ i) := by
  by_cases hj_b : j = b
  · subst hj_b
    have hi_ne_b : i ≠ j := ne_of_lt hij
    have hjb : shiftRightEquiv a j hab j = a := by simp [shiftRightEquiv]
    rw [hjb]
    by_cases hai : a ≤ i
    · have hi_lt_j : i < j := hij
      have hsi : shiftRightEquiv a j hab i = ⟨i.1 + 1, by omega⟩ := by
        simp [shiftRightEquiv, hi_ne_b, hai, hi_lt_j]
      rw [hsi]
      simp only [hai, true_and, not_true_eq_false, iff_false, not_lt]
      change a.1 ≤ i.1 + 1
      have : a.1 ≤ i.1 := hai; omega
    · have hsi : shiftRightEquiv a j hab i = i := by
        simp [shiftRightEquiv, hi_ne_b, hai]
      rw [hsi]
      simp only [hai, and_false, not_false_eq_true, iff_true]
      exact lt_of_not_ge hai
  · simp only [hj_b, false_and, not_false_eq_true, iff_true]
    by_cases hi_b : i = b
    · subst hi_b
      have hsi : shiftRightEquiv a i hab i = a := by simp [shiftRightEquiv]
      have hnotj : ¬ (a ≤ j ∧ j < i) := fun h => not_lt_of_gt hij h.2
      have hsj : shiftRightEquiv a i hab j = j := by
        simp [shiftRightEquiv, hj_b, hnotj]
      rw [hsi, hsj]
      exact lt_trans hab hij
    · by_cases hai : a ≤ i ∧ i < b <;> by_cases haj : a ≤ j ∧ j < b
      · simp only [shiftRightEquiv, Equiv.coe_fn_mk, dif_neg hi_b, dif_neg hj_b,
          dif_pos hai, dif_pos haj]
        change i.1 + 1 < j.1 + 1; exact Nat.add_lt_add_right hij 1
      · simp only [shiftRightEquiv, Equiv.coe_fn_mk, dif_neg hi_b, dif_neg hj_b,
          dif_pos hai, dif_neg haj]
        have hbj : b < j := by
          by_contra h
          exact haj ⟨le_trans hai.1 (le_of_lt hij), lt_of_le_of_ne (le_of_not_gt h) hj_b⟩
        change i.1 + 1 < j.1
        have : i.1 < b.1 := hai.2
        have : b.1 < j.1 := hbj
        omega
      · simp only [shiftRightEquiv, Equiv.coe_fn_mk, dif_neg hi_b, dif_neg hj_b,
          dif_neg hai, dif_pos haj]
        change i.1 < j.1 + 1
        have : i.1 < j.1 := hij; omega
      · simp only [shiftRightEquiv, Equiv.coe_fn_mk, dif_neg hi_b, dif_neg hj_b,
          dif_neg hai, dif_neg haj]
        exact hij

lemma median_right_of_max {V : Type*} [Fintype V] [DecidableEq V]
    {m : ℕ} (G : Digraph V) [DecidableRel G.Adj] (hG : G.IsTournament)
    (σ : Fin m ≃ V) (hmax : ∀ σ' : Fin m ≃ V, fwdScore G σ' ≤ fwdScore G σ)
    (a b : Fin m) (hab : a < b) :
    b.1 - a.1 ≤ 2 * ((Finset.univ : Finset (Fin m)).filter
      fun k => a < k ∧ k ≤ b ∧ G.Adj (σ a) (σ k)).card := by
  let τ := shiftRightEquiv a b hab
  let σ' : Fin m ≃ V := τ.trans σ
  have hle : fwdScore G σ' ≤ fwdScore G σ := hmax σ'
  let S : Finset (Fin m × Fin m) := Finset.univ.filter fun p => p.1 < p.2 ∧ G.Adj (σ p.1) (σ p.2)
  let S' : Finset (Fin m × Fin m) := Finset.univ.filter fun p => p.1 < p.2 ∧ G.Adj (σ' p.1) (σ' p.2)
  let F : Finset (Fin m) := Finset.univ.filter fun k => a < k ∧ k ≤ b ∧ G.Adj (σ a) (σ k)
  let B : Finset (Fin m) := Finset.univ.filter fun k => a < k ∧ k ≤ b ∧ ¬ G.Adj (σ a) (σ k)
  let Φ : Fin m × Fin m ≃ Fin m × Fin m := Equiv.prodCongr τ τ
  let S'_same := S'.filter fun p => ¬ (p.2 = b ∧ a ≤ p.1)
  let S'_flip := S'.filter fun p => p.2 = b ∧ a ≤ p.1
  let S_same := S.filter fun p => ¬ (p.1 = a ∧ p.2 ≤ b)
  let S_flip := S.filter fun p => p.1 = a ∧ p.2 ≤ b
  have hS'_split : S'.card = S'_same.card + S'_flip.card :=
    card_filter_split S' (fun p => p.2 = b ∧ a ≤ p.1)
  have hS_split : S.card = S_same.card + S_flip.card :=
    card_filter_split S (fun p => p.1 = a ∧ p.2 ≤ b)
  have hsame : S'_same.card = S_same.card := by
    refine Finset.card_bij (fun p _ => Φ p) ?_ ?_ ?_
    · intro p hp
      simp only [S'_same, S', Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rcases hp with ⟨⟨hlt, hadj⟩, hnf⟩
      simp only [S_same, S, Φ, Equiv.prodCongr_apply, Finset.mem_filter,
        Finset.mem_univ, true_and]
      have hτlt : τ p.1 < τ p.2 := (shiftRightEquiv_lt_iff a b hab p.1 p.2 hlt).2 hnf
      refine ⟨⟨hτlt, hadj⟩, ?_⟩
      rintro ⟨h1, h2⟩
      dsimp only [Prod.map] at h1 h2
      have hp1 : p.1 = b := by
        apply τ.injective
        rw [h1]
        simp [τ, shiftRightEquiv]
      have hbp2 : b < p.2 := hp1 ▸ hlt
      have hτ2 : τ p.2 = p.2 := by
        have hne : p.2 ≠ b := ne_of_gt hbp2
        have hnot : ¬ (a ≤ p.2 ∧ p.2 < b) := fun h => not_lt_of_gt hbp2 h.2
        simp [τ, shiftRightEquiv, hne, hnot]
      rw [hτ2] at h2
      exact not_lt_of_ge h2 hbp2
    · intro p₁ _ p₂ _ h
      exact Φ.injective h
    · intro q hq
      simp only [S_same, S, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      rcases hq with ⟨⟨hlt, hadj⟩, hnf⟩
      refine ⟨Φ.symm q, ?_, Φ.apply_symm_apply q⟩
      simp only [S'_same, S', Φ, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
        Finset.mem_filter, Finset.mem_univ, true_and]
      have hσ' : G.Adj (σ' (τ.symm q.1)) (σ' (τ.symm q.2)) := by
        simpa [σ'] using hadj
      have hq1_ne_a_or : ¬ (q.1 = a ∧ q.2 ≤ b) := hnf
      have hlt_inv : τ.symm q.1 < τ.symm q.2 := by
        by_contra hge
        have hle_inv : τ.symm q.2 ≤ τ.symm q.1 := le_of_not_gt hge
        rcases eq_or_lt_of_le hle_inv with heq | hlt2
        · exact ne_of_lt hlt (τ.symm.injective heq.symm)
        · have hnotlt : ¬ shiftRightEquiv a b hab (τ.symm q.2) < shiftRightEquiv a b hab (τ.symm q.1) := by
            change ¬ τ (τ.symm q.2) < τ (τ.symm q.1)
            simpa only [Equiv.apply_symm_apply] using not_lt_of_gt hlt
          have hflip := (shiftRightEquiv_lt_iff a b hab (τ.symm q.2) (τ.symm q.1) hlt2).not.mp hnotlt
          push Not at hflip
          have hq1a : q.1 = a := by
            rw [← τ.apply_symm_apply q.1, hflip.1]
            simp [τ, shiftRightEquiv]
          have hq2b : q.2 ≤ b := by
            by_contra hgt
            have hq2gt : b < q.2 := lt_of_not_ge hgt
            have : τ.symm q.2 = q.2 := by
              have hne : q.2 ≠ a := ne_of_gt (lt_trans hab hq2gt)
              have hnot : ¬ (a < q.2 ∧ q.2 ≤ b) := fun h => not_lt_of_ge h.2 hq2gt
              simp [τ, shiftRightEquiv, hne, hnot]
            rw [this, hflip.1] at hlt2
            exact not_lt_of_gt hq2gt hlt2
          exact hq1_ne_a_or ⟨hq1a, hq2b⟩
      have hnf' : ¬ (τ.symm q.2 = b ∧ a ≤ τ.symm q.1) := by
        have hlt' : shiftRightEquiv a b hab (τ.symm q.1) < shiftRightEquiv a b hab (τ.symm q.2) := by
          change τ (τ.symm q.1) < τ (τ.symm q.2)
          simpa only [Equiv.apply_symm_apply] using hlt
        exact (shiftRightEquiv_lt_iff a b hab (τ.symm q.1) (τ.symm q.2) hlt_inv).mp hlt'
      exact ⟨⟨hlt_inv, hσ'⟩, hnf'⟩
  have hS_flip_card : S_flip.card = F.card := by
    refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
    · intro p hp
      simp only [S_flip, S, F, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rcases hp with ⟨⟨hlt, hadj⟩, h1, h2⟩
      rw [h1] at hlt hadj
      exact ⟨hlt, h2, hadj⟩
    · intro p₁ hp₁ p₂ hp₂ h
      simp only [S_flip, Finset.mem_filter] at hp₁ hp₂
      exact Prod.ext (hp₁.2.1.trans hp₂.2.1.symm) h
    · intro k hk
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      refine ⟨(a, k), ?_, rfl⟩
      simp only [S_flip, S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨hk.1, hk.2.2⟩, hk.2.1⟩
  have hS'_flip_card : S'_flip.card = B.card := by
    refine Finset.card_bij (fun p _ => τ p.1) ?_ ?_ ?_
    · intro p hp
      simp only [S'_flip, S', B, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rcases hp with ⟨⟨hlt, hadj⟩, h2, h1⟩
      rw [h2] at hlt hadj
      have hne_b : p.1 ≠ b := ne_of_lt hlt
      have hτ1 : τ p.1 = ⟨p.1.1 + 1, by omega⟩ := by
        simp [τ, shiftRightEquiv, hne_b, h1, hlt]
      have hτ2 : τ b = a := by simp [τ, shiftRightEquiv]
      have hadj' : G.Adj (σ (τ p.1)) (σ a) := by
        simpa [σ', hτ2] using hadj
      have hgt : a < τ p.1 := by rw [hτ1]; change a.1 < p.1.1 + 1; have : a.1 ≤ p.1.1 := h1; omega
      have hle_b : τ p.1 ≤ b := by rw [hτ1]; change p.1.1 + 1 ≤ b.1; exact hlt
      have hnot : ¬ G.Adj (σ a) (σ (τ p.1)) :=
        fun h => (tourn_adj_iff_not_rev hG (σ.injective.ne (ne_of_lt hgt))).mp h hadj'
      exact ⟨hgt, hle_b, hnot⟩
    · intro p₁ hp₁ p₂ hp₂ h
      simp only [S'_flip, Finset.mem_filter] at hp₁ hp₂
      exact Prod.ext (τ.injective h) (hp₁.2.1.trans hp₂.2.1.symm)
    · intro k hk
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      have hkm : k.1 - 1 < m := by omega
      let i : Fin m := ⟨k.1 - 1, hkm⟩
      have hai : a ≤ i := by change a.1 ≤ k.1 - 1; have : a.1 < k.1 := hk.1; omega
      have hib : i < b := by change k.1 - 1 < b.1; have : a.1 < k.1 := hk.1; have : k.1 ≤ b.1 := hk.2.1; omega
      have hτi : τ i = k := by
        have hne : i ≠ b := ne_of_lt hib
        have hcond : a ≤ i ∧ i < b := ⟨hai, hib⟩
        simp only [τ, shiftRightEquiv, Equiv.coe_fn_mk, dif_neg hne, dif_pos hcond]
        ext; have : a.1 < k.1 := hk.1; change (k.1 - 1) + 1 = k.1; omega
      have hτb : τ b = a := by simp [τ, shiftRightEquiv]
      have hadj' : G.Adj (σ k) (σ a) :=
        (tourn_adj_iff_not_rev hG (σ.injective.ne (ne_of_gt hk.1))).mpr hk.2.2
      refine ⟨(i, b), ?_, hτi⟩
      simp only [S'_flip, S', Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨hib, ?_⟩, hai⟩
      simpa [σ', hτi, hτb] using hadj'
  have hB_le_F : B.card ≤ F.card := by
    have h1 : S'.card ≤ S.card := hle
    omega
  have hFB_sum : F.card + B.card = b.1 - a.1 := by
    have hunion : (F ∪ B).card = F.card + B.card := by
      refine Finset.card_union_of_disjoint ?_
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [F, B, Finset.mem_filter] at hx1 hx2
      exact hx2.2.2.2 hx1.2.2.2
    rw [← hunion]
    have hbij : (F ∪ B).card = (Finset.Ioc a.1 b.1).card := by
      refine Finset.card_bij (fun k _ => k.1) ?_ ?_ ?_
      · intro k hk
        simp only [F, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_Ioc] at hk ⊢
        rcases hk with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> exact ⟨h1, h2⟩
      · intro k₁ _ k₂ _ h; exact Fin.ext h
      · intro x hx
        simp only [Finset.mem_Ioc] at hx
        refine ⟨⟨x, by omega⟩, ?_, rfl⟩
        simp only [F, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases h : G.Adj (σ a) (σ ⟨x, by omega⟩)
        · exact Or.inl ⟨hx.1, hx.2, h⟩
        · exact Or.inr ⟨hx.1, hx.2, h⟩
    rw [hbij, Nat.card_Ioc]
  change b.1 - a.1 ≤ 2 * F.card
  omega

lemma exists_local_median {V : Type*} [Fintype V] [DecidableEq V]
    {m : ℕ} (hm : Fintype.card V = m) (G : Digraph V) [DecidableRel G.Adj] (hG : G.IsTournament) :
    ∃ σ : Fin m ≃ V,
      (∀ a b : Fin m, a < b →
        b.1 - a.1 ≤ 2 * ((Finset.univ : Finset (Fin m)).filter
          fun k => a < k ∧ k ≤ b ∧ G.Adj (σ a) (σ k)).card) ∧
      (∀ i : ℕ, (hi : i + 1 < m) → G.Adj (σ ⟨i, by omega⟩) (σ ⟨i + 1, hi⟩)) := by
  have heq : Nonempty (Fin m ≃ V) := ⟨(Fintype.equivFinOfCardEq hm).symm⟩
  have hne : (Finset.univ : Finset (Fin m ≃ V)).Nonempty :=
    Finset.univ_nonempty_iff.mpr heq
  obtain ⟨σ, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin m ≃ V)) (fwdScore G) hne
  have hright := median_right_of_max G hG σ (fun σ' => hmax σ' (Finset.mem_univ σ'))
  refine ⟨σ, hright, ?_⟩
  intro i hi
  let a : Fin m := ⟨i, by omega⟩
  let b : Fin m := ⟨i + 1, hi⟩
  have hab : a < b := Nat.lt_succ_self i
  have hcard := hright a b hab
  have hpos : 0 < ((Finset.univ : Finset (Fin m)).filter
      fun k => a < k ∧ k ≤ b ∧ G.Adj (σ a) (σ k)).card := by
    have : b.1 - a.1 = 1 := by simp [a, b]
    omega
  obtain ⟨k, hk⟩ := Finset.card_pos.mp hpos
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
  have hkb : k = b := by
    ext
    change k.1 = i + 1
    have h1 : i < k.1 := hk.1
    have h2 : k.1 ≤ i + 1 := hk.2.1
    omega
  change G.Adj (σ a) (σ b)
  rw [← hkb]
  exact hk.2.2

/- ## Section 3: Backward-run decomposition of path directions and budget arithmetic -/

/-- Split a list of path directions (`true` = forward, `false` = backward) into maximal backward
runs, returning the list of vertex counts `r₀, r₁, …, r_{s-1} ≥ 1` of each run. -/
def runsOf : List Bool → List ℕ
  | [] => [1]
  | true :: ds => 1 :: runsOf ds
  | false :: ds =>
    match runsOf ds with
    | [] => [2]
    | r :: rs => (r + 1) :: rs

/-- Reconstruct the direction list from a list of positive run sizes. -/
def dirsOfRuns : List ℕ → List Bool
  | [] => []
  | [r] => List.replicate (r - 1) false
  | r :: r' :: rs => List.replicate (r - 1) false ++ true :: dirsOfRuns (r' :: rs)

lemma runsOf_ne_nil (ds : List Bool) : runsOf ds ≠ [] := by
  induction ds with
  | nil => simp [runsOf]
  | cons d ds ih =>
    cases d
    · simp only [runsOf]
      cases h : runsOf ds with
      | nil => simp
      | cons r rs => simp
    · simp [runsOf]

lemma runsOf_pos (ds : List Bool) : ∀ r ∈ runsOf ds, 1 ≤ r := by
  induction ds with
  | nil => intro r hr; simp [runsOf] at hr; omega
  | cons d ds ih =>
    cases d
    · simp only [runsOf]
      cases h : runsOf ds with
      | nil => intro r hr; simp at hr; omega
      | cons r0 rs =>
        intro r hr
        simp only [List.mem_cons] at hr
        rcases hr with rfl | hr
        · omega
        · exact ih r (h ▸ List.mem_cons_of_mem r0 hr)
    · intro r hr
      simp only [runsOf, List.mem_cons] at hr
      rcases hr with rfl | hr
      · omega
      · exact ih r hr

lemma runsOf_sum (ds : List Bool) : (runsOf ds).sum = ds.length + 1 := by
  induction ds with
  | nil => simp [runsOf]
  | cons d ds ih =>
    cases d
    · simp only [runsOf]
      cases h : runsOf ds with
      | nil => exact absurd h (runsOf_ne_nil ds)
      | cons r rs =>
        rw [h] at ih
        simp only [List.sum_cons, List.length_cons] at ih ⊢
        omega
    · simp only [runsOf, List.sum_cons, List.length_cons, ih]
      omega

lemma runsOf_length (ds : List Bool) : (runsOf ds).length = ds.count true + 1 := by
  induction ds with
  | nil => simp [runsOf]
  | cons d ds ih =>
    cases d
    · simp only [runsOf]
      cases h : runsOf ds with
      | nil => exact absurd h (runsOf_ne_nil ds)
      | cons r rs =>
        rw [h] at ih
        simp only [List.length_cons, List.count_cons, beq_iff_eq, Bool.false_eq_true,
          ↓reduceIte, add_zero] at ih ⊢
        exact ih
    · simp only [runsOf, List.length_cons, List.count_cons, beq_self_eq_true, ↓reduceIte, ih]

lemma dirsOfRuns_runsOf (ds : List Bool) : dirsOfRuns (runsOf ds) = ds := by
  induction ds with
  | nil => simp [runsOf, dirsOfRuns]
  | cons d ds ih =>
    cases d
    · simp only [runsOf]
      cases h : runsOf ds with
      | nil => exact absurd h (runsOf_ne_nil ds)
      | cons r rs =>
        have hr : 1 ≤ r := runsOf_pos ds r (h ▸ List.mem_cons_self)
        rw [h] at ih
        cases rs with
        | nil =>
          simp only [dirsOfRuns] at ih ⊢
          have : r + 1 - 1 = (r - 1) + 1 := by omega
          rw [this, List.replicate_succ, ih]
        | cons r' rs' =>
          simp only [dirsOfRuns] at ih ⊢
          have : r + 1 - 1 = (r - 1) + 1 := by omega
          rw [this, List.replicate_succ, List.cons_append, ih]
    · simp only [runsOf]
      cases h : runsOf ds with
      | nil => exact absurd h (runsOf_ne_nil ds)
      | cons r rs =>
        rw [h] at ih
        simp only [dirsOfRuns, Nat.sub_self, List.replicate_zero, List.nil_append, ih]

lemma runsOf_head_eq (ds : List Bool) (hds : ds ≠ []) :
    (runsOf ds).head (runsOf_ne_nil ds) = 1 ∧ ds.head hds = true ∨
    2 ≤ (runsOf ds).head (runsOf_ne_nil ds) ∧ ds.head hds = false := by
  cases ds with
  | nil => exact absurd rfl hds
  | cons d ds' =>
    cases d
    · right
      refine ⟨?_, rfl⟩
      obtain ⟨r, rs, hr⟩ := List.exists_cons_of_ne_nil (runsOf_ne_nil ds')
      have hr1 : 1 ≤ r := runsOf_pos ds' r (hr ▸ List.mem_cons_self)
      simp only [runsOf, hr, List.head_cons]
      omega
    · left
      exact ⟨by simp [runsOf], rfl⟩

lemma runsOf_getLast_ge_two_of_false (ds : List Bool) (hds : ds ≠ [])
    (hlast : ds.getLast hds = false) :
    2 ≤ (runsOf ds).getLast (runsOf_ne_nil ds) := by
  induction ds with
  | nil => exact absurd rfl hds
  | cons d ds' ih =>
    cases ds' with
    | nil =>
      simp only [List.getLast_singleton] at hlast
      subst hlast
      simp [runsOf]
    | cons d2 ds'' =>
      have hne' : d2 :: ds'' ≠ [] := List.cons_ne_nil _ _
      have hlast' : (d2 :: ds'').getLast hne' = false := by
        simpa [List.getLast_cons hne'] using hlast
      have hih := ih hne' hlast'
      cases d
      · obtain ⟨r, rs, hr⟩ := List.exists_cons_of_ne_nil (runsOf_ne_nil (d2 :: ds''))
        simp only [runsOf, hr]
        simp only [hr] at hih
        cases rs with
        | nil => simp only [List.getLast_singleton] at hih ⊢; omega
        | cons r' rs' =>
          simpa [List.getLast_cons (List.cons_ne_nil _ _)] using hih
      · simp only [runsOf]
        simpa [List.getLast_cons (runsOf_ne_nil _)] using hih

lemma dirsOfRuns_append_singleton (rs : List ℕ) (hrs : rs ≠ []) (r' : ℕ) :
    dirsOfRuns (rs ++ [r']) = dirsOfRuns rs ++ true :: List.replicate (r' - 1) false := by
  induction rs with
  | nil => exact absurd rfl hrs
  | cons r tl ih =>
    cases tl with
    | nil =>
      simp [dirsOfRuns]
    | cons r2 tl2 =>
      have hne : r2 :: tl2 ≠ [] := List.cons_ne_nil _ _
      simp only [List.cons_append, dirsOfRuns, List.append_assoc]
      rw [← List.cons_append, ih hne]

/-- Vertex budget for sequential left-to-right run embedding. -/
def budgetAux : ℕ → List ℕ → ℕ
  | _, [] => 0
  | prev, r :: rs => (prev + 2 * r - 2) + budgetAux r rs

def budget : List ℕ → ℕ
  | [] => 0
  | r :: rs => r + budgetAux r rs

lemma budgetAux_append_singleton (prev : ℕ) (rs : List ℕ) (r' : ℕ) :
    budgetAux prev (rs ++ [r']) =
      budgetAux prev rs + ((prev :: rs).getLast (List.cons_ne_nil _ _) + 2 * r' - 2) := by
  induction rs generalizing prev with
  | nil => simp [budgetAux]
  | cons r tl ih =>
    simp only [List.cons_append, budgetAux, ih r, add_assoc]
    rfl

lemma budget_append_singleton (rs : List ℕ) (hrs : rs ≠ []) (r' : ℕ) :
    budget (rs ++ [r']) = budget rs + (rs.getLast hrs + 2 * r' - 2) := by
  cases rs with
  | nil => exact absurd rfl hrs
  | cons r tl =>
    simp only [List.cons_append, budget, budgetAux_append_singleton, add_assoc]

lemma budgetAux_closed (prev : ℕ) (hprev : 1 ≤ prev) (rs : List ℕ) (hrs : ∀ r ∈ rs, 1 ≤ r) :
    budgetAux prev rs + 2 * rs.length + (prev :: rs).getLast (List.cons_ne_nil _ _) =
      prev + 3 * rs.sum := by
  induction rs generalizing prev with
  | nil => simp [budgetAux]
  | cons r tl ih =>
    have hr : 1 ≤ r := hrs r List.mem_cons_self
    have htl : ∀ x ∈ tl, 1 ≤ x := fun x hx => hrs x (List.mem_cons_of_mem r hx)
    have hih := ih r hr htl
    have hlast : (prev :: r :: tl).getLast (List.cons_ne_nil _ _) =
        (r :: tl).getLast (List.cons_ne_nil _ _) := rfl
    simp only [budgetAux, List.length_cons, List.sum_cons, hlast]
    omega

lemma budget_closed (rs : List ℕ) (hrs_ne : rs ≠ []) (hrs : ∀ r ∈ rs, 1 ≤ r) :
    budget rs + 2 * rs.length + rs.head hrs_ne + rs.getLast hrs_ne =
      3 * rs.sum + 2 := by
  cases rs with
  | nil => exact absurd rfl hrs_ne
  | cons r tl =>
    have hr : 1 ≤ r := hrs r List.mem_cons_self
    have htl : ∀ x ∈ tl, 1 ≤ x := fun x hx => hrs x (List.mem_cons_of_mem r hx)
    have haux := budgetAux_closed r hr tl htl
    simp only [budget, List.length_cons, List.head_cons, List.sum_cons]
    omega

lemma count_false_add_count_true (ds : List Bool) :
    ds.count false + ds.count true = ds.length := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    cases d <;> simp <;> omega

lemma count_true_map_not (ds : List Bool) :
    (ds.map (! ·)).count true = ds.count false := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    cases d <;> simp [ih]

lemma min_budget_le (ds : List Bool) (hds : 1 ≤ ds.length) :
    budget (runsOf ds) ≤ 2 * ds.length ∨
    budget (runsOf (ds.map (! ·))) ≤ 2 * ds.length := by
  let ds' := ds.map (! ·)
  have hne : ds ≠ [] := by intro h; simp [h] at hds
  have hne' : ds' ≠ [] := by intro h; simp [ds'] at h; exact hne h
  have hlen' : ds'.length = ds.length := List.length_map _
  have hc1 := budget_closed (runsOf ds) (runsOf_ne_nil ds) (runsOf_pos ds)
  have hc2 := budget_closed (runsOf ds') (runsOf_ne_nil ds') (runsOf_pos ds')
  rw [runsOf_sum, runsOf_length] at hc1
  rw [runsOf_sum, runsOf_length, hlen', count_true_map_not] at hc2
  have hcnt := count_false_add_count_true ds
  have hhead_sum : 3 ≤ (runsOf ds).head (runsOf_ne_nil ds) +
      (runsOf ds').head (runsOf_ne_nil ds') := by
    have h1 := runsOf_head_eq ds hne
    have h2 := runsOf_head_eq ds' hne'
    have hd : ds'.head hne' = !(ds.head hne) := by
      cases ds with
      | nil => exact absurd rfl hne
      | cons d _ => simp [ds']
    rcases h1 with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ <;> rcases h2 with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩
    · rw [hd, hb1] at hb2; simp at hb2
    · omega
    · omega
    · rw [hd, hb1] at hb2; simp at hb2
  have hlast_sum : 3 ≤ (runsOf ds).getLast (runsOf_ne_nil ds) +
      (runsOf ds').getLast (runsOf_ne_nil ds') := by
    have hl1 : 1 ≤ (runsOf ds).getLast (runsOf_ne_nil ds) :=
      runsOf_pos ds _ (List.getLast_mem _)
    have hl2 : 1 ≤ (runsOf ds').getLast (runsOf_ne_nil ds') :=
      runsOf_pos ds' _ (List.getLast_mem _)
    have hd : ds'.getLast hne' = !(ds.getLast hne) := by
      simp [ds', List.getLast_map]
    cases h : ds.getLast hne
    · have := runsOf_getLast_ge_two_of_false ds hne h; omega
    · have : ds'.getLast hne' = false := by rw [hd, h]; rfl
      have := runsOf_getLast_ge_two_of_false ds' hne' this; omega
  have hsum : budget (runsOf ds) + budget (runsOf ds') ≤ 4 * ds.length := by omega
  change budget (runsOf ds) ≤ 2 * ds.length ∨ budget (runsOf ds') ≤ 2 * ds.length
  omega

/- ## Section 4: Sequential run embedding along a local median order -/

/-- A list of vertex indices follows `dirs` in `σ`. -/
def FollowsDirs {V : Type*} {m : ℕ} (G : Digraph V) (σ : Fin m ≃ V)
    (pos : List (Fin m)) (dirs : List Bool) : Prop :=
  ∃ hlen : pos.length = dirs.length + 1,
    ∀ (i : ℕ) (hi : i < dirs.length),
      let u := σ (pos[i]'(by omega))
      let v := σ (pos[i + 1]'(by omega))
      if dirs[i]'hi then G.Adj u v else G.Adj v u

lemma embed_runs_along_median {V : Type*} {m : ℕ}
    (G : Digraph V) [DecidableRel G.Adj] (σ : Fin m ≃ V)
    (hright : ∀ a b : Fin m, a < b →
      b.1 - a.1 ≤ 2 * ((Finset.univ : Finset (Fin m)).filter
        fun k => a < k ∧ k ≤ b ∧ G.Adj (σ a) (σ k)).card)
    (hadj : ∀ i : ℕ, (hi : i + 1 < m) → G.Adj (σ ⟨i, by omega⟩) (σ ⟨i + 1, hi⟩))
    (runs : List ℕ) (hrne : runs ≠ []) (hpos : ∀ r ∈ runs, 1 ≤ r)
    (hbud : budget runs ≤ m) :
    ∃ (pos : List (Fin m)) (endIdx : ℕ),
      endIdx ≤ budget runs ∧
      pos.length = runs.sum ∧
      pos.Nodup ∧
      (∀ x ∈ pos, x.1 < endIdx) ∧
      FollowsDirs G σ pos (dirsOfRuns runs) ∧
      ∃ hne : pos ≠ [], (pos.getLast hne).1 + runs.getLast hrne = endIdx := by
  induction runs using List.reverseRecOn with
  | nil => exact absurd rfl hrne
  | append_singleton prev r' ih =>
    by_cases hprev : prev = []
    · subst hprev
      have hr' : 1 ≤ r' := hpos r' (by simp)
      have hrm : r' ≤ m := by simpa [budget, budgetAux] using hbud
      let pos : List (Fin m) := List.ofFn fun t : Fin r' => ⟨r' - 1 - t.1, by omega⟩
      refine ⟨pos, r', by simp [budget, budgetAux], by simp [pos], ?_, ?_, ?_, ?_⟩
      · rw [List.nodup_ofFn]
        intro i j hij
        have : r' - 1 - i.1 = r' - 1 - j.1 := congrArg Fin.val hij
        ext; omega
      · intro x hx
        simp only [pos, List.mem_ofFn] at hx
        obtain ⟨t, rfl⟩ := hx
        dsimp; omega
      · refine ⟨by simp [pos, dirsOfRuns]; omega, ?_⟩
        intro i hi
        have hi' : i < r' - 1 := by simpa [dirsOfRuns] using hi
        have hdir : (dirsOfRuns ([] ++ [r']))[i]'hi = false := by
          simp [dirsOfRuns]
        rw [hdir]
        simp only [Bool.false_eq_true, ↓reduceIte, pos, List.getElem_ofFn]
        have hstep : r' - 1 - (i + 1) + 1 = r' - 1 - i := by omega
        have hltm : r' - 1 - (i + 1) + 1 < m := by omega
        have h := hadj (r' - 1 - (i + 1)) hltm
        convert h using 2
        ext; exact hstep.symm
      · have hpos_ne : pos ≠ [] := by
          intro h
          have : pos.length = 0 := by simp [h]
          simp [pos] at this; omega
        refine ⟨hpos_ne, ?_⟩
        have hlast : pos.getLast hpos_ne = pos[r' - 1]'(by simp [pos]; omega) := by
          rw [List.getLast_eq_getElem]; congr 1; simp [pos]
        rw [hlast]
        simp only [pos, List.getElem_ofFn, List.nil_append, List.getLast_singleton]
        omega
    · have hprev_pos : ∀ r ∈ prev, 1 ≤ r := fun r hr => hpos r (List.mem_append_left _ hr)
      have hr' : 1 ≤ r' := hpos r' (List.mem_append_right _ List.mem_cons_self)
      have hbud_eq := budget_append_singleton prev hprev r'
      have hprev_bud : budget prev ≤ m := by omega
      obtain ⟨pos, endIdx, hend, hlen, hnd, hlt_end, hfol, hpos_ne, hlast_eq⟩ :=
        ih hprev hprev_pos hprev_bud
      let r := prev.getLast hprev
      have hr : 1 ≤ r := hprev_pos r (List.getLast_mem hprev)
      let p : Fin m := pos.getLast hpos_ne
      have hp_eq : p.1 + r = endIdx := hlast_eq
      let Mval : ℕ := p.1 + 2 * (r + r' - 2) + 1
      have hM_lt : Mval < m := by
        have : Mval + 1 = endIdx + (r + 2 * r' - 2) := by omega
        omega
      let M : Fin m := ⟨Mval, hM_lt⟩
      have hpM : p < M := by change p.1 < Mval; omega
      have hhalf := hright p M hpM
      let Good : Finset (Fin m) :=
        Finset.univ.filter fun k => p < k ∧ k ≤ M ∧ G.Adj (σ p) (σ k)
      have hGood_card : r + r' - 1 ≤ Good.card := by
        have hMp : M.1 - p.1 = 2 * (r + r' - 2) + 1 := by
          change (p.1 + 2 * (r + r' - 2) + 1) - p.1 = 2 * (r + r' - 2) + 1
          omega
        have hhalf' : M.1 - p.1 ≤ 2 * Good.card := hhalf
        omega
      let Low : Finset (Fin m) :=
        Finset.univ.filter fun k => p.1 < k.1 ∧ k.1 < endIdx + r' - 1
      have hLow_card : Low.card ≤ r + r' - 2 := by
        have hsub : Low.image Fin.val ⊆ Finset.Ioo p.1 (endIdx + r' - 1) := by
          intro x hx
          simp only [Low, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_Ioo] at hx ⊢
          obtain ⟨k, hk, rfl⟩ := hx
          exact hk
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ Fin.val_injective, Nat.card_Ioo] at h1
        omega
      have hex_q : ∃ q ∈ Good, endIdx + r' - 1 ≤ q.1 := by
        by_contra hno
        push Not at hno
        have hsub : Good ⊆ Low := by
          intro k hk
          have hlt := hno k hk
          simp only [Good, Low, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
          exact ⟨hk.1, hlt⟩
        have := Finset.card_le_card hsub
        omega
      obtain ⟨q, hq_mem, hq_lo⟩ := hex_q
      simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and] at hq_mem
      rcases hq_mem with ⟨_, hq_hi, hGpq⟩
      let ext : List (Fin m) := List.ofFn fun t : Fin r' => ⟨q.1 - t.1, by omega⟩
      have hext_len : ext.length = r' := by simp [ext]
      have happ_len : (pos ++ ext).length = pos.length + r' := by simp [hext_len]
      have hnew_end : q.1 + 1 ≤ budget (prev ++ [r']) := by
        have hqM : q.1 ≤ Mval := hq_hi
        have : Mval + 1 = endIdx + (r + 2 * r' - 2) := by omega
        omega
      refine ⟨pos ++ ext, q.1 + 1, hnew_end, by simp [hlen, hext_len], ?_, ?_, ?_, ?_⟩
      · rw [List.nodup_append]
        refine ⟨hnd, ?_, ?_⟩
        · rw [List.nodup_ofFn]
          intro i j hij
          have : q.1 - i.1 = q.1 - j.1 := congrArg Fin.val hij
          ext; omega
        · intro x hx y hy hxy
          subst hxy
          have hxlt := hlt_end x hx
          simp only [ext, List.mem_ofFn] at hy
          obtain ⟨t, rfl⟩ := hy
          dsimp at hxlt; omega
      · intro x hx
        simp only [List.mem_append] at hx
        rcases hx with hx | hx
        · have := hlt_end x hx; omega
        · simp only [ext, List.mem_ofFn] at hx
          obtain ⟨t, rfl⟩ := hx; dsimp; omega
      · rw [dirsOfRuns_append_singleton prev hprev r']
        have hlen_dirs : (dirsOfRuns prev).length + 1 = pos.length := hfol.1.symm
        refine ⟨?_, ?_⟩
        · simp [hext_len]; omega
        · intro i hi
          have hlen_d : (dirsOfRuns prev).length = pos.length - 1 := by omega
          by_cases h1 : i < (dirsOfRuns prev).length
          · have hi_lt_pos : i < pos.length := by omega
            have hi1_lt_pos : i + 1 < pos.length := by omega
            have hd_eq : (dirsOfRuns prev ++ true :: List.replicate (r' - 1) false)[i]'hi =
                (dirsOfRuns prev)[i]'h1 := List.getElem_append_left h1
            have hp0 : (pos ++ ext)[i]'(by omega) = pos[i]'hi_lt_pos :=
              List.getElem_append_left hi_lt_pos
            have hp1 : (pos ++ ext)[i + 1]'(by omega) = pos[i + 1]'hi1_lt_pos :=
              List.getElem_append_left hi1_lt_pos
            simpa only [hd_eq, hp0, hp1] using hfol.2 i h1
          · by_cases h2 : i = (dirsOfRuns prev).length
            · subst h2
              have hd_eq : (dirsOfRuns prev ++ true :: List.replicate (r' - 1) false)[(dirsOfRuns prev).length]'hi = true := by
                rw [List.getElem_append_right (le_refl _)]
                simp
              have hp0 : (pos ++ ext)[(dirsOfRuns prev).length]'(by omega) = p := by
                have hi_lt : (dirsOfRuns prev).length < pos.length := by omega
                rw [List.getElem_append_left hi_lt]
                simp only [p, List.getLast_eq_getElem]
                congr 1
              have hp1 : (pos ++ ext)[(dirsOfRuns prev).length + 1]'(by omega) = q := by
                have hge : pos.length ≤ (dirsOfRuns prev).length + 1 := by omega
                rw [List.getElem_append_right hge]
                have hzero : (dirsOfRuns prev).length + 1 - pos.length = 0 := by omega
                simp only [hzero, ext, List.getElem_ofFn, Nat.sub_zero]
              rw [hd_eq, hp0, hp1]
              simpa using hGpq
            · have hgt : (dirsOfRuns prev).length < i := by omega
              let t := i - (dirsOfRuns prev).length - 1
              have ht_lt : t < r' - 1 := by
                simp only [List.length_append, List.length_cons, List.length_replicate] at hi
                omega
              have hd_eq : (dirsOfRuns prev ++ true :: List.replicate (r' - 1) false)[i]'hi = false := by
                rw [List.getElem_append_right (le_of_lt hgt)]
                have hsub : i - (dirsOfRuns prev).length = t + 1 := by omega
                simp [hsub]
              have hge0 : pos.length ≤ i := by omega
              have hge1 : pos.length ≤ i + 1 := by omega
              have hp0 : (pos ++ ext)[i]'(by omega) = ⟨q.1 - t, by omega⟩ := by
                rw [List.getElem_append_right hge0]
                have : i - pos.length = t := by omega
                simp [ext, this]
              have hp1 : (pos ++ ext)[i + 1]'(by omega) = ⟨q.1 - (t + 1), by omega⟩ := by
                rw [List.getElem_append_right hge1]
                have : i + 1 - pos.length = t + 1 := by omega
                simp [ext, this]
              rw [hd_eq, hp0, hp1]
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hstep : q.1 - (t + 1) + 1 = q.1 - t := by omega
              have hltm : q.1 - (t + 1) + 1 < m := by omega
              have h := hadj (q.1 - (t + 1)) hltm
              convert h using 2
              ext; exact hstep.symm
      · have hext_ne : ext ≠ [] := by
          intro h
          have : ext.length = 0 := by simp [h]
          omega
        have happ_ne : pos ++ ext ≠ [] := by simp [hext_ne]
        refine ⟨happ_ne, ?_⟩
        have hlast_app : (pos ++ ext).getLast happ_ne = ext[r' - 1]'(by omega) := by
          rw [List.getLast_eq_getElem, List.getElem_append_right (by omega)]
          congr 1; omega
        rw [hlast_app, List.getLast_append_singleton]
        simp only [ext, List.getElem_ofFn]
        omega

/-- Every sequence of `n - 1` path directions embeds in every tournament on `2n - 2` vertices. -/
lemma embed_dirs {n : ℕ} (hn : 2 ≤ n) (ds : List Bool) (hds : ds.length = n - 1)
    {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament) :
    ∃ g : Fin n → V, Function.Injective g ∧
      ∀ (i : ℕ) (hi : i < ds.length),
        if ds[i]'hi then G.Adj (g ⟨i, by omega⟩) (g ⟨i + 1, by omega⟩)
        else G.Adj (g ⟨i + 1, by omega⟩) (g ⟨i, by omega⟩) := by
  have h1 : 1 ≤ ds.length := by omega
  rcases min_budget_le ds h1 with hbud | hbud
  · obtain ⟨σ, hright, hadj⟩ := exists_local_median hV G hG
    have hbm : budget (runsOf ds) ≤ 2 * n - 2 := by omega
    obtain ⟨pos, _, _, hlen, hnd, _, hfol, _⟩ :=
      embed_runs_along_median G σ hright hadj (runsOf ds) (runsOf_ne_nil ds) (runsOf_pos ds) hbm
    rw [runsOf_sum, hds] at hlen
    rw [dirsOfRuns_runsOf] at hfol
    have hlen' : pos.length = n := by omega
    refine ⟨fun i => σ (pos[i.1]'(by omega)), ?_, ?_⟩
    · intro i j hij
      have hEq := σ.injective hij
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 hEq)
    · intro i hi
      exact hfol.2 i hi
  · let Grev : Digraph V := ⟨fun u v => G.Adj v u⟩
    have hGrev : Grev.IsTournament := isTournament_rev hG
    obtain ⟨σ, hright, hadj⟩ := exists_local_median hV Grev hGrev
    let ds' := ds.map (! ·)
    have hbm : budget (runsOf ds') ≤ 2 * n - 2 := by
      change budget (runsOf (ds.map (! ·))) ≤ 2 * n - 2
      omega
    obtain ⟨pos, _, _, hlen, hnd, _, hfol, _⟩ :=
      embed_runs_along_median Grev σ hright hadj (runsOf ds') (runsOf_ne_nil ds') (runsOf_pos ds') hbm
    rw [runsOf_sum, List.length_map, hds] at hlen
    rw [dirsOfRuns_runsOf] at hfol
    have hlen' : pos.length = n := by omega
    refine ⟨fun i => σ (pos[i.1]'(by omega)), ?_, ?_⟩
    · intro i j hij
      have hEq := σ.injective hij
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 hEq)
    · intro i hi
      have hi' : i < ds'.length := by simp [ds', hi]
      have hstep := hfol.2 i hi'
      have hdir : ds'[i]'hi' = !(ds[i]'hi) := by simp [ds']
      rw [hdir] at hstep
      cases hd : ds[i]'hi
      · rw [hd] at hstep; simpa [Grev] using hstep
      · rw [hd] at hstep; simpa [Grev] using hstep

end OMA.SumnerOrientedPaths

theorem OMA.solution : OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R2_H2_R1.H1 := by
  intro n hn W _ _ D _ hW hTree _ hpath _ V _ _ G _ hV hG
  obtain ⟨T, _, hO⟩ := hTree
  obtain ⟨e, he⟩ := hpath
  let ds : List Bool :=
    List.ofFn fun i : Fin (n - 1) =>
      decide (D.Adj (e.symm ⟨i.1, by omega⟩) (e.symm ⟨i.1 + 1, by omega⟩))
  have hds : ds.length = n - 1 := by simp [ds]
  obtain ⟨g, hginj, hgadj⟩ := OMA.SumnerOrientedPaths.embed_dirs hn ds hds G hV hG
  refine ⟨⟨fun w => g (e w), ?_⟩, hginj.comp e.injective⟩
  intro u v huv
  rcases he u v huv with h1 | h2
  · have hi : (e u).1 < ds.length := by rw [hds]; have := (e v).2; omega
    have hstep := hgadj (e u).1 hi
    have htrue : ds[(e u).1]'hi = true := by
      simp only [ds, List.getElem_ofFn, decide_eq_true_eq]
      have hu : e.symm ⟨(e u).1, by omega⟩ = u := by simp
      have hv : e.symm ⟨(e u).1 + 1, by omega⟩ = v := by
        apply e.injective; rw [Equiv.apply_symm_apply]; ext; exact h1.symm
      rw [hu, hv]; exact huv
    rw [htrue] at hstep
    simp only [↓reduceIte] at hstep
    have heu : (⟨(e u).1, by omega⟩ : Fin n) = e u := Fin.ext rfl
    have hev : (⟨(e u).1 + 1, by omega⟩ : Fin n) = e v := Fin.ext h1.symm
    rw [heu, hev] at hstep
    exact hstep
  · have hi : (e v).1 < ds.length := by rw [hds]; have := (e u).2; omega
    have hstep := hgadj (e v).1 hi
    have hnot : ¬ D.Adj v u := fun hvu =>
      (hO.2 u v (hO.1 u v huv)).mp huv hvu
    have hfalse : ds[(e v).1]'hi = false := by
      simp only [ds, List.getElem_ofFn, decide_eq_false_iff_not]
      have hv : e.symm ⟨(e v).1, by omega⟩ = v := by simp
      have hu : e.symm ⟨(e v).1 + 1, by omega⟩ = u := by
        apply e.injective; rw [Equiv.apply_symm_apply]; ext; exact h2.symm
      rw [hv, hu]; exact hnot
    rw [hfalse] at hstep
    simp only [Bool.false_eq_true, ↓reduceIte] at hstep
    have hev : (⟨(e v).1, by omega⟩ : Fin n) = e v := Fin.ext rfl
    have heu : (⟨(e v).1 + 1, by omega⟩ : Fin n) = e u := Fin.ext h2.symm
    rw [hev, heu] at hstep
    exact hstep
