import OMAReductions.R_Erdos61_erdos_61_R2_H2_R1

-- Reduction Erdos61.erdos_61.R2.H2.R1.H2.R1 of step Erdos61.erdos_61.R2.H2.R1.H2
-- Credit: @danwahl

/-!
# Ramsey, Star, and Seinsche (`P_4`) Eliminations for the Erdős–Hajnal Conjecture `R2.H2.R1.H2`

Eliminates three classical graph families directly from `Erdos61.erdos_61.R2.H2.R1.H2`:
1. **All edgeless graphs `H = ⊥`** (`edgeless_eh`, `m ≥ 4`): via the Erdős–Szekeres Ramsey bound
   `R(s, t) ≤ (s + t - 2).choose (s - 1)` (`ramsey_indep_clique`), any `I_m`-free graph has
   `α(G) < m`, forcing `n ≤ ω(G)^m` for all sufficiently large `n`.
2. **All stars `K_{1, m - 1}`** (`star_eh`, `m ≥ 4`): in any `K_{1, m - 1}`-free graph `G`,
   every neighborhood `N(v)` has `α(G[N(v)]) ≤ m - 2`, so `ramsey_indep_clique` bounds the maximum
   degree `Δ(G) < (m + ω(G))^(m - 2)`; combining with the greedy independent-set bound
   `n ≤ α(G) * (Δ(G) + 1)` (`greedy_indep`) yields `n ≤ α(G)^m ∨ n ≤ ω(G)^m` for large `n`.
3. **The induced 4-vertex path `P_4`** (`p4_eh`): via Seinsche's cograph theorem (1974)
   (`seinsche_disconnected_or_compl`), every `P_4`-free graph on at least 2 vertices is either
   disconnected or co-disconnected; strong induction yields `|V| ≤ α(G) * ω(G)`
   (`p4_free_indep_mul_clique`), giving `n ≤ α(G)^2 ∨ n ≤ ω(G)^2`.

Splits the remaining non-edgeless, non-star, non-`P_4` graphs `H` (`4 ≤ m`) into:
- `H1`: disconnected `H` (`¬ H.Connected`);
- `H2`: connected `H` (`H.Connected`).
-/

namespace OMA.R_Erdos61_erdos_61_R2_H2_R1_H2_R1

open SimpleGraph Finset Filter
open scoped Classical

private lemma choose_le_pow_nat (n k : ℕ) : n.choose k ≤ n ^ k := by
  have h1 : n.descFactorial k = k.factorial * n.choose k := Nat.descFactorial_eq_factorial_mul_choose n k
  have h2 : n.descFactorial k ≤ n ^ k := Nat.descFactorial_le_pow n k
  have hpos : 0 < k.factorial := Nat.factorial_pos k
  have h3 : n.choose k ≤ k.factorial * n.choose k := Nat.le_mul_of_pos_left _ hpos
  omega

private lemma ramsey_indep_clique :
    ∀ (k : ℕ) (s t : ℕ), s + t = k → 1 ≤ s → 1 ≤ t →
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V),
        (s + t - 2).choose (s - 1) ≤ Fintype.card V →
        s ≤ G.indepNum ∨ t ≤ G.cliqueNum := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ihk =>
    intro s t hst hs1 ht1 V _ G hcard
    by_cases hs_eq1 : s = 1
    · left
      have hpos : 0 < Fintype.card V := by
        rw [hs_eq1] at hcard; simp at hcard; omega
      obtain ⟨v⟩ := Fintype.card_pos_iff.mp hpos
      have hi : G.IsIndepSet ({v} : Finset V) := by simp [SimpleGraph.isIndepSet_iff]
      have hle := hi.card_le_indepNum
      simp at hle; omega
    · by_cases ht_eq1 : t = 1
      · right
        have hpos : 0 < Fintype.card V := by
          rw [ht_eq1] at hcard
          rw [show s + 1 - 2 = s - 1 by omega, Nat.choose_self] at hcard; omega
        obtain ⟨v⟩ := Fintype.card_pos_iff.mp hpos
        have hc : G.IsClique ({v} : Finset V) := by simp [SimpleGraph.isClique_iff]
        have hle := hc.card_le_cliqueNum
        simp at hle; omega
      · have hs2 : 2 ≤ s := by omega
        have ht2 : 2 ≤ t := by omega
        have hch_pos : 0 < (s + t - 2).choose (s - 1) := Nat.choose_pos (by omega)
        obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
        let N : Finset V := Finset.univ.filter fun w => G.Adj v w
        let M : Finset V := Finset.univ.filter fun w => w ≠ v ∧ ¬ G.Adj v w
        have hNM_disj : Disjoint N M := by
          rw [Finset.disjoint_left]; intro w h1 h2
          exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2
        have hNM_union : N ∪ M = Finset.univ.erase v := by
          ext w; simp only [Finset.mem_union, N, M, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
          constructor
          · rintro (h | ⟨hne, _⟩)
            · exact (G.ne_of_adj h).symm
            · exact hne
          · intro hne
            by_cases h : G.Adj v w
            · exact Or.inl h
            · exact Or.inr ⟨hne, h⟩
        have hNM_card : N.card + M.card + 1 = Fintype.card V := by
          have h1 := congrArg Finset.card hNM_union
          rw [Finset.card_union_of_disjoint hNM_disj, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ] at h1
          have hpos : 0 < Fintype.card V := by omega
          omega
        have hpascal : (s + t - 2).choose (s - 1) =
            (s + t - 3).choose (s - 2) + (s + t - 3).choose (s - 1) := by
          have h1 : s + t - 2 = (s + t - 3) + 1 := by omega
          have h2 : s - 1 = (s - 2) + 1 := by omega
          rw [h1, h2, Nat.choose_succ_succ]
        by_cases hN_big : (s + t - 3).choose (s - 1) ≤ N.card
        · have hrec := ihk (s + (t - 1)) (by omega) s (t - 1) rfl hs1 (by omega) (G.induce (N : Set V))
            (by rw [show Fintype.card ↥(N : Set V) = N.card from Fintype.card_coe N,
                show s + (t - 1) - 2 = s + t - 3 by omega]; exact hN_big)
          rcases hrec with hI | hC
          · left
            obtain ⟨S, hS_ind, hS_card⟩ := (G.induce (N : Set V)).exists_isNIndepSet_indepNum
            let S' : Finset V := S.image Subtype.val
            have hS'_ind : G.IsIndepSet (S' : Set V) := by
              intro x hx y hy hxy hadj
              simp only [Finset.mem_coe, S', Finset.mem_image] at hx hy
              obtain ⟨x', hx', rfl⟩ := hx; obtain ⟨y', hy', rfl⟩ := hy
              exact hS_ind hx' hy' (fun h => hxy (congrArg Subtype.val h)) hadj
            have hS'_card : S'.card = S.card := Finset.card_image_of_injective S Subtype.val_injective
            have hle := hS'_ind.card_le_indepNum
            omega
          · right
            obtain ⟨C, hC_clq, hC_card⟩ := (G.induce (N : Set V)).exists_isNClique_cliqueNum
            let C' : Finset V := insert v (C.image Subtype.val)
            have hv_not : v ∉ C.image Subtype.val := by
              intro hm; rw [Finset.mem_image] at hm
              obtain ⟨x', _, hx'⟩ := hm
              exact G.loopless.irrefl v (hx' ▸ (Finset.mem_filter.mp x'.2).2)
            have hC'_clq : G.IsClique (C' : Set V) := by
              intro x hx y hy hxy
              simp only [Finset.mem_coe, C', Finset.mem_insert, Finset.mem_image] at hx hy
              rcases hx with rfl | ⟨x', hx', rfl⟩ <;> rcases hy with rfl | ⟨y', hy', rfl⟩
              · exact (hxy rfl).elim
              · exact (Finset.mem_filter.mp y'.2).2
              · exact (Finset.mem_filter.mp x'.2).2.symm
              · exact hC_clq hx' hy' (fun h => hxy (congrArg Subtype.val h))
            have hC'_card : C'.card = C.card + 1 := by
              dsimp only [C']
              rw [Finset.card_insert_of_notMem hv_not, Finset.card_image_of_injective C Subtype.val_injective]
            have hle := hC'_clq.card_le_cliqueNum
            omega
        · have hM_big : (s + t - 3).choose (s - 2) ≤ M.card := by omega
          have hrec := ihk ((s - 1) + t) (by omega) (s - 1) t rfl (by omega) ht1 (G.induce (M : Set V))
            (by rw [show Fintype.card ↥(M : Set V) = M.card from Fintype.card_coe M,
                show (s - 1) + t - 2 = s + t - 3 by omega, show (s - 1) - 1 = s - 2 by omega]; exact hM_big)
          rcases hrec with hI | hC
          · left
            obtain ⟨S, hS_ind, hS_card⟩ := (G.induce (M : Set V)).exists_isNIndepSet_indepNum
            let S' : Finset V := insert v (S.image Subtype.val)
            have hv_not : v ∉ S.image Subtype.val := by
              intro hm; rw [Finset.mem_image] at hm
              obtain ⟨x', _, hx'⟩ := hm
              exact (Finset.mem_filter.mp x'.2).2.1 hx'
            have hS'_ind : G.IsIndepSet (S' : Set V) := by
              intro x hx y hy hxy hadj
              simp only [Finset.mem_coe, S', Finset.mem_insert, Finset.mem_image] at hx hy
              rcases hx with rfl | ⟨x', hx', rfl⟩ <;> rcases hy with rfl | ⟨y', hy', rfl⟩
              · exact hxy rfl
              · exact (Finset.mem_filter.mp y'.2).2.2 hadj
              · exact (Finset.mem_filter.mp x'.2).2.2 hadj.symm
              · exact hS_ind hx' hy' (fun h => hxy (congrArg Subtype.val h)) hadj
            have hS'_card : S'.card = S.card + 1 := by
              dsimp only [S']
              rw [Finset.card_insert_of_notMem hv_not, Finset.card_image_of_injective S Subtype.val_injective]
            have hle := hS'_ind.card_le_indepNum
            omega
          · right
            obtain ⟨C, hC_clq, hC_card⟩ := (G.induce (M : Set V)).exists_isNClique_cliqueNum
            let C' : Finset V := C.image Subtype.val
            have hC'_clq : G.IsClique (C' : Set V) := by
              intro x hx y hy hxy
              simp only [Finset.mem_coe, C', Finset.mem_image] at hx hy
              obtain ⟨x', hx', rfl⟩ := hx; obtain ⟨y', hy', rfl⟩ := hy
              exact hC_clq hx' hy' (fun h => hxy (congrArg Subtype.val h))
            have hC'_card : C'.card = C.card := Finset.card_image_of_injective C Subtype.val_injective
            have hle := hC'_clq.card_le_cliqueNum
            omega

private lemma greedy_indep :
    ∀ (k : ℕ) {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (D : ℕ),
      Fintype.card V = k →
      (∀ v : V, (Finset.univ.filter fun w => G.Adj v w).card ≤ D) →
      k ≤ G.indepNum * (D + 1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ihk =>
    intro V _ _ G D hcard hdeg
    by_cases hk0 : k = 0
    · omega
    · obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
      let R : Finset V := Finset.univ.filter fun w => w ≠ v ∧ ¬ G.Adj v w
      let N : Finset V := Finset.univ.filter fun w => G.Adj v w
      have hdisj : Disjoint N R := by
        rw [Finset.disjoint_left]; intro w h1 h2
        exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2
      have hunion : N ∪ R = Finset.univ.erase v := by
        ext w; simp only [Finset.mem_union, N, R, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
        constructor
        · rintro (h | ⟨hne, _⟩); exact (G.ne_of_adj h).symm; exact hne
        · intro hne; by_cases h : G.Adj v w; exact Or.inl h; exact Or.inr ⟨hne, h⟩
      have hNR : N.card + R.card + 1 = k := by
        have h1 := congrArg Finset.card hunion
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcard] at h1
        omega
      have hNle : N.card ≤ D := hdeg v
      have hRlt : R.card < k := by omega
      have hRdeg : ∀ u : ↥R, (Finset.univ.filter fun w : ↥R => (G.induce (R : Set V)).Adj u w).card ≤ D := by
        intro u
        have hsub : ((Finset.univ.filter fun w : ↥R => (G.induce (R : Set V)).Adj u w).image Subtype.val) ⊆
            Finset.univ.filter fun w : V => G.Adj u.1 w := by
          intro x hx; rw [Finset.mem_image] at hx
          obtain ⟨w, hw, rfl⟩ := hx
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ Subtype.val_injective] at hc
        exact le_trans hc (hdeg u.1)
      have hrec := ihk R.card hRlt (G.induce (R : Set V)) D (Fintype.card_coe R) hRdeg
      obtain ⟨S, hS_ind, hS_card⟩ := (G.induce (R : Set V)).exists_isNIndepSet_indepNum
      let S' : Finset V := insert v (S.image Subtype.val)
      have hv_not : v ∉ S.image Subtype.val := by
        intro hm; rw [Finset.mem_image] at hm; obtain ⟨x', _, hx'⟩ := hm
        exact (Finset.mem_filter.mp x'.2).2.1 hx'
      have hS'_ind : G.IsIndepSet (S' : Set V) := by
        intro x hx y hy hxy hadj
        simp only [Finset.mem_coe, S', Finset.mem_insert, Finset.mem_image] at hx hy
        rcases hx with rfl | ⟨x', hx', rfl⟩ <;> rcases hy with rfl | ⟨y', hy', rfl⟩
        · exact hxy rfl
        · exact (Finset.mem_filter.mp y'.2).2.2 hadj
        · exact (Finset.mem_filter.mp x'.2).2.2 hadj.symm
        · exact hS_ind hx' hy' (fun h => hxy (congrArg Subtype.val h)) hadj
      have hS'_card : S'.card = S.card + 1 := by
        dsimp only [S']
        rw [Finset.card_insert_of_notMem hv_not, Finset.card_image_of_injective S Subtype.val_injective]
      have hle := hS'_ind.card_le_indepNum
      have hmul : ((G.induce (R : Set V)).indepNum + 1) * (D + 1) ≤ G.indepNum * (D + 1) :=
        Nat.mul_le_mul_right (D + 1) (by omega)
      nlinarith

private lemma edgeless_eh {m : ℕ} (hm : 4 ≤ m) (H : SimpleGraph (Fin m))
    (hedgeless : ∀ u v : Fin m, ¬ H.Adj u v) :
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ n in atTop, ∀ G : SimpleGraph (Fin n),
      (¬ ∃ g : Fin m ↪ Fin n, H = G.comap g) → n ≤ G.indepNum ^ k ∨ n ≤ G.cliqueNum ^ k := by
  refine ⟨m, by omega, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨(m + (m + 2 ^ (m - 1)) - 1).choose (m - 1) + 1, fun n hn G hfree => ?_⟩
  right
  have hind_lt : G.indepNum < m := by
    by_contra hge
    obtain ⟨S, hS_ind, hS_card⟩ := G.exists_isNIndepSet_indepNum
    obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq (show m ≤ S.card by omega)
    let eT : Fin m ≃ ↥T := (T.equivFin.trans (Equiv.cast (by rw [hT_card]))).symm
    let g : Fin m ↪ Fin n := ⟨fun i => (eT i).1, fun i j heq => eT.injective (Subtype.ext heq)⟩
    apply hfree
    refine ⟨g, ?_⟩
    ext i j
    simp only [comap_adj, iff_false_left (hedgeless i j)]
    intro hadj
    have hne : g i ≠ g j := G.ne_of_adj hadj
    exact hS_ind (hT_sub (eT i).2) (hT_sub (eT j).2) hne hadj
  have hram : n < (m + (G.cliqueNum + 1) - 2).choose (m - 1) := by
    by_contra hge
    have h1 := ramsey_indep_clique (m + (G.cliqueNum + 1)) m (G.cliqueNum + 1) rfl (by omega) (by omega) G
      (by rw [Fintype.card_fin]; omega)
    omega
  have h2m_pos : 1 ≤ 2 ^ (m - 1) := Nat.one_le_pow _ _ (by omega)
  have hclq_big : m + 2 ^ (m - 1) ≤ G.cliqueNum + 1 := by
    by_contra hlt
    have hmono : (m + (G.cliqueNum + 1) - 2).choose (m - 1) ≤ (m + (m + 2 ^ (m - 1)) - 1).choose (m - 1) :=
      Nat.choose_le_choose (m - 1) (by omega)
    omega
  have hpow1 : n < (m + G.cliqueNum - 1) ^ (m - 1) := by
    have h1 := choose_le_pow_nat (m + (G.cliqueNum + 1) - 2) (m - 1)
    rw [show m + (G.cliqueNum + 1) - 2 = m + G.cliqueNum - 1 by omega] at h1 hram
    omega
  have h2 : m + G.cliqueNum - 1 ≤ 2 * G.cliqueNum := by omega
  have h3 : (m + G.cliqueNum - 1) ^ (m - 1) ≤ (2 * G.cliqueNum) ^ (m - 1) := Nat.pow_le_pow_left h2 (m - 1)
  have h4 : (2 * G.cliqueNum) ^ (m - 1) = 2 ^ (m - 1) * G.cliqueNum ^ (m - 1) := Nat.mul_pow 2 G.cliqueNum (m - 1)
  have h5 : 2 ^ (m - 1) * G.cliqueNum ^ (m - 1) ≤ G.cliqueNum * G.cliqueNum ^ (m - 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have h6 : G.cliqueNum * G.cliqueNum ^ (m - 1) = G.cliqueNum ^ m := by
    rw [← pow_succ', show m - 1 + 1 = m by omega]
  omega

private lemma star_eh {m : ℕ} (hm : 4 ≤ m) (H : SimpleGraph (Fin m))
    (c : Fin m) (hstar : ∀ u v : Fin m, H.Adj u v ↔ u ≠ v ∧ (u = c ∨ v = c)) :
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ n in atTop, ∀ G : SimpleGraph (Fin n),
      (¬ ∃ g : Fin m ↪ Fin n, H = G.comap g) → n ≤ G.indepNum ^ k ∨ n ≤ G.cliqueNum ^ k := by
  refine ⟨m, by omega, ?_⟩
  rw [Filter.eventually_atTop]
  let N0 : ℕ := (m + 2 ^ m) ^ m + 1
  refine ⟨N0, fun n hn G hfree => ?_⟩
  -- Every neighborhood N(v) has indepNum < m - 1
  have hN_ind : ∀ v : Fin n, (G.induce ((Finset.univ.filter fun w : Fin n => G.Adj v w) : Set (Fin n))).indepNum < m - 1 := by
    intro v
    by_contra hge
    let Nv : Finset (Fin n) := Finset.univ.filter fun w => G.Adj v w
    obtain ⟨S, hS_ind, hS_card⟩ := (G.induce (Nv : Set (Fin n))).exists_isNIndepSet_indepNum
    dsimp only [Nv] at hS_card
    obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq (show m - 1 ≤ S.card by omega)
    let others : Finset (Fin m) := Finset.univ.erase c
    have hoth_card : others.card = m - 1 := by
      dsimp only [others]; rw [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, Fintype.card_fin]
    let eO : ↥others ≃ ↥T := (others.equivFin.trans (Equiv.cast (by rw [hoth_card, hT_card]))).trans T.equivFin.symm
    let gfun : Fin m → Fin n := fun i =>
      if hi : i = c then v else (eO ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩).1.1
    have hg_inj : Function.Injective gfun := by
      intro i j heq
      by_cases hi : i = c <;> by_cases hj : j = c
      · exact hi.trans hj.symm
      · simp only [gfun, hi, hj, ↓reduceDIte] at heq
        have hadj : G.Adj v (eO ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩).1.1 :=
          (Finset.mem_filter.mp (eO _).1.2).2
        rw [← heq] at hadj
        exact (G.loopless.irrefl v hadj).elim
      · simp only [gfun, hi, hj, ↓reduceDIte] at heq
        have hadj : G.Adj v (eO ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩).1.1 :=
          (Finset.mem_filter.mp (eO _).1.2).2
        rw [heq] at hadj
        exact (G.loopless.irrefl v hadj).elim
      · simp only [gfun, hi, hj, ↓reduceDIte] at heq
        have h1 : eO ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩ =
            eO ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩ :=
          Subtype.ext (Subtype.ext heq)
        exact congrArg Subtype.val (eO.injective h1)
    apply hfree
    refine ⟨⟨gfun, hg_inj⟩, ?_⟩
    ext i j
    simp only [comap_adj, hstar]
    change i ≠ j ∧ (i = c ∨ j = c) ↔ G.Adj (gfun i) (gfun j)
    by_cases hi : i = c <;> by_cases hj : j = c
    · subst hi hj; simp
    · dsimp only [gfun]
      rw [dif_pos hi, dif_neg hj]
      simp only [ne_eq, hi, Ne.symm hj, not_false_eq_true, true_or, and_true, true_iff]
      exact (Finset.mem_filter.mp (eO ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩).1.2).2
    · dsimp only [gfun]
      rw [dif_neg hi, dif_pos hj]
      simp only [ne_eq, hi, hj, not_false_eq_true, or_true, and_true, true_iff]
      exact (Finset.mem_filter.mp (eO ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩).1.2).2.symm
    · dsimp only [gfun]
      rw [dif_neg hi, dif_neg hj]
      simp only [hi, hj, or_self, and_false, false_iff]
      intro hadj
      let x := (eO ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩).1
      let y := (eO ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩).1
      have hne : x ≠ y := fun h => G.ne_of_adj hadj (congrArg (fun z : ↥Nv => z.1) h)
      have hadj' : (G.induce (Nv : Set (Fin n))).Adj x y := hadj
      exact hS_ind (hT_sub (eO ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩).2)
        (hT_sub (eO ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩).2) hne hadj'
  -- Bound degree of every vertex v by (m + G.cliqueNum) ^ (m - 2)
  have hdeg : ∀ v : Fin n, (Finset.univ.filter fun w : Fin n => G.Adj v w).card ≤ (m + G.cliqueNum) ^ (m - 2) := by
    intro v
    let Nv : Finset (Fin n) := Finset.univ.filter fun w => G.Adj v w
    have hclq_le : (G.induce (Nv : Set (Fin n))).cliqueNum ≤ G.cliqueNum := by
      obtain ⟨C, hC_clq, hC_card⟩ := (G.induce (Nv : Set (Fin n))).exists_isNClique_cliqueNum
      let C' : Finset (Fin n) := C.image Subtype.val
      have hC'_clq : G.IsClique (C' : Set (Fin n)) := by
        intro x hx y hy hxy
        simp only [Finset.mem_coe, C', Finset.mem_image] at hx hy
        obtain ⟨x', hx', rfl⟩ := hx; obtain ⟨y', hy', rfl⟩ := hy
        exact hC_clq hx' hy' (fun h => hxy (congrArg Subtype.val h))
      have hle := hC'_clq.card_le_cliqueNum
      rw [Finset.card_image_of_injective C Subtype.val_injective] at hle
      omega
    have hlt : Nv.card < ((m - 1) + (G.cliqueNum + 1) - 2).choose ((m - 1) - 1) := by
      by_contra hge
      have h1 := ramsey_indep_clique ((m - 1) + (G.cliqueNum + 1)) (m - 1) (G.cliqueNum + 1) rfl
        (by omega) (by omega) (G.induce (Nv : Set (Fin n)))
        (by rw [show Fintype.card ↥(Nv : Set (Fin n)) = Nv.card from Fintype.card_coe Nv]; omega)
      have hni := hN_ind v
      dsimp only [Nv] at h1 hclq_le
      omega
    have hch := choose_le_pow_nat ((m - 1) + (G.cliqueNum + 1) - 2) (m - 2)
    rw [show (m - 1) - 1 = m - 2 by omega] at hlt
    have hbase : (m - 1) + (G.cliqueNum + 1) - 2 ≤ m + G.cliqueNum := by omega
    have hpow := Nat.pow_le_pow_left hbase (m - 2)
    dsimp only [Nv] at hlt
    omega
  have hgreedy := greedy_indep n G ((m + G.cliqueNum) ^ (m - 2)) (Fintype.card_fin n) hdeg
  have h2m_pos : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by omega)
  dsimp only [N0] at hn
  by_cases hcmp : G.indepNum ≤ G.cliqueNum
  · right
    have hclq_big : m + 2 ^ m ≤ G.cliqueNum := by
      by_contra hlt
      have h1 : (m + G.cliqueNum) ^ (m - 2) + 1 ≤ (m + 2 ^ m) ^ (m - 1) := by
        have hstep0 : (m + G.cliqueNum) ^ (m - 2) ≤ (2 * (m + 2 ^ m)) ^ (m - 2) :=
          Nat.pow_le_pow_left (by omega) (m - 2)
        have hstep1 : 2 ^ (m - 2) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
        have hstep2 : (2 * (m + 2 ^ m)) ^ (m - 2) = 2 ^ (m - 2) * (m + 2 ^ m) ^ (m - 2) :=
          Nat.mul_pow 2 (m + 2 ^ m) (m - 2)
        have hstep3 : 2 ^ (m - 2) * (m + 2 ^ m) ^ (m - 2) + 1 ≤ (m + 2 ^ m) * (m + 2 ^ m) ^ (m - 2) := by
          have : 2 ^ (m - 2) + 1 ≤ m + 2 ^ m := by omega
          have hpos : 1 ≤ (m + 2 ^ m) ^ (m - 2) := Nat.one_le_pow _ _ (by omega)
          nlinarith
        rw [← pow_succ', show m - 2 + 1 = m - 1 by omega] at hstep3
        omega
      have h2 : G.indepNum * ((m + G.cliqueNum) ^ (m - 2) + 1) ≤ (m + 2 ^ m) * (m + 2 ^ m) ^ (m - 1) :=
        Nat.mul_le_mul (by omega) h1
      rw [← pow_succ', show m - 1 + 1 = m by omega] at h2
      omega
    have h1 : (m + G.cliqueNum) ^ (m - 2) + 1 ≤ G.cliqueNum ^ (m - 1) := by
      have h2 : m + G.cliqueNum ≤ 2 * G.cliqueNum := by omega
      have h3 : (m + G.cliqueNum) ^ (m - 2) ≤ (2 * G.cliqueNum) ^ (m - 2) := Nat.pow_le_pow_left h2 (m - 2)
      rw [Nat.mul_pow] at h3
      have h4 : 2 ^ (m - 2) + 1 ≤ G.cliqueNum := by
        have : 2 ^ (m - 2) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hpos : 1 ≤ G.cliqueNum ^ (m - 2) := Nat.one_le_pow _ _ (by omega)
      have h5 : 2 ^ (m - 2) * G.cliqueNum ^ (m - 2) + 1 ≤ G.cliqueNum * G.cliqueNum ^ (m - 2) := by nlinarith
      rw [← pow_succ', show m - 2 + 1 = m - 1 by omega] at h5
      omega
    have h6 : G.indepNum * ((m + G.cliqueNum) ^ (m - 2) + 1) ≤ G.cliqueNum * G.cliqueNum ^ (m - 1) :=
      Nat.mul_le_mul hcmp h1
    rw [← pow_succ', show m - 1 + 1 = m by omega] at h6
    omega
  · left
    have hind_big : m + 2 ^ m ≤ G.indepNum := by
      by_contra hlt
      have hclq_lt : G.cliqueNum < m + 2 ^ m := by omega
      have h1 : (m + G.cliqueNum) ^ (m - 2) + 1 ≤ (m + 2 ^ m) ^ (m - 1) := by
        have hstep0 : (m + G.cliqueNum) ^ (m - 2) ≤ (2 * (m + 2 ^ m)) ^ (m - 2) :=
          Nat.pow_le_pow_left (by omega) (m - 2)
        have hstep1 : 2 ^ (m - 2) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
        have hstep2 : (2 * (m + 2 ^ m)) ^ (m - 2) = 2 ^ (m - 2) * (m + 2 ^ m) ^ (m - 2) :=
          Nat.mul_pow 2 (m + 2 ^ m) (m - 2)
        have hstep3 : 2 ^ (m - 2) * (m + 2 ^ m) ^ (m - 2) + 1 ≤ (m + 2 ^ m) * (m + 2 ^ m) ^ (m - 2) := by
          have : 2 ^ (m - 2) + 1 ≤ m + 2 ^ m := by omega
          have hpos : 1 ≤ (m + 2 ^ m) ^ (m - 2) := Nat.one_le_pow _ _ (by omega)
          nlinarith
        rw [← pow_succ', show m - 2 + 1 = m - 1 by omega] at hstep3
        omega
      have h2 : G.indepNum * ((m + G.cliqueNum) ^ (m - 2) + 1) ≤ (m + 2 ^ m) * (m + 2 ^ m) ^ (m - 1) :=
        Nat.mul_le_mul (by omega) h1
      rw [← pow_succ', show m - 1 + 1 = m by omega] at h2
      omega
    have h1 : (m + G.cliqueNum) ^ (m - 2) + 1 ≤ G.indepNum ^ (m - 1) := by
      have h2 : m + G.cliqueNum ≤ 2 * G.indepNum := by omega
      have h3 : (m + G.cliqueNum) ^ (m - 2) ≤ (2 * G.indepNum) ^ (m - 2) := Nat.pow_le_pow_left h2 (m - 2)
      rw [Nat.mul_pow] at h3
      have h4 : 2 ^ (m - 2) + 1 ≤ G.indepNum := by
        have : 2 ^ (m - 2) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hpos : 1 ≤ G.indepNum ^ (m - 2) := Nat.one_le_pow _ _ (by omega)
      have h5 : 2 ^ (m - 2) * G.indepNum ^ (m - 2) + 1 ≤ G.indepNum * G.indepNum ^ (m - 2) := by nlinarith
      rw [← pow_succ', show m - 2 + 1 = m - 1 by omega] at h5
      omega
    have h6 : G.indepNum * ((m + G.cliqueNum) ^ (m - 2) + 1) ≤ G.indepNum * G.indepNum ^ (m - 1) :=
      Nat.mul_le_mul_left G.indepNum h1
    rw [← pow_succ', show m - 1 + 1 = m by omega] at h6
    omega

private lemma seinsche_step {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hcard : 2 ≤ Fintype.card V)
    (hP4 : ¬ ∃ a b c d : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧
      ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b d)
    (v : V) (hG' : ¬ (G.induce ({w : V | w ≠ v})).Connected)
    (hGc : G.Connected) (hGcc : Gᶜ.Connected) : False := by
  let S : Set V := {w : V | w ≠ v}
  let G' : SimpleGraph ↥S := G.induce S
  have hex_nonadj : ∃ w : ↥S, ¬ G.Adj v w.1 := by
    by_contra hall
    push Not at hall
    have hne : Nonempty ↥S := by
      have hpos : 0 < (Finset.univ.erase v : Finset V).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]; omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
      exact ⟨⟨w, (Finset.mem_erase.mp hw).1⟩⟩
    obtain ⟨w⟩ := hne
    obtain ⟨p⟩ := hGcc v w.1
    generalize hwe : w.1 = w' at p
    cases p with
    | nil => exact w.2 hwe
    | @cons _ u _ hvu _ =>
      have huS : u ∈ S := fun h => Gᶜ.loopless.irrefl v (h ▸ hvu)
      exact hvu.2 (hall ⟨u, huS⟩)
  obtain ⟨w0, hw0_nadj⟩ := hex_nonadj
  -- Since G is connected, there is a path from v to w0; its first step is a neighbor u0 ∈ S of v in the same G'-component as w0?
  -- Wait: let C0 be the G'-component of w0. Since G is connected, some vertex in C0 is adjacent to v!
  have hex_adj_in_C0 : ∃ u : ↥S, G'.Reachable w0 u ∧ G.Adj v u.1 := by
    obtain ⟨p⟩ := hGc w0.1 v
    -- Take the first index k along p where p.getVert k = v (k ≥ 1 since w0 ≠ v)
    have hex_k : ∃ k : ℕ, k ≤ p.length ∧ p.getVert k = v := ⟨p.length, le_rfl, Walk.getVert_length p⟩
    let k := Nat.find hex_k
    have hk_spec := Nat.find_spec hex_k
    have hk_pos : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      have h1 := hk_spec.2
      change p.getVert k = v at h1
      rw [hk0, Walk.getVert_zero] at h1
      exact w0.2 h1
    let u_val : V := p.getVert (k - 1)
    have hu_ne : u_val ≠ v := fun h => Nat.find_min hex_k (by omega : k - 1 < k) ⟨by omega, h⟩
    have hu_adj : G.Adj v u_val := by
      have h1 := p.adj_getVert_succ (show k - 1 < p.length by omega)
      have h2 := hk_spec.2
      change p.getVert k = v at h2
      rw [show k - 1 + 1 = k by omega, h2] at h1
      exact h1.symm
    refine ⟨⟨u_val, hu_ne⟩, ?_, hu_adj⟩
    -- Build G'-walk from w0 = p.getVert 0 to p.getVert (k - 1)
    have hreach_j : ∀ j : ℕ, (hj : j ≤ k - 1) →
        ∃ hjS : p.getVert j ∈ S, G'.Reachable w0 ⟨p.getVert j, hjS⟩ := by
      intro j
      induction j with
      | zero =>
        intro _
        refine ⟨by rw [Walk.getVert_zero]; exact w0.2, ?_⟩
        have heq : (⟨p.getVert 0, by rw [Walk.getVert_zero]; exact w0.2⟩ : ↥S) = w0 :=
          Subtype.ext (Walk.getVert_zero p)
        rw [heq]
      | succ j ihj =>
        intro hj
        obtain ⟨hjS, hreach⟩ := ihj (by omega)
        have hsucc_ne : p.getVert (j + 1) ≠ v := fun h =>
          Nat.find_min hex_k (by omega : j + 1 < k) ⟨by omega, h⟩
        refine ⟨hsucc_ne, hreach.trans ?_⟩
        exact SimpleGraph.Adj.reachable (p.adj_getVert_succ (by omega))
    obtain ⟨_, hreach⟩ := hreach_j (k - 1) le_rfl
    exact hreach
  obtain ⟨u0, hu0_reach, hu0_adj⟩ := hex_adj_in_C0
  -- Along the G'-walk from u0 (adj to v) to w0 (not adj to v), find an edge x ~ y with G.Adj v x and ¬ G.Adj v y
  obtain ⟨q⟩ := hu0_reach.symm
  have hex_xy : ∃ x y : ↥S, G'.Reachable w0 x ∧ G'.Reachable w0 y ∧ G'.Adj x y ∧ G.Adj v x.1 ∧ ¬ G.Adj v y.1 := by
    have hex_j : ∃ j : ℕ, j ≤ q.length ∧ ¬ G.Adj v (q.getVert j).1 :=
      ⟨q.length, le_rfl, by rw [Walk.getVert_length]; exact hw0_nadj⟩
    let j := Nat.find hex_j
    have hj_spec := Nat.find_spec hex_j
    have hj_pos : 1 ≤ j := by
      by_contra h0
      have hj0 : j = 0 := by omega
      have h1 := hj_spec.2
      change ¬ G.Adj v (q.getVert j).1 at h1
      rw [hj0, Walk.getVert_zero] at h1
      exact h1 hu0_adj
    let x := q.getVert (j - 1)
    let y := q.getVert j
    have hx_adj : G.Adj v x.1 := by
      by_contra hna
      exact Nat.find_min hex_j (by omega : j - 1 < j) ⟨by omega, hna⟩
    have hy_nadj : ¬ G.Adj v y.1 := hj_spec.2
    have hxy_adj : G'.Adj x y := by
      have h1 := q.adj_getVert_succ (show j - 1 < q.length by omega)
      rw [show j - 1 + 1 = j by omega] at h1
      exact h1
    have hx_reach : G'.Reachable w0 x := hu0_reach.trans (Walk.reachable (q.takeUntil x (Walk.getVert_mem_support q (j - 1))))
    exact ⟨x, y, hx_reach, hx_reach.trans hxy_adj.reachable, hxy_adj, hx_adj, hy_nadj⟩
  obtain ⟨x, y, hx_r, hy_r, hxy_adj, hvx, hvy⟩ := hex_xy
  -- Since G' is NOT connected, there is some w1 : ↥S not reachable from w0 in G'
  have hex_w1 : ∃ w1 : ↥S, ¬ G'.Reachable w0 w1 := by
    by_contra hall; push Not at hall; apply hG'
    have : Nonempty ↥S := ⟨w0⟩
    exact ⟨fun a b => (hall a).symm.trans (hall b)⟩
  obtain ⟨w1, hw1_nr⟩ := hex_w1
  -- Since G is connected, there is a neighbor z ∈ S of v in the same G'-component as w1
  have hex_z : ∃ z : ↥S, G'.Reachable w1 z ∧ G.Adj v z.1 := by
    obtain ⟨p⟩ := hGc w1.1 v
    have hex_k : ∃ k : ℕ, k ≤ p.length ∧ p.getVert k = v := ⟨p.length, le_rfl, Walk.getVert_length p⟩
    let k := Nat.find hex_k
    have hk_spec := Nat.find_spec hex_k
    have hk_pos : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      have h1 := hk_spec.2
      change p.getVert k = v at h1
      rw [hk0, Walk.getVert_zero] at h1
      exact w1.2 h1
    let z_val : V := p.getVert (k - 1)
    have hz_ne : z_val ≠ v := fun h => Nat.find_min hex_k (by omega : k - 1 < k) ⟨by omega, h⟩
    have hz_adj : G.Adj v z_val := by
      have h1 := p.adj_getVert_succ (show k - 1 < p.length by omega)
      have h2 := hk_spec.2
      change p.getVert k = v at h2
      rw [show k - 1 + 1 = k by omega, h2] at h1
      exact h1.symm
    refine ⟨⟨z_val, hz_ne⟩, ?_, hz_adj⟩
    have hreach_j : ∀ j : ℕ, (hj : j ≤ k - 1) →
        ∃ hjS : p.getVert j ∈ S, G'.Reachable w1 ⟨p.getVert j, hjS⟩ := by
      intro j
      induction j with
      | zero =>
        intro _
        refine ⟨by rw [Walk.getVert_zero]; exact w1.2, ?_⟩
        have heq : (⟨p.getVert 0, by rw [Walk.getVert_zero]; exact w1.2⟩ : ↥S) = w1 :=
          Subtype.ext (Walk.getVert_zero p)
        rw [heq]
      | succ j ihj =>
        intro hj
        obtain ⟨hjS, hreach⟩ := ihj (by omega)
        have hsucc_ne : p.getVert (j + 1) ≠ v := fun h =>
          Nat.find_min hex_k (by omega : j + 1 < k) ⟨by omega, h⟩
        refine ⟨hsucc_ne, hreach.trans ?_⟩
        exact SimpleGraph.Adj.reachable (p.adj_getVert_succ (by omega))
    obtain ⟨_, hreach⟩ := hreach_j (k - 1) le_rfl
    exact hreach
  obtain ⟨z, hz_r, hvz⟩ := hex_z
  -- z - v - x - y is an induced P_4!
  have hnzx : ¬ G.Adj z.1 x.1 := fun hadj =>
    hw1_nr (hx_r.trans ((SimpleGraph.Adj.reachable (show G'.Adj z x from hadj)).symm.trans hz_r.symm))
  have hnzy : ¬ G.Adj z.1 y.1 := fun hadj =>
    hw1_nr (hy_r.trans ((SimpleGraph.Adj.reachable (show G'.Adj z y from hadj)).symm.trans hz_r.symm))
  exact hP4 ⟨z.1, v, x.1, y.1, hvz.symm, hvx, hxy_adj, hnzx, hnzy, hvy⟩

private lemma p4_free_compl {V : Type*} (G : SimpleGraph V)
    (hP4 : ¬ ∃ a b c d : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧
      ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b d) :
    ¬ ∃ a b c d : V, Gᶜ.Adj a b ∧ Gᶜ.Adj b c ∧ Gᶜ.Adj c d ∧
      ¬ Gᶜ.Adj a c ∧ ¬ Gᶜ.Adj a d ∧ ¬ Gᶜ.Adj b d := by
  rintro ⟨a, b, c, d, hab, hbc, hcd, hnac, hnad, hnbd⟩
  have hne_ac : a ≠ c := fun h => hnad (h ▸ hcd)
  have hne_bd : b ≠ d := fun h => hnad (h ▸ hab)
  have hne_ad : a ≠ d := fun h => hnac (h ▸ hcd.symm)
  have hac : G.Adj a c := by by_contra h; exact hnac ⟨hne_ac, h⟩
  have had : G.Adj a d := by by_contra h; exact hnad ⟨hne_ad, h⟩
  have hbd : G.Adj b d := by by_contra h; exact hnbd ⟨hne_bd, h⟩
  exact hP4 ⟨b, d, a, c, hbd, had.symm, hac, fun h => hab.2 h.symm, hbc.2, fun h => hcd.2 h.symm⟩

private lemma seinsche_disconnected_or_compl :
    ∀ (k : ℕ) {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      Fintype.card V = k → 2 ≤ k →
      (¬ ∃ a b c d : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧
        ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b d) →
      ¬ G.Connected ∨ ¬ Gᶜ.Connected := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ihk =>
    intro V _ _ G hcard hk2 hP4
    by_cases hk2_eq : k = 2
    · obtain ⟨u, v, huv, huniv⟩ := Finset.card_eq_two.mp (by rw [Finset.card_univ, hcard, hk2_eq] : (Finset.univ : Finset V).card = 2)
      by_cases hadj : G.Adj u v
      · right
        intro hcc
        obtain ⟨p⟩ := hcc u v
        cases p with
        | nil => exact huv rfl
        | @cons _ w _ huw _ =>
          have hw : w = u ∨ w = v := by
            have : w ∈ ({u, v} : Finset V) := huniv ▸ Finset.mem_univ w
            simpa using this
          rcases hw with hwu | hwv
          · rw [hwu] at huw; exact Gᶜ.loopless.irrefl u huw
          · rw [hwv] at huw; exact huw.2 hadj
      · left
        intro hc
        obtain ⟨p⟩ := hc u v
        cases p with
        | nil => exact huv rfl
        | @cons _ w _ huw _ =>
          have hw : w = u ∨ w = v := by
            have : w ∈ ({u, v} : Finset V) := huniv ▸ Finset.mem_univ w
            simpa using this
          rcases hw with hwu | hwv
          · rw [hwu] at huw; exact G.loopless.irrefl u huw
          · rw [hwv] at huw; exact hadj huw
    · have hk3 : 3 ≤ k := by omega
      obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
      let S : Set V := {w : V | w ≠ v}
      have hS_card : Fintype.card ↥S = k - 1 := by
        have heq : (Finset.univ.erase v : Finset V).card = k - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcard]
        rw [← heq, ← Fintype.card_coe (Finset.univ.erase v)]
        refine Fintype.card_congr ⟨fun x => ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ x.1⟩⟩,
          fun x => ⟨x.1, (Finset.mem_erase.mp x.2).1⟩, fun _ => rfl, fun _ => rfl⟩
      have hP4' : ¬ ∃ a b c d : ↥S, (G.induce S).Adj a b ∧ (G.induce S).Adj b c ∧ (G.induce S).Adj c d ∧
          ¬ (G.induce S).Adj a c ∧ ¬ (G.induce S).Adj a d ∧ ¬ (G.induce S).Adj b d := by
        rintro ⟨a, b, c, d, h1, h2, h3, h4, h5, h6⟩
        exact hP4 ⟨a.1, b.1, c.1, d.1, h1, h2, h3, h4, h5, h6⟩
      have hrec := ihk (k - 1) (by omega) (G.induce S) hS_card (by omega) hP4'
      by_contra hboth
      push Not at hboth
      obtain ⟨hGc, hGcc⟩ := hboth
      rcases hrec with hG' | hG'c
      · exact seinsche_step G (by omega) hP4 v hG' hGc hGcc
      · have hP4_compl := p4_free_compl G hP4
        have hG'c_eq : ¬ (Gᶜ.induce S).Connected := by
          intro hconn
          apply hG'c
          have : Nonempty ↥S := hconn.nonempty
          refine ⟨fun a b => ?_⟩
          obtain ⟨p⟩ := hconn a b
          let hom : (Gᶜ.induce S) →g (G.induce S)ᶜ :=
            ⟨id, fun {x y} h => ⟨fun heq => h.1 (congrArg Subtype.val heq), h.2⟩⟩
          exact Walk.reachable (p.map hom)
        have hGcc_c : (Gᶜ)ᶜ.Connected := by rwa [compl_compl]
        exact seinsche_step Gᶜ (by omega) hP4_compl v hG'c_eq hGcc hGcc_c

private lemma p4_free_indep_mul_clique :
    ∀ (k : ℕ) {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      Fintype.card V = k →
      (¬ ∃ a b c d : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧
        ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b d) →
      k ≤ G.indepNum * G.cliqueNum := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ihk =>
    intro V _ _ G hcard hP4
    by_cases hk0 : k = 0
    · omega
    · by_cases hk1 : k = 1
      · obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
        have h1 : 1 ≤ G.indepNum := by
          have hi : G.IsIndepSet ({v} : Finset V) := by simp [SimpleGraph.isIndepSet_iff]
          have := hi.card_le_indepNum; simp at this; omega
        have h2 : 1 ≤ G.cliqueNum := by
          have hc : G.IsClique ({v} : Finset V) := by simp [SimpleGraph.isClique_iff]
          have := hc.card_le_cliqueNum; simp at this; omega
        nlinarith
      · have hk2 : 2 ≤ k := by omega
        -- Helper: if G is disconnected, split V into V₁ and V₂ with no edges between them
        have hdisconn : ∀ (G0 : SimpleGraph V),
            (¬ ∃ a b c d : V, G0.Adj a b ∧ G0.Adj b c ∧ G0.Adj c d ∧
              ¬ G0.Adj a c ∧ ¬ G0.Adj a d ∧ ¬ G0.Adj b d) →
            ¬ G0.Connected → k ≤ G0.indepNum * G0.cliqueNum := by
          intro G0 hP40 hnc
          obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
          let V₁ : Finset V := Finset.univ.filter fun w => G0.Reachable v₀ w
          let V₂ : Finset V := V₁ᶜ
          have hV1_pos : 1 ≤ V₁.card := Finset.card_pos.mpr ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl _⟩⟩
          have hV2_pos : 1 ≤ V₂.card := by
            by_contra h0
            have hV2_emp : V₂ = ∅ := Finset.card_eq_zero.mp (by omega)
            have hV1_univ : V₁ = Finset.univ := by
              ext w; simp only [Finset.mem_univ, iff_true]
              by_contra hnot
              exact Finset.notMem_empty w (hV2_emp ▸ Finset.mem_compl.mpr hnot)
            apply hnc
            have : Nonempty V := ⟨v₀⟩
            exact ⟨fun a b => ((Finset.mem_filter.mp (hV1_univ ▸ Finset.mem_univ a)).2).symm.trans
              ((Finset.mem_filter.mp (hV1_univ ▸ Finset.mem_univ b)).2)⟩
          have hsum : V₁.card + V₂.card = k := by
            dsimp only [V₂]; rw [Finset.card_compl, hcard]; have := Finset.card_le_univ V₁; omega
          have hno_edge : ∀ u ∈ V₁, ∀ w ∈ V₂, ¬ G0.Adj u w := by
            intro u hu w hw hadj
            have hr1 : G0.Reachable v₀ u := (Finset.mem_filter.mp hu).2
            have hr2 : G0.Reachable v₀ w := hr1.trans hadj.reachable
            exact (Finset.mem_compl.mp hw) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr2⟩)
          have hP4_1 : ¬ ∃ a b c d : ↥V₁, (G0.induce (V₁ : Set V)).Adj a b ∧ (G0.induce (V₁ : Set V)).Adj b c ∧
              (G0.induce (V₁ : Set V)).Adj c d ∧ ¬ (G0.induce (V₁ : Set V)).Adj a c ∧
              ¬ (G0.induce (V₁ : Set V)).Adj a d ∧ ¬ (G0.induce (V₁ : Set V)).Adj b d := by
            rintro ⟨a, b, c, d, h1, h2, h3, h4, h5, h6⟩; exact hP40 ⟨a.1, b.1, c.1, d.1, h1, h2, h3, h4, h5, h6⟩
          have hP4_2 : ¬ ∃ a b c d : ↥V₂, (G0.induce (V₂ : Set V)).Adj a b ∧ (G0.induce (V₂ : Set V)).Adj b c ∧
              (G0.induce (V₂ : Set V)).Adj c d ∧ ¬ (G0.induce (V₂ : Set V)).Adj a c ∧
              ¬ (G0.induce (V₂ : Set V)).Adj a d ∧ ¬ (G0.induce (V₂ : Set V)).Adj b d := by
            rintro ⟨a, b, c, d, h1, h2, h3, h4, h5, h6⟩; exact hP40 ⟨a.1, b.1, c.1, d.1, h1, h2, h3, h4, h5, h6⟩
          have hrec1 := ihk V₁.card (by omega) (G0.induce (V₁ : Set V)) (Fintype.card_coe V₁) hP4_1
          have hrec2 := ihk V₂.card (by omega) (G0.induce (V₂ : Set V)) (Fintype.card_coe V₂) hP4_2
          -- α(G0) ≥ α(G0[V₁]) + α(G0[V₂])
          have hind_add : (G0.induce (V₁ : Set V)).indepNum + (G0.induce (V₂ : Set V)).indepNum ≤ G0.indepNum := by
            obtain ⟨S1, hS1_ind, hS1_card⟩ := (G0.induce (V₁ : Set V)).exists_isNIndepSet_indepNum
            obtain ⟨S2, hS2_ind, hS2_card⟩ := (G0.induce (V₂ : Set V)).exists_isNIndepSet_indepNum
            let U1 : Finset V := S1.image Subtype.val
            let U2 : Finset V := S2.image Subtype.val
            have hdisj : Disjoint U1 U2 := by
              rw [Finset.disjoint_left]; intro x hx1 hx2
              rw [Finset.mem_image] at hx1 hx2
              obtain ⟨a, _, rfl⟩ := hx1; obtain ⟨b, _, hb⟩ := hx2
              exact (Finset.mem_compl.mp b.2) (hb ▸ a.2)
            have hU_ind : G0.IsIndepSet ((U1 ∪ U2 : Finset V) : Set V) := by
              intro x hx y hy hxy hadj
              simp only [Finset.mem_coe, Finset.mem_union, U1, U2, Finset.mem_image] at hx hy
              rcases hx with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ <;> rcases hy with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
              · exact hS1_ind ha hb (fun h => hxy (congrArg Subtype.val h)) hadj
              · exact hno_edge a.1 a.2 b.1 b.2 hadj
              · exact hno_edge b.1 b.2 a.1 a.2 hadj.symm
              · exact hS2_ind ha hb (fun h => hxy (congrArg Subtype.val h)) hadj
            have hle := hU_ind.card_le_indepNum
            rw [Finset.card_union_of_disjoint hdisj,
              Finset.card_image_of_injective S1 Subtype.val_injective,
              Finset.card_image_of_injective S2 Subtype.val_injective] at hle
            omega
          -- ω(G0) ≥ ω(G0[V₁]) and ω(G0) ≥ ω(G0[V₂])
          have hclq1 : (G0.induce (V₁ : Set V)).cliqueNum ≤ G0.cliqueNum := by
            obtain ⟨C, hC_clq, hC_card⟩ := (G0.induce (V₁ : Set V)).exists_isNClique_cliqueNum
            have hC' : G0.IsClique ((C.image Subtype.val : Finset V) : Set V) := by
              intro x hx y hy hxy
              simp only [Finset.mem_coe, Finset.mem_image] at hx hy
              obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy
              exact hC_clq ha hb (fun h => hxy (congrArg Subtype.val h))
            have hle := hC'.card_le_cliqueNum
            rw [Finset.card_image_of_injective C Subtype.val_injective] at hle; omega
          have hclq2 : (G0.induce (V₂ : Set V)).cliqueNum ≤ G0.cliqueNum := by
            obtain ⟨C, hC_clq, hC_card⟩ := (G0.induce (V₂ : Set V)).exists_isNClique_cliqueNum
            have hC' : G0.IsClique ((C.image Subtype.val : Finset V) : Set V) := by
              intro x hx y hy hxy
              simp only [Finset.mem_coe, Finset.mem_image] at hx hy
              obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy
              exact hC_clq ha hb (fun h => hxy (congrArg Subtype.val h))
            have hle := hC'.card_le_cliqueNum
            rw [Finset.card_image_of_injective C Subtype.val_injective] at hle; omega
          nlinarith
        rcases seinsche_disconnected_or_compl k G hcard hk2 hP4 with hnc | hncc
        · exact hdisconn G hP4 hnc
        · have hres := hdisconn Gᶜ (p4_free_compl G hP4) hncc
          rw [G.indepNum_compl, G.cliqueNum_compl, mul_comm] at hres
          exact hres

private lemma p4_eh {m : ℕ} (H : SimpleGraph (Fin m))
    (hP4 : m = 4 ∧ ∃ e : Fin 4 ≃ Fin m, ∀ i j : Fin 4,
      H.Adj (e i) (e j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ n in atTop, ∀ G : SimpleGraph (Fin n),
      (¬ ∃ g : Fin m ↪ Fin n, H = G.comap g) → n ≤ G.indepNum ^ k ∨ n ≤ G.cliqueNum ^ k := by
  obtain ⟨hm4, e, he⟩ := hP4
  refine ⟨2, by omega, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨0, fun n _ G hfree => ?_⟩
  have hG_P4 : ¬ ∃ a b c d : Fin n, G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧
      ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b d := by
    rintro ⟨a, b, c, d, hab, hbc, hcd, hnac, hnad, hnbd⟩
    have h_ab : a ≠ b := G.ne_of_adj hab
    have h_bc : b ≠ c := G.ne_of_adj hbc
    have h_cd : c ≠ d := G.ne_of_adj hcd
    have h_ac : a ≠ c := fun h => hnad (h ▸ hcd)
    have h_ad : a ≠ d := fun h => hnac (h ▸ hcd.symm)
    have h_bd : b ≠ d := fun h => hnad (h ▸ hab)
    have hnca : ¬ G.Adj c a := fun h => hnac h.symm
    have hnda : ¬ G.Adj d a := fun h => hnad h.symm
    have hndb : ¬ G.Adj d b := fun h => hnbd h.symm
    let f4 : Fin 4 → Fin n := fun i =>
      match i.val with
      | 0 => a
      | 1 => b
      | 2 => c
      | _ => d
    have hf4_inj : Function.Injective f4 := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [f4] at hij ⊢
      · exact h_ab hij
      · exact h_ac hij
      · exact h_ad hij
      · exact h_ab hij.symm
      · exact h_bc hij
      · exact h_bd hij
      · exact h_ac hij.symm
      · exact h_bc hij.symm
      · exact h_cd hij
      · exact h_ad hij.symm
      · exact h_bd hij.symm
      · exact h_cd hij.symm
    let g : Fin m ↪ Fin n := ⟨fun x => f4 (e.symm x), fun x y h => e.symm.injective (hf4_inj h)⟩
    apply hfree
    refine ⟨g, ?_⟩
    ext x y
    have hx : x = e (e.symm x) := (e.apply_symm_apply x).symm
    have hy : y = e (e.symm y) := (e.apply_symm_apply y).symm
    conv_lhs => rw [hx, hy]
    rw [he]
    change (e.symm x).val + 1 = (e.symm y).val ∨ (e.symm y).val + 1 = (e.symm x).val ↔
      G.Adj (f4 (e.symm x)) (f4 (e.symm y))
    generalize e.symm x = i; generalize e.symm y = j
    fin_cases i <;> fin_cases j <;> simp [f4, hab, hab.symm, hbc, hbc.symm, hcd, hcd.symm,
      hnac, hnca, hnad, hnda, hnbd, hndb]
  have hmul := p4_free_indep_mul_clique n G (Fintype.card_fin n) hG_P4
  by_cases hcmp : G.indepNum ≤ G.cliqueNum
  · right; nlinarith
  · left; nlinarith

def H1 : Prop :=
  ∀ (m : ℕ), 4 ≤ m → ∀ (H : SimpleGraph (Fin m)),
    2 * (Finset.univ.filter fun p : Fin m × Fin m => H.Adj p.1 p.2).card ≤ m * (m - 1) →
    (∃ u v : Fin m, H.Adj u v) →
    (¬ ∃ c : Fin m, ∀ u v : Fin m, H.Adj u v ↔ u ≠ v ∧ (u = c ∨ v = c)) →
    ¬ H.Connected →
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ n in atTop, ∀ G : SimpleGraph (Fin n),
      (¬ ∃ g : Fin m ↪ Fin n, H = G.comap g) → n ≤ G.indepNum ^ k ∨ n ≤ G.cliqueNum ^ k

def H2 : Prop :=
  ∀ (m : ℕ), 4 ≤ m → ∀ (H : SimpleGraph (Fin m)),
    2 * (Finset.univ.filter fun p : Fin m × Fin m => H.Adj p.1 p.2).card ≤ m * (m - 1) →
    (¬ ∃ c : Fin m, ∀ u v : Fin m, H.Adj u v ↔ u ≠ v ∧ (u = c ∨ v = c)) →
    ¬ (m = 4 ∧ ∃ e : Fin 4 ≃ Fin m, ∀ i j : Fin 4,
      H.Adj (e i) (e j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) →
    H.Connected →
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ n in atTop, ∀ G : SimpleGraph (Fin n),
      (¬ ∃ g : Fin m ↪ Fin n, H = G.comap g) → n ≤ G.indepNum ^ k ∨ n ≤ G.cliqueNum ^ k

theorem main : H1 → H2 → OMA.R_Erdos61_erdos_61_R2_H2_R1.H2 := by
  intro h1 h2 m hm H hdens
  by_cases hedge : ∃ u v : Fin m, H.Adj u v
  · by_cases hstar : ∃ c : Fin m, ∀ u v : Fin m, H.Adj u v ↔ u ≠ v ∧ (u = c ∨ v = c)
    · obtain ⟨c, hc⟩ := hstar
      exact star_eh hm H c hc
    · by_cases hP4 : m = 4 ∧ ∃ e : Fin 4 ≃ Fin m, ∀ i j : Fin 4,
          H.Adj (e i) (e j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val
      · exact p4_eh H hP4
      · by_cases hconn : H.Connected
        · exact h2 m hm H hdens hstar hP4 hconn
        · exact h1 m hm H hdens hedge hstar hconn
  · push Not at hedge
    exact edgeless_eh hm H hedge

end OMA.R_Erdos61_erdos_61_R2_H2_R1_H2_R1
