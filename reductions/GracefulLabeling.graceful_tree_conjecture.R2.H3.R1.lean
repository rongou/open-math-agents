import OMAReductions.R_GracefulLabeling_graceful_tree_conjecture_R2

-- Reduction GracefulLabeling.graceful_tree_conjecture.R2.H3.R1 of step GracefulLabeling.graceful_tree_conjecture.R2.H3
-- Credit: @danwahl

/-!
# Caterpillar, Subdivided-Star, and Small-Order Elimination for Graceful Tree Conjecture `R2.H3`

Eliminates three classical families and all small orders (`m ≤ 6`) directly from
`GracefulLabeling.graceful_tree_conjecture.R2.H3`:
1. **All caterpillars** (`caterpillar_graceful`): Rosa's bipartite staircase graceful labeling
   produces an injective `g : V → ℕ` with `g v ≤ m` realizing every edge length `1..m`.
2. **All subdivided stars `S(2^a, 1^b)`** (`subdivided_star_graceful`): closed-form graceful
   labeling with `c ↦ 0`, length-2 midpoints `u_i ↦ 2i + 2`, length-2 leaves `w_i ↦ 2(a - 1 - i) + 1`,
   and length-1 leaves `y_j ↦ 2a + 1 + j`.
3. **All trees with `m ≤ 6` edges** (`non_caterpillar_non_substar_seven_edges`): every tree with
   `m ≤ 5` edges is a caterpillar, and the unique non-caterpillar with `m = 6` edges is `S(2, 2, 2)`
   (a subdivided star), forcing `7 ≤ m`. Also deduces `a < m` and `b < m` from the `j = 0, c = m`
   divisibility hypothesis.

Splits the remaining `7 ≤ m` non-caterpillar, non-subdivided-star trees into:
- `H1`: trees of radius at most 2 (`∃ c : V, ∀ v : V, T.dist c v ≤ 2`);
- `H2`: trees of radius at least 3 (`¬ ∃ c : V, ∀ v : V, T.dist c v ≤ 2`).
-/

namespace OMA.R_GracefulLabeling_graceful_tree_conjecture_R2_H3_R1

open SimpleGraph Finset
open scoped Classical

private lemma graceful_to_target {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (n : ℕ)
    (g : V ↪ Fin (n + 1))
    (hgrace : ∀ d : Fin n, ∃ u v : V, T.Adj u v ∧ (g u).val + (d.val + 1) = (g v).val) :
    ∃ g' : V → ℕ, Function.Injective g' ∧ (∀ v, g' v ≤ n) ∧
      ∀ d ∈ Finset.Icc 1 n, ∃ a b, T.Adj a b ∧ Nat.dist (g' a) (g' b) = d := by
  refine ⟨fun v => (g v).val, fun u v h => g.injective (Fin.ext h), fun v => by dsimp; have := (g v).isLt; omega, ?_⟩
  intro d hd
  rw [Finset.mem_Icc] at hd
  obtain ⟨u, v, huv, hdiff⟩ := hgrace ⟨d - 1, by omega⟩
  dsimp only at hdiff
  refine ⟨u, v, huv, ?_⟩
  dsimp only
  rw [Nat.dist_eq_sub_of_le (by omega)]
  omega

private lemma caterpillar_graceful {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree) (n : ℕ) (hn : T.edgeFinset.card = n)
    (m : ℕ) (p : Fin m → V) (hp_inj : Function.Injective p)
    (hp_adj : ∀ i : Fin m, (h : i.val + 1 < m) → T.Adj (p i) (p ⟨i.val + 1, h⟩))
    (hcat : ∀ v : V, (∃ i : Fin m, v = p i) ∨ ∃ i : Fin m, T.Adj v (p i)) :
    ∃ g : V ↪ Fin (n + 1),
      ∀ d : Fin n, ∃ u v : V, T.Adj u v ∧ (g u).val + (d.val + 1) = (g v).val := by
  let Spine : Finset V := Finset.univ.image p
  let L : Fin m → Finset V := fun i => Finset.univ.filter fun v => v ∉ Spine ∧ T.Adj v (p i)
  have hL_disj : ∀ i j : Fin m, i ≠ j → Disjoint (L i) (L j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro v hvi hvj
    have hv_notS : v ∉ Spine := (Finset.mem_filter.mp hvi).2.1
    have hadj_i : T.Adj v (p i) := (Finset.mem_filter.mp hvi).2.2
    have hadj_j : T.Adj v (p j) := (Finset.mem_filter.mp hvj).2.2
    have hsp_path : ∀ (a b : ℕ) (ha : a < m) (hb : b < m), a ≤ b →
        ∃ q : T.Walk (p ⟨a, ha⟩) (p ⟨b, hb⟩), q.IsPath ∧ ∀ x ∈ q.support, x ∈ Spine := by
      intro a b ha hb hab
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
      induction k with
      | zero =>
        refine ⟨Walk.nil, Walk.IsPath.nil, fun x hx => ?_⟩
        rw [Walk.support_nil, List.mem_singleton] at hx
        subst hx
        exact Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_univ _, rfl⟩
      | succ k ihk =>
        obtain ⟨q, hq_path, hq_sp⟩ := ihk (by omega) (by omega)
        have hadj_last : T.Adj (p ⟨a + k, by omega⟩) (p ⟨a + (k + 1), hb⟩) := hp_adj ⟨a + k, by omega⟩ (by omega)
        have hnotmem : p ⟨a + (k + 1), hb⟩ ∉ q.support := by
          have hbound : ∀ (c d : ℕ) (hc : c < m) (hd : d < m) (hcd : c ≤ d),
              ∃ r : T.Walk (p ⟨c, hc⟩) (p ⟨d, hd⟩), r.IsPath ∧
                ∀ x ∈ r.support, ∃ t : Fin m, x = p t ∧ c ≤ t.val ∧ t.val ≤ d := by
            intro c d hc hd hcd
            obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hcd
            induction l with
            | zero =>
              refine ⟨Walk.nil, Walk.IsPath.nil, fun x hx => ?_⟩
              rw [Walk.support_nil, List.mem_singleton] at hx
              exact ⟨⟨c, hc⟩, hx, le_rfl, le_rfl⟩
            | succ l ihl =>
              obtain ⟨r, hr_path, hr_b⟩ := ihl (by omega) (by omega)
              have hadj_l : T.Adj (p ⟨c + l, by omega⟩) (p ⟨c + (l + 1), hd⟩) := hp_adj ⟨c + l, by omega⟩ (by omega)
              have hnm : p ⟨c + (l + 1), hd⟩ ∉ r.support := by
                intro hm
                obtain ⟨t, ht_eq, _, ht_le⟩ := hr_b _ hm
                have := congrArg Fin.val (hp_inj ht_eq)
                dsimp at this; omega
              refine ⟨r.concat hadj_l, hr_path.concat hnm hadj_l, fun x hx => ?_⟩
              rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hx
              rcases hx with hx | rfl
              · obtain ⟨t, ht_eq, h1, h2⟩ := hr_b x hx
                exact ⟨t, ht_eq, h1, by omega⟩
              · exact ⟨⟨c + (l + 1), hd⟩, rfl, by omega, le_rfl⟩
          obtain ⟨r, hr_path, hr_b⟩ := hbound a (a + k) ha (by omega) (by omega)
          have hqr : q = r := hT.existsUnique_path (p ⟨a, ha⟩) (p ⟨a + k, by omega⟩) |>.unique hq_path hr_path
          rw [hqr]
          intro hm
          obtain ⟨t, ht_eq, _, ht_le⟩ := hr_b _ hm
          have := congrArg Fin.val (hp_inj ht_eq)
          dsimp at this; omega
        refine ⟨q.concat hadj_last, hq_path.concat hnotmem hadj_last, fun x hx => ?_⟩
        rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hq_sp x hx
        · exact Finset.mem_image.mpr ⟨⟨a + (k + 1), hb⟩, Finset.mem_univ _, rfl⟩
    have htwo : ∀ (a b : Fin m), a.val < b.val → T.Adj v (p a) → T.Adj v (p b) → False := by
      intro a b hab ha hb
      obtain ⟨q, hq_path, hq_sp⟩ := hsp_path a.val b.val a.isLt b.isLt (le_of_lt hab)
      have hv_ne_a : v ≠ p a := fun h => hv_notS (h ▸ Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)
      have hv_ne_b : v ≠ p b := fun h => hv_notS (h ▸ Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩)
      have hpa_ne_pb : p a ≠ p b := fun h => (ne_of_lt hab) (congrArg Fin.val (hp_inj h))
      let q2 : T.Walk (p a) (p b) := Walk.cons ha.symm (Walk.cons hb Walk.nil)
      have hq2_path : q2.IsPath := by rw [Walk.isPath_def]; simp [q2, hv_ne_a.symm, hv_ne_b, hpa_ne_pb]
      have heq : q = q2 := hT.existsUnique_path (p a) (p b) |>.unique hq_path hq2_path
      have hv_mem : v ∈ q.support := by rw [heq]; simp [q2]
      exact hv_notS (hq_sp v hv_mem)
    rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with hlt | hgt
    · exact htwo i j hlt hadj_i hadj_j
    · exact htwo j i hgt hadj_j hadj_i
  have hV_part : ∀ v : V, (∃ i : Fin m, v = p i) ∨ ∃ i : Fin m, v ∈ L i := by
    intro v
    by_cases hv : v ∈ Spine
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hv
      exact Or.inl ⟨i, hi.symm⟩
    · rcases hcat v with ⟨i, rfl⟩ | ⟨i, hadj⟩
      · exact (hv (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)).elim
      · exact Or.inr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, hadj⟩⟩
  have hcard_V : Fintype.card V = n + 1 := by
    have h1 := hT.card_edgeFinset
    omega
  have hsum_V : ∑ i : Fin m, (1 + (L i).card) = n + 1 := by
    have hunion : Spine ∪ Finset.univ.biUnion L = Finset.univ := by
      ext v
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
      rcases hV_part v with ⟨i, rfl⟩ | ⟨i, hi⟩
      · exact Or.inl (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      · exact Or.inr ⟨i, hi⟩
    have hdisj_SL : Disjoint Spine (Finset.univ.biUnion L) := by
      rw [Finset.disjoint_left]
      intro v hvS hvL
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hvL
      exact (Finset.mem_filter.mp hi).2.1 hvS
    have hcard_Sp : Spine.card = m := by
      rw [Finset.card_image_of_injective _ hp_inj, Finset.card_univ, Fintype.card_fin]
    have hcard_bi : (Finset.univ.biUnion L).card = ∑ i : Fin m, (L i).card :=
      Finset.card_biUnion (fun i _ j _ hij => hL_disj i j hij)
    have htot : Spine.card + (Finset.univ.biUnion L).card = n + 1 := by
      rw [← Finset.card_union_of_disjoint hdisj_SL, hunion, Finset.card_univ, hcard_V]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    omega
  let cntA : ℕ → ℕ := fun k =>
    ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < k), if Even i.val then 1 else (L i).card
  let cntB : ℕ → ℕ := fun k =>
    ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < k), if Even i.val then (L i).card else 1
  let S : ℕ → ℕ := fun k => cntA k + cntB k
  have hS_eq : ∀ k : ℕ, S k = ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < k), (1 + (L i).card) := by
    intro k; dsimp only [S, cntA, cntB]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_; split_ifs <;> omega
  have hS_zero : S 0 = 0 := by simp [hS_eq]
  have hS_m : S m = n + 1 := by
    rw [hS_eq]
    have : Finset.univ.filter (fun i : Fin m => i.val < m) = Finset.univ := by ext i; simp
    rw [this, hsum_V]
  have hcntA_step : ∀ i : Fin m, cntA (i.val + 1) = cntA i.val + if Even i.val then 1 else (L i).card := by
    intro i; dsimp only [cntA]
    have hfilt : Finset.univ.filter (fun j : Fin m => j.val < i.val + 1) =
        insert i (Finset.univ.filter (fun j : Fin m => j.val < i.val)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
    rw [hfilt, Finset.sum_insert (by simp), add_comm]
  have hcntB_step : ∀ i : Fin m, cntB (i.val + 1) = cntB i.val + if Even i.val then (L i).card else 1 := by
    intro i; dsimp only [cntB]
    have hfilt : Finset.univ.filter (fun j : Fin m => j.val < i.val + 1) =
        insert i (Finset.univ.filter (fun j : Fin m => j.val < i.val)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
    rw [hfilt, Finset.sum_insert (by simp), add_comm]
  have hS_step : ∀ i : Fin m, S (i.val + 1) = S i.val + (1 + (L i).card) := by
    intro i; dsimp only [S]; rw [hcntA_step, hcntB_step]; split_ifs <;> omega
  have hcntA_mono : ∀ a b : ℕ, a ≤ b → cntA a ≤ cntA b := fun a b hab =>
    Finset.sum_le_sum_of_subset (fun x hx => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; omega)
  have hcntB_mono : ∀ a b : ℕ, a ≤ b → cntB a ≤ cntB b := fun a b hab =>
    Finset.sum_le_sum_of_subset (fun x hx => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; omega)
  let eL : ∀ i : Fin m, ↥(L i) ≃ Fin (L i).card := fun i => (L i).equivFin
  let labelVal : V → ℕ := fun v =>
    if hsp : ∃ i : Fin m, v = p i then
      let i := Classical.choose hsp
      if Even i.val then cntA i.val else n - cntB i.val
    else
      have hL_ex : ∃ i : Fin m, v ∈ L i := (hV_part v).resolve_left hsp
      let i := Classical.choose hL_ex
      let hi : v ∈ L i := Classical.choose_spec hL_ex
      if Even i.val then n - (cntB i.val + (eL i ⟨v, hi⟩).val)
      else cntA i.val + (eL i ⟨v, hi⟩).val
  have hlabel_p : ∀ i : Fin m, labelVal (p i) = if Even i.val then cntA i.val else n - cntB i.val := by
    intro i; have hsp : ∃ j : Fin m, p i = p j := ⟨i, rfl⟩
    simp only [labelVal, hsp, ↓reduceDIte]
    rw [(hp_inj (Classical.choose_spec hsp)).symm]
  have hlabel_L : ∀ (i : Fin m) (v : V) (hv : v ∈ L i),
      labelVal v = if Even i.val then n - (cntB i.val + (eL i ⟨v, hv⟩).val)
        else cntA i.val + (eL i ⟨v, hv⟩).val := by
    intro i v hv
    have hsp : ¬ ∃ j : Fin m, v = p j := by
      rintro ⟨j, rfl⟩
      exact (Finset.mem_filter.mp hv).2.1 (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
    simp only [labelVal, hsp, ↓reduceDIte]
    have hL_ex : ∃ j : Fin m, v ∈ L j := ⟨i, hv⟩
    have heq : Classical.choose hL_ex = i := by
      by_contra hne
      exact Finset.disjoint_left.mp (hL_disj _ _ hne) (Classical.choose_spec hL_ex) hv
    cases heq; rfl
  have hA_p : ∀ i : Fin m, Even i.val → cntA i.val < cntA m := fun i hev => by
    have h1 := hcntA_step i; rw [if_pos hev] at h1; have h2 := hcntA_mono (i.val + 1) m i.isLt; omega
  have hB_p : ∀ i : Fin m, ¬ Even i.val → cntB i.val < cntB m := fun i hodd => by
    have h1 := hcntB_step i; rw [if_neg hodd] at h1; have h2 := hcntB_mono (i.val + 1) m i.isLt; omega
  have hB_L : ∀ (i : Fin m) (v : V) (hv : v ∈ L i), Even i.val → cntB i.val + (eL i ⟨v, hv⟩).val < cntB m := fun i v hv hev => by
    have h1 := hcntB_step i; rw [if_pos hev] at h1; have h2 := hcntB_mono (i.val + 1) m i.isLt; have h3 := (eL i ⟨v, hv⟩).isLt; omega
  have hA_L : ∀ (i : Fin m) (v : V) (hv : v ∈ L i), ¬ Even i.val → cntA i.val + (eL i ⟨v, hv⟩).val < cntA m := fun i v hv hodd => by
    have h1 := hcntA_step i; rw [if_neg hodd] at h1; have h2 := hcntA_mono (i.val + 1) m i.isLt; have h3 := (eL i ⟨v, hv⟩).isLt; omega
  have hlabel_lt : ∀ v : V, labelVal v < n + 1 := fun v => by
    rcases hV_part v with ⟨i, rfl⟩ | ⟨i, hv⟩
    · rw [hlabel_p]; split_ifs with hev
      · have := hA_p i hev; dsimp only [S] at hS_m; omega
      · omega
    · rw [hlabel_L i v hv]; split_ifs with hev
      · omega
      · have := hA_L i v hv hev; dsimp only [S] at hS_m; omega
  have hlabel_inj : Function.Injective labelVal := by
    intro u v heq
    rcases hV_part u with ⟨i, rfl⟩ | ⟨i, hui⟩ <;> rcases hV_part v with ⟨j, rfl⟩ | ⟨j, hvj⟩
    · rw [hlabel_p i, hlabel_p j] at heq
      split_ifs at heq with hi hj hj
      · have h1 := hcntA_step i; rw [if_pos hi] at h1
        have h2 := hcntA_step j; rw [if_pos hj] at h2
        rcases lt_trichotomy i.val j.val with hlt | hval | hgt
        · have := hcntA_mono (i.val + 1) j.val hlt; omega
        · rw [Fin.ext hval]
        · have := hcntA_mono (j.val + 1) i.val hgt; omega
      · have := hA_p i hi; have := hB_p j hj; dsimp only [S] at hS_m; omega
      · have := hB_p i hi; have := hA_p j hj; dsimp only [S] at hS_m; omega
      · have h1 := hcntB_step i; rw [if_neg hi] at h1
        have h2 := hcntB_step j; rw [if_neg hj] at h2
        have hb1 := hB_p i hi; have hb2 := hB_p j hj; dsimp only [S] at hS_m
        rcases lt_trichotomy i.val j.val with hlt | hval | hgt
        · have := hcntB_mono (i.val + 1) j.val hlt; omega
        · rw [Fin.ext hval]
        · have := hcntB_mono (j.val + 1) i.val hgt; omega
    · rw [hlabel_p i, hlabel_L j v hvj] at heq
      split_ifs at heq with hi hj hj
      · have := hA_p i hi; have := hB_L j v hvj hj; dsimp only [S] at hS_m; omega
      · have h1 := hcntA_step i; rw [if_pos hi] at h1
        have h2 := hcntA_step j; rw [if_neg hj] at h2
        have h3 := (eL j ⟨v, hvj⟩).isLt
        rcases lt_trichotomy i.val j.val with hlt | hval | hgt
        · have := hcntA_mono (i.val + 1) j.val hlt; omega
        · exact (hj (hval ▸ hi)).elim
        · have := hcntA_mono (j.val + 1) i.val hgt; omega
      · have h1 := hcntB_step i; rw [if_neg hi] at h1
        have h2 := hcntB_step j; rw [if_pos hj] at h2
        have h3 := (eL j ⟨v, hvj⟩).isLt
        have hb1 := hB_p i hi; have hb2 := hB_L j v hvj hj; dsimp only [S] at hS_m
        rcases lt_trichotomy i.val j.val with hlt | hval | hgt
        · have := hcntB_mono (i.val + 1) j.val hlt; omega
        · exact (hi (hval ▸ hj)).elim
        · have := hcntB_mono (j.val + 1) i.val hgt; omega
      · have := hB_p i hi; have := hA_L j v hvj hj; dsimp only [S] at hS_m; omega
    · rw [hlabel_L i u hui, hlabel_p j] at heq
      split_ifs at heq with hi hj hj
      · have := hB_L i u hui hi; have := hA_p j hj; dsimp only [S] at hS_m; omega
      · have h1 := hcntB_step i; rw [if_pos hi] at h1
        have h2 := hcntB_step j; rw [if_neg hj] at h2
        have h3 := (eL i ⟨u, hui⟩).isLt
        have hb1 := hB_L i u hui hi; have hb2 := hB_p j hj; dsimp only [S] at hS_m
        rcases lt_trichotomy i.val j.val with hlt | hval | hgt
        · have := hcntB_mono (i.val + 1) j.val hlt; omega
        · exact (hj (hval ▸ hi)).elim
        · have := hcntB_mono (j.val + 1) i.val hgt; omega
      · have h1 := hcntA_step i; rw [if_neg hi] at h1
        have h2 := hcntA_step j; rw [if_pos hj] at h2
        have h3 := (eL i ⟨u, hui⟩).isLt
        rcases lt_trichotomy i.val j.val with hlt | hval | hgt
        · have := hcntA_mono (i.val + 1) j.val hlt; omega
        · exact (hi (hval ▸ hj)).elim
        · have := hcntA_mono (j.val + 1) i.val hgt; omega
      · have := hA_L i u hui hi; have := hB_p j hj; dsimp only [S] at hS_m; omega
    · rw [hlabel_L i u hui, hlabel_L j v hvj] at heq
      split_ifs at heq with hi hj hj
      · have h1 := hcntB_step i; rw [if_pos hi] at h1
        have h2 := hcntB_step j; rw [if_pos hj] at h2
        have h3 := (eL i ⟨u, hui⟩).isLt; have h4 := (eL j ⟨v, hvj⟩).isLt
        have hb1 := hB_L i u hui hi; have hb2 := hB_L j v hvj hj; dsimp only [S] at hS_m
        rcases lt_trichotomy i.val j.val with hlt | hval | hgt
        · have := hcntB_mono (i.val + 1) j.val hlt; omega
        · have hij : i = j := Fin.ext hval; subst hij
          have heval : (eL i ⟨u, hui⟩).val = (eL i ⟨v, hvj⟩).val := by omega
          exact congrArg Subtype.val ((eL i).injective (Fin.ext heval))
        · have := hcntB_mono (j.val + 1) i.val hgt; omega
      · have := hB_L i u hui hi; have := hA_L j v hvj hj; dsimp only [S] at hS_m; omega
      · have := hA_L i u hui hi; have := hB_L j v hvj hj; dsimp only [S] at hS_m; omega
      · have h1 := hcntA_step i; rw [if_neg hi] at h1
        have h2 := hcntA_step j; rw [if_neg hj] at h2
        have h3 := (eL i ⟨u, hui⟩).isLt; have h4 := (eL j ⟨v, hvj⟩).isLt
        rcases lt_trichotomy i.val j.val with hlt | hval | hgt
        · have := hcntA_mono (i.val + 1) j.val hlt; omega
        · have hij : i = j := Fin.ext hval; subst hij
          have heval : (eL i ⟨u, hui⟩).val = (eL i ⟨v, hvj⟩).val := by omega
          exact congrArg Subtype.val ((eL i).injective (Fin.ext heval))
        · have := hcntA_mono (j.val + 1) i.val hgt; omega
  let g : V ↪ Fin (n + 1) := ⟨fun v => ⟨labelVal v, hlabel_lt v⟩, fun u v h => hlabel_inj (congrArg Fin.val h)⟩
  refine ⟨g, fun d => ?_⟩
  let t : ℕ := n - (d.val + 1)
  have ht_lt : t < n := by omega
  have hex_i : ∃ i : Fin m, S i.val ≤ t ∧ t < S (i.val + 1) := by
    have hex_k : ∃ k : ℕ, t < S (k + 1) ∧ k < m := by
      have hm_pos : 0 < m := by
        by_contra h0; have hm0 : m = 0 := by omega
        rw [hm0, hS_zero] at hS_m; omega
      refine ⟨m - 1, ?_, by omega⟩
      rw [show m - 1 + 1 = m by omega, hS_m]; omega
    let k := Nat.find hex_k
    have hk_spec := Nat.find_spec hex_k
    refine ⟨⟨k, hk_spec.2⟩, ?_, hk_spec.1⟩
    change S k ≤ t
    by_cases hk0 : k = 0
    · rw [hk0, hS_zero]; omega
    · by_contra hlt
      have := Nat.find_min hex_k (show k - 1 < k by omega)
      push Not at hlt
      have h1 : t < S (k - 1 + 1) := by rw [show k - 1 + 1 = k by omega]; exact hlt
      exact this ⟨h1, by omega⟩
  obtain ⟨i, hi_le, hi_lt⟩ := hex_i
  let r : ℕ := t - S i.val
  have hr_le : r ≤ (L i).card := by have := hS_step i; omega
  by_cases hr_lt : r < (L i).card
  · let v_sub : ↥(L i) := (eL i).symm ⟨r, hr_lt⟩
    have hv_adj : T.Adj v_sub.1 (p i) := (Finset.mem_filter.mp v_sub.2).2.2
    have heL_v : (eL i v_sub).val = r := by
      change (eL i ((eL i).symm ⟨r, hr_lt⟩)).val = r; rw [(eL i).apply_symm_apply]
    by_cases hev : Even i.val
    · refine ⟨p i, v_sub.1, hv_adj.symm, ?_⟩
      change labelVal (p i) + (d.val + 1) = labelVal v_sub.1
      rw [hlabel_p i, hlabel_L i v_sub.1 v_sub.2, if_pos hev, if_pos hev, heL_v]
      have := hB_L i v_sub.1 v_sub.2 hev
      dsimp only [S, t, r] at hi_le hi_lt hS_m ⊢; omega
    · refine ⟨v_sub.1, p i, hv_adj, ?_⟩
      change labelVal v_sub.1 + (d.val + 1) = labelVal (p i)
      rw [hlabel_p i, hlabel_L i v_sub.1 v_sub.2, if_neg hev, if_neg hev, heL_v]
      have := hB_p i hev
      dsimp only [S, t, r] at hi_le hi_lt hS_m ⊢; omega
  · have hr_eq : r = (L i).card := by omega
    have hi_next : i.val + 1 < m := by
      by_contra hge; have hi_eq : i.val + 1 = m := by omega
      have h1 := hS_step i; rw [hi_eq, hS_m] at h1; omega
    let j : Fin m := ⟨i.val + 1, hi_next⟩
    have hij_adj : T.Adj (p i) (p j) := hp_adj i hi_next
    by_cases hev : Even i.val
    · have hj_odd : ¬ Even j.val := by dsimp only [j]; rw [Nat.even_add_one]; exact not_not.mpr hev
      refine ⟨p i, p j, hij_adj, ?_⟩
      change labelVal (p i) + (d.val + 1) = labelVal (p j)
      rw [hlabel_p i, hlabel_p j, if_pos hev, if_neg hj_odd]
      have hcb := hcntB_step i; rw [if_pos hev] at hcb
      have := hB_p j hj_odd
      dsimp only [j, S, t, r] at hi_le hi_lt hcb this hS_m hr_eq ⊢; omega
    · have hj_ev : Even j.val := by dsimp only [j]; rw [Nat.even_add_one]; exact hev
      refine ⟨p j, p i, hij_adj.symm, ?_⟩
      change labelVal (p j) + (d.val + 1) = labelVal (p i)
      rw [hlabel_p i, hlabel_p j, if_neg hev, if_pos hj_ev]
      have hca := hcntA_step i; rw [if_neg hev] at hca
      have := hB_p i hev
      dsimp only [j, S, t, r] at hi_le hi_lt hca this hS_m hr_eq ⊢; omega

private lemma subdivided_star_graceful {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree) (n : ℕ) (hn : T.edgeFinset.card = n)
    (c : V) (hrad : ∀ v : V, T.dist c v ≤ 2)
    (hdeg2 : ∀ u : V, T.Adj c u → ∀ w₁ w₂ : V, w₁ ≠ c → w₂ ≠ c → T.Adj u w₁ → T.Adj u w₂ → w₁ = w₂) :
    ∃ g : V ↪ Fin (n + 1),
      ∀ d : Fin n, ∃ u v : V, T.Adj u v ∧ (g u).val + (d.val + 1) = (g v).val := by
  let U : Finset V := Finset.univ.filter fun u => T.Adj c u ∧ ∃ w : V, w ≠ c ∧ T.Adj u w
  let Y : Finset V := Finset.univ.filter fun u => T.Adj c u ∧ ¬ ∃ w : V, w ≠ c ∧ T.Adj u w
  let W : Finset V := Finset.univ.filter fun w => w ≠ c ∧ ¬ T.Adj c w
  have hW_parent : ∀ w ∈ W, ∃! u : V, u ∈ U ∧ T.Adj u w := by
    intro w hw
    have hw_ne : w ≠ c := (Finset.mem_filter.mp hw).2.1
    have hw_nadj : ¬ T.Adj c w := (Finset.mem_filter.mp hw).2.2
    obtain ⟨p, hp_len⟩ := hT.connected.exists_walk_length_eq_dist c w
    have hdist : T.dist c w = 2 := by
      have hle := hrad w
      have hne0 : T.dist c w ≠ 0 := fun h0 =>
        hw_ne (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h0 |>.resolve_right
          (not_not.mpr (hT.connected c w))).symm
      have hne1 : T.dist c w ≠ 1 := by
        intro h1; rw [h1] at hp_len
        cases p with
        | nil => simp at hp_len
        | cons hadj p' =>
          cases p' with
          | nil => exact hw_nadj hadj
          | cons _ _ => simp at hp_len
      omega
    rw [hdist] at hp_len
    cases p with
    | nil => simp at hp_len
    | @cons _ u _ hcu p' =>
      cases p' with
      | nil => simp at hp_len
      | @cons _ w' _ huw p'' =>
        cases p'' with
        | nil =>
          have huU : u ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcu, w, hw_ne, huw⟩
          refine ⟨u, ⟨huU, huw⟩, fun u' ⟨hu'U, hu'w⟩ => ?_⟩
          have hcu' : T.Adj c u' := (Finset.mem_filter.mp hu'U).2.1
          let q1 : T.Walk c w := Walk.cons hcu (Walk.cons huw Walk.nil)
          let q2 : T.Walk c w := Walk.cons hcu' (Walk.cons hu'w Walk.nil)
          have hq1 : q1.IsPath := by rw [Walk.isPath_def]; simp [q1, T.ne_of_adj hcu, T.ne_of_adj huw, hw_ne.symm]
          have hq2 : q2.IsPath := by rw [Walk.isPath_def]; simp [q2, T.ne_of_adj hcu', T.ne_of_adj hu'w, hw_ne.symm]
          exact (congrArg (fun q : T.Walk c w => q.getVert 1) ((hT.existsUnique_path c w).unique hq1 hq2)).symm
        | cons _ _ => simp at hp_len
  have hU_child : ∀ u ∈ U, ∃! w : V, w ∈ W ∧ T.Adj u w := by
    intro u hu
    have hcu : T.Adj c u := (Finset.mem_filter.mp hu).2.1
    obtain ⟨w, hw_ne, huw⟩ := (Finset.mem_filter.mp hu).2.2
    have hw_nadj : ¬ T.Adj c w := by
      intro hcw
      let cyc : T.Walk c c := Walk.cons hcu (Walk.cons huw (Walk.cons hcw.symm Walk.nil))
      have hcyc : cyc.IsCycle := by
        refine Walk.IsCycle.mk (Walk.IsCircuit.mk ⟨?_⟩ (by simp [cyc])) ?_
        · simp [cyc, T.ne_of_adj hcu, T.ne_of_adj huw, hw_ne.symm, (T.ne_of_adj hcu).symm]
        · simp [cyc, T.ne_of_adj huw, (T.ne_of_adj hcu).symm, hw_ne]
      exact hT.isAcyclic cyc hcyc
    have hwW : w ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_ne, hw_nadj⟩
    refine ⟨w, ⟨hwW, huw⟩, fun w' ⟨hw'W, huw'⟩ => ?_⟩
    exact hdeg2 u hcu w' w (Finset.mem_filter.mp hw'W).2.1 hw_ne huw' huw
  let childOf : ↥U → ↥W := fun u => ⟨Classical.choose (hU_child u.1 u.2), (Classical.choose_spec (hU_child u.1 u.2)).1.1⟩
  have hchild_adj : ∀ u : ↥U, T.Adj u.1 (childOf u).1 := fun u => (Classical.choose_spec (hU_child u.1 u.2)).1.2
  have hchild_bij : Function.Bijective childOf := by
    constructor
    · intro u₁ u₂ heq
      have h1 : T.Adj u₁.1 (childOf u₁).1 := hchild_adj u₁
      have h2 : T.Adj u₂.1 (childOf u₁).1 := heq ▸ hchild_adj u₂
      exact Subtype.ext ((hW_parent (childOf u₁).1 (childOf u₁).2).unique ⟨u₁.2, h1⟩ ⟨u₂.2, h2⟩)
    · intro w
      obtain ⟨u, ⟨huU, huw⟩, _⟩ := hW_parent w.1 w.2
      refine ⟨⟨u, huU⟩, Subtype.ext ?_⟩
      exact (hU_child u huU).unique (Classical.choose_spec (hU_child u huU)).1 ⟨w.2, huw⟩
  let eUW : ↥U ≃ ↥W := Equiv.ofBijective childOf hchild_bij
  let a : ℕ := U.card
  let b : ℕ := Y.card
  have hW_card : W.card = a := by
    dsimp only [a]; rw [← Fintype.card_coe U, ← Fintype.card_coe W]; exact (Fintype.card_congr eUW).symm
  have hcard_V : Fintype.card V = n + 1 := by have h1 := hT.card_edgeFinset; omega
  have hn_eq : n = 2 * a + b := by
    have hdisj_UY : Disjoint U Y := by
      rw [Finset.disjoint_left]; intro v h1 h2; exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
    have hdisj_UYW : Disjoint (U ∪ Y) W := by
      rw [Finset.disjoint_left]; intro v h1 h2
      have hcv : T.Adj c v := (Finset.mem_union.mp h1).elim (fun h => (Finset.mem_filter.mp h).2.1) (fun h => (Finset.mem_filter.mp h).2.1)
      exact (Finset.mem_filter.mp h2).2.2 hcv
    have hc_not : c ∉ (U ∪ Y) ∪ W := by
      intro h
      rcases Finset.mem_union.mp h with h1 | h2
      · rcases Finset.mem_union.mp h1 with hU | hY
        · exact T.loopless.irrefl c (Finset.mem_filter.mp hU).2.1
        · exact T.loopless.irrefl c (Finset.mem_filter.mp hY).2.1
      · exact (Finset.mem_filter.mp h2).2.1 rfl
    have hunion : insert c ((U ∪ Y) ∪ W) = Finset.univ := by
      ext v; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_univ, iff_true]
      by_cases hvc : v = c
      · exact Or.inl hvc
      · by_cases hadj : T.Adj c v
        · by_cases hex : ∃ w : V, w ≠ c ∧ T.Adj v w
          · exact Or.inr (Or.inl (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, hex⟩)))
          · exact Or.inr (Or.inl (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, hex⟩)))
        · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvc, hadj⟩))
    have htot := congrArg Finset.card hunion
    rw [Finset.card_insert_of_notMem hc_not, Finset.card_union_of_disjoint hdisj_UYW,
      Finset.card_union_of_disjoint hdisj_UY, Finset.card_univ, hcard_V, hW_card] at htot
    dsimp only [a, b]; omega
  let eU : ↥U ≃ Fin a := U.equivFin
  let eY : ↥Y ≃ Fin b := Y.equivFin
  let labelVal : V → ℕ := fun v =>
    if hu : v ∈ U then 2 * (eU ⟨v, hu⟩).val + 2
    else if hw : v ∈ W then 2 * (a - 1 - (eU (eUW.symm ⟨v, hw⟩)).val) + 1
    else if hy : v ∈ Y then 2 * a + 1 + (eY ⟨v, hy⟩).val
    else 0
  have hlabel_c : labelVal c = 0 := by
    have h1 : c ∉ U := fun h => T.loopless.irrefl c (Finset.mem_filter.mp h).2.1
    have h2 : c ∉ W := fun h => (Finset.mem_filter.mp h).2.1 rfl
    have h3 : c ∉ Y := fun h => T.loopless.irrefl c (Finset.mem_filter.mp h).2.1
    simp [labelVal, h1, h2, h3]
  have hlabel_U : ∀ (u : V) (hu : u ∈ U), labelVal u = 2 * (eU ⟨u, hu⟩).val + 2 := fun u hu => by simp [labelVal, hu]
  have hlabel_W : ∀ (u : ↥U), labelVal (eUW u).1 = 2 * (a - 1 - (eU u).val) + 1 := fun u => by
    have hnotU : (eUW u).1 ∉ U := fun h => (Finset.mem_filter.mp (eUW u).2).2.2 (Finset.mem_filter.mp h).2.1
    have hWmem : (eUW u).1 ∈ W := (eUW u).2
    simp only [labelVal, hnotU, hWmem, ↓reduceDIte]
    rw [eUW.symm_apply_apply u]
  have hlabel_Y : ∀ (y : V) (hy : y ∈ Y), labelVal y = 2 * a + 1 + (eY ⟨y, hy⟩).val := fun y hy => by
    have hnotU : y ∉ U := fun h => (Finset.mem_filter.mp hy).2.2 (Finset.mem_filter.mp h).2.2
    have hnotW : y ∉ W := fun h => (Finset.mem_filter.mp h).2.2 (Finset.mem_filter.mp hy).2.1
    simp [labelVal, hnotU, hnotW, hy]
  have hlabel_lt : ∀ v : V, labelVal v < n + 1 := fun v => by
    by_cases hu : v ∈ U
    · rw [hlabel_U v hu]; have := (eU ⟨v, hu⟩).isLt; omega
    · by_cases hw : v ∈ W
      · have heq : v = (eUW (eUW.symm ⟨v, hw⟩)).1 := congrArg Subtype.val (eUW.apply_symm_apply ⟨v, hw⟩).symm
        rw [heq, hlabel_W]; have := (eU (eUW.symm ⟨v, hw⟩)).isLt; omega
      · by_cases hy : v ∈ Y
        · rw [hlabel_Y v hy]; have := (eY ⟨v, hy⟩).isLt; omega
        · simp [labelVal, hu, hw, hy]
  have hlabel_inj : Function.Injective labelVal := by
    intro v₁ v₂ heq
    by_cases hu1 : v₁ ∈ U <;> by_cases hu2 : v₂ ∈ U
    · simp only [labelVal, hu1, hu2, ↓reduceDIte] at heq
      have hval : (eU ⟨v₁, hu1⟩).val = (eU ⟨v₂, hu2⟩).val := by omega
      exact congrArg Subtype.val (eU.injective (Fin.ext hval))
    · by_cases hw2 : v₂ ∈ W
      · simp only [labelVal, hu1, hu2, hw2, ↓reduceDIte] at heq; omega
      · by_cases hy2 : v₂ ∈ Y
        · simp only [labelVal, hu1, hu2, hw2, hy2, ↓reduceDIte] at heq; have := (eU ⟨v₁, hu1⟩).isLt; omega
        · simp only [labelVal, hu1, hu2, hw2, hy2, ↓reduceDIte] at heq; omega
    · by_cases hw1 : v₁ ∈ W
      · simp only [labelVal, hu1, hw1, hu2, ↓reduceDIte] at heq; omega
      · by_cases hy1 : v₁ ∈ Y
        · simp only [labelVal, hu1, hw1, hy1, hu2, ↓reduceDIte] at heq; have := (eU ⟨v₂, hu2⟩).isLt; omega
        · simp only [labelVal, hu1, hw1, hy1, hu2, ↓reduceDIte] at heq; omega
    · by_cases hw1 : v₁ ∈ W <;> by_cases hw2 : v₂ ∈ W
      · simp only [labelVal, hu1, hw1, hu2, hw2, ↓reduceDIte] at heq
        have h1 := (eU (eUW.symm ⟨v₁, hw1⟩)).isLt; have h2 := (eU (eUW.symm ⟨v₂, hw2⟩)).isLt
        have h3 : eUW.symm ⟨v₁, hw1⟩ = eUW.symm ⟨v₂, hw2⟩ := eU.injective (Fin.ext (by omega))
        exact congrArg Subtype.val (eUW.symm.injective h3)
      · by_cases hy2 : v₂ ∈ Y
        · simp only [labelVal, hu1, hw1, hu2, hw2, hy2, ↓reduceDIte] at heq; have := (eU (eUW.symm ⟨v₁, hw1⟩)).isLt; omega
        · simp only [labelVal, hu1, hw1, hu2, hw2, hy2, ↓reduceDIte] at heq; omega
      · by_cases hy1 : v₁ ∈ Y
        · simp only [labelVal, hu1, hw1, hy1, hu2, hw2, ↓reduceDIte] at heq; have := (eU (eUW.symm ⟨v₂, hw2⟩)).isLt; omega
        · simp only [labelVal, hu1, hw1, hy1, hu2, hw2, ↓reduceDIte] at heq; omega
      · by_cases hy1 : v₁ ∈ Y <;> by_cases hy2 : v₂ ∈ Y
        · simp only [labelVal, hu1, hw1, hy1, hu2, hw2, hy2, ↓reduceDIte] at heq
          have hval : (eY ⟨v₁, hy1⟩).val = (eY ⟨v₂, hy2⟩).val := by omega
          exact congrArg Subtype.val (eY.injective (Fin.ext hval))
        · simp only [labelVal, hu1, hw1, hy1, hu2, hw2, hy2, ↓reduceDIte] at heq; omega
        · simp only [labelVal, hu1, hw1, hy1, hu2, hw2, hy2, ↓reduceDIte] at heq; omega
        · have hc1 : v₁ = c := by
            by_contra hne
            by_cases hadj : T.Adj c v₁
            · by_cases hex : ∃ w : V, w ≠ c ∧ T.Adj v₁ w
              · exact hu1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, hex⟩)
              · exact hy1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, hex⟩)
            · exact hw1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hadj⟩)
          have hc2 : v₂ = c := by
            by_contra hne
            by_cases hadj : T.Adj c v₂
            · by_cases hex : ∃ w : V, w ≠ c ∧ T.Adj v₂ w
              · exact hu2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, hex⟩)
              · exact hy2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, hex⟩)
            · exact hw2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hadj⟩)
          exact hc1.trans hc2.symm
  let g : V ↪ Fin (n + 1) := ⟨fun v => ⟨labelVal v, hlabel_lt v⟩, fun u v h => hlabel_inj (congrArg Fin.val h)⟩
  refine ⟨g, fun d => ?_⟩
  let len : ℕ := d.val + 1
  have hlen_pos : 1 ≤ len := by omega
  have hlen_le : len ≤ 2 * a + b := by have := d.isLt; omega
  by_cases hbig : 2 * a + 1 ≤ len
  · let y_sub : ↥Y := eY.symm ⟨len - (2 * a + 1), by omega⟩
    refine ⟨c, y_sub.1, (Finset.mem_filter.mp y_sub.2).2.1, ?_⟩
    change labelVal c + len = labelVal y_sub.1
    rw [hlabel_c, hlabel_Y y_sub.1 y_sub.2]
    have heY_y : (eY y_sub).val = len - (2 * a + 1) := by
      change (eY (eY.symm ⟨len - (2 * a + 1), by omega⟩)).val = len - (2 * a + 1); rw [eY.apply_symm_apply]
    rw [heY_y]; omega
  · by_cases hev : len % 2 = 0
    · let i : ℕ := len / 2 - 1
      have hi_lt : i < a := by omega
      let u_sub : ↥U := eU.symm ⟨i, hi_lt⟩
      refine ⟨c, u_sub.1, (Finset.mem_filter.mp u_sub.2).2.1, ?_⟩
      change labelVal c + len = labelVal u_sub.1
      rw [hlabel_c, hlabel_U u_sub.1 u_sub.2]
      have heU_u : (eU u_sub).val = i := by
        change (eU (eU.symm ⟨i, hi_lt⟩)).val = i; rw [eU.apply_symm_apply]
      rw [heU_u]; omega
    · by_cases hmod : (len + 2 * a) % 4 = 3
      · let i : ℕ := (len + 2 * a - 3) / 4
        have hi_lt : i < a := by omega
        let u_sub : ↥U := eU.symm ⟨i, hi_lt⟩
        refine ⟨(eUW u_sub).1, u_sub.1, (hchild_adj u_sub).symm, ?_⟩
        change labelVal (eUW u_sub).1 + len = labelVal u_sub.1
        rw [hlabel_W u_sub, hlabel_U u_sub.1 u_sub.2]
        have heU_u : (eU u_sub).val = i := by
          change (eU (eU.symm ⟨i, hi_lt⟩)).val = i; rw [eU.apply_symm_apply]
        rw [heU_u]; omega
      · let i : ℕ := (2 * a - 3 - len) / 4
        have hi_lt : i < a := by omega
        let u_sub : ↥U := eU.symm ⟨i, hi_lt⟩
        refine ⟨u_sub.1, (eUW u_sub).1, hchild_adj u_sub, ?_⟩
        change labelVal u_sub.1 + len = labelVal (eUW u_sub).1
        rw [hlabel_W u_sub, hlabel_U u_sub.1 u_sub.2]
        have heU_u : (eU u_sub).val = i := by
          change (eU (eU.symm ⟨i, hi_lt⟩)).val = i; rw [eU.apply_symm_apply]
        rw [heU_u]; omega

private lemma s222_is_substar {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hn6 : T.edgeFinset.card = 6)
    (p0 p1 p2 p3 p4 x y : V)
    (h01 : p0 ≠ p1) (h02 : p0 ≠ p2) (h03 : p0 ≠ p3) (h04 : p0 ≠ p4)
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h14 : p1 ≠ p4) (h23 : p2 ≠ p3)
    (h24 : p2 ≠ p4) (h34 : p3 ≠ p4)
    (hx0 : x ≠ p0) (hx1 : x ≠ p1) (hx2 : x ≠ p2) (hx3 : x ≠ p3) (hx4 : x ≠ p4)
    (hy0 : y ≠ p0) (hy1 : y ≠ p1) (hy2 : y ≠ p2) (hy3 : y ≠ p3) (hy4 : y ≠ p4)
    (hxy : x ≠ y)
    (hcov : ∀ v : V, v = p0 ∨ v = p1 ∨ v = p2 ∨ v = p3 ∨ v = p4 ∨ v = x ∨ v = y)
    (ha01 : T.Adj p0 p1) (ha12 : T.Adj p1 p2) (ha23 : T.Adj p2 p3) (ha34 : T.Adj p3 p4)
    (ha2x : T.Adj p2 x) (haxy : T.Adj x y) :
    ∃ c : V, (∀ v : V, T.dist c v ≤ 2) ∧
      (∀ u : V, T.Adj c u → ∀ w₁ w₂ : V, w₁ ≠ c → w₂ ≠ c → T.Adj u w₁ → T.Adj u w₂ → w₁ = w₂) := by
  let E6 : Finset (Sym2 V) := {s(p0, p1), s(p1, p2), s(p2, p3), s(p3, p4), s(p2, x), s(x, y)}
  have hE6_sub : E6 ⊆ T.edgeFinset := by
    intro e he
    simp only [E6, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [mem_edgeFinset]
    · exact ha01
    · exact ha12
    · exact ha23
    · exact ha34
    · exact ha2x
    · exact haxy
  have hsne : ∀ u₁ v₁ u₂ v₂ : V, (u₁ ≠ u₂ ∧ u₁ ≠ v₂) ∨ (v₁ ≠ u₂ ∧ v₁ ≠ v₂) → s(u₁, v₁) ≠ s(u₂, v₂) := by
    intro u₁ v₁ u₂ v₂ h heq
    rw [Sym2.eq_iff] at heq
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  have hE6_card : E6.card = 6 := by
    dsimp only [E6]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]
      exact hsne _ _ _ _ (Or.inl ⟨hx2.symm, hy2.symm⟩)
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hsne _ _ _ _ (Or.inr ⟨h24.symm, hx4.symm⟩), hsne _ _ _ _ (Or.inr ⟨hx4.symm, hy4.symm⟩)⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hsne _ _ _ _ (Or.inl ⟨h23, h24⟩), hsne _ _ _ _ (Or.inr ⟨h23.symm, hx3.symm⟩),
        hsne _ _ _ _ (Or.inr ⟨hx3.symm, hy3.symm⟩)⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hsne _ _ _ _ (Or.inl ⟨h12, h13⟩), hsne _ _ _ _ (Or.inl ⟨h13, h14⟩),
        hsne _ _ _ _ (Or.inl ⟨h12, hx1.symm⟩), hsne _ _ _ _ (Or.inl ⟨hx1.symm, hy1.symm⟩)⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hsne _ _ _ _ (Or.inl ⟨h01, h02⟩), hsne _ _ _ _ (Or.inl ⟨h02, h03⟩),
        hsne _ _ _ _ (Or.inl ⟨h03, h04⟩), hsne _ _ _ _ (Or.inl ⟨h02, hx0.symm⟩),
        hsne _ _ _ _ (Or.inl ⟨hx0.symm, hy0.symm⟩)⟩
  have hE6_eq : E6 = T.edgeFinset := Finset.eq_of_subset_of_card_le hE6_sub (by omega)
  refine ⟨p2, ?_, ?_⟩
  · intro v
    rcases hcov v with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact SimpleGraph.dist_le (Walk.cons ha12.symm (Walk.cons ha01.symm Walk.nil))
    · exact le_trans (SimpleGraph.dist_le (Walk.cons ha12.symm Walk.nil)) (by simp)
    · simp
    · exact le_trans (SimpleGraph.dist_le (Walk.cons ha23 Walk.nil)) (by simp)
    · exact SimpleGraph.dist_le (Walk.cons ha23 (Walk.cons ha34 Walk.nil))
    · exact le_trans (SimpleGraph.dist_le (Walk.cons ha2x Walk.nil)) (by simp)
    · exact SimpleGraph.dist_le (Walk.cons ha2x (Walk.cons haxy Walk.nil))
  · intro u hu w₁ w₂ hw1 hw2 huw1 huw2
    have hedge : ∀ a b : V, T.Adj a b → s(a, b) ∈ E6 := fun a b hab => hE6_eq.symm ▸ mem_edgeFinset.mpr hab
    have hu_mem := hedge p2 u hu
    have h1_mem := hedge u w₁ huw1
    have h2_mem := hedge u w₂ huw2
    simp only [E6, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hu_mem h1_mem h2_mem
    have hcases : u = p1 ∨ u = p3 ∨ u = x := by
      rcases hu_mem with (⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨_, rfl⟩) | (⟨_, rfl⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩) | (⟨_, rfl⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩)
      · exact (h02 h.symm).elim
      · exact (h12 h.symm).elim
      · exact (h12 h.symm).elim
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact (h23 h).elim
      · exact (h23 h).elim
      · exact (h24 h).elim
      · exact Or.inr (Or.inr rfl)
      · exact (hx2 h.symm).elim
      · exact (hx2 h.symm).elim
      · exact (hy2 h.symm).elim
    rcases hcases with hu_eq | hu_eq | hu_eq
    · rw [hu_eq] at huw1 huw2
      have hnb : ∀ w : V, w ≠ p2 → T.Adj p1 w → w = p0 := by
        intro w hw hpw
        have hm := hedge p1 w hpw
        simp only [E6, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hm
        rcases hm with (⟨h, _⟩ | ⟨_, rfl⟩) | (⟨_, rfl⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩)
        · exact (h01 h.symm).elim
        · rfl
        · exact (hw rfl).elim
        · exact (h12 h).elim
        · exact (h12 h).elim
        · exact (h13 h).elim
        · exact (h13 h).elim
        · exact (h14 h).elim
        · exact (h12 h).elim
        · exact (hx1 h.symm).elim
        · exact (hx1 h.symm).elim
        · exact (hy1 h.symm).elim
      exact (hnb w₁ hw1 huw1).trans (hnb w₂ hw2 huw2).symm
    · rw [hu_eq] at huw1 huw2
      have hnb : ∀ w : V, w ≠ p2 → T.Adj p3 w → w = p4 := by
        intro w hw hpw
        have hm := hedge p3 w hpw
        simp only [E6, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hm
        rcases hm with (⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨_, rfl⟩) | (⟨_, rfl⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩)
        · exact (h03 h.symm).elim
        · exact (h13 h.symm).elim
        · exact (h13 h.symm).elim
        · exact (h23 h.symm).elim
        · exact (h23 h.symm).elim
        · exact (hw rfl).elim
        · rfl
        · exact (h34 h).elim
        · exact (h23 h.symm).elim
        · exact (hx3 h.symm).elim
        · exact (hx3 h.symm).elim
        · exact (hy3 h.symm).elim
      exact (hnb w₁ hw1 huw1).trans (hnb w₂ hw2 huw2).symm
    · rw [hu_eq] at huw1 huw2
      have hnb : ∀ w : V, w ≠ p2 → T.Adj x w → w = y := by
        intro w hw hpw
        have hm := hedge x w hpw
        simp only [E6, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hm
        rcases hm with (⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨_, rfl⟩) | (⟨_, rfl⟩ | ⟨h, _⟩)
        · exact (hx0 h).elim
        · exact (hx1 h).elim
        · exact (hx1 h).elim
        · exact (hx2 h).elim
        · exact (hx2 h).elim
        · exact (hx3 h).elim
        · exact (hx3 h).elim
        · exact (hx4 h).elim
        · exact (hx2 h).elim
        · exact (hw rfl).elim
        · rfl
        · exact (hxy h).elim
      exact (hnb w₁ hw1 huw1).trans (hnb w₂ hw2 huw2).symm

private lemma non_caterpillar_non_substar_seven_edges {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree) (n : ℕ) (hn : T.edgeFinset.card = n)
    (hncat : ¬ ∃ (m : ℕ) (p : Fin m → V), Function.Injective p ∧
      (∀ i : Fin m, (h : i.val + 1 < m) → T.Adj (p i) (p ⟨i.val + 1, h⟩)) ∧
      (∀ v : V, (∃ i : Fin m, v = p i) ∨ ∃ i : Fin m, T.Adj v (p i)))
    (hnsub : ¬ ∃ c : V, (∀ v : V, T.dist c v ≤ 2) ∧
      (∀ u : V, T.Adj c u → ∀ w₁ w₂ : V, w₁ ≠ c → w₂ ≠ c → T.Adj u w₁ → T.Adj u w₂ → w₁ = w₂)) :
    7 ≤ n := by
  have : Nonempty V := hT.connected.nonempty
  let lens : Finset ℕ := (Finset.range (Fintype.card V)).filter fun l =>
    ∃ (a b : V) (q : T.Walk a b), q.IsPath ∧ q.length = l
  have hlens_ne : lens.Nonempty := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr Fintype.card_pos, v₀, v₀, Walk.nil, Walk.IsPath.nil, rfl⟩⟩
  let d : ℕ := lens.max' hlens_ne
  have hd_mem : d ∈ lens := Finset.max'_mem lens hlens_ne
  obtain ⟨a, b, p, hp_path, hp_len⟩ := (Finset.mem_filter.mp hd_mem).2
  have hd_max : ∀ (u v : V) (q : T.Walk u v), q.IsPath → q.length ≤ d := by
    intro u v q hq
    have hlt : q.length < Fintype.card V := by
      have h1 : q.support.length ≤ Fintype.card V := List.Nodup.length_le_card hq.support_nodup
      rw [Walk.length_support] at h1; omega
    exact Finset.le_max' lens q.length (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, u, v, q, hq, rfl⟩)
  let m : ℕ := d + 1
  let pts : Fin m → V := fun i => p.getVert i.val
  have hpts_inj : Function.Injective pts := by
    intro i j heq
    have hi : i.val < p.support.length := by rw [Walk.length_support, hp_len]; exact i.isLt
    have hj : j.val < p.support.length := by rw [Walk.length_support, hp_len]; exact j.isLt
    have h1 : p.support[i.val]'hi = p.support[j.val]'hj := by
      rw [← Walk.getVert_eq_support_getElem p (by omega), ← Walk.getVert_eq_support_getElem p (by omega)]; exact heq
    have hfin : (⟨i.val, hi⟩ : Fin p.support.length) = ⟨j.val, hj⟩ :=
      (List.nodup_iff_injective_getElem.mp hp_path.support_nodup) h1
    exact Fin.ext (congrArg (fun z : Fin p.support.length => z.val) hfin)
  have hpts_adj : ∀ i : Fin m, (h : i.val + 1 < m) → T.Adj (pts i) (pts ⟨i.val + 1, h⟩) :=
    fun i hi => p.adj_getVert_succ (by omega)
  have hex_w : ∃ w : V, (∀ i : Fin m, w ≠ pts i) ∧ (∀ i : Fin m, ¬ T.Adj w (pts i)) := by
    by_contra h; push Not at h; apply hncat
    refine ⟨m, pts, hpts_inj, hpts_adj, fun v => ?_⟩
    by_cases hv : ∃ i : Fin m, v = pts i
    · exact Or.inl hv
    · push Not at hv; exact Or.inr (h v hv)
  obtain ⟨w, hw_not_pts, hw_not_adj⟩ := hex_w
  obtain ⟨q, hq_path⟩ := (hT.existsUnique_path w a).exists
  have hex_k : ∃ k : ℕ, k ≤ q.length ∧ ∃ i : Fin m, q.getVert k = pts i := by
    refine ⟨q.length, le_rfl, ⟨0, by omega⟩, ?_⟩
    rw [Walk.getVert_length]; change a = p.getVert 0; rw [Walk.getVert_zero]
  let k := Nat.find hex_k
  have hk_spec := Nat.find_spec hex_k
  have hk_le : k ≤ q.length := hk_spec.1
  obtain ⟨i, hi_eq⟩ := hk_spec.2
  have hk2 : 2 ≤ k := by
    change q.getVert k = pts i at hi_eq
    by_contra hlt; have hk_cases : k = 0 ∨ k = 1 := by omega
    rcases hk_cases with hk0 | hk1
    · rw [hk0, Walk.getVert_zero] at hi_eq; exact hw_not_pts i hi_eq
    · have hadj : T.Adj (q.getVert 0) (q.getVert 1) := q.adj_getVert_succ (by omega)
      rw [Walk.getVert_zero, ← hk1, hi_eq] at hadj; exact hw_not_adj i hadj
  let x : V := q.getVert (k - 1)
  let y : V := q.getVert (k - 2)
  have hx_not : ∀ j : Fin m, x ≠ pts j := fun j hj => Nat.find_min hex_k (by omega : k - 1 < k) ⟨by omega, j, hj⟩
  have hy_not : ∀ j : Fin m, y ≠ pts j := fun j hj => Nat.find_min hex_k (by omega : k - 2 < k) ⟨by omega, j, hj⟩
  have hxy_ne : x ≠ y := by
    intro heq
    have h1 : k - 1 < q.support.length := by rw [Walk.length_support]; omega
    have h2 : k - 2 < q.support.length := by rw [Walk.length_support]; omega
    have hs : q.support[k - 1]'h1 = q.support[k - 2]'h2 := by
      rw [← Walk.getVert_eq_support_getElem q (by omega), ← Walk.getVert_eq_support_getElem q (by omega)]; exact heq
    have hfin : (⟨k - 1, h1⟩ : Fin q.support.length) = ⟨k - 2, h2⟩ :=
      (List.nodup_iff_injective_getElem.mp hq_path.support_nodup) hs
    have := congrArg Fin.val hfin; dsimp at this; omega
  have hadj_yx : T.Adj y x := by
    have := q.adj_getVert_succ (show k - 2 < q.length by omega)
    rw [show k - 2 + 1 = k - 1 by omega] at this; exact this
  have hadj_xi : T.Adj x (pts i) := by
    have := q.adj_getVert_succ (show k - 1 < q.length by omega)
    rw [show k - 1 + 1 = k by omega, hi_eq] at this; exact this
  have hi_ge2 : 2 ≤ i.val := by
    let r := p.dropUntil (p.getVert i.val) (Walk.getVert_mem_support p i.val)
    have hr_path : r.IsPath := hp_path.dropUntil _
    have hr_sup : ∀ v ∈ r.support, ∃ t : Fin m, v = pts t := by
      intro v hv
      have hvp : v ∈ p.support := Walk.support_dropUntil_subset_support p _ hv
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hvp
      rw [Walk.length_support, hp_len] at hidx
      refine ⟨⟨idx, hidx⟩, ?_⟩
      change v = p.getVert idx; rw [Walk.getVert_eq_support_getElem p (by omega)]; exact hget.symm
    have htake_len : (p.takeUntil (p.getVert i.val) (Walk.getVert_mem_support p i.val)).length = i.val := by
      have hspec := Walk.take_spec p (Walk.getVert_mem_support p i.val)
      let l := (p.takeUntil (p.getVert i.val) (Walk.getVert_mem_support p i.val)).length
      have hl_le : l ≤ d := by
        have := congrArg Walk.length hspec; rw [Walk.length_append, hp_len] at this; omega
      have heq_v : p.getVert l = p.getVert i.val := by
        conv_lhs => rw [← hspec]
        rw [Walk.getVert_append, if_neg (lt_irrefl _), Nat.sub_self, Walk.getVert_zero]
      exact congrArg Fin.val (hpts_inj (show pts ⟨l, by omega⟩ = pts i from heq_v))
    have hr_len : r.length = d - i.val := by
      have hspec := congrArg Walk.length (Walk.take_spec p (Walk.getVert_mem_support p i.val))
      rw [Walk.length_append, htake_len, hp_len] at hspec; dsimp only [r]; omega
    have hx_not_r : x ∉ r.support := fun hm => by obtain ⟨t, ht⟩ := hr_sup x hm; exact hx_not t ht
    have hy_not_r : y ∉ r.support := fun hm => by obtain ⟨t, ht⟩ := hr_sup y hm; exact hy_not t ht
    let r1 : T.Walk x b := Walk.cons hadj_xi r
    have hr1_path : r1.IsPath := Walk.IsPath.cons hr_path hx_not_r
    have hy_not_r1 : y ∉ r1.support := by
      rw [Walk.support_cons, List.mem_cons]; rintro (hyx | hm); exact hxy_ne hyx.symm; exact hy_not_r hm
    let r2 : T.Walk y b := Walk.cons hadj_yx r1
    have hlen_le := hd_max y b r2 (Walk.IsPath.cons hr1_path hy_not_r1)
    simp only [r2, r1, Walk.length_cons, hr_len] at hlen_le; omega
  have hi_le_d2 : i.val + 2 ≤ d := by
    let pre := (p.takeUntil (pts i) (Walk.getVert_mem_support p i.val)).reverse
    have hpre_path : pre.IsPath := (hp_path.takeUntil _).reverse
    have hpre_sup : ∀ v ∈ pre.support, ∃ t : Fin m, v = pts t := by
      intro v hv
      rw [Walk.support_reverse, List.mem_reverse] at hv
      have hvp : v ∈ p.support := Walk.support_takeUntil_subset_support p _ hv
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hvp
      rw [Walk.length_support, hp_len] at hidx
      refine ⟨⟨idx, hidx⟩, ?_⟩
      change v = p.getVert idx; rw [Walk.getVert_eq_support_getElem p (by omega)]; exact hget.symm
    have hpre_len : pre.length = i.val := by
      rw [Walk.length_reverse]
      have hspec := Walk.take_spec p (Walk.getVert_mem_support p i.val)
      let l := (p.takeUntil (pts i) (Walk.getVert_mem_support p i.val)).length
      have hl_le : l ≤ d := by
        have := congrArg Walk.length hspec; rw [Walk.length_append, hp_len] at this; dsimp only [l, pts]; omega
      have heq_v : p.getVert l = pts i := by
        conv_lhs => rw [← hspec]
        rw [Walk.getVert_append, if_neg (lt_irrefl _), Nat.sub_self, Walk.getVert_zero]
      exact congrArg Fin.val (hpts_inj (show pts ⟨l, by omega⟩ = pts i from heq_v))
    have hx_not_pre : x ∉ pre.support := fun hm => by obtain ⟨t, ht⟩ := hpre_sup x hm; exact hx_not t ht
    have hy_not_pre : y ∉ pre.support := fun hm => by obtain ⟨t, ht⟩ := hpre_sup y hm; exact hy_not t ht
    let r1 : T.Walk x a := Walk.cons hadj_xi pre
    have hr1_path : r1.IsPath := Walk.IsPath.cons hpre_path hx_not_pre
    have hy_not_r1 : y ∉ r1.support := by
      rw [Walk.support_cons, List.mem_cons]; rintro (hyx | hm); exact hxy_ne hyx.symm; exact hy_not_pre hm
    let r2 : T.Walk y a := Walk.cons hadj_yx r1
    have hlen_le := hd_max y a r2 (Walk.IsPath.cons hr1_path hy_not_r1)
    simp only [r2, r1, Walk.length_cons, hpre_len] at hlen_le; omega
  let Pset : Finset V := Finset.univ.image pts
  have hPcard : Pset.card = m := by
    rw [Finset.card_image_of_injective _ hpts_inj, Finset.card_univ, Fintype.card_fin]
  have hx_not_P : x ∉ Pset := fun hm => by obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hm; exact hx_not t ht.symm
  have hy_not_P : y ∉ Pset := fun hm => by obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hm; exact hy_not t ht.symm
  let S7 : Finset V := insert y (insert x Pset)
  have hS7_card : S7.card = m + 2 := by
    dsimp only [S7]
    rw [Finset.card_insert_of_notMem (by simp [hxy_ne.symm, hy_not_P]),
      Finset.card_insert_of_notMem hx_not_P, hPcard]
  have hcard_V : Fintype.card V = n + 1 := by have h1 := hT.card_edgeFinset; omega
  have hS7_le : S7.card ≤ Fintype.card V := Finset.card_le_univ S7
  -- If n = 6, then |V| = 7, m = 5, d = 4, i = 2, S7 = univ, and T = S(2,2,2), contradicting hnsub!
  by_contra hlt7
  have hn6 : n = 6 := by omega
  have hm5 : m = 5 := by omega
  have hi2 : i.val = 2 := by omega
  have hS7_univ : S7 = Finset.univ := Finset.eq_univ_of_card S7 (by omega)
  let p0 : V := pts ⟨0, by omega⟩
  let p1 : V := pts ⟨1, by omega⟩
  let p2 : V := pts ⟨2, by omega⟩
  let p3 : V := pts ⟨3, by omega⟩
  let p4 : V := pts ⟨4, by omega⟩
  have hp2_eq : pts i = p2 := by dsimp only [p2]; congr 1; exact Fin.ext hi2
  have ha01 : T.Adj p0 p1 := hpts_adj ⟨0, by omega⟩ (by dsimp; omega)
  have ha12 : T.Adj p1 p2 := hpts_adj ⟨1, by omega⟩ (by dsimp; omega)
  have ha23 : T.Adj p2 p3 := hpts_adj ⟨2, by omega⟩ (by dsimp; omega)
  have ha34 : T.Adj p3 p4 := hpts_adj ⟨3, by omega⟩ (by dsimp; omega)
  have ha2x : T.Adj p2 x := (hp2_eq ▸ hadj_xi).symm
  have haxy : T.Adj x y := hadj_yx.symm
  have hne_pts : ∀ (a b : ℕ) (ha : a < m) (hb : b < m), a ≠ b → pts ⟨a, ha⟩ ≠ pts ⟨b, hb⟩ :=
    fun a b ha hb hab h => hab (congrArg Fin.val (hpts_inj h))
  have hcov : ∀ v : V, v = p0 ∨ v = p1 ∨ v = p2 ∨ v = p3 ∨ v = p4 ∨ v = x ∨ v = y := by
    intro v
    have hv : v ∈ S7 := hS7_univ ▸ Finset.mem_univ v
    simp only [S7, Pset, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hv
    rcases hv with rfl | rfl | ⟨t, rfl⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · have ht : t.val = 0 ∨ t.val = 1 ∨ t.val = 2 ∨ t.val = 3 ∨ t.val = 4 := by omega
      rcases ht with h0 | h1 | h2 | h3 | h4
      · exact Or.inl (by dsimp only [p0]; congr 1; exact Fin.ext h0)
      · exact Or.inr (Or.inl (by dsimp only [p1]; congr 1; exact Fin.ext h1))
      · exact Or.inr (Or.inr (Or.inl (by dsimp only [p2]; congr 1; exact Fin.ext h2)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by dsimp only [p3]; congr 1; exact Fin.ext h3))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by dsimp only [p4]; congr 1; exact Fin.ext h4)))))
  exact hnsub (s222_is_substar T (hn.trans hn6) p0 p1 p2 p3 p4 x y
    (hne_pts 0 1 (by omega) (by omega) (by omega)) (hne_pts 0 2 (by omega) (by omega) (by omega))
    (hne_pts 0 3 (by omega) (by omega) (by omega)) (hne_pts 0 4 (by omega) (by omega) (by omega))
    (hne_pts 1 2 (by omega) (by omega) (by omega)) (hne_pts 1 3 (by omega) (by omega) (by omega))
    (hne_pts 1 4 (by omega) (by omega) (by omega)) (hne_pts 2 3 (by omega) (by omega) (by omega))
    (hne_pts 2 4 (by omega) (by omega) (by omega)) (hne_pts 3 4 (by omega) (by omega) (by omega))
    (hx_not _) (hx_not _) (hx_not _) (hx_not _) (hx_not _)
    (hy_not _) (hy_not _) (hy_not _) (hy_not _) (hy_not _)
    hxy_ne hcov ha01 ha12 ha23 ha34 ha2x haxy)

def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
    T.IsTree →
    7 ≤ T.edgeFinset.card →
    (¬ ∃ (k : ℕ) (p : Fin k → V), Function.Injective p ∧
      (∀ i : Fin k, (h : i.val + 1 < k) → T.Adj (p i) (p ⟨i.val + 1, h⟩)) ∧
      (∀ v : V, (∃ i : Fin k, v = p i) ∨ ∃ i : Fin k, T.Adj v (p i))) →
    (¬ ∃ c : V, (∀ v : V, T.dist c v ≤ 2) ∧
      (∀ u : V, T.Adj c u → ∀ w₁ w₂ : V, w₁ ≠ c → w₂ ≠ c → T.Adj u w₁ → T.Adj u w₂ → w₁ = w₂)) →
    (∃ c : V, ∀ v : V, T.dist c v ≤ 2) →
    let m := T.edgeFinset.card
    let width (f : V → ℕ) : Sym2 V → ℕ :=
      Sym2.lift ⟨fun u v => Nat.dist (f u) (f v), fun u v => Nat.dist_comm (f u) (f v)⟩
    ∀ a ∈ Finset.Icc 1 m, ∀ b ∈ Finset.Icc 1 m, a ≠ b → a < m → b < m →
      (∀ j c : ℕ, c=1 ∨ c=2 ∨ c=3 ∨ c=6 ∨ c=m/6^j → (6^j*c ∣ a ↔ 6^j*c ∣ b)) →
      (∃ f : V → ℕ, Function.Injective f ∧ (∀ x, f x ≤ m) ∧
        T.edgeFinset.val.map (width f) + {b} = (Finset.Icc 1 m).val + {a}) →
      ∃ g : V → ℕ, Function.Injective g ∧ (∀ x, g x ≤ m) ∧
        ∀ d ∈ Finset.Icc 1 m, ∃ x y, T.Adj x y ∧ Nat.dist (g x) (g y) = d

def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
    T.IsTree →
    7 ≤ T.edgeFinset.card →
    (¬ ∃ (k : ℕ) (p : Fin k → V), Function.Injective p ∧
      (∀ i : Fin k, (h : i.val + 1 < k) → T.Adj (p i) (p ⟨i.val + 1, h⟩)) ∧
      (∀ v : V, (∃ i : Fin k, v = p i) ∨ ∃ i : Fin k, T.Adj v (p i))) →
    (¬ ∃ c : V, ∀ v : V, T.dist c v ≤ 2) →
    let m := T.edgeFinset.card
    let width (f : V → ℕ) : Sym2 V → ℕ :=
      Sym2.lift ⟨fun u v => Nat.dist (f u) (f v), fun u v => Nat.dist_comm (f u) (f v)⟩
    ∀ a ∈ Finset.Icc 1 m, ∀ b ∈ Finset.Icc 1 m, a ≠ b → a < m → b < m →
      (∀ j c : ℕ, c=1 ∨ c=2 ∨ c=3 ∨ c=6 ∨ c=m/6^j → (6^j*c ∣ a ↔ 6^j*c ∣ b)) →
      (∃ f : V → ℕ, Function.Injective f ∧ (∀ x, f x ≤ m) ∧
        T.edgeFinset.val.map (width f) + {b} = (Finset.Icc 1 m).val + {a}) →
      ∃ g : V → ℕ, Function.Injective g ∧ (∀ x, g x ≤ m) ∧
        ∀ d ∈ Finset.Icc 1 m, ∃ x y, T.Adj x y ∧ Nat.dist (g x) (g y) = d

theorem main : H1 → H2 → OMA.R_GracefulLabeling_graceful_tree_conjecture_R2.H3 := by
  intro h1 h2 V _ _ T _ hT m width a ha b hb hab hdiv hf
  by_cases hcat : ∃ (k : ℕ) (p : Fin k → V), Function.Injective p ∧
      (∀ i : Fin k, (h : i.val + 1 < k) → T.Adj (p i) (p ⟨i.val + 1, h⟩)) ∧
      (∀ v : V, (∃ i : Fin k, v = p i) ∨ ∃ i : Fin k, T.Adj v (p i))
  · obtain ⟨k, p, hp_inj, hp_adj, hcov⟩ := hcat
    obtain ⟨g, hg⟩ := caterpillar_graceful T hT T.edgeFinset.card rfl k p hp_inj hp_adj hcov
    exact graceful_to_target T T.edgeFinset.card g hg
  · by_cases hsub : ∃ c : V, (∀ v : V, T.dist c v ≤ 2) ∧
        (∀ u : V, T.Adj c u → ∀ w₁ w₂ : V, w₁ ≠ c → w₂ ≠ c → T.Adj u w₁ → T.Adj u w₂ → w₁ = w₂)
    · obtain ⟨c, hrad, hdeg2⟩ := hsub
      obtain ⟨g, hg⟩ := subdivided_star_graceful T hT T.edgeFinset.card rfl c hrad hdeg2
      exact graceful_to_target T T.edgeFinset.card g hg
    · have hm7 : 7 ≤ T.edgeFinset.card :=
        non_caterpillar_non_substar_seven_edges T hT T.edgeFinset.card rfl hcat hsub
      have hdiv_m : m ∣ a ↔ m ∣ b := by
        have h0 := hdiv 0 m (Or.inr (Or.inr (Or.inr (Or.inr (by simp)))))
        simpa using h0
      have ha_icc := Finset.mem_Icc.mp ha
      have hb_icc := Finset.mem_Icc.mp hb
      have ha_lt : a < m := by
        by_contra hge
        have ham : a = m := by omega
        have hmb : m ∣ b := hdiv_m.mp (ham ▸ dvd_refl m)
        have hle := Nat.le_of_dvd (by omega) hmb
        exact hab (by omega)
      have hb_lt : b < m := by
        by_contra hge
        have hbm : b = m := by omega
        have hma : m ∣ a := hdiv_m.mpr (hbm ▸ dvd_refl m)
        have hle := Nat.le_of_dvd (by omega) hma
        exact hab (by omega)
      by_cases hrad : ∃ c : V, ∀ v : V, T.dist c v ≤ 2
      · exact h1 T hT hm7 hcat hsub hrad a ha b hb hab ha_lt hb_lt hdiv hf
      · exact h2 T hT hm7 hcat hrad a ha b hb hab ha_lt hb_lt hdiv hf

end OMA.R_GracefulLabeling_graceful_tree_conjecture_R2_H3_R1
