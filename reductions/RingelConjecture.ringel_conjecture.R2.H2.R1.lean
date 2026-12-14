import OMAReductions.R_RingelConjecture_ringel_conjecture_R2

-- Reduction RingelConjecture.ringel_conjecture.R2.H2.R1 of step RingelConjecture.ringel_conjecture.R2.H2
-- Credit: @danwahl

/-!
# Caterpillar Elimination and Lower-Order Bound for Ringel's Conjecture `R2.H2`

Eliminates all caterpillars (and in particular all paths, double stars, and all trees with at most
5 edges) directly from `RingelConjecture.ringel_conjecture.R2.H2`:
1. **Rosa's cyclic-shift theorem** (`graceful_implies_ringel`): any tree `T` with `n` edges
   admitting a graceful labeling `g : V ↪ Fin (n + 1)` (whose edges realize every difference
   `1, ..., n`) yields a cyclic Ringel decomposition of `K_{2n+1}` via `f i v = i + g v` in
   `ZMod (2n + 1)`.
2. **Rosa's caterpillar theorem** (`caterpillar_graceful`): every caterpillar admits an explicit
   graceful labeling via the bipartite staircase numbering along its spine.
3. **Longest-path lower bound** (`non_caterpillar_six_edges`): every non-caterpillar tree has a
   branch of length at least 2 off a longest path, forcing at least 7 vertices and hence `6 ≤ n`.

Splits the remaining non-caterpillar trees (`6 ≤ n`) into:
- `H1`: trees of radius at most 2 (`∃ c : V, ∀ v : V, T.dist c v ≤ 2`, such as subdivided stars
  and spiders of leg length at most 2);
- `H2`: trees of radius at least 3 (`¬ ∃ c : V, ∀ v : V, T.dist c v ≤ 2`).
-/

namespace OMA.R_RingelConjecture_ringel_conjecture_R2_H2_R1

open SimpleGraph Finset
open scoped Classical

private lemma graceful_implies_ringel {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (n : ℕ) (hn : T.edgeSet.ncard = n)
    (g : V ↪ Fin (n + 1))
    (hgrace : ∀ d : Fin n, ∃ u v : V, T.Adj u v ∧ (g u).val + (d.val + 1) = (g v).val) :
    ∃ f : Fin (2 * n + 1) → (V ↪ Fin (2 * n + 1)),
      Pairwise (fun i j => Disjoint (T.map (f i)).edgeSet (T.map (f j)).edgeSet) ∧
      ⨆ i, T.map (f i) = (⊤ : SimpleGraph (Fin (2 * n + 1))) := by
  let E : Fin (2 * n + 1) ≃ ZMod (2 * n + 1) := ZMod.finEquiv (2 * n + 1)
  let gv : V → ZMod (2 * n + 1) := fun v => ((g v).val : ZMod (2 * n + 1))
  have hgv_inj : Function.Injective gv := by
    intro u v heq
    have hu : (gv u).val = (g u).val := ZMod.val_natCast_of_lt (by have := (g u).isLt; omega)
    have hv : (gv v).val = (g v).val := ZMod.val_natCast_of_lt (by have := (g v).isLt; omega)
    exact g.injective (Fin.ext (by rw [← hu, ← hv, heq]))
  let elen : Sym2 V → ℕ := Sym2.lift ⟨fun u v => if (g u).val ≤ (g v).val then (g v).val - (g u).val else (g u).val - (g v).val,
    fun u v => by
      dsimp only
      by_cases h1 : (g u).val ≤ (g v).val <;> by_cases h2 : (g v).val ≤ (g u).val
      · have : (g u).val = (g v).val := le_antisymm h1 h2
        simp [h1, h2, this]
      · simp [h1, h2]
      · simp [h1, h2]
      · omega⟩
  have helen_mk : ∀ u v : V, elen s(u, v) = if (g u).val ≤ (g v).val then (g v).val - (g u).val else (g u).val - (g v).val :=
    fun _ _ => rfl
  have hcard_ef : T.edgeFinset.card = n := by
    rw [← Set.ncard_coe_finset, coe_edgeFinset]
    exact hn
  have himg_sub : (Finset.univ : Finset (Fin n)).image (fun d => d.val + 1) ⊆ T.edgeFinset.image elen := by
    intro x hx
    rw [Finset.mem_image] at hx ⊢
    obtain ⟨d, _, rfl⟩ := hx
    obtain ⟨u, v, huv, hdiff⟩ := hgrace d
    refine ⟨s(u, v), mem_edgeFinset.mpr huv, ?_⟩
    rw [helen_mk, if_pos (by omega)]
    omega
  have himg_card : (T.edgeFinset.image elen).card = T.edgeFinset.card := by
    have h1 : (T.edgeFinset.image elen).card ≤ T.edgeFinset.card := Finset.card_image_le
    have h2 : n ≤ (T.edgeFinset.image elen).card := by
      have hc : ((Finset.univ : Finset (Fin n)).image (fun d => d.val + 1)).card = n := by
        rw [Finset.card_image_of_injective _ (fun a b h => Fin.ext (by omega)), Finset.card_univ, Fintype.card_fin]
      rw [← hc]
      exact Finset.card_le_card himg_sub
    omega
  have helen_inj : Set.InjOn elen (T.edgeFinset : Set (Sym2 V)) :=
    Finset.injOn_of_card_image_eq himg_card
  let f : Fin (2 * n + 1) → (V ↪ Fin (2 * n + 1)) := fun i =>
    ⟨fun v => E.symm (gv v + E i), fun u v heq => hgv_inj (add_right_cancel (E.symm.injective heq))⟩
  have hEf : ∀ i v, E (f i v) = gv v + E i := fun i v => E.apply_symm_apply _
  refine ⟨f, ?_, ?_⟩
  · intro i j hij
    rw [Set.disjoint_left]
    intro e he1 he2
    induction e using Sym2.ind with
    | _ x y =>
      change (T.map (f i)).Adj x y at he1
      change (T.map (f j)).Adj x y at he2
      rw [map_adj] at he1 he2
      rcases he1 with ⟨u₁, v₁, he1_mem, hx1, hy1⟩
      rcases he2 with ⟨u₂, v₂, he2_mem, hx2, hy2⟩
      have hs : s(f i u₁, f i v₁) = s(f j u₂, f j v₂) := by
        rw [hx1, hy1, hx2, hy2]
      have hlt_ord : ∀ a b : V, T.Adj a b → (g a).val ≠ (g b).val := fun a b hab h =>
        T.ne_of_adj hab (g.injective (Fin.ext h))
      have hori : ∀ a b : V, T.Adj a b → ∃ a' b' : V, s(a, b) = s(a', b') ∧ T.Adj a' b' ∧ (g a').val < (g b').val := by
        intro a b hab
        rcases lt_or_gt_of_ne (hlt_ord a b hab) with hlt | hgt
        · exact ⟨a, b, rfl, hab, hlt⟩
        · exact ⟨b, a, Sym2.eq_swap, hab.symm, hgt⟩
      obtain ⟨a₁, b₁, hs1, hadj1, hlt1⟩ := hori u₁ v₁ he1_mem
      obtain ⟨a₂, b₂, hs2, hadj2, hlt2⟩ := hori u₂ v₂ he2_mem
      have hs' : s(f i a₁, f i b₁) = s(f j a₂, f j b₂) := by
        have h1 : s(f i u₁, f i v₁) = s(f i a₁, f i b₁) := by
          simpa only [Sym2.map_pair_eq] using congrArg (Sym2.map (f i)) hs1
        have h2 : s(f j u₂, f j v₂) = s(f j a₂, f j b₂) := by
          simpa only [Sym2.map_pair_eq] using congrArg (Sym2.map (f j)) hs2
        exact h1.symm.trans (hs.trans h2)
      let d₁ : ℕ := (g b₁).val - (g a₁).val
      let d₂ : ℕ := (g b₂).val - (g a₂).val
      have hd1_pos : 1 ≤ d₁ := by omega
      have hd1_le : d₁ ≤ n := by have := (g b₁).isLt; omega
      have hd2_pos : 1 ≤ d₂ := by omega
      have hd2_le : d₂ ≤ n := by have := (g b₂).isLt; omega
      have hdiff1 : gv b₁ - gv a₁ = (d₁ : ZMod (2 * n + 1)) := by
        dsimp only [gv, d₁]
        rw [← Nat.cast_sub (le_of_lt hlt1)]
      have hdiff2 : gv b₂ - gv a₂ = (d₂ : ZMod (2 * n + 1)) := by
        dsimp only [gv, d₂]
        rw [← Nat.cast_sub (le_of_lt hlt2)]
      rw [Sym2.eq_iff] at hs'
      rcases hs' with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have hEa : gv a₁ + E i = gv a₂ + E j := by simpa only [hEf] using congrArg E ha
        have hEb : gv b₁ + E i = gv b₂ + E j := by simpa only [hEf] using congrArg E hb
        have hdeq : (d₁ : ZMod (2 * n + 1)) = (d₂ : ZMod (2 * n + 1)) := by
          rw [← hdiff1, ← hdiff2]
          calc gv b₁ - gv a₁ = (gv b₁ + E i) - (gv a₁ + E i) := by abel
            _ = (gv b₂ + E j) - (gv a₂ + E j) := by rw [hEa, hEb]
            _ = gv b₂ - gv a₂ := by abel
        have hd_nat : d₁ = d₂ := by
          have hv1 : ((d₁ : ZMod (2 * n + 1))).val = d₁ := ZMod.val_natCast_of_lt (by omega)
          have hv2 : ((d₂ : ZMod (2 * n + 1))).val = d₂ := ZMod.val_natCast_of_lt (by omega)
          rw [← hv1, ← hv2, hdeq]
        have hel_eq : elen s(a₁, b₁) = elen s(a₂, b₂) := by
          rw [helen_mk, helen_mk, if_pos (le_of_lt hlt1), if_pos (le_of_lt hlt2)]
          exact hd_nat
        have hedge_eq : s(a₁, b₁) = s(a₂, b₂) :=
          helen_inj (Finset.mem_coe.mpr (mem_edgeFinset.mpr hadj1))
            (Finset.mem_coe.mpr (mem_edgeFinset.mpr hadj2)) hel_eq
        rw [Sym2.eq_iff] at hedge_eq
        rcases hedge_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hij (E.injective (add_left_cancel hEa))
        · omega
      · have hEa : gv a₁ + E i = gv b₂ + E j := by simpa only [hEf] using congrArg E ha
        have hEb : gv b₁ + E i = gv a₂ + E j := by simpa only [hEf] using congrArg E hb
        have hsum0 : ((d₁ + d₂ : ℕ) : ZMod (2 * n + 1)) = 0 := by
          rw [Nat.cast_add, ← hdiff1, ← hdiff2]
          calc gv b₁ - gv a₁ + (gv b₂ - gv a₂)
              = (gv b₁ + E i) - (gv a₁ + E i) + ((gv b₂ + E j) - (gv a₂ + E j)) := by abel
            _ = (gv a₂ + E j) - (gv b₂ + E j) + ((gv b₂ + E j) - (gv a₂ + E j)) := by rw [hEa, hEb]
            _ = 0 := by abel
        have hval := congrArg ZMod.val hsum0
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hval
        omega
  · ext x y
    simp only [iSup_adj, map_adj, top_adj]
    constructor
    · rintro ⟨i, u, v, huv, rfl, rfl⟩
      exact fun heq => T.ne_of_adj huv ((f i).injective heq)
    · intro hxy
      let d : ZMod (2 * n + 1) := E y - E x
      have hd_ne : d ≠ 0 := fun h => hxy (E.injective (sub_eq_zero.mp h).symm)
      have hd_pos : 0 < d.val := by
        by_contra h
        exact hd_ne ((ZMod.val_eq_zero d).mp (by omega))
      have hd_lt : d.val < 2 * n + 1 := d.val_lt
      by_cases hle : d.val ≤ n
      · obtain ⟨u, v, huv, hdiff⟩ := hgrace ⟨d.val - 1, by omega⟩
        dsimp only at hdiff
        let i : Fin (2 * n + 1) := E.symm (E x - gv u)
        refine ⟨i, u, v, huv, ?_, ?_⟩
        · apply E.injective
          rw [hEf, E.apply_symm_apply]
          abel
        · apply E.injective
          rw [hEf, E.apply_symm_apply]
          have hgv_diff : gv v - gv u = d := by
            dsimp only [gv]
            rw [← Nat.cast_sub (by omega)]
            have : (g v).val - (g u).val = d.val := by omega
            rw [this, ZMod.natCast_zmod_val]
          calc gv v + (E x - gv u) = (gv v - gv u) + E x := by abel
            _ = (E y - E x) + E x := by rw [hgv_diff]
            _ = E y := by abel
      · let d' : ℕ := 2 * n + 1 - d.val
        have hd'_pos : 1 ≤ d' := by omega
        have hd'_le : d' ≤ n := by omega
        obtain ⟨u, v, huv, hdiff⟩ := hgrace ⟨d' - 1, by omega⟩
        dsimp only at hdiff
        let i : Fin (2 * n + 1) := E.symm (E y - gv u)
        refine ⟨i, v, u, huv.symm, ?_, ?_⟩
        · apply E.injective
          rw [hEf, E.apply_symm_apply]
          have hgv_diff : gv v - gv u = -d := by
            dsimp only [gv]
            rw [← Nat.cast_sub (by omega)]
            have h1 : (g v).val - (g u).val = d' := by omega
            rw [h1]
            have hsum : ((d' + d.val : ℕ) : ZMod (2 * n + 1)) = 0 := by
              rw [show d' + d.val = 2 * n + 1 by omega]
              exact ZMod.natCast_self (2 * n + 1)
            rw [Nat.cast_add, ZMod.natCast_zmod_val] at hsum
            exact eq_neg_of_add_eq_zero_left hsum
          calc gv v + (E y - gv u) = (gv v - gv u) + E y := by abel
            _ = -(E y - E x) + E y := by rw [hgv_diff]
            _ = E x := by abel
        · apply E.injective
          rw [hEf, E.apply_symm_apply]
          abel

private lemma caterpillar_graceful {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree) (n : ℕ) (hn : T.edgeSet.ncard = n)
    (m : ℕ) (p : Fin m → V) (hp_inj : Function.Injective p)
    (hp_adj : ∀ i : Fin m, (h : i.val + 1 < m) → T.Adj (p i) (p ⟨i.val + 1, h⟩))
    (hcat : ∀ v : V, (∃ i : Fin m, v = p i) ∨ ∃ i : Fin m, T.Adj v (p i)) :
    ∃ g : V ↪ Fin (n + 1),
      ∀ d : Fin n, ∃ u v : V, T.Adj u v ∧ (g u).val + (d.val + 1) = (g v).val := by
  -- Spine vertices and leaf buckets
  let Spine : Finset V := Finset.univ.image p
  let L : Fin m → Finset V := fun i => Finset.univ.filter fun v => v ∉ Spine ∧ T.Adj v (p i)
  -- Acyclicity: any off-spine vertex is adjacent to at most one spine vertex
  have hL_disj : ∀ i j : Fin m, i ≠ j → Disjoint (L i) (L j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro v hvi hvj
    have hv_notS : v ∉ Spine := (Finset.mem_filter.mp hvi).2.1
    have hadj_i : T.Adj v (p i) := (Finset.mem_filter.mp hvi).2.2
    have hadj_j : T.Adj v (p j) := (Finset.mem_filter.mp hvj).2.2
    -- Build a path along the spine between p i and p j, avoiding v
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
        have hadj_last : T.Adj (p ⟨a + k, by omega⟩) (p ⟨a + (k + 1), hb⟩) := by
          have := hp_adj ⟨a + k, by omega⟩ (by omega)
          exact this
        let q' : T.Walk (p ⟨a, ha⟩) (p ⟨a + (k + 1), hb⟩) := q.append (Walk.cons hadj_last Walk.nil)
        have hnotmem : p ⟨a + (k + 1), hb⟩ ∉ q.support := by
          -- Every vertex in q.support is p ⟨t, _⟩ with t ≤ a + k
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
                dsimp at this
                omega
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
          dsimp at this
          omega
        refine ⟨q.concat hadj_last, hq_path.concat hnotmem hadj_last, fun x hx => ?_⟩
        rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hq_sp x hx
        · exact Finset.mem_image.mpr ⟨⟨a + (k + 1), hb⟩, Finset.mem_univ _, rfl⟩
    -- Build two distinct paths between p i and p j: spine path vs p i - v - p j
    have htwo : ∀ (a b : Fin m), a.val < b.val → T.Adj v (p a) → T.Adj v (p b) → False := by
      intro a b hab ha hb
      obtain ⟨q, hq_path, hq_sp⟩ := hsp_path a.val b.val a.isLt b.isLt (le_of_lt hab)
      have hv_ne_a : v ≠ p a := fun h => hv_notS (h ▸ Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)
      have hv_ne_b : v ≠ p b := fun h => hv_notS (h ▸ Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩)
      have hpa_ne_pb : p a ≠ p b := fun h => (ne_of_lt hab) (congrArg Fin.val (hp_inj h))
      let q2 : T.Walk (p a) (p b) := Walk.cons ha.symm (Walk.cons hb Walk.nil)
      have hq2_path : q2.IsPath := by
        rw [Walk.isPath_def]
        simp [q2, hv_ne_a.symm, hv_ne_b, hpa_ne_pb]
      have heq : q = q2 := hT.existsUnique_path (p a) (p b) |>.unique hq_path hq2_path
      have hv_mem : v ∈ q.support := by rw [heq]; simp [q2]
      exact hv_notS (hq_sp v hv_mem)
    rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with hlt | hgt
    · exact htwo i j hlt hadj_i hadj_j
    · exact htwo j i hgt hadj_j hadj_i
  -- Every vertex is either on the spine or in a unique L i
  have hV_part : ∀ v : V, (∃ i : Fin m, v = p i) ∨ ∃ i : Fin m, v ∈ L i := by
    intro v
    by_cases hv : v ∈ Spine
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hv
      exact Or.inl ⟨i, hi.symm⟩
    · rcases hcat v with ⟨i, rfl⟩ | ⟨i, hadj⟩
      · exact (hv (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)).elim
      · exact Or.inr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, hadj⟩⟩
  -- Vertex count identity: ∑ i, (1 + (L i).card) = n + 1
  have hcard_V : Fintype.card V = n + 1 := by
    have h1 := hT.card_edgeFinset
    rw [← Set.ncard_coe_finset, coe_edgeFinset, hn] at h1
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
  -- Prefix sums for sides A and B
  let cntA : ℕ → ℕ := fun k =>
    ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < k), if Even i.val then 1 else (L i).card
  let cntB : ℕ → ℕ := fun k =>
    ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < k), if Even i.val then (L i).card else 1
  let S : ℕ → ℕ := fun k => cntA k + cntB k
  have hS_eq : ∀ k : ℕ, S k = ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < k), (1 + (L i).card) := by
    intro k
    dsimp only [S, cntA, cntB]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> omega
  have hS_zero : S 0 = 0 := by simp [hS_eq]
  have hS_m : S m = n + 1 := by
    rw [hS_eq]
    have : Finset.univ.filter (fun i : Fin m => i.val < m) = Finset.univ := by
      ext i; simp [i.isLt]
    rw [this, hsum_V]
  have hcntA_step : ∀ i : Fin m, cntA (i.val + 1) = cntA i.val + if Even i.val then 1 else (L i).card := by
    intro i
    dsimp only [cntA]
    have hfilt : Finset.univ.filter (fun j : Fin m => j.val < i.val + 1) =
        insert i (Finset.univ.filter (fun j : Fin m => j.val < i.val)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
    rw [hfilt, Finset.sum_insert (by simp), add_comm]
  have hcntB_step : ∀ i : Fin m, cntB (i.val + 1) = cntB i.val + if Even i.val then (L i).card else 1 := by
    intro i
    dsimp only [cntB]
    have hfilt : Finset.univ.filter (fun j : Fin m => j.val < i.val + 1) =
        insert i (Finset.univ.filter (fun j : Fin m => j.val < i.val)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
    rw [hfilt, Finset.sum_insert (by simp), add_comm]
  have hS_step : ∀ i : Fin m, S (i.val + 1) = S i.val + (1 + (L i).card) := by
    intro i
    dsimp only [S]
    rw [hcntA_step, hcntB_step]
    split_ifs <;> omega
  have hcntA_mono : ∀ a b : ℕ, a ≤ b → cntA a ≤ cntA b := by
    intro a b hab
    exact Finset.sum_le_sum_of_subset (fun x hx => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; omega)
  have hcntB_mono : ∀ a b : ℕ, a ≤ b → cntB a ≤ cntB b := by
    intro a b hab
    exact Finset.sum_le_sum_of_subset (fun x hx => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; omega)
  -- Enumerate each leaf bucket L i
  let eL : ∀ i : Fin m, ↥(L i) ≃ Fin (L i).card := fun i => (L i).equivFin
  -- Assign raw Nat label to each vertex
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
    intro i
    have hsp : ∃ j : Fin m, p i = p j := ⟨i, rfl⟩
    simp only [labelVal, hsp, ↓reduceDIte]
    have heq : Classical.choose hsp = i := (hp_inj (Classical.choose_spec hsp)).symm
    rw [heq]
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
    cases heq
    rfl
  -- Bounds: side A lies in [0, cntA m), side B lies in [cntA m, n]
  have hA_p : ∀ i : Fin m, Even i.val → cntA i.val < cntA m := by
    intro i hev
    have h1 := hcntA_step i
    rw [if_pos hev] at h1
    have h2 := hcntA_mono (i.val + 1) m i.isLt
    omega
  have hB_p : ∀ i : Fin m, ¬ Even i.val → cntB i.val < cntB m := by
    intro i hodd
    have h1 := hcntB_step i
    rw [if_neg hodd] at h1
    have h2 := hcntB_mono (i.val + 1) m i.isLt
    omega
  have hB_L : ∀ (i : Fin m) (v : V) (hv : v ∈ L i), Even i.val → cntB i.val + (eL i ⟨v, hv⟩).val < cntB m := by
    intro i v hv hev
    have h1 := hcntB_step i
    rw [if_pos hev] at h1
    have h2 := hcntB_mono (i.val + 1) m i.isLt
    have h3 := (eL i ⟨v, hv⟩).isLt
    omega
  have hA_L : ∀ (i : Fin m) (v : V) (hv : v ∈ L i), ¬ Even i.val → cntA i.val + (eL i ⟨v, hv⟩).val < cntA m := by
    intro i v hv hodd
    have h1 := hcntA_step i
    rw [if_neg hodd] at h1
    have h2 := hcntA_mono (i.val + 1) m i.isLt
    have h3 := (eL i ⟨v, hv⟩).isLt
    omega
  have hlabel_lt : ∀ v : V, labelVal v < n + 1 := by
    intro v
    rcases hV_part v with ⟨i, rfl⟩ | ⟨i, hv⟩
    · rw [hlabel_p]
      split_ifs with hev
      · have := hA_p i hev; dsimp only [S] at hS_m; omega
      · omega
    · rw [hlabel_L i v hv]
      split_ifs with hev
      · omega
      · have := hA_L i v hv hev; dsimp only [S] at hS_m; omega
  -- Injectivity of labelVal
  have hlabel_inj : Function.Injective labelVal := by
    -- Helper: if i < j, cntA (i+1) ≤ cntA j and cntB (i+1) ≤ cntB j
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
        · have hij : i = j := Fin.ext hval
          subst hij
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
        · have hij : i = j := Fin.ext hval
          subst hij
          have heval : (eL i ⟨u, hui⟩).val = (eL i ⟨v, hvj⟩).val := by omega
          exact congrArg Subtype.val ((eL i).injective (Fin.ext heval))
        · have := hcntA_mono (j.val + 1) i.val hgt; omega
  let g : V ↪ Fin (n + 1) := ⟨fun v => ⟨labelVal v, hlabel_lt v⟩, fun u v h => hlabel_inj (congrArg Fin.val h)⟩
  refine ⟨g, fun d => ?_⟩
  -- Target t = n - (d.val + 1) satisfies 0 ≤ t < n = S m - 1
  let t : ℕ := n - (d.val + 1)
  have ht_lt : t < n := by omega
  have hex_i : ∃ i : Fin m, S i.val ≤ t ∧ t < S (i.val + 1) := by
    have hS_mono : ∀ a b : ℕ, a ≤ b → S a ≤ S b := fun a b hab =>
      Nat.add_le_add (hcntA_mono a b hab) (hcntB_mono a b hab)
    have hex_k : ∃ k : ℕ, t < S (k + 1) ∧ k < m := by
      have hm_pos : 0 < m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        rw [hm0, hS_zero] at hS_m
        omega
      refine ⟨m - 1, ?_, by omega⟩
      rw [show m - 1 + 1 = m by omega, hS_m]
      omega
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
      change (eL i ((eL i).symm ⟨r, hr_lt⟩)).val = r
      rw [(eL i).apply_symm_apply]
    by_cases hev : Even i.val
    · refine ⟨p i, v_sub.1, hv_adj.symm, ?_⟩
      change labelVal (p i) + (d.val + 1) = labelVal v_sub.1
      rw [hlabel_p i, hlabel_L i v_sub.1 v_sub.2, if_pos hev, if_pos hev, heL_v]
      have := hB_L i v_sub.1 v_sub.2 hev
      dsimp only [S, t, r] at hi_le hi_lt hS_m ⊢
      omega
    · refine ⟨v_sub.1, p i, hv_adj, ?_⟩
      change labelVal v_sub.1 + (d.val + 1) = labelVal (p i)
      rw [hlabel_p i, hlabel_L i v_sub.1 v_sub.2, if_neg hev, if_neg hev, heL_v]
      have := hB_p i hev
      dsimp only [S, t, r] at hi_le hi_lt hS_m ⊢
      omega
  · have hr_eq : r = (L i).card := by omega
    have hi_next : i.val + 1 < m := by
      by_contra hge
      have hi_eq : i.val + 1 = m := by omega
      have h1 := hS_step i
      rw [hi_eq, hS_m] at h1
      omega
    let j : Fin m := ⟨i.val + 1, hi_next⟩
    have hij_adj : T.Adj (p i) (p j) := hp_adj i hi_next
    by_cases hev : Even i.val
    · have hj_odd : ¬ Even j.val := by
        dsimp only [j]; rw [Nat.even_add_one]; exact not_not.mpr hev
      refine ⟨p i, p j, hij_adj, ?_⟩
      change labelVal (p i) + (d.val + 1) = labelVal (p j)
      rw [hlabel_p i, hlabel_p j, if_pos hev, if_neg hj_odd]
      have hcb := hcntB_step i; rw [if_pos hev] at hcb
      have := hB_p j hj_odd
      dsimp only [j, S, t, r] at hi_le hi_lt hcb this hS_m hr_eq ⊢
      omega
    · have hj_ev : Even j.val := by
        dsimp only [j]; rw [Nat.even_add_one]; exact hev
      refine ⟨p j, p i, hij_adj.symm, ?_⟩
      change labelVal (p j) + (d.val + 1) = labelVal (p i)
      rw [hlabel_p i, hlabel_p j, if_neg hev, if_pos hj_ev]
      have hca := hcntA_step i; rw [if_neg hev] at hca
      have := hB_p i hev
      dsimp only [j, S, t, r] at hi_le hi_lt hca this hS_m hr_eq ⊢
      omega

private lemma non_caterpillar_six_edges {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree) (n : ℕ) (hn : T.edgeSet.ncard = n)
    (hncat : ¬ ∃ (m : ℕ) (p : Fin m → V), Function.Injective p ∧
      (∀ i : Fin m, (h : i.val + 1 < m) → T.Adj (p i) (p ⟨i.val + 1, h⟩)) ∧
      (∀ v : V, (∃ i : Fin m, v = p i) ∨ ∃ i : Fin m, T.Adj v (p i))) :
    6 ≤ n := by
  have : Nonempty V := hT.connected.nonempty
  -- Find maximum path length in T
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
      rw [Walk.length_support] at h1
      omega
    exact Finset.le_max' lens q.length (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, u, v, q, hq, rfl⟩)
  let m : ℕ := d + 1
  let pts : Fin m → V := fun i => p.getVert i.val
  have hpts_inj : Function.Injective pts := by
    intro i j heq
    have hi : i.val < p.support.length := by rw [Walk.length_support, hp_len]; exact i.isLt
    have hj : j.val < p.support.length := by rw [Walk.length_support, hp_len]; exact j.isLt
    have h1 : p.support[i.val]'hi = p.support[j.val]'hj := by
      rw [← Walk.getVert_eq_support_getElem p (by omega), ← Walk.getVert_eq_support_getElem p (by omega)]
      exact heq
    have hfin : (⟨i.val, hi⟩ : Fin p.support.length) = ⟨j.val, hj⟩ :=
      (List.nodup_iff_injective_getElem.mp hp_path.support_nodup) h1
    exact Fin.ext (congrArg (fun z : Fin p.support.length => z.val) hfin)
  have hpts_adj : ∀ i : Fin m, (h : i.val + 1 < m) → T.Adj (pts i) (pts ⟨i.val + 1, h⟩) := by
    intro i hi
    exact p.adj_getVert_succ (by omega)
  -- Since T is not a caterpillar, some vertex w is neither on pts nor adjacent to any pts i
  have hex_w : ∃ w : V, (∀ i : Fin m, w ≠ pts i) ∧ (∀ i : Fin m, ¬ T.Adj w (pts i)) := by
    by_contra h
    push Not at h
    apply hncat
    refine ⟨m, pts, hpts_inj, hpts_adj, fun v => ?_⟩
    by_cases hv : ∃ i : Fin m, v = pts i
    · exact Or.inl hv
    · push Not at hv
      exact Or.inr (h v hv)
  obtain ⟨w, hw_not_pts, hw_not_adj⟩ := hex_w
  -- Take the unique path from w to a = pts 0
  obtain ⟨q, hq_path⟩ := (hT.existsUnique_path w a).exists
  -- Find the smallest index k along q.support where q.getVert k ∈ range pts
  have hex_k : ∃ k : ℕ, k ≤ q.length ∧ ∃ i : Fin m, q.getVert k = pts i := by
    refine ⟨q.length, le_rfl, ⟨0, by omega⟩, ?_⟩
    rw [Walk.getVert_length]
    change a = p.getVert 0
    rw [Walk.getVert_zero]
  let k := Nat.find hex_k
  have hk_spec := Nat.find_spec hex_k
  have hk_le : k ≤ q.length := hk_spec.1
  obtain ⟨i, hi_eq⟩ := hk_spec.2
  -- Check k ≥ 2 (k = 0 contradicts hw_not_pts; k = 1 contradicts hw_not_adj)
  have hk2 : 2 ≤ k := by
    change q.getVert k = pts i at hi_eq
    by_contra hlt
    have hk_cases : k = 0 ∨ k = 1 := by omega
    rcases hk_cases with hk0 | hk1
    · rw [hk0, Walk.getVert_zero] at hi_eq
      exact hw_not_pts i hi_eq
    · have hadj : T.Adj (q.getVert 0) (q.getVert 1) := q.adj_getVert_succ (by omega)
      rw [Walk.getVert_zero, ← hk1, hi_eq] at hadj
      exact hw_not_adj i hadj
  -- Let x = q.getVert (k - 1) and y = q.getVert (k - 2)
  let x : V := q.getVert (k - 1)
  let y : V := q.getVert (k - 2)
  have hx_not : ∀ j : Fin m, x ≠ pts j := by
    intro j hj
    exact Nat.find_min hex_k (by omega : k - 1 < k) ⟨by omega, j, hj⟩
  have hy_not : ∀ j : Fin m, y ≠ pts j := by
    intro j hj
    exact Nat.find_min hex_k (by omega : k - 2 < k) ⟨by omega, j, hj⟩
  have hxy_ne : x ≠ y := by
    intro heq
    have h1 : k - 1 < q.support.length := by rw [Walk.length_support]; omega
    have h2 : k - 2 < q.support.length := by rw [Walk.length_support]; omega
    have hs : q.support[k - 1]'h1 = q.support[k - 2]'h2 := by
      rw [← Walk.getVert_eq_support_getElem q (by omega), ← Walk.getVert_eq_support_getElem q (by omega)]
      exact heq
    have hfin : (⟨k - 1, h1⟩ : Fin q.support.length) = ⟨k - 2, h2⟩ :=
      (List.nodup_iff_injective_getElem.mp hq_path.support_nodup) hs
    have := congrArg Fin.val hfin
    dsimp at this
    omega
  have hadj_yx : T.Adj y x := by
    have := q.adj_getVert_succ (show k - 2 < q.length by omega)
    rw [show k - 2 + 1 = k - 1 by omega] at this
    exact this
  have hadj_xi : T.Adj x (pts i) := by
    have := q.adj_getVert_succ (show k - 1 < q.length by omega)
    rw [show k - 1 + 1 = k by omega, hi_eq] at this
    exact this
  -- Build suffix path from pts i to b of length d - i.val, and prepend y - x - pts i
  have hsuf : ∀ (j : ℕ) (hj : j ≤ d),
      ∃ r : T.Walk (p.getVert j) b, r.IsPath ∧ r.length = d - j ∧
        ∀ v ∈ r.support, ∃ t : Fin m, v = pts t := by
    intro j hj
    let r := p.dropUntil (p.getVert j) (Walk.getVert_mem_support p j)
    have hr_path : r.IsPath := hp_path.dropUntil _
    have hr_sup : ∀ v ∈ r.support, ∃ t : Fin m, v = pts t := by
      intro v hv
      have hvp : v ∈ p.support := Walk.support_dropUntil_subset_support p _ hv
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hvp
      rw [Walk.length_support, hp_len] at hidx
      refine ⟨⟨idx, hidx⟩, ?_⟩
      change v = p.getVert idx
      rw [Walk.getVert_eq_support_getElem p (by omega)]
      exact hget.symm
    -- Length of takeUntil + dropUntil = p.length = d, and takeUntil has length j
    have htake_len : (p.takeUntil (p.getVert j) (Walk.getVert_mem_support p j)).length = j := by
      have hspec := Walk.take_spec p (Walk.getVert_mem_support p j)
      let l := (p.takeUntil (p.getVert j) (Walk.getVert_mem_support p j)).length
      have hl_le : l ≤ d := by
        have := congrArg Walk.length hspec
        rw [Walk.length_append, hp_len] at this
        omega
      have heq_v : p.getVert l = p.getVert j := by
        conv_lhs => rw [← hspec]
        rw [Walk.getVert_append, if_neg (lt_irrefl _), Nat.sub_self, Walk.getVert_zero]
      exact congrArg Fin.val (hpts_inj (show pts ⟨l, by omega⟩ = pts ⟨j, by omega⟩ from heq_v))
    have hdrop_len : r.length = d - j := by
      have hspec := congrArg Walk.length (Walk.take_spec p (Walk.getVert_mem_support p j))
      rw [Walk.length_append, htake_len, hp_len] at hspec
      dsimp only [r]
      omega
    exact ⟨r, hr_path, hdrop_len, hr_sup⟩
  -- Check 2 ≤ i.val using y - x - (suffix from pts i to b)
  have hi_ge2 : 2 ≤ i.val := by
    obtain ⟨r, hr_path, hr_len, hr_sup⟩ := hsuf i.val (by omega)
    have hx_not_r : x ∉ r.support := fun hm => by obtain ⟨t, ht⟩ := hr_sup x hm; exact hx_not t ht
    have hy_not_r : y ∉ r.support := fun hm => by obtain ⟨t, ht⟩ := hr_sup y hm; exact hy_not t ht
    let r1 : T.Walk x b := Walk.cons hadj_xi r
    have hr1_path : r1.IsPath := Walk.IsPath.cons hr_path hx_not_r
    have hy_not_r1 : y ∉ r1.support := by
      rw [Walk.support_cons, List.mem_cons]
      rintro (hyx | hm)
      · exact hxy_ne hyx.symm
      · exact hy_not_r hm
    let r2 : T.Walk y b := Walk.cons hadj_yx r1
    have hr2_path : r2.IsPath := Walk.IsPath.cons hr1_path hy_not_r1
    have hlen_le := hd_max y b r2 hr2_path
    simp only [r2, r1, Walk.length_cons, hr_len] at hlen_le
    omega
  -- Check i.val + 2 ≤ d using y - x - (reversed prefix from pts i to a)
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
      change v = p.getVert idx
      rw [Walk.getVert_eq_support_getElem p (by omega)]
      exact hget.symm
    have hpre_len : pre.length = i.val := by
      rw [Walk.length_reverse]
      have hspec := Walk.take_spec p (Walk.getVert_mem_support p i.val)
      let l := (p.takeUntil (pts i) (Walk.getVert_mem_support p i.val)).length
      have hl_le : l ≤ d := by
        have := congrArg Walk.length hspec
        rw [Walk.length_append, hp_len] at this
        dsimp only [l, pts]
        omega
      have heq_v : p.getVert l = pts i := by
        conv_lhs => rw [← hspec]
        rw [Walk.getVert_append, if_neg (lt_irrefl _), Nat.sub_self, Walk.getVert_zero]
      exact congrArg Fin.val (hpts_inj (show pts ⟨l, by omega⟩ = pts i from heq_v))
    have hx_not_pre : x ∉ pre.support := fun hm => by obtain ⟨t, ht⟩ := hpre_sup x hm; exact hx_not t ht
    have hy_not_pre : y ∉ pre.support := fun hm => by obtain ⟨t, ht⟩ := hpre_sup y hm; exact hy_not t ht
    let r1 : T.Walk x a := Walk.cons hadj_xi pre
    have hr1_path : r1.IsPath := Walk.IsPath.cons hpre_path hx_not_pre
    have hy_not_r1 : y ∉ r1.support := by
      rw [Walk.support_cons, List.mem_cons]
      rintro (hyx | hm)
      · exact hxy_ne hyx.symm
      · exact hy_not_pre hm
    let r2 : T.Walk y a := Walk.cons hadj_yx r1
    have hr2_path : r2.IsPath := Walk.IsPath.cons hr1_path hy_not_r1
    have hlen_le := hd_max y a r2 hr2_path
    simp only [r2, r1, Walk.length_cons, hpre_len] at hlen_le
    omega
  -- Now |V| ≥ m + 2 ≥ 7, so n = |V| - 1 ≥ 6
  have hcard_ge : 7 ≤ Fintype.card V := by
    let Pset : Finset V := Finset.univ.image pts
    have hPcard : Pset.card = m := by
      rw [Finset.card_image_of_injective _ hpts_inj, Finset.card_univ, Fintype.card_fin]
    have hx_not_P : x ∉ Pset := by
      intro hm; obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hm; exact hx_not t ht.symm
    have hy_not_P : y ∉ Pset := by
      intro hm; obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hm; exact hy_not t ht.symm
    have hsub : (insert y (insert x Pset)).card ≤ Fintype.card V := Finset.card_le_univ _
    rw [Finset.card_insert_of_notMem (by simp [hxy_ne.symm, hy_not_P]),
      Finset.card_insert_of_notMem hx_not_P, hPcard] at hsub
    omega
  have h1 := hT.card_edgeFinset
  rw [← Set.ncard_coe_finset, coe_edgeFinset, hn] at h1
  omega

def H1 : Prop :=
  ∀ {V : Type} [Finite V] (T : SimpleGraph V), T.IsTree →
    (¬ ∃ (m : ℕ) (p : Fin m → V), Function.Injective p ∧
      (∀ i : Fin m, (h : i.val + 1 < m) → T.Adj (p i) (p ⟨i.val + 1, h⟩)) ∧
      (∀ v : V, (∃ i : Fin m, v = p i) ∨ ∃ i : Fin m, T.Adj v (p i))) →
    (∃ c : V, ∀ v : V, T.dist c v ≤ 2) →
    ∀ n : ℕ, 6 ≤ n → T.edgeSet.ncard = n →
    ∃ f : Fin (2 * n + 1) → (V ↪ Fin (2 * n + 1)),
      Pairwise (fun i j => Disjoint (T.map (f i)).edgeSet (T.map (f j)).edgeSet) ∧
      ⨆ i, T.map (f i) = (⊤ : SimpleGraph (Fin (2 * n + 1)))

def H2 : Prop :=
  ∀ {V : Type} [Finite V] (T : SimpleGraph V), T.IsTree →
    (¬ ∃ (m : ℕ) (p : Fin m → V), Function.Injective p ∧
      (∀ i : Fin m, (h : i.val + 1 < m) → T.Adj (p i) (p ⟨i.val + 1, h⟩)) ∧
      (∀ v : V, (∃ i : Fin m, v = p i) ∨ ∃ i : Fin m, T.Adj v (p i))) →
    (¬ ∃ c : V, ∀ v : V, T.dist c v ≤ 2) →
    ∀ n : ℕ, 6 ≤ n → T.edgeSet.ncard = n →
    ∃ f : Fin (2 * n + 1) → (V ↪ Fin (2 * n + 1)),
      Pairwise (fun i j => Disjoint (T.map (f i)).edgeSet (T.map (f j)).edgeSet) ∧
      ⨆ i, T.map (f i) = (⊤ : SimpleGraph (Fin (2 * n + 1)))

theorem main : H1 → H2 → OMA.R_RingelConjecture_ringel_conjecture_R2.H2 := by
  intro h1 h2 V _ T hT _ n hn
  have : Fintype V := Fintype.ofFinite V
  by_cases hcat : ∃ (m : ℕ) (p : Fin m → V), Function.Injective p ∧
      (∀ i : Fin m, (h : i.val + 1 < m) → T.Adj (p i) (p ⟨i.val + 1, h⟩)) ∧
      (∀ v : V, (∃ i : Fin m, v = p i) ∨ ∃ i : Fin m, T.Adj v (p i))
  · obtain ⟨m, p, hp_inj, hp_adj, hcov⟩ := hcat
    obtain ⟨g, hg⟩ := caterpillar_graceful T hT n hn m p hp_inj hp_adj hcov
    exact graceful_implies_ringel T n hn g hg
  · have hn6 : 6 ≤ n := non_caterpillar_six_edges T hT n hn hcat
    by_cases hrad : ∃ c : V, ∀ v : V, T.dist c v ≤ 2
    · exact h1 T hT hcat hrad n hn6 hn
    · exact h2 T hT hcat hrad n hn6 hn

end OMA.R_RingelConjecture_ringel_conjecture_R2_H2_R1
