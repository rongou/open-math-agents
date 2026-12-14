import OMAReductions.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_R1

-- Reduction SidorenkoConjecture.tournament_anti_sidorenko_trees_conjecture.R1.H2.R1 of step SidorenkoConjecture.tournament_anti_sidorenko_trees_conjecture.R1.H2
-- Credit: @danwahl

/-!
# Double-Star and Small-Order Elimination for Tournament Anti-Sidorenko Trees (`R1.H2`)

Eliminates all double stars `S_{k₁, k₂}` (all non-star trees of diameter 3, including `P_4`, and
hence all non-star trees on at most 4 vertices) directly from
`SidorenkoConjecture.tournament_anti_sidorenko_trees_conjecture.R1.H2`:
1. **Tournament core inequalities** (`core_bound`): for any tournament `G` on `N` vertices,
   `indeg(z) + outdeg(z) = N - 1`, so `4 * indeg(z) * outdeg(z) ≤ N^2`, and for every
   `(r₁, r₂) ∈ {0, 1}²`,
   `2^(1 + r₁ + r₂) * ∑_{x → y} indeg(x)^r₁ * outdeg(y)^r₂ ≤ N^(2 + r₁ + r₂)`
   (with the `(1, 1)` case `P_4` proved via `2ab ≤ a^2 + b^2`).
2. **All double stars** (`double_star_anti_sidorenko`): given adjacent centers `c₁, c₂` with
   `k₁ = 2p₁ + r₁` leaves at `c₁` and `k₂ = 2p₂ + r₂` leaves at `c₂`, orient `c₁ → c₂`, split
   `c₁`'s leaves into `p₁ + r₁` in-leaves and `p₁` out-leaves, and `c₂`'s leaves into `p₂`
   in-leaves and `p₂ + r₂` out-leaves. Fibering `D →g G` over `(φ c₁, φ c₂)` yields
   `2^(|E(T)|) * homCount D G ≤ N^(|V|)`, i.e. `Digraph.homDensity D G ≤ (1 / 2)^|E(T)|`.
3. **Small order elimination** (`small_non_star_is_double_star`): every non-star tree on at most
   4 vertices is `P_4` (a double star), forcing `5 ≤ Fintype.card V`.

Splits the remaining non-star, non-double-star trees (`5 ≤ Fintype.card V`) into:
- `H1`: cherry-containing trees (`∃ a b c, a ≠ b ∧ N(a) = {c} ∧ N(b) = {c}`);
- `H2`: cherry-free trees (`∀ a b c, a ≠ b → N(a) = {c} → ¬ N(b) = {c}`).
-/

namespace OMA.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_R1_H2_R1

open SimpleGraph Digraph Finset
open scoped Classical

private lemma tournament_indeg_add_outdeg {W : Type} [Fintype W] [DecidableEq W]
    (G : Digraph W) [DecidableRel G.Adj] (hG : G.IsTournament) (z : W) :
    (Finset.univ.filter fun w => G.Adj w z).card + (Finset.univ.filter fun w => G.Adj z w).card =
      Fintype.card W - 1 := by
  have hdisj : Disjoint (Finset.univ.filter fun w => G.Adj w z) (Finset.univ.filter fun w => G.Adj z w) := by
    rw [Finset.disjoint_left]; intro w h1 h2
    have hwz : G.Adj w z := (Finset.mem_filter.mp h1).2
    have hzw : G.Adj z w := (Finset.mem_filter.mp h2).2
    exact (hG.2 w z (fun h => hG.1 w (h ▸ hwz))).mp hwz hzw
  have hunion : (Finset.univ.filter fun w => G.Adj w z) ∪ (Finset.univ.filter fun w => G.Adj z w) =
      Finset.univ.erase z := by
    ext w
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    constructor
    · rintro (h | h)
      · exact fun heq => hG.1 z (heq ▸ h)
      · exact fun heq => hG.1 z (heq ▸ h)
    · intro hne
      by_cases h : G.Adj w z
      · exact Or.inl h
      · exact Or.inr (not_not.mp fun h' => h ((hG.2 w z hne).mpr h'))
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ]

private lemma core_bound {W : Type} [Fintype W] [DecidableEq W]
    (G : Digraph W) [DecidableRel G.Adj] (hG : G.IsTournament)
    (r₁ r₂ : ℕ) (hr₁ : r₁ ≤ 1) (hr₂ : r₂ ≤ 1) :
    2 ^ (1 + r₁ + r₂) *
      ∑ p ∈ Finset.univ.filter (fun p : W × W => G.Adj p.1 p.2),
        (Finset.univ.filter fun w => G.Adj w p.1).card ^ r₁ *
        (Finset.univ.filter fun w => G.Adj p.2 w).card ^ r₂ ≤
      (Fintype.card W) ^ (2 + r₁ + r₂) := by
  let N : ℕ := Fintype.card W
  let indeg : W → ℕ := fun z => (Finset.univ.filter fun w => G.Adj w z).card
  let outdeg : W → ℕ := fun z => (Finset.univ.filter fun w => G.Adj z w).card
  have hdeg : ∀ z : W, indeg z + outdeg z = N - 1 := fun z => tournament_indeg_add_outdeg G hG z
  have hamgm : ∀ z : W, 4 * (indeg z * outdeg z) ≤ N ^ 2 := fun z => by
    have h1 := hdeg z
    have hle : indeg z + outdeg z ≤ N := by omega
    zify at hle ⊢
    nlinarith [sq_nonneg ((indeg z : ℤ) - outdeg z)]
  have hsum_amgm : 4 * ∑ z : W, indeg z * outdeg z ≤ N ^ 3 := by
    rw [Finset.mul_sum]
    calc ∑ z : W, 4 * (indeg z * outdeg z) ≤ ∑ _z : W, N ^ 2 := Finset.sum_le_sum fun z _ => hamgm z
      _ = N * N ^ 2 := by simp [N]
      _ = N ^ 3 := by ring
  let E : Finset (W × W) := Finset.univ.filter fun p : W × W => G.Adj p.1 p.2
  have hE_sum : ∀ f : W → W → ℕ, ∑ p ∈ E, f p.1 p.2 = ∑ x : W, ∑ y ∈ Finset.univ.filter (fun y => G.Adj x y), f x y := by
    intro f
    have h1 : ∑ p ∈ E, f p.1 p.2 = ∑ p : W × W, if G.Adj p.1 p.2 then f p.1 p.2 else 0 := by
      dsimp only [E]; rw [Finset.sum_filter]
    rw [h1, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_filter]
  have hE_sum_swap : ∀ f : W → W → ℕ, ∑ p ∈ E, f p.1 p.2 = ∑ y : W, ∑ x ∈ Finset.univ.filter (fun x => G.Adj x y), f x y := by
    intro f
    rw [hE_sum]
    calc ∑ x : W, ∑ y ∈ Finset.univ.filter (fun y => G.Adj x y), f x y
        = ∑ x : W, ∑ y : W, if G.Adj x y then f x y else 0 := by
          refine Finset.sum_congr rfl fun x _ => by rw [Finset.sum_filter]
      _ = ∑ y : W, ∑ x : W, if G.Adj x y then f x y else 0 := Finset.sum_comm
      _ = ∑ y : W, ∑ x ∈ Finset.univ.filter (fun x => G.Adj x y), f x y := by
          refine Finset.sum_congr rfl fun y _ => by rw [Finset.sum_filter]
  have hr1_cases : r₁ = 0 ∨ r₁ = 1 := by omega
  have hr2_cases : r₂ = 0 ∨ r₂ = 1 := by omega
  rcases hr1_cases with rfl | rfl <;> rcases hr2_cases with rfl | rfl
  · -- (0, 0): 2 * |E| = N * (N - 1) ≤ N^2
    simp only [Nat.add_zero, pow_one, pow_zero, mul_one]
    change 2 * ∑ p ∈ E, 1 ≤ N ^ 2
    have h1 : ∑ p ∈ E, 1 = ∑ x : W, outdeg x := by
      rw [hE_sum (fun _ _ => 1)]; simp [outdeg]
    have h2 : ∑ p ∈ E, 1 = ∑ y : W, indeg y := by
      rw [hE_sum_swap (fun _ _ => 1)]; simp [indeg]
    have h3 : (∑ x : W, indeg x) + (∑ x : W, outdeg x) = N * (N - 1) := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun x _ => hdeg x]; simp [N]
    have hle : N * (N - 1) ≤ N ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left N (Nat.sub_le N 1)
    omega
  · -- (0, 1): 4 * ∑_{x → y} outdeg y = 4 * ∑_y indeg y * outdeg y ≤ N^3
    simp only [Nat.add_zero, pow_zero, pow_one, one_mul]
    change 4 * ∑ p ∈ E, outdeg p.2 ≤ N ^ 3
    rw [hE_sum_swap (fun _ y => outdeg y)]
    have h1 : ∀ y : W, ∑ _x ∈ Finset.univ.filter (fun x => G.Adj x y), outdeg y = indeg y * outdeg y := by
      intro y; simp [indeg]
    simp_rw [h1]
    exact hsum_amgm
  · -- (1, 0): 4 * ∑_{x → y} indeg x = 4 * ∑_x indeg x * outdeg x ≤ N^3
    simp only [Nat.add_zero, pow_zero, pow_one, mul_one]
    change 4 * ∑ p ∈ E, indeg p.1 ≤ N ^ 3
    rw [hE_sum (fun x _ => indeg x)]
    have h1 : ∀ x : W, ∑ _y ∈ Finset.univ.filter (fun y => G.Adj x y), indeg x = outdeg x * indeg x := by
      intro x; simp [outdeg]
    simp_rw [h1, mul_comm (outdeg _)]
    exact hsum_amgm
  · -- (1, 1): 8 * ∑_{x → y} indeg x * outdeg y ≤ 4 * ∑_{x → y} (indeg x ^ 2 + outdeg y ^ 2) ≤ N^4
    simp only [pow_one]
    change 8 * ∑ p ∈ E, indeg p.1 * outdeg p.2 ≤ N ^ 4
    have h2ab : 2 * ∑ p ∈ E, indeg p.1 * outdeg p.2 ≤
        (∑ p ∈ E, indeg p.1 ^ 2) + (∑ p ∈ E, outdeg p.2 ^ 2) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun p _ => ?_
      have : (indeg p.1 : ℤ) ^ 2 + (outdeg p.2 : ℤ) ^ 2 - 2 * indeg p.1 * outdeg p.2 =
          ((indeg p.1 : ℤ) - outdeg p.2) ^ 2 := by ring
      nlinarith [sq_nonneg ((indeg p.1 : ℤ) - outdeg p.2)]
    have hs1 : ∑ p ∈ E, indeg p.1 ^ 2 = ∑ x : W, outdeg x * indeg x ^ 2 := by
      rw [hE_sum (fun x _ => indeg x ^ 2)]
      refine Finset.sum_congr rfl fun x _ => by simp [outdeg]
    have hs2 : ∑ p ∈ E, outdeg p.2 ^ 2 = ∑ y : W, indeg y * outdeg y ^ 2 := by
      rw [hE_sum_swap (fun _ y => outdeg y ^ 2)]
      refine Finset.sum_congr rfl fun y _ => by simp [indeg]
    have hcomb : (∑ x : W, outdeg x * indeg x ^ 2) + (∑ y : W, indeg y * outdeg y ^ 2) =
        (N - 1) * ∑ z : W, indeg z * outdeg z := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      have := hdeg z
      calc outdeg z * indeg z ^ 2 + indeg z * outdeg z ^ 2
          = (indeg z + outdeg z) * (indeg z * outdeg z) := by ring
        _ = (N - 1) * (indeg z * outdeg z) := by rw [this]
    have h4 : 4 * ((N - 1) * ∑ z : W, indeg z * outdeg z) ≤ N ^ 4 := by
      calc 4 * ((N - 1) * ∑ z : W, indeg z * outdeg z)
          = (N - 1) * (4 * ∑ z : W, indeg z * outdeg z) := by ring
        _ ≤ N * N ^ 3 := Nat.mul_le_mul (by omega) hsum_amgm
        _ = N ^ 4 := by ring
    omega

private lemma double_star_anti_sidorenko {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree)
    (c₁ c₂ : V) (hc_adj : T.Adj c₁ c₂)
    (hds : ∀ u v : V, T.Adj u v → u = c₁ ∨ v = c₁ ∨ u = c₂ ∨ v = c₂) :
    ∃ D : Digraph V, D.IsOrientation T ∧
      ∀ {W : Type} [Fintype W] [DecidableEq W] [Nonempty W] (G : Digraph W) [DecidableRel G.Adj],
        G.IsTournament → Digraph.homDensity D G ≤ (1 / 2 : ℝ) ^ T.edgeFinset.card := by
  have hc_ne : c₁ ≠ c₂ := T.ne_of_adj hc_adj
  let L₁ : Finset V := Finset.univ.filter fun u => u ≠ c₂ ∧ T.Adj u c₁
  let L₂ : Finset V := Finset.univ.filter fun u => u ≠ c₁ ∧ T.Adj u c₂
  have hL_disj : Disjoint L₁ L₂ := by
    rw [Finset.disjoint_left]; intro u h1 h2
    have hu1 : T.Adj u c₁ := (Finset.mem_filter.mp h1).2.2
    have hu2 : T.Adj u c₂ := (Finset.mem_filter.mp h2).2.2
    have huc1 : u ≠ c₁ := T.ne_of_adj hu1
    have huc2 : u ≠ c₂ := T.ne_of_adj hu2
    let cyc : T.Walk c₁ c₁ := Walk.cons hc_adj (Walk.cons hu2.symm (Walk.cons hu1 Walk.nil))
    have hcyc : cyc.IsCycle := by
      refine Walk.IsCycle.mk (Walk.IsCircuit.mk ⟨?_⟩ (by simp [cyc])) ?_
      · simp [cyc, hc_ne, huc1, hc_ne.symm, huc1.symm, huc2.symm]
      · simp [cyc, huc1, huc2.symm, hc_ne.symm]
    exact hT.isAcyclic cyc hcyc
  have hc1_notL1 : c₁ ∉ L₁ := fun h => T.loopless.irrefl c₁ (Finset.mem_filter.mp h).2.2
  have hc1_notL2 : c₁ ∉ L₂ := fun h => (Finset.mem_filter.mp h).2.1 rfl
  have hc2_notL1 : c₂ ∉ L₁ := fun h => (Finset.mem_filter.mp h).2.1 rfl
  have hc2_notL2 : c₂ ∉ L₂ := fun h => T.loopless.irrefl c₂ (Finset.mem_filter.mp h).2.2
  have hV_cov : ∀ u : V, u = c₁ ∨ u = c₂ ∨ u ∈ L₁ ∨ u ∈ L₂ := by
    intro u
    by_cases h1 : u = c₁
    · exact Or.inl h1
    · by_cases h2 : u = c₂
      · exact Or.inr (Or.inl h2)
      · obtain ⟨p⟩ := hT.connected u c₁
        cases p with
        | nil => exact (h1 rfl).elim
        | @cons _ w _ huw _ =>
          have hw := hds u w huw
          rcases hw with rfl | rfl | rfl | rfl
          · exact (h1 rfl).elim
          · exact Or.inr (Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, huw⟩)))
          · exact (h2 rfl).elim
          · exact Or.inr (Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, huw⟩)))
  let k₁ : ℕ := L₁.card
  let k₂ : ℕ := L₂.card
  let p₁ : ℕ := k₁ / 2
  let r₁ : ℕ := k₁ % 2
  let p₂ : ℕ := k₂ / 2
  let r₂ : ℕ := k₂ % 2
  have hcard_V : Fintype.card V = 2 + k₁ + k₂ := by
    have hunion : insert c₁ (insert c₂ (L₁ ∪ L₂)) = Finset.univ := by
      ext u; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_univ, iff_true]
      rcases hV_cov u with rfl | rfl | h | h
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    have h1 := congrArg Finset.card hunion
    rw [Finset.card_insert_of_notMem (by simp [hc_ne, hc1_notL1, hc1_notL2]),
      Finset.card_insert_of_notMem (by simp [hc2_notL1, hc2_notL2]),
      Finset.card_union_of_disjoint hL_disj, Finset.card_univ] at h1
    dsimp only [k₁, k₂]; omega
  have hcard_E : T.edgeFinset.card = 1 + k₁ + k₂ := by
    have h1 := hT.card_edgeFinset; omega
  let e₁ : ↥L₁ ≃ Fin k₁ := L₁.equivFin
  let e₂ : ↥L₂ ≃ Fin k₂ := L₂.equivFin
  let L₁out : Finset V := L₁.filter fun u => ∃ hu : u ∈ L₁, (e₁ ⟨u, hu⟩).val < p₁
  let L₁in : Finset V := L₁.filter fun u => ∃ hu : u ∈ L₁, p₁ ≤ (e₁ ⟨u, hu⟩).val
  let L₂in : Finset V := L₂.filter fun u => ∃ hu : u ∈ L₂, (e₂ ⟨u, hu⟩).val < p₂
  let L₂out : Finset V := L₂.filter fun u => ∃ hu : u ∈ L₂, p₂ ≤ (e₂ ⟨u, hu⟩).val
  have hL1_disj : Disjoint L₁out L₁in := by
    rw [Finset.disjoint_left]; intro u h1 h2
    obtain ⟨_, hlt⟩ := (Finset.mem_filter.mp h1).2
    obtain ⟨_, hge⟩ := (Finset.mem_filter.mp h2).2
    omega
  have hL1_union : L₁out ∪ L₁in = L₁ := by
    ext u; simp only [Finset.mem_union, L₁out, L₁in, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hu; by_cases h : (e₁ ⟨u, hu⟩).val < p₁
      · exact Or.inl ⟨hu, hu, h⟩
      · exact Or.inr ⟨hu, hu, by omega⟩
  have hL2_disj : Disjoint L₂in L₂out := by
    rw [Finset.disjoint_left]; intro u h1 h2
    obtain ⟨_, hlt⟩ := (Finset.mem_filter.mp h1).2
    obtain ⟨_, hge⟩ := (Finset.mem_filter.mp h2).2
    omega
  have hL2_union : L₂in ∪ L₂out = L₂ := by
    ext u; simp only [Finset.mem_union, L₂in, L₂out, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hu; by_cases h : (e₂ ⟨u, hu⟩).val < p₂
      · exact Or.inl ⟨hu, hu, h⟩
      · exact Or.inr ⟨hu, hu, by omega⟩
  have hL1out_card : L₁out.card = p₁ := by
    have hbij : L₁out.card = (Finset.range p₁).card := by
      refine Finset.card_bij (fun u hu => (e₁ ⟨u, (Finset.mem_filter.mp hu).1⟩).val) ?_ ?_ ?_
      · intro u hu; obtain ⟨_, hlt⟩ := (Finset.mem_filter.mp hu).2; exact Finset.mem_range.mpr hlt
      · intro u₁ _ u₂ _ heq; exact congrArg Subtype.val (e₁.injective (Fin.ext heq))
      · intro t ht
        have htk : t < k₁ := by have := Finset.mem_range.mp ht; dsimp only [p₁] at this; omega
        refine ⟨(e₁.symm ⟨t, htk⟩).1, Finset.mem_filter.mpr ⟨(e₁.symm ⟨t, htk⟩).2, (e₁.symm ⟨t, htk⟩).2, ?_⟩, ?_⟩
        · have heq : e₁ ⟨(e₁.symm ⟨t, htk⟩).1, (e₁.symm ⟨t, htk⟩).2⟩ = ⟨t, htk⟩ := e₁.apply_symm_apply ⟨t, htk⟩
          rw [heq]; exact Finset.mem_range.mp ht
        · have heq : e₁ ⟨(e₁.symm ⟨t, htk⟩).1, (e₁.symm ⟨t, htk⟩).2⟩ = ⟨t, htk⟩ := e₁.apply_symm_apply ⟨t, htk⟩
          rw [heq]
    rw [hbij, Finset.card_range]
  have hL1in_card : L₁in.card = p₁ + r₁ := by
    have := congrArg Finset.card hL1_union
    rw [Finset.card_union_of_disjoint hL1_disj, hL1out_card] at this
    dsimp only [k₁, p₁, r₁] at *; omega
  have hL2in_card : L₂in.card = p₂ := by
    have hbij : L₂in.card = (Finset.range p₂).card := by
      refine Finset.card_bij (fun u hu => (e₂ ⟨u, (Finset.mem_filter.mp hu).1⟩).val) ?_ ?_ ?_
      · intro u hu; obtain ⟨_, hlt⟩ := (Finset.mem_filter.mp hu).2; exact Finset.mem_range.mpr hlt
      · intro u₁ _ u₂ _ heq; exact congrArg Subtype.val (e₂.injective (Fin.ext heq))
      · intro t ht
        have htk : t < k₂ := by have := Finset.mem_range.mp ht; dsimp only [p₂] at this; omega
        refine ⟨(e₂.symm ⟨t, htk⟩).1, Finset.mem_filter.mpr ⟨(e₂.symm ⟨t, htk⟩).2, (e₂.symm ⟨t, htk⟩).2, ?_⟩, ?_⟩
        · have heq : e₂ ⟨(e₂.symm ⟨t, htk⟩).1, (e₂.symm ⟨t, htk⟩).2⟩ = ⟨t, htk⟩ := e₂.apply_symm_apply ⟨t, htk⟩
          rw [heq]; exact Finset.mem_range.mp ht
        · have heq : e₂ ⟨(e₂.symm ⟨t, htk⟩).1, (e₂.symm ⟨t, htk⟩).2⟩ = ⟨t, htk⟩ := e₂.apply_symm_apply ⟨t, htk⟩
          rw [heq]
    rw [hbij, Finset.card_range]
  have hL2out_card : L₂out.card = p₂ + r₂ := by
    have := congrArg Finset.card hL2_union
    rw [Finset.card_union_of_disjoint hL2_disj, hL2in_card] at this
    dsimp only [k₂, p₂, r₂] at *; omega
  let D : Digraph V :=
    ⟨fun u v => (u = c₁ ∧ v = c₂) ∨ (u ∈ L₁in ∧ v = c₁) ∨ (u = c₁ ∧ v ∈ L₁out) ∨
      (u ∈ L₂in ∧ v = c₂) ∨ (u = c₂ ∧ v ∈ L₂out)⟩
  have hL1in_sub : L₁in ⊆ L₁ := Finset.filter_subset _ L₁
  have hL1out_sub : L₁out ⊆ L₁ := Finset.filter_subset _ L₁
  have hL2in_sub : L₂in ⊆ L₂ := Finset.filter_subset _ L₂
  have hL2out_sub : L₂out ⊆ L₂ := Finset.filter_subset _ L₂
  have hD_ori : D.IsOrientation T := by
    refine ⟨?_, ?_⟩
    · intro u v huv
      rcases huv with ⟨rfl, rfl⟩ | ⟨hu, rfl⟩ | ⟨rfl, hv⟩ | ⟨hu, rfl⟩ | ⟨rfl, hv⟩
      · exact hc_adj
      · exact (Finset.mem_filter.mp (hL1in_sub hu)).2.2
      · exact (Finset.mem_filter.mp (hL1out_sub hv)).2.2.symm
      · exact (Finset.mem_filter.mp (hL2in_sub hu)).2.2
      · exact (Finset.mem_filter.mp (hL2out_sub hv)).2.2.symm
    · intro u v huv
      have hne : u ≠ v := T.ne_of_adj huv
      have hcases := hds u v huv
      constructor
      · intro hduv hdvu
        have h1ne : ∀ x ∈ L₁in, x ≠ c₁ ∧ x ≠ c₂ := fun x hx =>
          ⟨fun h => hc1_notL1 (h ▸ hL1in_sub hx), fun h => hc2_notL1 (h ▸ hL1in_sub hx)⟩
        have h1one : ∀ x ∈ L₁out, x ≠ c₁ ∧ x ≠ c₂ := fun x hx =>
          ⟨fun h => hc1_notL1 (h ▸ hL1out_sub hx), fun h => hc2_notL1 (h ▸ hL1out_sub hx)⟩
        have h2ne : ∀ x ∈ L₂in, x ≠ c₁ ∧ x ≠ c₂ := fun x hx =>
          ⟨fun h => hc1_notL2 (h ▸ hL2in_sub hx), fun h => hc2_notL2 (h ▸ hL2in_sub hx)⟩
        have h2one : ∀ x ∈ L₂out, x ≠ c₁ ∧ x ≠ c₂ := fun x hx =>
          ⟨fun h => hc1_notL2 (h ▸ hL2out_sub hx), fun h => hc2_notL2 (h ▸ hL2out_sub hx)⟩
        rcases hduv with ⟨hu1, hv2⟩ | ⟨hu, hv1⟩ | ⟨hu1, hv⟩ | ⟨hu, hv2⟩ | ⟨hu2, hv⟩
        · rcases hdvu with ⟨hv1, _⟩ | ⟨hv', _⟩ | ⟨hv1, _⟩ | ⟨_, hu2⟩ | ⟨_, hu'⟩
          · exact hc_ne (hv1.symm.trans hv2)
          · exact (h1ne v hv').2 hv2
          · exact hc_ne (hv1.symm.trans hv2)
          · exact hc_ne (hu1.symm.trans hu2)
          · exact (h2one u hu').1 hu1
        · rcases hdvu with ⟨_, hu2⟩ | ⟨_, hu1⟩ | ⟨_, hu'⟩ | ⟨_, hu2⟩ | ⟨hv2, _⟩
          · exact (h1ne u hu).2 hu2
          · exact (h1ne u hu).1 hu1
          · exact Finset.disjoint_left.mp hL1_disj hu' hu
          · exact (h1ne u hu).2 hu2
          · exact hc_ne (hv1.symm.trans hv2)
        · rcases hdvu with ⟨hv1, _⟩ | ⟨hv', _⟩ | ⟨hv1, _⟩ | ⟨hv', _⟩ | ⟨hv2, _⟩
          · exact (h1one v hv).1 hv1
          · exact Finset.disjoint_left.mp hL1_disj hv hv'
          · exact (h1one v hv).1 hv1
          · exact Finset.disjoint_left.mp hL_disj (hL1out_sub hv) (hL2in_sub hv')
          · exact (h1one v hv).2 hv2
        · rcases hdvu with ⟨hv1, _⟩ | ⟨_, hu1⟩ | ⟨hv1, _⟩ | ⟨_, hu2⟩ | ⟨_, hu'⟩
          · exact hc_ne (hv1.symm.trans hv2)
          · exact (h2ne u hu).1 hu1
          · exact hc_ne (hv1.symm.trans hv2)
          · exact (h2ne u hu).2 hu2
          · exact Finset.disjoint_left.mp hL2_disj hu hu'
        · rcases hdvu with ⟨hv1, _⟩ | ⟨hv', _⟩ | ⟨hv1, _⟩ | ⟨hv', _⟩ | ⟨hv2, _⟩
          · exact (h2one v hv).1 hv1
          · exact Finset.disjoint_left.mp hL_disj (hL1in_sub hv') (hL2out_sub hv)
          · exact (h2one v hv).1 hv1
          · exact Finset.disjoint_left.mp hL2_disj hv' hv
          · exact (h2one v hv).2 hv2
      · intro hnot
        rcases hcases with rfl | rfl | rfl | rfl
        · by_cases hv2 : v = c₂
          · subst hv2; exact Or.inl ⟨rfl, rfl⟩
          · have hvL1 : v ∈ L₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv2, huv.symm⟩
            rcases Finset.mem_union.mp (hL1_union.symm ▸ hvL1) with hvout | hvin
            · exact Or.inr (Or.inr (Or.inl ⟨rfl, hvout⟩))
            · exact (hnot (Or.inr (Or.inl ⟨hvin, rfl⟩))).elim
        · by_cases hu2 : u = c₂
          · subst hu2; exact (hnot (Or.inl ⟨rfl, rfl⟩)).elim
          · have huL1 : u ∈ L₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu2, huv⟩
            rcases Finset.mem_union.mp (hL1_union.symm ▸ huL1) with huout | huin
            · exact (hnot (Or.inr (Or.inr (Or.inl ⟨rfl, huout⟩)))).elim
            · exact Or.inr (Or.inl ⟨huin, rfl⟩)
        · by_cases hv1 : v = c₁
          · subst hv1; exact (hnot (Or.inl ⟨rfl, rfl⟩)).elim
          · have hvL2 : v ∈ L₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1, huv.symm⟩
            rcases Finset.mem_union.mp (hL2_union.symm ▸ hvL2) with hvin | hvout
            · exact (hnot (Or.inr (Or.inr (Or.inr (Or.inl ⟨hvin, rfl⟩))))).elim
            · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hvout⟩)))
        · by_cases hu1 : u = c₁
          · subst hu1; exact Or.inl ⟨rfl, rfl⟩
          · have huL2 : u ∈ L₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu1, huv⟩
            rcases Finset.mem_union.mp (hL2_union.symm ▸ huL2) with huin | huout
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨huin, rfl⟩)))
            · exact (hnot (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, huout⟩))))).elim
  refine ⟨D, hD_ori, ?_⟩
  intro W _ _ _ G _ hG
  -- Prove 2 ^ |E(T)| * homCount D G ≤ |W| ^ |V|
  let N : ℕ := Fintype.card W
  have hN_pos : 0 < N := Fintype.card_pos
  have hnat : 2 ^ T.edgeFinset.card * Digraph.homCount D G ≤ N ^ Fintype.card V := by
    let E : Finset (W × W) := Finset.univ.filter fun p : W × W => G.Adj p.1 p.2
    let inN : W → Finset W := fun z => Finset.univ.filter fun w => G.Adj w z
    let outN : W → Finset W := fun z => Finset.univ.filter fun w => G.Adj z w
    -- Fiber (D →g G) over (φ c₁, φ c₂) ∈ E
    have hcount : Digraph.homCount D G =
        ∑ p ∈ E, (inN p.1).card ^ L₁in.card * (outN p.1).card ^ L₁out.card *
          (inN p.2).card ^ L₂in.card * (outN p.2).card ^ L₂out.card := by
      unfold Digraph.homCount
      let proj : (D →g G) → ↥E := fun φ => ⟨(φ c₁, φ c₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, φ.2 (Or.inl ⟨rfl, rfl⟩)⟩⟩
      rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := proj) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      rw [← Finset.sum_attach E]
      refine Finset.sum_congr rfl fun p _ => ?_
      -- Biject fiber over p with (L₁in → inN p.1) × (L₁out → outN p.1) × (L₂in → inN p.2) × (L₂out → outN p.2)
      let Tprod := (↥L₁in → ↥(inN p.1.1)) × (↥L₁out → ↥(outN p.1.1)) ×
        (↥L₂in → ↥(inN p.1.2)) × (↥L₂out → ↥(outN p.1.2))
      have hcard_prod : Fintype.card Tprod =
          (inN p.1.1).card ^ L₁in.card * (outN p.1.1).card ^ L₁out.card *
          (inN p.1.2).card ^ L₂in.card * (outN p.1.2).card ^ L₂out.card := by
        simp only [Tprod, Fintype.card_prod, Fintype.card_fun, Fintype.card_coe]
        ring
      rw [← hcard_prod]
      -- Construct equiv between fiber and Tprod
      let toP : {φ : D →g G // proj φ = p} → Tprod := fun ⟨φ, hφ⟩ =>
        have h1 : φ c₁ = p.1.1 := congrArg (fun q : ↥E => q.1.1) hφ
        have h2 : φ c₂ = p.1.2 := congrArg (fun q : ↥E => q.1.2) hφ
        (fun u => ⟨φ u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1 ▸ φ.2 (Or.inr (Or.inl ⟨u.2, rfl⟩))⟩⟩,
         fun u => ⟨φ u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1 ▸ φ.2 (Or.inr (Or.inr (Or.inl ⟨rfl, u.2⟩)))⟩⟩,
         fun u => ⟨φ u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2 ▸ φ.2 (Or.inr (Or.inr (Or.inr (Or.inl ⟨u.2, rfl⟩))))⟩⟩,
         fun u => ⟨φ u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2 ▸ φ.2 (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, u.2⟩))))⟩⟩)
      let ofP : Tprod → {φ : D →g G // proj φ = p} := fun ⟨f1i, f1o, f2i, f2o⟩ =>
        let fn : V → W := fun u =>
          if u = c₁ then p.1.1
          else if u = c₂ then p.1.2
          else if h : u ∈ L₁in then (f1i ⟨u, h⟩).1
          else if h : u ∈ L₁out then (f1o ⟨u, h⟩).1
          else if h : u ∈ L₂in then (f2i ⟨u, h⟩).1
          else if h : u ∈ L₂out then (f2o ⟨u, h⟩).1
          else p.1.1
        have hfn_c1 : fn c₁ = p.1.1 := by simp [fn]
        have hfn_c2 : fn c₂ = p.1.2 := by simp [fn, hc_ne.symm]
        have hfn_1i : ∀ u (hu : u ∈ L₁in), fn u = (f1i ⟨u, hu⟩).1 := fun u hu => by
          have h1 : u ≠ c₁ := fun h => hc1_notL1 (h ▸ hL1in_sub hu)
          have h2 : u ≠ c₂ := fun h => hc2_notL1 (h ▸ hL1in_sub hu)
          simp [fn, h1, h2, hu]
        have hfn_1o : ∀ u (hu : u ∈ L₁out), fn u = (f1o ⟨u, hu⟩).1 := fun u hu => by
          have h1 : u ≠ c₁ := fun h => hc1_notL1 (h ▸ hL1out_sub hu)
          have h2 : u ≠ c₂ := fun h => hc2_notL1 (h ▸ hL1out_sub hu)
          have h3 : u ∉ L₁in := Finset.disjoint_left.mp hL1_disj hu
          simp [fn, h1, h2, h3, hu]
        have hfn_2i : ∀ u (hu : u ∈ L₂in), fn u = (f2i ⟨u, hu⟩).1 := fun u hu => by
          have h1 : u ≠ c₁ := fun h => hc1_notL2 (h ▸ hL2in_sub hu)
          have h2 : u ≠ c₂ := fun h => hc2_notL2 (h ▸ hL2in_sub hu)
          have h3 : u ∉ L₁in := fun h => Finset.disjoint_left.mp hL_disj (hL1in_sub h) (hL2in_sub hu)
          have h4 : u ∉ L₁out := fun h => Finset.disjoint_left.mp hL_disj (hL1out_sub h) (hL2in_sub hu)
          simp [fn, h1, h2, h3, h4, hu]
        have hfn_2o : ∀ u (hu : u ∈ L₂out), fn u = (f2o ⟨u, hu⟩).1 := fun u hu => by
          have h1 : u ≠ c₁ := fun h => hc1_notL2 (h ▸ hL2out_sub hu)
          have h2 : u ≠ c₂ := fun h => hc2_notL2 (h ▸ hL2out_sub hu)
          have h3 : u ∉ L₁in := fun h => Finset.disjoint_left.mp hL_disj (hL1in_sub h) (hL2out_sub hu)
          have h4 : u ∉ L₁out := fun h => Finset.disjoint_left.mp hL_disj (hL1out_sub h) (hL2out_sub hu)
          have h5 : u ∉ L₂in := Finset.disjoint_right.mp hL2_disj hu
          simp [fn, h1, h2, h3, h4, h5, hu]
        ⟨⟨fn, by
          intro u v huv
          rcases huv with ⟨rfl, rfl⟩ | ⟨hu, rfl⟩ | ⟨rfl, hv⟩ | ⟨hu, rfl⟩ | ⟨rfl, hv⟩
          · rw [hfn_c1, hfn_c2]; exact (Finset.mem_filter.mp p.2).2
          · rw [hfn_1i u hu, hfn_c1]; exact (Finset.mem_filter.mp (f1i ⟨u, hu⟩).2).2
          · rw [hfn_c1, hfn_1o v hv]; exact (Finset.mem_filter.mp (f1o ⟨v, hv⟩).2).2
          · rw [hfn_2i u hu, hfn_c2]; exact (Finset.mem_filter.mp (f2i ⟨u, hu⟩).2).2
          · rw [hfn_c2, hfn_2o v hv]; exact (Finset.mem_filter.mp (f2o ⟨v, hv⟩).2).2⟩,
         Subtype.ext (Prod.ext hfn_c1 hfn_c2)⟩
      have hcard_eq : Fintype.card {φ : D →g G // proj φ = p} = Fintype.card Tprod := by
        refine Fintype.card_congr ⟨toP, ofP, ?_, ?_⟩
        · rintro ⟨⟨fn, hfn⟩, hφ⟩
          apply Subtype.ext
          change (ofP (toP ⟨⟨fn, hfn⟩, hφ⟩)).1 = ⟨fn, hfn⟩
          have hfun : (ofP (toP ⟨⟨fn, hfn⟩, hφ⟩)).1.toFun = fn := by
            funext u
            have h1 : fn c₁ = p.1.1 := congrArg (fun q : ↥E => q.1.1) hφ
            have h2 : fn c₂ = p.1.2 := congrArg (fun q : ↥E => q.1.2) hφ
            rcases hV_cov u with rfl | rfl | huL1 | huL2
            · simp [ofP, toP, h1]
            · simp [ofP, toP, hc_ne.symm, h2]
            · rcases Finset.mem_union.mp (hL1_union.symm ▸ huL1) with huo | hui
              · have hne1 : u ≠ c₁ := fun h => hc1_notL1 (h ▸ huL1)
                have hne2 : u ≠ c₂ := fun h => hc2_notL1 (h ▸ huL1)
                have hni : u ∉ L₁in := Finset.disjoint_left.mp hL1_disj huo
                simp [ofP, toP, hne1, hne2, hni, huo]
              · have hne1 : u ≠ c₁ := fun h => hc1_notL1 (h ▸ huL1)
                have hne2 : u ≠ c₂ := fun h => hc2_notL1 (h ▸ huL1)
                simp [ofP, toP, hne1, hne2, hui]
            · rcases Finset.mem_union.mp (hL2_union.symm ▸ huL2) with hui | huo
              · have hne1 : u ≠ c₁ := fun h => hc1_notL2 (h ▸ huL2)
                have hne2 : u ≠ c₂ := fun h => hc2_notL2 (h ▸ huL2)
                have hn1i : u ∉ L₁in := fun h => Finset.disjoint_left.mp hL_disj (hL1in_sub h) huL2
                have hn1o : u ∉ L₁out := fun h => Finset.disjoint_left.mp hL_disj (hL1out_sub h) huL2
                simp [ofP, toP, hne1, hne2, hn1i, hn1o, hui]
              · have hne1 : u ≠ c₁ := fun h => hc1_notL2 (h ▸ huL2)
                have hne2 : u ≠ c₂ := fun h => hc2_notL2 (h ▸ huL2)
                have hn1i : u ∉ L₁in := fun h => Finset.disjoint_left.mp hL_disj (hL1in_sub h) huL2
                have hn1o : u ∉ L₁out := fun h => Finset.disjoint_left.mp hL_disj (hL1out_sub h) huL2
                have hn2i : u ∉ L₂in := Finset.disjoint_right.mp hL2_disj huo
                simp [ofP, toP, hne1, hne2, hn1i, hn1o, hn2i, huo]
          cases hof : (ofP (toP ⟨⟨fn, hfn⟩, hφ⟩)).1 with
          | mk fn' hfn' =>
            rw [hof] at hfun
            subst hfun
            rfl
        · rintro ⟨f1i, f1o, f2i, f2o⟩
          refine Prod.ext (funext fun u => Subtype.ext ?_) (Prod.ext (funext fun u => Subtype.ext ?_)
            (Prod.ext (funext fun u => Subtype.ext ?_) (funext fun u => Subtype.ext ?_)))
          · have h1 : u.1 ≠ c₁ := fun h => hc1_notL1 (h ▸ hL1in_sub u.2)
            have h2 : u.1 ≠ c₂ := fun h => hc2_notL1 (h ▸ hL1in_sub u.2)
            simp [toP, ofP, h1, h2, u.2]
          · have h1 : u.1 ≠ c₁ := fun h => hc1_notL1 (h ▸ hL1out_sub u.2)
            have h2 : u.1 ≠ c₂ := fun h => hc2_notL1 (h ▸ hL1out_sub u.2)
            have h3 : u.1 ∉ L₁in := Finset.disjoint_left.mp hL1_disj u.2
            simp [toP, ofP, h1, h2, h3, u.2]
          · have h1 : u.1 ≠ c₁ := fun h => hc1_notL2 (h ▸ hL2in_sub u.2)
            have h2 : u.1 ≠ c₂ := fun h => hc2_notL2 (h ▸ hL2in_sub u.2)
            have h3 : u.1 ∉ L₁in := fun h => Finset.disjoint_left.mp hL_disj (hL1in_sub h) (hL2in_sub u.2)
            have h4 : u.1 ∉ L₁out := fun h => Finset.disjoint_left.mp hL_disj (hL1out_sub h) (hL2in_sub u.2)
            simp [toP, ofP, h1, h2, h3, h4, u.2]
          · have h1 : u.1 ≠ c₁ := fun h => hc1_notL2 (h ▸ hL2out_sub u.2)
            have h2 : u.1 ≠ c₂ := fun h => hc2_notL2 (h ▸ hL2out_sub u.2)
            have h3 : u.1 ∉ L₁in := fun h => Finset.disjoint_left.mp hL_disj (hL1in_sub h) (hL2out_sub u.2)
            have h4 : u.1 ∉ L₁out := fun h => Finset.disjoint_left.mp hL_disj (hL1out_sub h) (hL2out_sub u.2)
            have h5 : u.1 ∉ L₂in := Finset.disjoint_right.mp hL2_disj u.2
            simp [toP, ofP, h1, h2, h3, h4, h5, u.2]
      have hcard_filt : (Finset.univ.filter fun φ : D →g G => proj φ = p).card =
          Fintype.card {φ : D →g G // proj φ = p} := by
        rw [Fintype.card_subtype]
      rw [hcard_filt, hcard_eq]
    rw [hcount, hcard_E, hcard_V, hL1in_card, hL1out_card, hL2in_card, hL2out_card]
    have hk1_eq : k₁ = 2 * p₁ + r₁ := (Nat.div_add_mod k₁ 2).symm
    have hk2_eq : k₂ = 2 * p₂ + r₂ := (Nat.div_add_mod k₂ 2).symm
    have hamgm : ∀ z : W, 4 * ((inN z).card * (outN z).card) ≤ N ^ 2 := fun z => by
      have h1 : (inN z).card + (outN z).card = N - 1 := tournament_indeg_add_outdeg G hG z
      have hle : (inN z).card + (outN z).card ≤ N := by omega
      zify at hle ⊢
      nlinarith [sq_nonneg (((inN z).card : ℤ) - (outN z).card)]
    have hpow_pair : ∀ (z : W) (p : ℕ), 2 ^ (2 * p) * ((inN z).card ^ p * (outN z).card ^ p) ≤ N ^ (2 * p) := by
      intro z p
      calc 2 ^ (2 * p) * ((inN z).card ^ p * (outN z).card ^ p)
          = (4 * ((inN z).card * (outN z).card)) ^ p := by
            rw [mul_pow, mul_pow, show (4 : ℕ) ^ p = 2 ^ (2 * p) by rw [pow_mul]; norm_num]
        _ ≤ (N ^ 2) ^ p := Nat.pow_le_pow_left (hamgm z) p
        _ = N ^ (2 * p) := by rw [← pow_mul]
    have hcore := core_bound G hG r₁ r₂ (by dsimp only [r₁]; omega) (by dsimp only [r₂]; omega)
    have hexp_E : 1 + k₁ + k₂ = 2 * p₁ + 2 * p₂ + (1 + r₁ + r₂) := by omega
    have hexp_V : 2 + k₁ + k₂ = 2 * p₁ + 2 * p₂ + (2 + r₁ + r₂) := by omega
    rw [hexp_E, hexp_V, pow_add 2 (2 * p₁ + 2 * p₂), pow_add 2 (2 * p₁),
      pow_add N (2 * p₁ + 2 * p₂), pow_add N (2 * p₁)]
    calc 2 ^ (2 * p₁) * 2 ^ (2 * p₂) * 2 ^ (1 + r₁ + r₂) *
          ∑ p ∈ E, (inN p.1).card ^ (p₁ + r₁) * (outN p.1).card ^ p₁ *
            (inN p.2).card ^ p₂ * (outN p.2).card ^ (p₂ + r₂)
        = 2 ^ (1 + r₁ + r₂) *
          ∑ p ∈ E, (2 ^ (2 * p₁) * ((inN p.1).card ^ p₁ * (outN p.1).card ^ p₁)) *
            (2 ^ (2 * p₂) * ((inN p.2).card ^ p₂ * (outN p.2).card ^ p₂)) *
            ((inN p.1).card ^ r₁ * (outN p.2).card ^ r₂) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [pow_add, pow_add]; ring
      _ ≤ 2 ^ (1 + r₁ + r₂) *
          ∑ p ∈ E, N ^ (2 * p₁) * N ^ (2 * p₂) * ((inN p.1).card ^ r₁ * (outN p.2).card ^ r₂) := by
          refine Nat.mul_le_mul_left _ (Finset.sum_le_sum fun p _ => ?_)
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (hpow_pair p.1 p₁) (hpow_pair p.2 p₂))
      _ = N ^ (2 * p₁) * N ^ (2 * p₂) *
          (2 ^ (1 + r₁ + r₂) * ∑ p ∈ E, (inN p.1).card ^ r₁ * (outN p.2).card ^ r₂) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ N ^ (2 * p₁) * N ^ (2 * p₂) * N ^ (2 + r₁ + r₂) := Nat.mul_le_mul_left _ hcore
  unfold Digraph.homDensity
  have hNr : (0 : ℝ) < (N : ℝ) ^ Fintype.card V := pow_pos (by exact_mod_cast hN_pos) _
  rw [div_le_iff₀ hNr, one_div, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) _)]
  have hcast : ((2 ^ T.edgeFinset.card * Digraph.homCount D G : ℕ) : ℝ) ≤ ((N ^ Fintype.card V : ℕ) : ℝ) := by
    exact_mod_cast hnat
  push_cast at hcast
  rw [mul_comm]
  exact hcast

private lemma small_non_star_is_double_star {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree)
    (hnstar : ¬ ∃ c : V, ∀ u v : V, T.Adj u v → u = c ∨ v = c) (hle4 : Fintype.card V ≤ 4) :
    ∃ c₁ c₂ : V, T.Adj c₁ c₂ ∧ ∀ u v : V, T.Adj u v → u = c₁ ∨ v = c₁ ∨ u = c₂ ∨ v = c₂ := by
  have : Nonempty V := hT.connected.nonempty
  have hne1 : Fintype.card V ≠ 1 := by
    intro h1
    obtain ⟨c, hc⟩ := Finset.card_eq_one.mp (show (Finset.univ : Finset V).card = 1 by rw [Finset.card_univ, h1])
    exact hnstar ⟨c, fun u v _ => Or.inl (Finset.mem_singleton.mp (hc ▸ Finset.mem_univ u))⟩
  have hne2 : Fintype.card V ≠ 2 := by
    intro h2
    obtain ⟨c₁, c₂, _, hc⟩ := Finset.card_eq_two.mp (show (Finset.univ : Finset V).card = 2 by rw [Finset.card_univ, h2])
    refine hnstar ⟨c₁, fun u v huv => ?_⟩
    have hu : u = c₁ ∨ u = c₂ := by
      have : u ∈ ({c₁, c₂} : Finset V) := hc ▸ Finset.mem_univ u; simpa using this
    have hv : v = c₁ ∨ v = c₂ := by
      have : v ∈ ({c₁, c₂} : Finset V) := hc ▸ Finset.mem_univ v; simpa using this
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact (T.loopless.irrefl _ huv).elim
  have hne3 : Fintype.card V ≠ 3 := by
    intro h3
    obtain ⟨x, y, z, hxy, hxz, hyz, huniv⟩ := Finset.card_eq_three.mp (show (Finset.univ : Finset V).card = 3 by rw [Finset.card_univ, h3])
    have hmem : ∀ w : V, w = x ∨ w = y ∨ w = z := fun w => by
      have : w ∈ ({x, y, z} : Finset V) := huniv ▸ Finset.mem_univ w; simpa [or_assoc] using this
    have hnot_tri : ¬ (T.Adj x y ∧ T.Adj y z ∧ T.Adj z x) := by
      rintro ⟨h1, h2, h3⟩
      let cyc : T.Walk x x := Walk.cons h1 (Walk.cons h2 (Walk.cons h3 Walk.nil))
      have hcyc : cyc.IsCycle := Walk.IsCycle.mk (Walk.IsCircuit.mk ⟨by simp [cyc, hxy, hxz, hyz, hxy.symm, hxz.symm]⟩ (by simp [cyc]))
        (by simp [cyc, hyz, hxy.symm, hxz.symm])
      exact hT.isAcyclic cyc hcyc
    by_cases h1 : ¬ T.Adj x y
    · exact hnstar ⟨z, fun u v huv => by
        rcases hmem u with rfl | rfl | rfl <;> rcases hmem v with rfl | rfl | rfl
        · exact (T.loopless.irrefl _ huv).elim
        · exact (h1 huv).elim
        · exact Or.inr rfl
        · exact (h1 huv.symm).elim
        · exact (T.loopless.irrefl _ huv).elim
        · exact Or.inr rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inl rfl⟩
    · by_cases h2 : ¬ T.Adj y z
      · exact hnstar ⟨x, fun u v huv => by
          rcases hmem u with rfl | rfl | rfl <;> rcases hmem v with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inl rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact (T.loopless.irrefl _ huv).elim
          · exact (h2 huv).elim
          · exact Or.inr rfl
          · exact (h2 huv.symm).elim
          · exact (T.loopless.irrefl _ huv).elim⟩
      · have h3' : ¬ T.Adj z x := fun hzx => hnot_tri ⟨not_not.mp h1, not_not.mp h2, hzx⟩
        exact hnstar ⟨y, fun u v huv => by
          rcases hmem u with rfl | rfl | rfl <;> rcases hmem v with rfl | rfl | rfl
          · exact (T.loopless.irrefl _ huv).elim
          · exact Or.inr rfl
          · exact (h3' huv.symm).elim
          · exact Or.inl rfl
          · exact Or.inl rfl
          · exact Or.inl rfl
          · exact (h3' huv).elim
          · exact Or.inr rfl
          · exact (T.loopless.irrefl _ huv).elim⟩
  have hcard4 : Fintype.card V = 4 := by have := Fintype.card_pos (α := V); omega
  -- For |V| = 4, any non-star tree has an edge whose endpoints cover all edges!
  -- Specifically, since |V| = 4 and T is connected and not a star, pick any edge e = (a, b);
  -- if it doesn't cover all edges, there is a disjoint edge (c, d) covering the other 2 vertices;
  -- since T is connected, one of a, b is adjacent to one of c, d, and that connecting edge covers all 4 vertices?
  -- Wait: if (a,b) and (c,d) are disjoint edges and b ~ c, then {b, c} hits EVERY edge (a,b), (b,c), (c,d)!
  have hex_edge : ∃ a b : V, T.Adj a b := by
    have hE3 : T.edgeFinset.card = 3 := by have := hT.card_edgeFinset; omega
    obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < T.edgeFinset.card)
    induction e using Sym2.ind with | _ a b => exact ⟨a, b, mem_edgeFinset.mp he⟩
  obtain ⟨a, b, hab⟩ := hex_edge
  by_cases hcov : ∀ u v : V, T.Adj u v → u = a ∨ v = a ∨ u = b ∨ v = b
  · exact ⟨a, b, hab, hcov⟩
  · push Not at hcov
    obtain ⟨c, d, hcd, hca, hda, hcb, hdb⟩ := hcov
    have hne_ab : a ≠ b := T.ne_of_adj hab
    have hne_cd : c ≠ d := T.ne_of_adj hcd
    have huniv : ({a, b, c, d} : Finset V) = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [Finset.card_insert_of_notMem (by simp [hne_ab, hca.symm, hda.symm]),
        Finset.card_insert_of_notMem (by simp [hcb.symm, hdb.symm]),
        Finset.card_insert_of_notMem (by simp [hne_cd]), Finset.card_singleton, hcard4]
    have hmem : ∀ w : V, w = a ∨ w = b ∨ w = c ∨ w = d := fun w => by
      have : w ∈ ({a, b, c, d} : Finset V) := huniv.symm ▸ Finset.mem_univ w
      simpa [or_assoc] using this
    -- Since T is connected, there is an edge between {a, b} and {c, d}
    have hbridge : ∃ x y : V, (x = a ∨ x = b) ∧ (y = c ∨ y = d) ∧ T.Adj x y := by
      obtain ⟨p⟩ := hT.connected a c
      have hex_k : ∃ k : ℕ, k ≤ p.length ∧ (p.getVert k = c ∨ p.getVert k = d) :=
        ⟨p.length, le_rfl, Or.inl (Walk.getVert_length p)⟩
      let k := Nat.find hex_k
      have hk_spec := Nat.find_spec hex_k
      have hk_pos : 1 ≤ k := by
        by_contra h0; have hk0 : k = 0 := by omega
        have h1 := hk_spec.2; change p.getVert k = c ∨ p.getVert k = d at h1
        rw [hk0, Walk.getVert_zero] at h1
        rcases h1 with h | h
        · exact hca h.symm
        · exact hda h.symm
      have hprev : p.getVert (k - 1) = a ∨ p.getVert (k - 1) = b := by
        rcases hmem (p.getVert (k - 1)) with h | h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact (Nat.find_min hex_k (by omega : k - 1 < k) ⟨by omega, Or.inl h⟩).elim
        · exact (Nat.find_min hex_k (by omega : k - 1 < k) ⟨by omega, Or.inr h⟩).elim
      have hadj : T.Adj (p.getVert (k - 1)) (p.getVert k) := by
        have := p.adj_getVert_succ (show k - 1 < p.length by omega)
        rw [show k - 1 + 1 = k by omega] at this; exact this
      exact ⟨p.getVert (k - 1), p.getVert k, hprev, hk_spec.2, hadj⟩
    obtain ⟨x, y, hx, hy, hxy⟩ := hbridge
    -- The 3 edges {s(a,b), s(c,d), s(x,y)} are all 3 edges of T, and every one of them meets {x, y}!
    refine ⟨x, y, hxy, fun u v huv => ?_⟩
    have hE3 : T.edgeFinset.card = 3 := by have := hT.card_edgeFinset; omega
    let E3 : Finset (Sym2 V) := {s(a, b), s(c, d), s(x, y)}
    have hE3_sub : E3 ⊆ T.edgeFinset := by
      intro e he; simp only [E3, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl <;> rw [mem_edgeFinset]
      · exact hab
      · exact hcd
      · exact hxy
    have hE3_card : E3.card = 3 := by
      dsimp only [E3]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp only [Finset.mem_singleton, Sym2.eq_iff, not_or]
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact ⟨fun ⟨h, _⟩ => hca h, fun ⟨_, h⟩ => hda h⟩
        · exact ⟨fun ⟨h, _⟩ => hca h, fun ⟨_, h⟩ => hda h⟩
        · exact ⟨fun ⟨h, _⟩ => hcb h, fun ⟨_, h⟩ => hdb h⟩
        · exact ⟨fun ⟨h, _⟩ => hcb h, fun ⟨_, h⟩ => hdb h⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, not_or]
        refine ⟨⟨fun ⟨h, _⟩ => hca h.symm, fun ⟨h, _⟩ => hda h.symm⟩, ?_⟩
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact ⟨fun ⟨_, h⟩ => hcb h.symm, fun ⟨h, _⟩ => hca h.symm⟩
        · exact ⟨fun ⟨_, h⟩ => hdb h.symm, fun ⟨h, _⟩ => hda h.symm⟩
        · exact ⟨fun ⟨_, h⟩ => hcb h.symm, fun ⟨h, _⟩ => hca h.symm⟩
        · exact ⟨fun ⟨_, h⟩ => hdb h.symm, fun ⟨h, _⟩ => hda h.symm⟩
    have hE3_eq : E3 = T.edgeFinset := Finset.eq_of_subset_of_card_le hE3_sub (by omega)
    have hmem_e : s(u, v) ∈ E3 := hE3_eq.symm ▸ mem_edgeFinset.mpr huv
    simp only [E3, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hmem_e
    rcases hmem_e with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rcases hx with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
    · rcases hx with rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inl rfl
    · rcases hy with rfl | rfl; exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr rfl))
    · rcases hy with rfl | rfl; exact Or.inr (Or.inr (Or.inr rfl)); exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)

def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
    T.IsTree → 5 ≤ Fintype.card V →
    (¬ ∃ c : V, ∀ u v : V, T.Adj u v → u = c ∨ v = c) →
    (¬ ∃ c₁ c₂ : V, T.Adj c₁ c₂ ∧ ∀ u v : V, T.Adj u v → u = c₁ ∨ v = c₁ ∨ u = c₂ ∨ v = c₂) →
    (∃ a b c : V, a ≠ b ∧ (∀ x, T.Adj a x ↔ x = c) ∧ (∀ x, T.Adj b x ↔ x = c)) →
    ∃ D : Digraph V, D.IsOrientation T ∧
      ∀ {W : Type} [Fintype W] [DecidableEq W] [Nonempty W] (G : Digraph W) [DecidableRel G.Adj],
        G.IsTournament → Digraph.homDensity D G ≤ (1 / 2 : ℝ) ^ T.edgeFinset.card

def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
    T.IsTree → 5 ≤ Fintype.card V →
    (¬ ∃ c : V, ∀ u v : V, T.Adj u v → u = c ∨ v = c) →
    (¬ ∃ c₁ c₂ : V, T.Adj c₁ c₂ ∧ ∀ u v : V, T.Adj u v → u = c₁ ∨ v = c₁ ∨ u = c₂ ∨ v = c₂) →
    (∀ a b c : V, a ≠ b → (∀ x, T.Adj a x ↔ x = c) → ¬ (∀ x, T.Adj b x ↔ x = c)) →
    ∃ D : Digraph V, D.IsOrientation T ∧
      ∀ {W : Type} [Fintype W] [DecidableEq W] [Nonempty W] (G : Digraph W) [DecidableRel G.Adj],
        G.IsTournament → Digraph.homDensity D G ≤ (1 / 2 : ℝ) ^ T.edgeFinset.card

theorem main : H1 → H2 →
    OMA.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_R1.H2 := by
  intro h1 h2 V _ _ T _ hT hnstar
  by_cases hds : ∃ c₁ c₂ : V, T.Adj c₁ c₂ ∧ ∀ u v : V, T.Adj u v → u = c₁ ∨ v = c₁ ∨ u = c₂ ∨ v = c₂
  · obtain ⟨c₁, c₂, hc_adj, hcov⟩ := hds
    exact double_star_anti_sidorenko T hT c₁ c₂ hc_adj hcov
  · have h5 : 5 ≤ Fintype.card V := by
      by_contra hlt
      exact hds (small_non_star_is_double_star T hT hnstar (by omega))
    by_cases hch : ∃ a b c : V, a ≠ b ∧ (∀ x, T.Adj a x ↔ x = c) ∧ (∀ x, T.Adj b x ↔ x = c)
    · exact h1 T hT h5 hnstar hds hch
    · exact h2 T hT h5 hnstar hds (fun a b c hab ha hb => hch ⟨a, b, c, hab, ha, hb⟩)

end OMA.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_R1_H2_R1
