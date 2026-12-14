import OMAReductions.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R1
import Mathlib

-- Reduction LatinTableau.SimpleGraph.LatinTableauConjecture.R1.H2.R2 of step LatinTableau.SimpleGraph.LatinTableauConjecture.R1.H2
-- Credit: @ChenEdward18

/-!
Reduction LatinTableau.SimpleGraph.LatinTableauConjecture.R1.H2.R2:
complete resolution of all non-rectangular Young diagrams with exactly two distinct positive
row lengths (arbitrary L-shapes, not requiring the wide condition, subsuming hooks and all
diagrams with at most 2 rows or at most 2 columns), reducing R1.H2 to diagrams with at least
three distinct positive row lengths.

What is proved completely inside this file (zero sorry, standard axioms only):
1. `cdsColorable_of_coloring_bound`: sufficient criterion for CDS-colorability from a proper
   coloring matching upper bounds on all k-unions of independent sets.
2. `cdsColorable_of_transpose`: transpose invariance of CDS-colorability for Young diagrams.
3. `ncard_iUnion_le_cut`: general nested min-cut upper bound for any k independent sets.
4. `exists_regular_matrix_decomp`: König / Birkhoff decomposition of any d-regular m × m
   nonnegative integer matrix into d permutations via Mathlib's Hall marriage theorem.
5. `cdsColorable_of_lshape`: every Young diagram with exactly two distinct positive row lengths
   (1 ≤ r₁, 1 ≤ r₂, 1 ≤ c₂ < c₁) is CDS-colorable.

Remaining open split of R1.H2 (every remaining diagram has at least three distinct positive row
lengths, automatically containing (1, 1), (2, 0), and (0, 2)):
- H1: Young diagrams with exactly three distinct positive row lengths.
- H2: Young diagrams with at least four distinct positive row lengths.
-/

namespace OMA.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R1_H2_R2

open SimpleGraph BigOperators

/- ### 1. General Young-diagram and CDS-colorability lemmas -/

private theorem adj_iff (μ : YoungDiagram) (x y : μ.Cell) :
    μ.toSimpleGraph.Adj x y ↔ x ≠ y ∧ (x.val.1 = y.val.1 ∨ x.val.2 = y.val.2) := by
  change (x ≠ y ∧ ((x.val.1 = y.val.1 ∨ x.val.2 = y.val.2) ∨
    (y.val.1 = x.val.1 ∨ y.val.2 = x.val.2))) ↔ _
  grind

theorem cdsColorable_of_coloring_bound (μ : YoungDiagram)
    (C : μ.toSimpleGraph.Coloring ℕ)
    (hupper : ∀ (k : ℕ) (f : Fin k → Set μ.Cell),
      (∀ i, μ.toSimpleGraph.IsIndepSet (f i)) →
      (⋃ i, f i).ncard ≤ ∑ i < k, (C.colorClass i).ncard) :
    μ.toSimpleGraph.CDSColorable := by
  classical
  refine ⟨C, fun k => ?_⟩
  let sizes : Set ℕ :=
    {n | ∃ f : Fin k → Set μ.Cell, (∀ i, μ.toSimpleGraph.IsIndepSet (f i)) ∧ (⋃ i, f i).ncard = n}
  have hbound : BddAbove sizes := ⟨Fintype.card μ.Cell, by
    rintro n ⟨f, _, rfl⟩
    calc
      (⋃ i, f i).ncard ≤ (Set.univ : Set μ.Cell).ncard := Set.ncard_le_ncard (Set.subset_univ _)
      _ = Fintype.card μ.Cell := by simp⟩
  change _ = sSup sizes
  apply le_antisymm
  · apply le_csSup hbound
    refine ⟨fun i => C.colorClass i.val, fun i => C.isIndepSet_colorClass _, ?_⟩
    rw [Set.ncard_iUnion_of_finite (fun _ => Set.toFinite _) (by
      intro i j hij
      refine Set.disjoint_left.mpr fun x hx hy => hij (Fin.ext (hx.symm.trans hy)))]
    rw [finsum_eq_sum_of_fintype, Nat.Iio_eq_range]
    exact Fin.sum_univ_eq_sum_range (fun i => (C.colorClass i).ncard) k
  · apply csSup_le
    · exact ⟨0, fun _ => ∅, by simp⟩
    · rintro n ⟨f, hf, rfl⟩
      exact hupper k f hf

theorem cdsColorable_of_transpose (μ : YoungDiagram)
    (h : μ.transpose.toSimpleGraph.CDSColorable) :
    μ.toSimpleGraph.CDSColorable := by
  classical
  obtain ⟨C', hC'⟩ := h
  let e : μ.Cell ≃ μ.transpose.Cell :=
    { toFun := fun x => ⟨x.val.swap, by
        simpa [YoungDiagram.mem_transpose] using x.property⟩
      invFun := fun y => ⟨y.val.swap, by
        have hy := y.property
        simpa [YoungDiagram.mem_transpose] using hy⟩
      left_inv := fun x => Subtype.ext (Prod.swap_swap x.val)
      right_inv := fun y => Subtype.ext (Prod.swap_swap y.val) }
  have hAdj : ∀ x y : μ.Cell, μ.toSimpleGraph.Adj x y ↔ μ.transpose.toSimpleGraph.Adj (e x) (e y) := by
    intro x y
    rw [adj_iff, adj_iff]
    have hne : x ≠ y ↔ e x ≠ e y := e.injective.ne_iff.symm
    have h1 : (e x).val.1 = x.val.2 := rfl
    have h2 : (e x).val.2 = x.val.1 := rfl
    have h3 : (e y).val.1 = y.val.2 := rfl
    have h4 : (e y).val.2 = y.val.1 := rfl
    rw [hne, h1, h2, h3, h4, or_comm]
  let C : μ.toSimpleGraph.Coloring ℕ := Coloring.mk (fun x => C' (e x)) (by
    intro x y hxy
    exact C'.valid ((hAdj x y).mp hxy))
  have hclass (i : ℕ) : (C.colorClass i).ncard = (C'.colorClass i).ncard := by
    have himg : e '' (C.colorClass i) = C'.colorClass i := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hx
      · intro hy
        exact ⟨e.symm y, by change C' (e (e.symm y)) = i; rw [e.apply_symm_apply]; exact hy, e.apply_symm_apply y⟩
    rw [← himg, Set.ncard_image_of_injective _ e.injective]
  refine cdsColorable_of_coloring_bound μ C fun k f hf => ?_
  have hsum : (∑ i < k, (C.colorClass i).ncard) = (∑ i < k, (C'.colorClass i).ncard) :=
    Finset.sum_congr rfl fun i _ => hclass i
  rw [hsum, hC' k]
  let g : Fin k → Set μ.transpose.Cell := fun i => e '' (f i)
  have hg : ∀ i, μ.transpose.toSimpleGraph.IsIndepSet (g i) := by
    intro i u hu v hv huv
    rcases hu with ⟨x, hx, rfl⟩
    rcases hv with ⟨y, hy, rfl⟩
    intro hadj
    exact hf i hx hy (fun hxy => huv (congrArg e hxy)) ((hAdj x y).mpr hadj)
  have hunion : (⋃ i, g i) = e '' (⋃ i, f i) := by
    ext y
    simp [g]
  have hbound : BddAbove {n | ∃ f' : Fin k → Set μ.transpose.Cell,
      (∀ i, μ.transpose.toSimpleGraph.IsIndepSet (f' i)) ∧ (⋃ i, f' i).ncard = n} :=
    ⟨Fintype.card μ.transpose.Cell, by
      rintro n ⟨f', _, rfl⟩
      calc
        (⋃ i, f' i).ncard ≤ (Set.univ : Set μ.transpose.Cell).ncard := Set.ncard_le_ncard (Set.subset_univ _)
        _ = Fintype.card μ.transpose.Cell := by simp⟩
  have hcard : (⋃ i, g i).ncard = (⋃ i, f i).ncard := by
    rw [hunion, Set.ncard_image_of_injective _ e.injective]
  rw [← hcard]
  exact le_csSup hbound ⟨g, hg, rfl⟩

theorem ncard_iUnion_le_cut (μ : YoungDiagram) (a b k : ℕ)
    (f : Fin k → Set μ.Cell) (hf : ∀ i, μ.toSimpleGraph.IsIndepSet (f i)) :
    (⋃ i, f i).ncard ≤ k * (a + b) + {x : μ.Cell | a ≤ x.val.1 ∧ b ≤ x.val.2}.ncard := by
  classical
  let R : Set μ.Cell := {x | x.val.1 < a}
  let L : Set μ.Cell := {x | x.val.2 < b}
  let T : Set μ.Cell := {x | a ≤ x.val.1 ∧ b ≤ x.val.2}
  have hsub : (⋃ i, f i) ⊆ ((⋃ i, f i ∩ R) ∪ (⋃ i, f i ∩ L)) ∪ T := by
    intro x hx
    by_cases ha : x.val.1 < a
    · rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
      exact Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨i, hi, ha⟩))
    · by_cases hb : x.val.2 < b
      · rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
        exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨i, hi, hb⟩))
      · exact Or.inr ⟨by omega, by omega⟩
  have hR (i : Fin k) : (f i ∩ R).ncard ≤ a := by
    have hmap : ∀ x ∈ f i ∩ R, x.val.1 ∈ (Finset.range a : Set ℕ) := fun x hx => by
      simpa [Finset.mem_coe, Finset.mem_range, R] using hx.2
    have hinj : Set.InjOn (fun x : μ.Cell => x.val.1) (f i ∩ R) := by
      intro x hx y hy hxy
      by_contra hne
      exact hf i hx.1 hy.1 hne ((adj_iff μ x y).mpr ⟨hne, Or.inl hxy⟩)
    calc
      (f i ∩ R).ncard ≤ (Finset.range a : Set ℕ).ncard :=
        Set.ncard_le_ncard_of_injOn (fun x : μ.Cell => x.val.1) hmap hinj (Set.toFinite _)
      _ = a := by simp
  have hL (i : Fin k) : (f i ∩ L).ncard ≤ b := by
    have hmap : ∀ x ∈ f i ∩ L, x.val.2 ∈ (Finset.range b : Set ℕ) := fun x hx => by
      simpa [Finset.mem_coe, Finset.mem_range, L] using hx.2
    have hinj : Set.InjOn (fun x : μ.Cell => x.val.2) (f i ∩ L) := by
      intro x hx y hy hxy
      by_contra hne
      exact hf i hx.1 hy.1 hne ((adj_iff μ x y).mpr ⟨hne, Or.inr hxy⟩)
    calc
      (f i ∩ L).ncard ≤ (Finset.range b : Set ℕ).ncard :=
        Set.ncard_le_ncard_of_injOn (fun x : μ.Cell => x.val.2) hmap hinj (Set.toFinite _)
      _ = b := by simp
  have hUR : (⋃ i, f i ∩ R).ncard ≤ k * a := by
    calc
      (⋃ i, f i ∩ R).ncard ≤ ∑ i : Fin k, (f i ∩ R).ncard := Set.ncard_iUnion_le_of_fintype _
      _ ≤ ∑ _i : Fin k, a := Finset.sum_le_sum fun i _ => hR i
      _ = k * a := by simp
  have hUL : (⋃ i, f i ∩ L).ncard ≤ k * b := by
    calc
      (⋃ i, f i ∩ L).ncard ≤ ∑ i : Fin k, (f i ∩ L).ncard := Set.ncard_iUnion_le_of_fintype _
      _ ≤ ∑ _i : Fin k, b := Finset.sum_le_sum fun i _ => hL i
      _ = k * b := by simp
  calc
    (⋃ i, f i).ncard ≤ (((⋃ i, f i ∩ R) ∪ (⋃ i, f i ∩ L)) ∪ T).ncard :=
      Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ ((⋃ i, f i ∩ R) ∪ (⋃ i, f i ∩ L)).ncard + T.ncard := Set.ncard_union_le _ _
    _ ≤ ((⋃ i, f i ∩ R).ncard + (⋃ i, f i ∩ L).ncard) + T.ncard := by
      have := Set.ncard_union_le (⋃ i, f i ∩ R) (⋃ i, f i ∩ L)
      omega
    _ ≤ (k * a + k * b) + T.ncard := by omega
    _ = k * (a + b) + T.ncard := by ring

/- ### 2. Combinatorial building blocks (König via Hall, cyclic weights, greedy top-up) -/

theorem exists_regular_matrix_decomp {m d : ℕ} (M : Fin m → Fin m → ℕ)
    (hrow : ∀ i : Fin m, ∑ j : Fin m, M i j = d)
    (hcol : ∀ j : Fin m, ∑ i : Fin m, M i j = d) :
    ∃ σ : Fin d → Equiv.Perm (Fin m),
      ∀ i j : Fin m, (Finset.univ.filter (fun c : Fin d => σ c i = j)).card = M i j := by
  classical
  induction d generalizing M with
  | zero =>
    refine ⟨Fin.elim0, fun i j => ?_⟩
    have h0 : M i j = 0 := by
      have hsum := hrow i
      exact (Finset.sum_eq_zero_iff.mp hsum) j (Finset.mem_univ j)
    simp [h0]
  | succ d ih =>
    let t : Fin m → Finset (Fin m) := fun i => Finset.univ.filter (fun j => 0 < M i j)
    have hHall : ∀ s : Finset (Fin m), s.card ≤ (s.biUnion t).card := by
      intro s
      have hmul : (d + 1) * s.card ≤ (d + 1) * (s.biUnion t).card := by
        calc
          (d + 1) * s.card = ∑ _i ∈ s, (d + 1) := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ = ∑ i ∈ s, ∑ j : Fin m, M i j :=
            Finset.sum_congr rfl fun i _ => (hrow i).symm
          _ = ∑ i ∈ s, ∑ j ∈ s.biUnion t, M i j := by
            refine Finset.sum_congr rfl fun i hi => ?_
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
            by_contra hne
            apply hj
            exact Finset.mem_biUnion.mpr
              ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne⟩⟩
          _ = ∑ j ∈ s.biUnion t, ∑ i ∈ s, M i j := Finset.sum_comm
          _ ≤ ∑ j ∈ s.biUnion t, ∑ i : Fin m, M i j :=
            Finset.sum_le_sum fun j _ =>
              Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
          _ = ∑ _j ∈ s.biUnion t, (d + 1) :=
            Finset.sum_congr rfl fun j _ => hcol j
          _ = (d + 1) * (s.biUnion t).card := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
      exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos d)
    obtain ⟨f, hf_inj, hf_mem⟩ :=
      (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hHall
    let π : Equiv.Perm (Fin m) :=
      Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    have hπ_pos : ∀ i : Fin m, 1 ≤ M i (π i) := fun i => by
      have hmem : π i ∈ t i := hf_mem i
      exact Nat.succ_le_of_lt (by simpa [t, Finset.mem_filter] using hmem)
    let M' : Fin m → Fin m → ℕ := fun i j => if π i = j then M i j - 1 else M i j
    have hrow' : ∀ i : Fin m, ∑ j : Fin m, M' i j = d := by
      intro i
      have hsplit : ∑ j : Fin m, M i j = ∑ j : Fin m, (M' i j + if π i = j then 1 else 0) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [M']
        split_ifs with h
        · subst h; have := hπ_pos i; omega
        · omega
      rw [Finset.sum_add_distrib] at hsplit
      have h1 : (∑ j : Fin m, if π i = j then (1 : ℕ) else 0) = 1 := by simp
      rw [hrow i, h1] at hsplit
      omega
    have hcol' : ∀ j : Fin m, ∑ i : Fin m, M' i j = d := by
      intro j
      have hsplit : ∑ i : Fin m, M i j = ∑ i : Fin m, (M' i j + if π i = j then 1 else 0) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [M']
        split_ifs with h
        · subst h; have := hπ_pos i; omega
        · omega
      rw [Finset.sum_add_distrib] at hsplit
      have h1 : (∑ i : Fin m, if π i = j then (1 : ℕ) else 0) = 1 := by
        have hiff : ∀ i : Fin m, (π i = j) ↔ (i = π.symm j) := fun i =>
          ⟨fun h => by rw [← h, Equiv.symm_apply_apply],
           fun h => by rw [h, Equiv.apply_symm_apply]⟩
        simp only [hiff]
        simp
      rw [hcol j, h1] at hsplit
      omega
    obtain ⟨σ', hσ'⟩ := ih M' hrow' hcol'
    refine ⟨Fin.cons π σ', fun i j => ?_⟩
    rw [Finset.card_filter, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [← Finset.card_filter, hσ' i j]
    simp only [M']
    split_ifs with h
    · subst h; have := hπ_pos i; omega
    · omega

private theorem mod_add_inj_nat {P j₁ j₂ k : ℕ} (h1 : j₁ < k) (h2 : j₂ < k)
    (h : (P + j₁) % k = (P + j₂) % k) : j₁ = j₂ := by
  have hk : 0 < k := by omega
  have hP : P % k < k := Nat.mod_lt P hk
  have heq : (P % k + j₁) % k = (P % k + j₂) % k := by
    simpa [Nat.add_mod, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] using h
  have hsimp (a : ℕ) (ha : a < k) :
      (P % k + a) % k = if P % k + a < k then P % k + a else P % k + a - k := by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hsimp j₁ h1, hsimp j₂ h2] at heq
  split_ifs at heq <;> omega

private theorem card_filter_range_add (a b : ℕ) (Q : ℕ → Prop) [DecidablePred Q] :
    ((Finset.range (a + b)).filter Q).card =
      ((Finset.range a).filter Q).card +
        ((Finset.range b).filter (fun j => Q (a + j))).card := by
  have hunion :
      (Finset.range (a + b)).filter Q =
        (Finset.range a).filter Q ∪
          ((Finset.range b).filter (fun j => Q (a + j))).image (a + ·) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hx, hQx⟩
      by_cases hlt : x < a
      · exact Or.inl ⟨hlt, hQx⟩
      · exact Or.inr ⟨x - a, ⟨by omega, by rwa [Nat.add_sub_cancel' (by omega)]⟩, by omega⟩
    · rintro (⟨hlt, hQx⟩ | ⟨j, ⟨hj, hQj⟩, rfl⟩)
      · exact ⟨by omega, hQx⟩
      · exact ⟨by omega, hQj⟩
  have hdisj :
      Disjoint ((Finset.range a).filter Q)
        (((Finset.range b).filter (fun j => Q (a + j))).image (a + ·)) := by
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    simp only [Finset.mem_filter, Finset.mem_range] at hx
    simp only [Finset.mem_image] at hy
    rcases hy with ⟨j, _, rfl⟩
    omega
  rw [hunion, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)]

private theorem card_filter_mod_mul {k s r : ℕ} (hr : r < k) :
    ((Finset.range (k * s)).filter (fun x => x % k = r)).card = s := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hmul : k * (s + 1) = k * s + k := by ring
    rw [hmul, card_filter_range_add, ih]
    have hblock : ((Finset.range k).filter (fun j => (k * s + j) % k = r)).card = 1 := by
      have heq : (Finset.range k).filter (fun j => (k * s + j) % k = r) = {r} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · rintro ⟨hj, hmod⟩
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj] at hmod
          exact hmod
        · rintro rfl
          exact ⟨hr, by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]⟩
      rw [heq, Finset.card_singleton]
    rw [hblock]

private theorem exists_cyclic_weight (k n s : ℕ) (hk : 0 < k) (f : ℕ → ℕ)
    (hsum : ∑ t ∈ Finset.range n, f t = k * s) :
    ∃ W : ℕ → ℕ → ℕ,
      (∀ t r, f t ≤ k → W t r ≤ 1) ∧
      (∀ t, ∑ r ∈ Finset.range k, W t r = f t) ∧
      (∀ r, r < k → ∑ t ∈ Finset.range n, W t r = s) := by
  let psum : ℕ → ℕ := fun i => ∑ u ∈ Finset.range i, f u
  let W : ℕ → ℕ → ℕ := fun t r =>
    ((Finset.range (f t)).filter (fun j => (psum t + j) % k = r)).card
  refine ⟨W, ?_, ?_, ?_⟩
  · intro t r hf
    refine Finset.card_le_one.mpr ?_
    intro j₁ hj₁ j₂ hj₂
    simp only [Finset.mem_filter, Finset.mem_range] at hj₁ hj₂
    exact mod_add_inj_nat (by omega) (by omega) (hj₁.2.trans hj₂.2.symm)
  · intro t
    rw [← Finset.card_range (f t)]
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun j => (psum t + j) % k)
      (t := Finset.range k)
      (fun j _ => Finset.mem_range.mpr (Nat.mod_lt _ hk))]
  · intro r hr
    have hrange : ∀ m : ℕ, ∑ t ∈ Finset.range m, W t r =
        ((Finset.range (psum m)).filter (fun x => x % k = r)).card := by
      intro m
      induction m with
      | zero => simp [psum]
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        have hps : psum (m + 1) = psum m + f m := Finset.sum_range_succ f m
        rw [hps, card_filter_range_add]
    rw [hrange n]
    change ((Finset.range (∑ t ∈ Finset.range n, f t)).filter (fun x => x % k = r)).card = s
    rw [hsum]
    exact card_filter_mod_mul hr

private theorem exists_top_up {m : ℕ} (L : Fin m → ℕ) (cap Δ : ℕ)
    (hL : ∀ t, L t ≤ cap) (hΔ : ∑ t : Fin m, L t + Δ ≤ m * cap) :
    ∃ b : Fin m → ℕ, (∀ t, L t ≤ b t ∧ b t ≤ cap) ∧ ∑ t : Fin m, b t = ∑ t : Fin m, L t + Δ := by
  classical
  induction Δ with
  | zero =>
    exact ⟨L, fun t => ⟨le_rfl, hL t⟩, by simp⟩
  | succ Δ ih =>
    obtain ⟨b₀, hb₀, hsum₀⟩ := ih (by omega)
    have hlt : ∑ t : Fin m, b₀ t < ∑ _t : Fin m, cap := by
      rw [hsum₀, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      omega
    obtain ⟨t₀, _, ht₀⟩ := Finset.exists_lt_of_sum_lt hlt
    let b : Fin m → ℕ := fun t => if t = t₀ then b₀ t + 1 else b₀ t
    refine ⟨b, fun t => ?_, ?_⟩
    · simp only [b]
      split_ifs with h
      · subst h; exact ⟨by have := (hb₀ t).1; omega, by omega⟩
      · exact hb₀ t
    · have hstep : ∑ t : Fin m, b t = ∑ t : Fin m, b₀ t + 1 := by
        have hsplit : ∑ t : Fin m, b t = ∑ t : Fin m, (b₀ t + if t = t₀ then 1 else 0) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          simp only [b]
          split_ifs <;> omega
        rw [hsplit, Finset.sum_add_distrib]
        simp
      omega

private theorem filter_range_eq_range_card {m : ℕ} (P : ℕ → Prop) [DecidablePred P]
    (hdown : ∀ u t, u < t → t < m → P t → P u) :
    (Finset.range m).filter P = Finset.range ((Finset.range m).filter P).card := by
  set S := (Finset.range m).filter P
  have hsub : S ⊆ Finset.range S.card := by
    intro x hx
    rw [Finset.mem_range]
    by_contra hge
    have hle : S.card ≤ x := by omega
    have hxm : x < m := (Finset.mem_range.mp (Finset.mem_filter.mp hx).1)
    have hPx : P x := (Finset.mem_filter.mp hx).2
    have hsub2 : Finset.range (x + 1) ⊆ S := by
      intro u hu
      have hux : u ≤ x := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      by_cases heq : u = x
      · rwa [heq]
      · exact hdown u x (by omega) hxm hPx
    have hcard := Finset.card_le_card hsub2
    rw [Finset.card_range] at hcard
    omega
  exact Finset.eq_of_subset_of_card_le hsub (by simp)

/- ### 3. Complete two-row-length (L-shape) CDS-colorability theorem -/

private theorem cdsColorable_of_lshape_le (μ : YoungDiagram)
    (r₁ r₂ c₂ w : ℕ) (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (hc₂ : 1 ≤ c₂) (hw : 1 ≤ w)
    (hRC : r₁ + r₂ ≤ c₂ + w)
    (hμ : ∀ p : ℕ × ℕ, p ∈ μ ↔
      (p.1 < r₁ ∧ p.2 < c₂ + w) ∨ (r₁ ≤ p.1 ∧ p.1 < r₁ + r₂ ∧ p.2 < c₂)) :
    μ.toSimpleGraph.CDSColorable := by
  classical
  let R : ℕ := r₁ + r₂
  let m : ℕ := c₂ + w
  let p : ℕ := min c₂ r₂
  have hm_pos : 0 < m := by omega
  -- Cumulative coverage target F k = k * r₁ + D k
  let F : ℕ → ℕ := fun k =>
    min (k * (r₁ + p)) (min (k * c₂ + r₁ * w) (k * r₁ + r₂ * c₂))
  let D : ℕ → ℕ := fun k => F k - k * r₁
  let d : ℕ → ℕ := fun t => D (t + 1) - D t
  -- Basic arithmetic inequalities for F, D, d
  have hmid_ge_right : ∀ k, k ≤ m → r₁ ≥ c₂ → k * r₁ + r₂ * c₂ ≤ k * c₂ + r₁ * w := by
    intro k hk hge
    have hk' : k ≤ c₂ + w := hk
    have h1 : r₁ + r₂ ≤ c₂ + w := hRC
    zify at hk' h1 hge ⊢
    nlinarith
  have hF_ge : ∀ k, k ≤ m → k * r₁ ≤ F k := by
    intro k hk
    refine le_min ?_ (le_min ?_ ?_)
    · exact Nat.mul_le_mul_left k (Nat.le_add_right r₁ p)
    · by_cases hge : c₂ ≤ r₁
      · have := hmid_ge_right k hk hge; omega
      · have hlt : r₁ ≤ c₂ := by omega
        have := Nat.mul_le_mul_left k hlt
        omega
    · exact Nat.le_add_right _ _
  have hD_add : ∀ k, k ≤ m → k * r₁ + D k = F k := fun k hk => by
    have := hF_ge k hk
    dsimp only [D]
    omega
  have hD_zero : D 0 = 0 := by simp [D, F]
  have hD_m : D m = r₂ * c₂ := by
    have hFm : F m = m * r₁ + r₂ * c₂ := by
      have h1 : m * r₁ + r₂ * c₂ ≤ m * (r₁ + p) := by
        have hmp : r₂ * c₂ ≤ m * p := by
          by_cases hcr : c₂ ≤ r₂
          · have hp : p = c₂ := min_eq_left hcr
            rw [hp]
            have : r₂ ≤ m := by omega
            exact Nat.mul_le_mul_right c₂ this
          · have hp : p = r₂ := min_eq_right (by omega)
            rw [hp]
            have : c₂ ≤ m := by omega
            calc
              r₂ * c₂ = c₂ * r₂ := mul_comm _ _
              _ ≤ m * r₂ := Nat.mul_le_mul_right r₂ this
        calc
          m * r₁ + r₂ * c₂ ≤ m * r₁ + m * p := Nat.add_le_add_left hmp _
          _ = m * (r₁ + p) := (Nat.mul_add m r₁ p).symm
      have h2 : m * r₁ + r₂ * c₂ ≤ m * c₂ + r₁ * w := by
        have hRle : R ≤ m := hRC
        calc
          m * r₁ + r₂ * c₂ = (c₂ + w) * r₁ + r₂ * c₂ := rfl
          _ = (r₁ + r₂) * c₂ + r₁ * w := by ring
          _ ≤ m * c₂ + r₁ * w := Nat.add_le_add_right (Nat.mul_le_mul_right c₂ hRle) _
      dsimp only [F]
      have hmin2 : min (m * c₂ + r₁ * w) (m * r₁ + r₂ * c₂) = m * r₁ + r₂ * c₂ := min_eq_right h2
      rw [hmin2, min_eq_right h1]
    dsimp only [D]
    rw [hFm]
    omega
  have hD_mono : ∀ t, t < m → D t ≤ D (t + 1) := by
    intro t ht
    have hstep : F t + r₁ ≤ F (t + 1) := by
      have hFt1 : F t ≤ t * (r₁ + p) := min_le_left _ _
      have hFt2 : F t ≤ t * c₂ + r₁ * w := le_trans (min_le_right _ _) (min_le_left _ _)
      have hFt3 : F t ≤ t * r₁ + r₂ * c₂ := le_trans (min_le_right _ _) (min_le_right _ _)
      refine le_min ?_ (le_min ?_ ?_)
      · calc
          F t + r₁ ≤ t * (r₁ + p) + r₁ := Nat.add_le_add_right hFt1 _
          _ ≤ t * (r₁ + p) + (r₁ + p) := Nat.add_le_add_left (Nat.le_add_right _ _) _
          _ = (t + 1) * (r₁ + p) := by ring
      · by_cases hge : c₂ ≤ r₁
        · have hmid := hmid_ge_right (t + 1) (by omega) hge
          calc
            F t + r₁ ≤ (t * r₁ + r₂ * c₂) + r₁ := Nat.add_le_add_right hFt3 _
            _ = (t + 1) * r₁ + r₂ * c₂ := by ring
            _ ≤ (t + 1) * c₂ + r₁ * w := hmid
        · calc
            F t + r₁ ≤ (t * c₂ + r₁ * w) + c₂ := by omega
            _ = (t + 1) * c₂ + r₁ * w := by ring
      · calc
          F t + r₁ ≤ (t * r₁ + r₂ * c₂) + r₁ := Nat.add_le_add_right hFt3 _
          _ = (t + 1) * r₁ + r₂ * c₂ := by ring
    have h1 := hD_add t (by omega)
    have h2 := hD_add (t + 1) (by omega)
    have hr_mul : (t + 1) * r₁ = t * r₁ + r₁ := by ring
    omega
  have hd_le_p : ∀ t, t < m → d t ≤ p := by
    intro t ht
    have hstep : F (t + 1) ≤ F t + r₁ + p := by
      rcases min_choice (t * (r₁ + p)) (min (t * c₂ + r₁ * w) (t * r₁ + r₂ * c₂)) with hA | hBC
      · have hFt : F t = t * (r₁ + p) := hA
        have hle : F (t + 1) ≤ (t + 1) * (r₁ + p) := min_le_left _ _
        have hexp : (t + 1) * (r₁ + p) = t * (r₁ + p) + r₁ + p := by ring
        omega
      · rcases min_choice (t * c₂ + r₁ * w) (t * r₁ + r₂ * c₂) with hB | hC
        · have hFt : F t = t * c₂ + r₁ * w := hBC.trans hB
          have hFt_le : t * c₂ + r₁ * w ≤ t * (r₁ + p) := by
            rw [← hFt]; exact min_le_left _ _
          have ht_pos : 0 < t := by
            by_contra h0
            have ht0 : t = 0 := by omega
            subst ht0
            simp only [zero_mul, zero_add] at hFt_le
            have : 1 ≤ r₁ * w := Nat.mul_pos hr₁ hw
            omega
          have hc2_lt : c₂ ≤ r₁ + p := by
            by_contra hgt
            have : t * (r₁ + p) < t * c₂ := Nat.mul_lt_mul_of_pos_left (by omega) ht_pos
            omega
          have hle : F (t + 1) ≤ (t + 1) * c₂ + r₁ * w :=
            le_trans (min_le_right _ _) (min_le_left _ _)
          have hexp : (t + 1) * c₂ + r₁ * w = (t * c₂ + r₁ * w) + c₂ := by ring
          omega
        · have hFt : F t = t * r₁ + r₂ * c₂ := hBC.trans hC
          have hle : F (t + 1) ≤ (t + 1) * r₁ + r₂ * c₂ :=
            le_trans (min_le_right _ _) (min_le_right _ _)
          have hexp : (t + 1) * r₁ + r₂ * c₂ = (t * r₁ + r₂ * c₂) + r₁ := by ring
          omega
    have h1 := hD_add t (by omega)
    have h2 := hD_add (t + 1) (by omega)
    have hmono := hD_mono t ht
    have hr_mul : (t + 1) * r₁ = t * r₁ + r₁ := by ring
    dsimp only [d]
    omega
  have hd_anti : ∀ t, t + 1 < m → d (t + 1) ≤ d t := by
    intro t ht
    have hconc : F t + F (t + 2) ≤ 2 * F (t + 1) := by
      rcases min_choice ((t + 1) * (r₁ + p))
          (min ((t + 1) * c₂ + r₁ * w) ((t + 1) * r₁ + r₂ * c₂)) with hA | hBC
      · have h1 : F t ≤ t * (r₁ + p) := min_le_left _ _
        have h2 : F (t + 2) ≤ (t + 2) * (r₁ + p) := min_le_left _ _
        have hlin : t * (r₁ + p) + (t + 2) * (r₁ + p) = 2 * ((t + 1) * (r₁ + p)) := by ring
        have hEq : F (t + 1) = (t + 1) * (r₁ + p) := hA
        omega
      · rcases min_choice ((t + 1) * c₂ + r₁ * w) ((t + 1) * r₁ + r₂ * c₂) with hB | hC
        · have h1 : F t ≤ t * c₂ + r₁ * w := le_trans (min_le_right _ _) (min_le_left _ _)
          have h2 : F (t + 2) ≤ (t + 2) * c₂ + r₁ * w :=
            le_trans (min_le_right _ _) (min_le_left _ _)
          have hlin : (t * c₂ + r₁ * w) + ((t + 2) * c₂ + r₁ * w) =
              2 * ((t + 1) * c₂ + r₁ * w) := by ring
          have hEq : F (t + 1) = (t + 1) * c₂ + r₁ * w := hBC.trans hB
          omega
        · have h1 : F t ≤ t * r₁ + r₂ * c₂ := le_trans (min_le_right _ _) (min_le_right _ _)
          have h2 : F (t + 2) ≤ (t + 2) * r₁ + r₂ * c₂ :=
            le_trans (min_le_right _ _) (min_le_right _ _)
          have hlin : (t * r₁ + r₂ * c₂) + ((t + 2) * r₁ + r₂ * c₂) =
              2 * ((t + 1) * r₁ + r₂ * c₂) := by ring
          have hEq : F (t + 1) = (t + 1) * r₁ + r₂ * c₂ := hBC.trans hC
          omega
    have h0 := hD_add t (by omega)
    have h1 := hD_add (t + 1) (by omega)
    have h2 := hD_add (t + 2) (by omega)
    have hm1 := hD_mono t (by omega)
    have hm2 : D (t + 1) ≤ D (t + 2) := hD_mono (t + 1) ht
    have hlin : t * r₁ + (t + 2) * r₁ = 2 * ((t + 1) * r₁) := by ring
    change D (t + 2) - D (t + 1) ≤ D (t + 1) - D t
    omega
  have hd_anti_le : ∀ u t, u ≤ t → t < m → d t ≤ d u := by
    intro u t hut htm
    induction t with
    | zero =>
      have : u = 0 := by omega
      subst this; exact le_rfl
    | succ t ih =>
      by_cases heq : u = t + 1
      · subst heq; exact le_rfl
      · exact le_trans (hd_anti t htm) (ih (by omega) (by omega))
  have hsum_d : ∀ k, k ≤ m → ∑ t ∈ Finset.range k, d t = D k := by
    intro k hk
    induction k with
    | zero => simp [hD_zero]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih (by omega)]
      have hm := hD_mono k (by omega)
      dsimp only [d]
      omega
  -- Target multiplicities L_t, b_t, a_t, e_t
  let L : Fin m → ℕ := fun t => d t.val + r₁ - c₂
  let cap : ℕ := min r₁ w
  have hL_le_cap : ∀ t : Fin m, L t ≤ cap := by
    intro t
    have hdp : d t.val ≤ p := hd_le_p t.val t.isLt
    have h1 : d t.val ≤ c₂ := le_trans hdp (min_le_left _ _)
    have h2 : d t.val ≤ r₂ := le_trans hdp (min_le_right _ _)
    dsimp only [L, cap]
    omega
  have hL_sum_le : ∑ t : Fin m, L t ≤ r₁ * w := by
    rw [Fin.sum_univ_eq_sum_range (fun t => d t + r₁ - c₂) m]
    set S := (Finset.range m).filter (fun t => c₂ < d t + r₁)
    let k₀ : ℕ := S.card
    have hS_eq : S = Finset.range k₀ := by
      refine filter_range_eq_range_card (fun t => c₂ < d t + r₁) fun u t hut htm hPt => ?_
      have := hd_anti_le u t (by omega) htm
      omega
    have hS_card_le : k₀ ≤ m := by
      have := Finset.card_le_card (Finset.filter_subset (fun t => c₂ < d t + r₁) (Finset.range m))
      simpa [k₀] using this
    have hsum_filter :
        ∑ t ∈ Finset.range m, (d t + r₁ - c₂) = ∑ t ∈ S, (d t + r₁ - c₂) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun t ht hnot => ?_
      simp only [S, Finset.mem_filter] at hnot
      push Not at hnot
      have := hnot ht
      omega
    have hadd_back :
        ∑ t ∈ S, (d t + r₁ - c₂) + k₀ * c₂ = F k₀ := by
      have hterm : ∑ t ∈ S, ((d t + r₁ - c₂) + c₂) = ∑ t ∈ S, (d t + r₁) := by
        refine Finset.sum_congr rfl fun t ht => ?_
        have hgt : c₂ < d t + r₁ := (Finset.mem_filter.mp ht).2
        omega
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hterm
      change ∑ t ∈ S, (d t + r₁ - c₂) + k₀ * c₂ = ∑ t ∈ S, (d t + r₁) at hterm
      rw [hterm, hS_eq, Finset.sum_add_distrib, hsum_d k₀ hS_card_le,
        Finset.sum_const, Finset.card_range, smul_eq_mul, add_comm, hD_add k₀ hS_card_le]
    have hF_le : F k₀ ≤ k₀ * c₂ + r₁ * w :=
      le_trans (min_le_right _ _) (min_le_left _ _)
    omega
  have htarget_le : r₁ * w ≤ m * cap := by
    by_cases h : r₁ ≤ w
    · have hcap : cap = r₁ := min_eq_left h
      rw [hcap]
      have hwle : w ≤ m := by omega
      calc
        r₁ * w = w * r₁ := mul_comm _ _
        _ ≤ m * r₁ := Nat.mul_le_mul_right r₁ hwle
    · have hcap : cap = w := min_eq_right (by omega)
      rw [hcap]
      have hrle : r₁ ≤ m := by omega
      exact Nat.mul_le_mul_right w hrle
  obtain ⟨b, hb_bounds, hb_sum⟩ :=
    exists_top_up L cap (r₁ * w - ∑ t : Fin m, L t) hL_le_cap (by omega)
  have hb_sum_eq : ∑ t : Fin m, b t = r₁ * w := by omega
  have hb_le_r1 : ∀ t : Fin m, b t ≤ r₁ := fun t => le_trans (hb_bounds t).2 (min_le_left _ _)
  have hb_le_w : ∀ t : Fin m, b t ≤ w := fun t => le_trans (hb_bounds t).2 (min_le_right _ _)
  let a : Fin m → ℕ := fun t => r₁ - b t
  let e : Fin m → ℕ := fun t => c₂ - a t - d t.val
  have ha_le : ∀ t : Fin m, a t ≤ r₁ := fun t => Nat.sub_le _ _
  have ha_add_b : ∀ t : Fin m, a t + b t = r₁ := fun t => by
    have := hb_le_r1 t; dsimp only [a]; omega
  have ha_add_d_le : ∀ t : Fin m, a t + d t.val ≤ c₂ := fun t => by
    have hLb := (hb_bounds t).1
    have hbr := hb_le_r1 t
    dsimp only [L, a] at hLb ⊢
    omega
  have ha_d_e : ∀ t : Fin m, a t + d t.val + e t = c₂ := fun t => by
    have := ha_add_d_le t; dsimp only [e]; omega
  have hsum_a : ∑ t : Fin m, a t = r₁ * c₂ := by
    have htot : ∑ t : Fin m, (a t + b t) = m * r₁ := by
      simp only [ha_add_b, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [Finset.sum_add_distrib, hb_sum_eq] at htot
    have hm_eq : m * r₁ = r₁ * c₂ + r₁ * w := by
      change (c₂ + w) * r₁ = r₁ * c₂ + r₁ * w
      ring
    omega
  have hsum_d_fin : ∑ t : Fin m, d t.val = r₂ * c₂ := by
    rw [Fin.sum_univ_eq_sum_range d m, hsum_d m le_rfl, hD_m]
  have hsum_e : ∑ t : Fin m, e t = (m - R) * c₂ := by
    have htot : ∑ t : Fin m, (a t + d t.val + e t) = m * c₂ := by
      simp only [ha_d_e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum_a, hsum_d_fin] at htot
    have hmul : r₁ * c₂ + r₂ * c₂ + (m - R) * c₂ = m * c₂ := by
      have hRm : R ≤ m := hRC
      calc
        r₁ * c₂ + r₂ * c₂ + (m - R) * c₂ = (R + (m - R)) * c₂ := by
          change r₁ * c₂ + r₂ * c₂ + (m - (r₁ + r₂)) * c₂ = (r₁ + r₂ + (m - (r₁ + r₂))) * c₂
          ring
        _ = m * c₂ := by rw [Nat.add_sub_cancel' hRm]
    omega
  -- Extend Fin m functions to ℕ → ℕ for cweight
  let bf : ℕ → ℕ := fun t => if h : t < m then b ⟨t, h⟩ else 0
  let bcf : ℕ → ℕ := fun t => if h : t < m then w - b ⟨t, h⟩ else 0
  let df : ℕ → ℕ := fun t => if h : t < m then d t else 0
  let ef : ℕ → ℕ := fun t => if h : t < m then e ⟨t, h⟩ else 0
  have hsum_bf : ∑ t ∈ Finset.range m, bf t = r₁ * w := by
    rw [← Fin.sum_univ_eq_sum_range]
    simpa [bf] using hb_sum_eq
  have hsum_bcf : ∑ t ∈ Finset.range m, bcf t = (m - r₁) * w := by
    rw [← Fin.sum_univ_eq_sum_range]
    have h1 : ∑ t : Fin m, (w - b t + b t) = m * w := by
      have heq : ∀ t : Fin m, w - b t + b t = w := fun t => Nat.sub_add_cancel (hb_le_w t)
      simp only [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [Finset.sum_add_distrib, hb_sum_eq] at h1
    have hmul : (m - r₁) * w + r₁ * w = m * w := by
      have hr1m : r₁ ≤ m := by omega
      calc
        (m - r₁) * w + r₁ * w = (m - r₁ + r₁) * w := (Nat.add_mul _ _ _).symm
        _ = m * w := by rw [Nat.sub_add_cancel hr1m]
    have hbf_eq : (∑ t : Fin m, bcf t.val) = ∑ t : Fin m, (w - b t) :=
      Finset.sum_congr rfl fun t _ => by simp [bcf, t.isLt]
    rw [hbf_eq]
    omega
  have hsum_df : ∑ t ∈ Finset.range m, df t = r₂ * c₂ := by
    rw [← Fin.sum_univ_eq_sum_range]
    simpa [df] using hsum_d_fin
  have hsum_ef : ∑ t ∈ Finset.range m, ef t = (m - R) * c₂ := by
    rw [← Fin.sum_univ_eq_sum_range]
    simpa [ef] using hsum_e
  -- Obtain cyclic multi-assignment weight functions via exists_cyclic_weight
  obtain ⟨W_bf, hW_bf_le, hW_bf_right, hW_bf_left⟩ :=
    exists_cyclic_weight r₁ m w (by omega) bf hsum_bf
  obtain ⟨W_bcf, _, hW_bcf_right, hW_bcf_left⟩ :=
    exists_cyclic_weight (m - r₁) m w (by omega) bcf hsum_bcf
  obtain ⟨W_df, hW_df_le, hW_df_right, hW_df_left⟩ :=
    exists_cyclic_weight r₂ m c₂ (by omega) df hsum_df
  have hW_ef_ex : ∃ W_ef : ℕ → ℕ → ℕ,
      (R < m → ∀ t, ∑ r ∈ Finset.range (m - R), W_ef t r = ef t) ∧
      (∀ r, r < m - R → ∑ t ∈ Finset.range m, W_ef t r = c₂) := by
    by_cases hRm : R < m
    · obtain ⟨W, _, hright, hleft⟩ := exists_cyclic_weight (m - R) m c₂ (by omega) ef hsum_ef
      exact ⟨W, fun _ => hright, hleft⟩
    · exact ⟨fun _ _ => 0, fun h => absurd h hRm, fun _ hr => by omega⟩
  obtain ⟨W_ef, hW_ef_right, hW_ef_left⟩ := hW_ef_ex
  -- Construct w-regular matrix M_B : Fin m → Fin m → ℕ
  let M_B : Fin m → Fin m → ℕ := fun t r =>
    if r.val < r₁ then W_bf t.val r.val
    else W_bcf t.val (r.val - r₁)
  have hM_B_le_one : ∀ (t r : Fin m), r.val < r₁ → M_B t r ≤ 1 := by
    intro t r hr
    simp only [M_B, hr, ↓reduceIte]
    exact hW_bf_le t.val r.val (by simp only [bf, t.isLt, ↓reduceDIte]; exact hb_le_r1 t)
  have hM_B_top_sum : ∀ t : Fin m,
      ∑ r ∈ Finset.univ.filter (fun r : Fin m => r.val < r₁), M_B t r = b t := by
    intro t
    have hbi : ∑ r ∈ Finset.univ.filter (fun r : Fin m => r.val < r₁), M_B t r =
        ∑ r ∈ Finset.range r₁, W_bf t.val r := by
      refine Finset.sum_nbij (fun r : Fin m => r.val) ?_ ?_ ?_ ?_
      · intro r hr
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
      · intro x _ y _ hxy
        exact Fin.ext hxy
      · intro r hr
        have hlt : r < r₁ := Finset.mem_range.mp hr
        exact ⟨⟨r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
      · intro r hr
        have hlt : r.val < r₁ := (Finset.mem_filter.mp hr).2
        simp [M_B, hlt]
    rw [hbi, hW_bf_right t.val]
    simp [bf, t.isLt]
  have hM_B_bot_sum : ∀ t : Fin m,
      ∑ r ∈ Finset.univ.filter (fun r : Fin m => ¬ r.val < r₁), M_B t r = w - b t := by
    intro t
    have hbi : ∑ r ∈ Finset.univ.filter (fun r : Fin m => ¬ r.val < r₁), M_B t r =
        ∑ r ∈ Finset.range (m - r₁), W_bcf t.val r := by
      refine Finset.sum_nbij (fun r : Fin m => r.val - r₁) ?_ ?_ ?_ ?_
      · intro r hr
        have hge : ¬ r.val < r₁ := (Finset.mem_filter.mp hr).2
        exact Finset.mem_range.mpr (by omega)
      · intro x hx y hy hxy
        have hx' : ¬ x.val < r₁ := (Finset.mem_filter.mp hx).2
        have hy' : ¬ y.val < r₁ := (Finset.mem_filter.mp hy).2
        dsimp only at hxy
        exact Fin.ext (by omega)
      · intro r hr
        have hlt : r < m - r₁ := Finset.mem_range.mp hr
        refine ⟨⟨r₁ + r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
          by dsimp only; omega⟩
      · intro r hr
        have hge : ¬ r.val < r₁ := (Finset.mem_filter.mp hr).2
        simp [M_B, hge]
    rw [hbi, hW_bcf_right t.val]
    simp [bcf, t.isLt]
  have hM_B_row : ∀ t : Fin m, ∑ r : Fin m, M_B t r = w := by
    intro t
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin m => r.val < r₁)]
    rw [hM_B_top_sum t, hM_B_bot_sum t]
    exact Nat.add_sub_of_le (hb_le_w t)
  have hM_B_col : ∀ r : Fin m, ∑ t : Fin m, M_B t r = w := by
    intro r
    by_cases hr : r.val < r₁
    · have heq : ∑ t : Fin m, M_B t r = ∑ t ∈ Finset.range m, W_bf t r.val := by
        rw [← Fin.sum_univ_eq_sum_range (fun t => W_bf t r.val) m]
        refine Finset.sum_congr rfl fun t _ => by simp [M_B, hr]
      rw [heq]
      exact hW_bf_left r.val hr
    · have heq : ∑ t : Fin m, M_B t r =
          ∑ t ∈ Finset.range m, W_bcf t (r.val - r₁) := by
        rw [← Fin.sum_univ_eq_sum_range (fun t => W_bcf t (r.val - r₁)) m]
        refine Finset.sum_congr rfl fun t _ => by simp [M_B, hr]
      rw [heq]
      exact hW_bcf_left (r.val - r₁) (by omega)
  -- Construct c₂-regular matrix M_AD : Fin m → Fin m → ℕ
  let M_AD : Fin m → Fin m → ℕ := fun t r =>
    if r.val < r₁ then 1 - M_B t r
    else if r.val < R then W_df t.val (r.val - r₁)
    else W_ef t.val (r.val - R)
  have hM_AD_le_one : ∀ (t r : Fin m), r.val < R → M_AD t r ≤ 1 := by
    intro t r hr
    by_cases h1 : r.val < r₁
    · simp only [M_AD, h1, ↓reduceIte]; omega
    · simp only [M_AD, h1, hr, ↓reduceIte]
      refine hW_df_le t.val (r.val - r₁) ?_
      simp only [df, t.isLt, ↓reduceDIte]
      exact le_trans (hd_le_p t.val t.isLt) (min_le_right _ _)
  have hM_AD_top_sum : ∀ t : Fin m,
      ∑ r ∈ Finset.univ.filter (fun r : Fin m => r.val < r₁), M_AD t r = a t := by
    intro t
    have hadd : ∑ r ∈ Finset.univ.filter (fun r : Fin m => r.val < r₁), (M_AD t r + M_B t r) = r₁ := by
      have heq : ∀ r ∈ Finset.univ.filter (fun r : Fin m => r.val < r₁), M_AD t r + M_B t r = 1 := by
        intro r hr
        have hlt : r.val < r₁ := (Finset.mem_filter.mp hr).2
        have hle := hM_B_le_one t r hlt
        simp only [M_AD, hlt, ↓reduceIte]
        omega
      rw [Finset.sum_congr rfl heq, Finset.sum_const, smul_eq_mul, mul_one]
      have hcard : (Finset.univ.filter (fun r : Fin m => r.val < r₁)).card = r₁ := by
        calc
          (Finset.univ.filter (fun r : Fin m => r.val < r₁)).card = (Finset.range r₁).card := by
            refine Finset.card_nbij (fun r : Fin m => r.val) ?_ ?_ ?_
            · intro r hr; exact Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
            · intro x _ y _ hxy; exact Fin.ext hxy
            · intro r hr
              have hlt : r < r₁ := Finset.mem_range.mp hr
              exact ⟨⟨r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
          _ = r₁ := Finset.card_range r₁
      exact hcard
    rw [Finset.sum_add_distrib, hM_B_top_sum t] at hadd
    have := ha_add_b t
    omega
  have hM_AD_mid_sum : ∀ t : Fin m,
      ∑ r ∈ Finset.univ.filter (fun r : Fin m => ¬ r.val < r₁ ∧ r.val < R), M_AD t r = d t.val := by
    intro t
    have hbi : ∑ r ∈ Finset.univ.filter (fun r : Fin m => ¬ r.val < r₁ ∧ r.val < R), M_AD t r =
        ∑ r ∈ Finset.range r₂, W_df t.val r := by
      refine Finset.sum_nbij (fun r : Fin m => r.val - r₁) ?_ ?_ ?_ ?_
      · intro r hr
        have h := (Finset.mem_filter.mp hr).2
        exact Finset.mem_range.mpr (by omega)
      · intro x hx y hy hxy
        have hx' := (Finset.mem_filter.mp hx).2
        have hy' := (Finset.mem_filter.mp hy).2
        dsimp only at hxy
        exact Fin.ext (by omega)
      · intro r hr
        have hlt : r < r₂ := Finset.mem_range.mp hr
        refine ⟨⟨r₁ + r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
          by dsimp only; omega⟩
      · intro r hr
        have h := (Finset.mem_filter.mp hr).2
        simp [M_AD, h.1, h.2]
    rw [hbi, hW_df_right t.val]
    simp [df, t.isLt]
  have hM_AD_bot_sum : ∀ t : Fin m,
      ∑ r ∈ Finset.univ.filter (fun r : Fin m => ¬ r.val < R), M_AD t r = e t := by
    intro t
    by_cases hRm : R < m
    · have hbi : ∑ r ∈ Finset.univ.filter (fun r : Fin m => ¬ r.val < R), M_AD t r =
          ∑ r ∈ Finset.range (m - R), W_ef t.val r := by
        refine Finset.sum_nbij (fun r : Fin m => r.val - R) ?_ ?_ ?_ ?_
        · intro r hr
          have h := (Finset.mem_filter.mp hr).2
          exact Finset.mem_range.mpr (by omega)
        · intro x hx y hy hxy
          have hx' := (Finset.mem_filter.mp hx).2
          have hy' := (Finset.mem_filter.mp hy).2
          dsimp only at hxy
          exact Fin.ext (by omega)
        · intro r hr
          have hlt : r < m - R := Finset.mem_range.mp hr
          refine ⟨⟨R + r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
            by dsimp only; omega⟩
        · intro r hr
          have h := (Finset.mem_filter.mp hr).2
          have h1 : ¬ r.val < r₁ := by omega
          simp [M_AD, h1, h]
      rw [hbi, hW_ef_right hRm t.val]
      simp [ef, t.isLt]
    · have hReq : R = m := by omega
      have hempty : Finset.univ.filter (fun r : Fin m => ¬ r.val < R) = ∅ := by
        ext r; simp [hReq]
      have he0 : e t = 0 := by
        have hse : ∑ u : Fin m, e u = 0 := by rw [hsum_e, hReq]; simp
        exact (Finset.sum_eq_zero_iff.mp hse) t (Finset.mem_univ t)
      rw [hempty, Finset.sum_empty, he0]
  have hM_AD_real_sum : ∀ t : Fin m,
      ∑ r ∈ Finset.univ.filter (fun r : Fin m => r.val < R), M_AD t r = a t + d t.val := by
    intro t
    have hpart : Finset.univ.filter (fun r : Fin m => r.val < R) =
        Finset.univ.filter (fun r : Fin m => r.val < r₁) ∪
          Finset.univ.filter (fun r : Fin m => ¬ r.val < r₁ ∧ r.val < R) := by
      ext r; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hdisj : Disjoint (Finset.univ.filter (fun r : Fin m => r.val < r₁))
        (Finset.univ.filter (fun r : Fin m => ¬ r.val < r₁ ∧ r.val < R)) := by
      refine Finset.disjoint_left.mpr fun r h1 h2 => ?_
      simp only [Finset.mem_filter] at h1 h2
      exact h2.2.1 h1.2
    rw [hpart, Finset.sum_union hdisj, hM_AD_top_sum t, hM_AD_mid_sum t]
  have hM_AD_row : ∀ t : Fin m, ∑ r : Fin m, M_AD t r = c₂ := by
    intro t
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin m => r.val < R)]
    rw [hM_AD_real_sum t, hM_AD_bot_sum t]
    exact ha_d_e t
  have hM_AD_col : ∀ r : Fin m, ∑ t : Fin m, M_AD t r = c₂ := by
    intro r
    by_cases h1 : r.val < r₁
    · have hadd : ∑ t : Fin m, (M_AD t r + M_B t r) = m := by
        have heq : ∀ t : Fin m, M_AD t r + M_B t r = 1 := fun t => by
          have hle := hM_B_le_one t r h1
          simp only [M_AD, h1, ↓reduceIte]
          omega
        simp only [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      rw [Finset.sum_add_distrib, hM_B_col r] at hadd
      omega
    · by_cases h2 : r.val < R
      · have heq : ∑ t : Fin m, M_AD t r =
            ∑ t ∈ Finset.range m, W_df t (r.val - r₁) := by
          rw [← Fin.sum_univ_eq_sum_range (fun t => W_df t (r.val - r₁)) m]
          refine Finset.sum_congr rfl fun t _ => by simp [M_AD, h1, h2]
        rw [heq]
        exact hW_df_left (r.val - r₁) (by omega)
      · have heq : ∑ t : Fin m, M_AD t r =
            ∑ t ∈ Finset.range m, W_ef t (r.val - R) := by
          rw [← Fin.sum_univ_eq_sum_range (fun t => W_ef t (r.val - R)) m]
          refine Finset.sum_congr rfl fun t _ => by simp [M_AD, h1, h2]
        rw [heq]
        exact hW_ef_left (r.val - R) (by omega)
  -- Decompose M_B and M_AD into permutations
  obtain ⟨σ_B, hσ_B⟩ := exists_regular_matrix_decomp M_B hM_B_row hM_B_col
  obtain ⟨σ_AD, hσ_AD⟩ := exists_regular_matrix_decomp M_AD hM_AD_row hM_AD_col
  -- Helper bounds for cells of μ
  have hcell_row : ∀ x : μ.Cell, x.val.1 < R := fun x => by
    have := (hμ x.val).mp x.property; omega
  have hcell_col : ∀ x : μ.Cell, x.val.2 < c₂ + w := fun x => by
    have := (hμ x.val).mp x.property; omega
  have hcell_top_of_right : ∀ x : μ.Cell, ¬ x.val.2 < c₂ → x.val.1 < r₁ := fun x hx => by
    have := (hμ x.val).mp x.property; omega
  -- Define the explicit coloring C : μ.toSimpleGraph.Coloring ℕ
  let colorFn : μ.Cell → ℕ := fun x =>
    if h : x.val.2 < c₂ then
      ((σ_AD ⟨x.val.2, h⟩).symm ⟨x.val.1, lt_of_lt_of_le (hcell_row x) hRC⟩).val
    else
      ((σ_B ⟨x.val.2 - c₂, by have := hcell_col x; omega⟩).symm
        ⟨x.val.1, lt_of_lt_of_le (hcell_row x) hRC⟩).val
  have hcolor_lt : ∀ x : μ.Cell, colorFn x < m := fun x => by
    dsimp only [colorFn]
    split_ifs <;> exact Fin.isLt _
  let C : μ.toSimpleGraph.Coloring ℕ := Coloring.mk colorFn (by
    intro x y hadj heq
    have hxy := (adj_iff μ x y).mp hadj
    rcases hxy with ⟨hne, hrow_eq | hcol_eq⟩
    · -- Same row: x.val.1 = y.val.1, x.val.2 ≠ y.val.2
      have hcol_ne : x.val.2 ≠ y.val.2 := fun h => hne (Subtype.ext (Prod.ext hrow_eq h))
      let r : Fin m := ⟨x.val.1, lt_of_lt_of_le (hcell_row x) hRC⟩
      let t : Fin m := ⟨colorFn x, hcolor_lt x⟩
      have hry : (⟨y.val.1, lt_of_lt_of_le (hcell_row y) hRC⟩ : Fin m) = r :=
        Fin.ext hrow_eq.symm
      by_cases hx2 : x.val.2 < c₂
      · by_cases hy2 : y.val.2 < c₂
        · let j₁ : Fin c₂ := ⟨x.val.2, hx2⟩
          let j₂ : Fin c₂ := ⟨y.val.2, hy2⟩
          have hj_ne : j₁ ≠ j₂ := fun h => hcol_ne (congrArg Fin.val h)
          have h1 : σ_AD j₁ t = r := by
            have ht : t = (σ_AD j₁).symm r := Fin.ext (by simp [t, colorFn, hx2, j₁, r])
            rw [ht, Equiv.apply_symm_apply]
          have h2 : σ_AD j₂ t = r := by
            have ht : t = (σ_AD j₂).symm r := Fin.ext (by
              have := heq
              simp only [colorFn, hx2, hy2, ↓reduceDIte] at this
              simpa [t, colorFn, hx2, j₂, hry] using this)
            rw [ht, Equiv.apply_symm_apply]
          have hsub : ({j₁, j₂} : Finset (Fin c₂)) ⊆ Finset.univ.filter (fun j => σ_AD j t = r) := by
            intro j hj
            simp only [Finset.mem_insert, Finset.mem_singleton] at hj
            rcases hj with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_pair hj_ne, hσ_AD t r] at hcard
          have hle := hM_AD_le_one t r (hcell_row x)
          omega
        · -- x in A, y in B: contradicts M_AD t r + M_B t r = 1
          have hr1 : r.val < r₁ := by
            have := hcell_top_of_right y hy2
            simpa [r, hrow_eq] using this
          let j₁ : Fin c₂ := ⟨x.val.2, hx2⟩
          let j₂ : Fin w := ⟨y.val.2 - c₂, by have := hcell_col y; omega⟩
          have h1 : σ_AD j₁ t = r := by
            have ht : t = (σ_AD j₁).symm r := Fin.ext (by simp [t, colorFn, hx2, j₁, r])
            rw [ht, Equiv.apply_symm_apply]
          have h2 : σ_B j₂ t = r := by
            have ht : t = (σ_B j₂).symm r := Fin.ext (by
              have := heq
              simp only [colorFn, hx2, hy2, ↓reduceDIte] at this
              simpa [t, colorFn, hx2, j₂, hry] using this)
            rw [ht, Equiv.apply_symm_apply]
          have hp1 : 1 ≤ M_AD t r := by
            rw [← hσ_AD t r]
            exact Finset.card_pos.mpr ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩
          have hp2 : 1 ≤ M_B t r := by
            rw [← hσ_B t r]
            exact Finset.card_pos.mpr ⟨j₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩
          have hcomp : M_AD t r = 1 - M_B t r := by simp [M_AD, hr1]
          omega
      · by_cases hy2 : y.val.2 < c₂
        · -- x in B, y in A
          have hr1 : r.val < r₁ := hcell_top_of_right x hx2
          let j₁ : Fin w := ⟨x.val.2 - c₂, by have := hcell_col x; omega⟩
          let j₂ : Fin c₂ := ⟨y.val.2, hy2⟩
          have h1 : σ_B j₁ t = r := by
            have ht : t = (σ_B j₁).symm r := Fin.ext (by simp [t, colorFn, hx2, j₁, r])
            rw [ht, Equiv.apply_symm_apply]
          have h2 : σ_AD j₂ t = r := by
            have ht : t = (σ_AD j₂).symm r := Fin.ext (by
              have := heq
              simp only [colorFn, hx2, hy2, ↓reduceDIte] at this
              simpa [t, colorFn, hx2, j₂, hry] using this)
            rw [ht, Equiv.apply_symm_apply]
          have hp1 : 1 ≤ M_B t r := by
            rw [← hσ_B t r]
            exact Finset.card_pos.mpr ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩
          have hp2 : 1 ≤ M_AD t r := by
            rw [← hσ_AD t r]
            exact Finset.card_pos.mpr ⟨j₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩
          have hcomp : M_AD t r = 1 - M_B t r := by simp [M_AD, hr1]
          omega
        · -- both x, y in B
          have hr1 : r.val < r₁ := hcell_top_of_right x hx2
          let j₁ : Fin w := ⟨x.val.2 - c₂, by have := hcell_col x; omega⟩
          let j₂ : Fin w := ⟨y.val.2 - c₂, by have := hcell_col y; omega⟩
          have hj_ne : j₁ ≠ j₂ := fun h => hcol_ne (by
            have hval := congrArg Fin.val h
            dsimp only [j₁, j₂] at hval
            omega)
          have h1 : σ_B j₁ t = r := by
            have ht : t = (σ_B j₁).symm r := Fin.ext (by simp [t, colorFn, hx2, j₁, r])
            rw [ht, Equiv.apply_symm_apply]
          have h2 : σ_B j₂ t = r := by
            have ht : t = (σ_B j₂).symm r := Fin.ext (by
              have := heq
              simp only [colorFn, hx2, hy2, ↓reduceDIte] at this
              simpa [t, colorFn, hx2, j₂, hry] using this)
            rw [ht, Equiv.apply_symm_apply]
          have hsub : ({j₁, j₂} : Finset (Fin w)) ⊆ Finset.univ.filter (fun j => σ_B j t = r) := by
            intro j hj
            simp only [Finset.mem_insert, Finset.mem_singleton] at hj
            rcases hj with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_pair hj_ne, hσ_B t r] at hcard
          have hle := hM_B_le_one t r hr1
          omega
    · -- Same column: x.val.2 = y.val.2, x.val.1 ≠ y.val.1
      have hrow_ne : x.val.1 ≠ y.val.1 := fun h => hne (Subtype.ext (Prod.ext h hcol_eq))
      by_cases hx2 : x.val.2 < c₂
      · have hy2 : y.val.2 < c₂ := by omega
        simp only [colorFn, hx2, hy2, ↓reduceDIte] at heq
        have hj_eq : (⟨x.val.2, hx2⟩ : Fin c₂) = ⟨y.val.2, hy2⟩ := Fin.ext hcol_eq
        rw [hj_eq] at heq
        have hfin : (σ_AD ⟨y.val.2, hy2⟩).symm ⟨x.val.1, lt_of_lt_of_le (hcell_row x) hRC⟩ =
            (σ_AD ⟨y.val.2, hy2⟩).symm ⟨y.val.1, lt_of_lt_of_le (hcell_row y) hRC⟩ := Fin.ext heq
        have hinj := (σ_AD ⟨y.val.2, hy2⟩).symm.injective hfin
        exact hrow_ne (congrArg Fin.val hinj)
      · have hy2 : ¬ y.val.2 < c₂ := by omega
        simp only [colorFn, hx2, hy2, ↓reduceDIte] at heq
        have hj_eq : (⟨x.val.2 - c₂, by have := hcell_col x; omega⟩ : Fin w) =
            ⟨y.val.2 - c₂, by have := hcell_col y; omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hj_eq] at heq
        have hfin : (σ_B ⟨y.val.2 - c₂, by have := hcell_col y; omega⟩).symm
              ⟨x.val.1, lt_of_lt_of_le (hcell_row x) hRC⟩ =
            (σ_B ⟨y.val.2 - c₂, by have := hcell_col y; omega⟩).symm
              ⟨y.val.1, lt_of_lt_of_le (hcell_row y) hRC⟩ := Fin.ext heq
        have hinj := (σ_B ⟨y.val.2 - c₂, by have := hcell_col y; omega⟩).symm.injective hfin
        exact hrow_ne (congrArg Fin.val hinj))
  -- Exact color class cardinality: (C.colorClass t).ncard = r₁ + d t for t < m
  let valFn : μ.Cell → ℕ × ℕ := fun x => x.val
  have hval_inj : Function.Injective valFn := Subtype.val_injective
  have hclass_card : ∀ t : Fin m, (C.colorClass t.val).ncard = r₁ + d t.val := by
    intro t
    let S_AD : Set μ.Cell := {x | C x = t.val ∧ x.val.2 < c₂}
    let S_B : Set μ.Cell := {x | C x = t.val ∧ ¬ x.val.2 < c₂}
    have hunion : C.colorClass t.val = S_AD ∪ S_B := by
      ext x
      simp only [Set.mem_union, Set.mem_ofPred_eq, S_AD, S_B]
      change C x = t.val ↔ (C x = t.val ∧ x.val.2 < c₂) ∨ (C x = t.val ∧ ¬ x.val.2 < c₂)
      by_cases h2 : x.val.2 < c₂
      · exact ⟨fun h => Or.inl ⟨h, h2⟩, fun h => h.elim And.left And.left⟩
      · exact ⟨fun h => Or.inr ⟨h, h2⟩, fun h => h.elim And.left And.left⟩
    have hdisj : Disjoint S_AD S_B := by
      refine Set.disjoint_left.mpr fun x h1 h2 => h2.2 h1.2
    have hcard_AD : S_AD.ncard = a t + d t.val := by
      let T_AD : Finset (Fin c₂) := Finset.univ.filter (fun j : Fin c₂ => (σ_AD j t).val < R)
      have hcard_T : T_AD.card = a t + d t.val := by
        rw [Finset.card_eq_sum_card_fiberwise
          (f := fun j : Fin c₂ => σ_AD j t)
          (t := Finset.univ.filter (fun r : Fin m => r.val < R))
          (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)]
        have hcongr : ∀ r ∈ Finset.univ.filter (fun r : Fin m => r.val < R),
            (T_AD.filter (fun j => σ_AD j t = r)).card = M_AD t r := by
          intro r hr
          have hrR : r.val < R := (Finset.mem_filter.mp hr).2
          have hfeq : T_AD.filter (fun j => σ_AD j t = r) =
              Finset.univ.filter (fun j => σ_AD j t = r) := by
            ext j
            simp only [T_AD, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · exact fun h => h.2
            · intro h; exact ⟨by rw [h]; exact hrR, h⟩
          rw [hfeq, hσ_AD t r]
        rw [Finset.sum_congr rfl hcongr, hM_AD_real_sum t]
      rw [← hcard_T, ← Set.ncard_coe_finset T_AD]
      let φ : Fin c₂ → ℕ × ℕ := fun j => ((σ_AD j t).val, j.val)
      have himg : valFn '' S_AD = φ '' (T_AD : Set (Fin c₂)) := by
        ext q
        constructor
        · rintro ⟨x, ⟨hxC, hx2⟩, rfl⟩
          change colorFn x = t.val at hxC
          have htx : t = (σ_AD ⟨x.val.2, hx2⟩).symm
              ⟨x.val.1, lt_of_lt_of_le (hcell_row x) hRC⟩ :=
            Fin.ext (by simpa [colorFn, hx2] using hxC.symm)
          have hsig : σ_AD ⟨x.val.2, hx2⟩ t = ⟨x.val.1, lt_of_lt_of_le (hcell_row x) hRC⟩ := by
            rw [htx, Equiv.apply_symm_apply]
          refine ⟨⟨x.val.2, hx2⟩, ?_, Prod.ext (congrArg Fin.val hsig) rfl⟩
          simp only [Finset.mem_coe, T_AD, Finset.mem_filter, Finset.mem_univ, true_and, hsig]
          exact hcell_row x
        · rintro ⟨j, hj, rfl⟩
          have hjR : (σ_AD j t).val < R := (Finset.mem_filter.mp hj).2
          have hqmem : φ j ∈ μ := by
            rw [hμ]
            dsimp only [φ]
            by_cases h1 : (σ_AD j t).val < r₁
            · exact Or.inl ⟨h1, by omega⟩
            · exact Or.inr ⟨by omega, hjR, j.isLt⟩
          refine ⟨⟨φ j, hqmem⟩, ⟨?_, j.isLt⟩, rfl⟩
          have hfin : (⟨(σ_AD j t).val, lt_of_lt_of_le hjR hRC⟩ : Fin m) = σ_AD j t := Fin.ext rfl
          change colorFn ⟨φ j, hqmem⟩ = t.val
          simp only [colorFn, φ, j.isLt, ↓reduceDIte]
          rw [show (⟨j.val, j.isLt⟩ : Fin c₂) = j from Fin.ext rfl, hfin, Equiv.symm_apply_apply]
      have hφ_inj : Function.Injective φ := fun j₁ j₂ h => Fin.ext (congrArg Prod.snd h)
      rw [← Set.ncard_image_of_injective S_AD hval_inj, himg,
        Set.ncard_image_of_injective _ hφ_inj]
    have hcard_B : S_B.ncard = b t := by
      let T_B : Finset (Fin w) := Finset.univ.filter (fun j : Fin w => (σ_B j t).val < r₁)
      have hcard_T : T_B.card = b t := by
        rw [Finset.card_eq_sum_card_fiberwise
          (f := fun j : Fin w => σ_B j t)
          (t := Finset.univ.filter (fun r : Fin m => r.val < r₁))
          (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)]
        have hcongr : ∀ r ∈ Finset.univ.filter (fun r : Fin m => r.val < r₁),
            (T_B.filter (fun j => σ_B j t = r)).card = M_B t r := by
          intro r hr
          have hrr1 : r.val < r₁ := (Finset.mem_filter.mp hr).2
          have hfeq : T_B.filter (fun j => σ_B j t = r) =
              Finset.univ.filter (fun j => σ_B j t = r) := by
            ext j
            simp only [T_B, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · exact fun h => h.2
            · intro h; exact ⟨by rw [h]; exact hrr1, h⟩
          rw [hfeq, hσ_B t r]
        rw [Finset.sum_congr rfl hcongr, hM_B_top_sum t]
      rw [← hcard_T, ← Set.ncard_coe_finset T_B]
      let φ : Fin w → ℕ × ℕ := fun j => ((σ_B j t).val, c₂ + j.val)
      have himg : valFn '' S_B = φ '' (T_B : Set (Fin w)) := by
        ext q
        constructor
        · rintro ⟨x, ⟨hxC, hx2⟩, rfl⟩
          change colorFn x = t.val at hxC
          let j : Fin w := ⟨x.val.2 - c₂, by have := hcell_col x; omega⟩
          have htx : t = (σ_B j).symm ⟨x.val.1, lt_of_lt_of_le (hcell_row x) hRC⟩ :=
            Fin.ext (by simpa [colorFn, hx2, j] using hxC.symm)
          have hsig : σ_B j t = ⟨x.val.1, lt_of_lt_of_le (hcell_row x) hRC⟩ := by
            rw [htx, Equiv.apply_symm_apply]
          refine ⟨j, ?_, ?_⟩
          · simp only [Finset.mem_coe, T_B, Finset.mem_filter, Finset.mem_univ, true_and, hsig]
            exact hcell_top_of_right x hx2
          · exact Prod.ext (congrArg Fin.val hsig) (by dsimp only [φ, j, valFn]; omega)
        · rintro ⟨j, hj, rfl⟩
          have hjr1 : (σ_B j t).val < r₁ := (Finset.mem_filter.mp hj).2
          have hqmem : φ j ∈ μ := by
            rw [hμ]
            dsimp only [φ]
            exact Or.inl ⟨hjr1, by omega⟩
          refine ⟨⟨φ j, hqmem⟩, ⟨?_, by dsimp only [φ]; omega⟩, rfl⟩
          have hfin : (⟨(σ_B j t).val, lt_of_lt_of_le (lt_of_lt_of_le hjr1 (by omega)) hRC⟩ : Fin m) =
              σ_B j t := Fin.ext rfl
          have hnot : ¬ (c₂ + j.val < c₂) := by omega
          change colorFn ⟨φ j, hqmem⟩ = t.val
          simp only [colorFn, φ, hnot, ↓reduceDIte]
          rw [show (⟨c₂ + j.val - c₂, by omega⟩ : Fin w) = j from Fin.ext (by dsimp only; omega),
            hfin, Equiv.symm_apply_apply]
      have hφ_inj : Function.Injective φ := fun j₁ j₂ h => by
        have h2 := congrArg Prod.snd h
        dsimp only [φ] at h2
        exact Fin.ext (by omega)
      rw [← Set.ncard_image_of_injective S_B hval_inj, himg,
        Set.ncard_image_of_injective _ hφ_inj]
    rw [hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hcard_AD, hcard_B]
    have := ha_add_b t
    omega
  -- Cut cardinality helper calculations for the 5 corners
  have hcut_r1_c2 : ({x : μ.Cell | r₁ ≤ x.val.1 ∧ c₂ ≤ x.val.2} : Set μ.Cell).ncard = 0 := by
    have hempty : ({x : μ.Cell | r₁ ≤ x.val.1 ∧ c₂ ≤ x.val.2} : Set μ.Cell) = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2⟩
      have := (hμ x.val).mp x.property
      omega
    rw [hempty, Set.ncard_empty]
  have hcut_R_0 : ({x : μ.Cell | R ≤ x.val.1 ∧ 0 ≤ x.val.2} : Set μ.Cell).ncard = 0 := by
    have hempty : ({x : μ.Cell | R ≤ x.val.1 ∧ 0 ≤ x.val.2} : Set μ.Cell) = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1, _⟩
      have := hcell_row x
      omega
    rw [hempty, Set.ncard_empty]
  have hcut_0_c2 : ({x : μ.Cell | 0 ≤ x.val.1 ∧ c₂ ≤ x.val.2} : Set μ.Cell).ncard = r₁ * w := by
    let φ : Fin r₁ × Fin w → ℕ × ℕ := fun q => (q.1.val, c₂ + q.2.val)
    have hφ_inj : Function.Injective φ := fun q₁ q₂ h => by
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      dsimp only [φ] at h1 h2
      exact Prod.ext (Fin.ext h1) (Fin.ext (by omega))
    have himg : valFn '' ({x : μ.Cell | 0 ≤ x.val.1 ∧ c₂ ≤ x.val.2} : Set μ.Cell) =
        φ '' (Set.univ : Set (Fin r₁ × Fin w)) := by
      ext q
      constructor
      · rintro ⟨x, ⟨_, hx2⟩, rfl⟩
        have hx1 : x.val.1 < r₁ := hcell_top_of_right x (by omega)
        have hxc : x.val.2 < c₂ + w := hcell_col x
        exact ⟨(⟨x.val.1, hx1⟩, ⟨x.val.2 - c₂, by omega⟩), Set.mem_univ _,
          Prod.ext rfl (by dsimp only [φ, valFn]; omega)⟩
      · rintro ⟨⟨i, j⟩, _, rfl⟩
        have hqmem : φ (i, j) ∈ μ := by
          rw [hμ]
          dsimp only [φ]
          exact Or.inl ⟨i.isLt, by omega⟩
        exact ⟨⟨φ (i, j), hqmem⟩, ⟨Nat.zero_le _, by dsimp only [φ]; omega⟩, rfl⟩
    rw [← Set.ncard_image_of_injective _ hval_inj, himg,
      Set.ncard_image_of_injective _ hφ_inj, Set.ncard_univ, Nat.card_prod, Nat.card_fin, Nat.card_fin]
  have hcut_r1_0 : ({x : μ.Cell | r₁ ≤ x.val.1 ∧ 0 ≤ x.val.2} : Set μ.Cell).ncard = r₂ * c₂ := by
    let φ : Fin r₂ × Fin c₂ → ℕ × ℕ := fun q => (r₁ + q.1.val, q.2.val)
    have hφ_inj : Function.Injective φ := fun q₁ q₂ h => by
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      dsimp only [φ] at h1 h2
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext h2)
    have himg : valFn '' ({x : μ.Cell | r₁ ≤ x.val.1 ∧ 0 ≤ x.val.2} : Set μ.Cell) =
        φ '' (Set.univ : Set (Fin r₂ × Fin c₂)) := by
      ext q
      constructor
      · rintro ⟨x, ⟨hx1, _⟩, rfl⟩
        have hxm := (hμ x.val).mp x.property
        have hxR : x.val.1 < r₁ + r₂ := by omega
        have hx2 : x.val.2 < c₂ := by omega
        exact ⟨(⟨x.val.1 - r₁, by omega⟩, ⟨x.val.2, hx2⟩), Set.mem_univ _,
          Prod.ext (by dsimp only [φ, valFn]; omega) rfl⟩
      · rintro ⟨⟨i, j⟩, _, rfl⟩
        have hqmem : φ (i, j) ∈ μ := by
          rw [hμ]
          dsimp only [φ]
          exact Or.inr ⟨by omega, by omega, j.isLt⟩
        exact ⟨⟨φ (i, j), hqmem⟩, ⟨by dsimp only [φ]; omega, Nat.zero_le _⟩, rfl⟩
    rw [← Set.ncard_image_of_injective _ hval_inj, himg,
      Set.ncard_image_of_injective _ hφ_inj, Set.ncard_univ, Nat.card_prod, Nat.card_fin, Nat.card_fin]
  have hcut_0_0 : ({x : μ.Cell | 0 ≤ x.val.1 ∧ 0 ≤ x.val.2} : Set μ.Cell).ncard =
      r₁ * m + r₂ * c₂ := by
    let T1 : Set μ.Cell := {x | x.val.1 < r₁}
    let T2 : Set μ.Cell := {x | r₁ ≤ x.val.1 ∧ 0 ≤ x.val.2}
    have hunion : ({x : μ.Cell | 0 ≤ x.val.1 ∧ 0 ≤ x.val.2} : Set μ.Cell) = T1 ∪ T2 := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_union, T1, T2]
      omega
    have hdisj : Disjoint T1 T2 := Set.disjoint_left.mpr fun x h1 h2 => by
      simp only [Set.mem_ofPred_eq, T1, T2] at h1 h2; omega
    have hT1 : T1.ncard = r₁ * m := by
      let φ : Fin r₁ × Fin m → ℕ × ℕ := fun q => (q.1.val, q.2.val)
      have hφ_inj : Function.Injective φ := fun q₁ q₂ h =>
        Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))
      have himg : valFn '' T1 = φ '' (Set.univ : Set (Fin r₁ × Fin m)) := by
        ext q
        constructor
        · rintro ⟨x, hx1, rfl⟩
          exact ⟨(⟨x.val.1, hx1⟩, ⟨x.val.2, hcell_col x⟩), Set.mem_univ _, rfl⟩
        · rintro ⟨⟨i, j⟩, _, rfl⟩
          have hqmem : φ (i, j) ∈ μ := (hμ _).mpr (Or.inl ⟨i.isLt, j.isLt⟩)
          exact ⟨⟨φ (i, j), hqmem⟩, i.isLt, rfl⟩
      rw [← Set.ncard_image_of_injective _ hval_inj, himg,
        Set.ncard_image_of_injective _ hφ_inj, Set.ncard_univ, Nat.card_prod, Nat.card_fin,
        Nat.card_fin]
    rw [hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hT1, hcut_r1_0]
  -- Apply cdsColorable_of_coloring_bound
  refine cdsColorable_of_coloring_bound μ C fun k f hf => ?_
  have hpref : ∀ n, n ≤ m → ∑ t ∈ Finset.range n, (C.colorClass t).ncard = F n := by
    intro n hn
    have hcongr : ∑ t ∈ Finset.range n, (C.colorClass t).ncard =
        ∑ t ∈ Finset.range n, (r₁ + d t) := by
      refine Finset.sum_congr rfl fun t ht => ?_
      have htm : t < m := lt_of_lt_of_le (Finset.mem_range.mp ht) hn
      exact hclass_card ⟨t, htm⟩
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
      hsum_d n hn, hD_add n hn]
  by_cases hkm : k ≤ m
  · rw [Nat.Iio_eq_range, hpref k hkm]
    have hb1 : (⋃ i, f i).ncard ≤ k * (r₁ + c₂) := by
      have := ncard_iUnion_le_cut μ r₁ c₂ k f hf
      rw [hcut_r1_c2, add_zero] at this
      exact this
    have hb2 : (⋃ i, f i).ncard ≤ k * R := by
      have := ncard_iUnion_le_cut μ R 0 k f hf
      rw [hcut_R_0, add_zero, add_zero] at this
      exact this
    have hb3 : (⋃ i, f i).ncard ≤ k * c₂ + r₁ * w := by
      have := ncard_iUnion_le_cut μ 0 c₂ k f hf
      rw [zero_add, hcut_0_c2] at this
      exact this
    have hb4 : (⋃ i, f i).ncard ≤ k * r₁ + r₂ * c₂ := by
      have := ncard_iUnion_le_cut μ r₁ 0 k f hf
      rw [add_zero, hcut_r1_0] at this
      exact this
    have hb_p : (⋃ i, f i).ncard ≤ k * (r₁ + p) := by
      by_cases hcr : c₂ ≤ r₂
      · have hp : p = c₂ := min_eq_left hcr
        rw [hp]; exact hb1
      · have hp : p = r₂ := min_eq_right (by omega)
        rw [hp]; exact hb2
    exact le_min hb_p (le_min hb3 hb4)
  · have hmk : m ≤ k := by omega
    have hball : (⋃ i, f i).ncard ≤ r₁ * m + r₂ * c₂ := by
      have := ncard_iUnion_le_cut μ 0 0 k f hf
      rw [add_zero, mul_zero, zero_add, hcut_0_0] at this
      exact this
    have hFm : F m = r₁ * m + r₂ * c₂ := by
      have := hD_add m le_rfl
      rw [hD_m] at this
      have hcomm : m * r₁ = r₁ * m := mul_comm m r₁
      omega
    calc
      (⋃ i, f i).ncard ≤ F m := by omega
      _ = ∑ t ∈ Finset.range m, (C.colorClass t).ncard := (hpref m le_rfl).symm
      _ ≤ ∑ t ∈ Finset.range k, (C.colorClass t).ncard :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmk) fun _ _ _ => Nat.zero_le _
      _ = ∑ t < k, (C.colorClass t).ncard := by rw [Nat.Iio_eq_range]

theorem cdsColorable_of_lshape (μ : YoungDiagram)
    (r₁ r₂ c₁ c₂ : ℕ) (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (hc₂ : 1 ≤ c₂) (hc21 : c₂ < c₁)
    (hμ : ∀ p : ℕ × ℕ, p ∈ μ ↔
      (p.1 < r₁ ∧ p.2 < c₁) ∨ (r₁ ≤ p.1 ∧ p.1 < r₁ + r₂ ∧ p.2 < c₂)) :
    μ.toSimpleGraph.CDSColorable := by
  by_cases hRC : r₁ + r₂ ≤ c₁
  · have hc1_eq : c₂ + (c₁ - c₂) = c₁ := by omega
    refine cdsColorable_of_lshape_le μ r₁ r₂ c₂ (c₁ - c₂) hr₁ hr₂ hc₂ (by omega) (by omega) ?_
    intro p
    rw [hc1_eq]
    exact hμ p
  · apply cdsColorable_of_transpose μ
    refine cdsColorable_of_lshape_le μ.transpose c₂ (c₁ - c₂) r₁ r₂ hc₂ (by omega) hr₁ hr₂
      (by omega) ?_
    intro p
    rw [YoungDiagram.mem_transpose, hμ p.swap]
    dsimp only [Prod.swap]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
      · by_cases hp1 : p.1 < c₂
        · exact Or.inl ⟨hp1, by omega⟩
        · exact Or.inr ⟨by omega, by omega, h1⟩
      · exact Or.inl ⟨h3, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
      · by_cases hp2 : p.2 < r₁
        · exact Or.inl ⟨hp2, by omega⟩
        · exact Or.inr ⟨by omega, h2, h1⟩
      · exact Or.inl ⟨h3, by omega⟩

/- ### 4. Remaining open hypotheses (≥ 3 distinct positive row lengths) and main reduction -/

/-- Young diagrams with exactly three distinct positive row lengths. -/
def H1 : Prop :=
  ∀ (μ : YoungDiagram),
    (∃ i₁ i₂ i₃ : ℕ, 0 < μ.rowLen i₃ ∧ μ.rowLen i₃ < μ.rowLen i₂ ∧ μ.rowLen i₂ < μ.rowLen i₁) →
    (¬ ∃ i₁ i₂ i₃ i₄ : ℕ, 0 < μ.rowLen i₄ ∧ μ.rowLen i₄ < μ.rowLen i₃ ∧
      μ.rowLen i₃ < μ.rowLen i₂ ∧ μ.rowLen i₂ < μ.rowLen i₁) →
    μ.toSimpleGraph.CDSColorable

/-- Young diagrams with at least four distinct positive row lengths. -/
def H2 : Prop :=
  ∀ (μ : YoungDiagram),
    (∃ i₁ i₂ i₃ i₄ : ℕ, 0 < μ.rowLen i₄ ∧ μ.rowLen i₄ < μ.rowLen i₃ ∧
      μ.rowLen i₃ < μ.rowLen i₂ ∧ μ.rowLen i₂ < μ.rowLen i₁) →
    μ.toSimpleGraph.CDSColorable

theorem main : H1 → H2 → OMA.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R1.H2 := by
  classical
  intro h3 h4 μ h_nonrect
  let R : ℕ := μ.colLen 0
  let c₁ : ℕ := μ.rowLen 0
  have hex : ∃ i : ℕ, i < R ∧ μ.rowLen i < c₁ := by
    by_contra hall
    push Not at hall
    apply h_nonrect
    refine ⟨R, c₁, fun p => ?_⟩
    constructor
    · intro hp
      have hp1 : p.1 < R := YoungDiagram.mem_iff_lt_colLen.mp (μ.up_left_mem le_rfl (Nat.zero_le p.2) hp)
      have hp2 : p.2 < c₁ := by
        have hlen : p.2 < μ.rowLen p.1 := YoungDiagram.mem_iff_lt_rowLen.mp hp
        have hle : μ.rowLen p.1 ≤ c₁ := μ.rowLen_anti 0 p.1 (Nat.zero_le _)
        omega
      exact ⟨hp1, hp2⟩
    · rintro ⟨hp1, hp2⟩
      have hge : c₁ ≤ μ.rowLen p.1 := hall p.1 hp1
      exact YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
  let r₁ : ℕ := Nat.find hex
  have hr1_spec : r₁ < R ∧ μ.rowLen r₁ < c₁ := Nat.find_spec hex
  have hr1_pos : 1 ≤ r₁ := by
    by_contra h0
    have hr1_eq : r₁ = 0 := by omega
    have := hr1_spec.2
    rw [hr1_eq] at this
    exact lt_irrefl c₁ this
  let c₂ : ℕ := μ.rowLen r₁
  have hc2_pos : 1 ≤ c₂ := by
    have hr1_mem : (r₁, 0) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr hr1_spec.1
    exact YoungDiagram.mem_iff_lt_rowLen.mp hr1_mem
  have hc2_lt : c₂ < c₁ := hr1_spec.2
  by_cases hex3 : ∃ i₃ : ℕ, i₃ < R ∧ μ.rowLen i₃ < c₂
  · obtain ⟨i₃, hi3_lt, hi3_len⟩ := hex3
    have hi3_pos : 0 < μ.rowLen i₃ := by
      have hmem : (i₃, 0) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr hi3_lt
      exact YoungDiagram.mem_iff_lt_rowLen.mp hmem
    have h3len : ∃ j₁ j₂ j₃ : ℕ, 0 < μ.rowLen j₃ ∧ μ.rowLen j₃ < μ.rowLen j₂ ∧ μ.rowLen j₂ < μ.rowLen j₁ :=
      ⟨0, r₁, i₃, hi3_pos, hi3_len, hc2_lt⟩
    by_cases hex4 : ∃ j₁ j₂ j₃ j₄ : ℕ, 0 < μ.rowLen j₄ ∧ μ.rowLen j₄ < μ.rowLen j₃ ∧
        μ.rowLen j₃ < μ.rowLen j₂ ∧ μ.rowLen j₂ < μ.rowLen j₁
    · exact h4 μ hex4
    · exact h3 μ h3len hex4
  · push Not at hex3
    refine cdsColorable_of_lshape μ r₁ (R - r₁) c₁ c₂ hr1_pos (by omega) hc2_pos hc2_lt fun p => ?_
    have hr_add : r₁ + (R - r₁) = R := by omega
    rw [hr_add]
    constructor
    · intro hp
      have hpR : p.1 < R := YoungDiagram.mem_iff_lt_colLen.mp (μ.up_left_mem le_rfl (Nat.zero_le p.2) hp)
      have hplen : p.2 < μ.rowLen p.1 := YoungDiagram.mem_iff_lt_rowLen.mp hp
      by_cases hlt : p.1 < r₁
      · left
        have hle : μ.rowLen p.1 ≤ c₁ := μ.rowLen_anti 0 p.1 (Nat.zero_le _)
        exact ⟨hlt, by omega⟩
      · right
        have hle : μ.rowLen p.1 ≤ c₂ := μ.rowLen_anti r₁ p.1 (by omega)
        exact ⟨by omega, hpR, by omega⟩
    · rintro (⟨hlt, hj⟩ | ⟨hge, hpR, hj⟩)
      · have hnot : ¬ (p.1 < R ∧ μ.rowLen p.1 < c₁) := Nat.find_min hex hlt
        have hpR : p.1 < R := by omega
        have hge_c1 : c₁ ≤ μ.rowLen p.1 := by
          by_contra hlt_c1
          exact hnot ⟨hpR, by omega⟩
        exact YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
      · have hge_c2 : c₂ ≤ μ.rowLen p.1 := hex3 p.1 hpR
        exact YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)

end OMA.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R1_H2_R2
