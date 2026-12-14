import OMAStatements.S_arxiv_2101_03537

-- Credit: @dynamicwebpaige

/-!
# Reduction R1 for Ordered Erdős-Hajnal for Forests (arXiv:2101.03537, Conjecture 1.7)

We reduce `OMA.S_arxiv_2101_03537.main` (linear monochromatic submatrices in bigraphs avoiding
an ordered forest `H` and its bicomplement) by proving unconditionally:
1. Symmetries and base cases:
   - Transpose symmetry of `Contains`, `bicomplement`, and `(underlyingGraph H).IsAcyclic`
     (`contains_transpose_iff`, `isAcyclic_transpose_iff`, `has_linear_mono_of_transpose`).
   - Bicomplement involution and symmetry (`bicomplement_bicomplement`,
     `contains_bicomplement_iff`, `has_linear_mono_of_bicomplement`).
   - Small-`N` fallback (`exists_mono_of_mul_le_one`) and degenerate dimensions `a = 0 ∨ b = 0`
     (`exists_linear_mono_of_zero`).
2. Complete all-constant family for all `a, b : ℕ` (`exists_linear_mono_of_const_false`,
   `exists_linear_mono_of_const_true`) via the bipartite Ramsey pigeonhole theorem
   (`contains_const_of_large`).
3. Six explicit `2 × 2` patterns:
   - Ordered matching `I₂` and anti-matching `anti-I₂` (`ε = 1 / 2`) via chain comparability
     of row neighborhoods (`exists_linear_mono_matching_two`,
     `exists_linear_mono_antimatching_two`).
   - Row-constant and column-constant `2 × 2` bigraphs (`ε = 1 / 8`) via first-row majority
     halving (`exists_linear_mono_row0_two`, `exists_linear_mono_row1_two`,
     `exists_linear_mono_col0_two`, `exists_linear_mono_col1_two`).

We then split the conjecture cleanly into two hypotheses:
- `H1`: The infinite 1-row / 1-column ordered star-forest family (`a = 1 ∨ b = 1`).
- `H2`: The remaining open case for non-constant acyclic ordered bigraphs with `2 ≤ a` and
  `2 ≤ b`, excluding the six resolved `2 × 2` matching, row-constant, and column-constant
  patterns.
-/

namespace OMA.R_arxiv_2101_03537_R1

open scoped Classical
open OMA.S_arxiv_2101_03537 (Bigraph underlyingGraph bicomplement Contains)

/-! ### Part 1: Symmetries and trivial base cases -/

/-- Transposing both bigraphs preserves ordered induced containment. -/
theorem contains_transpose_iff {a b m n : ℕ} (G : Bigraph m n) (H : Bigraph a b) :
    Contains (fun j i => G i j) (fun j i => H i j) ↔ Contains G H := by
  constructor
  · rintro ⟨g, f, hg, hf, h⟩
    exact ⟨f, g, hf, hg, fun i j => h j i⟩
  · rintro ⟨f, g, hf, hg, h⟩
    exact ⟨g, f, hg, hf, fun j i => h i j⟩

/-- Bicomplement commutes with transpose. -/
theorem bicomplement_transpose {a b : ℕ} (H : Bigraph a b) :
    bicomplement (fun j i => H i j) = fun j i => bicomplement H i j :=
  rfl

/-- Transposing a bigraph preserves acyclicity of its underlying bipartite graph. -/
theorem isAcyclic_transpose_iff {a b : ℕ} (H : Bigraph a b) :
    (underlyingGraph (fun j i => H i j)).IsAcyclic ↔ (underlyingGraph H).IsAcyclic := by
  let e : underlyingGraph (fun j i => H i j) ≃g underlyingGraph H :=
    { toEquiv := Equiv.sumComm (Fin b) (Fin a)
      map_rel_iff' := by
        intro u v
        cases u <;> cases v <;> simp [underlyingGraph, SimpleGraph.fromRel, Equiv.sumComm] }
  exact e.isAcyclic_iff

/-- The linear monochromatic submatrix property transfers across transpose. -/
theorem has_linear_mono_of_transpose {a b : ℕ} {H : Bigraph a b}
    (hT : ∃ ε : ℝ, 0 < ε ∧
      ∀ (m n N : ℕ) (G : Bigraph m n),
        N ≤ m → N ≤ n →
        ¬ Contains G (fun j i => H i j) →
        ¬ Contains G (bicomplement (fun j i => H i j)) →
        ∃ (S : Finset (Fin m)) (T : Finset (Fin n)) (c : Bool),
          ε * (N : ℝ) ≤ (S.card : ℝ) ∧ ε * (N : ℝ) ≤ (T.card : ℝ) ∧
          ∀ i ∈ S, ∀ j ∈ T, G i j = c) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (m n N : ℕ) (G : Bigraph m n),
        N ≤ m → N ≤ n → ¬ Contains G H → ¬ Contains G (bicomplement H) →
        ∃ (S : Finset (Fin m)) (T : Finset (Fin n)) (c : Bool),
          ε * (N : ℝ) ≤ (S.card : ℝ) ∧ ε * (N : ℝ) ≤ (T.card : ℝ) ∧
          ∀ i ∈ S, ∀ j ∈ T, G i j = c := by
  obtain ⟨ε, hε, hbound⟩ := hT
  refine ⟨ε, hε, fun m n N G hm hn hH hHc => ?_⟩
  have h1 : ¬ Contains (fun j i => G i j) (fun j i => H i j) := by
    rwa [contains_transpose_iff]
  have h2 : ¬ Contains (fun j i => G i j) (bicomplement (fun j i => H i j)) := by
    rw [bicomplement_transpose, contains_transpose_iff]
    exact hHc
  obtain ⟨S', T', c, hS', hT', hmono⟩ := hbound n m N (fun j i => G i j) hn hm h1 h2
  exact ⟨T', S', c, hT', hS', fun i hi j hj => hmono j hj i hi⟩

/-- Bicomplement is an involution on bigraphs. -/
theorem bicomplement_bicomplement {a b : ℕ} (H : Bigraph a b) :
    bicomplement (bicomplement H) = H := by
  funext i j
  simp [bicomplement]

/-- `G` contains `bicomplement H` iff `bicomplement G` contains `H`. -/
theorem contains_bicomplement_iff {a b m n : ℕ} (G : Bigraph m n) (H : Bigraph a b) :
    Contains G (bicomplement H) ↔ Contains (bicomplement G) H := by
  constructor
  · rintro ⟨f, g, hf, hg, h⟩
    refine ⟨f, g, hf, hg, fun i j => ?_⟩
    simp only [bicomplement, h i j, Bool.not_not]
  · rintro ⟨f, g, hf, hg, h⟩
    refine ⟨f, g, hf, hg, fun i j => ?_⟩
    have hij := h i j
    simp only [bicomplement] at hij ⊢
    rw [← hij, Bool.not_not]

/-- The linear monochromatic submatrix property transfers across bicomplement. -/
theorem has_linear_mono_of_bicomplement {a b : ℕ} {H : Bigraph a b}
    (hC : ∃ ε : ℝ, 0 < ε ∧
      ∀ (m n N : ℕ) (G : Bigraph m n),
        N ≤ m → N ≤ n →
        ¬ Contains G (bicomplement H) →
        ¬ Contains G (bicomplement (bicomplement H)) →
        ∃ (S : Finset (Fin m)) (T : Finset (Fin n)) (c : Bool),
          ε * (N : ℝ) ≤ (S.card : ℝ) ∧ ε * (N : ℝ) ≤ (T.card : ℝ) ∧
          ∀ i ∈ S, ∀ j ∈ T, G i j = c) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (m n N : ℕ) (G : Bigraph m n),
        N ≤ m → N ≤ n → ¬ Contains G H → ¬ Contains G (bicomplement H) →
        ∃ (S : Finset (Fin m)) (T : Finset (Fin n)) (c : Bool),
          ε * (N : ℝ) ≤ (S.card : ℝ) ∧ ε * (N : ℝ) ≤ (T.card : ℝ) ∧
          ∀ i ∈ S, ∀ j ∈ T, G i j = c := by
  obtain ⟨ε, hε, hbound⟩ := hC
  refine ⟨ε, hε, fun m n N G hm hn hH hHc => ?_⟩
  exact hbound m n N G hm hn hHc (by rwa [bicomplement_bicomplement])

/-- Small-`N` fallback: whenever `ε * N ≤ 1`, a single entry (or empty sets for `N = 0`)
suffices. -/
theorem exists_mono_of_mul_le_one {m n N : ℕ} (G : Bigraph m n) {ε : ℝ}
    (hεN : ε * (N : ℝ) ≤ 1) (hm : N ≤ m) (hn : N ≤ n) :
    ∃ (S : Finset (Fin m)) (T : Finset (Fin n)) (c : Bool),
      ε * (N : ℝ) ≤ (S.card : ℝ) ∧ ε * (N : ℝ) ≤ (T.card : ℝ) ∧
      ∀ i ∈ S, ∀ j ∈ T, G i j = c := by
  rcases Nat.eq_zero_or_pos N with rfl | hpos
  · exact ⟨∅, ∅, false, by simp, by simp, fun _ hi => (Finset.notMem_empty _ hi).elim⟩
  · let i0 : Fin m := ⟨0, lt_of_lt_of_le hpos hm⟩
    let j0 : Fin n := ⟨0, lt_of_lt_of_le hpos hn⟩
    refine ⟨{i0}, {j0}, G i0 j0, ?_, ?_, ?_⟩
    · simpa using hεN
    · simpa using hεN
    · intro i hi j hj
      rw [Finset.mem_singleton.mp hi, Finset.mem_singleton.mp hj]

/-- Degenerate left dimension `a = 0`: any bigraph with `b ≤ n` contains `H` vacuously. -/
theorem exists_linear_mono_of_left_zero {b : ℕ} (H : Bigraph 0 b) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (m n N : ℕ) (G : Bigraph m n),
        N ≤ m → N ≤ n → ¬ Contains G H → ¬ Contains G (bicomplement H) →
        ∃ (S : Finset (Fin m)) (T : Finset (Fin n)) (c : Bool),
          ε * (N : ℝ) ≤ (S.card : ℝ) ∧ ε * (N : ℝ) ≤ (T.card : ℝ) ∧
          ∀ i ∈ S, ∀ j ∈ T, G i j = c := by
  let K : ℕ := max b 1
  have hKpos : (0 : ℝ) < (K : ℝ) := by
    have : 1 ≤ K := le_max_right b 1
    exact_mod_cast (by omega : 0 < K)
  refine ⟨1 / (K : ℝ), by positivity, fun m n N G hm hn hH _ => ?_⟩
  by_cases hNK : N ≤ K
  · apply exists_mono_of_mul_le_one G _ hm hn
    rw [one_div_mul_eq_div, div_le_one hKpos]
    exact_mod_cast hNK
  · exfalso
    apply hH
    have hbn : b ≤ n := by
      have : b ≤ K := le_max_left b 1
      omega
    refine ⟨Fin.elim0, fun j => ⟨j.val, lt_of_lt_of_le j.isLt hbn⟩, ?_, ?_, ?_⟩
    · intro i
      exact Fin.elim0 i
    · intro j1 j2 hj
      exact hj
    · intro i
      exact Fin.elim0 i

/-- Degenerate right dimension `b = 0`, obtained by transpose from `a = 0`. -/
theorem exists_linear_mono_of_right_zero {a : ℕ} (H : Bigraph a 0) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (m n N : ℕ) (G : Bigraph m n),
        N ≤ m → N ≤ n → ¬ Contains G H → ¬ Contains G (bicomplement H) →
        ∃ (S : Finset (Fin m)) (T : Finset (Fin n)) (c : Bool),
          ε * (N : ℝ) ≤ (S.card : ℝ) ∧ ε * (N : ℝ) ≤ (T.card : ℝ) ∧
          ∀ i ∈ S, ∀ j ∈ T, G i j = c :=
  has_linear_mono_of_transpose (exists_linear_mono_of_left_zero (fun j i => H i j))

/-- Degenerate dimensions `a = 0 ∨ b = 0`. -/
theorem exists_linear_mono_of_zero {a b : ℕ} (H : Bigraph a b) (hz : a = 0 ∨ b = 0) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (m n N : ℕ) (G : Bigraph m n),
        N ≤ m → N ≤ n → ¬ Contains G H → ¬ Contains G (bicomplement H) →
        ∃ (S : Finset (Fin m)) (T : Finset (Fin n)) (c : Bool),
          ε * (N : ℝ) ≤ (S.card : ℝ) ∧ ε * (N : ℝ) ≤ (T.card : ℝ) ∧
          ∀ i ∈ S, ∀ j ∈ T, G i j = c := by
  rcases hz with rfl | rfl
  · exact exists_linear_mono_of_left_zero H
  · exact exists_linear_mono_of_right_zero H

/-! ### Part 2: Complete all-constant family via bipartite Ramsey pigeonhole -/

private lemma card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hx1).2

/-- Bipartite Ramsey pigeonhole theorem: every `m × n` bigraph with `m ≥ 2 * 2 ^ (2 * b) * a`
and `n ≥ 2 * b` contains an `a × b` all-`false` or all-`true` ordered submatrix. -/
theorem contains_const_of_large {a b m n : ℕ} (ha : 1 ≤ a) (G : Bigraph m n)
    (hm : 2 * 2 ^ (2 * b) * a ≤ m) (hn : 2 * b ≤ n) :
    Contains G (fun (_ : Fin a) (_ : Fin b) => false) ∨
    Contains G (fun (_ : Fin a) (_ : Fin b) => true) := by
  let colEmb : Fin (2 * b) → Fin n := fun k => ⟨k.val, lt_of_lt_of_le k.isLt hn⟩
  let G' : Bigraph m (2 * b) := fun i k => G i (colEmb k)
  let trueCols : Fin m → Finset (Fin (2 * b)) :=
    fun i => Finset.univ.filter (fun k => G' i k = true)
  let falseCols : Fin m → Finset (Fin (2 * b)) :=
    fun i => Finset.univ.filter (fun k => G' i k = false)
  let tag : Fin m → Bool × Finset (Fin (2 * b)) :=
    fun i => if b ≤ (trueCols i).card then (true, trueCols i) else (false, falseCols i)
  have htag_card : ∀ i : Fin m, b ≤ (tag i).2.card := by
    intro i
    dsimp only [tag]
    split_ifs with h
    · exact h
    · have hsum : (trueCols i).card + (falseCols i).card = 2 * b := by
        have hcomp : falseCols i = Finset.univ.filter (fun k => ¬ (G' i k = true)) := by
          ext k
          simp [falseCols]
        rw [hcomp]
        simpa [trueCols] using
          card_filter_add_not (Finset.univ : Finset (Fin (2 * b))) (fun k => G' i k = true)
      dsimp only
      omega
  have htag_color : ∀ (i : Fin m) (k : Fin (2 * b)), k ∈ (tag i).2 → G' i k = (tag i).1 := by
    intro i k hk
    dsimp only [tag] at hk ⊢
    split_ifs at hk ⊢ with h
    · exact (Finset.mem_filter.mp hk).2
    · exact (Finset.mem_filter.mp hk).2
  have hfib_exists : ∃ p : Bool × Finset (Fin (2 * b)),
      a ≤ (Finset.univ.filter (fun i : Fin m => tag i = p)).card := by
    by_contra hlt
    push Not at hlt
    have hsum_eq :
        ∑ p : Bool × Finset (Fin (2 * b)),
          (Finset.univ.filter (fun i : Fin m => tag i = p)).card = m := by
      have h := Finset.card_eq_sum_card_fiberwise
        (s := (Finset.univ : Finset (Fin m)))
        (t := (Finset.univ : Finset (Bool × Finset (Fin (2 * b)))))
        (f := tag) (fun _ _ => Finset.mem_univ _)
      simpa using h.symm
    have hne : (Finset.univ : Finset (Bool × Finset (Fin (2 * b)))).Nonempty :=
      ⟨(true, ∅), Finset.mem_univ _⟩
    have hsum_lt :
        ∑ p : Bool × Finset (Fin (2 * b)),
          (Finset.univ.filter (fun i : Fin m => tag i = p)).card <
        ∑ _p : Bool × Finset (Fin (2 * b)), a :=
      Finset.sum_lt_sum_of_nonempty hne (fun p _ => hlt p)
    have hcard_prod :
        Fintype.card (Bool × Finset (Fin (2 * b))) = 2 * 2 ^ (2 * b) := by
      simp [Fintype.card_prod]
    rw [hsum_eq, Finset.sum_const, Finset.card_univ, smul_eq_mul, hcard_prod] at hsum_lt
    omega
  obtain ⟨⟨c, B⟩, hAcard⟩ := hfib_exists
  let A : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => tag i = (c, B))
  have hAne : A.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le ha hAcard)
  obtain ⟨i0, hi0⟩ := hAne
  have hi0_eq : tag i0 = (c, B) := (Finset.mem_filter.mp hi0).2
  have hBcard : b ≤ B.card := by
    have := htag_card i0
    rwa [hi0_eq] at this
  obtain ⟨A', hA'sub, hA'card⟩ := Finset.exists_subset_card_eq hAcard
  obtain ⟨B', hB'sub, hB'card⟩ := Finset.exists_subset_card_eq hBcard
  let fEmb : Fin a ↪o Fin m := A'.orderEmbOfFin hA'card
  let gEmb : Fin b ↪o Fin (2 * b) := B'.orderEmbOfFin hB'card
  have hcol_mono : StrictMono colEmb := fun k1 k2 hk => hk
  have hcont : Contains G (fun (_ : Fin a) (_ : Fin b) => c) := by
    refine ⟨fEmb, fun j => colEmb (gEmb j), fEmb.strictMono, hcol_mono.comp gEmb.strictMono, ?_⟩
    intro i j
    have hfi : fEmb i ∈ A := hA'sub (Finset.orderEmbOfFin_mem A' hA'card i)
    have hgj : gEmb j ∈ B := hB'sub (Finset.orderEmbOfFin_mem B' hB'card j)
    have htagi : tag (fEmb i) = (c, B) := (Finset.mem_filter.mp hfi).2
    have hG' : G' (fEmb i) (gEmb j) = (tag (fEmb i)).1 :=
      htag_color (fEmb i) (gEmb j) (by rwa [htagi])
    rw [htagi] at hG'
    exact hG'
  cases c with
  | false => exact Or.inl hcont
  | true => exact Or.inr hcont

/-- Every all-`false` bigraph satisfies the linear monochromatic submatrix property. -/
theorem exists_linear_mono_of_const_false {a b : ℕ} (H : Bigraph a b)
    (hH : ∀ i j, H i j = false) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (m n N : ℕ) (G : Bigraph m n),
        N ≤ m → N ≤ n → ¬ Contains G H → ¬ Contains G (bicomplement H) →
        ∃ (S : Finset (Fin m)) (T : Finset (Fin n)) (c : Bool),
          ε * (N : ℝ) ≤ (S.card : ℝ) ∧ ε * (N : ℝ) ≤ (T.card : ℝ) ∧
          ∀ i ∈ S, ∀ j ∈ T, G i j = c := by
  by_cases hz : a = 0 ∨ b = 0
  · exact exists_linear_mono_of_zero H hz
  · have ha : 1 ≤ a := by omega
    have hb : 1 ≤ b := by omega
    have hHeq : H = fun _ _ => false := funext fun i => funext fun j => hH i j
    have hHceq : bicomplement H = fun _ _ => true := by
      funext i j
      simp [bicomplement, hH i j]
    let K : ℕ := max (2 * b) (2 * 2 ^ (2 * b) * a)
    have hKpos : (0 : ℝ) < (K : ℝ) := by
      have : 1 ≤ K := le_trans (by omega : 1 ≤ 2 * b) (le_max_left _ _)
      exact_mod_cast (by omega : 0 < K)
    refine ⟨1 / (K : ℝ), by positivity, fun m n N G hm hn hnoH hnoHc => ?_⟩
    by_cases hNK : N ≤ K
    · apply exists_mono_of_mul_le_one G _ hm hn
      rw [one_div_mul_eq_div, div_le_one hKpos]
      exact_mod_cast hNK
    · exfalso
      have hm' : 2 * 2 ^ (2 * b) * a ≤ m :=
        le_trans (le_max_right _ _) (by omega : K ≤ m)
      have hn' : 2 * b ≤ n :=
        le_trans (le_max_left _ _) (by omega : K ≤ n)
      rcases contains_const_of_large ha G hm' hn' with hcf | hct
      · exact hnoH (hHeq.symm ▸ hcf)
      · exact hnoHc (hHceq.symm ▸ hct)

/-- Every all-`true` bigraph satisfies the linear monochromatic submatrix property. -/
theorem exists_linear_mono_of_const_true {a b : ℕ} (H : Bigraph a b)
    (hH : ∀ i j, H i j = true) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (m n N : ℕ) (G : Bigraph m n),
        N ≤ m → N ≤ n → ¬ Contains G H → ¬ Contains G (bicomplement H) →
        ∃ (S : Finset (Fin m)) (T : Finset (Fin n)) (c : Bool),
          ε * (N : ℝ) ≤ (S.card : ℝ) ∧ ε * (N : ℝ) ≤ (T.card : ℝ) ∧
          ∀ i ∈ S, ∀ j ∈ T, G i j = c := by
  apply has_linear_mono_of_bicomplement
  apply exists_linear_mono_of_const_false
  intro i j
  simp [bicomplement, hH i j]

/-! ### Part 3: Six explicit `2 × 2` patterns (matching, anti-matching, row/col constant) -/

/-- Ordered `2 × 2` matching `I₂` with exact constant `ε = 1 / 2`: avoiding both `I₂` and its
bicomplement `anti-I₂` makes row neighborhoods pairwise comparable by inclusion. -/
theorem exists_linear_mono_matching_two :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (m n N : ℕ) (G : Bigraph m n),
        N ≤ m → N ≤ n →
        ¬ Contains G (fun i j : Fin 2 => decide (i.val = j.val)) →
        ¬ Contains G (bicomplement (fun i j : Fin 2 => decide (i.val = j.val))) →
        ∃ (S : Finset (Fin m)) (T : Finset (Fin n)) (c : Bool),
          ε * (N : ℝ) ≤ (S.card : ℝ) ∧ ε * (N : ℝ) ≤ (T.card : ℝ) ∧
          ∀ i ∈ S, ∀ j ∈ T, G i j = c := by
  refine ⟨1 / 2, by norm_num, fun m n N G hm hn hI hAI => ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · exact exists_mono_of_mul_le_one G (by norm_num) hm hn
  · let U : Fin m → Finset (Fin n) := fun i => Finset.univ.filter (fun j => G i j = true)
    have hcomp_lt : ∀ i1 i2 : Fin m, i1 < i2 → U i1 ⊆ U i2 ∨ U i2 ⊆ U i1 := by
      intro i1 i2 hi
      by_contra hnot
      push Not at hnot
      obtain ⟨h12, h21⟩ := hnot
      obtain ⟨j1, hj1_in, hj1_out⟩ := Finset.not_subset.mp h12
      obtain ⟨j2, hj2_in, hj2_out⟩ := Finset.not_subset.mp h21
      have hG11 : G i1 j1 = true := (Finset.mem_filter.mp hj1_in).2
      have hG21 : G i2 j1 = false := by
        have hne : G i2 j1 ≠ true := fun ht => hj1_out (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)
        cases hval : G i2 j1 <;> simp_all
      have hG22 : G i2 j2 = true := (Finset.mem_filter.mp hj2_in).2
      have hG12 : G i1 j2 = false := by
        have hne : G i1 j2 ≠ true := fun ht => hj2_out (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)
        cases hval : G i1 j2 <;> simp_all
      have hjne : j1 ≠ j2 := by
        intro heq
        subst heq
        rw [hG11] at hG12
        exact Bool.noConfusion hG12
      let f : Fin 2 → Fin m := fun k => if k.val = 0 then i1 else i2
      have hf : StrictMono f := by
        intro a b hab
        fin_cases a <;> fin_cases b
        · exact (lt_irrefl _ hab).elim
        · simpa [f] using hi
        · exact (not_lt_of_gt (by decide : (0 : Fin 2) < 1) hab).elim
        · exact (lt_irrefl _ hab).elim
      rcases lt_or_gt_of_ne hjne with hjlt | hjgt
      · apply hI
        let g : Fin 2 → Fin n := fun k => if k.val = 0 then j1 else j2
        have hg : StrictMono g := by
          intro a b hab
          fin_cases a <;> fin_cases b
          · exact (lt_irrefl _ hab).elim
          · simpa [g] using hjlt
          · exact (not_lt_of_gt (by decide : (0 : Fin 2) < 1) hab).elim
          · exact (lt_irrefl _ hab).elim
        refine ⟨f, g, hf, hg, fun a b => ?_⟩
        fin_cases a <;> fin_cases b <;> simp [f, g, hG11, hG12, hG21, hG22]
      · apply hAI
        let g : Fin 2 → Fin n := fun k => if k.val = 0 then j2 else j1
        have hg : StrictMono g := by
          intro a b hab
          fin_cases a <;> fin_cases b
          · exact (lt_irrefl _ hab).elim
          · simpa [g] using hjgt
          · exact (not_lt_of_gt (by decide : (0 : Fin 2) < 1) hab).elim
          · exact (lt_irrefl _ hab).elim
        refine ⟨f, g, hf, hg, fun a b => ?_⟩
        fin_cases a <;> fin_cases b <;> simp [f, g, bicomplement, hG11, hG12, hG21, hG22]
    have hcomp : ∀ i1 i2 : Fin m, U i1 ⊆ U i2 ∨ U i2 ⊆ U i1 := by
      intro i1 i2
      rcases lt_trichotomy i1 i2 with h | rfl | h
      · exact hcomp_lt i1 i2 h
      · exact Or.inl Finset.Subset.rfl
      · exact (hcomp_lt i2 i1 h).symm
    let Sbig : Finset (Fin m) := Finset.univ.filter (fun i => n ≤ 2 * (U i).card)
    let Ssmall : Finset (Fin m) := Finset.univ.filter (fun i => ¬ (n ≤ 2 * (U i).card))
    have hSsum : Sbig.card + Ssmall.card = m := by
      simpa [Sbig, Ssmall] using
        card_filter_add_not (Finset.univ : Finset (Fin m)) (fun i => n ≤ 2 * (U i).card)
    by_cases hbig : m ≤ 2 * Sbig.card
    · have hne : Sbig.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨i0, hi0_mem, hi0_min⟩ := Finset.exists_min_image Sbig (fun i => (U i).card) hne
      have hsub : ∀ i ∈ Sbig, U i0 ⊆ U i := by
        intro i hi
        rcases hcomp i0 i with h | h
        · exact h
        · have heq := Finset.eq_of_subset_of_card_le h (hi0_min i hi)
          rw [heq]
      have hTcard : n ≤ 2 * (U i0).card := (Finset.mem_filter.mp hi0_mem).2
      refine ⟨Sbig, U i0, true, ?_, ?_, ?_⟩
      · have hN2 : N ≤ 2 * Sbig.card := le_trans hm hbig
        have hN2R : (N : ℝ) ≤ 2 * (Sbig.card : ℝ) := by exact_mod_cast hN2
        linarith
      · have hN2 : N ≤ 2 * (U i0).card := le_trans hn hTcard
        have hN2R : (N : ℝ) ≤ 2 * ((U i0).card : ℝ) := by exact_mod_cast hN2
        linarith
      · intro i hi j hj
        exact (Finset.mem_filter.mp (hsub i hi hj)).2
    · have hsmall : m ≤ 2 * Ssmall.card := by omega
      have hne : Ssmall.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨i0, hi0_mem, hi0_max⟩ := Finset.exists_max_image Ssmall (fun i => (U i).card) hne
      have hsub : ∀ i ∈ Ssmall, U i ⊆ U i0 := by
        intro i hi
        rcases hcomp i i0 with h | h
        · exact h
        · have heq := Finset.eq_of_subset_of_card_le h (hi0_max i hi)
          rw [heq]
      let T : Finset (Fin n) := Finset.univ \ U i0
      have hTsum : (U i0).card + T.card = n := by
        have hle : (U i0).card ≤ (Finset.univ : Finset (Fin n)).card :=
          Finset.card_le_card (Finset.subset_univ _)
        have hsd : T.card = (Finset.univ : Finset (Fin n)).card - (U i0).card :=
          Finset.card_sdiff_of_subset (Finset.subset_univ _)
        simp only [Finset.card_univ, Fintype.card_fin] at hle hsd
        omega
      have hUi0 : ¬ (n ≤ 2 * (U i0).card) := (Finset.mem_filter.mp hi0_mem).2
      refine ⟨Ssmall, T, false, ?_, ?_, ?_⟩
      · have hN2 : N ≤ 2 * Ssmall.card := le_trans hm hsmall
        have hN2R : (N : ℝ) ≤ 2 * (Ssmall.card : ℝ) := by exact_mod_cast hN2
        linarith
      · have hN2 : N ≤ 2 * T.card := by omega
        have hN2R : (N : ℝ) ≤ 2 * (T.card : ℝ) := by exact_mod_cast hN2
        linarith
      · intro i hi j hj
        have hj_not0 : j ∉ U i0 := (Finset.mem_sdiff.mp hj).2
        have hj_noti : j ∉ U i := fun hji => hj_not0 (hsub i hi hji)
        have hne : G i j ≠ true := fun ht => hj_noti (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)
        cases hval : G i j <;> simp_all

/-- Ordered `2 × 2` anti-matching `anti-I₂` via bicomplement of `I₂`. -/
theorem exists_linear_mono_antimatching_two :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (m n N : ℕ) (G : Bigraph m n),
        N ≤ m → N ≤ n →
        ¬ Contains G (fun i j : Fin 2 => decide (i.val ≠ j.val)) →
        ¬ Contains G (bicomplement (fun i j : Fin 2 => decide (i.val ≠ j.val))) →
        ∃ (S : Finset (Fin m)) (T : Finset (Fin n)) (c : Bool),
          ε * (N : ℝ) ≤ (S.card : ℝ) ∧ ε * (N : ℝ) ≤ (T.card : ℝ) ∧
          ∀ i ∈ S, ∀ j ∈ T, G i j = c := by
  have heq : bicomplement (fun i j : Fin 2 => decide (i.val ≠ j.val)) =
      (fun i j : Fin 2 => decide (i.val = j.val)) := by
    funext i j
    simp [bicomplement]
  apply has_linear_mono_of_bicomplement
  rw [heq]
  exact exists_linear_mono_matching_two

private theorem exists_linear_mono_row0_two_true_half {m n N : ℕ} (G : Bigraph m n)
    (hN : 8 < N) (hm : N ≤ m) (hn : N ≤ n)
    (hno : ¬ Contains G (fun i _ : Fin 2 => decide (i.val = 0)))
    (hhalf : n ≤ 2 * (Finset.univ.filter (fun j : Fin n => G ⟨0, by omega⟩ j = true)).card) :
    ∃ (S : Finset (Fin m)) (T : Finset (Fin n)),
      (1 / 8 : ℝ) * (N : ℝ) ≤ (S.card : ℝ) ∧ (1 / 8 : ℝ) * (N : ℝ) ≤ (T.card : ℝ) ∧
      ∀ i ∈ S, ∀ j ∈ T, G i j = true := by
  let i0 : Fin m := ⟨0, by omega⟩
  let T1 : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => G i0 j = true)
  have hAtMostOne : ∀ i : Fin m, 0 < i.val →
      (T1.filter (fun j => G i j = false)).card ≤ 1 := by
    intro i hi
    by_contra hgt
    have hlt1 : 1 < (T1.filter (fun j => G i j = false)).card := by omega
    obtain ⟨j1, hj1, j2, hj2, hjne⟩ := Finset.one_lt_card.mp hlt1
    have hj1T : G i0 j1 = true := (Finset.mem_filter.mp (Finset.mem_filter.mp hj1).1).2
    have hj1F : G i j1 = false := (Finset.mem_filter.mp hj1).2
    have hj2T : G i0 j2 = true := (Finset.mem_filter.mp (Finset.mem_filter.mp hj2).1).2
    have hj2F : G i j2 = false := (Finset.mem_filter.mp hj2).2
    apply hno
    let f : Fin 2 → Fin m := fun k => if k.val = 0 then i0 else i
    have hf : StrictMono f := by
      intro a b hab
      fin_cases a <;> fin_cases b
      · exact (lt_irrefl _ hab).elim
      · exact hi
      · exact (not_lt_of_gt (by decide : (0 : Fin 2) < 1) hab).elim
      · exact (lt_irrefl _ hab).elim
    rcases lt_or_gt_of_ne hjne with hjlt | hjgt
    · let g : Fin 2 → Fin n := fun k => if k.val = 0 then j1 else j2
      have hg : StrictMono g := by
        intro a b hab
        fin_cases a <;> fin_cases b
        · exact (lt_irrefl _ hab).elim
        · exact hjlt
        · exact (not_lt_of_gt (by decide : (0 : Fin 2) < 1) hab).elim
        · exact (lt_irrefl _ hab).elim
      refine ⟨f, g, hf, hg, fun a b => ?_⟩
      fin_cases a <;> fin_cases b <;> simp [f, g, hj1T, hj2T, hj1F, hj2F]
    · let g : Fin 2 → Fin n := fun k => if k.val = 0 then j2 else j1
      have hg : StrictMono g := by
        intro a b hab
        fin_cases a <;> fin_cases b
        · exact (lt_irrefl _ hab).elim
        · exact hjgt
        · exact (not_lt_of_gt (by decide : (0 : Fin 2) < 1) hab).elim
        · exact (lt_irrefl _ hab).elim
      refine ⟨f, g, hf, hg, fun a b => ?_⟩
      fin_cases a <;> fin_cases b <;> simp [f, g, hj1T, hj2T, hj1F, hj2F]
  let k : ℕ := T1.card / 2
  have hk_le : k ≤ T1.card := Nat.div_le_self T1.card 2
  obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hk_le
  have hk_sdiff : k ≤ (T1 \ A).card := by
    rw [Finset.card_sdiff_of_subset hAsub, hAcard]
    omega
  obtain ⟨B, hBsub_sdiff, hBcard⟩ := Finset.exists_subset_card_eq hk_sdiff
  have hBsub : B ⊆ T1 := Finset.Subset.trans hBsub_sdiff Finset.sdiff_subset
  have hABdisj : Disjoint A B :=
    Finset.disjoint_left.mpr fun x hxA hxB =>
      (Finset.mem_sdiff.mp (hBsub_sdiff hxB)).2 hxA
  let R : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => 0 < i.val)
  have hRcard : R.card = m - 1 := by
    have hRcompl : Finset.univ.filter (fun i : Fin m => ¬ (0 < i.val)) = {i0} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff, i0]
      omega
    have hsum := card_filter_add_not (Finset.univ : Finset (Fin m)) (fun i : Fin m => 0 < i.val)
    rw [hRcompl, Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at hsum
    change R.card + 1 = m at hsum
    omega
  let SA : Finset (Fin m) := R.filter (fun i => ∀ j ∈ A, G i j = true)
  let SB : Finset (Fin m) := R.filter (fun i => ∀ j ∈ B, G i j = true)
  have hRcov : R ⊆ SA ∪ SB := by
    intro i hi
    by_contra hnot
    rw [Finset.mem_union, not_or] at hnot
    have hnotA : ¬ (∀ j ∈ A, G i j = true) := fun h => hnot.1 (Finset.mem_filter.mpr ⟨hi, h⟩)
    have hnotB : ¬ (∀ j ∈ B, G i j = true) := fun h => hnot.2 (Finset.mem_filter.mpr ⟨hi, h⟩)
    push Not at hnotA hnotB
    obtain ⟨j1, hj1A, hj1ne⟩ := hnotA
    obtain ⟨j2, hj2B, hj2ne⟩ := hnotB
    have hj1F : G i j1 = false := by cases hval : G i j1 <;> simp_all
    have hj2F : G i j2 = false := by cases hval : G i j2 <;> simp_all
    have hj1mem : j1 ∈ T1.filter (fun j => G i j = false) :=
      Finset.mem_filter.mpr ⟨hAsub hj1A, hj1F⟩
    have hj2mem : j2 ∈ T1.filter (fun j => G i j = false) :=
      Finset.mem_filter.mpr ⟨hBsub hj2B, hj2F⟩
    have hjne : j1 ≠ j2 := fun hEq => Finset.disjoint_left.mp hABdisj hj1A (hEq ▸ hj2B)
    have hcard2 : 2 ≤ (T1.filter (fun j => G i j = false)).card := by
      have hpair : ({j1, j2} : Finset (Fin n)) ⊆ T1.filter (fun j => G i j = false) := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hj1mem
        · rw [Finset.mem_singleton.mp hx']
          exact hj2mem
      calc 2 = ({j1, j2} : Finset (Fin n)).card := (Finset.card_pair hjne).symm
        _ ≤ (T1.filter (fun j => G i j = false)).card := Finset.card_le_card hpair
    have hle1 := hAtMostOne i (Finset.mem_filter.mp hi).2
    omega
  have hSbound : m - 1 ≤ SA.card + SB.card := by
    calc m - 1 = R.card := hRcard.symm
      _ ≤ (SA ∪ SB).card := Finset.card_le_card hRcov
      _ ≤ SA.card + SB.card := Finset.card_union_le SA SB
  have hNk : N ≤ 8 * k := by
    have : N ≤ n := hn
    have : n ≤ 2 * T1.card := hhalf
    omega
  have hNkR : (1 / 8 : ℝ) * (N : ℝ) ≤ (k : ℝ) := by
    have hR : (N : ℝ) ≤ 8 * (k : ℝ) := by exact_mod_cast hNk
    linarith
  by_cases hSA : m - 1 ≤ 2 * SA.card
  · refine ⟨SA, A, ?_, ?_, fun i hi j hj => (Finset.mem_filter.mp hi).2 j hj⟩
    · have hN8 : N ≤ 8 * SA.card := by omega
      have hN8R : (N : ℝ) ≤ 8 * (SA.card : ℝ) := by exact_mod_cast hN8
      linarith
    · rw [hAcard]
      exact hNkR
  · have hSB : m - 1 ≤ 2 * SB.card := by omega
    refine ⟨SB, B, ?_, ?_, fun i hi j hj => (Finset.mem_filter.mp hi).2 j hj⟩
    · have hN8 : N ≤ 8 * SB.card := by omega
      have hN8R : (N : ℝ) ≤ 8 * (SB.card : ℝ) := by exact_mod_cast hN8
      linarith
    · rw [hBcard]
      exact hNkR

/-- Row-constant `2 × 2` pattern `[[1, 1], [0, 0]]` with constant `ε = 1 / 8`. -/
theorem exists_linear_mono_row0_two :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (m n N : ℕ) (G : Bigraph m n),
        N ≤ m → N ≤ n →
        ¬ Contains G (fun i _ : Fin 2 => decide (i.val = 0)) →
        ¬ Contains G (bicomplement (fun i _ : Fin 2 => decide (i.val = 0))) →
        ∃ (S : Finset (Fin m)) (T : Finset (Fin n)) (c : Bool),
          ε * (N : ℝ) ≤ (S.card : ℝ) ∧ ε * (N : ℝ) ≤ (T.card : ℝ) ∧
          ∀ i ∈ S, ∀ j ∈ T, G i j = c := by
  refine ⟨1 / 8, by norm_num, fun m n N G hm hn hno hnoc => ?_⟩
  by_cases hN8 : N ≤ 8
  · apply exists_mono_of_mul_le_one G _ hm hn
    have hR : (N : ℝ) ≤ 8 := by exact_mod_cast hN8
    linarith
  · have hNgt : 8 < N := by omega
    let i0 : Fin m := ⟨0, by omega⟩
    let T1 : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => G i0 j = true)
    let T0 : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => G i0 j = false)
    have hsum : T1.card + T0.card = n := by
      have hcomp : T0 = Finset.univ.filter (fun j : Fin n => ¬ (G i0 j = true)) := by
        ext j
        simp [T0]
      rw [hcomp]
      simpa [T1] using
        card_filter_add_not (Finset.univ : Finset (Fin n)) (fun j => G i0 j = true)
    by_cases hhalf : n ≤ 2 * T1.card
    · obtain ⟨S, T, hS, hT, hmono⟩ :=
        exists_linear_mono_row0_two_true_half G hNgt hm hn hno hhalf
      exact ⟨S, T, true, hS, hT, hmono⟩
    · have hhalf0 : n ≤ 2 * (Finset.univ.filter
          (fun j : Fin n => bicomplement G ⟨0, by omega⟩ j = true)).card := by
        have hfeq : Finset.univ.filter
            (fun j : Fin n => bicomplement G ⟨0, by omega⟩ j = true) = T0 := by
          ext j
          simp [T0, i0, bicomplement]
        rw [hfeq]
        omega
      have hno' : ¬ Contains (bicomplement G) (fun i _ : Fin 2 => decide (i.val = 0)) := by
        rwa [← contains_bicomplement_iff]
      obtain ⟨S, T, hS, hT, hmono⟩ :=
        exists_linear_mono_row0_two_true_half (bicomplement G) hNgt hm hn hno' hhalf0
      refine ⟨S, T, false, hS, hT, fun i hi j hj => ?_⟩
      have hij := hmono i hi j hj
      simp only [bicomplement, Bool.not_eq_true'] at hij
      exact hij

/-- Row-constant `2 × 2` pattern `[[0, 0], [1, 1]]` via bicomplement. -/
theorem exists_linear_mono_row1_two :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (m n N : ℕ) (G : Bigraph m n),
        N ≤ m → N ≤ n →
        ¬ Contains G (fun i _ : Fin 2 => decide (i.val = 1)) →
        ¬ Contains G (bicomplement (fun i _ : Fin 2 => decide (i.val = 1))) →
        ∃ (S : Finset (Fin m)) (T : Finset (Fin n)) (c : Bool),
          ε * (N : ℝ) ≤ (S.card : ℝ) ∧ ε * (N : ℝ) ≤ (T.card : ℝ) ∧
          ∀ i ∈ S, ∀ j ∈ T, G i j = c := by
  have heq : bicomplement (fun i _ : Fin 2 => decide (i.val = 1)) =
      (fun i _ : Fin 2 => decide (i.val = 0)) := by
    funext i _
    fin_cases i <;> rfl
  apply has_linear_mono_of_bicomplement
  rw [heq]
  exact exists_linear_mono_row0_two

/-- Column-constant `2 × 2` pattern `[[1, 0], [1, 0]]` via transpose. -/
theorem exists_linear_mono_col0_two :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (m n N : ℕ) (G : Bigraph m n),
        N ≤ m → N ≤ n →
        ¬ Contains G (fun _ j : Fin 2 => decide (j.val = 0)) →
        ¬ Contains G (bicomplement (fun _ j : Fin 2 => decide (j.val = 0))) →
        ∃ (S : Finset (Fin m)) (T : Finset (Fin n)) (c : Bool),
          ε * (N : ℝ) ≤ (S.card : ℝ) ∧ ε * (N : ℝ) ≤ (T.card : ℝ) ∧
          ∀ i ∈ S, ∀ j ∈ T, G i j = c :=
  has_linear_mono_of_transpose exists_linear_mono_row0_two

/-- Column-constant `2 × 2` pattern `[[0, 1], [0, 1]]` via transpose. -/
theorem exists_linear_mono_col1_two :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (m n N : ℕ) (G : Bigraph m n),
        N ≤ m → N ≤ n →
        ¬ Contains G (fun _ j : Fin 2 => decide (j.val = 1)) →
        ¬ Contains G (bicomplement (fun _ j : Fin 2 => decide (j.val = 1))) →
        ∃ (S : Finset (Fin m)) (T : Finset (Fin n)) (c : Bool),
          ε * (N : ℝ) ≤ (S.card : ℝ) ∧ ε * (N : ℝ) ≤ (T.card : ℝ) ∧
          ∀ i ∈ S, ∀ j ∈ T, G i j = c :=
  has_linear_mono_of_transpose exists_linear_mono_row1_two

/-! ### Part 4: Reduction of Conjecture 1.7 to `H1` and `H2` -/

/-- Infinite 1-row and 1-column ordered star-forest family (`a = 1 ∨ b = 1`). -/
def H1 : Prop :=
  ∀ (a b : ℕ) (H : Bigraph a b), (a = 1 ∨ b = 1) →
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (m n N : ℕ) (G : Bigraph m n),
        N ≤ m → N ≤ n → ¬ Contains G H → ¬ Contains G (bicomplement H) →
        ∃ (S : Finset (Fin m)) (T : Finset (Fin n)) (c : Bool),
          ε * (N : ℝ) ≤ (S.card : ℝ) ∧ ε * (N : ℝ) ≤ (T.card : ℝ) ∧
          ∀ i ∈ S, ∀ j ∈ T, G i j = c

/-- Remaining open case of Conjecture 1.7: non-constant acyclic ordered bigraphs with
`2 ≤ a` and `2 ≤ b`, excluding the six resolved `2 × 2` matching, anti-matching,
row-constant, and column-constant patterns. -/
def H2 : Prop :=
  ∀ (a b : ℕ) (H : Bigraph a b), (underlyingGraph H).IsAcyclic →
    2 ≤ a → 2 ≤ b →
    ¬ (∀ i j, H i j = false) →
    ¬ (∀ i j, H i j = true) →
    ¬ (a = 2 ∧ b = 2 ∧
        ((∀ i j, H i j = decide (i.val = j.val)) ∨
         (∀ i j, H i j = decide (i.val ≠ j.val)) ∨
         (∀ i j, H i j = decide (i.val = 0)) ∨
         (∀ i j, H i j = decide (i.val = 1)) ∨
         (∀ i j, H i j = decide (j.val = 0)) ∨
         (∀ i j, H i j = decide (j.val = 1)))) →
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (m n N : ℕ) (G : Bigraph m n),
        N ≤ m → N ≤ n → ¬ Contains G H → ¬ Contains G (bicomplement H) →
        ∃ (S : Finset (Fin m)) (T : Finset (Fin n)) (c : Bool),
          ε * (N : ℝ) ≤ (S.card : ℝ) ∧ ε * (N : ℝ) ≤ (T.card : ℝ) ∧
          ∀ i ∈ S, ∀ j ∈ T, G i j = c

/-- Reduction of `OMA.S_arxiv_2101_03537.main` to `H1` and `H2`. -/
theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2101_03537.main := by
  intro h1 h2 a b H hacyc
  by_cases hz : a = 0 ∨ b = 0
  · exact exists_linear_mono_of_zero H hz
  · by_cases h1d : a = 1 ∨ b = 1
    · exact h1 a b H h1d
    · have ha2 : 2 ≤ a := by omega
      have hb2 : 2 ≤ b := by omega
      by_cases hcf : ∀ i j, H i j = false
      · exact exists_linear_mono_of_const_false H hcf
      · by_cases hct : ∀ i j, H i j = true
        · exact exists_linear_mono_of_const_true H hct
        · by_cases h22 : a = 2 ∧ b = 2 ∧
              ((∀ i j, H i j = decide (i.val = j.val)) ∨
               (∀ i j, H i j = decide (i.val ≠ j.val)) ∨
               (∀ i j, H i j = decide (i.val = 0)) ∨
               (∀ i j, H i j = decide (i.val = 1)) ∨
               (∀ i j, H i j = decide (j.val = 0)) ∨
               (∀ i j, H i j = decide (j.val = 1)))
          · rcases h22 with ⟨rfl, rfl, hpat⟩
            rcases hpat with hp | hp | hp | hp | hp | hp
            · have hHeq : H = fun i j : Fin 2 => decide (i.val = j.val) :=
                funext fun i => funext fun j => hp i j
              rw [hHeq]
              exact exists_linear_mono_matching_two
            · have hHeq : H = fun i j : Fin 2 => decide (i.val ≠ j.val) :=
                funext fun i => funext fun j => hp i j
              rw [hHeq]
              exact exists_linear_mono_antimatching_two
            · have hHeq : H = fun i _ : Fin 2 => decide (i.val = 0) :=
                funext fun i => funext fun j => hp i j
              rw [hHeq]
              exact exists_linear_mono_row0_two
            · have hHeq : H = fun i _ : Fin 2 => decide (i.val = 1) :=
                funext fun i => funext fun j => hp i j
              rw [hHeq]
              exact exists_linear_mono_row1_two
            · have hHeq : H = fun _ j : Fin 2 => decide (j.val = 0) :=
                funext fun i => funext fun j => hp i j
              rw [hHeq]
              exact exists_linear_mono_col0_two
            · have hHeq : H = fun _ j : Fin 2 => decide (j.val = 1) :=
                funext fun i => funext fun j => hp i j
              rw [hHeq]
              exact exists_linear_mono_col1_two
          · exact h2 a b H hacyc ha2 hb2 hcf hct h22

end OMA.R_arxiv_2101_03537_R1
