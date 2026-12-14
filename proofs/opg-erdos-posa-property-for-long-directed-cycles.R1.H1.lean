import OMAReductions.R_opg_erdos_posa_property_for_long_directed_cycles_R1

/-!
# Erdős–Pósa property for long directed cycles in semicomplete digraphs

Credit: @bigdegenenergy

We prove `OMA.R_opg_erdos_posa_property_for_long_directed_cycles_R1.H1`: for every `ℓ ≥ 2` and
`n : ℕ`, setting `L = max (ℓ - 1) 2` and `t = n * (2 * L)`, every finite semicomplete digraph
either contains `n` pairwise vertex-disjoint directed cycles of length at least `ℓ`, or admits
a hitting set of size at most `t` meeting every directed cycle of length at least `ℓ`.

The proof proceeds in two steps:
1. **Chord shrinking:** In any semicomplete digraph, a directed cycle of length `m > 2 * L` has
   a chord between `c 0` and `c L`, yielding a strictly shorter directed cycle on a subset of
   its vertices of length `L + 1` or `m - L + 1` (both at least `ℓ`). By strong induction on `m`,
   every directed cycle of length at least `ℓ` contains the vertex set of a directed cycle of
   length in `[ℓ, 2 * L]`.
2. **Greedy packing / hitting-set induction:** Parameterizing by a forbidden vertex set `S : Finset V`,
   induction on `n` either finds `n` pairwise-disjoint cycles of length at least `ℓ` outside `S`,
   or produces a hitting set of size at most `n * (2 * L)` for all such cycles outside `S`.
-/

namespace OMA.P_opg_erdos_posa_property_for_long_directed_cycles_R1_H1

open OMA.S_opg_erdos_posa_property_for_long_directed_cycles

private lemma finRotate_val_of_lt {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) :
    (finRotate n i).val = i.val + 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [coe_finRotate_of_ne_last (Fin.ne_of_lt (by simp [Fin.lt_def]; omega))]

private lemma finRotate_val_last {n : ℕ} (i : Fin n) (hi : i.val + 1 = n) :
    (finRotate n i).val = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hlast : i = Fin.last k := Fin.ext (by simp; omega)
  subst hlast
  simp

private lemma prefix_shortcut {V : Type} {D : Digraph V} {m L : ℕ}
    {c : Fin m → V} (hc : IsDirectedCycle D c)
    (hLm : L < m) (hadj : D.Adj (c ⟨L, hLm⟩) (c ⟨0, by omega⟩)) :
    ∃ c' : Fin (L + 1) → V, IsDirectedCycle D c' ∧ Set.range c' ⊆ Set.range c := by
  let idx : Fin (L + 1) → Fin m := fun i => ⟨i.val, by omega⟩
  let c' : Fin (L + 1) → V := fun i => c (idx i)
  refine ⟨c', ⟨?_, ?_⟩, ?_⟩
  · intro i j hij
    have hidx : idx i = idx j := hc.1 hij
    exact Fin.ext (by simpa [idx] using congrArg Fin.val hidx)
  · intro i
    by_cases hil : i.val = L
    · have hrot : finRotate (L + 1) i = 0 := Fin.ext (finRotate_val_last i (by omega))
      dsimp only [c']
      rw [hrot]
      have hi_idx : idx i = ⟨L, hLm⟩ := Fin.ext hil
      have h0_idx : idx 0 = ⟨0, by omega⟩ := rfl
      rw [hi_idx, h0_idx]
      exact hadj
    · have hi_lt : i.val + 1 < L + 1 := by omega
      have hrot_idx : idx (finRotate (L + 1) i) = finRotate m (idx i) := by
        apply Fin.ext
        dsimp only [idx]
        rw [finRotate_val_of_lt i hi_lt, finRotate_val_of_lt (idx i) (by dsimp only [idx]; omega)]
      dsimp only [c']
      rw [hrot_idx]
      exact hc.2 (idx i)
  · rintro _ ⟨i, rfl⟩
    exact ⟨idx i, rfl⟩

private lemma suffix_shortcut {V : Type} {D : Digraph V} {m L : ℕ}
    {c : Fin m → V} (hc : IsDirectedCycle D c)
    (hL2 : 2 ≤ L) (hm : 2 * L < m) (hadj : D.Adj (c ⟨0, by omega⟩) (c ⟨L, by omega⟩)) :
    ∃ c' : Fin (m - L + 1) → V, IsDirectedCycle D c' ∧ Set.range c' ⊆ Set.range c := by
  let k := m - L + 1
  let idx : Fin k → Fin m := fun i => ⟨if i.val = 0 then 0 else L + i.val - 1, by split_ifs <;> omega⟩
  let c' : Fin k → V := fun i => c (idx i)
  refine ⟨c', ⟨?_, ?_⟩, ?_⟩
  · intro i j hij
    have hval : (idx i).val = (idx j).val := congrArg Fin.val (hc.1 hij)
    dsimp only [idx] at hval
    split_ifs at hval with hi0 hj0 hj0
    · exact Fin.ext (by omega)
    · omega
    · omega
    · exact Fin.ext (by omega)
  · intro i
    by_cases hi0 : i.val = 0
    · have hrot : finRotate k i = ⟨1, by omega⟩ :=
        Fin.ext (by rw [finRotate_val_of_lt i (by omega)]; simp [hi0])
      have hi_idx : idx i = ⟨0, by omega⟩ := Fin.ext (by simp [idx, hi0])
      have h1_idx : idx (finRotate k i) = ⟨L, by omega⟩ := by
        apply Fin.ext
        rw [hrot]
        simp [idx]
      dsimp only [c']
      rw [hi_idx, h1_idx]
      exact hadj
    · by_cases hilast : i.val + 1 < k
      · have hrot_idx : idx (finRotate k i) = finRotate m (idx i) := by
          apply Fin.ext
          have hrot_val : (finRotate k i).val = i.val + 1 := finRotate_val_of_lt i hilast
          have hrot_ne : (finRotate k i).val ≠ 0 := by omega
          have hm_lt : (idx i).val + 1 < m := by
            dsimp only [idx]
            rw [if_neg hi0]
            omega
          rw [finRotate_val_of_lt (idx i) hm_lt]
          dsimp only [idx]
          rw [if_neg hrot_ne, if_neg hi0, hrot_val]
          omega
        dsimp only [c']
        rw [hrot_idx]
        exact hc.2 (idx i)
      · have hrot_idx : idx (finRotate k i) = finRotate m (idx i) := by
          apply Fin.ext
          have hrot_val : (finRotate k i).val = 0 := finRotate_val_last i (by omega)
          have hm_last : (idx i).val + 1 = m := by
            dsimp only [idx]
            rw [if_neg hi0]
            omega
          rw [finRotate_val_last (idx i) hm_last]
          dsimp only [idx]
          rw [if_pos hrot_val]
        dsimp only [c']
        rw [hrot_idx]
        exact hc.2 (idx i)
  · rintro _ ⟨i, rfl⟩
    exact ⟨idx i, rfl⟩

private lemma shrink_cycle {V : Type} {D : Digraph V}
    (hsc : ∀ u v : V, u ≠ v → D.Adj u v ∨ D.Adj v u)
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    ∀ m : ℕ, ℓ ≤ m → ∀ c : Fin m → V, IsDirectedCycle D c →
      ∃ (m' : ℕ) (c' : Fin m' → V),
        ℓ ≤ m' ∧ m' ≤ 2 * max (ℓ - 1) 2 ∧ IsDirectedCycle D c' ∧ Set.range c' ⊆ Set.range c := by
  set L := max (ℓ - 1) 2
  have hL2 : 2 ≤ L := le_max_right _ _
  have hLℓ : ℓ ≤ L + 1 := by
    have : ℓ - 1 ≤ L := le_max_left _ _
    omega
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm c hc
    by_cases hm_le : m ≤ 2 * L
    · exact ⟨m, c, hm, hm_le, hc, Set.Subset.rfl⟩
    · have hm_gt : 2 * L < m := Nat.lt_of_not_ge hm_le
      have hLm : L < m := by omega
      have hne : c ⟨0, by omega⟩ ≠ c ⟨L, hLm⟩ := by
        intro heq
        have h0L : (⟨0, by omega⟩ : Fin m) = ⟨L, hLm⟩ := hc.1 heq
        have : (0 : ℕ) = L := congrArg Fin.val h0L
        omega
      rcases hsc (c ⟨0, by omega⟩) (c ⟨L, hLm⟩) hne with hadj0L | hadjL0
      · obtain ⟨c₁, hc₁, hsub₁⟩ := suffix_shortcut hc hL2 hm_gt hadj0L
        obtain ⟨m', c', hm'ℓ, hm'L, hc', hsub'⟩ :=
          ih (m - L + 1) (by omega) (by omega) c₁ hc₁
        exact ⟨m', c', hm'ℓ, hm'L, hc', hsub'.trans hsub₁⟩
      · obtain ⟨c₁, hc₁, hsub₁⟩ := prefix_shortcut hc hLm hadjL0
        obtain ⟨m', c', hm'ℓ, hm'L, hc', hsub'⟩ :=
          ih (L + 1) (by omega) hLℓ c₁ hc₁
        exact ⟨m', c', hm'ℓ, hm'L, hc', hsub'.trans hsub₁⟩

private lemma inductive_dichotomy {V : Type} [Fintype V] {D : Digraph V}
    (hsc : ∀ u v : V, u ≠ v → D.Adj u v ∨ D.Adj v u)
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    ∀ (n : ℕ) (S : Finset V),
      (∃ (len : Fin n → ℕ) (C : (j : Fin n) → Fin (len j) → V),
          (∀ j, ℓ ≤ len j ∧ IsDirectedCycle D (C j) ∧ ∀ i, C j i ∉ S) ∧
          ∀ i j, i ≠ j → Disjoint (Set.range (C i)) (Set.range (C j))) ∨
      (∃ T : Finset V, T.card ≤ n * (2 * max (ℓ - 1) 2) ∧
          ∀ (m : ℕ) (c : Fin m → V), ℓ ≤ m → IsDirectedCycle D c →
            (∀ i, c i ∉ S) → ∃ i, c i ∈ T) := by
  classical
  set L := max (ℓ - 1) 2
  intro n
  induction n with
  | zero =>
    intro S
    left
    refine ⟨Fin.elim0, fun j => j.elim0, fun j => j.elim0, fun i => i.elim0⟩
  | succ n ih =>
    intro S
    by_cases hcy : ∃ (m : ℕ) (c : Fin m → V), ℓ ≤ m ∧ IsDirectedCycle D c ∧ ∀ i, c i ∉ S
    · obtain ⟨m₀, c₀, hm₀, hc₀, hS₀⟩ := hcy
      obtain ⟨m₁, c₁, hm₁, hm₁L, hc₁, hsub₁⟩ := shrink_cycle hsc hℓ m₀ hm₀ c₀ hc₀
      have hS₁ : ∀ i, c₁ i ∉ S := by
        intro i
        have hi : c₁ i ∈ Set.range c₀ := hsub₁ ⟨i, rfl⟩
        rcases hi with ⟨k, hk⟩
        rw [← hk]
        exact hS₀ k
      let V₁ : Finset V := Finset.univ.image c₁
      have hV₁_card : V₁.card ≤ 2 * L := by
        calc
          V₁.card ≤ (Finset.univ : Finset (Fin m₁)).card := Finset.card_image_le
          _ = m₁ := Fintype.card_fin m₁
          _ ≤ 2 * L := hm₁L
      rcases ih (S ∪ V₁) with ⟨len, C, hC, hdisj⟩ | ⟨T', hT'card, hT'hit⟩
      · left
        let len' : Fin (n + 1) → ℕ
          | ⟨0, _⟩ => m₁
          | ⟨k + 1, hk⟩ => len ⟨k, Nat.lt_of_succ_lt_succ hk⟩
        let C' : (j : Fin (n + 1)) → Fin (len' j) → V
          | ⟨0, _⟩ => c₁
          | ⟨k + 1, hk⟩ => C ⟨k, Nat.lt_of_succ_lt_succ hk⟩
        refine ⟨len', C', ?_, ?_⟩
        · intro j
          rcases j with ⟨_ | k, hk⟩
          · exact ⟨hm₁, hc₁, hS₁⟩
          · obtain ⟨hlenk, hck, hSk⟩ := hC ⟨k, Nat.lt_of_succ_lt_succ hk⟩
            exact ⟨hlenk, hck, fun i hi => hSk i (Finset.mem_union_left V₁ hi)⟩
        · intro i j hij
          rcases i with ⟨_ | i, hi⟩ <;> rcases j with ⟨_ | j, hj⟩
          · exact absurd rfl hij
          · rw [Set.disjoint_left]
            rintro x ⟨a, rfl⟩ ⟨b, hb⟩
            dsimp [C'] at hb
            have hmem : C ⟨j, Nat.lt_of_succ_lt_succ hj⟩ b ∈ V₁ := by
              rw [hb]
              exact Finset.mem_image_of_mem c₁ (Finset.mem_univ a)
            exact (hC ⟨j, Nat.lt_of_succ_lt_succ hj⟩).2.2 b (Finset.mem_union_right S hmem)
          · rw [Set.disjoint_left]
            rintro x ⟨a, ha⟩ ⟨b, rfl⟩
            dsimp [C'] at ha
            have hmem : C ⟨i, Nat.lt_of_succ_lt_succ hi⟩ a ∈ V₁ := by
              rw [ha]
              exact Finset.mem_image_of_mem c₁ (Finset.mem_univ b)
            exact (hC ⟨i, Nat.lt_of_succ_lt_succ hi⟩).2.2 a (Finset.mem_union_right S hmem)
          · apply hdisj
            intro heq
            apply hij
            exact Fin.ext (by simpa using congrArg Fin.val heq)
      · right
        refine ⟨V₁ ∪ T', ?_, ?_⟩
        · calc
            (V₁ ∪ T').card ≤ V₁.card + T'.card := Finset.card_union_le V₁ T'
            _ ≤ 2 * L + n * (2 * L) := Nat.add_le_add hV₁_card hT'card
            _ = (n + 1) * (2 * L) := by ring
        · intro m c hm hc hSc
          by_cases hmeet : ∃ i, c i ∈ V₁
          · obtain ⟨i, hi⟩ := hmeet
            exact ⟨i, Finset.mem_union_left T' hi⟩
          · push Not at hmeet
            have hSV₁ : ∀ i, c i ∉ S ∪ V₁ := by
              intro i hi
              rcases Finset.mem_union.mp hi with hiS | hiV₁
              · exact hSc i hiS
              · exact hmeet i hiV₁
            obtain ⟨i, hi⟩ := hT'hit m c hm hc hSV₁
            exact ⟨i, Finset.mem_union_right V₁ hi⟩
    · right
      refine ⟨∅, Nat.zero_le _, ?_⟩
      intro m c hm hc hSc
      exact absurd ⟨m, c, hm, hc, hSc⟩ hcy

end OMA.P_opg_erdos_posa_property_for_long_directed_cycles_R1_H1

/-- Proof of `H1` (Erdős–Pósa property for directed cycles of length `≥ ℓ` in semicomplete
digraphs) via chord shrinking and greedy cycle extraction. -/
theorem OMA.solution : OMA.R_opg_erdos_posa_property_for_long_directed_cycles_R1.H1 := by
  intro ℓ hℓ n
  refine ⟨n * (2 * max (ℓ - 1) 2), fun V _ D hsc => ?_⟩
  rcases OMA.P_opg_erdos_posa_property_for_long_directed_cycles_R1_H1.inductive_dichotomy
      hsc hℓ n ∅ with ⟨len, C, hC, hdisj⟩ | ⟨T, hcard, hhit⟩
  · exact Or.inl ⟨len, C, fun j => ⟨(hC j).1, (hC j).2.1⟩, hdisj⟩
  · exact Or.inr ⟨T, hcard, fun m c hm hc => hhit m c hm hc (fun i => Finset.notMem_empty _)⟩
