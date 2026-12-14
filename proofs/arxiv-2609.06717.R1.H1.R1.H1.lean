import OMAReductions.R_arxiv_2609_06717_R1_H1_R1

/-!
# The structure theorem of Linusson and Verkama (arXiv:2408.15075, Theorem 2.6)

An indecomposable 1324-avoider of length `n` with at most `2n - 7` inversions is almost
decomposable. Equivalently: if a 1324-avoider is indecomposable and stays indecomposable when its
first entry, its entry `1`, its last entry or its entry `n` is deleted, it has at least `2n - 6`
inversions.
-/

namespace OMA.LV26

open OMA.S_arxiv_2609_06717 OMA.R_arxiv_2609_06717_R1_H1_R1

/-! ### Counting tools -/

/-- Distinct position gaps get distinct crossing inversions: take a crossing inversion of least
length for each gap. -/
theorem gap_injection {n : ℕ} (w : Equiv.Perm (Fin n)) (lo hi : ℕ) (G : Finset ℕ)
    (hG : ∀ m ∈ G, ∃ i j : Fin n, lo ≤ i.val ∧ i.val < m ∧ m ≤ j.val ∧ j.val ≤ hi ∧ w j < w i) :
    G.card ≤ (Finset.univ.filter fun ij : Fin n × Fin n =>
      lo ≤ ij.1.val ∧ ij.1 < ij.2 ∧ ij.2.val ≤ hi ∧ w ij.2 < w ij.1).card := by
  classical
  have hmin : ∀ m ∈ G, ∃ ij : Fin n × Fin n,
      (lo ≤ ij.1.val ∧ ij.1.val < m ∧ m ≤ ij.2.val ∧ ij.2.val ≤ hi ∧ w ij.2 < w ij.1) ∧
      ∀ ij' : Fin n × Fin n,
        (lo ≤ ij'.1.val ∧ ij'.1.val < m ∧ m ≤ ij'.2.val ∧ ij'.2.val ≤ hi ∧ w ij'.2 < w ij'.1) →
        ij.2.val - ij.1.val ≤ ij'.2.val - ij'.1.val := by
    intro m hm
    obtain ⟨i, j, h⟩ := hG m hm
    have hne : (Finset.univ.filter fun ij : Fin n × Fin n =>
        lo ≤ ij.1.val ∧ ij.1.val < m ∧ m ≤ ij.2.val ∧ ij.2.val ≤ hi ∧ w ij.2 < w ij.1).Nonempty :=
      ⟨(i, j), Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩
    obtain ⟨ij, hij, hle⟩ := Finset.exists_min_image _
      (fun ij : Fin n × Fin n => ij.2.val - ij.1.val) hne
    exact ⟨ij, (Finset.mem_filter.1 hij).2,
      fun ij' h' => hle ij' (Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩)⟩
  rcases G.eq_empty_or_nonempty with hG0 | ⟨m0, hm0⟩
  · rw [hG0]
    simp
  obtain ⟨i0, j0, _⟩ := hG m0 hm0
  have hnonempty : Nonempty (Fin n × Fin n) := ⟨(i0, j0)⟩
  choose! f hf using hmin
  have hlt : ∀ m ∈ G, ∀ m' ∈ G, m < m' → f m ≠ f m' := by
    intro m hm m' hm' hmm heq
    obtain ⟨⟨h1, h2, h3, h4, h5⟩, hmin1⟩ := hf m hm
    obtain ⟨⟨h1', h2', h3', h4', h5'⟩, hmin2⟩ := hf m' hm'
    rw [← heq] at h1' h2' h3' h4' h5' hmin2
    have hjn := (f m).2.isLt
    obtain ⟨x, hx⟩ : ∃ x : Fin n, x.val = m := ⟨⟨m, by omega⟩, rfl⟩
    by_cases hxi : w x < w (f m).1
    · have h6 := hmin1 ((f m).1, x) ⟨h1, h2, (show m ≤ x.val by omega),
        (show x.val ≤ hi by omega), hxi⟩
      simp only at h6
      omega
    · have hne : w (f m).1 ≠ w x := by
        intro h
        have h7 := congrArg Fin.val (w.injective h)
        omega
      have hgt : w (f m).1 < w x := lt_of_le_of_ne (not_lt.1 hxi) hne
      have h6 := hmin2 (x, (f m).2) ⟨(show lo ≤ x.val by omega), (show x.val < m' by omega),
        h3', h4', lt_trans h5 hgt⟩
      simp only at h6
      omega
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro m hm
    obtain ⟨⟨h1, h2, h3, h4, h5⟩, _⟩ := hf m (Finset.mem_coe.1 hm)
    exact Finset.mem_coe.2 (Finset.mem_filter.2
      ⟨Finset.mem_univ _, h1, Fin.lt_def.2 (by omega), h4, h5⟩)
  · intro m hm m' hm' heq
    rcases Nat.lt_trichotomy m m' with h | h | h
    · exact absurd heq (hlt m (Finset.mem_coe.1 hm) m' (Finset.mem_coe.1 hm') h)
    · exact h
    · exact absurd heq.symm (hlt m' (Finset.mem_coe.1 hm') m (Finset.mem_coe.1 hm) h)

/-- The number of positions whose value lies in a given set of values. -/
theorem card_preimage {n : ℕ} (w : Equiv.Perm (Fin n)) (V : Finset (Fin n)) :
    (Finset.univ.filter fun j : Fin n => w j ∈ V).card = V.card := by
  classical
  have h1 : (Finset.univ.filter fun j : Fin n => w j ∈ V) = V.image w.symm := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      exact ⟨w j, h, by simp⟩
    · rintro ⟨v, hv, rfl⟩
      simpa using hv
  rw [h1, Finset.card_image_of_injective _ w.symm.injective]

/-! ### The case where the first value is larger than the last value

No pattern condition is needed here (Linusson and Verkama, Lemma 2.18). -/

theorem caseB {n : ℕ} (w : Equiv.Perm (Fin n)) (F L : Fin n) (hF : F.val = 0)
    (hL : L.val + 1 = n) (hab : w L < w F) (nd1 : ¬ (∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < i.val → i.val < m → m ≤ j.val → w i < w j)) (nd3 : ¬ (∃ m : ℕ, 0 < m ∧ m + 1 < n ∧ ∀ i j : Fin n, i.val < m → m ≤ j.val → j.val + 1 < n → w i < w j)) :
    2 * n ≤ inversions w + 6 := by
  classical
  by_cases hn : n ≤ 3
  · omega
  have hn4 : 4 ≤ n := by omega
  -- every uncrossed middle gap forces the later middle entries above the last value
  have hu1 : ∀ m : ℕ, 2 ≤ m → m ≤ n - 2 →
      (¬ ∃ i j : Fin n, 1 ≤ i.val ∧ i.val < m ∧ m ≤ j.val ∧ j.val ≤ n - 2 ∧ w j < w i) →
      ∀ j : Fin n, m ≤ j.val → j.val + 1 < n → w L < w j := by
    intro m hm2 hmn hnc j hj hjn
    have h1 : ∃ i j : Fin n, 0 < i.val ∧ i.val < m ∧ m ≤ j.val ∧ ¬ (w i < w j) := by
      by_contra hcon
      apply nd1
      refine ⟨m, by omega, by omega, fun i j hi him hj => ?_⟩
      by_contra hlt
      exact hcon ⟨i, j, hi, him, hj, hlt⟩
    obtain ⟨i0, j1, hi0, hi0m, hj1, hnlt⟩ := h1
    have hne : w j1 ≠ w i0 := by
      intro h
      have h2 := congrArg Fin.val (w.injective h)
      omega
    have hlt : w j1 < w i0 := lt_of_le_of_ne (not_lt.1 hnlt) hne
    have hj1L : j1 = L := by
      by_contra hne'
      apply hnc
      have h2 : j1.val ≠ L.val := fun h => hne' (Fin.ext h)
      have h3 := j1.isLt
      exact ⟨i0, j1, by omega, hi0m, hj1, by omega, hlt⟩
    rw [hj1L] at hlt
    have h2 : ¬ (w j < w i0) := fun h => hnc ⟨i0, j, by omega, hi0m, hj, by omega, h⟩
    have hne2 : w i0 ≠ w j := by
      intro h
      have h3 := congrArg Fin.val (w.injective h)
      omega
    exact lt_trans hlt (lt_of_le_of_ne (not_lt.1 h2) hne2)
  -- and the earlier middle entries below the first value
  have hu2 : ∀ m : ℕ, 2 ≤ m → m ≤ n - 2 →
      (¬ ∃ i j : Fin n, 1 ≤ i.val ∧ i.val < m ∧ m ≤ j.val ∧ j.val ≤ n - 2 ∧ w j < w i) →
      ∀ i : Fin n, 0 < i.val → i.val < m → w i < w F := by
    intro m hm2 hmn hnc i hi him
    have h1 : ∃ i j : Fin n, i.val < m ∧ m ≤ j.val ∧ j.val + 1 < n ∧ ¬ (w i < w j) := by
      by_contra hcon
      apply nd3
      refine ⟨m, by omega, by omega, fun i j him hj hjn => ?_⟩
      by_contra hlt
      exact hcon ⟨i, j, him, hj, hjn, hlt⟩
    obtain ⟨i1, j0, hi1m, hj0, hj0n, hnlt⟩ := h1
    have hne : w j0 ≠ w i1 := by
      intro h
      have h2 := congrArg Fin.val (w.injective h)
      omega
    have hlt : w j0 < w i1 := lt_of_le_of_ne (not_lt.1 hnlt) hne
    have hi1F : i1 = F := by
      by_contra hne'
      apply hnc
      have h2 : i1.val ≠ F.val := fun h => hne' (Fin.ext h)
      exact ⟨i1, j0, by omega, hi1m, hj0, by omega, hlt⟩
    rw [hi1F] at hlt
    have h2 : ¬ (w j0 < w i) := fun h => hnc ⟨i, j0, by omega, him, hj0, by omega, h⟩
    have hne2 : w i ≠ w j0 := by
      intro h
      have h3 := congrArg Fin.val (w.injective h)
      omega
    exact lt_trans (lt_of_le_of_ne (not_lt.1 h2) hne2) hlt
  -- crossed and uncrossed middle gaps
  obtain ⟨G, hG⟩ : ∃ G : Finset ℕ, G = (Finset.Icc 2 (n - 2)).filter (fun m =>
      ∃ i j : Fin n, 1 ≤ i.val ∧ i.val < m ∧ m ≤ j.val ∧ j.val ≤ n - 2 ∧ w j < w i) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : Finset ℕ, U = (Finset.Icc 2 (n - 2)).filter (fun m =>
      ¬ ∃ i j : Fin n, 1 ≤ i.val ∧ i.val < m ∧ m ≤ j.val ∧ j.val ≤ n - 2 ∧ w j < w i) := ⟨_, rfl⟩
  have hGU : G.card + U.card = n - 3 := by
    rw [hG, hU, Finset.card_filter_add_card_filter_not, Nat.card_Icc]
    omega
  have hmid := gap_injection w 1 (n - 2) G (fun m hm => by
    rw [hG] at hm
    exact (Finset.mem_filter.1 hm).2)
  have hUmem : ∀ m ∈ U, 2 ≤ m ∧ m ≤ n - 2 ∧
      ¬ ∃ i j : Fin n, 1 ≤ i.val ∧ i.val < m ∧ m ≤ j.val ∧ j.val ≤ n - 2 ∧ w j < w i := by
    intro m hm
    rw [hU, Finset.mem_filter, Finset.mem_Icc] at hm
    exact ⟨hm.1.1, hm.1.2, hm.2⟩
  -- middle entries below the first value, and above the last value
  obtain ⟨AF, hAF⟩ : ∃ AF : Finset (Fin n), AF = Finset.univ.filter (fun x : Fin n =>
      0 < x.val ∧ x.val + 1 < n ∧ w x < w F) := ⟨_, rfl⟩
  obtain ⟨AL, hAL⟩ : ∃ AL : Finset (Fin n), AL = Finset.univ.filter (fun x : Fin n =>
      0 < x.val ∧ x.val + 1 < n ∧ w L < w x) := ⟨_, rfl⟩
  have hmemF : ∀ x : Fin n, x ∈ AF ↔ 0 < x.val ∧ x.val + 1 < n ∧ w x < w F := by
    intro x
    rw [hAF, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
  have hmemL : ∀ x : Fin n, x ∈ AL ↔ 0 < x.val ∧ x.val + 1 < n ∧ w L < w x := by
    intro x
    rw [hAL, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
  have hunion : n - 2 ≤ (AF ∪ AL).card := by
    have hsub : Finset.Ioo F L ⊆ AF ∪ AL := by
      intro x hx
      rw [Finset.mem_Ioo, Fin.lt_def, Fin.lt_def] at hx
      rw [Finset.mem_union, hmemF, hmemL]
      by_cases h : w x < w F
      · exact Or.inl ⟨by omega, by omega, h⟩
      · have hne : w F ≠ w x := by
          intro h'
          have h2 := congrArg Fin.val (w.injective h')
          omega
        exact Or.inr ⟨by omega, by omega, lt_trans hab (lt_of_le_of_ne (not_lt.1 h) hne)⟩
    have hcard := Finset.card_le_card hsub
    rw [Fin.card_Ioo] at hcard
    omega
  have hinter : U.card ≤ (AF ∩ AL).card + 1 := by
    by_cases hne : U.Nonempty
    · have hle : (U.erase (U.max' hne)).card ≤ (AF ∩ AL).card := by
        refine Finset.card_le_card_of_injOn
          (fun m => if h : m < n then (⟨m, h⟩ : Fin n) else F) ?_ ?_
        · intro m hm
          have hm' := Finset.mem_coe.1 hm
          have hlt := Finset.lt_max'_of_mem_erase_max' U hne hm'
          obtain ⟨a1, a2, a3⟩ := hUmem m (Finset.mem_of_mem_erase hm')
          obtain ⟨b1, b2, b3⟩ := hUmem _ (Finset.max'_mem U hne)
          have hmn : m < n := by omega
          simp only [dif_pos hmn]
          rw [Finset.mem_coe, Finset.mem_inter, hmemF, hmemL]
          refine ⟨⟨by simp only []; omega, by simp only []; omega, ?_⟩,
            ⟨by simp only []; omega, by simp only []; omega, ?_⟩⟩
          · exact hu2 _ b1 b2 b3 ⟨m, hmn⟩ (by simp only []; omega) (by simp only []; omega)
          · exact hu1 m a1 a2 a3 ⟨m, hmn⟩ (by simp only []; omega) (by simp only []; omega)
        · intro m hm m' hm' heq
          have a := hUmem m (Finset.mem_of_mem_erase (Finset.mem_coe.1 hm))
          have a' := hUmem m' (Finset.mem_of_mem_erase (Finset.mem_coe.1 hm'))
          have hmn : m < n := by omega
          have hmn' : m' < n := by omega
          simp only [dif_pos hmn, dif_pos hmn'] at heq
          exact congrArg Fin.val heq
      rw [Finset.card_erase_of_mem (Finset.max'_mem U hne)] at hle
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne]
      simp
  have hsum := Finset.card_union_add_card_inter AF AL
  -- the inversions found
  have hcount : (Finset.univ.filter fun ij : Fin n × Fin n =>
      1 ≤ ij.1.val ∧ ij.1 < ij.2 ∧ ij.2.val ≤ n - 2 ∧ w ij.2 < w ij.1).card +
      AF.card + AL.card + 1 ≤ inversions w := by
    unfold inversions
    have hd1 : Disjoint (Finset.univ.filter fun ij : Fin n × Fin n =>
        1 ≤ ij.1.val ∧ ij.1 < ij.2 ∧ ij.2.val ≤ n - 2 ∧ w ij.2 < w ij.1)
        (AF.image fun x => (F, x)) := by
      rw [Finset.disjoint_left]
      intro ij h1 h2
      rw [Finset.mem_filter] at h1
      rw [Finset.mem_image] at h2
      obtain ⟨x, _, rfl⟩ := h2
      have h3 := h1.2.1
      simp only at h3
      omega
    have hd2 : Disjoint ((Finset.univ.filter fun ij : Fin n × Fin n =>
        1 ≤ ij.1.val ∧ ij.1 < ij.2 ∧ ij.2.val ≤ n - 2 ∧ w ij.2 < w ij.1) ∪
        (AF.image fun x => (F, x))) (AL.image fun x => (x, L)) := by
      rw [Finset.disjoint_left]
      intro ij h1 h2
      rw [Finset.mem_image] at h2
      obtain ⟨x, hx, rfl⟩ := h2
      rw [hmemL] at hx
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_image] at h1
      rcases h1 with h1 | ⟨y, _, hy⟩
      · have h3 := h1.2.2.2.1
        simp only at h3
        omega
      · have h3 := congrArg Fin.val (congrArg Prod.fst hy)
        simp only at h3
        omega
    have hd3 : Disjoint (((Finset.univ.filter fun ij : Fin n × Fin n =>
        1 ≤ ij.1.val ∧ ij.1 < ij.2 ∧ ij.2.val ≤ n - 2 ∧ w ij.2 < w ij.1) ∪
        (AF.image fun x => (F, x))) ∪ (AL.image fun x => (x, L)))
        ({(F, L)} : Finset (Fin n × Fin n)) := by
      rw [Finset.disjoint_left]
      intro ij h1 h2
      rw [Finset.mem_singleton] at h2
      subst h2
      rw [Finset.mem_union, Finset.mem_union, Finset.mem_filter, Finset.mem_image,
        Finset.mem_image] at h1
      rcases h1 with (h1 | ⟨y, hy, hy'⟩) | ⟨y, hy, hy'⟩
      · have h3 := h1.2.1
        simp only at h3
        omega
      · rw [hmemF] at hy
        have h3 := congrArg Fin.val (congrArg Prod.snd hy')
        simp only at h3
        omega
      · rw [hmemL] at hy
        have h3 := congrArg Fin.val (congrArg Prod.fst hy')
        simp only at h3
        omega
    have hsub : (((Finset.univ.filter fun ij : Fin n × Fin n =>
        1 ≤ ij.1.val ∧ ij.1 < ij.2 ∧ ij.2.val ≤ n - 2 ∧ w ij.2 < w ij.1) ∪
        (AF.image fun x => (F, x))) ∪ (AL.image fun x => (x, L))) ∪
        ({(F, L)} : Finset (Fin n × Fin n)) ⊆
        Finset.univ.filter fun ij : Fin n × Fin n => ij.1 < ij.2 ∧ w ij.2 < w ij.1 := by
      intro ij h1
      rw [Finset.mem_union, Finset.mem_union, Finset.mem_union, Finset.mem_filter,
        Finset.mem_image, Finset.mem_image, Finset.mem_singleton] at h1
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases h1 with ((h1 | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩) | rfl
      · exact ⟨h1.2.2.1, h1.2.2.2.2⟩
      · rw [hmemF] at hy
        exact ⟨Fin.lt_def.2 (by simp only []; omega), hy.2.2⟩
      · rw [hmemL] at hy
        exact ⟨Fin.lt_def.2 (by simp only []; omega), hy.2.2⟩
      · exact ⟨Fin.lt_def.2 (by simp only []; omega), hab⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
      Finset.card_union_of_disjoint hd1,
      Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).2),
      Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).1),
      Finset.card_singleton] at hcard
    exact hcard
  omega

/-! ### Structure of an avoider whose first value is below its last value and whose minimum is
left of its maximum

`F`, `L` are the first and the last position, `Mn`, `Mx` the positions of the minimum and of the
maximum. -/

/-- An entry between the minimum and the maximum whose value is below the first value lies below
the second entry. Otherwise the permutation without its first entry is decomposable. -/
theorem second_above {n : ℕ} (w : Equiv.Perm (Fin n)) (hav : Avoids1324 w) (nd1 : ¬ (∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < i.val → i.val < m → m ≤ j.val → w i < w j))
    (F L Mn Mx x : Fin n) (hF : F.val = 0) (hL : L.val + 1 = n)
    (hMn : (w Mn).val = 0) (hMx : (w Mx).val + 1 = n)
    (hab : w F < w L) (hpx : Mn < x) (hxq : x < Mx) (hxa : w x < w F) :
    2 ≤ Mn.val ∧ ∀ F' : Fin n, F'.val = 1 → w x < w F' := by
  rw [avoids_iff] at hav
  rw [Fin.lt_def] at hpx hxq
  have hwlt : ∀ i j : Fin n, i ≠ j → ¬ (w j < w i) → w i < w j := by
    intro i j hij h
    exact lt_of_le_of_ne (not_lt.1 h) (fun h' => hij (w.injective h'))
  have hpos : ∀ i : Fin n, i ≠ Mn → w Mn < w i := by
    intro i hi
    rw [Fin.lt_def, hMn]
    have h1 : (w i).val ≠ (w Mn).val := fun h => hi (w.injective (Fin.ext h))
    omega
  have hmax : ∀ i : Fin n, i ≠ Mx → w i < w Mx := by
    intro i hi
    rw [Fin.lt_def]
    have h1 : (w i).val ≠ (w Mx).val := fun h => hi (w.injective (Fin.ext h))
    have h2 := (w i).isLt
    omega
  have hne : ∀ i j : Fin n, i.val ≠ j.val → i ≠ j := fun i j h h' => h (congrArg Fin.val h')
  -- everything to the right of `x` is above `x`
  have hright : ∀ j : Fin n, x.val < j.val → w x < w j := by
    intro j hj
    apply hwlt x j (hne _ _ (by omega))
    intro hlt
    by_cases hjq : j.val < Mx.val
    · exact hav ⟨Mn, x, j, Mx, Fin.lt_def.2 hpx, Fin.lt_def.2 hj, Fin.lt_def.2 hjq,
        hpos j (hne _ _ (by omega)), hlt, hmax x (hne _ _ (by omega))⟩
    · by_cases hjq' : j = Mx
      · rw [hjq'] at hlt
        exact absurd (hmax x (hne _ _ (by omega))) (not_lt.2 hlt.le)
      · by_cases hjL : j = L
        · rw [hjL] at hlt
          exact absurd (lt_trans hlt hxa) (not_lt.2 hab.le)
        · have hjn := j.isLt
          have h1 : j.val ≠ L.val := fun h => hjL (Fin.ext h)
          exact hav ⟨Mn, x, j, L, Fin.lt_def.2 hpx, Fin.lt_def.2 hj, Fin.lt_def.2 (by omega),
            hpos j (hne _ _ (by omega)), hlt, lt_trans hxa hab⟩
  by_contra hcon
  apply nd1
  have hMn0 : 0 < Mn.val := by
    by_contra h0
    have h2 : Mn = F := Fin.ext (by omega)
    rw [← h2, Fin.lt_def, hMn] at hxa
    omega
  refine ⟨x.val, by omega, x.isLt, fun i j hi hix hj => ?_⟩
  have hleft : w i < w x := by
    apply hwlt i x (hne _ _ (by omega))
    intro hlt
    by_cases hip : Mn.val < i.val
    · exact hav ⟨Mn, i, x, Mx, Fin.lt_def.2 hip, Fin.lt_def.2 hix, Fin.lt_def.2 hxq,
        hpos x (hne _ _ (by omega)), hlt, hmax i (hne _ _ (by omega))⟩
    · by_cases hip' : i = Mn
      · rw [hip'] at hlt
        exact absurd (hpos x (hne _ _ (by omega))) (not_lt.2 hlt.le)
      · have h1 : i.val ≠ Mn.val := fun h => hip' (Fin.ext h)
        have h2 : 2 ≤ Mn.val := by omega
        have h3 : ∃ F' : Fin n, F'.val = 1 ∧ ¬ (w x < w F') := by
          by_contra h4
          apply hcon
          refine ⟨h2, fun F' hF' => ?_⟩
          by_contra h5
          exact h4 ⟨F', hF', h5⟩
        obtain ⟨F', hF', hF'x⟩ := h3
        have h4 : w F' < w x := hwlt F' x (hne _ _ (by omega)) hF'x
        by_cases hiF' : i = F'
        · rw [hiF'] at hlt
          exact absurd h4 (not_lt.2 hlt.le)
        · have h5 : i.val ≠ F'.val := fun h => hiF' (Fin.ext h)
          exact hav ⟨F', i, x, Mx, Fin.lt_def.2 (by omega), Fin.lt_def.2 hix, Fin.lt_def.2 hxq,
            h4, hlt, hmax i (hne _ _ (by omega))⟩
  by_cases hjx : j = x
  · rw [hjx]
    exact hleft
  · have h1 : j.val ≠ x.val := fun h => hjx (Fin.ext h)
    exact lt_trans hleft (hright j (by omega))

/-- An entry between the minimum and the maximum has a value below the first value or above the
last value. Otherwise the permutation has a cut at this entry. -/
theorem between_not_mid {n : ℕ} (w : Equiv.Perm (Fin n)) (hav : Avoids1324 w)
    (hind : ¬ (∃ t : ℕ, 0 < t ∧ t < n ∧ ∀ i : Fin n, i.val < t ↔ (w i).val < t)) (F L Mn Mx x : Fin n) (hF : F.val = 0) (hL : L.val + 1 = n)
    (hMn : (w Mn).val = 0) (hMx : (w Mx).val + 1 = n)
    (hpx : Mn < x) (hxq : x < Mx) : w x < w F ∨ w L < w x := by
  classical
  rw [avoids_iff] at hav
  rw [Fin.lt_def] at hpx hxq
  by_contra hcon
  have hwlt : ∀ i j : Fin n, i ≠ j → ¬ (w j < w i) → w i < w j := by
    intro i j hij h
    exact lt_of_le_of_ne (not_lt.1 h) (fun h' => hij (w.injective h'))
  have hne : ∀ i j : Fin n, i.val ≠ j.val → i ≠ j := fun i j h h' => h (congrArg Fin.val h')
  have hpos : ∀ i : Fin n, i ≠ Mn → w Mn < w i := by
    intro i hi
    rw [Fin.lt_def, hMn]
    have h1 : (w i).val ≠ (w Mn).val := fun h => hi (w.injective (Fin.ext h))
    omega
  have hmax : ∀ i : Fin n, i ≠ Mx → w i < w Mx := by
    intro i hi
    rw [Fin.lt_def]
    have h1 : (w i).val ≠ (w Mx).val := fun h => hi (w.injective (Fin.ext h))
    have h2 := (w i).isLt
    omega
  have hMxn := Mx.isLt
  have hFx : w F < w x := hwlt F x (hne _ _ (by omega)) (fun h => hcon (Or.inl h))
  have hxL : w x < w L := hwlt x L (hne _ _ (by omega)) (fun h => hcon (Or.inr h))
  have hleft : ∀ u : Fin n, u.val < x.val → w u < w x := by
    intro u hu
    apply hwlt u x (hne _ _ (by omega))
    intro hlt
    by_cases hup : Mn.val < u.val
    · exact hav ⟨Mn, u, x, Mx, Fin.lt_def.2 hup, Fin.lt_def.2 hu, Fin.lt_def.2 hxq,
        hpos x (hne _ _ (by omega)), hlt, hmax u (hne _ _ (by omega))⟩
    · by_cases hu' : u = Mn
      · rw [hu'] at hlt
        exact absurd (hpos x (hne _ _ (by omega))) (not_lt.2 hlt.le)
      · by_cases huF : u = F
        · rw [huF] at hlt
          exact absurd hFx (not_lt.2 hlt.le)
        · have h1 : u.val ≠ F.val := fun h => huF (Fin.ext h)
          exact hav ⟨F, u, x, Mx, Fin.lt_def.2 (by omega), Fin.lt_def.2 hu, Fin.lt_def.2 hxq,
            hFx, hlt, hmax u (hne _ _ (by omega))⟩
  have hright : ∀ j : Fin n, x.val < j.val → w x < w j := by
    intro j hj
    apply hwlt x j (hne _ _ (by omega))
    intro hlt
    by_cases hjq : j.val < Mx.val
    · exact hav ⟨Mn, x, j, Mx, Fin.lt_def.2 hpx, Fin.lt_def.2 hj, Fin.lt_def.2 hjq,
        hpos j (hne _ _ (by omega)), hlt, hmax x (hne _ _ (by omega))⟩
    · by_cases hjq' : j = Mx
      · rw [hjq'] at hlt
        exact absurd (hmax x (hne _ _ (by omega))) (not_lt.2 hlt.le)
      · by_cases hjL : j = L
        · rw [hjL] at hlt
          exact absurd hxL (not_lt.2 hlt.le)
        · have hjn := j.isLt
          have h1 : j.val ≠ L.val := fun h => hjL (Fin.ext h)
          exact hav ⟨Mn, x, j, L, Fin.lt_def.2 hpx, Fin.lt_def.2 hj, Fin.lt_def.2 (by omega),
            hpos j (hne _ _ (by omega)), hlt, hxL⟩
  have hbelow : ∀ u ∈ Finset.Iio x, ∀ y, y ∉ Finset.Iio x → w u < w y := by
    intro u hu y hy
    rw [Finset.mem_Iio, Fin.lt_def] at hu hy
    by_cases hyx : y = x
    · rw [hyx]
      exact hleft u hu
    · have h1 : y.val ≠ x.val := fun h => hyx (Fin.ext h)
      exact lt_trans (hleft u hu) (hright y (by omega))
  have hsm := block_small w _ hbelow
  have hlg := block_large w _ hsm
  rw [Fin.card_Iio] at hsm hlg
  apply hind
  refine ⟨x.val, by omega, x.isLt, fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
  · exact hsm i (by rw [Finset.mem_Iio, Fin.lt_def]; exact hi)
  · by_contra h
    have h1 := hlg i (by rw [Finset.mem_Iio, Fin.lt_def]; exact h)
    omega

/-- An inversion that the counting below needs in one special configuration. Otherwise the
permutation without its first entry is decomposable. -/
theorem extra_inversion {n : ℕ} (w : Equiv.Perm (Fin n)) (hav : Avoids1324 w) (nd1 : ¬ (∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < i.val → i.val < m → m ≤ j.val → w i < w j))
    (F L Mn Mx : Fin n) (hF : F.val = 0) (hL : L.val + 1 = n)
    (hMn : (w Mn).val = 0) (hMx : (w Mx).val + 1 = n)
    (hpq : Mn < Mx) (hp : 0 < Mn.val) :
    (∃ u : Fin n, 0 < u.val ∧ u < Mn ∧ w L < w u) ∨
    (∃ i j : Fin n, 0 < i.val ∧ i < Mn ∧ Mx < j ∧ w j < w F ∧ w j < w i) := by
  classical
  rw [avoids_iff] at hav
  rw [Fin.lt_def] at hpq
  by_contra hcon
  have hwlt : ∀ i j : Fin n, i ≠ j → ¬ (w j < w i) → w i < w j := by
    intro i j hij h
    exact lt_of_le_of_ne (not_lt.1 h) (fun h' => hij (w.injective h'))
  have hne : ∀ i j : Fin n, i.val ≠ j.val → i ≠ j := fun i j h h' => h (congrArg Fin.val h')
  have hpos : ∀ i : Fin n, i ≠ Mn → w Mn < w i := by
    intro i hi
    rw [Fin.lt_def, hMn]
    have h1 : (w i).val ≠ (w Mn).val := fun h => hi (w.injective (Fin.ext h))
    omega
  have hmax : ∀ i : Fin n, i ≠ Mx → w i < w Mx := by
    intro i hi
    rw [Fin.lt_def]
    have h1 : (w i).val ≠ (w Mx).val := fun h => hi (w.injective (Fin.ext h))
    have h2 := (w i).isLt
    omega
  have hMxn := Mx.isLt
  -- the first position after the minimum whose value is at least the last value
  have hex : ∃ m : ℕ, ∃ x : Fin n, x.val = m ∧ Mn.val < x.val ∧ w L ≤ w x :=
    ⟨L.val, L, rfl, by omega, le_refl _⟩
  obtain ⟨m, ⟨xm, hxm, hpxm, hLxm⟩, hmmin⟩ : ∃ m : ℕ,
      (∃ x : Fin n, x.val = m ∧ Mn.val < x.val ∧ w L ≤ w x) ∧
      ∀ k : ℕ, k < m → ¬ ∃ x : Fin n, x.val = k ∧ Mn.val < x.val ∧ w L ≤ w x :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
  -- every entry before position `m`, except the first, is below the last value
  have hlow : ∀ i : Fin n, 0 < i.val → i.val < m → w i < w L := by
    intro i hi him
    have hxmn := xm.isLt
    apply hwlt i L (hne _ _ (by omega))
    intro hlt
    by_cases hip : Mn.val < i.val
    · exact hmmin i.val him ⟨i, rfl, hip, hlt.le⟩
    · by_cases hip' : i = Mn
      · rw [hip'] at hlt
        exact absurd (hpos L (hne _ _ (by omega))) (not_lt.2 hlt.le)
      · have h1 : i.val ≠ Mn.val := fun h => hip' (Fin.ext h)
        exact hcon (Or.inl ⟨i, hi, Fin.lt_def.2 (by omega), hlt⟩)
  apply nd1
  refine ⟨m, by omega, by rw [← hxm]; exact xm.isLt, fun i j hi him hj => ?_⟩
  have hiL := hlow i hi him
  by_cases hjL : j = L
  · rw [hjL]
    exact hiL
  have hjL' : j.val ≠ L.val := fun h => hjL (Fin.ext h)
  have hjn := j.isLt
  by_cases hLj : w L < w j
  · exact lt_trans hiL hLj
  have hjlt : w j < w L := hwlt j L hjL hLj
  -- `j` is to the right of the maximum
  have hjq : Mx.val < j.val := by
    by_contra h
    by_cases hjq' : j = Mx
    · rw [hjq'] at hjlt
      exact absurd (hmax L (Ne.symm (hjq' ▸ hjL))) (not_lt.2 hjlt.le)
    · have h1 : j.val ≠ Mx.val := fun h' => hjq' (Fin.ext h')
      by_cases hjm : j = xm
      · rw [hjm] at hjlt
        exact absurd hjlt (not_lt.2 hLxm)
      · have h2 : j.val ≠ xm.val := fun h' => hjm (Fin.ext h')
        exact hav ⟨Mn, xm, j, Mx, Fin.lt_def.2 hpxm, Fin.lt_def.2 (by omega),
          Fin.lt_def.2 (by omega), hpos j (hne _ _ (by omega)),
          lt_of_lt_of_le hjlt hLxm, hmax xm (hne _ _ (by omega))⟩
  apply hwlt i j (hne _ _ (by omega))
  intro hlt
  by_cases hip : Mn.val < i.val
  · exact hav ⟨Mn, i, j, L, Fin.lt_def.2 hip, Fin.lt_def.2 (by omega), Fin.lt_def.2 (by omega),
      hpos j (hne _ _ (by omega)), hlt, hiL⟩
  · by_cases hip' : i = Mn
    · rw [hip'] at hlt
      exact absurd (hpos j (hne _ _ (by omega))) (not_lt.2 hlt.le)
    · have h1 : i.val ≠ Mn.val := fun h => hip' (Fin.ext h)
      by_cases hjF : w j < w F
      · exact hcon (Or.inr ⟨i, j, hi, Fin.lt_def.2 (by omega), Fin.lt_def.2 hjq, hjF, hlt⟩)
      · have hFj : w F < w j := hwlt F j (hne _ _ (by omega)) hjF
        exact hav ⟨F, i, j, L, Fin.lt_def.2 (by omega), Fin.lt_def.2 (by omega),
          Fin.lt_def.2 (by omega), hFj, hlt, hiL⟩

/-! ### Half of the count

The inversions whose left entry is left of the minimum and whose right entry is below the first
value. Four disjoint families: the first entry with every smaller entry; the entries before the
minimum with the minimum; the second entry with the low entries between minimum and maximum; the
entries left of the minimum with value between first and last value, each with the entry of
value `1`. -/

theorem half_count {n : ℕ} (w : Equiv.Perm (Fin n)) (hav : Avoids1324 w)
    (nd1 : ¬ (∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < i.val → i.val < m → m ≤ j.val → w i < w j)) (nd2 : ¬ (∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < (w i).val → (w i).val < m → m ≤ (w j).val → i < j))
    (F L Mn Mx : Fin n) (hF : F.val = 0) (hL : L.val + 1 = n)
    (hMn : (w Mn).val = 0) (hMx : (w Mx).val + 1 = n) (hab : w F < w L) (hpq : Mn < Mx) :
    (w F).val + (Mn.val - 1) +
      (Finset.univ.filter fun x : Fin n => Mn < x ∧ x < Mx ∧ w x < w F).card +
      (Finset.univ.filter fun y : Fin n => y < Mn ∧ w F < w y ∧ w y < w L).card ≤
    (Finset.univ.filter fun ij : Fin n × Fin n => ij.1 < ij.2 ∧ w ij.2 < w ij.1 ∧
      ij.1 < Mn ∧ w ij.2 < w F ∧ ¬ (w L < w ij.1 ∧ Mx < ij.2)).card := by
  classical
  have hn : 2 ≤ n := by
    have h1 := Mx.isLt
    rw [Fin.lt_def] at hpq
    omega
  obtain ⟨F', hF'⟩ : ∃ F' : Fin n, F'.val = 1 := ⟨⟨1, by omega⟩, rfl⟩
  obtain ⟨N', hN'⟩ : ∃ N' : Fin n, (w N').val = 1 :=
    ⟨w.symm ⟨1, by omega⟩, by rw [Equiv.apply_symm_apply]⟩
  have hne : ∀ i j : Fin n, i.val ≠ j.val → i ≠ j := fun i j h h' => h (congrArg Fin.val h')
  have hwne : ∀ i j : Fin n, i ≠ j → (w i).val ≠ (w j).val :=
    fun i j h h' => h (w.injective (Fin.ext h'))
  have hsF : w.symm F = Mn := by
    rw [Equiv.symm_apply_eq]
    exact Fin.ext (by rw [hMn, hF])
  have hsL : w.symm L = Mx := by
    rw [Equiv.symm_apply_eq]
    exact Fin.ext (by omega)
  -- the low entries between minimum and maximum
  have hBL : ∀ x : Fin n, Mn < x → x < Mx → w x < w F → 2 ≤ Mn.val ∧ w x < w F' := by
    intro x h1 h2 h3
    have h4 := second_above w hav nd1 F L Mn Mx x hF hL hMn hMx hab h1 h2 h3
    exact ⟨h4.1, h4.2 F' hF'⟩
  -- the middle-valued entries left of the minimum: the same statement for the inverse
  have hAM : ∀ y : Fin n, y < Mn → w F < w y → w y < w L → 2 ≤ (w F).val ∧ y < N' := by
    intro y h1 h2 h3
    have h4 := second_above w.symm ((avoids_symm w).2 hav) (fun h => nd2 ((d2_iff w).2 h))
      F L (w F) (w L) (w y) hF hL (by rw [Equiv.symm_apply_apply]; exact hF)
      (by rw [Equiv.symm_apply_apply]; exact hL) (by rw [hsF, hsL]; exact hpq) h2 h3
      (by rw [Equiv.symm_apply_apply, hsF]; exact h1)
    have h5 := h4.2 (w N') hN'
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h5
    exact ⟨h4.1, h5⟩
  -- the special configuration and its extra inversion
  obtain ⟨coll, hcoll⟩ : ∃ coll : Prop, coll ↔
      ((F' < Mn ∧ w F < w F' ∧ w F' < w L) ∧ (Mn < N' ∧ N' < Mx)) := ⟨_, Iff.rfl⟩
  obtain ⟨e, he⟩ : ∃ e : Fin n × Fin n, coll →
      (e.1 < e.2 ∧ w e.2 < w e.1 ∧ 0 < e.1.val ∧ e.1 < Mn ∧ w e.2 < w F ∧
        ¬ (w L < w e.1 ∧ Mx < e.2) ∧ e.2 ≠ Mn ∧ (e.1 = F' → ¬ (Mn < e.2 ∧ e.2 < Mx)) ∧
        (e.2 = N' → ¬ (w F < w e.1 ∧ w e.1 < w L))) := by
    by_cases hc : coll
    · obtain ⟨⟨c1, c2, c3⟩, c4, c5⟩ := hcoll.1 hc
      have ha2 := (hAM F' c1 c2 c3).1
      have hp0 : 0 < Mn.val := by
        rw [Fin.lt_def] at c1
        omega
      have key : ∀ u : Fin n, 0 < u.val → u < Mn → w L < w u →
          ∃ e : Fin n × Fin n, coll →
          (e.1 < e.2 ∧ w e.2 < w e.1 ∧ 0 < e.1.val ∧ e.1 < Mn ∧ w e.2 < w F ∧
            ¬ (w L < w e.1 ∧ Mx < e.2) ∧ e.2 ≠ Mn ∧ (e.1 = F' → ¬ (Mn < e.2 ∧ e.2 < Mx)) ∧
            (e.2 = N' → ¬ (w F < w e.1 ∧ w e.1 < w L))) := by
        intro u hu0 hup hLu
        refine ⟨(u, N'), fun _ => ⟨lt_trans hup c4, ?_, hu0, hup, ?_, ?_, ?_, ?_, ?_⟩⟩
        · rw [Fin.lt_def] at hLu hab ⊢
          simp only []
          omega
        · rw [Fin.lt_def]
          simp only []
          omega
        · exact fun h => absurd h.2 (not_lt.2 c5.le)
        · apply hne
          rw [Fin.lt_def] at c4
          simp only []
          omega
        · intro h
          simp only [] at h
          rw [h] at hLu
          exact absurd hLu (not_lt.2 c3.le)
        · intro _ h
          exact absurd hLu (not_lt.2 h.2.le)
      rcases extra_inversion w hav nd1 F L Mn Mx hF hL hMn hMx hpq hp0 with
        ⟨u, hu0, hup, hLu⟩ | ⟨i, j, hi0, hip, hqj, hjF, hji⟩
      · exact key u hu0 hup hLu
      · by_cases hLi : w L < w i
        · exact key i hi0 hip hLi
        · refine ⟨(i, j), fun _ => ⟨lt_trans hip (lt_trans hpq hqj), hji, hi0, hip, hjF,
            fun h => hLi h.1, ?_, ?_, ?_⟩⟩
          · apply hne
            rw [Fin.lt_def] at hpq hqj
            simp only []
            omega
          · intro _ h
            exact absurd h.2 (not_lt.2 hqj.le)
          · intro h
            simp only [] at h
            rw [h] at hqj
            exact absurd hqj (not_lt.2 c5.le)
    · exact ⟨(F, F), fun h => absurd h hc⟩
  obtain ⟨g, hg⟩ : ∃ g : Fin n → Fin n × Fin n,
      ∀ y : Fin n, (¬ (y = F' ∧ coll) → g y = (y, N')) ∧ ((y = F' ∧ coll) → g y = e) :=
    ⟨fun y => if y = F' ∧ coll then e else (y, N'),
      fun y => ⟨fun h => if_neg h, fun h => if_pos h⟩⟩
  -- the four families
  obtain ⟨S1, hS1⟩ : ∃ S : Finset (Fin n × Fin n), S =
      (Finset.univ.filter fun j : Fin n => w j ∈ Finset.Iio (w F)).image (fun j => (F, j)) :=
    ⟨_, rfl⟩
  obtain ⟨S2, hS2⟩ : ∃ S : Finset (Fin n × Fin n), S =
      (Finset.Ioo F Mn).image (fun i => (i, Mn)) := ⟨_, rfl⟩
  obtain ⟨S5, hS5⟩ : ∃ S : Finset (Fin n × Fin n), S =
      (Finset.univ.filter fun x : Fin n => Mn < x ∧ x < Mx ∧ w x < w F).image
        (fun x => (F', x)) := ⟨_, rfl⟩
  obtain ⟨S7, hS7⟩ : ∃ S : Finset (Fin n × Fin n), S =
      (Finset.univ.filter fun y : Fin n => y < Mn ∧ w F < w y ∧ w y < w L).image g := ⟨_, rfl⟩
  have m1 : ∀ ij : Fin n × Fin n, ij ∈ S1 ↔ ∃ j : Fin n, w j < w F ∧ (F, j) = ij := by
    intro ij
    rw [hS1, Finset.mem_image]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
  have m2 : ∀ ij : Fin n × Fin n, ij ∈ S2 ↔ ∃ i : Fin n, (F < i ∧ i < Mn) ∧ (i, Mn) = ij := by
    intro ij
    rw [hS2, Finset.mem_image]
    simp only [Finset.mem_Ioo]
  have m5 : ∀ ij : Fin n × Fin n, ij ∈ S5 ↔
      ∃ x : Fin n, (Mn < x ∧ x < Mx ∧ w x < w F) ∧ (F', x) = ij := by
    intro ij
    rw [hS5, Finset.mem_image]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have m7 : ∀ ij : Fin n × Fin n, ij ∈ S7 ↔
      ∃ y : Fin n, (y < Mn ∧ w F < w y ∧ w y < w L) ∧ g y = ij := by
    intro ij
    rw [hS7, Finset.mem_image]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  -- the image of a middle-valued entry
  have hgy : ∀ y : Fin n, y < Mn → w F < w y → w y < w L →
      (g y = (y, N') ∧ ¬ (y = F' ∧ coll)) ∨ (g y = e ∧ y = F' ∧ coll) := by
    intro y _ _ _
    by_cases h : y = F' ∧ coll
    · exact Or.inr ⟨(hg y).2 h, h⟩
    · exact Or.inl ⟨(hg y).1 h, h⟩
  have hd1 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro ij h1 h2
    rw [m1] at h1
    rw [m2] at h2
    obtain ⟨j, _, rfl⟩ := h1
    obtain ⟨i, hi, hi'⟩ := h2
    have h3 := congrArg Prod.fst hi'
    simp only [] at h3
    rw [h3] at hi
    exact absurd hi.1 (lt_irrefl _)
  have hd2 : Disjoint (S1 ∪ S2) S5 := by
    rw [Finset.disjoint_left]
    intro ij h1 h2
    rw [m5] at h2
    obtain ⟨x, hx, rfl⟩ := h2
    rw [Finset.mem_union, m1, m2] at h1
    rcases h1 with ⟨j, _, hj⟩ | ⟨i, _, hi⟩
    · have h3 := congrArg Fin.val (congrArg Prod.fst hj)
      simp only [] at h3
      omega
    · have h3 := congrArg Prod.snd hi
      simp only [] at h3
      rw [← h3] at hx
      exact absurd hx.1 (lt_irrefl _)
  have hd3 : Disjoint ((S1 ∪ S2) ∪ S5) S7 := by
    rw [Finset.disjoint_left]
    intro ij h1 h2
    rw [m7] at h2
    obtain ⟨y, ⟨y1, y2, y3⟩, rfl⟩ := h2
    rw [Finset.mem_union, Finset.mem_union, m1, m2, m5] at h1
    rcases hgy y y1 y2 y3 with ⟨hgn, hnc⟩ | ⟨hge, hyF', hc⟩
    · rw [hgn] at h1
      rcases h1 with (⟨j, _, hj⟩ | ⟨i, _, hi⟩) | ⟨x, hx, hx'⟩
      · have h3 := congrArg Prod.fst hj
        simp only [] at h3
        rw [← h3] at y2
        exact absurd y2 (lt_irrefl _)
      · have h3 := congrArg (fun v => (w v).val) (congrArg Prod.snd hi)
        simp only [] at h3
        omega
      · have h3 := congrArg Prod.fst hx'
        have h4 := congrArg Prod.snd hx'
        simp only [] at h3 h4
        apply hnc
        refine ⟨h3.symm, hcoll.2 ⟨?_, ?_⟩⟩
        · rw [h3]
          exact ⟨y1, y2, y3⟩
        · rw [← h4]
          exact ⟨hx.1, hx.2.1⟩
    · obtain ⟨_, _, e3, _, _, _, e7, e8, _⟩ := he hc
      rw [hge] at h1
      rcases h1 with (⟨j, _, hj⟩ | ⟨i, _, hi⟩) | ⟨x, hx, hx'⟩
      · have h3 := congrArg Fin.val (congrArg Prod.fst hj)
        simp only [] at h3
        omega
      · have h3 := congrArg Prod.snd hi
        simp only [] at h3
        exact e7 h3.symm
      · have h3 := congrArg Prod.fst hx'
        have h4 := congrArg Prod.snd hx'
        simp only [] at h3 h4
        apply e8 h3.symm
        rw [← h4]
        exact ⟨hx.1, hx.2.1⟩
  have hginj : Set.InjOn g
      ↑(Finset.univ.filter fun y : Fin n => y < Mn ∧ w F < w y ∧ w y < w L) := by
    intro y hy y' hy' heq
    have hy1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).2
    have hy1' := (Finset.mem_filter.1 (Finset.mem_coe.1 hy')).2
    rcases hgy y hy1.1 hy1.2.1 hy1.2.2 with ⟨hgn, _⟩ | ⟨hge, hyF', hc⟩
    · rcases hgy y' hy1'.1 hy1'.2.1 hy1'.2.2 with ⟨hgn', _⟩ | ⟨hge', _, hc'⟩
      · rw [hgn, hgn'] at heq
        exact congrArg Prod.fst heq
      · obtain ⟨_, _, _, _, _, _, _, _, e9⟩ := he hc'
        rw [hgn, hge'] at heq
        have h3 := congrArg Prod.fst heq
        have h4 := congrArg Prod.snd heq
        simp only [] at h3 h4
        exact absurd (h3 ▸ ⟨hy1.2.1, hy1.2.2⟩) (e9 h4.symm)
    · rcases hgy y' hy1'.1 hy1'.2.1 hy1'.2.2 with ⟨hgn', _⟩ | ⟨_, hyF'', _⟩
      · obtain ⟨_, _, _, _, _, _, _, _, e9⟩ := he hc
        rw [hge, hgn'] at heq
        have h3 := congrArg Prod.fst heq
        have h4 := congrArg Prod.snd heq
        simp only [] at h3 h4
        exact absurd (h3 ▸ ⟨hy1'.2.1, hy1'.2.2⟩) (e9 h4)
      · rw [hyF', hyF'']
  have hsub : ((S1 ∪ S2) ∪ S5) ∪ S7 ⊆
      Finset.univ.filter fun ij : Fin n × Fin n => ij.1 < ij.2 ∧ w ij.2 < w ij.1 ∧
        ij.1 < Mn ∧ w ij.2 < w F ∧ ¬ (w L < w ij.1 ∧ Mx < ij.2) := by
    intro ij h1
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_union, m1, m2, m5, m7] at h1
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases h1 with ((⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨x, hx, rfl⟩) | ⟨y, hy, rfl⟩
    · have h3 : j ≠ F := fun h => by
        rw [h] at hj
        exact absurd hj (lt_irrefl _)
      have h4 : (w F).val ≠ 0 := by
        rw [Fin.lt_def] at hj
        omega
      have h5 : Mn ≠ F := fun h => by
        rw [← h] at h4
        exact h4 hMn
      have h6 : j.val ≠ F.val := fun h => h3 (Fin.ext h)
      have h7 : Mn.val ≠ F.val := fun h => h5 (Fin.ext h)
      exact ⟨Fin.lt_def.2 (by simp only []; omega), hj, Fin.lt_def.2 (by simp only []; omega),
        hj, fun h => absurd h.1 (not_lt.2 hab.le)⟩
    · have h3 := hwne i Mn (ne_of_lt hi.2)
      have h4 := hwne F Mn (ne_of_lt (lt_trans hi.1 hi.2))
      exact ⟨hi.2, Fin.lt_def.2 (by simp only []; omega), hi.2,
        Fin.lt_def.2 (by simp only []; omega), fun h => absurd h.2 (not_lt.2 hpq.le)⟩
    · obtain ⟨h3, h4⟩ := hBL x hx.1 hx.2.1 hx.2.2
      have h5 := hx.1
      rw [Fin.lt_def] at h5
      exact ⟨Fin.lt_def.2 (by simp only []; omega), h4, Fin.lt_def.2 (by simp only []; omega),
        hx.2.2, fun h => absurd h.2 (not_lt.2 hx.2.1.le)⟩
    · rcases hgy y hy.1 hy.2.1 hy.2.2 with ⟨hgn, _⟩ | ⟨hge, _, hc⟩
      · obtain ⟨h3, h4⟩ := hAM y hy.1 hy.2.1 hy.2.2
        have h5 := hy.2.1
        rw [Fin.lt_def] at h5
        rw [hgn]
        exact ⟨h4, Fin.lt_def.2 (by simp only []; omega), hy.1,
          Fin.lt_def.2 (by simp only []; omega), fun h => absurd h.1 (not_lt.2 hy.2.2.le)⟩
      · obtain ⟨e1, e2, _, e4, e5, e6, _, _, _⟩ := he hc
        rw [hge]
        exact ⟨e1, e2, e4, e5, e6⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
    Finset.card_union_of_disjoint hd1] at hcard
  have c1 : S1.card = (w F).val := by
    rw [hS1, Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).2), card_preimage,
      Fin.card_Iio]
  have c2 : S2.card = Mn.val - 1 := by
    rw [hS2, Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).1), Fin.card_Ioo]
    omega
  have c5 : S5.card =
      (Finset.univ.filter fun x : Fin n => Mn < x ∧ x < Mx ∧ w x < w F).card := by
    rw [hS5, Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).2)]
  have c7 : S7.card =
      (Finset.univ.filter fun y : Fin n => y < Mn ∧ w F < w y ∧ w y < w L).card := by
    rw [hS7, Finset.card_image_of_injOn hginj]
  omega

/-! ### The other half, by reverse-complement -/

theorem card_filter_rev {n : ℕ} (P Q : Fin n → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ x, P x ↔ Q x.rev) :
    (Finset.univ.filter P).card = (Finset.univ.filter Q).card := by
  refine Finset.card_bij (fun x _ => x.rev) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨Finset.mem_univ _, (h x).1 hx.2⟩
  · intro a _ b _ hab
    exact Fin.rev_injective hab
  · intro b hb
    rw [Finset.mem_filter] at hb
    refine ⟨b.rev, ?_, Fin.rev_rev b⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, (h b.rev).2 ?_⟩
    rw [Fin.rev_rev]
    exact hb.2

theorem card_filter_rev_pair {n : ℕ} (P Q : Fin n × Fin n → Prop) [DecidablePred P]
    [DecidablePred Q] (h : ∀ ij, P ij ↔ Q (ij.2.rev, ij.1.rev)) :
    (Finset.univ.filter P).card = (Finset.univ.filter Q).card := by
  refine Finset.card_bij (fun ij _ => (ij.2.rev, ij.1.rev)) ?_ ?_ ?_
  · intro ij hij
    rw [Finset.mem_filter] at hij ⊢
    exact ⟨Finset.mem_univ _, (h ij).1 hij.2⟩
  · rintro ⟨a, b⟩ _ ⟨c, d⟩ _ hab
    simp only [Prod.mk.injEq] at hab
    exact Prod.ext (Fin.rev_injective hab.2) (Fin.rev_injective hab.1)
  · rintro ⟨a, b⟩ hb
    rw [Finset.mem_filter] at hb
    refine ⟨(b.rev, a.rev), ?_, by simp only [Fin.rev_rev]⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, (h (b.rev, a.rev)).2 ?_⟩
    simp only [Fin.rev_rev]
    exact hb.2

/-! ### The case where the first value is below the last value and the minimum is left of the
maximum -/

theorem caseA {n : ℕ} (w : Equiv.Perm (Fin n)) (hav : Avoids1324 w) (hind : ¬ (∃ t : ℕ, 0 < t ∧ t < n ∧ ∀ i : Fin n, i.val < t ↔ (w i).val < t))
    (nd1 : ¬ (∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < i.val → i.val < m → m ≤ j.val → w i < w j)) (nd2 : ¬ (∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < (w i).val → (w i).val < m → m ≤ (w j).val → i < j)) (nd3 : ¬ (∃ m : ℕ, 0 < m ∧ m + 1 < n ∧ ∀ i j : Fin n, i.val < m → m ≤ j.val → j.val + 1 < n → w i < w j)) (nd4 : ¬ (∃ m : ℕ, 0 < m ∧ m + 1 < n ∧ ∀ i j : Fin n, (w i).val < m → m ≤ (w j).val → (w j).val + 1 < n → i < j))
    (F L Mn Mx : Fin n) (hF : F.val = 0) (hL : L.val + 1 = n)
    (hMn : (w Mn).val = 0) (hMx : (w Mx).val + 1 = n) (hab : w F < w L) (hpq : Mn < Mx) :
    2 * n ≤ inversions w + 6 := by
  classical
  have hn : 2 ≤ n := by
    have h1 := Mx.isLt
    rw [Fin.lt_def] at hpq
    omega
  have hFrev : F.rev = L := Fin.ext (by rw [Fin.val_rev]; omega)
  have hLrev : L.rev = F := Fin.ext (by rw [Fin.val_rev]; omega)
  have hwne : ∀ i j : Fin n, i ≠ j → (w i).val ≠ (w j).val :=
    fun i j h h' => h (w.injective (Fin.ext h'))
  -- the minimum is not first and the maximum is not last
  have hp : 0 < Mn.val := by
    by_contra h0
    apply hind
    refine ⟨1, by omega, by omega, fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
    · have h1 : i = Mn := Fin.ext (by omega)
      rw [h1, hMn]
      omega
    · by_contra h1
      have h2 := hwne i Mn (fun h => h1 (by rw [h]; omega))
      omega
  have hq : Mx.val + 2 ≤ n := by
    by_contra h0
    have hMxn := Mx.isLt
    apply hind
    refine ⟨n - 1, by omega, by omega, fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
    · have h2 := hwne i Mx (fun h => by rw [h] at hi; omega)
      have h3 := (w i).isLt
      omega
    · by_contra h1
      have h2 : i = Mx := Fin.ext (by have := i.isLt; omega)
      rw [h2] at hi
      omega
  -- the two halves
  have h1 := half_count w hav nd1 nd2 F L Mn Mx hF hL hMn hMx hab hpq
  have h2 := half_count ((Fin.revPerm.trans w).trans Fin.revPerm) ((avoids_rc w).2 hav) (fun h => nd3 ((d3_iff w).2 h))
    (fun h => by
      have h3 := (d2_iff _).1 h
      rw [rc_symm] at h3
      exact nd4 ((d4_iff w).2 ((d3_iff w.symm).2 h3)))
    F L Mx.rev Mn.rev hF hL
    (by rw [rc_apply, Fin.rev_rev, Fin.val_rev]; omega)
    (by rw [rc_apply, Fin.rev_rev, Fin.val_rev]; omega)
    (by rw [rc_apply, rc_apply, hFrev, hLrev]; exact Fin.rev_lt_rev.2 hab)
    (Fin.rev_lt_rev.2 hpq)
  have e1 : (((Fin.revPerm.trans w).trans Fin.revPerm) F).val = n - ((w L).val + 1) := by
    rw [rc_apply, hFrev, Fin.val_rev]
  have e2 : Mx.rev.val = n - (Mx.val + 1) := Fin.val_rev Mx
  have e3 : (Finset.univ.filter fun x : Fin n =>
      Mx.rev < x ∧ x < Mn.rev ∧ ((Fin.revPerm.trans w).trans Fin.revPerm) x < ((Fin.revPerm.trans w).trans Fin.revPerm) F).card =
      (Finset.univ.filter fun x : Fin n => Mn < x ∧ x < Mx ∧ w L < w x).card := by
    apply card_filter_rev
    intro x
    rw [rc_apply, rc_apply, hFrev, Fin.rev_lt_rev, Fin.rev_lt_iff, Fin.lt_rev_iff]
    constructor
    · rintro ⟨a1, a2, a3⟩
      exact ⟨a2, a1, a3⟩
    · rintro ⟨a1, a2, a3⟩
      exact ⟨a2, a1, a3⟩
  have e4 : (Finset.univ.filter fun y : Fin n =>
      y < Mx.rev ∧ ((Fin.revPerm.trans w).trans Fin.revPerm) F < ((Fin.revPerm.trans w).trans Fin.revPerm) y ∧ ((Fin.revPerm.trans w).trans Fin.revPerm) y < ((Fin.revPerm.trans w).trans Fin.revPerm) L).card =
      (Finset.univ.filter fun y : Fin n => Mx < y ∧ w F < w y ∧ w y < w L).card := by
    apply card_filter_rev
    intro y
    rw [rc_apply, rc_apply, rc_apply, hFrev, hLrev, Fin.rev_lt_rev, Fin.rev_lt_rev,
      Fin.lt_rev_iff]
    constructor
    · rintro ⟨a1, a2, a3⟩
      exact ⟨a1, a3, a2⟩
    · rintro ⟨a1, a2, a3⟩
      exact ⟨a1, a3, a2⟩
  have e5 : (Finset.univ.filter fun ij : Fin n × Fin n =>
      ij.1 < ij.2 ∧ ((Fin.revPerm.trans w).trans Fin.revPerm) ij.2 < ((Fin.revPerm.trans w).trans Fin.revPerm) ij.1 ∧ ij.1 < Mx.rev ∧ ((Fin.revPerm.trans w).trans Fin.revPerm) ij.2 < ((Fin.revPerm.trans w).trans Fin.revPerm) F ∧
        ¬ (((Fin.revPerm.trans w).trans Fin.revPerm) L < ((Fin.revPerm.trans w).trans Fin.revPerm) ij.1 ∧ Mn.rev < ij.2)).card =
      (Finset.univ.filter fun ij : Fin n × Fin n =>
        ij.1 < ij.2 ∧ w ij.2 < w ij.1 ∧ Mx < ij.2 ∧ w L < w ij.1 ∧
          ¬ (w ij.2 < w F ∧ ij.1 < Mn)).card := by
    apply card_filter_rev_pair
    intro ij
    simp only [rc_apply, hFrev, hLrev, Fin.lt_rev_iff, Fin.rev_lt_iff, Fin.rev_rev]
  rw [e1, e2, e3, e4, e5] at h2
  -- the two families of inversions are disjoint
  have hdis : Disjoint (Finset.univ.filter fun ij : Fin n × Fin n =>
      ij.1 < ij.2 ∧ w ij.2 < w ij.1 ∧ ij.1 < Mn ∧ w ij.2 < w F ∧
        ¬ (w L < w ij.1 ∧ Mx < ij.2))
      (Finset.univ.filter fun ij : Fin n × Fin n =>
        ij.1 < ij.2 ∧ w ij.2 < w ij.1 ∧ Mx < ij.2 ∧ w L < w ij.1 ∧
          ¬ (w ij.2 < w F ∧ ij.1 < Mn)) := by
    rw [Finset.disjoint_left]
    intro ij a1 a2
    rw [Finset.mem_filter] at a1 a2
    exact a1.2.2.2.2.2 ⟨a2.2.2.2.2.1, a2.2.2.2.1⟩
  have hsub : (Finset.univ.filter fun ij : Fin n × Fin n =>
      ij.1 < ij.2 ∧ w ij.2 < w ij.1 ∧ ij.1 < Mn ∧ w ij.2 < w F ∧
        ¬ (w L < w ij.1 ∧ Mx < ij.2)) ∪
      (Finset.univ.filter fun ij : Fin n × Fin n =>
        ij.1 < ij.2 ∧ w ij.2 < w ij.1 ∧ Mx < ij.2 ∧ w L < w ij.1 ∧
          ¬ (w ij.2 < w F ∧ ij.1 < Mn)) ⊆
      Finset.univ.filter fun ij : Fin n × Fin n => ij.1 < ij.2 ∧ w ij.2 < w ij.1 := by
    intro ij a1
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at a1
    rw [Finset.mem_filter]
    rcases a1 with a1 | a1
    · exact ⟨Finset.mem_univ _, a1.2.1, a1.2.2.1⟩
    · exact ⟨Finset.mem_univ _, a1.2.1, a1.2.2.1⟩
  have hinv := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis] at hinv
  -- the entries between the minimum and the maximum
  have hB : Mx.val - Mn.val - 1 ≤
      (Finset.univ.filter fun x : Fin n => Mn < x ∧ x < Mx ∧ w x < w F).card +
      (Finset.univ.filter fun x : Fin n => Mn < x ∧ x < Mx ∧ w L < w x).card := by
    have hsubB : Finset.Ioo Mn Mx ⊆
        (Finset.univ.filter fun x : Fin n => Mn < x ∧ x < Mx ∧ w x < w F) ∪
        (Finset.univ.filter fun x : Fin n => Mn < x ∧ x < Mx ∧ w L < w x) := by
      intro x hx
      rw [Finset.mem_Ioo] at hx
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      rcases between_not_mid w hav hind F L Mn Mx x hF hL hMn hMx hx.1 hx.2 with h | h
      · exact Or.inl ⟨Finset.mem_univ _, hx.1, hx.2, h⟩
      · exact Or.inr ⟨Finset.mem_univ _, hx.1, hx.2, h⟩
    have hc := (Finset.card_le_card hsubB).trans (Finset.card_union_le _ _)
    rw [Fin.card_Ioo] at hc
    exact hc
  -- the entries with a value between the first and the last value
  have hM : (w L).val - (w F).val - 1 ≤
      (Finset.univ.filter fun y : Fin n => y < Mn ∧ w F < w y ∧ w y < w L).card +
      (Finset.univ.filter fun y : Fin n => Mx < y ∧ w F < w y ∧ w y < w L).card := by
    have hsubM : (Finset.univ.filter fun y : Fin n => w y ∈ Finset.Ioo (w F) (w L)) ⊆
        (Finset.univ.filter fun y : Fin n => y < Mn ∧ w F < w y ∧ w y < w L) ∪
        (Finset.univ.filter fun y : Fin n => Mx < y ∧ w F < w y ∧ w y < w L) := by
      intro y hy
      rw [Finset.mem_filter, Finset.mem_Ioo] at hy
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      have hy1 := hy.2.1
      have hy2 := hy.2.2
      by_cases hyp : y < Mn
      · exact Or.inl ⟨Finset.mem_univ _, hyp, hy1, hy2⟩
      · by_cases hyq : Mx < y
        · exact Or.inr ⟨Finset.mem_univ _, hyq, hy1, hy2⟩
        · exfalso
          have hyMn : y ≠ Mn := fun h => by
            rw [h, Fin.lt_def, hMn] at hy1
            omega
          have hyMx : y ≠ Mx := fun h => by
            rw [h, Fin.lt_def] at hy2
            have h3 := (w L).isLt
            omega
          have a1 : Mn < y := lt_of_le_of_ne (not_lt.1 hyp) (Ne.symm hyMn)
          have a2 : y < Mx := lt_of_le_of_ne (not_lt.1 hyq) hyMx
          rcases between_not_mid w hav hind F L Mn Mx y hF hL hMn hMx a1 a2 with h | h
          · exact absurd h (not_lt.2 hy1.le)
          · exact absurd h (not_lt.2 hy2.le)
    have hc := (Finset.card_le_card hsubM).trans (Finset.card_union_le _ _)
    rw [card_preimage, Fin.card_Ioo] at hc
    exact hc
  unfold inversions
  rw [Fin.lt_def] at hab hpq
  have hbn := (w L).isLt
  omega

/-- If a 1324-avoider is indecomposable and stays indecomposable when its first entry, its entry
`1`, its last entry or its entry `n` is deleted, it has at least `2n - 6` inversions. -/
theorem lv_structure {n : ℕ} (w : Equiv.Perm (Fin n)) (hav : Avoids1324 w) (hind : ¬ (∃ t : ℕ, 0 < t ∧ t < n ∧ ∀ i : Fin n, i.val < t ↔ (w i).val < t))
    (nd1 : ¬ (∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < i.val → i.val < m → m ≤ j.val → w i < w j)) (nd2 : ¬ (∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < (w i).val → (w i).val < m → m ≤ (w j).val → i < j)) (nd3 : ¬ (∃ m : ℕ, 0 < m ∧ m + 1 < n ∧ ∀ i j : Fin n, i.val < m → m ≤ j.val → j.val + 1 < n → w i < w j)) (nd4 : ¬ (∃ m : ℕ, 0 < m ∧ m + 1 < n ∧ ∀ i j : Fin n, (w i).val < m → m ≤ (w j).val → (w j).val + 1 < n → i < j)) :
    2 * n ≤ inversions w + 6 := by
  by_cases hn : n ≤ 3
  · omega
  obtain ⟨F, hF⟩ : ∃ F : Fin n, F.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : Fin n, L.val + 1 = n := ⟨⟨n - 1, by omega⟩, by simp only []; omega⟩
  obtain ⟨Mn, hMn⟩ : ∃ Mn : Fin n, (w Mn).val = 0 :=
    ⟨w.symm F, by rw [Equiv.apply_symm_apply]; exact hF⟩
  obtain ⟨Mx, hMx⟩ : ∃ Mx : Fin n, (w Mx).val + 1 = n :=
    ⟨w.symm L, by rw [Equiv.apply_symm_apply]; exact hL⟩
  rcases lt_trichotomy (w F) (w L) with hab | hab | hab
  · rcases lt_trichotomy Mn Mx with hpq | hpq | hpq
    · exact caseA w hav hind nd1 nd2 nd3 nd4 F L Mn Mx hF hL hMn hMx hab hpq
    · exfalso
      rw [hpq] at hMn
      omega
    · have hsF : w.symm F = Mn := by
        rw [Equiv.symm_apply_eq]
        exact Fin.ext (by rw [hMn, hF])
      have hsL : w.symm L = Mx := by
        rw [Equiv.symm_apply_eq]
        exact Fin.ext (by omega)
      have h := caseB w.symm F L hF hL (by rw [hsF, hsL]; exact hpq)
        (fun h => nd2 ((d2_iff w).2 h)) (fun h => nd4 ((d4_iff w).2 h))
      rw [inversions_symm] at h
      exact h
  · exfalso
    have h1 := congrArg Fin.val (w.injective hab)
    omega
  · exact caseB w F L hF hL hab nd1 nd3

end OMA.LV26

theorem OMA.solution : OMA.R_arxiv_2609_06717_R1_H1_R1.H1 := by
  intro n w hav hinv hind
  by_contra hno
  have h := OMA.LV26.lv_structure w hav hind (fun h => hno (Or.inl h))
    (fun h => hno (Or.inr (Or.inl h))) (fun h => hno (Or.inr (Or.inr (Or.inl h))))
    (fun h => hno (Or.inr (Or.inr (Or.inr h))))
  omega
