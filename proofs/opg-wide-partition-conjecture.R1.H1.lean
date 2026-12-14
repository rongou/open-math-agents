import OMAReductions.R_opg_wide_partition_conjecture_R1
import Mathlib

namespace OMA.WidePartitionH1

open OMA.S_opg_wide_partition_conjecture

private lemma sum_fin_ite_eq_count (L : List ℕ) (x : ℕ) :
    (∑ r : Fin L.length, if L[r] = x then 1 else 0) = L.count x := by
  induction L with
  | nil => simp
  | cons a t ih =>
    have hsum : (∑ r : Fin (a :: t).length, if (a :: t)[r] = x then 1 else 0) =
        ∑ r : Fin (t.length + 1), if (a :: t)[r.1] = x then 1 else 0 := rfl
    rw [hsum, Fin.sum_univ_succ, List.count_cons]
    have htail : (∑ r : Fin t.length, if (a :: t)[r.succ.1] = x then 1 else 0) = t.count x := by
      simpa using ih
    rw [htail]
    by_cases h : a = x
    · simp [h]; omega
    · simp [h]

private lemma card_subtype_getElem_eq (L : List ℕ) (x : ℕ) :
    Fintype.card {r : Fin L.length // L[r] = x} = L.count x := by
  rw [Fintype.card_subtype, Finset.card_filter, sum_fin_ite_eq_count]

private lemma rowLen_eq_getElem (m : Multiset ℕ) {i : ℕ} (hi : i < (sortedParts m).length) :
    rowLen m i = (sortedParts m)[i] := by
  simp [rowLen, hi]

private lemma rowLen_eq_zero (m : Multiset ℕ) {i : ℕ} (hi : (sortedParts m).length ≤ i) :
    rowLen m i = 0 := by
  simp [rowLen, List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]

private lemma lt_length_of_lt_rowLen {m : Multiset ℕ} {i j : ℕ} (h : j < rowLen m i) :
    i < (sortedParts m).length := by
  by_contra hc
  have h0 := rowLen_eq_zero m (Nat.le_of_not_lt hc)
  omega

private lemma isLatin_of_le {μ m : Multiset ℕ} (hμm : μ ≤ m) (hL : IsLatin m) : IsLatin μ := by
  rcases hL with ⟨T, hrow, hcol⟩
  set sμ := sortedParts μ
  set sm := sortedParts m
  have hcard : ∀ x : ℕ,
      Fintype.card {r : Fin sμ.length // sμ[r] = x} ≤
      Fintype.card {i : Fin sm.length // sm[i] = x} := by
    intro x
    rw [card_subtype_getElem_eq, card_subtype_getElem_eq]
    have h1 : sμ.count x = μ.count x := by
      rw [← Multiset.coe_count]
      exact congrArg (Multiset.count x) (Multiset.sort_eq μ (· ≥ ·))
    have h2 : sm.count x = m.count x := by
      rw [← Multiset.coe_count]
      exact congrArg (Multiset.count x) (Multiset.sort_eq m (· ≥ ·))
    rw [h1, h2]
    exact Multiset.le_iff_count.mp hμm x
  let g : ∀ x : ℕ, {r : Fin sμ.length // sμ[r] = x} ↪ {i : Fin sm.length // sm[i] = x} :=
    fun x => Classical.choice (Function.Embedding.nonempty_of_card_le (hcard x))
  let f : Fin sμ.length → Fin sm.length := fun r => (g sμ[r] ⟨r, rfl⟩).1
  have hf_eq : ∀ r : Fin sμ.length, sm[f r] = sμ[r] := fun r => (g sμ[r] ⟨r, rfl⟩).2
  have hf_inj : Function.Injective f := by
    have haux : ∀ {x y : ℕ} (_ : x = y) (r₁ : {r : Fin sμ.length // sμ[r] = x})
        (r₂ : {r : Fin sμ.length // sμ[r] = y}), (g x r₁).1 = (g y r₂).1 → r₁.1 = r₂.1 := by
      rintro x _ rfl r₁ r₂ h
      exact congrArg Subtype.val ((g x).injective (Subtype.ext h))
    intro r₁ r₂ h
    have hval : sμ[r₁] = sμ[r₂] := by
      rw [← hf_eq r₁, ← hf_eq r₂]
      exact congrArg (fun idx : Fin sm.length => sm[idx]) h
    exact haux hval ⟨r₁, rfl⟩ ⟨r₂, rfl⟩ h
  have hrowLen_eq : ∀ (i : ℕ) (hi : i < sμ.length), rowLen μ i = rowLen m (f ⟨i, hi⟩).1 := by
    intro i hi
    rw [rowLen_eq_getElem μ hi, rowLen_eq_getElem m (f ⟨i, hi⟩).2]
    exact (hf_eq ⟨i, hi⟩).symm
  refine ⟨fun i j => if hi : i < sμ.length then T (f ⟨i, hi⟩).1 j else 0, ?_, ?_⟩
  · intro i
    by_cases hi : i < sμ.length
    · constructor
      · intro j hj
        simp only [dif_pos hi]
        rw [hrowLen_eq i hi] at hj ⊢
        exact (hrow (f ⟨i, hi⟩).1).1 j hj
      · intro j₁ hj₁ j₂ hj₂ heq
        simp only [dif_pos hi] at heq
        rw [Set.mem_Iio, hrowLen_eq i hi] at hj₁ hj₂
        exact (hrow (f ⟨i, hi⟩).1).2 hj₁ hj₂ heq
    · have h0 : rowLen μ i = 0 := rowLen_eq_zero μ (Nat.le_of_not_lt hi)
      constructor
      · intro j hj
        omega
      · intro j₁ hj₁
        rw [Set.mem_Iio, h0] at hj₁
        omega
  · intro i i' j hne hj hj'
    have hi : i < sμ.length := lt_length_of_lt_rowLen hj
    have hi' : i' < sμ.length := lt_length_of_lt_rowLen hj'
    simp only [dif_pos hi, dif_pos hi']
    have hfne : (f ⟨i, hi⟩).1 ≠ (f ⟨i', hi'⟩).1 := by
      intro heq
      have hfeq : f ⟨i, hi⟩ = f ⟨i', hi'⟩ := Fin.ext heq
      have hreq := hf_inj hfeq
      exact hne (congrArg Fin.val hreq)
    rw [hrowLen_eq i hi] at hj
    rw [hrowLen_eq i' hi'] at hj'
    exact hcol (f ⟨i, hi⟩).1 (f ⟨i', hi'⟩).1 j hfne hj hj'

private lemma rowLen_le_sup (μ : Multiset ℕ) (i : ℕ) : rowLen μ i ≤ μ.sup := by
  by_cases hi : i < (sortedParts μ).length
  · rw [rowLen_eq_getElem μ hi]
    have hmem : (sortedParts μ)[i] ∈ μ := by
      rw [← Multiset.mem_sort (· ≥ ·)]
      exact List.getElem_mem hi
    exact Multiset.le_sup hmem
  · rw [rowLen_eq_zero μ (Nat.le_of_not_lt hi)]
    exact Nat.zero_le _

private lemma card_filter_le_of_row {L k : ℕ} {g : ℕ → ℕ}
    (hrange : ∀ j < L, g j ∈ Finset.Icc 1 L)
    (hinj : Set.InjOn g (Set.Iio L)) :
    ((Finset.range L).filter (fun j => g j ≤ k)).card = min L k := by
  have hinj' : Set.InjOn g (Finset.range L : Set ℕ) := by
    intro a ha b hb h
    exact hinj (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) h
  have himg_sub : (Finset.range L).image g ⊆ Finset.Icc 1 L := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
    exact hrange j (Finset.mem_range.mp hj)
  have himg_eq : (Finset.range L).image g = Finset.Icc 1 L := by
    apply Finset.eq_of_subset_of_card_le himg_sub
    rw [Finset.card_image_of_injOn hinj', Finset.card_range, Nat.card_Icc]
    omega
  have hfilt_inj : Set.InjOn g ((Finset.range L).filter (fun j => g j ≤ k) : Set ℕ) :=
    hinj'.mono (by intro x hx; exact (Finset.mem_filter.mp hx).1)
  have hfilt_img : ((Finset.range L).filter (fun j => g j ≤ k)).image g = Finset.Icc 1 (min L k) := by
    ext y
    constructor
    · intro hy
      rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
      rcases Finset.mem_filter.mp hj with ⟨hjL, hjk⟩
      have h1 := hrange j (Finset.mem_range.mp hjL)
      rw [Finset.mem_Icc] at h1 ⊢
      omega
    · intro hy
      rw [Finset.mem_Icc] at hy
      have hy' : y ∈ (Finset.range L).image g := by
        rw [himg_eq, Finset.mem_Icc]
        omega
      rcases Finset.mem_image.mp hy' with ⟨j, hj, rfl⟩
      exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, by omega⟩, rfl⟩
  rw [← Finset.card_image_of_injOn hfilt_inj, hfilt_img, Nat.card_Icc]
  omega

private lemma list_countP_eq_sum (L : List ℕ) (P : ℕ → Bool) :
    L.countP P = ∑ i ∈ Finset.range L.length, if P (L.getD i 0) then 1 else 0 := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.countP_cons, ih]
    simp [Nat.add_comm]

private lemma list_take_sum_eq_sum_range (L : List ℕ) (k : ℕ) :
    (L.take k).sum = ∑ i ∈ Finset.range (min L.length k), L.getD i 0 := by
  induction L generalizing k with
  | nil => simp
  | cons a t ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [List.take_succ_cons, List.sum_cons, List.length_cons, Nat.succ_min_succ,
        Finset.sum_range_succ', ih k]
      simp [Nat.add_comm]

private lemma list_range_take (W k : ℕ) :
    (List.range W).take k = List.range (min W k) := by
  apply List.ext_getElem
  · simp [Nat.min_comm]
  · intro i h1 h2
    simp

private lemma list_sum_map_range (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
      Finset.sum_range_succ, ih]

private lemma dominates_conjugate_of_isLatin {μ : Multiset ℕ} (hL : IsLatin μ) :
    Dominates (sortedParts μ) (conjugate μ) := by
  rcases hL with ⟨T, hrow, hcol⟩
  intro k
  set s := sortedParts μ
  set M := s.length
  set W := μ.sup
  let S_card : ℕ :=
    ∑ i ∈ Finset.range M, ((Finset.range W).filter (fun j => j < rowLen μ i ∧ T i j ≤ k)).card
  have hS_rows : S_card = ∑ i ∈ Finset.range M, min (rowLen μ i) k := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hle : rowLen μ i ≤ W := rowLen_le_sup μ i
    have hfilt : (Finset.range W).filter (fun j => j < rowLen μ i ∧ T i j ≤ k) =
        (Finset.range (rowLen μ i)).filter (fun j => T i j ≤ k) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hfilt]
    exact card_filter_le_of_row (hrow i).1 (hrow i).2
  have hconj : ((conjugate μ).take k).sum = S_card := by
    rw [conjugate, ← List.map_take, list_range_take, list_sum_map_range, hS_rows]
    have hcp : ∀ j : ℕ, μ.countP (fun p => j < p) =
        ∑ i ∈ Finset.range M, if j < rowLen μ i then 1 else 0 := by
      intro j
      have h1 : μ.countP (fun p => j < p) = s.countP (fun p => decide (j < p)) := by
        have hs : (s : Multiset ℕ) = μ := Multiset.sort_eq μ (· ≥ ·)
        rw [← hs, Multiset.coe_countP]
      rw [h1, list_countP_eq_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [rowLen, s]
    calc
      ∑ j ∈ Finset.range (min W k), μ.countP (fun p => j < p)
          = ∑ j ∈ Finset.range (min W k), ∑ i ∈ Finset.range M,
              if j < rowLen μ i then 1 else 0 :=
            Finset.sum_congr rfl fun j _ => hcp j
      _ = ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range (min W k),
            if j < rowLen μ i then 1 else 0 := Finset.sum_comm
      _ = ∑ i ∈ Finset.range M, min (rowLen μ i) k := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.card_filter]
            have hle : rowLen μ i ≤ W := rowLen_le_sup μ i
            have hfeq : (Finset.range (min W k)).filter (fun j => j < rowLen μ i) =
                Finset.range (min (rowLen μ i) k) := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_range]
              omega
            rw [hfeq, Finset.card_range]
  have hS_cols : S_card =
      ∑ j ∈ Finset.range W, ((Finset.range M).filter (fun i => j < rowLen μ i ∧ T i j ≤ k)).card := by
    dsimp only [S_card]
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  have htake : (s.take k).sum =
      ∑ j ∈ Finset.range W, ((Finset.range (min M k)).filter (fun i => j < rowLen μ i)).card := by
    rw [list_take_sum_eq_sum_range]
    calc
      ∑ i ∈ Finset.range (min M k), s.getD i 0
          = ∑ i ∈ Finset.range (min M k), ∑ j ∈ Finset.range W,
              if j < rowLen μ i then 1 else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.card_filter]
            have hle : rowLen μ i ≤ W := rowLen_le_sup μ i
            have hfeq : (Finset.range W).filter (fun j => j < rowLen μ i) =
                Finset.range (rowLen μ i) := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_range]
              omega
            rw [hfeq, Finset.card_range]
            rfl
      _ = ∑ j ∈ Finset.range W, ∑ i ∈ Finset.range (min M k),
            if j < rowLen μ i then 1 else 0 := Finset.sum_comm
      _ = ∑ j ∈ Finset.range W,
            ((Finset.range (min M k)).filter (fun i => j < rowLen μ i)).card := by
            simp_rw [Finset.card_filter]
  rw [hconj, hS_cols, htake]
  refine Finset.sum_le_sum fun j _ => ?_
  set S_col := (Finset.range M).filter (fun i => j < rowLen μ i ∧ T i j ≤ k)
  set R_col := (Finset.range (min M k)).filter (fun i => j < rowLen μ i)
  by_cases hlt : ∀ i ∈ S_col, i < k
  · apply Finset.card_le_card
    intro i hi
    have hik : i < k := hlt i hi
    rcases Finset.mem_filter.mp hi with ⟨hiM, hj, _⟩
    rw [Finset.mem_range] at hiM
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_min hiM hik), hj⟩
  · push Not at hlt
    rcases hlt with ⟨i₀, hi₀, hk_le⟩
    rcases Finset.mem_filter.mp hi₀ with ⟨hi₀M, hj₀, _⟩
    rw [Finset.mem_range] at hi₀M
    have hmin : min M k = k := Nat.min_eq_right (le_trans hk_le (Nat.le_of_lt hi₀M))
    have hR_eq : R_col = Finset.range k := by
      ext i
      simp only [R_col, hmin, Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]
      intro hik
      have hiM : i < M := lt_of_lt_of_le hik (le_trans hk_le (Nat.le_of_lt hi₀M))
      have hii₀ : i < i₀ := lt_of_lt_of_le hik hk_le
      have hpw : s.Pairwise (· ≥ ·) := Multiset.pairwise_sort μ (· ≥ ·)
      have hge : s[i] ≥ s[i₀] := (List.pairwise_iff_getElem.mp hpw) i i₀ hiM hi₀M hii₀
      rw [rowLen_eq_getElem μ hiM]
      rw [rowLen_eq_getElem μ hi₀M] at hj₀
      exact lt_of_lt_of_le hj₀ hge
    rw [hR_eq, Finset.card_range]
    have hinj : Set.InjOn (fun i => T i j) (S_col : Set ℕ) := by
      intro i₁ h₁ i₂ h₂ heq
      by_contra hne
      rcases Finset.mem_filter.mp h₁ with ⟨_, hj₁, _⟩
      rcases Finset.mem_filter.mp h₂ with ⟨_, hj₂, _⟩
      exact hcol i₁ i₂ j hne hj₁ hj₂ heq
    have himg : S_col.image (fun i => T i j) ⊆ Finset.Icc 1 k := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
      rcases Finset.mem_filter.mp hi with ⟨_, hj, hjk⟩
      have h1 := (hrow i).1 j hj
      rw [Finset.mem_Icc] at h1 ⊢
      omega
    calc
      S_col.card = (S_col.image (fun i => T i j)).card :=
        (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.Icc 1 k).card := Finset.card_le_card himg
      _ = k := by rw [Nat.card_Icc]; omega

end OMA.WidePartitionH1

theorem OMA.solution : OMA.R_opg_wide_partition_conjecture_R1.H1 := by
  intro n lam hL μ hμ
  exact OMA.WidePartitionH1.dominates_conjugate_of_isLatin
    (OMA.WidePartitionH1.isLatin_of_le hμ hL)
