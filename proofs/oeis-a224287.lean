import OMAStatements.S_oeis_a224287
import Mathlib

open OMA.S_oeis_a224287

namespace OMA.A224287

/-!
Disproof of Billey-Pawlowski Conjecture 3 (OEIS A224287):
The permutation w = (4,5,6,1,2,3,11,12,9,10,7,8) = 456123 (+) 563412 in S_12 is NOT
multiplicity-free (two distinct Edelman-Greene tableaux of transposed shape (6,5,4,3,2,1)),
while every pattern v of w of size k <= 11 splits as a(r,c) (+) b(x,y,z) with r+c+x+y+z <= 11
and is verified multiplicity-free via exact direct-sum tableau splitting and kernel enumeration.
-/

-- =========================================================================
-- Section 1: Explicit counterexample w in S_12 and two EG tableaux of same shape
-- =========================================================================

private def values : Fin 12 → Fin 12 :=
  ![3, 4, 5, 0, 1, 2, 10, 11, 8, 9, 6, 7]

private def w : Equiv.Perm (Fin 12) :=
  ⟨values, values, by decide, by decide⟩

private def heights : List ℕ := [6, 5, 4, 3, 2, 1]

private def diagram : YoungDiagram :=
  (YoungDiagram.ofRowLens heights (by decide)).transpose

private theorem height (j : ℕ) :
    diagram.colLen j = heights[j]?.getD 0 := by
  rw [diagram, YoungDiagram.colLen_transpose]
  by_cases h : j < heights.length
  · have e := YoungDiagram.rowLen_ofRowLens (w := heights) (hw := by decide) ⟨j, h⟩
    simpa [h] using e
  · have hz : ¬ (j, 0) ∈ YoungDiagram.ofRowLens heights (by decide) := by
      simp [YoungDiagram.mem_ofRowLens, h]
    rw [YoungDiagram.mem_iff_lt_rowLen] at hz
    simp [List.getElem?_eq_none (Nat.le_of_not_gt h), Nat.eq_zero_of_not_pos hz]

private def entry (cols : List (List ℕ)) (i j : ℕ) : ℕ :=
  (cols[j]?.getD [])[i]?.getD 0

private def tableau (cols : List (List ℕ))
    (hr : ∀ i j k : Fin 6, j < k → i.val < heights[k.val]?.getD 0 →
      entry cols i j ≤ entry cols i k)
    (hc : ∀ i k j : Fin 6, i < k → k.val < heights[j.val]?.getD 0 →
      entry cols i j < entry cols k j)
    (hz : ∀ i j : Fin 6, heights[j.val]?.getD 0 ≤ i.val → entry cols i j = 0)
    (hl : cols.length ≤ 6) (hi : ∀ c ∈ cols, c.length ≤ 6) :
    SemistandardYoungTableau diagram where
  entry := entry cols
  row_weak' {i j k} hj hk := by
    rw [YoungDiagram.mem_iff_lt_colLen, height] at hk
    have hk6 : k < 6 := by
      by_contra h
      have h' : heights.length ≤ k := by simp [heights]; omega
      simp [List.getElem?_eq_none h'] at hk
    have hi6 : i < 6 := by
      interval_cases k <;> simp [heights] at hk <;> omega
    exact hr ⟨i, hi6⟩ ⟨j, hj.trans hk6⟩ ⟨k, hk6⟩ hj hk
  col_strict' {i k j} hk hj := by
    rw [YoungDiagram.mem_iff_lt_colLen, height] at hj
    have hj6 : j < 6 := by
      by_contra h
      have h' : heights.length ≤ j := by simp [heights]; omega
      simp [List.getElem?_eq_none h'] at hj
    have hk6 : k < 6 := by
      interval_cases j <;> simp [heights] at hj <;> omega
    exact hc ⟨i, hk.trans hk6⟩ ⟨k, hk6⟩ ⟨j, hj6⟩ hk hj
  zeros' {i j} h := by
    rw [YoungDiagram.mem_iff_lt_colLen, height, not_lt] at h
    by_cases hj : j < cols.length
    · by_cases hix : i < 6
      · exact hz ⟨i, hix⟩ ⟨j, by omega⟩ h
      · have hh := hi _ (List.getElem_mem hj)
        simp [entry, hj, List.getElem?_eq_none (show cols[j].length ≤ i by omega)]
    · simp [entry, List.getElem?_eq_none (Nat.le_of_not_gt hj)]

private def leftCols : List (List ℕ) :=
  [[1, 2, 3, 7, 8, 10], [2, 3, 4, 9, 11], [3, 4, 5, 10], [7, 8, 11], [8, 9], [10]]

private def rightCols : List (List ℕ) :=
  [[1, 2, 3, 7, 8, 10], [2, 3, 4, 8, 9], [3, 4, 5, 11], [7, 9, 10], [8, 11], [10]]

private def leftTab := tableau leftCols (by decide) (by decide) (by decide)
  (by decide) (by decide)

private def rightTab := tableau rightCols (by decide) (by decide) (by decide)
  (by decide) (by decide)

private theorem word_eq (cols : List (List ℕ)) (T : SemistandardYoungTableau diagram)
    (h : ∀ i j, T i j = entry cols i j) :
    columnWord T =
      (List.range 21).flatMap fun j =>
        (List.range (heights[j]?.getD 0)).reverse.map fun i => entry cols i j := by
  have hd : diagram.card = 21 := by decide
  simp only [columnWord, hd, height, h]

private theorem eg_of_word (T : SemistandardYoungTableau diagram) (l : List ℕ)
    (hw : columnWord T = l) (hn : l.length = 21)
    (hv : ∀ i ∈ l, 0 < i ∧ i < 12)
    (hp : ∀ i : Fin 12, (l.map (simpleTransposition 12)).prod i = w i) :
    IsEdelmanGreene w T := by
  unfold IsEdelmanGreene
  rw [hw]
  exact ⟨hn.trans (by decide), hv, Equiv.ext hp⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem notFree : ¬ MultiplicityFree w := by
  intro h
  have el : IsEdelmanGreene w leftTab :=
    eg_of_word _ _ (word_eq leftCols _ fun _ _ => rfl) (by decide) (by decide) (by decide)
  have er : IsEdelmanGreene w rightTab :=
    eg_of_word _ _ (word_eq rightCols _ fun _ _ => rfl) (by decide) (by decide) (by decide)
  have hp := h diagram el er
  have he := congrArg (fun T : SemistandardYoungTableau diagram => T 3 1) hp
  change 9 = 8 at he
  omega

-- =========================================================================
-- Section 2: Every proper pattern of w equals blockPerm r c x y z
-- =========================================================================

private def blockVal (r c x y z i : ℕ) : ℕ :=
  if i < r then c + i
  else if i < r + c then i - r
  else if i < r + c + x then r + c + y + z + (i - (r + c))
  else if i < r + c + x + y then r + c + z + (i - (r + c + x))
  else r + c + (i - (r + c + x + y))

private def blockInvVal (r c x y z i : ℕ) : ℕ :=
  if i < c then r + i
  else if i < r + c then i - c
  else if i < r + c + z then r + c + x + y + (i - (r + c))
  else if i < r + c + y + z then r + c + x + (i - (r + c + z))
  else r + c + (i - (r + c + y + z))

private def blockPerm (r c x y z : ℕ) : Equiv.Perm (Fin (r + c + x + y + z)) where
  toFun i := ⟨blockVal r c x y z i.val, by
    have hi := i.isLt; unfold blockVal; split_ifs <;> omega⟩
  invFun i := ⟨blockInvVal r c x y z i.val, by
    have hi := i.isLt; unfold blockInvVal; split_ifs <;> omega⟩
  left_inv i := by
    apply Fin.ext; dsimp only; have hi := i.isLt
    unfold blockVal blockInvVal; split_ifs <;> omega
  right_inv i := by
    apply Fin.ext; dsimp only; have hi := i.isLt
    unfold blockVal blockInvVal; split_ifs <;> omega

private theorem perm_card_lt {k : ℕ} (u : Equiv.Perm (Fin k)) (i : Fin k) :
    (Finset.univ.filter fun j : Fin k => u j < u i).card = (u i).val := by
  have h1 : (Finset.univ.filter fun j : Fin k => u j < u i).card =
      (Finset.univ.filter fun y : Fin k => y < u i).card := by
    apply Finset.card_bij (fun j _ => u j)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hj
    · intro j₁ _ j₂ _ h
      exact u.injective h
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      exact ⟨u.symm y, by simp [hy], by simp⟩
  rw [h1]
  have h2 : (Finset.univ.filter fun y : Fin k => y < u i) = Finset.Iio (u i) := by
    ext y; simp
  rw [h2, Fin.card_Iio]

private theorem perm_eq_of_lt_iff {k : ℕ} (u v : Equiv.Perm (Fin k))
    (h : ∀ i j : Fin k, u i < u j ↔ v i < v j) : u = v := by
  ext i
  have hu := perm_card_lt u i
  have hv := perm_card_lt v i
  have heq : (Finset.univ.filter fun j : Fin k => u j < u i) =
      (Finset.univ.filter fun j : Fin k => v j < v i) := by
    ext j; simp [h j i]
  rw [heq] at hu
  omega

private theorem filter_lt_iff_val_lt {k m : ℕ} (f : Fin k ↪o Fin m) (a : ℕ) (i : Fin k) :
    (f i).val < a ↔ i.val < (Finset.univ.filter fun j : Fin k => (f j).val < a).card := by
  set S := Finset.univ.filter fun j : Fin k => (f j).val < a
  constructor
  · intro hi
    have hsub : Finset.Iic i ⊆ S := by
      intro j hj
      simp only [Finset.mem_Iic] at hj
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      have hle : (f j).val ≤ (f i).val := f.monotone hj
      omega
    have hc := Finset.card_le_card hsub
    rw [Fin.card_Iic] at hc
    omega
  · intro hi
    by_contra hna
    have hsub : S ⊆ Finset.Iio i := by
      intro j hj
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [Finset.mem_Iio]
      by_contra hji
      have hle : i ≤ j := le_of_not_gt hji
      have hfle : (f i).val ≤ (f j).val := f.monotone hle
      omega
    have hc := Finset.card_le_card hsub
    rw [Fin.card_Iio] at hc
    omega

private theorem card_filter_range_le {k : ℕ} (f : Fin k ↪o Fin 12) (a b : ℕ) (hab : a ≤ b) :
    (Finset.univ.filter fun i : Fin k => a ≤ (f i).val ∧ (f i).val < b).card ≤ b - a := by
  have hle : (Finset.univ.filter fun i : Fin k => a ≤ (f i).val ∧ (f i).val < b).card ≤
      (Finset.Ico a b).card := by
    apply Finset.card_le_card_of_injOn (fun i : Fin k => (f i).val)
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [Finset.mem_coe, Finset.mem_Ico]
      exact hi
    · intro i₁ _ i₂ _ heq
      exact f.injective (Fin.ext heq)
  simpa [Nat.card_Ico] using hle

private theorem w_val_eq (t : Fin 12) :
    (w t).val =
      if t.val < 3 then t.val + 3
      else if t.val < 6 then t.val - 3
      else if t.val < 8 then t.val + 4
      else if t.val < 10 then t.val
      else t.val - 4 := by
  fin_cases t <;> decide

private theorem block_order_aux (r c x y z a b i j : ℕ)
    (ha : a < 12) (hb : b < 12)
    (hi : i < r + c + x + y + z) (hj : j < r + c + x + y + z)
    (h3i : a < 3 ↔ i < r) (h6i : a < 6 ↔ i < r + c)
    (h8i : a < 8 ↔ i < r + c + x) (h10i : a < 10 ↔ i < r + c + x + y)
    (h3j : b < 3 ↔ j < r) (h6j : b < 6 ↔ j < r + c)
    (h8j : b < 8 ↔ j < r + c + x) (h10j : b < 10 ↔ j < r + c + x + y)
    (hij : i < j ↔ a < b) :
    (if a < 3 then a + 3 else if a < 6 then a - 3 else if a < 8 then a + 4 else if a < 10 then a else a - 4) <
    (if b < 3 then b + 3 else if b < 6 then b - 3 else if b < 8 then b + 4 else if b < 10 then b else b - 4) ↔
    blockVal r c x y z i < blockVal r c x y z j := by
  unfold blockVal
  simp only [← h3i, ← h6i, ← h8i, ← h10i, ← h3j, ← h6j, ← h8j, ← h10j]
  split_ifs <;> omega

private theorem pattern_eq_blockPerm {k : ℕ} (v : Equiv.Perm (Fin k))
    (hv : ContainsPattern w v) :
    ∃ r c x y z : ℕ, r ≤ 3 ∧ c ≤ 3 ∧ x ≤ 2 ∧ y ≤ 2 ∧ z ≤ 2 ∧
      ∃ hk : k = r + c + x + y + z,
        ∀ i j : Fin k, v i < v j ↔ blockVal r c x y z i.val < blockVal r c x y z j.val := by
  obtain ⟨f, hf⟩ := hv
  let S3 := Finset.univ.filter fun i : Fin k => (f i).val < 3
  let S6 := Finset.univ.filter fun i : Fin k => (f i).val < 6
  let S8 := Finset.univ.filter fun i : Fin k => (f i).val < 8
  let S10 := Finset.univ.filter fun i : Fin k => (f i).val < 10
  let B0 := Finset.univ.filter fun i : Fin k => 0 ≤ (f i).val ∧ (f i).val < 3
  let B1 := Finset.univ.filter fun i : Fin k => 3 ≤ (f i).val ∧ (f i).val < 6
  let B2 := Finset.univ.filter fun i : Fin k => 6 ≤ (f i).val ∧ (f i).val < 8
  let B3 := Finset.univ.filter fun i : Fin k => 8 ≤ (f i).val ∧ (f i).val < 10
  let B4 := Finset.univ.filter fun i : Fin k => 10 ≤ (f i).val ∧ (f i).val < 12
  have hS3 : S3 = B0 := by ext i; simp [S3, B0]
  have hS6 : S6 = S3 ∪ B1 := by ext i; simp only [S6, S3, B1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hS8 : S8 = S6 ∪ B2 := by ext i; simp only [S8, S6, B2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hS10 : S10 = S8 ∪ B3 := by ext i; simp only [S10, S8, B3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hU : (Finset.univ : Finset (Fin k)) = S10 ∪ B4 := by
    ext i; simp only [S10, B4, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, true_iff]
    have := (f i).isLt; omega
  have hd1 : Disjoint S3 B1 := by rw [Finset.disjoint_left]; intro i h1 h2; simp only [S3, B1, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have hd2 : Disjoint S6 B2 := by rw [Finset.disjoint_left]; intro i h1 h2; simp only [S6, B2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have hd3 : Disjoint S8 B3 := by rw [Finset.disjoint_left]; intro i h1 h2; simp only [S8, B3, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have hd4 : Disjoint S10 B4 := by rw [Finset.disjoint_left]; intro i h1 h2; simp only [S10, B4, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have hS3c : S3.card = B0.card := congrArg Finset.card hS3
  have hc6 : S6.card = B0.card + B1.card := by rw [hS6, Finset.card_union_of_disjoint hd1, hS3c]
  have hc8 : S8.card = B0.card + B1.card + B2.card := by rw [hS8, Finset.card_union_of_disjoint hd2, hc6]
  have hc10 : S10.card = B0.card + B1.card + B2.card + B3.card := by rw [hS10, Finset.card_union_of_disjoint hd3, hc8]
  have hck : k = B0.card + B1.card + B2.card + B3.card + B4.card := by
    have := congrArg Finset.card hU
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_union_of_disjoint hd4, hc10] at this
    exact this
  refine ⟨B0.card, B1.card, B2.card, B3.card, B4.card,
    card_filter_range_le f 0 3 (by omega),
    card_filter_range_le f 3 6 (by omega),
    card_filter_range_le f 6 8 (by omega),
    card_filter_range_le f 8 10 (by omega),
    card_filter_range_le f 10 12 (by omega),
    hck, ?_⟩
  intro i j
  rw [hf i j, Fin.lt_def, w_val_eq (f i), w_val_eq (f j)]
  have hi3 : (f i).val < 3 ↔ i.val < B0.card := by rw [← hS3c]; exact filter_lt_iff_val_lt f 3 i
  have hi6 : (f i).val < 6 ↔ i.val < B0.card + B1.card := by rw [← hc6]; exact filter_lt_iff_val_lt f 6 i
  have hi8 : (f i).val < 8 ↔ i.val < B0.card + B1.card + B2.card := by rw [← hc8]; exact filter_lt_iff_val_lt f 8 i
  have hi10 : (f i).val < 10 ↔ i.val < B0.card + B1.card + B2.card + B3.card := by rw [← hc10]; exact filter_lt_iff_val_lt f 10 i
  have hj3 : (f j).val < 3 ↔ j.val < B0.card := by rw [← hS3c]; exact filter_lt_iff_val_lt f 3 j
  have hj6 : (f j).val < 6 ↔ j.val < B0.card + B1.card := by rw [← hc6]; exact filter_lt_iff_val_lt f 6 j
  have hj8 : (f j).val < 8 ↔ j.val < B0.card + B1.card + B2.card := by rw [← hc8]; exact filter_lt_iff_val_lt f 8 j
  have hj10 : (f j).val < 10 ↔ j.val < B0.card + B1.card + B2.card + B3.card := by rw [← hc10]; exact filter_lt_iff_val_lt f 10 j
  have hlt : i.val < j.val ↔ (f i).val < (f j).val := (f.lt_iff_lt (a := i) (b := j)).symm
  exact block_order_aux B0.card B1.card B2.card B3.card B4.card (f i).val (f j).val i.val j.val
    (f i).isLt (f j).isLt (by have := i.isLt; omega) (by have := j.isLt; omega)
    hi3 hi6 hi8 hi10 hj3 hj6 hj8 hj10 hlt

-- =========================================================================
-- Section 3: Unwinding reduced words and direct-sum splitting on List ℕ
-- =========================================================================

private def invs {n : ℕ} (q : Fin n → ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 < p.2 ∧ q p.2 < q p.1

private theorem adjacent_order {n : ℕ} {a b x y : Fin n}
    (hab : a.val + 1 = b.val) (hxy : x < y) (hne : (x, y) ≠ (a, b)) :
    Equiv.swap a b x < Equiv.swap a b y := by
  have hne' : x ≠ a ∨ y ≠ b := by
    by_contra h
    push_neg at h
    exact hne (Prod.ext h.1 h.2)
  rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
  split_ifs <;> simp_all only [Fin.lt_def, Fin.ext_iff] <;> omega

private theorem inv_erase {n : ℕ} (q : Fin n → ℕ) {a b : Fin n}
    (hab : a.val + 1 = b.val) :
    ((invs (q ∘ Equiv.swap a b)).erase (a, b)).card = ((invs q).erase (a, b)).card := by
  let t : Fin n × Fin n → Fin n × Fin n :=
    fun p => (Equiv.swap a b p.1, Equiv.swap a b p.2)
  have invol (p) : t (t p) = p := by simp [t]
  have maps {q : Fin n → ℕ} {p} (hp : p ∈ (invs q).erase (a, b)) :
      t p ∈ (invs (q ∘ Equiv.swap a b)).erase (a, b) := by
    simp only [Finset.mem_erase, invs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    obtain ⟨hne, hlt, hq⟩ := hp
    have hh := adjacent_order hab hlt hne
    refine ⟨?_, hh, by simpa [t] using hq⟩
    intro he
    have ht := congrArg t he
    rw [invol] at ht
    have hba : b < a := by
      simpa [t, ht, Equiv.swap_apply_left, Equiv.swap_apply_right] using hlt
    omega
  apply Finset.card_bij' (fun p _ => t p) (fun p _ => t p)
  · intro p hp
    convert maps hp using 1
    simp [Function.comp_def]
  · intro p hp
    exact maps hp
  · intro p _
    exact invol p
  · intro p _
    exact invol p

private theorem inv_step {n : ℕ} (q : Fin n → ℕ) {a b : Fin n}
    (hab : a.val + 1 = b.val) :
    (invs q).card ≤ (invs (q ∘ Equiv.swap a b)).card + 1 ∧
      ((invs q).card = (invs (q ∘ Equiv.swap a b)).card + 1 → q b < q a) := by
  have he := inv_erase q hab
  have hg := Finset.card_erase_le (s := invs (q ∘ Equiv.swap a b)) (a := (a, b))
  by_cases h : (a, b) ∈ invs q
  · have hc := Finset.card_erase_add_one h
    exact ⟨by omega, fun _ => (Finset.mem_filter.mp h).2.2⟩
  · rw [Finset.erase_eq_of_notMem h] at he
    exact ⟨by omega, fun hh => False.elim (by omega)⟩

private def moves {n : ℕ} (q : Fin n → ℕ) (l : List ℕ) : Fin n → ℕ :=
  l.foldl (fun f i => f ∘ simpleTransposition n i) q

private theorem moves_eq_comp_prod {n : ℕ} (q : Fin n → ℕ) (l : List ℕ) :
    moves q l = q ∘ (l.map (simpleTransposition n)).prod := by
  induction l generalizing q with
  | nil =>
    ext x; simp [moves]
  | cons i l ih =>
    simp only [moves, List.foldl_cons, List.map_cons, List.prod_cons]
    change moves (q ∘ simpleTransposition n i) l = _
    rw [ih (q ∘ simpleTransposition n i)]
    ext x; rfl

private theorem inv_bound {n : ℕ} (q : Fin n → ℕ) (l : List ℕ)
    (hl : ∀ i ∈ l, 0 < i ∧ i < n) :
    (invs q).card ≤ (invs (moves q l)).card + l.length := by
  induction l generalizing q with
  | nil => simp [moves]
  | cons i l ih =>
    have hi := hl i (by simp)
    have hb := (inv_step q (a := ⟨i - 1, by omega⟩) (b := ⟨i, hi.2⟩) (by simp; omega)).1
    have ht := ih (q ∘ simpleTransposition n i) (fun j hj => hl j (by simp [hj]))
    simp only [moves, List.foldl_cons, simpleTransposition, dif_pos hi, List.length_cons] at ht ⊢
    omega

private theorem inversionCount_eq_invs_inv {n : ℕ} (v : Equiv.Perm (Fin n)) :
    inversionCount v = (invs (fun i : Fin n => (v⁻¹ i).val)).card := by
  unfold inversionCount invs
  apply Finset.card_bij (fun p _ => (v p.2, v p.1))
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    refine ⟨hp.2, ?_⟩
    change (v.symm (v p.1)).val < (v.symm (v p.2)).val
    simp only [Equiv.symm_apply_apply]
    exact hp.1
  · intro p₁ _ p₂ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (v.injective h.2) (v.injective h.1)
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    refine ⟨(v⁻¹ p.2, v⁻¹ p.1), ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hp.2, by simpa using hp.1⟩

-- List-level swap, inversion count, and unwinding predicate
private def swapAt : List ℕ → ℕ → List ℕ
  | a :: b :: rest, 0 => b :: a :: rest
  | a :: rest, k + 1 => a :: swapAt rest k
  | l, _ => l

private theorem swapAt_length (l : List ℕ) (k : ℕ) : (swapAt l k).length = l.length := by
  induction l generalizing k with
  | nil => cases k <;> rfl
  | cons a t ih =>
    cases k with
    | zero => cases t <;> rfl
    | succ k' => simp [swapAt, ih]

private theorem swapAt_getElem (l : List ℕ) (k j : ℕ)
    (hk : k + 1 < l.length) (hj : j < l.length) :
    (swapAt l k)[j]'(by rw [swapAt_length]; exact hj) =
      if j = k then l[k + 1]
      else if j = k + 1 then l[k]
      else l[j] := by
  induction l generalizing k j with
  | nil => simp at hk
  | cons a t ih =>
    cases k with
    | zero =>
      cases t with
      | nil => simp at hk
      | cons b rest =>
        cases j with
        | zero => simp [swapAt]
        | succ j' =>
          cases j' with
          | zero => simp [swapAt]
          | succ j'' => simp [swapAt]
    | succ k' =>
      cases j with
      | zero => simp [swapAt]
      | succ j' =>
        simp only [swapAt, List.getElem_cons_succ]
        rw [ih k' j' (by simpa using hk) (by simpa using hj)]
        split_ifs <;> omega

private theorem swapAt_ofFn {n : ℕ} (q : Fin n → ℕ) (i : ℕ) (hi : 0 < i ∧ i < n) :
    swapAt (List.ofFn q) (i - 1) = List.ofFn (q ∘ simpleTransposition n i) := by
  apply List.ext_getElem
  · rw [swapAt_length, List.length_ofFn, List.length_ofFn]
  · intro j h1 h2
    have hj : j < n := by simpa [List.length_ofFn] using h2
    rw [swapAt_getElem (List.ofFn q) (i - 1) j (by simp; omega) (by simp; omega)]
    simp only [List.getElem_ofFn, Function.comp_apply, simpleTransposition, dif_pos hi,
      Equiv.swap_apply_def]
    by_cases h1' : j = i - 1
    · subst h1'
      simp only [↓reduceIte]
      congr 1; apply Fin.ext; simp; omega
    · by_cases h2' : j = i
      · subst h2'
        have hne : (⟨j, hj⟩ : Fin n) ≠ ⟨j - 1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        rw [if_neg (show ¬ j = j - 1 by omega), if_pos (show j = j - 1 + 1 by omega),
          if_neg hne, if_pos rfl]
      · have hne1 : (⟨j, hj⟩ : Fin n) ≠ ⟨i - 1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        have hne2 : (⟨j, hj⟩ : Fin n) ≠ ⟨i, hi.2⟩ := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        simp only [h1', show ¬ j = i - 1 + 1 by omega, ↓reduceIte, hne1, hne2]

private def runList : List ℕ → List ℕ → Option (List ℕ)
  | q, [] => some q
  | q, i :: rest =>
    if 0 < i ∧ i < q.length ∧ q.getD i 0 < q.getD (i - 1) 0 then
      runList (swapAt q (i - 1)) rest
    else none

private theorem runList_append (q l₁ l₂ : List ℕ) :
    runList q (l₁ ++ l₂) = (runList q l₁).bind (fun q' => runList q' l₂) := by
  induction l₁ generalizing q with
  | nil => simp [runList]
  | cons i l₁ ih =>
    simp only [List.cons_append, runList]
    split_ifs with h
    · exact ih (swapAt q (i - 1))
    · rfl

private theorem runList_of_eg {n : ℕ} (v : Equiv.Perm (Fin n)) (l : List ℕ)
    (hlen : l.length = inversionCount v)
    (hmem : ∀ i ∈ l, 0 < i ∧ i < n)
    (hprod : (l.map (simpleTransposition n)).prod = v) :
    runList (List.ofFn fun i : Fin n => (v⁻¹ i).val) l = some (List.range n) := by
  have hmoves : moves (fun i : Fin n => (v⁻¹ i).val) l = fun i : Fin n => i.val := by
    rw [moves_eq_comp_prod, hprod]
    ext i; simp
  have hzero : (invs (fun i : Fin n => i.val)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro p hp
    simp only [invs, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hp
    omega
  have heq : (invs (fun i : Fin n => (v⁻¹ i).val)).card =
      (invs (moves (fun i : Fin n => (v⁻¹ i).val) l)).card + l.length := by
    rw [hmoves, hzero, zero_add, hlen, inversionCount_eq_invs_inv]
  have aux : ∀ (q : Fin n → ℕ) (l : List ℕ), (∀ i ∈ l, 0 < i ∧ i < n) →
      (invs q).card = (invs (moves q l)).card + l.length →
      runList (List.ofFn q) l = some (List.ofFn (moves q l)) := by
    intro q l
    induction l generalizing q with
    | nil =>
      intro _ _
      simp [runList, moves]
    | cons i l ih =>
      intro hl he
      have hi := hl i (by simp)
      have hl' : ∀ j ∈ l, 0 < j ∧ j < n := fun j hj => hl j (by simp [hj])
      have ht := inv_bound (q ∘ simpleTransposition n i) l hl'
      have hb := inv_step q (a := ⟨i - 1, by omega⟩) (b := ⟨i, hi.2⟩) (by simp; omega)
      simp only [moves, List.foldl_cons, simpleTransposition, dif_pos hi, List.length_cons] at he ht
      have hlt : q ⟨i, hi.2⟩ < q ⟨i - 1, by omega⟩ := hb.2 (by omega)
      have hcond : 0 < i ∧ i < (List.ofFn q).length ∧
          (List.ofFn q).getD i 0 < (List.ofFn q).getD (i - 1) 0 := by
        refine ⟨hi.1, by simp [hi.2], ?_⟩
        simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi.2, ↓reduceDIte,
          show i - 1 < n by omega, Option.getD_some]
        exact hlt
      simp only [runList, if_pos hcond, swapAt_ofFn q i hi]
      have hrec := ih (q ∘ simpleTransposition n i) hl' (by
        simp only [moves, simpleTransposition, dif_pos hi]
        omega)
      simpa [moves] using hrec
  rw [aux _ l hmem heq, hmoves]
  congr 1
  apply List.ext_getElem
  · simp
  · intro j h1 h2; simp

private theorem swapAt_append_left (qL qR : List ℕ) (k : ℕ) (hk : k + 1 < qL.length) :
    swapAt (qL ++ qR) k = swapAt qL k ++ qR := by
  induction qL generalizing k with
  | nil => simp at hk
  | cons a t ih =>
    cases k with
    | zero =>
      cases t with
      | nil => simp at hk
      | cons b rest => simp [swapAt]
    | succ k' =>
      simp only [List.cons_append, swapAt]
      rw [ih k' (by simpa using hk)]

private theorem swapAt_append_right (qL qR : List ℕ) (k : ℕ) (hk : qL.length ≤ k) :
    swapAt (qL ++ qR) k = qL ++ swapAt qR (k - qL.length) := by
  induction qL generalizing k with
  | nil => simp
  | cons a t ih =>
    cases k with
    | zero => simp at hk
    | succ k' =>
      simp only [List.cons_append, swapAt, List.length_cons, Nat.succ_sub_succ_eq_sub]
      rw [ih k' (by simpa using hk)]

private theorem swapAt_map (f : ℕ → ℕ) (l : List ℕ) (k : ℕ) :
    swapAt (l.map f) k = (swapAt l k).map f := by
  induction l generalizing k with
  | nil => cases k <;> rfl
  | cons a t ih =>
    cases k with
    | zero => cases t <;> rfl
    | succ k' => simp [swapAt, ih]

private theorem swapAt_mem_iff (l : List ℕ) (k x : ℕ) :
    x ∈ swapAt l k ↔ x ∈ l := by
  induction l generalizing k with
  | nil => cases k <;> simp [swapAt]
  | cons a t ih =>
    cases k with
    | zero =>
      cases t with
      | nil => simp [swapAt]
      | cons b rest => simp only [swapAt, List.mem_cons]; tauto
    | succ k' =>
      simp only [swapAt, List.mem_cons, ih]

private theorem range_add (p q : ℕ) :
    List.range (p + q) = List.range p ++ (List.range q).map (· + p) := by
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    simp only [List.getElem_range, List.getElem_append, List.length_range, List.getElem_map]
    split_ifs <;> omega

private theorem runList_split (p q : ℕ) (qL qR word : List ℕ)
    (hp : qL.length = p) (hq : qR.length = q)
    (hL : ∀ a ∈ qL, a < p)
    (hrun : runList (qL ++ qR.map (· + p)) word = some (List.range (p + q))) :
    (∀ i ∈ word, i ≠ p) ∧
    runList qL (word.filter (· < p)) = some (List.range p) ∧
    runList qR ((word.filter (· > p)).map (· - p)) = some (List.range q) := by
  induction word generalizing qL qR with
  | nil =>
    simp only [runList, Option.some.injEq] at hrun
    rw [range_add] at hrun
    have hlen : qL.length = (List.range p).length := by simp [hp]
    have ⟨eL, eR⟩ := List.append_inj hrun hlen
    have eR' : qR = List.range q := List.map_injective_iff.mpr (fun a b h => by omega) eR
    simp [runList, eL, eR']
  | cons i rest ih =>
    simp only [runList] at hrun
    split_ifs at hrun with hcond
    · obtain ⟨hi0, hilen, hlt⟩ := hcond
      have htot : (qL ++ qR.map (· + p)).length = p + q := by simp [hp, hq]
      rw [htot] at hilen
      have hne : i ≠ p := by
        intro hip
        have h1 : (qL ++ qR.map (· + p)).getD (p - 1) 0 = qL[p - 1]'(by omega) := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (show p - 1 < qL.length by omega)]
          simp [show p - 1 < qL.length by omega]
        have h2 : (qL ++ qR.map (· + p)).getD p 0 = qR[0]'(by omega) + p := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (show qL.length ≤ p by omega)]
          simp [hp, show 0 < qR.length by omega]
        rw [hip] at hlt
        rw [h1, h2] at hlt
        have := hL _ (List.getElem_mem (show p - 1 < qL.length by omega))
        omega
      by_cases hil : i < p
      · have hsw : swapAt (qL ++ qR.map (· + p)) (i - 1) = swapAt qL (i - 1) ++ qR.map (· + p) :=
          swapAt_append_left qL _ (i - 1) (by omega)
        rw [hsw] at hrun
        have ⟨hrest_ne, hrest_L, hrest_R⟩ := ih (swapAt qL (i - 1)) qR
          (by rw [swapAt_length, hp]) hq
          (fun a ha => hL a ((swapAt_mem_iff qL (i - 1) a).mp ha)) hrun
        have hltL : qL.getD i 0 < qL.getD (i - 1) 0 := by
          have g1 : (qL ++ qR.map (· + p)).getD i 0 = qL.getD i 0 := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (show i < qL.length by omega)]
          have g2 : (qL ++ qR.map (· + p)).getD (i - 1) 0 = qL.getD (i - 1) 0 := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (show i - 1 < qL.length by omega)]
          rwa [g1, g2] at hlt
        refine ⟨fun x hx => ?_, ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx'
          · exact hne
          · exact hrest_ne x hx'
        · simp only [List.filter_cons, decide_eq_true hil, ↓reduceIte]
          simp only [runList, if_pos (show 0 < i ∧ i < qL.length ∧ qL.getD i 0 < qL.getD (i - 1) 0 from ⟨hi0, by omega, hltL⟩)]
          exact hrest_L
        · simp only [List.filter_cons, show decide (i > p) = false by simp; omega, Bool.false_eq_true, ↓reduceIte]
          exact hrest_R
      · have hig : p < i := by omega
        have hsw : swapAt (qL ++ qR.map (· + p)) (i - 1) =
            qL ++ (swapAt qR (i - p - 1)).map (· + p) := by
          rw [swapAt_append_right qL _ (i - 1) (by omega), hp, swapAt_map]
          have hsub : i - 1 - p = i - p - 1 := by omega
          rw [hsub]
        rw [hsw] at hrun
        have ⟨hrest_ne, hrest_L, hrest_R⟩ := ih qL (swapAt qR (i - p - 1))
          hp (by rw [swapAt_length, hq]) hL hrun
        have hltR : qR.getD (i - p) 0 < qR.getD (i - p - 1) 0 := by
          have g1 : (qL ++ qR.map (· + p)).getD i 0 = qR[i - p]'(by omega) + p := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (show qL.length ≤ i by omega)]
            simp [hp, show i - p < qR.length by omega]
          have g2 : (qL ++ qR.map (· + p)).getD (i - 1) 0 = qR[i - p - 1]'(by omega) + p := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (show qL.length ≤ i - 1 by omega)]
            have : i - 1 - qL.length = i - p - 1 := by omega
            simp [this, show i - p - 1 < qR.length by omega]
          rw [g1, g2] at hlt
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i - p < qR.length by omega),
            List.getElem?_eq_getElem (show i - p - 1 < qR.length by omega), Option.getD_some]
          omega
        refine ⟨fun x hx => ?_, ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx'
          · exact hne
          · exact hrest_ne x hx'
        · simp only [List.filter_cons, show decide (i < p) = false by simp; omega, Bool.false_eq_true, ↓reduceIte]
          exact hrest_L
        · simp only [List.filter_cons, show decide (i > p) = true by simp; omega, ↓reduceIte, List.map_cons]
          simp only [runList, if_pos (show 0 < i - p ∧ i - p < qR.length ∧ qR.getD (i - p) 0 < qR.getD (i - p - 1) 0 from ⟨by omega, by omega, hltR⟩)]
          exact hrest_R

-- =========================================================================
-- Section 4: invList, Kernel Enumerator, and Completeness Theorem
-- =========================================================================

private def invList : List ℕ → ℕ
  | [] => 0
  | x :: xs => (xs.filter (· < x)).length + invList xs

private theorem invList_swapAt_of_lt (q : List ℕ) (k : ℕ)
    (hk : k + 1 < q.length) (hlt : q[k + 1] < q[k]'(by omega)) :
    invList (swapAt q k) + 1 = invList q := by
  induction q generalizing k with
  | nil => simp at hk
  | cons a t ih =>
    cases k with
    | zero =>
      cases t with
      | nil => simp at hk
      | cons b rest =>
        simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hlt
        simp only [swapAt, invList, List.filter_cons, decide_eq_true hlt,
          show decide (a < b) = false by simp; omega, ↓reduceIte, Bool.false_eq_true, List.length_cons]
        omega
    | succ k' =>
      simp only [swapAt, invList]
      have hrec := ih k' (by simpa using hk) (by simpa using hlt)
      have hperm : (swapAt t k').Perm t := by
        clear ih hrec hlt hk
        induction t generalizing k' with
        | nil => cases k' <;> simp [swapAt]
        | cons u v ihv =>
          cases k' with
          | zero =>
            cases v with
            | nil => simp [swapAt]
            | cons w r => exact List.Perm.swap u w r
          | succ k'' => simp only [swapAt]; exact List.Perm.cons u (ihv k'')
      have hflt : ((swapAt t k').filter (· < a)).length = (t.filter (· < a)).length :=
        (hperm.filter (· < a)).length_eq
      omega

private theorem invList_range (n : ℕ) : invList (List.range n) = 0 := by
  have aux : ∀ a m, invList ((List.range m).map (· + a)) = 0 := by
    intro a m
    induction m generalizing a with
    | zero => simp [invList]
    | succ m ih =>
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, invList]
      have h1 : (((List.range m).map (fun x => (x + 1) + a)).filter (· < 0 + a)).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro x hx
        simp only [List.mem_map, List.mem_range] at hx
        obtain ⟨y, _, rfl⟩ := hx
        simp
      have h2 : (List.range m).map ((· + a) ∘ (· + 1)) = (List.range m).map (· + (a + 1)) := by
        apply List.map_congr_left; intro x _; simp; omega
      rw [h2]
      have h1' : (((List.range m).map (· + (a + 1))).filter (· < 0 + a)).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro x hx; simp only [List.mem_map, List.mem_range] at hx
        obtain ⟨y, _, rfl⟩ := hx; simp; omega
      rw [h1', ih (a + 1)]
  simpa using aux 0 n

private theorem runList_length_eq_invList (q l q' : List ℕ)
    (h : runList q l = some q') :
    invList q = invList q' + l.length := by
  induction l generalizing q with
  | nil =>
    simp only [runList, Option.some.injEq] at h
    subst h; simp
  | cons i rest ih =>
    simp only [runList] at h
    split_ifs at h with hcond
    · obtain ⟨hi0, hilen, hlt⟩ := hcond
      have hlt' : q[i]'(by omega) < q[i - 1]'(by omega) := by
        simpa [List.getD_eq_getElem?_getD, hilen, show i - 1 < q.length by omega] using hlt
      have hinv := invList_swapAt_of_lt q (i - 1) (by omega) (by convert hlt' using 2; omega)
      have hrec := ih (swapAt q (i - 1)) h
      simp only [List.length_cons]
      omega

private theorem runList_length_pres (q l q' : List ℕ)
    (h : runList q l = some q') : q'.length = q.length := by
  induction l generalizing q with
  | nil => simp only [runList, Option.some.injEq] at h; subst h; rfl
  | cons i rest ih =>
    simp only [runList] at h
    split_ifs at h with hc
    rw [ih _ h, swapAt_length]

-- Kernel enumerator (proven 100% decidable in ~20s in test_a224287.lean!)
private def fillCol (n : ℕ) (r0 prev_r0 : ℕ) (prev_col : List ℕ) :
    ℕ → ℕ → List ℕ → List (List ℕ × List ℕ)
  | 0, _, q => [([], q)]
  | need + 1, maxVal, q =>
    let curRow := r0 + need
    let minFromPrev :=
      if prev_r0 ≤ curRow then prev_col.getD (curRow - prev_r0) 0 else 0
    let lo := max (need + 1) minFromPrev
    let hi := min maxVal (n - 1)
    if hi < lo then []
    else
      (List.range (hi - lo + 1)).flatMap fun d =>
        let v := lo + d
        if q.getD v 0 < q.getD (v - 1) 0 then
          let q' := swapAt q (v - 1)
          (fillCol n r0 prev_r0 prev_col need (v - 1) q').map fun (rest, q'') =>
            (rest ++ [v], q'')
        else []

private def trimZeros (l : List ℕ) : List ℕ :=
  (l.reverse.dropWhile (· == 0)).reverse

private def enumCols (n : ℕ) (col1 : List ℕ) :
    ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → ℕ → List (List (List ℕ) × List ℕ)
  | 0, _, _, _, _, _, _ => []
  | fuel + 1, j, prevH, prevR0, prevCol, q, rem =>
    let r0 := col1.getD j 0
    if rem == 0 then
      if r0 ≤ prevH then
        let tailH := col1.drop j
        [(List.replicate tailH.length [], tailH)]
      else []
    else
      let maxH2 := min (min rem (n - 1)) (prevH - r0)
      let minH2 := if j < col1.length then 0 else 1
      if prevH < r0 || maxH2 < minH2 then []
      else
        (List.range (maxH2 - minH2 + 1)).flatMap fun dh =>
          let h2 := minH2 + dh
          let H := r0 + h2
          if h2 == 0 then
            (enumCols n col1 fuel (j + 1) H r0 [] q rem).map fun (cs, hs) =>
              ([] :: cs, H :: hs)
          else
            (fillCol n r0 prevR0 prevCol h2 (n - 1) q).flatMap fun (curCol, q') =>
              (enumCols n col1 fuel (j + 1) H r0 curCol q' (rem - h2)).map fun (cs, hs) =>
                (curCol :: cs, H :: hs)

private def enumSkew (n : ℕ) (q : List ℕ) (col1 : List ℕ) : List (List (List ℕ) × List ℕ) :=
  let rem := invList q
  enumCols n col1 (rem + col1.length + 1) 0 (rem + n + 10) (rem + n + 10) [] q rem

private def noDupList {α : Type} [DecidableEq α] : List α → Bool
  | [] => true
  | x :: xs => !(xs.any (· == x)) && noDupList xs

private theorem nodup_of_noDupList {α : Type} [DecidableEq α] (l : List α)
    (h : noDupList l = true) : l.Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [noDupList, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
      beq_iff_eq] at h
    exact List.nodup_cons.mpr ⟨fun hx => h.1 x hx rfl, ih h.2⟩

private theorem eq_of_nodup_map {α β : Type} {f : α → β} {l : List α}
    (hn : (l.map f).Nodup) {a b : α} (ha : a ∈ l) (hb : b ∈ l) (he : f a = f b) : a = b := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact False.elim (hn.1 ⟨b, hb', he.symm⟩)
    · exact False.elim (hn.1 ⟨a, ha', he⟩)
    · exact ih hn.2 ha' hb'

private theorem pairwise_strict_bound (l : List ℕ) (hp : l.Pairwise (· < ·))
    (hpos : ∀ x ∈ l, 0 < x) : ∀ t (ht : t < l.length), t + 1 ≤ l[t] := by
  intro t
  induction t with
  | zero =>
    intro ht
    have := hpos l[0] (List.getElem_mem ht)
    omega
  | succ t' ih =>
    intro ht
    have hprev := ih (by omega)
    have hlt : l[t']'(by omega) < l[t' + 1]'ht :=
      List.pairwise_iff_getElem.mp hp t' (t' + 1) (by omega) ht (by omega)
    omega

-- Completeness of fillCol
private theorem mem_fillCol (n r0 prev_r0 : ℕ) (prev_col : List ℕ)
    (h2 maxVal : ℕ) (q q' : List ℕ) (hqlen : q.length = n) (col : List ℕ)
    (hlen : col.length = h2)
    (hstr : col.Pairwise (· < ·))
    (hpos : ∀ x ∈ col, 0 < x ∧ x < n)
    (hmax : ∀ x ∈ col, x ≤ maxVal)
    (hrow : ∀ t (ht : t < col.length), prev_r0 ≤ r0 + t →
      prev_col.getD (r0 + t - prev_r0) 0 ≤ col[t])
    (hrun : runList q col.reverse = some q') :
    (col, q') ∈ fillCol n r0 prev_r0 prev_col h2 maxVal q := by
  induction h2 generalizing maxVal q col with
  | zero =>
    have hnil : col = [] := List.eq_nil_of_length_eq_zero hlen
    subst hnil
    simp only [List.reverse_nil, runList, Option.some.injEq] at hrun
    subst hrun
    simp [fillCol]
  | succ need ih =>
    have hne : col ≠ [] := by intro h; rw [h] at hlen; simp at hlen
    let init := col.dropLast
    let v := col.getLast hne
    have hcol : col = init ++ [v] := (List.dropLast_append_getLast hne).symm
    have hinit_len : init.length = need := by
      have := congrArg List.length hcol; simp [hlen] at this; omega
    have hrev : col.reverse = v :: init.reverse := by
      rw [hcol]; simp
    rw [hrev, runList] at hrun
    split_ifs at hrun with hcond
    · obtain ⟨hv0, hvlen, hvlt⟩ := hcond
      have hstr' : init.Pairwise (· < ·) ∧ ∀ x ∈ init, x < v := by
        rw [hcol, List.pairwise_append] at hstr
        exact ⟨hstr.1, fun x hx => hstr.2.2 x hx v (by simp)⟩
      have hv_ge_need : need + 1 ≤ v := by
        have hb := pairwise_strict_bound col hstr (fun x hx => (hpos x hx).1) need (by omega)
        have hv_eq : col[need]'(by omega) = v := by
          simp [v, List.getLast_eq_getElem, hlen]
        rwa [hv_eq] at hb
      have hv_ge_prev : (if prev_r0 ≤ r0 + need then prev_col.getD (r0 + need - prev_r0) 0 else 0) ≤ v := by
        split_ifs with hpr
        · have hr := hrow need (by omega) hpr
          have hv_eq : col[need]'(by omega) = v := by simp [v, List.getLast_eq_getElem, hlen]
          rwa [hv_eq] at hr
        · omega
      have hv_le_max : v ≤ maxVal := hmax v (by rw [hcol]; simp)
      have hv_lt_n : v < n := (hpos v (by rw [hcol]; simp)).2
      let curRow := r0 + need
      let minFromPrev := if prev_r0 ≤ curRow then prev_col.getD (curRow - prev_r0) 0 else 0
      let lo := max (need + 1) minFromPrev
      let hi := min maxVal (n - 1)
      have hlo : lo ≤ v := max_le hv_ge_need hv_ge_prev
      have hhi : v ≤ hi := le_min hv_le_max (by omega)
      have hnot : ¬ (hi < lo) := by omega
      unfold fillCol
      change (col, q') ∈ if hi < lo then [] else
        (List.range (hi - lo + 1)).flatMap fun d =>
          if q.getD (lo + d) 0 < q.getD (lo + d - 1) 0 then
            (fillCol n r0 prev_r0 prev_col need (lo + d - 1) (swapAt q (lo + d - 1))).map fun (rest, q'') =>
              (rest ++ [lo + d], q'')
          else []
      rw [if_neg hnot]
      simp only [List.mem_flatMap, List.mem_range]
      refine ⟨v - lo, by omega, ?_⟩
      have hv_eq : lo + (v - lo) = v := by omega
      simp only [hv_eq, if_pos hvlt, List.mem_map]
      have hih := ih (v - 1) (swapAt q (v - 1)) (by rw [swapAt_length, hqlen]) init hinit_len
        hstr'.1
        (fun x hx => hpos x (by rw [hcol]; simp [hx]))
        (fun x hx => by have := hstr'.2 x hx; omega)
        (fun t ht hpr => by
          have hr := hrow t (by rw [hcol]; simp; omega) hpr
          have heq : col[t]'(by rw [hcol]; simp; omega) = init[t]'ht := by
            simp [hcol, List.getElem_append_left ht]
          rwa [heq] at hr)
        hrun
      exact ⟨(init, q'), hih, by simp [hcol]⟩

-- Completeness of enumCols
private theorem mem_enumCols (n : ℕ) (col1 : List ℕ)
    (hcol1_dec : col1.Pairwise (· ≥ ·))
    (fuel j prevH prevR0 : ℕ) (prevCol q : List ℕ) (rem : ℕ)
    (hqlen : q.length = n) (hrem : rem = invList q)
    (cols : List (List ℕ))
    (hfuel : rem + (col1.length - j) + 1 ≤ fuel)
    (hprevH_le : col1.getD j 0 + (cols.headD []).length ≤ prevH)
    (hcols_H_dec : ∀ k (hk : k + 1 < cols.length),
      col1.getD (j + k + 1) 0 + (cols[k + 1]'hk).length ≤
      col1.getD (j + k) 0 + (cols[k]'(by omega)).length)
    (hcols_str : ∀ c ∈ cols, c.Pairwise (· < ·))
    (hcols_pos : ∀ c ∈ cols, ∀ x ∈ c, 0 < x ∧ x < n)
    (hcols_row0 : ∀ (h0 : 0 < cols.length) t (ht : t < (cols[0]'h0).length),
      prevR0 ≤ col1.getD j 0 + t →
      prevCol.getD (col1.getD j 0 + t - prevR0) 0 ≤ (cols[0]'h0)[t]'ht)
    (hcols_row : ∀ k (hk : k + 1 < cols.length) t (ht : t < (cols[k + 1]'hk).length),
      col1.getD (j + k) 0 ≤ col1.getD (j + k + 1) 0 + t →
      (cols[k]'(by omega)).getD (col1.getD (j + k + 1) 0 + t - col1.getD (j + k) 0) 0 ≤
        (cols[k + 1]'hk)[t]'ht)
    (hcols_trim : (rem = 0 → cols = List.replicate (col1.length - j) []) ∧
      (0 < rem → ∀ k (hk : k < cols.length), col1.length ≤ j + k → 0 < (cols[k]'hk).length) ∧
      (0 < rem → col1.length ≤ j + cols.length))
    (hrun : runList q (cols.flatMap List.reverse) = some (List.range n)) :
    (cols, (List.range cols.length).map fun k => col1.getD (j + k) 0 + (cols[k]?.getD []).length) ∈
      enumCols n col1 fuel j prevH prevR0 prevCol q rem := by
  induction fuel generalizing j prevH prevR0 prevCol q rem cols with
  | zero => omega
  | succ fuel' ih =>
    unfold enumCols
    by_cases hrem0 : rem = 0
    · have hcols_eq := hcols_trim.1 hrem0
      have hr0_le : col1.getD j 0 ≤ prevH := by
        have := hprevH_le; omega
      simp only [hrem0, beq_self_eq_true, ↓reduceIte, hr0_le, List.mem_singleton, Prod.mk.injEq]
      refine ⟨by simp [hcols_eq], ?_⟩
      apply List.ext_getElem
      · simp [hcols_eq]
      · intro k h1 h2
        simp only [List.length_map, List.length_range, List.length_drop, hcols_eq,
          List.length_replicate] at h1 h2
        simp only [List.getElem_map, List.getElem_range, List.getElem_drop, hcols_eq,
          List.length_replicate, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (show j + k < col1.length by omega),
          List.getElem?_eq_getElem (show k < (List.replicate (col1.length - j) []).length by simp; omega),
          List.getElem_replicate, List.length_nil, Option.getD_some, add_zero]
    · have hrem_pos : 0 < rem := Nat.pos_of_ne_zero hrem0
      have htot_len : (cols.flatMap List.reverse).length = rem := by
        have hrl := runList_length_eq_invList q (cols.flatMap List.reverse) (List.range n) hrun
        rw [invList_range, zero_add] at hrl
        omega
      have hcols_ne : cols ≠ [] := by
        intro hnil; subst hnil; simp at htot_len; omega
      cases cols with
      | nil => exact False.elim (hcols_ne rfl)
      | cons curCol restCols =>
        let r0 := col1.getD j 0
        let h2 := curCol.length
        let H := r0 + h2
        have hH_le : H ≤ prevH := by simpa [H, r0, h2] using hprevH_le
        have hcur_str := hcols_str curCol (by simp)
        have hcur_pos := hcols_pos curCol (by simp)
        have hh2_le_rem : h2 ≤ rem := by
          simp only [List.flatMap_cons, List.length_append, List.length_reverse] at htot_len
          omega
        have hh2_lt_n : h2 ≤ n - 1 := by
          cases h2_eq : curCol.length with
          | zero => omega
          | succ m =>
            have hb := pairwise_strict_bound curCol hcur_str (fun x hx => (hcur_pos x hx).1) m (by omega)
            have hltn := (hcur_pos _ (List.getElem_mem (show m < curCol.length by omega))).2
            omega
        have hminH2 : (if j < col1.length then 0 else 1) ≤ h2 := by
          split_ifs with hjc
          · omega
          · exact hcols_trim.2.1 hrem_pos 0 (by simp) (by omega)
        have hmaxH2 : h2 ≤ min (min rem (n - 1)) (prevH - r0) := by omega
        let minH2 := if j < col1.length then 0 else 1
        let maxH2 := min (min rem (n - 1)) (prevH - r0)
        have hnot_bad : ¬ ((prevH < r0 || maxH2 < minH2) = true) := by
          simp only [Bool.or_eq_true, decide_eq_true_eq, maxH2, minH2]; omega
        simp only [show (rem == 0) = false by simp [hrem0], Bool.false_eq_true, ↓reduceIte]
        change _ ∈ if (prevH < r0 || maxH2 < minH2) = true then [] else
          (List.range (maxH2 - minH2 + 1)).flatMap fun dh =>
            if (minH2 + dh == 0) = true then
              (enumCols n col1 fuel' (j + 1) (r0 + (minH2 + dh)) r0 [] q rem).map fun (cs, hs) =>
                ([] :: cs, (r0 + (minH2 + dh)) :: hs)
            else
              (fillCol n r0 prevR0 prevCol (minH2 + dh) (n - 1) q).flatMap fun (curCol, q') =>
                (enumCols n col1 fuel' (j + 1) (r0 + (minH2 + dh)) r0 curCol q' (rem - (minH2 + dh))).map fun (cs, hs) =>
                  (curCol :: cs, (r0 + (minH2 + dh)) :: hs)
        rw [if_neg hnot_bad]
        simp only [List.mem_flatMap, List.mem_range]
        refine ⟨h2 - minH2, by dsimp only [maxH2, minH2]; omega, ?_⟩
        have hh2_eq : minH2 + (h2 - minH2) = h2 := by dsimp only [minH2]; omega
        simp only [hh2_eq]
        -- Split runList along curCol.reverse ++ restCols.flatMap List.reverse
        simp only [List.flatMap_cons, runList_append] at hrun
        cases hrun1 : runList q curCol.reverse with
        | none => simp [hrun1] at hrun
        | some q' =>
          simp only [hrun1, Option.bind_some] at hrun
          have hq'len : q'.length = n := by rw [runList_length_pres q curCol.reverse q' hrun1, hqlen]
          have hinv_q' : rem - h2 = invList q' := by
            have hrl := runList_length_eq_invList q curCol.reverse q' hrun1
            simp only [List.length_reverse] at hrl
            omega
          have hrest_trim : (rem - h2 = 0 → restCols = List.replicate (col1.length - (j + 1)) []) ∧
              (0 < rem - h2 → ∀ k (hk : k < restCols.length), col1.length ≤ j + 1 + k → 0 < (restCols[k]'hk).length) ∧
              (0 < rem - h2 → col1.length ≤ j + 1 + restCols.length) := by
            refine ⟨?_, ?_, ?_⟩
            · intro hrem'0
              have hrest_flat_len : (restCols.flatMap List.reverse).length = 0 := by
                have hrl := runList_length_eq_invList q' (restCols.flatMap List.reverse) (List.range n) hrun
                rw [invList_range, zero_add] at hrl; omega
              have hall_nil : ∀ c ∈ restCols, c = [] := by
                intro c hc
                by_contra hne'
                have hpos' : 0 < c.reverse.length := by simp [List.length_pos_iff_ne_nil.mpr hne']
                have hle' : c.reverse.length ≤ (restCols.flatMap List.reverse).length := by
                  have hsub := (List.sublist_flatten_of_mem (List.mem_map_of_mem (f := List.reverse) hc)).length_le
                  simpa [List.flatMap] using hsub
                omega
              have hrest_len : restCols.length = col1.length - (j + 1) := by
                have hge : col1.length ≤ j + 1 + restCols.length := by
                  have := hcols_trim.2.2 hrem_pos; simp at this; omega
                have hle : j + restCols.length < col1.length ∨ restCols.length = 0 := by
                  by_cases h0 : restCols.length = 0
                  · exact Or.inr h0
                  · left
                    by_contra hge'
                    have hpos_last := hcols_trim.2.1 hrem_pos restCols.length (by simp) (by omega)
                    have hnil_last := hall_nil (restCols[restCols.length - 1]'(by omega)) (List.getElem_mem _)
                    have : (curCol :: restCols)[restCols.length]'(by simp) = restCols[restCols.length - 1]'(by omega) := by
                      cases restCols with
                      | nil => simp at h0
                      | cons a b => simp
                    rw [this, hnil_last] at hpos_last
                    simp at hpos_last
                omega
              apply List.ext_getElem
              · simp [hrest_len]
              · intro k h1 h2; simp [hall_nil _ (List.getElem_mem h1)]
            · intro _ k hk hkc
              have := hcols_trim.2.1 hrem_pos (k + 1) (by simp; omega) (by omega)
              simpa using this
            · intro _
              have := hcols_trim.2.2 hrem_pos
              simp at this; omega
          have hrest_prevH : col1.getD (j + 1) 0 + (restCols.headD []).length ≤ H := by
            cases restCols with
            | nil =>
              by_cases hj1 : j + 1 < col1.length
              · have hj0 : j < col1.length := by omega
                have hdec := List.pairwise_iff_getElem.mp hcol1_dec j (j + 1) hj0 hj1 (by omega)
                simp only [H, r0, List.headD_nil, List.length_nil, add_zero,
                  List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj0,
                  List.getElem?_eq_getElem hj1, Option.getD_some]
                omega
              · simp only [H, List.headD_nil, List.length_nil, add_zero,
                  List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt hj1),
                  Option.getD_none]
                omega
            | cons c1 rest' =>
              have := hcols_H_dec 0 (by simp)
              simpa [H, r0, h2] using this
          have hshape_cons : (List.range (curCol :: restCols).length).map
              (fun k => col1.getD (j + k) 0 + ((curCol :: restCols)[k]?.getD []).length) =
              H :: (List.range restCols.length).map
                (fun k => col1.getD (j + 1 + k) 0 + (restCols[k]?.getD []).length) := by
            apply List.ext_getElem
            · simp
            · intro k hk1 hk2
              cases k with
              | zero => simp [H, r0, h2]
              | succ k' => simp [show j + (k' + 1) = j + 1 + k' by omega]
          by_cases hh20 : h2 = 0
          · have hcur_nil : curCol = [] := List.eq_nil_of_length_eq_zero hh20
            subst hcur_nil
            have hj_lt : j < col1.length := by
              by_contra hge
              have := hcols_trim.2.1 hrem_pos 0 (by simp) (by omega)
              simp at this
            simp only [List.reverse_nil, runList, Option.some.injEq] at hrun1
            subst hrun1
            simp only [h2, List.length_nil, beq_self_eq_true, ↓reduceIte, List.mem_map]
            have hih := ih (j + 1) H r0 [] q rem hqlen hrem restCols
              (by omega) hrest_prevH
              (fun k hk => by
                have := hcols_H_dec (k + 1) (by simp; omega)
                simpa [show j + (k + 1) = j + 1 + k by omega, show j + (k + 1) + 1 = j + 1 + k + 1 by omega] using this)
              (fun c hc => hcols_str c (by simp [hc]))
              (fun c hc => hcols_pos c (by simp [hc]))
              (fun h0 t ht hpr => by
                have := hcols_row 0 (by simp; omega) t (by simpa using ht) (by simpa [r0] using hpr)
                simpa using this)
              (fun k hk t ht hpr => by
                have := hcols_row (k + 1) (by simp; omega) t (by simpa using ht)
                  (by simpa [show j + (k + 1) = j + 1 + k by omega, show j + (k + 1) + 1 = j + 1 + k + 1 by omega] using hpr)
                simpa [show j + (k + 1) = j + 1 + k by omega, show j + (k + 1) + 1 = j + 1 + k + 1 by omega] using this)
              (by simpa [h2] using hrest_trim) hrun
            exact ⟨(restCols, _), hih, by rw [hshape_cons]; simp [H, h2]⟩
          · have hh2_pos : 0 < h2 := Nat.pos_of_ne_zero hh20
            simp only [show (h2 == 0) = false by simp [hh20], Bool.false_eq_true, ↓reduceIte,
              List.mem_flatMap, List.mem_map]
            have hfill := mem_fillCol n r0 prevR0 prevCol h2 (n - 1) q q' hqlen curCol rfl
              hcur_str hcur_pos (fun x hx => by have := (hcur_pos x hx).2; omega)
              (fun t ht hpr => hcols_row0 (by simp) t ht hpr) hrun1
            have hih := ih (j + 1) H r0 curCol q' (rem - h2) hq'len hinv_q' restCols
              (by omega) hrest_prevH
              (fun k hk => by
                have := hcols_H_dec (k + 1) (by simp; omega)
                simpa [show j + (k + 1) = j + 1 + k by omega, show j + (k + 1) + 1 = j + 1 + k + 1 by omega] using this)
              (fun c hc => hcols_str c (by simp [hc]))
              (fun c hc => hcols_pos c (by simp [hc]))
              (fun h0 t ht hpr => by
                have := hcols_row 0 (by simp; omega) t (by simpa using ht) (by simpa [r0] using hpr)
                simpa [r0] using this)
              (fun k hk t ht hpr => by
                have := hcols_row (k + 1) (by simp; omega) t (by simpa using ht)
                  (by simpa [show j + (k + 1) = j + 1 + k by omega, show j + (k + 1) + 1 = j + 1 + k + 1 by omega] using hpr)
                simpa [show j + (k + 1) = j + 1 + k by omega, show j + (k + 1) + 1 = j + 1 + k + 1 by omega] using this)
              hrest_trim hrun
            exact ⟨(curCol, q'), hfill, (restCols, _), hih, by rw [hshape_cons]⟩

-- =========================================================================
-- Section 5: Kernel Verification of All Proper (r,c,x,y,z) with Sum <= 11
-- =========================================================================

private def permAInv (r c : ℕ) : List ℕ :=
  (List.range c).map (· + r) ++ List.range r

private def permBInv (x y z : ℕ) : List ℕ :=
  (List.range z).map (· + (x + y)) ++ (List.range y).map (· + x) ++ List.range x

private def rectShape (r c : ℕ) : List ℕ :=
  if r == 0 || c == 0 then [] else List.replicate r c

private def noDupShapes (xs : List (List (List ℕ) × List ℕ)) : Bool :=
  noDupList (xs.map fun p => trimZeros p.2)

private def checkAllA : Bool :=
  (List.range 4).all fun r =>
    (List.range 4).all fun c =>
      let res := enumSkew (r + c) (permAInv r c) []
      res.length == 1 && trimZeros (res.head!.2) == rectShape r c

private def nontrivialBs : List (ℕ × ℕ × ℕ) :=
  [(1, 1, 0), (1, 2, 0), (2, 1, 0), (2, 2, 0),
   (1, 1, 1), (1, 1, 2), (1, 2, 1), (2, 1, 1),
   (1, 2, 2), (2, 1, 2), (2, 2, 1), (2, 2, 2)]

private def checkAllProper : Bool :=
  (List.range 4).all fun r =>
    (List.range 4).all fun c =>
      if (r == 0 || c == 0) && (r != 0 || c != 0) then true
      else
        nontrivialBs.all fun (x, y, z) =>
          if r + c + x + y + z ≤ 11 then
            noDupShapes (enumSkew (x + y + z) (permBInv x y z) (rectShape r c))
          else true

private theorem checkAllA_true : checkAllA = true := by decide +kernel
private theorem checkAllProper_true : checkAllProper = true := by decide +kernel

private theorem unique_A (r c : ℕ) (hr : r ≤ 3) (hc : c ≤ 3) :
    let res := enumSkew (r + c) (permAInv r c) []
    res.length = 1 ∧ trimZeros (res.head!.2) = rectShape r c := by
  have h := checkAllA_true
  simp only [checkAllA, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at h
  exact h r (by omega) c (by omega)

private theorem nodup_proper_B (r c x y z : ℕ) (hr : r ≤ 3) (hc : c ≤ 3)
    (hx : x ≤ 2) (hy : y ≤ 2) (hz : z ≤ 2) (hsum : r + c + x + y + z ≤ 11)
    (hinv : 0 < invList (permBInv x y z)) :
    ((enumSkew (x + y + z) (permBInv x y z) (rectShape r c)).map fun p => trimZeros p.2).Nodup := by
  apply nodup_of_noDupList
  have h := checkAllProper_true
  simp only [checkAllProper, List.all_eq_true, List.mem_range] at h
  -- Reduce (r, c) when r = 0 or c = 0 to (0, 0), and normalize (x, y, z) into nontrivialBs!
  have hnormB : ∃ x' y' z', (x', y', z') ∈ nontrivialBs ∧
      x' + y' + z' = x + y + z ∧ permBInv x' y' z' = permBInv x y z := by
    interval_cases x <;> interval_cases y <;> interval_cases z
    all_goals first
      | (exfalso; revert hinv; decide)
      | exact ⟨1, 1, 0, by decide, by omega, by decide⟩
      | exact ⟨1, 2, 0, by decide, by omega, by decide⟩
      | exact ⟨2, 1, 0, by decide, by omega, by decide⟩
      | exact ⟨2, 2, 0, by decide, by omega, by decide⟩
      | exact ⟨1, 1, 1, by decide, by omega, by decide⟩
      | exact ⟨1, 1, 2, by decide, by omega, by decide⟩
      | exact ⟨1, 2, 1, by decide, by omega, by decide⟩
      | exact ⟨2, 1, 1, by decide, by omega, by decide⟩
      | exact ⟨1, 2, 2, by decide, by omega, by decide⟩
      | exact ⟨2, 1, 2, by decide, by omega, by decide⟩
      | exact ⟨2, 2, 1, by decide, by omega, by decide⟩
      | exact ⟨2, 2, 2, by decide, by omega, by decide⟩
  obtain ⟨x', y', z', hmemB, hsumB, hpermB⟩ := hnormB
  rw [← hsumB, ← hpermB]
  by_cases hrc : r = 0 ∨ c = 0
  · have hrect : rectShape r c = rectShape 0 0 := by
      rcases hrc with rfl | rfl <;> simp [rectShape]
    rw [hrect]
    have h00 := h 0 (by omega) 0 (by omega)
    simp only [beq_self_eq_true, Bool.or_self, bne_self_eq_false, Bool.or_false,
      Bool.and_false, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at h00
    have hb := h00 (x', y', z') hmemB
    dsimp only at hb
    rw [if_pos (by omega)] at hb
    exact hb
  · push Not at hrc
    have hrc' := h r (by omega) c (by omega)
    have hcond : ((r == 0 || c == 0) && (r != 0 || c != 0)) = false := by
      simp [hrc.1, hrc.2]
    rw [if_neg (by simp [hcond]), List.all_eq_true] at hrc'
    have hb := hrc' (x', y', z') hmemB
    dsimp only at hb
    rw [if_pos (by omega)] at hb
    exact hb

-- =========================================================================
-- Section 6: Splitting any EG tableau of blockPerm r c x y z and concluding
-- =========================================================================

private theorem blockPerm_inv_ofFn (r c x y z : ℕ) :
    List.ofFn (fun i : Fin (r + c + x + y + z) => ((blockPerm r c x y z)⁻¹ i).val) =
      permAInv r c ++ (permBInv x y z).map (· + (r + c)) := by
  apply List.ext_getElem
  · simp [permAInv, permBInv]; omega
  · intro j h1 h2
    simp only [List.length_ofFn] at h1
    simp only [List.getElem_ofFn, blockPerm, Equiv.Perm.inv_def, Equiv.coe_fn_symm_mk,
      blockInvVal, permAInv, permBInv, List.map_append, List.map_map]
    simp only [List.getElem_append, List.length_append, List.length_map, List.length_range,
      List.getElem_map, List.getElem_range, Function.comp_apply]
    split_ifs <;> omega

private theorem trimZeros_append_replicate_zero (l : List ℕ) (k : ℕ) :
    trimZeros (l ++ List.replicate k 0) = trimZeros l := by
  unfold trimZeros
  rw [List.reverse_append, List.reverse_replicate]
  congr 1
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, List.dropWhile_cons, ih]

private theorem trimZeros_eq_of_getD {l₁ l₂ : List ℕ}
    (h : ∀ j, l₁.getD j 0 = l₂.getD j 0) : trimZeros l₁ = trimZeros l₂ := by
  suffices aux : ∀ (a b : List ℕ), (∀ j, a.getD j 0 = b.getD j 0) → a.length ≤ b.length →
      trimZeros a = trimZeros b by
    by_cases hle : l₁.length ≤ l₂.length
    · exact aux l₁ l₂ h hle
    · exact (aux l₂ l₁ (fun j => (h j).symm) (by omega)).symm
  intro a b hab hle
  have hb : b = a ++ List.replicate (b.length - a.length) 0 := by
    apply List.ext_getElem
    · simp; omega
    · intro j h1 h2
      by_cases hja : j < a.length
      · have := hab j
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hja,
          List.getElem?_eq_getElem h1, Option.getD_some] at this
        simp [List.getElem_append_left hja, this]
      · have := hab j
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt hja),
          List.getElem?_eq_getElem h1, Option.getD_none, Option.getD_some] at this
        simp [List.getElem_append_right (Nat.le_of_not_gt hja), this.symm]
  rw [hb, trimZeros_append_replicate_zero]

private theorem trimZeros_idemp (l : List ℕ) (h : l.Pairwise (· ≥ ·))
    (hpos : ∀ x ∈ l, 0 < x) : trimZeros l = l := by
  unfold trimZeros
  cases hr : l.reverse with
  | nil => simp [List.reverse_eq_nil_iff.mp hr]
  | cons a t =>
    have ha : a ∈ l := List.mem_reverse.mp (by rw [hr]; simp)
    have ha0 : 0 < a := hpos a ha
    rw [List.dropWhile_cons, if_neg (by simp; omega), ← hr, List.reverse_reverse]

private theorem colLen_zero_of_ge_card (D : YoungDiagram) (j : ℕ) (hj : D.card ≤ j) :
    D.colLen j = 0 := by
  by_contra h0
  have hmem : (0, j) ∈ D := YoungDiagram.mem_iff_lt_colLen.mpr (Nat.pos_of_ne_zero h0)
  have hsub : (Finset.range (j + 1)).image (fun k => (0, k)) ⊆ D.cells := by
    intro c hc
    simp only [Finset.mem_image, Finset.mem_range] at hc
    obtain ⟨k, hk, rfl⟩ := hc
    exact D.isLowerSet (Prod.mk_le_mk.mpr ⟨le_rfl, by omega⟩) hmem
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (fun a b h => by injection h), Finset.card_range] at hc
  change j + 1 ≤ D.card at hc
  omega

private theorem split_tableau {r c x y z : ℕ} (hr : r ≤ 3) (hc : c ≤ 3)
    (hx : x ≤ 2) (hy : y ≤ 2) (hz : z ≤ 2) (hsum : r + c + x + y + z ≤ 11)
    {D : YoungDiagram} (T : SemistandardYoungTableau D)
    (hT : IsEdelmanGreene (blockPerm r c x y z) T) :
    let p := r + c
    let q := x + y + z
    let resA := enumSkew p (permAInv r c) []
    let cols1 := resA.head!.1
    let shape1 := rectShape r c
    (∀ j, ((List.range (D.colLen j)).map (fun i => T i j)).filter (· < p) = cols1.getD j []) ∧
    ∃ cols2 : List (List ℕ),
      (∀ j, (List.range (D.colLen j)).map (fun i => T i j) = cols1.getD j [] ++ (cols2.getD j []).map (· + p)) ∧
      ((invList (permBInv x y z) = 0 ∧ ∀ j, cols2.getD j [] = []) ∨
       (0 < invList (permBInv x y z) ∧
         (cols2, (List.range cols2.length).map fun j => shape1.getD j 0 + (cols2[j]?.getD []).length) ∈
           enumSkew q (permBInv x y z) shape1 ∧
         trimZeros ((List.range cols2.length).map fun j => shape1.getD j 0 + (cols2[j]?.getD []).length) =
           trimZeros ((List.range D.card).map D.colLen))) := by
  intro p q resA cols1 shape1
  obtain ⟨hlen, hmem, hprod⟩ := hT
  have hrun_full := runList_of_eg (blockPerm r c x y z) (columnWord T) hlen hmem hprod
  rw [blockPerm_inv_ofFn] at hrun_full
  have hsum_eq : r + c + x + y + z = p + q := by omega
  rw [hsum_eq] at hrun_full
  have ⟨hnep, hrunL, hrunR⟩ := runList_split p q (permAInv r c) (permBInv x y z) (columnWord T)
    (by simp [permAInv, p]; omega) (by simp [permBInv, q]; omega)
    (fun a ha => by
      simp only [permAInv, List.mem_append, List.mem_map, List.mem_range] at ha
      rcases ha with ⟨u, hu, rfl⟩ | hu <;> omega)
    hrun_full
  -- Define per-column slices rawCol, c1, c2
  let rawCol (j : ℕ) : List ℕ := (List.range (D.colLen j)).map fun i => T i j
  let c1 (j : ℕ) : List ℕ := (rawCol j).filter (· < p)
  let c2 (j : ℕ) : List ℕ := ((rawCol j).filter (· > p)).map (· - p)
  have hmem_cell : ∀ i j, (i, j) ∈ D → 0 < T i j ∧ T i j < p + q ∧ T i j ≠ p := by
    intro i j hij
    have hi : i < D.colLen j := YoungDiagram.mem_iff_lt_colLen.mp hij
    have hj : j < D.card := by
      by_contra hge
      have := colLen_zero_of_ge_card D j (Nat.le_of_not_gt hge)
      omega
    have hcw : T i j ∈ columnWord T := by
      unfold columnWord
      rw [List.mem_flatMap]
      refine ⟨j, List.mem_range.mpr hj, ?_⟩
      rw [List.mem_map]
      exact ⟨i, List.mem_reverse.mpr (List.mem_range.mpr hi), rfl⟩
    have hm := hmem (T i j) hcw
    exact ⟨hm.1, by omega, hnep (T i j) hcw⟩
  have hraw_str (j : ℕ) : (rawCol j).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro i₁ i₂ h1 h2 hlt
    simp only [rawCol, List.length_map, List.length_range] at h1 h2
    simp only [rawCol, List.getElem_map, List.getElem_range]
    exact T.col_strict' hlt (YoungDiagram.mem_iff_lt_colLen.mpr h2)
  have hraw_split (j : ℕ) : rawCol j = c1 j ++ (c2 j).map (· + p) ∧
      (∀ i < (c1 j).length, T i j < p) ∧
      (∀ i, (c1 j).length ≤ i → i < D.colLen j → p < T i j) := by
    -- Because rawCol j is strictly increasing and avoids p, all entries < p precede all entries > p!
    have hno_p : ∀ x ∈ rawCol j, x ≠ p := by
      intro x hx
      simp only [rawCol, List.mem_map, List.mem_range] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      exact (hmem_cell i j (YoungDiagram.mem_iff_lt_colLen.mpr hi)).2.2
    have hpref : ∀ i₁ i₂, i₁ < i₂ → i₂ < D.colLen j → T i₂ j < p → T i₁ j < p := by
      intro i₁ i₂ hlt h2 hltp
      have hcs : T i₁ j < T i₂ j := T.col_strict' hlt (YoungDiagram.mem_iff_lt_colLen.mpr h2)
      omega
    have hc1_eq : c1 j = (List.range (c1 j).length).map fun i => T i j := by
      -- Count of entries < p equals prefix length!
      have hiff : ∀ i < D.colLen j, T i j < p ↔ i < (c1 j).length := by
        intro i hi
        have hcard : (c1 j).length = ((Finset.range (D.colLen j)).filter fun t => T t j < p).card := by
          simp only [c1, rawCol, List.filter_map, List.length_map]
          rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
          congr 1; ext t; simp
        rw [hcard]
        constructor
        · intro hltp
          have hsub : Finset.range (i + 1) ⊆ (Finset.range (D.colLen j)).filter fun t => T t j < p := by
            intro t ht
            simp only [Finset.mem_range] at ht
            simp only [Finset.mem_filter, Finset.mem_range]
            refine ⟨by omega, ?_⟩
            rcases eq_or_lt_of_le (Nat.le_of_lt_succ ht) with rfl | hlt'
            · exact hltp
            · exact hpref t i hlt' hi hltp
          have := Finset.card_le_card hsub
          rw [Finset.card_range] at this; omega
        · intro hilt
          by_contra hge
          have hsub : (Finset.range (D.colLen j)).filter (fun t => T t j < p) ⊆ Finset.range i := by
            intro t ht
            simp only [Finset.mem_filter, Finset.mem_range] at ht
            simp only [Finset.mem_range]
            by_contra hti
            rcases eq_or_lt_of_le (Nat.le_of_not_gt hti) with rfl | hlt'
            · exact hge ht.2
            · exact hge (hpref i t hlt' ht.1 ht.2)
          have := Finset.card_le_card hsub
          rw [Finset.card_range] at this; omega
      have hlen_le : (c1 j).length ≤ D.colLen j := by
        have := List.length_filter_le (· < p) (rawCol j); simpa [rawCol] using this
      have hfilt : (List.range (D.colLen j)).filter (fun i => decide (T i j < p)) = List.range (c1 j).length := by
        have h1 : List.range (D.colLen j) = List.range (c1 j).length ++
            (List.range (D.colLen j - (c1 j).length)).map (· + (c1 j).length) := by
          rw [← range_add, Nat.add_sub_of_le hlen_le]
        rw [h1, List.filter_append]
        have hf1 : (List.range (c1 j).length).filter (fun i => decide (T i j < p)) = List.range (c1 j).length := by
          rw [List.filter_eq_self]; intro i hi
          simp only [List.mem_range] at hi
          simp [(hiff i (by omega)).mpr hi]
        have hf2 : ((List.range (D.colLen j - (c1 j).length)).map (· + (c1 j).length)).filter
            (fun i => decide (T i j < p)) = [] := by
          rw [List.filter_eq_nil_iff]; intro i hi
          simp only [List.mem_map, List.mem_range] at hi
          obtain ⟨t, ht, rfl⟩ := hi
          simp only [decide_eq_true_eq]
          intro hltp
          have := (hiff (t + (c1 j).length) (by omega)).mp hltp
          omega
        rw [hf1, hf2, List.append_nil]
      have hc1_map : c1 j = ((List.range (D.colLen j)).filter (fun i => decide (T i j < p))).map (fun i => T i j) := by
        simp only [c1, rawCol, List.filter_map]; rfl
      rw [hc1_map, hfilt]
      simp
    have hiff_all : ∀ i < D.colLen j, T i j < p ↔ i < (c1 j).length := by
      intro i hi
      constructor
      · intro hltp
        by_contra hge
        have hmem1 : T i j ∈ c1 j := by
          simp only [c1, rawCol, List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq]
          exact ⟨⟨i, hi, rfl⟩, hltp⟩
        rw [hc1_eq, List.mem_map] at hmem1
        obtain ⟨t, ht, heq⟩ := hmem1
        simp only [List.mem_range] at ht
        have hcs : T t j < T i j := T.col_strict' (show t < i by omega) (YoungDiagram.mem_iff_lt_colLen.mpr hi)
        omega
      · intro hilt
        have hmem1 : T i j ∈ c1 j := by rw [hc1_eq, List.mem_map]; exact ⟨i, List.mem_range.mpr hilt, rfl⟩
        simp only [c1, List.mem_filter, decide_eq_true_eq] at hmem1
        exact hmem1.2
    have hlen_le : (c1 j).length ≤ D.colLen j := by
      have := List.length_filter_le (· < p) (rawCol j); simpa [rawCol] using this
    have hc2_eq : (c2 j).map (· + p) =
        ((List.range (D.colLen j - (c1 j).length)).map (· + (c1 j).length)).map fun i => T i j := by
      have h1 : List.range (D.colLen j) = List.range (c1 j).length ++
          (List.range (D.colLen j - (c1 j).length)).map (· + (c1 j).length) := by
        rw [← range_add, Nat.add_sub_of_le hlen_le]
      have hfilt2 : (List.range (D.colLen j)).filter (fun i => decide (T i j > p)) =
          (List.range (D.colLen j - (c1 j).length)).map (· + (c1 j).length) := by
        rw [h1, List.filter_append]
        have hf1 : (List.range (c1 j).length).filter (fun i => decide (T i j > p)) = [] := by
          rw [List.filter_eq_nil_iff]; intro i hi
          simp only [List.mem_range] at hi
          have := (hiff_all i (by omega)).mpr hi; simp; omega
        have hf2 : ((List.range (D.colLen j - (c1 j).length)).map (· + (c1 j).length)).filter
            (fun i => decide (T i j > p)) =
            (List.range (D.colLen j - (c1 j).length)).map (· + (c1 j).length) := by
          rw [List.filter_eq_self]; intro i hi
          simp only [List.mem_map, List.mem_range] at hi
          obtain ⟨t, ht, rfl⟩ := hi
          have hnp := (hmem_cell (t + (c1 j).length) j (YoungDiagram.mem_iff_lt_colLen.mpr (by omega))).2.2
          have hnlt : ¬ T (t + (c1 j).length) j < p := by
            intro h'; have := (hiff_all _ (by omega)).mp h'; omega
          simp; omega
        rw [hf1, hf2, List.nil_append]
      simp only [c2, rawCol, List.filter_map, List.map_map, Function.comp_def, hfilt2]
      apply List.map_congr_left
      intro t ht
      simp only [List.mem_range] at ht
      have hnp := (hmem_cell (t + (c1 j).length) j (YoungDiagram.mem_iff_lt_colLen.mpr (by omega))).2.2
      have hnlt : ¬ T (t + (c1 j).length) j < p := by
        intro h'; have := (hiff_all _ (by omega)).mp h'; omega
      omega
    refine ⟨?_, fun i hi => (hiff_all i (by omega)).mpr hi, fun i hge hi => ?_⟩
    · rw [hc1_eq, hc2_eq, ← List.map_append]
      unfold rawCol
      congr 1
      rw [← range_add, Nat.add_sub_of_le hlen_le]
    · have hnp := (hmem_cell i j (YoungDiagram.mem_iff_lt_colLen.mpr hi)).2.2
      have hnlt : ¬ T i j < p := fun h' => by have := (hiff_all i hi).mp h'; omega
      omega
  -- Monotonicity of (c1 j).length
  have hc1_dec : ∀ j₁ j₂, j₁ ≤ j₂ → (c1 j₂).length ≤ (c1 j₁).length := by
    intro j₁ j₂ hle
    rcases eq_or_lt_of_le hle with rfl | hlt_j
    · exact le_rfl
    by_contra hgt
    have hi : (c1 j₁).length < (c1 j₂).length := by omega
    have h2 : (c1 j₁).length < D.colLen j₂ := by
      have hfl : (c1 j₂).length ≤ D.colLen j₂ := by
        simpa [c1, rawCol] using List.length_filter_le (fun x => decide (x < p)) (rawCol j₂)
      omega
    have hltp : T (c1 j₁).length j₂ < p := (hraw_split j₂).2.1 _ hi
    have h1 : (c1 j₁).length < D.colLen j₁ := by
      have := D.colLen_anti j₁ j₂ hle; omega
    have hgtp : p < T (c1 j₁).length j₁ := (hraw_split j₁).2.2 _ le_rfl h1
    have hrw : T (c1 j₁).length j₁ ≤ T (c1 j₁).length j₂ :=
      T.row_weak' hlt_j (YoungDiagram.mem_iff_lt_colLen.mpr h2)
    omega
  -- Step 6A: Show trimmed c1 is in enumSkew p (permAInv r c) [], hence equals (cols1, shape1)!
  let L1 := ((List.range D.card).filter fun j => 0 < (c1 j).length).length
  have hc1_pos_iff : ∀ j, 0 < (c1 j).length ↔ j < L1 := by
    intro j
    have hcard : L1 = ((Finset.range D.card).filter fun k => 0 < (c1 k).length).card := by
      simp only [L1]
      rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
      congr 1; ext k; simp
    rw [hcard]
    constructor
    · intro hpos
      have hjd : j < D.card := by
        by_contra hge
        have hz := colLen_zero_of_ge_card D j (Nat.le_of_not_gt hge)
        simp [c1, rawCol, hz] at hpos
      have hsub : Finset.range (j + 1) ⊆ (Finset.range D.card).filter fun k => 0 < (c1 k).length := by
        intro k hk
        simp only [Finset.mem_range] at hk
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, lt_of_lt_of_le hpos (hc1_dec k j (by omega))⟩
      have := Finset.card_le_card hsub; rw [Finset.card_range] at this; omega
    · intro hjL
      by_contra h0
      have hsub : (Finset.range D.card).filter (fun k => 0 < (c1 k).length) ⊆ Finset.range j := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
        by_contra hge
        have := hc1_dec j k (Nat.le_of_not_gt hge)
        omega
      have := Finset.card_le_card hsub; rw [Finset.card_range] at this; omega
  have hL1_le : L1 ≤ D.card := by
    have := List.length_filter_le (fun j => decide (0 < (c1 j).length)) (List.range D.card)
    simpa [L1] using this
  let c1List : List (List ℕ) := (List.range L1).map c1
  have hword1 : c1List.flatMap List.reverse = (columnWord T).filter (· < p) := by
    unfold columnWord
    rw [List.filter_flatMap]
    have hsplit : List.range D.card = List.range L1 ++ (List.range (D.card - L1)).map (· + L1) := by
      rw [← range_add, Nat.add_sub_of_le hL1_le]
    rw [hsplit, List.flatMap_append]
    have htail : (((List.range (D.card - L1)).map (· + L1)).flatMap fun j =>
        ((List.range (D.colLen j)).reverse.map fun i => T i j).filter (· < p)) = [] := by
      rw [List.flatMap_eq_nil_iff]
      intro j hj
      simp only [List.mem_map, List.mem_range] at hj
      obtain ⟨t, _, rfl⟩ := hj
      have hlen0 : (c1 (t + L1)).length = 0 := by
        by_contra hne
        have := (hc1_pos_iff (t + L1)).mp (Nat.pos_of_ne_zero hne)
        omega
      have hnil : c1 (t + L1) = [] := List.eq_nil_of_length_eq_zero hlen0
      have hrev : (((List.range (D.colLen (t + L1))).reverse.map fun i => T i (t + L1)).filter (· < p)) =
          (c1 (t + L1)).reverse := by
        simp [c1, rawCol, List.map_reverse, List.filter_reverse]
      rw [hrev, hnil]; rfl
    rw [htail, List.append_nil]
    simp only [c1List, List.flatMap_map, Function.comp_def]
    congr 1; ext j
    simp [c1, rawCol, List.map_reverse, List.filter_reverse]
  rw [← hword1] at hrunL
  have hmemA : (c1List, (List.range c1List.length).map fun k => 0 + (c1List[k]?.getD []).length) ∈
      enumSkew p (permAInv r c) [] := by
    unfold enumSkew
    have hmem_raw := mem_enumCols p [] (by simp)
      (invList (permAInv r c) + 0 + 1) 0 (invList (permAInv r c) + p + 10)
      (invList (permAInv r c) + p + 10) [] (permAInv r c) (invList (permAInv r c))
      (by simp [permAInv, p]; omega) rfl c1List (by simp)
      (by
        cases hL1 : L1 with
        | zero => simp [c1List, hL1]
        | succ m =>
          have hrl := runList_length_eq_invList (permAInv r c) (c1List.flatMap List.reverse) (List.range p) hrunL
          rw [invList_range, zero_add] at hrl
          have hle : (c1 0).length ≤ (c1List.flatMap List.reverse).length := by
            simp [c1List, hL1, List.range_succ_eq_map]
          simp only [List.getD_nil, zero_add, c1List, hL1, List.range_succ_eq_map, List.map_cons,
            List.headD_cons]
          omega)
      (fun k hk => by
        simp only [c1List, List.length_map, List.length_range] at hk
        simp only [List.getD_nil, zero_add, c1List, List.getElem_map, List.getElem_range]
        exact hc1_dec k (k + 1) (by omega))
      (fun c' hc' => by
        simp only [c1List, List.mem_map, List.mem_range] at hc'
        obtain ⟨j, _, rfl⟩ := hc'
        exact (hraw_str j).filter _)
      (fun c' hc' a ha => by
        simp only [c1List, List.mem_map, List.mem_range] at hc'
        obtain ⟨j, _, rfl⟩ := hc'
        simp only [c1, rawCol, List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq] at ha
        obtain ⟨⟨i, hi, rfl⟩, hltp⟩ := ha
        exact ⟨(hmem_cell i j (YoungDiagram.mem_iff_lt_colLen.mpr hi)).1, hltp⟩)
      (fun h0 t ht hpr => by
        simp only [c1List, List.length_map, List.length_range] at h0
        simp only [c1List, List.getElem_map, List.getElem_range] at ht
        simp only [List.getD_nil, zero_add] at hpr
        have hrl := runList_length_eq_invList (permAInv r c) (c1List.flatMap List.reverse) (List.range p) hrunL
        rw [invList_range, zero_add] at hrl
        have hle : (c1 0).length ≤ invList (permAInv r c) := by
          cases hL1 : L1 with
          | zero => omega
          | succ m =>
            have : (c1 0).length ≤ (c1List.flatMap List.reverse).length := by
              simp [c1List, hL1, List.range_succ_eq_map]
            omega
        omega)
      (fun k hk t ht _ => by
        simp only [c1List, List.length_map, List.length_range] at hk
        simp only [List.getD_nil, zero_add, Nat.sub_zero, c1List, List.getElem_map, List.getElem_range] at ht ⊢
        have hle_c1 : (c1 (k + 1)).length ≤ (c1 k).length := hc1_dec k (k + 1) (by omega)
        have ht1 : t < (c1 k).length := by omega
        have ht2 : t < D.colLen (k + 1) := by
          have hfl : (c1 (k + 1)).length ≤ D.colLen (k + 1) := by
            simpa [c1, rawCol] using List.length_filter_le (fun x => decide (x < p)) (rawCol (k + 1))
          omega
        have ht1_col : t < D.colLen k := lt_of_lt_of_le ht2 (D.colLen_anti k (k + 1) (by omega))
        have heq1 : (c1 k).getD t 0 = T t k := by
          have hsp := (hraw_split k).1
          have hget := congrArg (fun l : List ℕ => l.getD t 0) hsp
          simp only [rawCol, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ht1_col,
            Option.map_some, Option.getD_some, List.getElem?_append_left ht1] at hget
          exact hget.symm
        have heq2 : (c1 (k + 1))[t]'ht = T t (k + 1) := by
          have hsp := (hraw_split (k + 1)).1
          have hget := congrArg (fun l : List ℕ => l.getD t 0) hsp
          simp only [rawCol, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ht2,
            Option.map_some, Option.getD_some, List.getElem?_append_left ht, List.getElem?_eq_getElem ht] at hget
          exact hget.symm
        rw [heq1, heq2]
        exact T.row_weak' (show k < k + 1 by omega) (YoungDiagram.mem_iff_lt_colLen.mpr ht2))
      ⟨fun hinv0 => by
        have hrl := runList_length_eq_invList (permAInv r c) (c1List.flatMap List.reverse) (List.range p) hrunL
        rw [invList_range, zero_add, hinv0] at hrl
        have hL0 : L1 = 0 := by
          by_contra hne
          have hpos0 := (hc1_pos_iff 0).mpr (Nat.pos_of_ne_zero hne)
          have hle : (c1 0).length ≤ (c1List.flatMap List.reverse).length := by
            cases hL1 : L1 with
            | zero => omega
            | succ m => simp [c1List, hL1, List.range_succ_eq_map]
          omega
        simp [c1List, hL0],
       fun _ k hk _ => by
        simp only [c1List, List.length_map, List.length_range] at hk
        simp only [c1List, List.getElem_map, List.getElem_range]
        exact (hc1_pos_iff k).mpr hk,
       fun _ => by simp⟩
      hrunL
    simpa [List.length_nil] using hmem_raw
  -- Extract uniqueness of c1List and its shape from unique_A!
  have ⟨hresLen, hresShape⟩ := unique_A r c hr hc
  change resA.length = 1 at hresLen
  change trimZeros resA.head!.2 = shape1 at hresShape
  have hresEq : resA = [resA.head!] := by
    cases h : resA with
    | nil => rw [h] at hresLen; simp at hresLen
    | cons a t =>
      cases t with
      | nil => simp
      | cons b t' => rw [h] at hresLen; simp at hresLen
  have hpair_eq : (c1List, (List.range c1List.length).map fun k => 0 + (c1List[k]?.getD []).length) = resA.head! := by
    have hm : (c1List, (List.range c1List.length).map fun k => 0 + (c1List[k]?.getD []).length) ∈ [resA.head!] := by
      rwa [← hresEq]
    simpa using hm
  have hc1List_eq : c1List = cols1 := congrArg Prod.fst hpair_eq
  have hshape1_eq : (List.range L1).map (fun k => (c1 k).length) = shape1 := by
    have htr : trimZeros ((List.range c1List.length).map fun k => 0 + (c1List[k]?.getD []).length) = shape1 := by
      have hpair_snd := congrArg Prod.snd hpair_eq
      dsimp only at hpair_snd
      rw [hpair_snd]
      exact hresShape
    have hsimp : ((List.range c1List.length).map fun k => 0 + (c1List[k]?.getD []).length) =
        (List.range L1).map fun k => (c1 k).length := by
      apply List.ext_getElem
      · simp [c1List]
      · intro k h1 h2
        simp only [c1List, List.length_map, List.length_range] at h1
        simp [c1List, List.getElem?_range h1]
    rw [hsimp] at htr
    rw [← htr]
    symm
    apply trimZeros_idemp
    · rw [List.pairwise_iff_getElem]
      intro a b ha hb hlt
      simp only [List.length_map, List.length_range] at ha hb
      simp only [List.getElem_map, List.getElem_range]
      exact hc1_dec a b (by omega)
    · intro x hx
      simp only [List.mem_map, List.mem_range] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      exact (hc1_pos_iff j).mpr hj
  have hc1_getD : ∀ j, c1 j = cols1.getD j [] := by
    intro j
    rw [← hc1List_eq]
    by_cases hj : j < L1
    · simp [c1List, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show j < (List.range L1).length by simpa using hj)]
    · have h0 : (c1 j).length = 0 := by
        by_contra hne; exact hj ((hc1_pos_iff j).mp (Nat.pos_of_ne_zero hne))
      rw [List.eq_nil_of_length_eq_zero h0]
      simp [c1List, List.getD_eq_getElem?_getD, List.getElem?_eq_none (show c1List.length ≤ j by simp [c1List]; omega)]
  have hc1_len_eq : ∀ j, (c1 j).length = shape1.getD j 0 := by
    intro j
    rw [← hshape1_eq]
    by_cases hj : j < L1
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show j < (List.range L1).length by simpa using hj)]
    · have h0 : (c1 j).length = 0 := by
        by_contra hne; exact hj ((hc1_pos_iff j).mp (Nat.pos_of_ne_zero hne))
      rw [h0]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show ((List.range L1).map _).length ≤ j by simp; omega)]
  -- Step 6B: Now characterize c2!
  have hD_col_eq : ∀ j, D.colLen j = shape1.getD j 0 + (c2 j).length := by
    intro j
    have := congrArg List.length (hraw_split j).1
    simp only [rawCol, List.length_map, List.length_range, List.length_append] at this
    rw [this, hc1_len_eq j]
  refine ⟨hc1_getD, ?_⟩
  by_cases hinvB0 : invList (permBInv x y z) = 0
  · refine ⟨[], fun j => ?_, Or.inl ⟨hinvB0, fun j => by simp⟩⟩
    have hrl := runList_length_eq_invList (permBInv x y z) (((columnWord T).filter (· > p)).map (· - p)) (List.range q) hrunR
    rw [invList_range, zero_add, hinvB0, List.length_map] at hrl
    have hfilt_nil : (columnWord T).filter (· > p) = [] :=
      List.eq_nil_of_length_eq_zero (by omega)
    have hc2_nil : c2 j = [] := by
      by_cases hj : j < D.card
      · by_contra hne
        obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil (c2 j) hne
        simp only [c2, rawCol, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq] at ha
        obtain ⟨u, ⟨⟨i, hi, rfl⟩, hgt⟩, _⟩ := ha
        have hmem_cw : T i j ∈ (columnWord T).filter (· > p) := by
          simp only [List.mem_filter, decide_eq_true_eq, columnWord, List.mem_flatMap, List.mem_range,
            List.mem_map, List.mem_reverse]
          exact ⟨⟨j, hj, i, hi, rfl⟩, hgt⟩
        rw [hfilt_nil] at hmem_cw
        simp at hmem_cw
      · have hz := colLen_zero_of_ge_card D j (Nat.le_of_not_gt hj)
        simp [c2, rawCol, hz]
    simpa [rawCol, hc1_getD j, hc2_nil] using (hraw_split j).1
  · have hinvB_pos : 0 < invList (permBInv x y z) := Nat.pos_of_ne_zero hinvB0
    -- Take L2 = D.rowLen 0 (number of nonempty columns of D, i.e., j with D.colLen j > 0!)
    let L2 := D.rowLen 0
    have hD_pos_iff : ∀ j, 0 < D.colLen j ↔ j < L2 := by
      intro j
      rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen]
    have hL2_le_card : L2 ≤ D.card := by
      by_contra hgt
      have hz := colLen_zero_of_ge_card D D.card le_rfl
      have hpos := (hD_pos_iff D.card).mpr (by omega)
      omega
    have hshape1_le_L2 : shape1.length ≤ L2 := by
      rw [← hshape1_eq, List.length_map, List.length_range]
      by_cases h0 : L1 = 0
      · omega
      · have hpos1 := (hc1_pos_iff (L1 - 1)).mpr (by omega)
        have hposD : 0 < D.colLen (L1 - 1) := by
          have := hD_col_eq (L1 - 1); rw [← hc1_len_eq] at this; omega
        have := (hD_pos_iff (L1 - 1)).mp hposD
        omega
    let c2List : List (List ℕ) := (List.range L2).map c2
    have hword2 : c2List.flatMap List.reverse = ((columnWord T).filter (· > p)).map (· - p) := by
      unfold columnWord
      rw [List.filter_flatMap, List.map_flatMap]
      have hsplit : List.range D.card = List.range L2 ++ (List.range (D.card - L2)).map (· + L2) := by
        rw [← range_add, Nat.add_sub_of_le hL2_le_card]
      rw [hsplit, List.flatMap_append]
      have htail : (((List.range (D.card - L2)).map (· + L2)).flatMap fun j =>
          (((List.range (D.colLen j)).reverse.map fun i => T i j).filter (· > p)).map (· - p)) = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro j hj
        simp only [List.mem_map, List.mem_range] at hj
        obtain ⟨t, _, rfl⟩ := hj
        have h0 : D.colLen (t + L2) = 0 := by
          by_contra hne; have := (hD_pos_iff (t + L2)).mp (Nat.pos_of_ne_zero hne); omega
        simp [h0]
      rw [htail, List.append_nil]
      simp only [c2List, List.flatMap_map, Function.comp_def]
      congr 1; ext j
      simp [c2, rawCol, List.map_reverse, List.filter_reverse]
    rw [← hword2] at hrunR
    have hshape1_dec : shape1.Pairwise (· ≥ ·) := by
      unfold shape1 rectShape
      split_ifs
      · simp
      · exact List.pairwise_replicate.mpr (Or.inr le_rfl)
    have hmemB : (c2List, (List.range c2List.length).map fun k => shape1.getD k 0 + (c2List[k]?.getD []).length) ∈
        enumSkew q (permBInv x y z) shape1 := by
      unfold enumSkew
      have hmem_raw := mem_enumCols q shape1 hshape1_dec
        (invList (permBInv x y z) + shape1.length + 1) 0 (invList (permBInv x y z) + q + 10)
        (invList (permBInv x y z) + q + 10) [] (permBInv x y z) (invList (permBInv x y z))
        (by simp [permBInv, q]; omega) rfl c2List (by omega)
        (by
          have h1 : shape1.getD 0 0 ≤ 3 := by
            unfold shape1 rectShape; split_ifs
            · simp
            · simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]
              split_ifs <;> simp <;> omega
          have h2 : (c2List.headD []).length ≤ invList (permBInv x y z) := by
            have hrl := runList_length_eq_invList (permBInv x y z) (c2List.flatMap List.reverse) (List.range q) hrunR
            rw [invList_range, zero_add] at hrl
            cases hL2 : L2 with
            | zero => simp [c2List, hL2]
            | succ m =>
              have hle : (c2 0).length ≤ (c2List.flatMap List.reverse).length := by
                simp [c2List, hL2, List.range_succ_eq_map]
              simp only [c2List, hL2, List.range_succ_eq_map, List.map_cons, List.headD_cons]
              omega
          omega)
        (fun k hk => by
          simp only [c2List, List.length_map, List.length_range] at hk
          simp only [zero_add, c2List, List.getElem_map, List.getElem_range]
          rw [← hD_col_eq (k + 1), ← hD_col_eq k]
          exact D.colLen_anti k (k + 1) (by omega))
        (fun c' hc' => by
          simp only [c2List, List.mem_map, List.mem_range] at hc'
          obtain ⟨j, _, rfl⟩ := hc'
          have hstr_f := (hraw_str j).filter (· > p)
          rw [List.pairwise_map]
          refine hstr_f.imp_of_mem ?_
          intro a b ha hb hab
          simp only [List.mem_filter, decide_eq_true_eq] at ha hb
          omega)
        (fun c' hc' a ha => by
          simp only [c2List, List.mem_map, List.mem_range] at hc'
          obtain ⟨j, _, rfl⟩ := hc'
          simp only [c2, rawCol, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq] at ha
          obtain ⟨u, ⟨⟨i, hi, rfl⟩, hgt⟩, rfl⟩ := ha
          have hm := hmem_cell i j (YoungDiagram.mem_iff_lt_colLen.mpr hi)
          omega)
        (fun h0 t ht hpr => by
          simp only [c2List, List.length_map, List.length_range] at h0
          simp only [c2List, List.getElem_map, List.getElem_range] at ht
          have h1 : shape1.getD 0 0 ≤ 3 := by
            unfold shape1 rectShape; split_ifs
            · simp
            · simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]
              split_ifs <;> simp <;> omega
          have h2 : (c2 0).length ≤ invList (permBInv x y z) := by
            have hrl := runList_length_eq_invList (permBInv x y z) (c2List.flatMap List.reverse) (List.range q) hrunR
            rw [invList_range, zero_add] at hrl
            cases hL2 : L2 with
            | zero => omega
            | succ m =>
              have hle : (c2 0).length ≤ (c2List.flatMap List.reverse).length := by
                simp [c2List, hL2, List.range_succ_eq_map]
              omega
          omega)
        (fun k hk t ht hpr => by
          simp only [c2List, List.length_map, List.length_range] at hk
          simp only [zero_add, c2List, List.getElem_map, List.getElem_range] at ht hpr ⊢
          let r0k := shape1.getD k 0
          let r0k1 := shape1.getD (k + 1) 0
          have hc1k : (c1 k).length = r0k := hc1_len_eq k
          have hc1k1 : (c1 (k + 1)).length = r0k1 := hc1_len_eq (k + 1)
          have hrow_idx : r0k1 + t < D.colLen (k + 1) := by
            rw [hD_col_eq (k + 1)]; omega
          have hrow_idx_k : r0k1 + t < D.colLen k :=
            lt_of_lt_of_le hrow_idx (D.colLen_anti k (k + 1) (by omega))
          have ht_k : r0k1 + t - r0k < (c2 k).length := by
            have := hD_col_eq k; omega
          have heq_k1 : (c2 (k + 1))[t]'ht + p = T (r0k1 + t) (k + 1) := by
            have hsp := (hraw_split (k + 1)).1
            have hget := congrArg (fun l : List ℕ => l.getD (r0k1 + t) 0) hsp
            simp only [rawCol, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hrow_idx,
              Option.map_some, Option.getD_some, List.getElem?_append_right (show (c1 (k + 1)).length ≤ r0k1 + t by omega),
              hc1k1, show r0k1 + t - r0k1 = t by omega, List.getElem?_eq_getElem ht] at hget
            exact hget.symm
          have heq_k : (c2 k).getD (r0k1 + t - r0k) 0 + p = T (r0k1 + t) k := by
            have hsp := (hraw_split k).1
            have hget := congrArg (fun l : List ℕ => l.getD (r0k1 + t) 0) hsp
            simp only [rawCol, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hrow_idx_k,
              Option.map_some, Option.getD_some, List.getElem?_append_right (show (c1 k).length ≤ r0k1 + t by omega),
              hc1k, List.getElem?_eq_getElem ht_k] at hget
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht_k, Option.getD_some]
            exact hget.symm
          have hrw : T (r0k1 + t) k ≤ T (r0k1 + t) (k + 1) :=
            T.row_weak' (show k < k + 1 by omega) (YoungDiagram.mem_iff_lt_colLen.mpr hrow_idx)
          change (c2 k).getD (r0k1 + t - r0k) 0 ≤ (c2 (k + 1))[t]'ht
          omega)
        ⟨fun h0 => False.elim (hinvB0 h0),
         fun _ k hk hkc => by
          simp only [c2List, List.length_map, List.length_range] at hk
          simp only [zero_add, c2List, List.getElem_map, List.getElem_range]
          have h0 : shape1.getD k 0 = 0 := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show shape1.length ≤ k by omega)]
          have hposD := (hD_pos_iff k).mpr hk
          have := hD_col_eq k; omega,
         fun _ => by simp [c2List, hshape1_le_L2]⟩
        hrunR
      simpa using hmem_raw
    refine ⟨c2List, fun j => ?_, Or.inr ⟨hinvB_pos, hmemB, ?_⟩⟩
    · have hc2_getD : c2 j = c2List.getD j [] := by
        by_cases hj : j < L2
        · simp [c2List, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show j < (List.range L2).length by simpa using hj)]
        · have h0 : D.colLen j = 0 := by
            by_contra hne; exact hj ((hD_pos_iff j).mp (Nat.pos_of_ne_zero hne))
          simp [c2, rawCol, h0, c2List, List.getD_eq_getElem?_getD,
            List.getElem?_eq_none (show c2List.length ≤ j by simp [c2List]; omega)]
      simpa [rawCol, hc1_getD j, hc2_getD] using (hraw_split j).1
    · apply trimZeros_eq_of_getD
      intro j
      by_cases hj : j < L2
      · have hj' : j < D.card := by omega
        simp only [c2List, List.length_map, List.length_range, List.getD_eq_getElem?_getD,
          List.getElem?_map, List.getElem?_range hj, List.getElem?_range hj', Option.map_some,
          Option.getD_some]
        exact (hD_col_eq j).symm
      · have h0 : D.colLen j = 0 := by
          by_contra hne; exact hj ((hD_pos_iff j).mp (Nat.pos_of_ne_zero hne))
        have h1 : (((List.range c2List.length).map fun k => shape1.getD k 0 + (c2List[k]?.getD []).length).getD j 0) = 0 := by
          simp [c2List, List.getD_eq_getElem?_getD, List.getElem?_eq_none (show (List.range L2).length ≤ j by simp; omega)]
        rw [h1]
        by_cases hj' : j < D.card
        · simp [List.getD_eq_getElem?_getD, hj', h0]
        · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show (List.range D.card).length ≤ j by simp; omega)]

private theorem multiplicityFree_blockPerm {r c x y z : ℕ}
    (hr : r ≤ 3) (hc : c ≤ 3) (hx : x ≤ 2) (hy : y ≤ 2) (hz : z ≤ 2)
    (hsum : r + c + x + y + z ≤ 11) :
    MultiplicityFree (blockPerm r c x y z) := by
  intro D T₁ hT₁ T₂ hT₂
  have s₁ := split_tableau hr hc hx hy hz hsum T₁ hT₁
  have s₂ := split_tableau hr hc hx hy hz hsum T₂ hT₂
  obtain ⟨_, cols2₁, hraw₁, hcase₁⟩ := s₁
  obtain ⟨_, cols2₂, hraw₂, hcase₂⟩ := s₂
  have hcols2_eq : ∀ j, cols2₁.getD j [] = cols2₂.getD j [] := by
    rcases hcase₁ with ⟨h0, ha₁⟩ | ⟨hpos, hm₁, htr₁⟩
    · rcases hcase₂ with ⟨_, ha₂⟩ | ⟨hpos', _, _⟩
      · intro j; rw [ha₁ j, ha₂ j]
      · omega
    · rcases hcase₂ with ⟨h0, _⟩ | ⟨_, hm₂, htr₂⟩
      · omega
      · have hnd := nodup_proper_B r c x y z hr hc hx hy hz hsum hpos
        have hpair := eq_of_nodup_map hnd hm₁ hm₂ (htr₁.trans htr₂.symm)
        have heq : cols2₁ = cols2₂ := congrArg Prod.fst hpair
        intro j; rw [heq]
  -- Now T₁ and T₂ have identical raw columns at every j, hence T₁ = T₂!
  ext i j
  by_cases hij : (i, j) ∈ D
  · have hi : i < D.colLen j := YoungDiagram.mem_iff_lt_colLen.mp hij
    have hraw_eq : (List.range (D.colLen j)).map (fun t => T₁ t j) =
        (List.range (D.colLen j)).map (fun t => T₂ t j) := by
      rw [hraw₁ j, hraw₂ j, hcols2_eq j]
    have hget := congrArg (fun l : List ℕ => l.getD i 0) hraw_eq
    simpa [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi] using hget
  · change T₁.entry i j = T₂.entry i j
    rw [T₁.zeros' hij, T₂.zeros' hij]

end OMA.A224287

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a224287.main) := by
  intro hmain
  apply OMA.A224287.notFree
  refine (hmain 12 OMA.A224287.w).mpr ?_
  intro k hk v hv
  obtain ⟨r, c, x, y, z, hr, hc, hx, hy, hz, hkeq, hlt⟩ := OMA.A224287.pattern_eq_blockPerm v hv
  subst hkeq
  have hv_eq : v = OMA.A224287.blockPerm r c x y z := by
    apply OMA.A224287.perm_eq_of_lt_iff
    intro i j
    exact hlt i j
  rw [hv_eq]
  exact OMA.A224287.multiplicityFree_blockPerm hr hc hx hy hz hk
