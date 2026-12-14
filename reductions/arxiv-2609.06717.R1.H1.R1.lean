import OMAReductions.R_arxiv_2609_06717_R1

/-!
# A reduction of `arxiv-2609.06717.R1.H1`

The target compares, for `k ≤ 2n + 6`, the indecomposable 1324-avoiders of length `n` with `k`
inversions with the 1324-avoiders of length `n + 1` with `k` inversions and at most two
components.

This file formalizes the injection `f` of Linusson and Verkama (arXiv:2408.15075, Section 3,
Theorem 3.7) on the almost decomposable permutations: it is defined, shown to keep 1324-avoidance
and the inversion number, to land among the permutations with at most two components, and to be
injective (`card_le_of_almost_decomposable`). No bound on the number of inversions is used there.

Two statements remain.

* `H1`: the structure theorem of Linusson and Verkama (their Theorem 2.6): an indecomposable
  1324-avoider with at most `2n - 7` inversions is almost decomposable. It is a statement about
  single permutations, with no counting.
* `H2`: the target on the thirteen diagonals `2n - 6 ≤ k ≤ 2n + 6` added by Meng
  (arXiv:2609.06717v2, Theorem 1.2).
-/

namespace OMA.R_arxiv_2609_06717_R1_H1_R1

open OMA.S_arxiv_2609_06717

/-! ### Four-point form of 1324-avoidance -/

theorem avoids_iff {n : ℕ} {w : Equiv.Perm (Fin n)} :
    Avoids1324 w ↔ ¬ (∃ a b c d, a < b ∧ b < c ∧ c < d ∧ w a < w c ∧ w c < w b ∧ w b < w d) := by
  unfold Avoids1324
  apply not_congr
  constructor
  · rintro ⟨f, hf, hv⟩
    exact ⟨f 0, f 1, f 2, f 3, hf (by decide), hf (by decide), hf (by decide), hv⟩
  · rintro ⟨a, b, c, d, hab, hbc, hcd, hv⟩
    refine ⟨![a, b, c, d], ?_, hv⟩
    apply Fin.strictMono_iff_lt_succ.2
    intro i
    fin_cases i <;> assumption

/-! ### The inverse symmetry -/

theorem avoids_symm {n : ℕ} (w : Equiv.Perm (Fin n)) :
    Avoids1324 w.symm ↔ Avoids1324 w := by
  have key : ∀ v : Equiv.Perm (Fin n), Avoids1324 v.symm → Avoids1324 v := by
    intro v h
    rw [avoids_iff] at h ⊢
    rintro ⟨a, b, c, d, hab, hbc, hcd, h1, h2, h3⟩
    refine h ⟨v a, v c, v b, v d, h1, h2, h3, ?_, ?_, ?_⟩
    · simpa using hab
    · simpa using hbc
    · simpa using hcd
  exact ⟨key w, fun h => key w.symm h⟩

theorem inversions_symm {n : ℕ} (w : Equiv.Perm (Fin n)) :
    inversions w.symm = inversions w := by
  classical
  unfold inversions
  refine Finset.card_bij (fun ij _ => (w.symm ij.2, w.symm ij.1)) ?_ ?_ ?_
  · rintro ⟨x, y⟩ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
    exact ⟨h.2, by simpa using h.1⟩
  · rintro ⟨x, y⟩ _ ⟨x', y'⟩ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (w.symm.injective h.2) (w.symm.injective h.1)
  · rintro ⟨x, y⟩ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
    refine ⟨(w y, w x), ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨h.2, by simpa using h.1⟩

theorem cut_symm {n : ℕ} (w : Equiv.Perm (Fin n)) (t : ℕ) :
    (∀ i : Fin n, i.val < t ↔ (w.symm i).val < t) ↔ (∀ i : Fin n, i.val < t ↔ (w i).val < t) := by
  constructor
  · intro h i
    have h1 := h (w i)
    simp only [Equiv.symm_apply_apply] at h1
    exact h1.symm
  · intro h i
    have h1 := h (w.symm i)
    simp only [Equiv.apply_symm_apply] at h1
    exact h1.symm

/-! ### The reverse-complement symmetry -/

theorem rc_apply {n : ℕ} (w : Equiv.Perm (Fin n)) (i : Fin n) :
    ((Fin.revPerm.trans w).trans Fin.revPerm) i = (w i.rev).rev := rfl

theorem rc_rc {n : ℕ} (w : Equiv.Perm (Fin n)) :
    (Fin.revPerm.trans ((Fin.revPerm.trans w).trans Fin.revPerm)).trans Fin.revPerm = w := by
  apply Equiv.ext
  intro i
  rw [rc_apply, rc_apply, Fin.rev_rev, Fin.rev_rev]

theorem rc_symm {n : ℕ} (w : Equiv.Perm (Fin n)) :
    ((Fin.revPerm.trans w).trans Fin.revPerm).symm = (Fin.revPerm.trans w.symm).trans Fin.revPerm := by
  apply Equiv.ext
  intro i
  rw [Equiv.symm_apply_eq, rc_apply, rc_apply, Fin.rev_rev, Equiv.apply_symm_apply, Fin.rev_rev]

theorem avoids_rc {n : ℕ} (w : Equiv.Perm (Fin n)) :
    Avoids1324 ((Fin.revPerm.trans w).trans Fin.revPerm) ↔ Avoids1324 w := by
  have key : ∀ v : Equiv.Perm (Fin n),
      Avoids1324 ((Fin.revPerm.trans v).trans Fin.revPerm) → Avoids1324 v := by
    intro v h
    rw [avoids_iff] at h ⊢
    rintro ⟨a, b, c, d, hab, hbc, hcd, h1, h2, h3⟩
    refine h ⟨d.rev, c.rev, b.rev, a.rev, Fin.rev_lt_rev.2 hcd, Fin.rev_lt_rev.2 hbc,
      Fin.rev_lt_rev.2 hab, ?_, ?_, ?_⟩
    · rw [rc_apply, rc_apply, Fin.rev_rev, Fin.rev_rev]
      exact Fin.rev_lt_rev.2 h3
    · rw [rc_apply, rc_apply, Fin.rev_rev, Fin.rev_rev]
      exact Fin.rev_lt_rev.2 h2
    · rw [rc_apply, rc_apply, Fin.rev_rev, Fin.rev_rev]
      exact Fin.rev_lt_rev.2 h1
  refine ⟨key w, fun h => key _ ?_⟩
  rwa [rc_rc]

theorem inversions_rc {n : ℕ} (w : Equiv.Perm (Fin n)) :
    inversions ((Fin.revPerm.trans w).trans Fin.revPerm) = inversions w := by
  classical
  unfold inversions
  refine Finset.card_bij (fun ij _ => (ij.2.rev, ij.1.rev)) ?_ ?_ ?_
  · rintro ⟨x, y⟩ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, rc_apply, Fin.rev_lt_rev] at h ⊢
    exact h
  · rintro ⟨x, y⟩ _ ⟨x', y'⟩ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Fin.rev_injective h.2) (Fin.rev_injective h.1)
  · rintro ⟨x, y⟩ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
    refine ⟨(y.rev, x.rev), ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, rc_apply, Fin.rev_lt_rev, Fin.rev_rev]
    exact h

theorem cut_rc {n : ℕ} (w : Equiv.Perm (Fin n)) {t : ℕ} (ht : t ≤ n) :
    (∀ i : Fin n, i.val < t ↔ (((Fin.revPerm.trans w).trans Fin.revPerm) i).val < t) ↔
      (∀ i : Fin n, i.val < n - t ↔ (w i).val < n - t) := by
  constructor
  · intro h i
    have h1 := h i.rev
    rw [rc_apply, Fin.rev_rev, Fin.val_rev, Fin.val_rev] at h1
    have h2 := i.isLt
    have h3 := (w i).isLt
    omega
  · intro h i
    have h1 := h i.rev
    rw [rc_apply, Fin.val_rev]
    rw [Fin.val_rev] at h1
    have h2 := i.isLt
    have h3 := (w i.rev).isLt
    omega

/-! ### Transport of the cut conditions -/

theorem indec_symm {n : ℕ} (w : Equiv.Perm (Fin n)) :
    (∃ t : ℕ, 0 < t ∧ t < n ∧ ∀ i : Fin n, i.val < t ↔ (w.symm i).val < t) ↔
    (∃ t : ℕ, 0 < t ∧ t < n ∧ ∀ i : Fin n, i.val < t ↔ (w i).val < t) := by
  simp only [cut_symm]

theorem indec_rc {n : ℕ} (w : Equiv.Perm (Fin n)) :
    (∃ t : ℕ, 0 < t ∧ t < n ∧
      ∀ i : Fin n, i.val < t ↔ (((Fin.revPerm.trans w).trans Fin.revPerm) i).val < t) ↔
    (∃ t : ℕ, 0 < t ∧ t < n ∧ ∀ i : Fin n, i.val < t ↔ (w i).val < t) := by
  constructor
  · rintro ⟨t, h0, hn, h⟩
    exact ⟨n - t, by omega, by omega, (cut_rc w hn.le).1 h⟩
  · rintro ⟨t, h0, hn, h⟩
    refine ⟨n - t, by omega, by omega, (cut_rc w (by omega)).2 ?_⟩
    rwa [Nat.sub_sub_self hn.le]

theorem two_cut_symm {n : ℕ} (w : Equiv.Perm (Fin n)) :
    (∃ t u : ℕ, 0 < t ∧ t < u ∧ u < n ∧ (∀ i : Fin n, i.val < t ↔ (w.symm i).val < t) ∧
      (∀ i : Fin n, i.val < u ↔ (w.symm i).val < u)) ↔
    (∃ t u : ℕ, 0 < t ∧ t < u ∧ u < n ∧ (∀ i : Fin n, i.val < t ↔ (w i).val < t) ∧
      (∀ i : Fin n, i.val < u ↔ (w i).val < u)) := by
  simp only [cut_symm]

theorem two_cut_rc {n : ℕ} (w : Equiv.Perm (Fin n)) :
    (∃ t u : ℕ, 0 < t ∧ t < u ∧ u < n ∧
      (∀ i : Fin n, i.val < t ↔ (((Fin.revPerm.trans w).trans Fin.revPerm) i).val < t) ∧
      (∀ i : Fin n, i.val < u ↔ (((Fin.revPerm.trans w).trans Fin.revPerm) i).val < u)) ↔
    (∃ t u : ℕ, 0 < t ∧ t < u ∧ u < n ∧ (∀ i : Fin n, i.val < t ↔ (w i).val < t) ∧
      (∀ i : Fin n, i.val < u ↔ (w i).val < u)) := by
  constructor
  · rintro ⟨t, u, h0, htu, hn, ht, hu⟩
    exact ⟨n - u, n - t, by omega, by omega, by omega, (cut_rc w hn.le).1 hu,
      (cut_rc w (by omega)).1 ht⟩
  · rintro ⟨t, u, h0, htu, hn, ht, hu⟩
    refine ⟨n - u, n - t, by omega, by omega, by omega, (cut_rc w (by omega)).2 ?_,
      (cut_rc w (by omega)).2 ?_⟩
    · rwa [Nat.sub_sub_self hn.le]
    · rwa [Nat.sub_sub_self (by omega)]

/-! ### Transport of the four deletion conditions -/

theorem d2_iff {n : ℕ} (w : Equiv.Perm (Fin n)) :
    (∃ m : ℕ, 1 < m ∧ m < n ∧
      ∀ i j : Fin n, 0 < (w i).val → (w i).val < m → m ≤ (w j).val → i < j) ↔
    (∃ m : ℕ, 1 < m ∧ m < n ∧
      ∀ i j : Fin n, 0 < i.val → i.val < m → m ≤ j.val → w.symm i < w.symm j) := by
  constructor
  · rintro ⟨m, h1, h2, h⟩
    refine ⟨m, h1, h2, fun i j hi him hj => h (w.symm i) (w.symm j) ?_ ?_ ?_⟩
    · simpa using hi
    · simpa using him
    · simpa using hj
  · rintro ⟨m, h1, h2, h⟩
    refine ⟨m, h1, h2, fun i j hi him hj => ?_⟩
    have h3 := h (w i) (w j) hi him hj
    simpa using h3

theorem d3_iff {n : ℕ} (w : Equiv.Perm (Fin n)) :
    (∃ m : ℕ, 0 < m ∧ m + 1 < n ∧
      ∀ i j : Fin n, i.val < m → m ≤ j.val → j.val + 1 < n → w i < w j) ↔
    (∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < i.val → i.val < m → m ≤ j.val →
      ((Fin.revPerm.trans w).trans Fin.revPerm) i < ((Fin.revPerm.trans w).trans Fin.revPerm) j) := by
  constructor
  · rintro ⟨m, h1, h2, h⟩
    refine ⟨n - m, by omega, by omega, fun i j hi him hj => ?_⟩
    rw [rc_apply, rc_apply, Fin.rev_lt_rev]
    have e1 := Fin.val_rev i
    have e2 := Fin.val_rev j
    have e3 := i.isLt
    have e4 := j.isLt
    exact h j.rev i.rev (by omega) (by omega) (by omega)
  · rintro ⟨m, h1, h2, h⟩
    refine ⟨n - m, by omega, by omega, fun i j hi hj hjn => ?_⟩
    have e1 := Fin.val_rev i
    have e2 := Fin.val_rev j
    have e3 := i.isLt
    have e4 := j.isLt
    have h3 := h j.rev i.rev (by omega) (by omega) (by omega)
    rw [rc_apply, rc_apply, Fin.rev_lt_rev, Fin.rev_rev, Fin.rev_rev] at h3
    exact h3

theorem d4_iff {n : ℕ} (w : Equiv.Perm (Fin n)) :
    (∃ m : ℕ, 0 < m ∧ m + 1 < n ∧
      ∀ i j : Fin n, (w i).val < m → m ≤ (w j).val → (w j).val + 1 < n → i < j) ↔
    (∃ m : ℕ, 0 < m ∧ m + 1 < n ∧
      ∀ i j : Fin n, i.val < m → m ≤ j.val → j.val + 1 < n → w.symm i < w.symm j) := by
  constructor
  · rintro ⟨m, h1, h2, h⟩
    refine ⟨m, h1, h2, fun i j hi hj hjn => h (w.symm i) (w.symm j) ?_ ?_ ?_⟩
    · simpa using hi
    · simpa using hj
    · simpa using hjn
  · rintro ⟨m, h1, h2, h⟩
    refine ⟨m, h1, h2, fun i j hi hj hjn => ?_⟩
    have h3 := h (w i) (w j) hi hj hjn
    simpa using h3

/-! ### Two counting lemmas for a block of positions -/

theorem block_small {n : ℕ} (w : Equiv.Perm (Fin n)) (S : Finset (Fin n))
    (h : ∀ u ∈ S, ∀ x, x ∉ S → w u < w x) : ∀ u ∈ S, (w u).val < S.card := by
  classical
  intro u hu
  have hsub : (Finset.Iic (w u)).image w.symm ⊆ S := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨v, hv, rfl⟩ := hx
    rw [Finset.mem_Iic] at hv
    by_contra hxS
    have h1 := h u hu _ hxS
    rw [Equiv.apply_symm_apply] at h1
    exact absurd hv (not_le.2 h1)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ w.symm.injective, Fin.card_Iic] at hcard
  omega

theorem block_large {n : ℕ} (w : Equiv.Perm (Fin n)) (S : Finset (Fin n))
    (h1 : ∀ u ∈ S, (w u).val < S.card) : ∀ x, x ∉ S → S.card ≤ (w x).val := by
  classical
  intro x hx
  by_contra hlt
  have hlt' : (w x).val < S.card := not_le.1 hlt
  have hcn : S.card < n := by
    have h2 := Finset.card_le_univ (insert x S)
    rw [Finset.card_insert_of_notMem hx, Fintype.card_fin] at h2
    omega
  have hsub : (insert x S).image w ⊆ Finset.Iio (⟨S.card, hcn⟩ : Fin n) := by
    intro v hv
    rw [Finset.mem_image] at hv
    obtain ⟨y, hy, rfl⟩ := hv
    rw [Finset.mem_Iio, Fin.lt_def]
    rw [Finset.mem_insert] at hy
    rcases hy with rfl | hy
    · exact hlt'
    · exact h1 y hy
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ w.injective, Finset.card_insert_of_notMem hx,
    Fin.card_Iio] at hcard
  simp at hcard

/-! ### Value formulas -/

theorem succAbove_val {n : ℕ} (q : Fin (n + 1)) (v : Fin n) :
    (q.succAbove v).val = if v.val < q.val then v.val else v.val + 1 := by
  rcases lt_or_ge v.castSucc q with h | h
  · rw [Fin.succAbove_of_castSucc_lt _ _ h, if_pos (by simpa [Fin.lt_def] using h)]
    rfl
  · rw [Fin.succAbove_of_le_castSucc _ _ h, if_neg (by simpa [Fin.le_def] using h)]
    rfl

theorem swap_val {m : ℕ} (x y z : Fin m) :
    (Equiv.swap x y z).val =
      if z.val = x.val then y.val else if z.val = y.val then x.val else z.val := by
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2 h3 h4 h5 <;> simp_all [Fin.ext_iff]


/-! ### The map on permutations whose first deletion is decomposable

`w` has first value `a`; its positions `1 .. t` carry the values `0 .. t - 1`. The image `σ` keeps
the first value, keeps positions `1 .. t`, gets a new point at position `t + 1` with value `t`,
and shifts the rest up by one, except that the old value `a - 1` jumps over `a`. -/

section core

variable {n : ℕ} {w : Equiv.Perm (Fin n)} {σ : Equiv.Perm (Fin (n + 1))} {t a : ℕ}

variable (hW : 0 < t ∧ t + 1 < n ∧ t + 1 ≤ a ∧ (∀ i : Fin n, i.val = 0 → (w i).val = a) ∧
      (∀ i : Fin n, 0 < i.val → i.val ≤ t → (w i).val < t) ∧
      (∀ i : Fin n, t < i.val → t ≤ (w i).val))

include hW

private lemma val_ne_a (i : Fin n) (hi : 0 < i.val) : (w i).val ≠ a := by
  intro h
  have htn := hW.2.1
  have h0 := hW.2.2.2.1 ⟨0, by omega⟩ rfl
  have h1 : w i = w ⟨0, by omega⟩ := Fin.ext (by rw [h, h0])
  have h2 := congrArg Fin.val (w.injective h1)
  simp only at h2
  omega

private lemma a_lt : a < n := by
  have htn := hW.2.1
  have h0 := hW.2.2.2.1 ⟨0, by omega⟩ rfl
  have h1 := (w ⟨0, by omega⟩).isLt
  omega

private lemma exists_corr (p : Fin (n + 1)) (hp : p.val ≠ t + 1) :
    ∃ i : Fin n, (i.val ≤ t ∧ p.val = i.val) ∨ (t < i.val ∧ p.val = i.val + 1) := by
  have htn := hW.2.1
  have hpn := p.isLt
  by_cases h : p.val ≤ t
  · exact ⟨⟨p.val, by omega⟩, Or.inl ⟨h, rfl⟩⟩
  · exact ⟨⟨p.val - 1, by omega⟩, Or.inr ⟨by simp only []; omega, by simp only []; omega⟩⟩

private lemma exists_sigma : ∃ σ : Equiv.Perm (Fin (n + 1)),
    (∀ (i : Fin n) (j : Fin (n + 1)), i.val ≤ t → j.val = i.val → (σ j).val = (w i).val) ∧
    (∀ j : Fin (n + 1), j.val = t + 1 → (σ j).val = t) ∧
    (∀ (i : Fin n) (j : Fin (n + 1)), t < i.val → j.val = i.val + 1 →
      (σ j).val = if (w i).val + 1 = a then a + 1 else (w i).val + 1) := by
  have han := a_lt hW
  have htn := hW.2.1
  have hat := hW.2.2.1
  obtain ⟨p, hp⟩ : ∃ p : Fin (n + 1), p.val = t + 1 := ⟨⟨t + 1, by omega⟩, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : Fin (n + 1), q.val = t := ⟨⟨t, by omega⟩, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : Fin (n + 1), x.val = a := ⟨⟨a, by omega⟩, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : Fin (n + 1), y.val = a + 1 := ⟨⟨a + 1, by omega⟩, rfl⟩
  have hs : ∀ i : Fin n, (((finSuccEquiv' p).trans ((Equiv.optionCongr w).trans
      ((finSuccEquiv' q).symm.trans (Equiv.swap x y)))) (p.succAbove i)).val =
      (Equiv.swap x y (q.succAbove (w i))).val := by
    intro i
    simp
  have hpv : (((finSuccEquiv' p).trans ((Equiv.optionCongr w).trans
      ((finSuccEquiv' q).symm.trans (Equiv.swap x y)))) p).val = (Equiv.swap x y q).val := by
    simp
  refine ⟨(finSuccEquiv' p).trans ((Equiv.optionCongr w).trans
      ((finSuccEquiv' q).symm.trans (Equiv.swap x y))), ?_, ?_, ?_⟩
  · intro i j hi hj
    have e1 : j = p.succAbove i := by
      apply Fin.ext
      rw [succAbove_val, if_pos (by omega)]
      exact hj
    rw [e1, hs, swap_val, succAbove_val]
    have h0 := hW.2.2.2.1 i
    have hB := hW.2.2.2.2.1 i
    split_ifs <;> omega
  · intro j hj
    have e1 : j = p := Fin.ext (by omega)
    rw [e1, hpv, swap_val]
    split_ifs <;> omega
  · intro i j hi hj
    have e1 : j = p.succAbove i := by
      apply Fin.ext
      rw [succAbove_val, if_neg (by omega)]
      exact hj
    rw [e1, hs, swap_val, succAbove_val]
    have hE := hW.2.2.2.2.2 i hi
    have hne := val_ne_a hW i (by omega)
    split_ifs <;> omega

variable (hS : (∀ (i : Fin n) (j : Fin (n + 1)), i.val ≤ t → j.val = i.val → (σ j).val = (w i).val) ∧
      (∀ j : Fin (n + 1), j.val = t + 1 → (σ j).val = t) ∧
      (∀ (i : Fin n) (j : Fin (n + 1)), t < i.val → j.val = i.val + 1 →
        (σ j).val = if (w i).val + 1 = a then a + 1 else (w i).val + 1))

include hS

private lemma corr_summary (i : Fin n) (j : Fin (n + 1))
    (hc : (i.val ≤ t ∧ j.val = i.val) ∨ (t < i.val ∧ j.val = i.val + 1)) :
    (i.val ≤ t ∧ j.val = i.val ∧ (σ j).val = (w i).val ∧ (i.val = 0 → (w i).val = a) ∧
      (0 < i.val → (w i).val < t)) ∨
    (t < i.val ∧ j.val = i.val + 1 ∧ t ≤ (w i).val ∧ (w i).val ≠ a ∧
      (((w i).val + 1 = a ∧ (σ j).val = a + 1) ∨
        ((w i).val + 1 ≠ a ∧ (σ j).val = (w i).val + 1))) := by
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, h2, hS.1 i j h1 h2, hW.2.2.2.1 i, fun h => hW.2.2.2.2.1 i h h1⟩
  · have h3 := hS.2.2 i j h1 h2
    have h4 := val_ne_a hW i (by omega)
    refine Or.inr ⟨h1, h2, hW.2.2.2.2.2 i h1, h4, ?_⟩
    by_cases h5 : (w i).val + 1 = a
    · rw [if_pos h5] at h3
      exact Or.inl ⟨h5, h3⟩
    · rw [if_neg h5] at h3
      exact Or.inr ⟨h5, h3⟩

private lemma sigma_class (q : Fin (n + 1)) :
    (q.val = 0 ∧ (σ q).val = a) ∨ (0 < q.val ∧ q.val ≤ t ∧ (σ q).val < t) ∨
    (q.val = t + 1 ∧ (σ q).val = t) ∨ (t + 1 < q.val ∧ t + 1 ≤ (σ q).val) := by
  by_cases hq : q.val = t + 1
  · exact Or.inr (Or.inr (Or.inl ⟨hq, hS.2.1 q hq⟩))
  · obtain ⟨i, hc⟩ := exists_corr hW q hq
    have hs := corr_summary hW hS i q hc
    omega

private lemma avoids_sigma (hav : Avoids1324 w) : Avoids1324 σ := by
  rw [avoids_iff] at hav ⊢
  rintro ⟨p1, p2, p3, p4, h12, h23, h34, v13, v32, v24⟩
  rw [Fin.lt_def] at h12 h23 h34 v13 v32 v24
  have ht0 := hW.1
  have htn := hW.2.1
  have hat := hW.2.2.1
  have c1 := sigma_class hW hS p1
  have c2 := sigma_class hW hS p2
  have c3 := sigma_class hW hS p3
  have c4 := sigma_class hW hS p4
  have hp2 : p2.val ≠ t + 1 := by omega
  have hp3 : p3.val ≠ t + 1 := by omega
  obtain ⟨q1, hq1, hq12, hq13⟩ : ∃ q1 : Fin (n + 1), q1.val ≠ t + 1 ∧ q1.val < p2.val ∧
      (σ q1).val < (σ p3).val := by
    by_cases h : p1.val = t + 1
    · obtain ⟨r, hr⟩ : ∃ r : Fin (n + 1), r.val = 1 := ⟨⟨1, by omega⟩, rfl⟩
      have cr := sigma_class hW hS r
      exact ⟨r, by omega, by omega, by omega⟩
    · exact ⟨p1, h, h12, v13⟩
  obtain ⟨q4, hq4, hq34, hq24⟩ : ∃ q4 : Fin (n + 1), q4.val ≠ t + 1 ∧ p3.val < q4.val ∧
      (σ p2).val < (σ q4).val := by
    by_cases h : p4.val = t + 1
    · obtain ⟨r, hr⟩ : ∃ r : Fin (n + 1), r.val = n := ⟨⟨n, by omega⟩, rfl⟩
      have cr := sigma_class hW hS r
      exact ⟨r, by omega, by omega, by omega⟩
    · exact ⟨p4, h, h34, v24⟩
  clear c1 c4 v13 v24 h12 h34
  obtain ⟨i1, k1⟩ := exists_corr hW q1 hq1
  obtain ⟨i2, k2⟩ := exists_corr hW p2 hp2
  obtain ⟨i3, k3⟩ := exists_corr hW p3 hp3
  obtain ⟨i4, k4⟩ := exists_corr hW q4 hq4
  have s1 := corr_summary hW hS i1 q1 k1
  have s2 := corr_summary hW hS i2 p2 k2
  have s3 := corr_summary hW hS i3 p3 k3
  have s4 := corr_summary hW hS i4 q4 k4
  clear k1 k2 k3 k4 c2 c3
  apply hav
  by_cases hflip : i1.val = 0 ∧ (w i3).val + 1 = a
  · obtain ⟨r, hr⟩ : ∃ r : Fin n, r.val = 1 := ⟨⟨1, by omega⟩, rfl⟩
    have hr1 := hW.2.2.2.2.1 r (by omega) (by omega)
    refine ⟨r, i2, i3, i4, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Fin.lt_def]; omega
    · rw [Fin.lt_def]; omega
    · rw [Fin.lt_def]; omega
    · rw [Fin.lt_def]; omega
    · rw [Fin.lt_def]; omega
    · rw [Fin.lt_def]; omega
  · refine ⟨i1, i2, i3, i4, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Fin.lt_def]; omega
    · rw [Fin.lt_def]; omega
    · rw [Fin.lt_def]; omega
    · rw [Fin.lt_def]; omega
    · rw [Fin.lt_def]; omega
    · rw [Fin.lt_def]; omega

private lemma cut_sigma
    (hind : ¬ ∃ s : ℕ, 0 < s ∧ s < n ∧ ∀ i : Fin n, i.val < s ↔ (w i).val < s)
    (s : ℕ) (hs0 : 0 < s) (hsn : s < n + 1)
    (hc : ∀ j : Fin (n + 1), j.val < s ↔ (σ j).val < s) : s = a + 1 := by
  by_contra hne
  have han := a_lt hW
  have ht0 := hW.1
  have htn := hW.2.1
  have hat := hW.2.2.1
  obtain ⟨j0, hj0⟩ : ∃ j0 : Fin (n + 1), j0.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  have c0 := sigma_class hW hS j0
  have h0 := hc j0
  apply hind
  refine ⟨s - 1, by omega, by omega, fun i => ?_⟩
  obtain ⟨j, hj⟩ : ∃ j : Fin (n + 1),
      (i.val ≤ t ∧ j.val = i.val) ∨ (t < i.val ∧ j.val = i.val + 1) := by
    have hin := i.isLt
    by_cases h : i.val ≤ t
    · exact ⟨⟨i.val, by omega⟩, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨⟨i.val + 1, by omega⟩, Or.inr ⟨by omega, rfl⟩⟩
  have sj := corr_summary hW hS i j hj
  have cj := hc j
  omega

private lemma no_two_cuts
    (hind : ¬ ∃ s : ℕ, 0 < s ∧ s < n ∧ ∀ i : Fin n, i.val < s ↔ (w i).val < s) :
    ¬ ∃ s u : ℕ, 0 < s ∧ s < u ∧ u < n + 1 ∧
      (∀ j : Fin (n + 1), j.val < s ↔ (σ j).val < s) ∧
      (∀ j : Fin (n + 1), j.val < u ↔ (σ j).val < u) := by
  rintro ⟨s, u, h0, hsu, hun, hs, hu⟩
  have e1 := cut_sigma hW hS hind s h0 (by omega) hs
  have e2 := cut_sigma hW hS hind u (by omega) hun hu
  omega

end core

section core_inv

variable {n : ℕ} {w : Equiv.Perm (Fin n)} {σ : Equiv.Perm (Fin (n + 1))} {t a : ℕ}

variable (hW : 0 < t ∧ t + 1 < n ∧ t + 1 ≤ a ∧ (∀ i : Fin n, i.val = 0 → (w i).val = a) ∧
      (∀ i : Fin n, 0 < i.val → i.val ≤ t → (w i).val < t) ∧
      (∀ i : Fin n, t < i.val → t ≤ (w i).val))
  (hS : (∀ (i : Fin n) (j : Fin (n + 1)), i.val ≤ t → j.val = i.val → (σ j).val = (w i).val) ∧
      (∀ j : Fin (n + 1), j.val = t + 1 → (σ j).val = t) ∧
      (∀ (i : Fin n) (j : Fin (n + 1)), t < i.val → j.val = i.val + 1 →
        (σ j).val = if (w i).val + 1 = a then a + 1 else (w i).val + 1))

include hW hS

/-- The inversions of `w` and of its image correspond one to one: the pair (first entry, entry
with value `a - 1`) is replaced by the pair (first entry, new point). -/
private lemma inversions_sigma : inversions σ = inversions w := by
  classical
  have ht0 := hW.1
  have htn := hW.2.1
  have hat := hW.2.2.1
  have han := a_lt hW
  obtain ⟨p, hp⟩ : ∃ p : Fin (n + 1), p.val = t + 1 := ⟨⟨t + 1, by omega⟩, rfl⟩
  obtain ⟨i0, hi0⟩ : ∃ i0 : Fin n, i0.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  have hc : ∀ i : Fin n, (i.val ≤ t ∧ (p.succAbove i).val = i.val) ∨
      (t < i.val ∧ (p.succAbove i).val = i.val + 1) := by
    intro i
    rw [succAbove_val]
    split_ifs <;> omega
  have hsum := fun i : Fin n => corr_summary hW hS i (p.succAbove i) (hc i)
  have hz := hS.2.1 p hp
  unfold inversions
  symm
  refine Finset.card_bij (fun xy _ => if xy.1.val = 0 ∧ (w xy.2).val + 1 = a
    then (p.succAbove i0, p) else (p.succAbove xy.1, p.succAbove xy.2)) ?_ ?_ ?_
  · rintro ⟨x, y⟩ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
    obtain ⟨hxy, hw⟩ := h
    rw [Fin.lt_def] at hxy hw
    have sx := hsum x
    have sy := hsum y
    split_ifs with hf
    · have s0 := hsum i0
      dsimp only
      constructor
      · rw [Fin.lt_def]; omega
      · rw [Fin.lt_def]; omega
    · dsimp only
      constructor
      · rw [Fin.lt_def]; omega
      · rw [Fin.lt_def]; omega
  · rintro ⟨x, y⟩ _ ⟨x', y'⟩ _ heq
    simp only at heq
    split_ifs at heq with h1 h2 h2
    · rw [Prod.mk.injEq]
      exact ⟨Fin.ext (by omega), w.injective (Fin.ext (by omega))⟩
    · exact absurd (congrArg Prod.snd heq).symm (Fin.succAbove_ne p y')
    · exact absurd (congrArg Prod.snd heq) (Fin.succAbove_ne p y)
    · exact Prod.ext ((Fin.strictMono_succAbove p).injective (congrArg Prod.fst heq))
        ((Fin.strictMono_succAbove p).injective (congrArg Prod.snd heq))
  · rintro ⟨u, v⟩ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
    obtain ⟨huv, hσ⟩ := h
    rw [Fin.lt_def] at huv hσ
    by_cases hv : v = p
    · rw [hv] at huv hσ
      have cu := sigma_class hW hS u
      obtain ⟨e, he⟩ : ∃ e : Fin n, (w e).val + 1 = a :=
        ⟨w.symm ⟨a - 1, by omega⟩, by rw [Equiv.apply_symm_apply]; simp only []; omega⟩
      have h0 := hW.2.2.2.1 i0 hi0
      have he0 : 0 < e.val := by
        by_contra hcon
        have h1 := hW.2.2.2.1 e (by omega)
        omega
      refine ⟨(i0, e), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rw [Fin.lt_def]; omega
        · rw [Fin.lt_def]; omega
      · have s0 := hsum i0
        simp only [hi0, he, and_self, if_true]
        rw [hv]
        exact Prod.ext (Fin.ext (by simp only []; omega)) rfl
    · by_cases hu : u = p
      · exfalso
        rw [hu] at huv hσ
        have cv := sigma_class hW hS v
        omega
      · obtain ⟨x, rfl⟩ := Fin.exists_succAbove_eq hu
        obtain ⟨y, rfl⟩ := Fin.exists_succAbove_eq hv
        have sx := hsum x
        have sy := hsum y
        have hnf : ¬ (x.val = 0 ∧ (w y).val + 1 = a) := by
          intro hf
          omega
        refine ⟨(x, y), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rw [Fin.lt_def]; omega
          · rw [Fin.lt_def]; omega
        · simp only [hnf, if_false]

end core_inv

/-! ### From the deletion condition to the block structure -/

private lemma structure_of_d1 {n : ℕ} (w : Equiv.Perm (Fin n))
    (hind : ¬ (∃ t : ℕ, 0 < t ∧ t < n ∧ ∀ i : Fin n, i.val < t ↔ (w i).val < t)) (hD : (∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < i.val → i.val < m → m ≤ j.val → w i < w j)) :
    ∃ t a : ℕ, (0 < t ∧ t + 1 < n ∧ t + 1 ≤ a ∧ (∀ i : Fin n, i.val = 0 → (w i).val = a) ∧ (∀ i : Fin n, 0 < i.val → i.val ≤ t → (w i).val < t) ∧ (∀ i : Fin n, t < i.val → t ≤ (w i).val)) ∧ (∀ s : ℕ, 0 < s → s < t → ∃ i : Fin n, 0 < i.val ∧ i.val ≤ s ∧ s ≤ (w i).val) := by
  classical
  obtain ⟨m, hm1, hmn, hm⟩ := hD
  obtain ⟨i0, hi0⟩ : ∃ i0 : Fin n, i0.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  have hex : ∃ s : ℕ, 0 < s ∧ s + 1 < n ∧
      ∀ i : Fin n, 0 < i.val → i.val ≤ s → (w i).val < s := by
    refine ⟨m - 1, by omega, by omega, ?_⟩
    obtain ⟨b, hb⟩ : ∃ b : Fin n, b.val = m - 1 := ⟨⟨m - 1, by omega⟩, rfl⟩
    have hScard : (Finset.Ioc i0 b).card = m - 1 := by
      rw [Fin.card_Ioc]
      omega
    have hmem : ∀ x : Fin n, x ∈ Finset.Ioc i0 b ↔ 0 < x.val ∧ x.val < m := by
      intro x
      rw [Finset.mem_Ioc, Fin.lt_def, Fin.le_def]
      omega
    have hbelow : ∀ u ∈ Finset.Ioc i0 b, ∀ x, x ∉ Finset.Ioc i0 b → w u < w x := by
      intro u hu x hx
      rw [hmem] at hu hx
      by_cases hxm : m ≤ x.val
      · exact hm u x hu.1 hu.2 hxm
      · have hx0 : x = i0 := Fin.ext (by omega)
        rw [hx0]
        by_cases hcase : ∃ e : Fin n, m ≤ e.val ∧ w e < w i0
        · obtain ⟨e, he, hlt⟩ := hcase
          exact lt_trans (hm u e hu.1 hu.2 he) hlt
        · exfalso
          apply hind
          obtain ⟨c, hc⟩ : ∃ c : Fin n, c.val = m := ⟨⟨m, hmn⟩, rfl⟩
          have hmem' : ∀ y : Fin n, y ∈ Finset.Iio c ↔ y.val < m := by
            intro y
            rw [Finset.mem_Iio, Fin.lt_def]
            omega
          have hcard' : (Finset.Iio c).card = m := by
            rw [Fin.card_Iio]
            exact hc
          have hb' : ∀ u ∈ Finset.Iio c, ∀ y, y ∉ Finset.Iio c → w u < w y := by
            intro u hu y hy
            rw [hmem'] at hu hy
            by_cases hu0 : u.val = 0
            · have hu0' : u = i0 := Fin.ext (by omega)
              rw [hu0']
              have h1 : ¬ (w y < w i0) := fun h => hcase ⟨y, by omega, h⟩
              have h2 : w i0 ≠ w y := by
                intro h
                have h3 := congrArg Fin.val (w.injective h)
                omega
              exact lt_of_le_of_ne (not_lt.1 h1) h2
            · exact hm u y (by omega) hu (by omega)
          have hsm := block_small w _ hb'
          have hlg := block_large w _ hsm
          refine ⟨m, by omega, hmn, fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
          · have h1 := hsm i ((hmem' i).2 hi)
            omega
          · by_contra hcon
            have h1 := hlg i (fun h => hcon ((hmem' i).1 h))
            omega
    have hsm := block_small w _ hbelow
    intro i hi1 hi2
    have h1 := hsm i ((hmem i).2 ⟨hi1, by omega⟩)
    omega
  obtain ⟨t, ⟨ht0, htn, hB⟩, hmin⟩ : ∃ t : ℕ, (0 < t ∧ t + 1 < n ∧
      ∀ i : Fin n, 0 < i.val → i.val ≤ t → (w i).val < t) ∧
      ∀ s : ℕ, s < t → ¬ (0 < s ∧ s + 1 < n ∧
        ∀ i : Fin n, 0 < i.val → i.val ≤ s → (w i).val < s) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun s hs => Nat.find_min hex hs⟩
  obtain ⟨b, hb⟩ : ∃ b : Fin n, b.val = t := ⟨⟨t, by omega⟩, rfl⟩
  have hScard : (Finset.Ioc i0 b).card = t := by
    rw [Fin.card_Ioc]
    omega
  have hmem : ∀ x : Fin n, x ∈ Finset.Ioc i0 b ↔ 0 < x.val ∧ x.val ≤ t := by
    intro x
    rw [Finset.mem_Ioc, Fin.lt_def, Fin.le_def]
    omega
  have hlg := block_large w (Finset.Ioc i0 b) (fun u hu => by
    rw [hmem] at hu
    have h1 := hB u hu.1 hu.2
    omega)
  have hE : ∀ i : Fin n, t < i.val → t ≤ (w i).val := by
    intro i hi
    have h1 := hlg i (fun h => by
      rw [hmem] at h
      omega)
    omega
  have ha0 : t ≤ (w i0).val := by
    have h1 := hlg i0 (fun h => by
      rw [hmem] at h
      omega)
    omega
  have hat : t + 1 ≤ (w i0).val := by
    by_contra hcon
    apply hind
    refine ⟨t + 1, by omega, htn, fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
    · by_cases hi0' : i.val = 0
      · have e : i = i0 := Fin.ext (by omega)
        rw [e]
        omega
      · have h1 := hB i (by omega) (by omega)
        omega
    · by_contra hcon2
      have h1 := hE i (by omega)
      have h2 : (w i).val ≠ (w i0).val := by
        intro h
        have h3 := congrArg Fin.val (w.injective (Fin.ext h))
        omega
      omega
  refine ⟨t, (w i0).val, ⟨ht0, htn, hat, ?_, hB, hE⟩, ?_⟩
  · intro i hi
    have e : i = i0 := Fin.ext (by omega)
    rw [e]
  · intro s hs0 hst
    by_contra hcon
    apply hmin s hst
    refine ⟨hs0, by omega, fun i h1 h2 => ?_⟩
    by_contra h3
    exact hcon ⟨i, h1, h2, not_lt.1 h3⟩

/-- The image of an indecomposable 1324-avoider whose first deletion is decomposable. -/
private lemma exists_image {n : ℕ} (w : Equiv.Perm (Fin n)) (hav : Avoids1324 w)
    (hind : ¬ (∃ t : ℕ, 0 < t ∧ t < n ∧ ∀ i : Fin n, i.val < t ↔ (w i).val < t)) (hD : (∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < i.val → i.val < m → m ≤ j.val → w i < w j)) :
    ∃ σ : Equiv.Perm (Fin (n + 1)), Avoids1324 σ ∧ inversions σ = inversions w ∧
      (¬ (∃ t u : ℕ, 0 < t ∧ t < u ∧ u < n + 1 ∧ (∀ i : Fin (n + 1), i.val < t ↔ (σ i).val < t) ∧ (∀ i : Fin (n + 1), i.val < u ↔ (σ i).val < u))) ∧ (∃ t a : ℕ, (0 < t ∧ t + 1 < n ∧ t + 1 ≤ a ∧ (∀ i : Fin n, i.val = 0 → (w i).val = a) ∧ (∀ i : Fin n, 0 < i.val → i.val ≤ t → (w i).val < t) ∧ (∀ i : Fin n, t < i.val → t ≤ (w i).val)) ∧ (∀ s : ℕ, 0 < s → s < t → ∃ i : Fin n, 0 < i.val ∧ i.val ≤ s ∧ s ≤ (w i).val) ∧ ((∀ (i : Fin n) (j : Fin (n + 1)), i.val ≤ t → j.val = i.val → (σ j).val = (w i).val) ∧ (∀ j : Fin (n + 1), j.val = t + 1 → (σ j).val = t) ∧ (∀ (i : Fin n) (j : Fin (n + 1)), t < i.val → j.val = i.val + 1 → (σ j).val = if (w i).val + 1 = a then a + 1 else (w i).val + 1))) := by
  obtain ⟨t, a, hW, hmin⟩ := structure_of_d1 w hind hD
  obtain ⟨σ, hS⟩ := exists_sigma hW
  exact ⟨σ, avoids_sigma hW hS hav, inversions_sigma hW hS, no_two_cuts hW hS hind,
    t, a, hW, hmin, hS⟩

/-! ### Injectivity -/

private lemma image_injective {n : ℕ} {w w' : Equiv.Perm (Fin n)}
    {σ : Equiv.Perm (Fin (n + 1))} (h : (∃ t a : ℕ, (0 < t ∧ t + 1 < n ∧ t + 1 ≤ a ∧ (∀ i : Fin n, i.val = 0 → (w i).val = a) ∧ (∀ i : Fin n, 0 < i.val → i.val ≤ t → (w i).val < t) ∧ (∀ i : Fin n, t < i.val → t ≤ (w i).val)) ∧ (∀ s : ℕ, 0 < s → s < t → ∃ i : Fin n, 0 < i.val ∧ i.val ≤ s ∧ s ≤ (w i).val) ∧ ((∀ (i : Fin n) (j : Fin (n + 1)), i.val ≤ t → j.val = i.val → (σ j).val = (w i).val) ∧ (∀ j : Fin (n + 1), j.val = t + 1 → (σ j).val = t) ∧ (∀ (i : Fin n) (j : Fin (n + 1)), t < i.val → j.val = i.val + 1 → (σ j).val = if (w i).val + 1 = a then a + 1 else (w i).val + 1)))) (h' : (∃ t a : ℕ, (0 < t ∧ t + 1 < n ∧ t + 1 ≤ a ∧ (∀ i : Fin n, i.val = 0 → (w' i).val = a) ∧ (∀ i : Fin n, 0 < i.val → i.val ≤ t → (w' i).val < t) ∧ (∀ i : Fin n, t < i.val → t ≤ (w' i).val)) ∧ (∀ s : ℕ, 0 < s → s < t → ∃ i : Fin n, 0 < i.val ∧ i.val ≤ s ∧ s ≤ (w' i).val) ∧ ((∀ (i : Fin n) (j : Fin (n + 1)), i.val ≤ t → j.val = i.val → (σ j).val = (w' i).val) ∧ (∀ j : Fin (n + 1), j.val = t + 1 → (σ j).val = t) ∧ (∀ (i : Fin n) (j : Fin (n + 1)), t < i.val → j.val = i.val + 1 → (σ j).val = if (w' i).val + 1 = a then a + 1 else (w' i).val + 1)))) : w = w' := by
  obtain ⟨t, a, hW, hmin, hS⟩ := h
  obtain ⟨t', a', hW', hmin', hS'⟩ := h'
  have key : ∀ (v v' : Equiv.Perm (Fin n)) (t t' a a' : ℕ), (0 < t ∧ t + 1 < n ∧ t + 1 ≤ a ∧ (∀ i : Fin n, i.val = 0 → (v i).val = a) ∧ (∀ i : Fin n, 0 < i.val → i.val ≤ t → (v i).val < t) ∧ (∀ i : Fin n, t < i.val → t ≤ (v i).val)) → ((∀ (i : Fin n) (j : Fin (n + 1)), i.val ≤ t → j.val = i.val → (σ j).val = (v i).val) ∧ (∀ j : Fin (n + 1), j.val = t + 1 → (σ j).val = t) ∧ (∀ (i : Fin n) (j : Fin (n + 1)), t < i.val → j.val = i.val + 1 → (σ j).val = if (v i).val + 1 = a then a + 1 else (v i).val + 1)) →
      (∀ s : ℕ, 0 < s → s < t' → ∃ i : Fin n, 0 < i.val ∧ i.val ≤ s ∧ s ≤ (v' i).val) → ((∀ (i : Fin n) (j : Fin (n + 1)), i.val ≤ t' → j.val = i.val → (σ j).val = (v' i).val) ∧ (∀ j : Fin (n + 1), j.val = t' + 1 → (σ j).val = t') ∧ (∀ (i : Fin n) (j : Fin (n + 1)), t' < i.val → j.val = i.val + 1 → (σ j).val = if (v' i).val + 1 = a' then a' + 1 else (v' i).val + 1)) → ¬ t < t' := by
    intro v v' t t' a a' hW hS hmin' hS' hlt
    obtain ⟨i, hi0, hit, hiv⟩ := hmin' t hW.1 hlt
    have hin := i.isLt
    obtain ⟨j, hj⟩ : ∃ j : Fin (n + 1), j.val = i.val := ⟨⟨i.val, by omega⟩, rfl⟩
    have e1 := hS'.1 i j (by omega) hj
    have e2 := hS.1 i j hit hj
    have e3 := hW.2.2.2.2.1 i hi0 hit
    omega
  have htt : t = t' := by
    have h1 := key w w' t t' a a' hW hS hmin' hS'
    have h2 := key w' w t' t a' a hW' hS' hmin hS
    omega
  subst htt
  have htn := hW.2.1
  obtain ⟨i0, hi0⟩ : ∃ i0 : Fin n, i0.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨j0, hj0⟩ : ∃ j0 : Fin (n + 1), j0.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  have haa : a = a' := by
    have e1 := hS.1 i0 j0 (by omega) (by omega)
    have e2 := hS'.1 i0 j0 (by omega) (by omega)
    have e3 := hW.2.2.2.1 i0 hi0
    have e4 := hW'.2.2.2.1 i0 hi0
    omega
  subst haa
  apply Equiv.ext
  intro i
  apply Fin.ext
  have hin := i.isLt
  by_cases hi : i.val ≤ t
  · obtain ⟨j, hj⟩ : ∃ j : Fin (n + 1), j.val = i.val := ⟨⟨i.val, by omega⟩, rfl⟩
    rw [← hS.1 i j hi hj, ← hS'.1 i j hi hj]
  · obtain ⟨j, hj⟩ : ∃ j : Fin (n + 1), j.val = i.val + 1 := ⟨⟨i.val + 1, by omega⟩, rfl⟩
    have e1 := hS.2.2 i j (by omega) hj
    have e2 := hS'.2.2 i j (by omega) hj
    have e3 := val_ne_a hW i (by omega)
    have e4 := val_ne_a hW' i (by omega)
    split_ifs at e1 e2 <;> omega

/-! ### The images of different cases do not collide -/

/-- An image of the first case is never the inverse of an image of the first case. -/
private lemma cross_inverse {n : ℕ} {w w' : Equiv.Perm (Fin n)}
    {σ : Equiv.Perm (Fin (n + 1))} (h : (∃ t a : ℕ, (0 < t ∧ t + 1 < n ∧ t + 1 ≤ a ∧ (∀ i : Fin n, i.val = 0 → (w i).val = a) ∧ (∀ i : Fin n, 0 < i.val → i.val ≤ t → (w i).val < t) ∧ (∀ i : Fin n, t < i.val → t ≤ (w i).val)) ∧ (∀ s : ℕ, 0 < s → s < t → ∃ i : Fin n, 0 < i.val ∧ i.val ≤ s ∧ s ≤ (w i).val) ∧ ((∀ (i : Fin n) (j : Fin (n + 1)), i.val ≤ t → j.val = i.val → (σ j).val = (w i).val) ∧ (∀ j : Fin (n + 1), j.val = t + 1 → (σ j).val = t) ∧ (∀ (i : Fin n) (j : Fin (n + 1)), t < i.val → j.val = i.val + 1 → (σ j).val = if (w i).val + 1 = a then a + 1 else (w i).val + 1)))) (h' : (∃ t a : ℕ, (0 < t ∧ t + 1 < n ∧ t + 1 ≤ a ∧ (∀ i : Fin n, i.val = 0 → (w' i).val = a) ∧ (∀ i : Fin n, 0 < i.val → i.val ≤ t → (w' i).val < t) ∧ (∀ i : Fin n, t < i.val → t ≤ (w' i).val)) ∧ (∀ s : ℕ, 0 < s → s < t → ∃ i : Fin n, 0 < i.val ∧ i.val ≤ s ∧ s ≤ (w' i).val) ∧ ((∀ (i : Fin n) (j : Fin (n + 1)), i.val ≤ t → j.val = i.val → (σ.symm j).val = (w' i).val) ∧ (∀ j : Fin (n + 1), j.val = t + 1 → (σ.symm j).val = t) ∧ (∀ (i : Fin n) (j : Fin (n + 1)), t < i.val → j.val = i.val + 1 → (σ.symm j).val = if (w' i).val + 1 = a then a + 1 else (w' i).val + 1)))) : False := by
  obtain ⟨t, a, hW, -, hS⟩ := h
  obtain ⟨t', a', hW', -, hS'⟩ := h'
  have htn := hW.2.1
  have ht0 := hW.1
  have hat := hW.2.2.1
  have ht0' := hW'.1
  have hat' := hW'.2.2.1
  obtain ⟨j0, hj0⟩ : ∃ j0 : Fin (n + 1), j0.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  have c1 := sigma_class hW hS j0
  have c2 := sigma_class hW' hS' (σ j0)
  rw [Equiv.symm_apply_apply] at c2
  have c3 := sigma_class hW' hS' j0
  have c4 := sigma_class hW hS (σ.symm j0)
  rw [Equiv.apply_symm_apply] at c4
  omega

/-- If the reverse-complement of an image of the first case is again such an image, the second
preimage has a decomposable first deletion after reverse-complement. -/
private lemma cross_rc {n : ℕ} {w w' : Equiv.Perm (Fin n)}
    {σ : Equiv.Perm (Fin (n + 1))} (h : (∃ t a : ℕ, (0 < t ∧ t + 1 < n ∧ t + 1 ≤ a ∧ (∀ i : Fin n, i.val = 0 → (w i).val = a) ∧ (∀ i : Fin n, 0 < i.val → i.val ≤ t → (w i).val < t) ∧ (∀ i : Fin n, t < i.val → t ≤ (w i).val)) ∧ (∀ s : ℕ, 0 < s → s < t → ∃ i : Fin n, 0 < i.val ∧ i.val ≤ s ∧ s ≤ (w i).val) ∧ ((∀ (i : Fin n) (j : Fin (n + 1)), i.val ≤ t → j.val = i.val → (σ j).val = (w i).val) ∧ (∀ j : Fin (n + 1), j.val = t + 1 → (σ j).val = t) ∧ (∀ (i : Fin n) (j : Fin (n + 1)), t < i.val → j.val = i.val + 1 → (σ j).val = if (w i).val + 1 = a then a + 1 else (w i).val + 1)))) (h' : (∃ t a : ℕ, (0 < t ∧ t + 1 < n ∧ t + 1 ≤ a ∧ (∀ i : Fin n, i.val = 0 → (w' i).val = a) ∧ (∀ i : Fin n, 0 < i.val → i.val ≤ t → (w' i).val < t) ∧ (∀ i : Fin n, t < i.val → t ≤ (w' i).val)) ∧ (∀ s : ℕ, 0 < s → s < t → ∃ i : Fin n, 0 < i.val ∧ i.val ≤ s ∧ s ≤ (w' i).val) ∧ ((∀ (i : Fin n) (j : Fin (n + 1)), i.val ≤ t → j.val = i.val → (((Fin.revPerm.trans σ).trans Fin.revPerm) j).val = (w' i).val) ∧ (∀ j : Fin (n + 1), j.val = t + 1 → (((Fin.revPerm.trans σ).trans Fin.revPerm) j).val = t) ∧ (∀ (i : Fin n) (j : Fin (n + 1)), t < i.val → j.val = i.val + 1 → (((Fin.revPerm.trans σ).trans Fin.revPerm) j).val = if (w' i).val + 1 = a then a + 1 else (w' i).val + 1)))) : (∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < i.val → i.val < m → m ≤ j.val → ((Fin.revPerm.trans w').trans Fin.revPerm) i < ((Fin.revPerm.trans w').trans Fin.revPerm) j) := by
  obtain ⟨t, a, hW, -, hS⟩ := h
  obtain ⟨t', a', hW', -, hS'⟩ := h'
  have ht0 := hW.1
  have htn := hW.2.1
  have htn' := hW'.2.1
  obtain ⟨i0, hi0⟩ : ∃ i0 : Fin n, i0.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨j0, hj0⟩ : ∃ j0 : Fin (n + 1), j0.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  have hL : (j0.rev).val = n := by
    rw [Fin.val_rev]
    omega
  have hlast : (σ j0.rev).val + a' = n := by
    have e1 := hS'.1 i0 j0 (by omega) (by omega)
    rw [rc_apply, Fin.val_rev] at e1
    have e2 := hW'.2.2.2.1 i0 hi0
    have e3 := (σ j0.rev).isLt
    omega
  have cL := sigma_class hW hS j0.rev
  have key : ∀ x : Fin n, (0 < x.val → x.val ≤ t → (((Fin.revPerm.trans w').trans Fin.revPerm) x).val < t) ∧
      (t < x.val → t ≤ (((Fin.revPerm.trans w').trans Fin.revPerm) x).val) := by
    intro x
    have hxn := x.isLt
    have hv : (((Fin.revPerm.trans w').trans Fin.revPerm) x).val + (w' x.rev).val + 1 = n := by
      rw [rc_apply, Fin.val_rev]
      have e := (w' x.rev).isLt
      omega
    have hi : x.rev.val + x.val + 1 = n := by
      rw [Fin.val_rev]
      omega
    by_cases hc : x.rev.val ≤ t'
    · obtain ⟨j, hj⟩ : ∃ j : Fin (n + 1), j.val = x.rev.val := ⟨⟨x.rev.val, by omega⟩, rfl⟩
      have e1 := hS'.1 x.rev j hc hj
      rw [rc_apply, Fin.val_rev] at e1
      have hq : j.rev.val = x.val + 1 := by
        rw [Fin.val_rev]
        omega
      have cq := sigma_class hW hS j.rev
      have e3 := (σ j.rev).isLt
      omega
    · obtain ⟨j, hj⟩ : ∃ j : Fin (n + 1), j.val = x.rev.val + 1 :=
        ⟨⟨x.rev.val + 1, by omega⟩, rfl⟩
      have e1 := hS'.2.2 x.rev j (by omega) hj
      rw [rc_apply, Fin.val_rev] at e1
      have hq : j.rev.val = x.val := by
        rw [Fin.val_rev]
        omega
      have cq := sigma_class hW hS j.rev
      have e3 := (σ j.rev).isLt
      split_ifs at e1 <;> omega
  refine ⟨t + 1, by omega, by omega, fun i j hi him hj => ?_⟩
  rw [Fin.lt_def]
  have k1 := (key i).1 hi (by omega)
  have k2 := (key j).2 (by omega)
  omega

/-- The same for the reverse-complement of the inverse. -/
private lemma cross_rc_inverse {n : ℕ} {w w' : Equiv.Perm (Fin n)}
    {σ : Equiv.Perm (Fin (n + 1))} (h : (∃ t a : ℕ, (0 < t ∧ t + 1 < n ∧ t + 1 ≤ a ∧ (∀ i : Fin n, i.val = 0 → (w i).val = a) ∧ (∀ i : Fin n, 0 < i.val → i.val ≤ t → (w i).val < t) ∧ (∀ i : Fin n, t < i.val → t ≤ (w i).val)) ∧ (∀ s : ℕ, 0 < s → s < t → ∃ i : Fin n, 0 < i.val ∧ i.val ≤ s ∧ s ≤ (w i).val) ∧ ((∀ (i : Fin n) (j : Fin (n + 1)), i.val ≤ t → j.val = i.val → (σ j).val = (w i).val) ∧ (∀ j : Fin (n + 1), j.val = t + 1 → (σ j).val = t) ∧ (∀ (i : Fin n) (j : Fin (n + 1)), t < i.val → j.val = i.val + 1 → (σ j).val = if (w i).val + 1 = a then a + 1 else (w i).val + 1)))) (h' : (∃ t a : ℕ, (0 < t ∧ t + 1 < n ∧ t + 1 ≤ a ∧ (∀ i : Fin n, i.val = 0 → (w' i).val = a) ∧ (∀ i : Fin n, 0 < i.val → i.val ≤ t → (w' i).val < t) ∧ (∀ i : Fin n, t < i.val → t ≤ (w' i).val)) ∧ (∀ s : ℕ, 0 < s → s < t → ∃ i : Fin n, 0 < i.val ∧ i.val ≤ s ∧ s ≤ (w' i).val) ∧ ((∀ (i : Fin n) (j : Fin (n + 1)), i.val ≤ t → j.val = i.val → (((Fin.revPerm.trans σ.symm).trans Fin.revPerm) j).val = (w' i).val) ∧ (∀ j : Fin (n + 1), j.val = t + 1 → (((Fin.revPerm.trans σ.symm).trans Fin.revPerm) j).val = t) ∧ (∀ (i : Fin n) (j : Fin (n + 1)), t < i.val → j.val = i.val + 1 → (((Fin.revPerm.trans σ.symm).trans Fin.revPerm) j).val = if (w' i).val + 1 = a then a + 1 else (w' i).val + 1)))) :
    (∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < i.val → i.val < m → m ≤ j.val → ((Fin.revPerm.trans w').trans Fin.revPerm).symm i < ((Fin.revPerm.trans w').trans Fin.revPerm).symm j) := by
  obtain ⟨t, a, hW, -, hS⟩ := h
  obtain ⟨t', a', hW', -, hS'⟩ := h'
  have ht0 := hW.1
  have htn := hW.2.1
  have htn' := hW'.2.1
  have han := a_lt hW
  obtain ⟨i0, hi0⟩ : ∃ i0 : Fin n, i0.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨j0, hj0⟩ : ∃ j0 : Fin (n + 1), j0.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  have hL : (j0.rev).val = n := by
    rw [Fin.val_rev]
    omega
  have hlast : (σ.symm j0.rev).val + a' = n := by
    have e1 := hS'.1 i0 j0 (by omega) (by omega)
    rw [rc_apply, Fin.val_rev] at e1
    have e2 := hW'.2.2.2.1 i0 hi0
    have e3 := (σ.symm j0.rev).isLt
    omega
  have cL := sigma_class hW hS (σ.symm j0.rev)
  rw [Equiv.apply_symm_apply] at cL
  have key : ∀ x : Fin n, (0 < x.val → x.val ≤ t → (((Fin.revPerm.trans w').trans Fin.revPerm).symm x).val < t) ∧
      (t < x.val → t ≤ (((Fin.revPerm.trans w').trans Fin.revPerm).symm x).val) := by
    intro x
    have hxn := x.isLt
    obtain ⟨y, hy⟩ : ∃ y : Fin n, ((Fin.revPerm.trans w').trans Fin.revPerm) y = x := ⟨((Fin.revPerm.trans w').trans Fin.revPerm).symm x, Equiv.apply_symm_apply _ x⟩
    have hyx : ((Fin.revPerm.trans w').trans Fin.revPerm).symm x = y := by
      rw [← hy, Equiv.symm_apply_apply]
    rw [hyx]
    have hyn := y.isLt
    have hwy : (w' y.rev).val + x.val + 1 = n := by
      have e := congrArg Fin.val hy
      rw [rc_apply, Fin.val_rev] at e
      have e' := (w' y.rev).isLt
      omega
    have hi : y.rev.val + y.val + 1 = n := by
      rw [Fin.val_rev]
      omega
    by_cases hc : y.rev.val ≤ t'
    · obtain ⟨j, hj⟩ : ∃ j : Fin (n + 1), j.val = y.rev.val := ⟨⟨y.rev.val, by omega⟩, rfl⟩
      have e1 := hS'.1 y.rev j hc hj
      rw [rc_apply, Fin.val_rev] at e1
      have hr : j.rev.val = y.val + 1 := by
        rw [Fin.val_rev]
        omega
      have cq := sigma_class hW hS (σ.symm j.rev)
      rw [Equiv.apply_symm_apply] at cq
      have e3 := (σ.symm j.rev).isLt
      omega
    · obtain ⟨j, hj⟩ : ∃ j : Fin (n + 1), j.val = y.rev.val + 1 :=
        ⟨⟨y.rev.val + 1, by omega⟩, rfl⟩
      have e1 := hS'.2.2 y.rev j (by omega) hj
      rw [rc_apply, Fin.val_rev] at e1
      have hr : j.rev.val = y.val := by
        rw [Fin.val_rev]
        omega
      have cq := sigma_class hW hS (σ.symm j.rev)
      rw [Equiv.apply_symm_apply] at cq
      have e3 := (σ.symm j.rev).isLt
      split_ifs at e1 <;> omega
  refine ⟨t + 1, by omega, by omega, fun i j hi him hj => ?_⟩
  rw [Fin.lt_def]
  have k1 := (key i).1 hi (by omega)
  have k2 := (key j).2 (by omega)
  omega

private lemma rc_injective {n : ℕ} {v v' : Equiv.Perm (Fin n)} (h : ((Fin.revPerm.trans v).trans Fin.revPerm) = ((Fin.revPerm.trans v').trans Fin.revPerm)) : v = v' := by
  rw [← rc_rc v, h, rc_rc]

private lemma symm_injective {n : ℕ} {v v' : Equiv.Perm (Fin n)} (h : v.symm = v'.symm) :
    v = v' := by
  rw [← Equiv.symm_symm v, h, Equiv.symm_symm]

/-! ### The injection on almost decomposable permutations

This is the map `f` of Linusson and Verkama (arXiv:2408.15075, Section 3) with the proof that it
is injective, keeps the inversion number and 1324-avoidance, and lands among the permutations with
at most two components. The four cases are tried in the order: first entry, entry `1`, last entry,
entry `n`. -/

/-- If every indecomposable 1324-avoider of length `n` with `k` inversions is almost decomposable,
the residual comparison holds for `(n, k)`. No bound on `k` is used here. -/
theorem card_le_of_almost_decomposable (n k : ℕ)
    (hAD : ∀ w : Equiv.Perm (Fin n), Avoids1324 w → inversions w = k → ¬ (∃ t : ℕ, 0 < t ∧ t < n ∧ ∀ i : Fin n, i.val < t ↔ (w i).val < t) →
      (∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < i.val → i.val < m → m ≤ j.val → w i < w j) ∨ (∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < (w i).val → (w i).val < m → m ≤ (w j).val → i < j) ∨ (∃ m : ℕ, 0 < m ∧ m + 1 < n ∧ ∀ i j : Fin n, i.val < m → m ≤ j.val → j.val + 1 < n → w i < w j) ∨ (∃ m : ℕ, 0 < m ∧ m + 1 < n ∧ ∀ i j : Fin n, (w i).val < m → m ≤ (w j).val → (w j).val + 1 < n → i < j)) :
    ({w : Equiv.Perm (Fin n) | Avoids1324 w ∧ inversions w = k ∧
        ¬ ∃ t : ℕ, 0 < t ∧ t < n ∧ ∀ i : Fin n, i.val < t ↔ (w i).val < t}).ncard ≤
      ({w : Equiv.Perm (Fin (n + 1)) | Avoids1324 w ∧ inversions w = k ∧
        ¬ ∃ t u : ℕ, 0 < t ∧ t < u ∧ u < n + 1 ∧
          (∀ i : Fin (n + 1), i.val < t ↔ (w i).val < t) ∧
          (∀ i : Fin (n + 1), i.val < u ↔ (w i).val < u)}).ncard := by
  classical
  have key : ∀ w : Equiv.Perm (Fin n), Avoids1324 w ∧ inversions w = k ∧ ¬ (∃ t : ℕ, 0 < t ∧ t < n ∧ ∀ i : Fin n, i.val < t ↔ (w i).val < t) →
      ∃ σ : Equiv.Perm (Fin (n + 1)), (Avoids1324 σ ∧ inversions σ = k ∧ ¬ (∃ t u : ℕ, 0 < t ∧ t < u ∧ u < n + 1 ∧ (∀ i : Fin (n + 1), i.val < t ↔ (σ i).val < t) ∧ (∀ i : Fin (n + 1), i.val < u ↔ (σ i).val < u))) ∧
        ((∃ t a : ℕ, (0 < t ∧ t + 1 < n ∧ t + 1 ≤ a ∧ (∀ i : Fin n, i.val = 0 → (w i).val = a) ∧ (∀ i : Fin n, 0 < i.val → i.val ≤ t → (w i).val < t) ∧ (∀ i : Fin n, t < i.val → t ≤ (w i).val)) ∧ (∀ s : ℕ, 0 < s → s < t → ∃ i : Fin n, 0 < i.val ∧ i.val ≤ s ∧ s ≤ (w i).val) ∧ ((∀ (i : Fin n) (j : Fin (n + 1)), i.val ≤ t → j.val = i.val → (σ j).val = (w i).val) ∧ (∀ j : Fin (n + 1), j.val = t + 1 → (σ j).val = t) ∧ (∀ (i : Fin n) (j : Fin (n + 1)), t < i.val → j.val = i.val + 1 → (σ j).val = if (w i).val + 1 = a then a + 1 else (w i).val + 1))) ∨ (¬ (∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < i.val → i.val < m → m ≤ j.val → w i < w j) ∧ (∃ t a : ℕ, (0 < t ∧ t + 1 < n ∧ t + 1 ≤ a ∧ (∀ i : Fin n, i.val = 0 → (w.symm i).val = a) ∧ (∀ i : Fin n, 0 < i.val → i.val ≤ t → (w.symm i).val < t) ∧ (∀ i : Fin n, t < i.val → t ≤ (w.symm i).val)) ∧ (∀ s : ℕ, 0 < s → s < t → ∃ i : Fin n, 0 < i.val ∧ i.val ≤ s ∧ s ≤ (w.symm i).val) ∧ ((∀ (i : Fin n) (j : Fin (n + 1)), i.val ≤ t → j.val = i.val → (σ.symm j).val = (w.symm i).val) ∧ (∀ j : Fin (n + 1), j.val = t + 1 → (σ.symm j).val = t) ∧ (∀ (i : Fin n) (j : Fin (n + 1)), t < i.val → j.val = i.val + 1 → (σ.symm j).val = if (w.symm i).val + 1 = a then a + 1 else (w.symm i).val + 1)))) ∨
          (¬ (∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < i.val → i.val < m → m ≤ j.val → w i < w j) ∧ ¬ (∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < (w i).val → (w i).val < m → m ≤ (w j).val → i < j) ∧ (∃ t a : ℕ, (0 < t ∧ t + 1 < n ∧ t + 1 ≤ a ∧ (∀ i : Fin n, i.val = 0 → (((Fin.revPerm.trans w).trans Fin.revPerm) i).val = a) ∧ (∀ i : Fin n, 0 < i.val → i.val ≤ t → (((Fin.revPerm.trans w).trans Fin.revPerm) i).val < t) ∧ (∀ i : Fin n, t < i.val → t ≤ (((Fin.revPerm.trans w).trans Fin.revPerm) i).val)) ∧ (∀ s : ℕ, 0 < s → s < t → ∃ i : Fin n, 0 < i.val ∧ i.val ≤ s ∧ s ≤ (((Fin.revPerm.trans w).trans Fin.revPerm) i).val) ∧ ((∀ (i : Fin n) (j : Fin (n + 1)), i.val ≤ t → j.val = i.val → (((Fin.revPerm.trans σ).trans Fin.revPerm) j).val = (((Fin.revPerm.trans w).trans Fin.revPerm) i).val) ∧ (∀ j : Fin (n + 1), j.val = t + 1 → (((Fin.revPerm.trans σ).trans Fin.revPerm) j).val = t) ∧ (∀ (i : Fin n) (j : Fin (n + 1)), t < i.val → j.val = i.val + 1 → (((Fin.revPerm.trans σ).trans Fin.revPerm) j).val = if (((Fin.revPerm.trans w).trans Fin.revPerm) i).val + 1 = a then a + 1 else (((Fin.revPerm.trans w).trans Fin.revPerm) i).val + 1)))) ∨
          (¬ (∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < i.val → i.val < m → m ≤ j.val → w i < w j) ∧ ¬ (∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < (w i).val → (w i).val < m → m ≤ (w j).val → i < j) ∧ ¬ (∃ m : ℕ, 0 < m ∧ m + 1 < n ∧ ∀ i j : Fin n, i.val < m → m ≤ j.val → j.val + 1 < n → w i < w j) ∧ (∃ t a : ℕ, (0 < t ∧ t + 1 < n ∧ t + 1 ≤ a ∧ (∀ i : Fin n, i.val = 0 → (((Fin.revPerm.trans w.symm).trans Fin.revPerm) i).val = a) ∧ (∀ i : Fin n, 0 < i.val → i.val ≤ t → (((Fin.revPerm.trans w.symm).trans Fin.revPerm) i).val < t) ∧ (∀ i : Fin n, t < i.val → t ≤ (((Fin.revPerm.trans w.symm).trans Fin.revPerm) i).val)) ∧ (∀ s : ℕ, 0 < s → s < t → ∃ i : Fin n, 0 < i.val ∧ i.val ≤ s ∧ s ≤ (((Fin.revPerm.trans w.symm).trans Fin.revPerm) i).val) ∧ ((∀ (i : Fin n) (j : Fin (n + 1)), i.val ≤ t → j.val = i.val → (((Fin.revPerm.trans σ.symm).trans Fin.revPerm) j).val = (((Fin.revPerm.trans w.symm).trans Fin.revPerm) i).val) ∧ (∀ j : Fin (n + 1), j.val = t + 1 → (((Fin.revPerm.trans σ.symm).trans Fin.revPerm) j).val = t) ∧ (∀ (i : Fin n) (j : Fin (n + 1)), t < i.val → j.val = i.val + 1 → (((Fin.revPerm.trans σ.symm).trans Fin.revPerm) j).val = if (((Fin.revPerm.trans w.symm).trans Fin.revPerm) i).val + 1 = a then a + 1 else (((Fin.revPerm.trans w.symm).trans Fin.revPerm) i).val + 1))))) := by
    rintro w ⟨hav, hk, hind⟩
    by_cases h1 : (∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < i.val → i.val < m → m ≤ j.val → w i < w j)
    · obtain ⟨σ, s1, s2, s3, s4⟩ := exists_image w hav hind h1
      exact ⟨σ, ⟨s1, s2.trans hk, s3⟩, Or.inl s4⟩
    by_cases h2 : (∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < (w i).val → (w i).val < m → m ≤ (w j).val → i < j)
    · obtain ⟨σ, s1, s2, s3, s4⟩ := exists_image w.symm ((avoids_symm w).2 hav)
        (fun h => hind ((indec_symm w).1 h)) ((d2_iff w).1 h2)
      refine ⟨σ.symm, ⟨(avoids_symm σ).2 s1, ?_, fun h => s3 ((two_cut_symm σ).1 h)⟩,
        Or.inr (Or.inl ⟨h1, s4⟩)⟩
      rw [inversions_symm, s2, inversions_symm, hk]
    by_cases h3 : (∃ m : ℕ, 0 < m ∧ m + 1 < n ∧ ∀ i j : Fin n, i.val < m → m ≤ j.val → j.val + 1 < n → w i < w j)
    · obtain ⟨σ, s1, s2, s3, s4⟩ := exists_image ((Fin.revPerm.trans w).trans Fin.revPerm) ((avoids_rc w).2 hav)
        (fun h => hind ((indec_rc w).1 h)) ((d3_iff w).1 h3)
      refine ⟨((Fin.revPerm.trans σ).trans Fin.revPerm), ⟨(avoids_rc σ).2 s1, ?_, fun h => s3 ((two_cut_rc σ).1 h)⟩,
        Or.inr (Or.inr (Or.inl ⟨h1, h2, ?_⟩))⟩
      · rw [inversions_rc, s2, inversions_rc, hk]
      · rw [rc_rc]
        exact s4
    · have h4 : (∃ m : ℕ, 0 < m ∧ m + 1 < n ∧ ∀ i j : Fin n, (w i).val < m → m ≤ (w j).val → (w j).val + 1 < n → i < j) := by
        rcases hAD w hav hk hind with h | h | h | h
        · exact absurd h h1
        · exact absurd h h2
        · exact absurd h h3
        · exact h
      have h4' : (∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < i.val → i.val < m → m ≤ j.val → ((Fin.revPerm.trans w.symm).trans Fin.revPerm) i < ((Fin.revPerm.trans w.symm).trans Fin.revPerm) j) := (d3_iff w.symm).1 ((d4_iff w).1 h4)
      obtain ⟨σ, s1, s2, s3, s4⟩ := exists_image ((Fin.revPerm.trans w.symm).trans Fin.revPerm)
        ((avoids_rc w.symm).2 ((avoids_symm w).2 hav))
        (fun h => hind ((indec_symm w).1 ((indec_rc w.symm).1 h))) h4'
      refine ⟨((Fin.revPerm.trans σ).trans Fin.revPerm).symm, ⟨(avoids_symm _).2 ((avoids_rc σ).2 s1), ?_,
        fun h => s3 ((two_cut_rc σ).1 ((two_cut_symm _).1 h))⟩,
        Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, ?_⟩))⟩
      · rw [inversions_symm, inversions_rc, s2, inversions_rc, inversions_symm, hk]
      · rw [Equiv.symm_symm, rc_rc]
        exact s4
  choose! f hf using key
  refine Set.ncard_le_ncard_of_injOn f (fun w hw => (hf w hw).1) ?_ (Set.toFinite _)
  intro w hw w' hw' heq
  have q := (hf w hw).2
  have q' := (hf w' hw').2
  rw [← heq] at q'
  rcases q with q | ⟨n1, q⟩ | ⟨n1, n2, q⟩ | ⟨n1, n2, n3, q⟩
  · rcases q' with q' | ⟨m1, q'⟩ | ⟨m1, m2, q'⟩ | ⟨m1, m2, m3, q'⟩
    · exact image_injective q q'
    · exact (cross_inverse q q').elim
    · have h := cross_rc q q'
      rw [rc_rc] at h
      exact absurd h m1
    · have h := cross_rc_inverse q q'
      rw [rc_rc, Equiv.symm_symm] at h
      exact absurd h m1
  · rcases q' with q' | ⟨m1, q'⟩ | ⟨m1, m2, q'⟩ | ⟨m1, m2, m3, q'⟩
    · exact (cross_inverse q' q).elim
    · exact symm_injective (image_injective q q')
    · have h := cross_rc_inverse q q'
      rw [rc_rc] at h
      exact absurd ((d2_iff w').2 h) m2
    · have h := cross_rc q q'
      rw [rc_rc] at h
      exact absurd ((d2_iff w').2 h) m2
  · rcases q' with q' | ⟨m1, q'⟩ | ⟨m1, m2, q'⟩ | ⟨m1, m2, m3, q'⟩
    · have h := cross_rc q' q
      rw [rc_rc] at h
      exact absurd h n1
    · have h := cross_rc_inverse q' q
      rw [rc_rc] at h
      exact absurd ((d2_iff w).2 h) n2
    · exact rc_injective (image_injective q q')
    · rw [← rc_symm (f w)] at q'
      exact (cross_inverse q q').elim
  · rcases q' with q' | ⟨m1, q'⟩ | ⟨m1, m2, q'⟩ | ⟨m1, m2, m3, q'⟩
    · have h := cross_rc_inverse q' q
      rw [rc_rc, Equiv.symm_symm] at h
      exact absurd h n1
    · have h := cross_rc q' q
      rw [rc_rc] at h
      exact absurd ((d2_iff w).2 h) n2
    · rw [← rc_symm (f w)] at q
      exact (cross_inverse q' q).elim
    · exact symm_injective (rc_injective (image_injective q q'))

/-- Linusson and Verkama, arXiv:2408.15075, Theorem 2.6: an indecomposable 1324-avoider of length
`n` with at most `2n - 7` inversions is almost decomposable. The four alternatives say that the
permutation becomes decomposable when its first entry, its entry `1`, its last entry or its entry
`n` is deleted. -/
def H1 : Prop :=
  ∀ (n : ℕ) (w : Equiv.Perm (Fin n)), Avoids1324 w → inversions w + 7 ≤ 2 * n →
    (¬ ∃ t : ℕ, 0 < t ∧ t < n ∧ ∀ i : Fin n, i.val < t ↔ (w i).val < t) →
    (∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < i.val → i.val < m → m ≤ j.val → w i < w j) ∨
    (∃ m : ℕ, 1 < m ∧ m < n ∧
      ∀ i j : Fin n, 0 < (w i).val → (w i).val < m → m ≤ (w j).val → i < j) ∨
    (∃ m : ℕ, 0 < m ∧ m + 1 < n ∧
      ∀ i j : Fin n, i.val < m → m ≤ j.val → j.val + 1 < n → w i < w j) ∨
    (∃ m : ℕ, 0 < m ∧ m + 1 < n ∧
      ∀ i j : Fin n, (w i).val < m → m ≤ (w j).val → (w j).val + 1 < n → i < j)

/-- The residual comparison in the range that Meng, arXiv:2609.06717v2, adds to the range of
Linusson and Verkama: `2n - 6 ≤ k ≤ 2n + 6`. -/
def H2 : Prop :=
  ∀ n k : ℕ, 1 ≤ n → 2 * n ≤ k + 6 → k ≤ 2 * n + 6 →
    ({w : Equiv.Perm (Fin n) | Avoids1324 w ∧ inversions w = k ∧
        ¬ ∃ t : ℕ, 0 < t ∧ t < n ∧ ∀ i : Fin n, i.val < t ↔ (w i).val < t}).ncard ≤
      ({w : Equiv.Perm (Fin (n + 1)) | Avoids1324 w ∧ inversions w = k ∧
        ¬ ∃ t u : ℕ, 0 < t ∧ t < u ∧ u < n + 1 ∧
          (∀ i : Fin (n + 1), i.val < t ↔ (w i).val < t) ∧
          (∀ i : Fin (n + 1), i.val < u ↔ (w i).val < u)}).ncard

/-- Below `2n - 6` the injection of Linusson and Verkama, proved above, turns the structure
theorem into the comparison; from `2n - 6` on the comparison is the second hypothesis. -/
theorem main : H1 → H2 → OMA.R_arxiv_2609_06717_R1.H1 := by
  intro h1 h2 n k hn hk
  by_cases hlow : k + 7 ≤ 2 * n
  · exact card_le_of_almost_decomposable n k
      (fun w hav hinv hind => h1 n w hav (by omega) hind)
  · exact h2 n k hn (by omega) hk

/-- The second hypothesis is the target on a smaller range, so it follows from the target. -/
theorem meng_range_of_target (h : OMA.R_arxiv_2609_06717_R1.H1) : H2 :=
  fun n k hn _ hk => h n k hn hk

end OMA.R_arxiv_2609_06717_R1_H1_R1
