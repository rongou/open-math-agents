import OMAReductions.R_arxiv_2609_06717_R1_H1_R1

/-!
# Reserving targets for the first two new inversion diagonals

This reduction isolates defects one and two of Meng, arXiv:2609.06717v2.
At any inversion number we can remove all almost decomposable sources and
keep the targets with a maximum in the first two positions or a last value
among the two smallest. This is the disjointness argument of Meng, Lemma 3.1.
The image also misses all residuals at the next length. We obtain both
numerical complement bounds, including the intersection correction that
is needed near the upper end of the fixed strip. See `complement_bounds`
and `of_residual_counts`.

The parent exports the cardinal inequality only under the assumption that
all sources are almost decomposable. Its auxiliary image lemmas are private.
We reproduce those lemmas here from the parent reduction, then refine the
counting argument to get a bound on just that subset with the four classes
excluded. The second hypothesis leaves the remaining eleven diagonals open.
At short lengths the reserved classes alone can be too small, so this
hypothesis retains all targets with at most two components.
-/

namespace OMA.R_arxiv_2609_06717_R1_H1_R1_H2_R1

open OMA.S_arxiv_2609_06717 OMA.R_arxiv_2609_06717_R1_H1_R1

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
    (hind : ¬ (∃ t : ℕ, 0 < t ∧ t < n ∧ ∀ i : Fin n, i.val < t ↔ (w i).val < t))
      (hD : (∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < i.val → i.val < m → m ≤ j.val → w i < w j)) :
    ∃ t a : ℕ, (0 < t ∧ t + 1 < n ∧ t + 1 ≤ a ∧ (∀ i : Fin n, i.val = 0 → (w i).val = a) ∧
      (∀ i : Fin n, 0 < i.val → i.val ≤ t → (w i).val < t) ∧ (∀ i : Fin n, t < i.val → t ≤ (w i).val)) ∧
      (∀ s : ℕ, 0 < s → s < t → ∃ i : Fin n, 0 < i.val ∧ i.val ≤ s ∧ s ≤ (w i).val) := by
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
    (hind : ¬ (∃ t : ℕ, 0 < t ∧ t < n ∧ ∀ i : Fin n, i.val < t ↔ (w i).val < t))
      (hD : (∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < i.val → i.val < m → m ≤ j.val → w i < w j)) :
    ∃ σ : Equiv.Perm (Fin (n + 1)), Avoids1324 σ ∧ inversions σ = inversions w ∧
      (¬ (∃ t u : ℕ, 0 < t ∧ t < u ∧ u < n + 1 ∧ (∀ i : Fin (n + 1), i.val < t ↔ (σ i).val < t) ∧
        (∀ i : Fin (n + 1), i.val < u ↔ (σ i).val < u))) ∧ (∃ t a : ℕ, (0 < t ∧ t + 1 < n ∧ t + 1 ≤ a ∧
        (∀ i : Fin n, i.val = 0 → (w i).val = a) ∧ (∀ i : Fin n, 0 < i.val → i.val ≤ t →
        (w i).val < t) ∧ (∀ i : Fin n, t < i.val → t ≤ (w i).val)) ∧ (∀ s : ℕ, 0 < s → s < t →
        ∃ i : Fin n, 0 < i.val ∧ i.val ≤ s ∧ s ≤ (w i).val) ∧ ((∀ (i : Fin n) (j : Fin (n + 1)),
        i.val ≤ t → j.val = i.val → (σ j).val = (w i).val) ∧ (∀ j : Fin (n + 1), j.val = t + 1 →
        (σ j).val = t) ∧ (∀ (i : Fin n) (j : Fin (n + 1)), t < i.val → j.val = i.val + 1 → (σ j).val =
        if (w i).val + 1 = a then a + 1 else (w i).val + 1))) := by
  obtain ⟨t, a, hW, hmin⟩ := structure_of_d1 w hind hD
  obtain ⟨σ, hS⟩ := exists_sigma hW
  exact ⟨σ, avoids_sigma hW hS hav, inversions_sigma hW hS, no_two_cuts hW hS hind,
    t, a, hW, hmin, hS⟩

/-! ### Injectivity -/

private lemma image_injective {n : ℕ} {w w' : Equiv.Perm (Fin n)}
    {σ : Equiv.Perm (Fin (n + 1))} (h : (∃ t a : ℕ, (0 < t ∧ t + 1 < n ∧ t + 1 ≤ a ∧
      (∀ i : Fin n, i.val = 0 → (w i).val = a) ∧ (∀ i : Fin n, 0 < i.val → i.val ≤ t → (w i).val < t) ∧
      (∀ i : Fin n, t < i.val → t ≤ (w i).val)) ∧ (∀ s : ℕ, 0 < s → s < t →
      ∃ i : Fin n, 0 < i.val ∧ i.val ≤ s ∧ s ≤ (w i).val) ∧ ((∀ (i : Fin n) (j : Fin (n + 1)),
      i.val ≤ t → j.val = i.val → (σ j).val = (w i).val) ∧ (∀ j : Fin (n + 1), j.val = t + 1 →
      (σ j).val = t) ∧ (∀ (i : Fin n) (j : Fin (n + 1)), t < i.val → j.val = i.val + 1 → (σ j).val =
      if (w i).val + 1 = a then a + 1 else (w i).val + 1))))
      (h' : (∃ t a : ℕ, (0 < t ∧ t + 1 < n ∧ t + 1 ≤ a ∧ (∀ i : Fin n, i.val = 0 → (w' i).val = a) ∧
      (∀ i : Fin n, 0 < i.val → i.val ≤ t → (w' i).val < t) ∧
      (∀ i : Fin n, t < i.val → t ≤ (w' i).val)) ∧ (∀ s : ℕ, 0 < s → s < t →
      ∃ i : Fin n, 0 < i.val ∧ i.val ≤ s ∧ s ≤ (w' i).val) ∧ ((∀ (i : Fin n) (j : Fin (n + 1)),
      i.val ≤ t → j.val = i.val → (σ j).val = (w' i).val) ∧ (∀ j : Fin (n + 1), j.val = t + 1 →
      (σ j).val = t) ∧ (∀ (i : Fin n) (j : Fin (n + 1)), t < i.val → j.val = i.val + 1 → (σ j).val =
      if (w' i).val + 1 = a then a + 1 else (w' i).val + 1)))) : w = w' := by
  obtain ⟨t, a, hW, hmin, hS⟩ := h
  obtain ⟨t', a', hW', hmin', hS'⟩ := h'
  have key : ∀ (v v' : Equiv.Perm (Fin n)) (t t' a a' : ℕ), (0 < t ∧ t + 1 < n ∧ t + 1 ≤ a ∧
      (∀ i : Fin n, i.val = 0 → (v i).val = a) ∧ (∀ i : Fin n, 0 < i.val → i.val ≤ t → (v i).val < t) ∧
      (∀ i : Fin n, t < i.val → t ≤ (v i).val)) → ((∀ (i : Fin n) (j : Fin (n + 1)), i.val ≤ t →
      j.val = i.val → (σ j).val = (v i).val) ∧ (∀ j : Fin (n + 1), j.val = t + 1 → (σ j).val = t) ∧
      (∀ (i : Fin n) (j : Fin (n + 1)), t < i.val → j.val = i.val + 1 → (σ j).val = if (v i).val + 1 =
      a then a + 1 else (v i).val + 1)) →
      (∀ s : ℕ, 0 < s → s < t' → ∃ i : Fin n, 0 < i.val ∧ i.val ≤ s ∧ s ≤ (v' i).val) →
        ((∀ (i : Fin n) (j : Fin (n + 1)), i.val ≤ t' → j.val = i.val → (σ j).val = (v' i).val) ∧
        (∀ j : Fin (n + 1), j.val = t' + 1 → (σ j).val = t') ∧ (∀ (i : Fin n) (j : Fin (n + 1)),
        t' < i.val → j.val = i.val + 1 → (σ j).val = if (v' i).val + 1 = a' then a' +
        1 else (v' i).val + 1)) → ¬ t < t' := by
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
    {σ : Equiv.Perm (Fin (n + 1))} (h : (∃ t a : ℕ, (0 < t ∧ t + 1 < n ∧ t + 1 ≤ a ∧
      (∀ i : Fin n, i.val = 0 → (w i).val = a) ∧ (∀ i : Fin n, 0 < i.val → i.val ≤ t → (w i).val < t) ∧
      (∀ i : Fin n, t < i.val → t ≤ (w i).val)) ∧ (∀ s : ℕ, 0 < s → s < t →
      ∃ i : Fin n, 0 < i.val ∧ i.val ≤ s ∧ s ≤ (w i).val) ∧ ((∀ (i : Fin n) (j : Fin (n + 1)),
      i.val ≤ t → j.val = i.val → (σ j).val = (w i).val) ∧ (∀ j : Fin (n + 1), j.val = t + 1 →
      (σ j).val = t) ∧ (∀ (i : Fin n) (j : Fin (n + 1)), t < i.val → j.val = i.val + 1 → (σ j).val =
      if (w i).val + 1 = a then a + 1 else (w i).val + 1))))
      (h' : (∃ t a : ℕ, (0 < t ∧ t + 1 < n ∧ t + 1 ≤ a ∧ (∀ i : Fin n, i.val = 0 → (w' i).val = a) ∧
      (∀ i : Fin n, 0 < i.val → i.val ≤ t → (w' i).val < t) ∧
      (∀ i : Fin n, t < i.val → t ≤ (w' i).val)) ∧ (∀ s : ℕ, 0 < s → s < t →
      ∃ i : Fin n, 0 < i.val ∧ i.val ≤ s ∧ s ≤ (w' i).val) ∧ ((∀ (i : Fin n) (j : Fin (n + 1)),
      i.val ≤ t → j.val = i.val → (σ.symm j).val = (w' i).val) ∧ (∀ j : Fin (n + 1), j.val = t + 1 →
      (σ.symm j).val = t) ∧ (∀ (i : Fin n) (j : Fin (n + 1)), t < i.val → j.val = i.val + 1 →
      (σ.symm j).val = if (w' i).val + 1 = a then a + 1 else (w' i).val + 1)))) : False := by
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
    {σ : Equiv.Perm (Fin (n + 1))} (h : (∃ t a : ℕ, (0 < t ∧ t + 1 < n ∧ t + 1 ≤ a ∧
      (∀ i : Fin n, i.val = 0 → (w i).val = a) ∧ (∀ i : Fin n, 0 < i.val → i.val ≤ t → (w i).val < t) ∧
      (∀ i : Fin n, t < i.val → t ≤ (w i).val)) ∧ (∀ s : ℕ, 0 < s → s < t →
      ∃ i : Fin n, 0 < i.val ∧ i.val ≤ s ∧ s ≤ (w i).val) ∧ ((∀ (i : Fin n) (j : Fin (n + 1)),
      i.val ≤ t → j.val = i.val → (σ j).val = (w i).val) ∧ (∀ j : Fin (n + 1), j.val = t + 1 →
      (σ j).val = t) ∧ (∀ (i : Fin n) (j : Fin (n + 1)), t < i.val → j.val = i.val + 1 → (σ j).val =
      if (w i).val + 1 = a then a + 1 else (w i).val + 1))))
      (h' : (∃ t a : ℕ, (0 < t ∧ t + 1 < n ∧ t + 1 ≤ a ∧ (∀ i : Fin n, i.val = 0 → (w' i).val = a) ∧
      (∀ i : Fin n, 0 < i.val → i.val ≤ t → (w' i).val < t) ∧
      (∀ i : Fin n, t < i.val → t ≤ (w' i).val)) ∧ (∀ s : ℕ, 0 < s → s < t →
      ∃ i : Fin n, 0 < i.val ∧ i.val ≤ s ∧ s ≤ (w' i).val) ∧ ((∀ (i : Fin n) (j : Fin (n + 1)),
      i.val ≤ t → j.val = i.val → (((Fin.revPerm.trans σ).trans Fin.revPerm) j).val = (w' i).val) ∧
      (∀ j : Fin (n + 1), j.val = t + 1 → (((Fin.revPerm.trans σ).trans Fin.revPerm) j).val = t) ∧
      (∀ (i : Fin n) (j : Fin (n + 1)), t < i.val → j.val = i.val + 1 →
      (((Fin.revPerm.trans σ).trans Fin.revPerm) j).val = if (w' i).val + 1 = a then a +
      1 else (w' i).val + 1)))) : (∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < i.val → i.val < m →
      m ≤ j.val → ((Fin.revPerm.trans w').trans Fin.revPerm) i <
      ((Fin.revPerm.trans w').trans Fin.revPerm) j) := by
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
  have key : ∀ x : Fin n, (0 < x.val → x.val ≤ t →
      (((Fin.revPerm.trans w').trans Fin.revPerm) x).val < t) ∧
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
    {σ : Equiv.Perm (Fin (n + 1))} (h : (∃ t a : ℕ, (0 < t ∧ t + 1 < n ∧ t + 1 ≤ a ∧
      (∀ i : Fin n, i.val = 0 → (w i).val = a) ∧ (∀ i : Fin n, 0 < i.val → i.val ≤ t → (w i).val < t) ∧
      (∀ i : Fin n, t < i.val → t ≤ (w i).val)) ∧ (∀ s : ℕ, 0 < s → s < t →
      ∃ i : Fin n, 0 < i.val ∧ i.val ≤ s ∧ s ≤ (w i).val) ∧ ((∀ (i : Fin n) (j : Fin (n + 1)),
      i.val ≤ t → j.val = i.val → (σ j).val = (w i).val) ∧ (∀ j : Fin (n + 1), j.val = t + 1 →
      (σ j).val = t) ∧ (∀ (i : Fin n) (j : Fin (n + 1)), t < i.val → j.val = i.val + 1 → (σ j).val =
      if (w i).val + 1 = a then a + 1 else (w i).val + 1))))
      (h' : (∃ t a : ℕ, (0 < t ∧ t + 1 < n ∧ t + 1 ≤ a ∧ (∀ i : Fin n, i.val = 0 → (w' i).val = a) ∧
      (∀ i : Fin n, 0 < i.val → i.val ≤ t → (w' i).val < t) ∧
      (∀ i : Fin n, t < i.val → t ≤ (w' i).val)) ∧ (∀ s : ℕ, 0 < s → s < t →
      ∃ i : Fin n, 0 < i.val ∧ i.val ≤ s ∧ s ≤ (w' i).val) ∧ ((∀ (i : Fin n) (j : Fin (n + 1)),
      i.val ≤ t → j.val = i.val → (((Fin.revPerm.trans σ.symm).trans Fin.revPerm) j).val = (w' i).val) ∧
      (∀ j : Fin (n + 1), j.val = t + 1 → (((Fin.revPerm.trans σ.symm).trans Fin.revPerm) j).val = t) ∧
      (∀ (i : Fin n) (j : Fin (n + 1)), t < i.val → j.val = i.val + 1 →
      (((Fin.revPerm.trans σ.symm).trans Fin.revPerm) j).val = if (w' i).val + 1 = a then a +
      1 else (w' i).val + 1)))) :
    (∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < i.val → i.val < m → m ≤ j.val →
      ((Fin.revPerm.trans w').trans Fin.revPerm).symm i <
      ((Fin.revPerm.trans w').trans Fin.revPerm).symm j) := by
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
  have key : ∀ x : Fin n, (0 < x.val → x.val ≤ t →
      (((Fin.revPerm.trans w').trans Fin.revPerm).symm x).val < t) ∧
      (t < x.val → t ≤ (((Fin.revPerm.trans w').trans Fin.revPerm).symm x).val) := by
    intro x
    have hxn := x.isLt
    obtain ⟨y, hy⟩ : ∃ y : Fin n, ((Fin.revPerm.trans w').trans Fin.revPerm) y = x :=
        ⟨((Fin.revPerm.trans w').trans Fin.revPerm).symm x, Equiv.apply_symm_apply _ x⟩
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

private lemma rc_injective {n : ℕ} {v v' : Equiv.Perm (Fin n)} (h :
    ((Fin.revPerm.trans v).trans Fin.revPerm) = ((Fin.revPerm.trans v').trans Fin.revPerm)) : v = v' :=
    by
  rw [← rc_rc v, h, rc_rc]

private lemma symm_injective {n : ℕ} {v v' : Equiv.Perm (Fin n)} (h : v.symm = v'.symm) :
    v = v' := by
  rw [← Equiv.symm_symm v, h, Equiv.symm_symm]

/-! ### Four classes missed by the almost decomposable injection

We use zero-based indices. The four classes have the maximum in one of the first
two positions, or one of the two smallest values at the end. Inversion exchanges
these two tests. For a reversed image there is one more issue. If the first
value of the unreversed source is its maximum, deleting the minimum of the
reversed source already gives a cut. Thus an earlier branch would have applied.
-/

private lemma reserved_symm {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (h : (∃ i : Fin (n + 1), (i.val ≤ 1 ∧ (σ i).val = n) ∨
      (i.val = n ∧ (σ i).val ≤ 1))) : (∃ i : Fin (n + 1), (i.val ≤ 1 ∧ (σ.symm i).val = n) ∨
      (i.val = n ∧ (σ.symm i).val ≤ 1)) := by
  obtain ⟨i, hi⟩ := h
  refine ⟨σ i, ?_⟩
  rw [Equiv.symm_apply_apply]
  rcases hi with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Or.inr ⟨h₂, h₁⟩
  · exact Or.inl ⟨h₂, h₁⟩

private lemma not_reserved {n : ℕ} {w : Equiv.Perm (Fin n)}
    {σ : Equiv.Perm (Fin (n + 1))} (h : (∃ t a : ℕ, (0 < t ∧ t + 1 < n ∧ t + 1 ≤ a ∧
      (∀ i : Fin n, i.val = 0 → (w i).val = a) ∧ (∀ i : Fin n, 0 < i.val → i.val ≤ t → (w i).val < t) ∧
      (∀ i : Fin n, t < i.val → t ≤ (w i).val)) ∧ (∀ s : ℕ, 0 < s → s < t →
      ∃ i : Fin n, 0 < i.val ∧ i.val ≤ s ∧ s ≤ (w i).val) ∧ ((∀ (i : Fin n) (j : Fin (n + 1)),
      i.val ≤ t → j.val = i.val → (σ j).val = (w i).val) ∧ (∀ j : Fin (n + 1), j.val = t + 1 →
      (σ j).val = t) ∧ (∀ (i : Fin n) (j : Fin (n + 1)), t < i.val → j.val = i.val + 1 → (σ j).val =
      if (w i).val + 1 = a then a + 1 else (w i).val + 1)))) : ¬ (∃ i : Fin (n + 1), (i.val ≤ 1 ∧
      (σ i).val = n) ∨ (i.val = n ∧ (σ i).val ≤ 1)) := by
  obtain ⟨t, a, hW, -, hS⟩ := h
  have ht := hW.1
  have htn := hW.2.1
  have han := a_lt hW
  rintro ⟨i, hi⟩
  have hclass := sigma_class hW hS i
  omega

private lemma not_reserved_rc {n : ℕ} {w : Equiv.Perm (Fin n)}
    {σ : Equiv.Perm (Fin (n + 1))} (h : (∃ t a : ℕ, (0 < t ∧ t + 1 < n ∧ t + 1 ≤ a ∧
      (∀ i : Fin n, i.val = 0 → (((Fin.revPerm.trans w).trans Fin.revPerm) i).val = a) ∧
      (∀ i : Fin n, 0 < i.val → i.val ≤ t → (((Fin.revPerm.trans w).trans Fin.revPerm) i).val < t) ∧
      (∀ i : Fin n, t < i.val → t ≤ (((Fin.revPerm.trans w).trans Fin.revPerm) i).val)) ∧
      (∀ s : ℕ, 0 < s → s < t → ∃ i : Fin n, 0 < i.val ∧ i.val ≤ s ∧
      s ≤ (((Fin.revPerm.trans w).trans Fin.revPerm) i).val) ∧ ((∀ (i : Fin n) (j : Fin (n + 1)),
      i.val ≤ t → j.val = i.val → (((Fin.revPerm.trans σ).trans Fin.revPerm) j).val =
      (((Fin.revPerm.trans w).trans Fin.revPerm) i).val) ∧ (∀ j : Fin (n + 1), j.val = t + 1 →
      (((Fin.revPerm.trans σ).trans Fin.revPerm) j).val = t) ∧ (∀ (i : Fin n) (j : Fin (n + 1)),
      t < i.val → j.val = i.val + 1 → (((Fin.revPerm.trans σ).trans Fin.revPerm) j).val =
      if (((Fin.revPerm.trans w).trans Fin.revPerm) i).val + 1 = a then a +
      1 else (((Fin.revPerm.trans w).trans Fin.revPerm) i).val + 1))))
    (h₂ : ¬ (∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < (w i).val → (w i).val < m → m ≤ (w j).val →
      i < j)) : ¬ (∃ i : Fin (n + 1), (i.val ≤ 1 ∧ (σ i).val = n) ∨ (i.val = n ∧ (σ i).val ≤ 1)) := by
  obtain ⟨t, a, hW, -, hS⟩ := h
  have ht := hW.1
  have htn := hW.2.1
  have han := a_lt hW
  rintro ⟨j, hj⟩
  have hclass := sigma_class hW hS j.rev
  rw [rc_apply, Fin.rev_rev, Fin.val_rev, Fin.val_rev] at hclass
  have hjn := (σ j).isLt
  have ha : a + 1 = n := by omega
  have key : ∀ i : Fin n,
      (i.val + 1 = n → (w i).val = 0) ∧
      (i.val + 1 < n → n ≤ i.val + 1 + t → n ≤ (w i).val + t) ∧
      (i.val + 1 + t < n → (w i).val + t < n) := by
    intro i
    have h0 := hW.2.2.2.1 i.rev
    have h1 := hW.2.2.2.2.1 i.rev
    have h2 := hW.2.2.2.2.2 i.rev
    simp only [rc_apply, Fin.rev_rev, Fin.val_rev] at h0 h1 h2
    have hv := (w i).isLt
    omega
  apply h₂
  refine ⟨n - t, by omega, by omega, ?_⟩
  intro i l hi hi' hl
  have hki := key i
  have hkl := key l
  have hin := i.isLt
  have hln := l.isLt
  rw [Fin.lt_def]
  omega

/-- In a direct image, deleting the first entry exposes a cut. After
transport by the symmetries, the corresponding extremal deletion exposes
a cut in each of the other three cases. This also keeps every residual at
the new length available, even when it misses all four elementary classes. -/
private lemma image_has_cut {n : ℕ} {w : Equiv.Perm (Fin n)}
    {σ : Equiv.Perm (Fin (n + 1))} (h : (∃ t a : ℕ, (0 < t ∧ t + 1 < n ∧ t + 1 ≤ a ∧
      (∀ i : Fin n, i.val = 0 → (w i).val = a) ∧ (∀ i : Fin n, 0 < i.val → i.val ≤ t → (w i).val < t) ∧
      (∀ i : Fin n, t < i.val → t ≤ (w i).val)) ∧ (∀ s : ℕ, 0 < s → s < t →
      ∃ i : Fin n, 0 < i.val ∧ i.val ≤ s ∧ s ≤ (w i).val) ∧ ((∀ (i : Fin n) (j : Fin (n + 1)),
      i.val ≤ t → j.val = i.val → (σ j).val = (w i).val) ∧ (∀ j : Fin (n + 1), j.val = t + 1 →
      (σ j).val = t) ∧ (∀ (i : Fin n) (j : Fin (n + 1)), t < i.val → j.val = i.val + 1 → (σ j).val =
      if (w i).val + 1 = a then a + 1 else (w i).val + 1)))) : (∃ m : ℕ, 1 < m ∧ m < (n + 1) ∧
      ∀ i j : Fin (n + 1), 0 < i.val → i.val < m → m ≤ j.val → σ i < σ j) := by
  obtain ⟨t,a,hW,-,hS⟩ := h
  have ht := hW.1
  have htn := hW.2.1
  refine ⟨t + 1, by omega, by omega, ?_⟩
  intro i j hi hi' hj
  have := sigma_class hW hS i
  have := sigma_class hW hS j
  omega

/-! ### Counting on the two disjoint parts -/

/-- The map of Linusson and Verkama lands outside the four classes and
exposes a cut upon an extremal deletion, with no restriction on the inversion number. -/
theorem almost_bound (n k : ℕ) :
    ({w : Equiv.Perm (Fin n) | (Avoids1324 w ∧ inversions w = k ∧ ¬ (∃ t : ℕ, 0 < t ∧ t < n ∧
      ∀ i : Fin n, i.val < t ↔ (w i).val < t)) ∧
      ((∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < i.val → i.val < m → m ≤ j.val → w i < w j) ∨
        (∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < (w i).val → (w i).val < m → m ≤ (w j).val →
          i < j) ∨
        (∃ m : ℕ, 0 < m ∧ m + 1 < n ∧ ∀ i j : Fin n, i.val < m → m ≤ j.val → j.val + 1 < n →
          w i < w j) ∨
        (∃ m : ℕ, 0 < m ∧ m + 1 < n ∧ ∀ i j : Fin n, (w i).val < m → m ≤ (w j).val → (w j).val + 1 < n →
          i < j))}).ncard ≤ ({w : Equiv.Perm (Fin (n + 1)) | (Avoids1324 w ∧ inversions w = k ∧
          ¬ (∃ t u : ℕ, 0 < t ∧ t < u ∧ u < n + 1 ∧ (∀ i : Fin (n + 1), i.val < t ↔ (w i).val < t) ∧
          (∀ i : Fin (n + 1), i.val < u ↔ (w i).val < u))) ∧
      ¬ (∃ i : Fin (n + 1), (i.val ≤ 1 ∧ (w i).val = n) ∨ (i.val = n ∧ (w i).val ≤ 1)) ∧
      ((∃ m : ℕ, 1 < m ∧ m < (n + 1) ∧ ∀ i j : Fin (n + 1), 0 < i.val → i.val < m → m ≤ j.val →
        w i < w j) ∨
        (∃ m : ℕ, 1 < m ∧ m < (n + 1) ∧ ∀ i j : Fin (n + 1), 0 < (w i).val → (w i).val < m →
          m ≤ (w j).val → i < j) ∨
        (∃ m : ℕ, 0 < m ∧ m + 1 < (n + 1) ∧ ∀ i j : Fin (n + 1), i.val < m → m ≤ j.val →
          j.val + 1 < (n + 1) → w i < w j) ∨
        (∃ m : ℕ, 0 < m ∧ m + 1 < (n + 1) ∧ ∀ i j : Fin (n + 1), (w i).val < m → m ≤ (w j).val →
          (w j).val + 1 < (n + 1) → i < j))}).ncard := by

  classical
  have key : ∀ w : Equiv.Perm (Fin n), (Avoids1324 w ∧ inversions w = k ∧ ¬ (∃ t : ℕ, 0 < t ∧ t < n ∧
      ∀ i : Fin n, i.val < t ↔ (w i).val < t)) ∧ ((∃ m : ℕ, 1 < m ∧ m < n ∧
      ∀ i j : Fin n, 0 < i.val → i.val < m → m ≤ j.val → w i < w j) ∨
        (∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < (w i).val → (w i).val < m → m ≤ (w j).val →
          i < j) ∨
        (∃ m : ℕ, 0 < m ∧ m + 1 < n ∧ ∀ i j : Fin n, i.val < m → m ≤ j.val → j.val + 1 < n →
          w i < w j) ∨
        (∃ m : ℕ, 0 < m ∧ m + 1 < n ∧ ∀ i j : Fin n, (w i).val < m → m ≤ (w j).val → (w j).val + 1 < n →
          i < j)) →
      ∃ σ : Equiv.Perm (Fin (n + 1)), (Avoids1324 σ ∧ inversions σ = k ∧
        ¬ (∃ t u : ℕ, 0 < t ∧ t < u ∧ u < n + 1 ∧ (∀ i : Fin (n + 1), i.val < t ↔ (σ i).val < t) ∧
        (∀ i : Fin (n + 1), i.val < u ↔ (σ i).val < u))) ∧
        ((∃ t a : ℕ, (0 < t ∧ t + 1 < n ∧ t + 1 ≤ a ∧ (∀ i : Fin n, i.val = 0 → (w i).val = a) ∧
          (∀ i : Fin n, 0 < i.val → i.val ≤ t → (w i).val < t) ∧
          (∀ i : Fin n, t < i.val → t ≤ (w i).val)) ∧ (∀ s : ℕ, 0 < s → s < t →
          ∃ i : Fin n, 0 < i.val ∧ i.val ≤ s ∧ s ≤ (w i).val) ∧ ((∀ (i : Fin n) (j : Fin (n + 1)),
          i.val ≤ t → j.val = i.val → (σ j).val = (w i).val) ∧ (∀ j : Fin (n + 1), j.val = t + 1 →
          (σ j).val = t) ∧ (∀ (i : Fin n) (j : Fin (n + 1)), t < i.val → j.val = i.val + 1 → (σ j).val =
          if (w i).val + 1 = a then a + 1 else (w i).val + 1))) ∨ (¬ (∃ m : ℕ, 1 < m ∧ m < n ∧
          ∀ i j : Fin n, 0 < i.val → i.val < m → m ≤ j.val → w i < w j) ∧
          (∃ t a : ℕ, (0 < t ∧ t + 1 < n ∧ t + 1 ≤ a ∧ (∀ i : Fin n, i.val = 0 → (w.symm i).val = a) ∧
          (∀ i : Fin n, 0 < i.val → i.val ≤ t → (w.symm i).val < t) ∧
          (∀ i : Fin n, t < i.val → t ≤ (w.symm i).val)) ∧ (∀ s : ℕ, 0 < s → s < t →
          ∃ i : Fin n, 0 < i.val ∧ i.val ≤ s ∧ s ≤ (w.symm i).val) ∧ ((∀ (i : Fin n) (j : Fin (n + 1)),
          i.val ≤ t → j.val = i.val → (σ.symm j).val = (w.symm i).val) ∧ (∀ j : Fin (n + 1),
          j.val = t + 1 → (σ.symm j).val = t) ∧ (∀ (i : Fin n) (j : Fin (n + 1)), t < i.val →
          j.val = i.val + 1 → (σ.symm j).val = if (w.symm i).val + 1 = a then a +
          1 else (w.symm i).val + 1)))) ∨
          (¬ (∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < i.val → i.val < m → m ≤ j.val → w i < w j) ∧
            ¬ (∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < (w i).val → (w i).val < m → m ≤ (w j).val →
            i < j) ∧ (∃ t a : ℕ, (0 < t ∧ t + 1 < n ∧ t + 1 ≤ a ∧
            (∀ i : Fin n, i.val = 0 → (((Fin.revPerm.trans w).trans Fin.revPerm) i).val = a) ∧
            (∀ i : Fin n, 0 < i.val → i.val ≤ t →
            (((Fin.revPerm.trans w).trans Fin.revPerm) i).val < t) ∧
            (∀ i : Fin n, t < i.val → t ≤ (((Fin.revPerm.trans w).trans Fin.revPerm) i).val)) ∧
            (∀ s : ℕ, 0 < s → s < t → ∃ i : Fin n, 0 < i.val ∧ i.val ≤ s ∧
            s ≤ (((Fin.revPerm.trans w).trans Fin.revPerm) i).val) ∧ ((∀ (i : Fin n) (j : Fin (n + 1)),
            i.val ≤ t → j.val = i.val → (((Fin.revPerm.trans σ).trans Fin.revPerm) j).val =
            (((Fin.revPerm.trans w).trans Fin.revPerm) i).val) ∧ (∀ j : Fin (n + 1), j.val = t + 1 →
            (((Fin.revPerm.trans σ).trans Fin.revPerm) j).val = t) ∧ (∀ (i : Fin n) (j : Fin (n + 1)),
            t < i.val → j.val = i.val + 1 → (((Fin.revPerm.trans σ).trans Fin.revPerm) j).val =
            if (((Fin.revPerm.trans w).trans Fin.revPerm) i).val + 1 = a then a +
            1 else (((Fin.revPerm.trans w).trans Fin.revPerm) i).val + 1)))) ∨
          (¬ (∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < i.val → i.val < m → m ≤ j.val → w i < w j) ∧
            ¬ (∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < (w i).val → (w i).val < m → m ≤ (w j).val →
            i < j) ∧ ¬ (∃ m : ℕ, 0 < m ∧ m + 1 < n ∧ ∀ i j : Fin n, i.val < m → m ≤ j.val →
            j.val + 1 < n → w i < w j) ∧ (∃ t a : ℕ, (0 < t ∧ t + 1 < n ∧ t + 1 ≤ a ∧
            (∀ i : Fin n, i.val = 0 → (((Fin.revPerm.trans w.symm).trans Fin.revPerm) i).val = a) ∧
            (∀ i : Fin n, 0 < i.val → i.val ≤ t →
            (((Fin.revPerm.trans w.symm).trans Fin.revPerm) i).val < t) ∧
            (∀ i : Fin n, t < i.val → t ≤ (((Fin.revPerm.trans w.symm).trans Fin.revPerm) i).val)) ∧
            (∀ s : ℕ, 0 < s → s < t → ∃ i : Fin n, 0 < i.val ∧ i.val ≤ s ∧
            s ≤ (((Fin.revPerm.trans w.symm).trans Fin.revPerm) i).val) ∧
            ((∀ (i : Fin n) (j : Fin (n + 1)), i.val ≤ t → j.val = i.val →
            (((Fin.revPerm.trans σ.symm).trans Fin.revPerm) j).val =
            (((Fin.revPerm.trans w.symm).trans Fin.revPerm) i).val) ∧ (∀ j : Fin (n + 1),
            j.val = t + 1 → (((Fin.revPerm.trans σ.symm).trans Fin.revPerm) j).val = t) ∧
            (∀ (i : Fin n) (j : Fin (n + 1)), t < i.val → j.val = i.val + 1 →
            (((Fin.revPerm.trans σ.symm).trans Fin.revPerm) j).val =
            if (((Fin.revPerm.trans w.symm).trans Fin.revPerm) i).val + 1 = a then a +
            1 else (((Fin.revPerm.trans w.symm).trans Fin.revPerm) i).val + 1))))) := by
    rintro w ⟨⟨hav, hk, hind⟩, hAD⟩
    by_cases h1 : (∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < i.val → i.val < m → m ≤ j.val →
      w i < w j)
    · obtain ⟨σ, s1, s2, s3, s4⟩ := exists_image w hav hind h1
      exact ⟨σ, ⟨s1, s2.trans hk, s3⟩, Or.inl s4⟩
    by_cases h2 : (∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < (w i).val → (w i).val < m →
      m ≤ (w j).val → i < j)
    · obtain ⟨σ, s1, s2, s3, s4⟩ := exists_image w.symm ((avoids_symm w).2 hav)
        (fun h => hind ((indec_symm w).1 h)) ((d2_iff w).1 h2)
      refine ⟨σ.symm, ⟨(avoids_symm σ).2 s1, ?_, fun h => s3 ((two_cut_symm σ).1 h)⟩,
        Or.inr (Or.inl ⟨h1, s4⟩)⟩
      rw [inversions_symm, s2, inversions_symm, hk]
    by_cases h3 : (∃ m : ℕ, 0 < m ∧ m + 1 < n ∧ ∀ i j : Fin n, i.val < m → m ≤ j.val → j.val + 1 < n →
      w i < w j)
    · obtain ⟨σ, s1, s2, s3, s4⟩ :=
      exists_image ((Fin.revPerm.trans w).trans Fin.revPerm) ((avoids_rc w).2 hav)
        (fun h => hind ((indec_rc w).1 h)) ((d3_iff w).1 h3)
      refine ⟨((Fin.revPerm.trans σ).trans Fin.revPerm), ⟨(avoids_rc σ).2 s1, ?_,
        fun h => s3 ((two_cut_rc σ).1 h)⟩,
        Or.inr (Or.inr (Or.inl ⟨h1, h2, ?_⟩))⟩
      · rw [inversions_rc, s2, inversions_rc, hk]
      · rw [rc_rc]
        exact s4
    · have h4 : (∃ m : ℕ, 0 < m ∧ m + 1 < n ∧ ∀ i j : Fin n, (w i).val < m → m ≤ (w j).val → (w j).val +
      1 < n → i < j) := by
        rcases hAD with h | h | h | h
        · exact absurd h h1
        · exact absurd h h2
        · exact absurd h h3
        · exact h
      have h4' : (∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < i.val → i.val < m → m ≤ j.val →
          ((Fin.revPerm.trans w.symm).trans Fin.revPerm) i <
          ((Fin.revPerm.trans w.symm).trans Fin.revPerm) j) := (d3_iff w.symm).1 ((d4_iff w).1 h4)
      obtain ⟨σ, s1, s2, s3, s4⟩ := exists_image ((Fin.revPerm.trans w.symm).trans Fin.revPerm)
        ((avoids_rc w.symm).2 ((avoids_symm w).2 hav))
        (fun h => hind ((indec_symm w).1 ((indec_rc w.symm).1 h))) h4'
      refine ⟨((Fin.revPerm.trans σ).trans Fin.revPerm).symm, ⟨(avoids_symm _).2 ((avoids_rc σ).2 s1),
        ?_,
        fun h => s3 ((two_cut_rc σ).1 ((two_cut_symm _).1 h))⟩,
        Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, ?_⟩))⟩
      · rw [inversions_symm, inversions_rc, s2, inversions_rc, inversions_symm, hk]
      · rw [Equiv.symm_symm, rc_rc]
        exact s4
  choose! f hf using key
  refine Set.ncard_le_ncard_of_injOn f ?_ ?_ (Set.toFinite _)
  · intro w hw
    refine ⟨(hf w hw).1, ?_, ?_⟩
    · intro hres
      rcases (hf w hw).2 with h | ⟨-, h⟩ | ⟨-, h₂, h⟩ | ⟨h₁, -, -, h⟩
      · exact not_reserved h hres
      · exact not_reserved h (reserved_symm _ hres)
      · exact not_reserved_rc h h₂ hres
      · exact not_reserved_rc h (fun h' => h₁ (by
          have h'' := (d2_iff w.symm).1 h'
          rwa [Equiv.symm_symm] at h'')) (reserved_symm _ hres)
    · rcases (hf w hw).2 with h | ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨-, -, -, h⟩
      · exact Or.inl (image_has_cut h)
      · exact Or.inr (Or.inl ((d2_iff _).2 (image_has_cut h)))
      · exact Or.inr (Or.inr (Or.inl ((d3_iff _).2 (image_has_cut h))))
      · exact Or.inr (Or.inr (Or.inr ((d4_iff _).2 ((d3_iff _).2 (image_has_cut h)))))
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

/-- A bound for the residual sources by the unused targets suffices at
any length and inversion number. -/
theorem add_almost_full (n k : ℕ)
    (h : ({w : Equiv.Perm (Fin n) | (Avoids1324 w ∧ inversions w = k ∧ ¬ (∃ t : ℕ, 0 < t ∧ t < n ∧
      ∀ i : Fin n, i.val < t ↔ (w i).val < t)) ∧
      ¬ ((∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < i.val → i.val < m → m ≤ j.val → w i < w j) ∨
        (∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < (w i).val → (w i).val < m → m ≤ (w j).val →
          i < j) ∨
        (∃ m : ℕ, 0 < m ∧ m + 1 < n ∧ ∀ i j : Fin n, i.val < m → m ≤ j.val → j.val + 1 < n →
          w i < w j) ∨
        (∃ m : ℕ, 0 < m ∧ m + 1 < n ∧ ∀ i j : Fin n, (w i).val < m → m ≤ (w j).val → (w j).val + 1 < n →
          i < j))}).ncard ≤ ({w : Equiv.Perm (Fin (n + 1)) | (Avoids1324 w ∧ inversions w = k ∧
          ¬ (∃ t u : ℕ, 0 < t ∧ t < u ∧ u < n + 1 ∧ (∀ i : Fin (n + 1), i.val < t ↔ (w i).val < t) ∧
          (∀ i : Fin (n + 1), i.val < u ↔ (w i).val < u))) ∧
      ((∃ i : Fin (n + 1), (i.val ≤ 1 ∧ (w i).val = n) ∨ (i.val = n ∧ (w i).val ≤ 1)) ∨
        ¬ ((∃ m : ℕ, 1 < m ∧ m < (n + 1) ∧ ∀ i j : Fin (n + 1), 0 < i.val → i.val < m → m ≤ j.val →
          w i < w j) ∨
        (∃ m : ℕ, 1 < m ∧ m < (n + 1) ∧ ∀ i j : Fin (n + 1), 0 < (w i).val → (w i).val < m →
          m ≤ (w j).val → i < j) ∨
        (∃ m : ℕ, 0 < m ∧ m + 1 < (n + 1) ∧ ∀ i j : Fin (n + 1), i.val < m → m ≤ j.val →
          j.val + 1 < (n + 1) → w i < w j) ∨
        (∃ m : ℕ, 0 < m ∧ m + 1 < (n + 1) ∧ ∀ i j : Fin (n + 1), (w i).val < m → m ≤ (w j).val →
          (w j).val + 1 < (n + 1) → i < j)))}).ncard) :
    ({w : Equiv.Perm (Fin n) | (Avoids1324 w ∧ inversions w = k ∧ ¬ (∃ t : ℕ, 0 < t ∧ t < n ∧
      ∀ i : Fin n, i.val < t ↔ (w i).val < t))}).ncard ≤
      ({w : Equiv.Perm (Fin (n + 1)) | (Avoids1324 w ∧ inversions w = k ∧
      ¬ (∃ t u : ℕ, 0 < t ∧ t < u ∧ u < n + 1 ∧ (∀ i : Fin (n + 1), i.val < t ↔ (w i).val < t) ∧
      (∀ i : Fin (n + 1), i.val < u ↔ (w i).val < u)))}).ncard := by
  classical
  have split : ({w : Equiv.Perm (Fin n) | (Avoids1324 w ∧ inversions w = k ∧ ¬ (∃ t : ℕ, 0 < t ∧ t < n ∧
      ∀ i : Fin n, i.val < t ↔ (w i).val < t))}) ⊆
      ({w : Equiv.Perm (Fin n) | (Avoids1324 w ∧ inversions w = k ∧ ¬ (∃ t : ℕ, 0 < t ∧ t < n ∧
      ∀ i : Fin n, i.val < t ↔ (w i).val < t)) ∧
      ((∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < i.val → i.val < m → m ≤ j.val → w i < w j) ∨
        (∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < (w i).val → (w i).val < m → m ≤ (w j).val →
          i < j) ∨
        (∃ m : ℕ, 0 < m ∧ m + 1 < n ∧ ∀ i j : Fin n, i.val < m → m ≤ j.val → j.val + 1 < n →
          w i < w j) ∨
        (∃ m : ℕ, 0 < m ∧ m + 1 < n ∧ ∀ i j : Fin n, (w i).val < m → m ≤ (w j).val → (w j).val + 1 < n →
          i < j))}) ∪ ({w : Equiv.Perm (Fin n) | (Avoids1324 w ∧ inversions w = k ∧
          ¬ (∃ t : ℕ, 0 < t ∧ t < n ∧ ∀ i : Fin n, i.val < t ↔ (w i).val < t)) ∧
      ¬ ((∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < i.val → i.val < m → m ≤ j.val → w i < w j) ∨
        (∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < (w i).val → (w i).val < m → m ≤ (w j).val →
          i < j) ∨
        (∃ m : ℕ, 0 < m ∧ m + 1 < n ∧ ∀ i j : Fin n, i.val < m → m ≤ j.val → j.val + 1 < n →
          w i < w j) ∨
        (∃ m : ℕ, 0 < m ∧ m + 1 < n ∧ ∀ i j : Fin n, (w i).val < m → m ≤ (w j).val → (w j).val + 1 < n →
          i < j))}) := by
    intro w hw
    by_cases hd : ((∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < i.val → i.val < m → m ≤ j.val →
      w i < w j) ∨
        (∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < (w i).val → (w i).val < m → m ≤ (w j).val →
          i < j) ∨
        (∃ m : ℕ, 0 < m ∧ m + 1 < n ∧ ∀ i j : Fin n, i.val < m → m ≤ j.val → j.val + 1 < n →
          w i < w j) ∨
        (∃ m : ℕ, 0 < m ∧ m + 1 < n ∧ ∀ i j : Fin n, (w i).val < m → m ≤ (w j).val → (w j).val + 1 < n →
          i < j))
    · exact Or.inl ⟨hw, hd⟩
    · exact Or.inr ⟨hw, hd⟩
  have sub : ({w : Equiv.Perm (Fin (n + 1)) | (Avoids1324 w ∧ inversions w = k ∧
      ¬ (∃ t u : ℕ, 0 < t ∧ t < u ∧ u < n + 1 ∧ (∀ i : Fin (n + 1), i.val < t ↔ (w i).val < t) ∧
      (∀ i : Fin (n + 1), i.val < u ↔ (w i).val < u))) ∧
      ¬ (∃ i : Fin (n + 1), (i.val ≤ 1 ∧ (w i).val = n) ∨ (i.val = n ∧ (w i).val ≤ 1)) ∧
      ((∃ m : ℕ, 1 < m ∧ m < (n + 1) ∧ ∀ i j : Fin (n + 1), 0 < i.val → i.val < m → m ≤ j.val →
        w i < w j) ∨
        (∃ m : ℕ, 1 < m ∧ m < (n + 1) ∧ ∀ i j : Fin (n + 1), 0 < (w i).val → (w i).val < m →
          m ≤ (w j).val → i < j) ∨
        (∃ m : ℕ, 0 < m ∧ m + 1 < (n + 1) ∧ ∀ i j : Fin (n + 1), i.val < m → m ≤ j.val →
          j.val + 1 < (n + 1) → w i < w j) ∨
        (∃ m : ℕ, 0 < m ∧ m + 1 < (n + 1) ∧ ∀ i j : Fin (n + 1), (w i).val < m → m ≤ (w j).val →
          (w j).val + 1 < (n + 1) → i < j))}) ∪
          ({w : Equiv.Perm (Fin (n + 1)) | (Avoids1324 w ∧ inversions w = k ∧
          ¬ (∃ t u : ℕ, 0 < t ∧ t < u ∧ u < n + 1 ∧ (∀ i : Fin (n + 1), i.val < t ↔ (w i).val < t) ∧
          (∀ i : Fin (n + 1), i.val < u ↔ (w i).val < u))) ∧
      ((∃ i : Fin (n + 1), (i.val ≤ 1 ∧ (w i).val = n) ∨ (i.val = n ∧ (w i).val ≤ 1)) ∨
        ¬ ((∃ m : ℕ, 1 < m ∧ m < (n + 1) ∧ ∀ i j : Fin (n + 1), 0 < i.val → i.val < m → m ≤ j.val →
          w i < w j) ∨
        (∃ m : ℕ, 1 < m ∧ m < (n + 1) ∧ ∀ i j : Fin (n + 1), 0 < (w i).val → (w i).val < m →
          m ≤ (w j).val → i < j) ∨
        (∃ m : ℕ, 0 < m ∧ m + 1 < (n + 1) ∧ ∀ i j : Fin (n + 1), i.val < m → m ≤ j.val →
          j.val + 1 < (n + 1) → w i < w j) ∨
        (∃ m : ℕ, 0 < m ∧ m + 1 < (n + 1) ∧ ∀ i j : Fin (n + 1), (w i).val < m → m ≤ (w j).val →
          (w j).val + 1 < (n + 1) → i < j)))}) ⊆
          ({w : Equiv.Perm (Fin (n + 1)) | (Avoids1324 w ∧ inversions w = k ∧
          ¬ (∃ t u : ℕ, 0 < t ∧ t < u ∧ u < n + 1 ∧ (∀ i : Fin (n + 1), i.val < t ↔ (w i).val < t) ∧
          (∀ i : Fin (n + 1), i.val < u ↔ (w i).val < u)))}) := by
    rintro w (h' | h') <;> exact h'.1
  have dis : Disjoint ({w : Equiv.Perm (Fin (n + 1)) | (Avoids1324 w ∧ inversions w = k ∧
      ¬ (∃ t u : ℕ, 0 < t ∧ t < u ∧ u < n + 1 ∧ (∀ i : Fin (n + 1), i.val < t ↔ (w i).val < t) ∧
      (∀ i : Fin (n + 1), i.val < u ↔ (w i).val < u))) ∧
      ¬ (∃ i : Fin (n + 1), (i.val ≤ 1 ∧ (w i).val = n) ∨ (i.val = n ∧ (w i).val ≤ 1)) ∧
      ((∃ m : ℕ, 1 < m ∧ m < (n + 1) ∧ ∀ i j : Fin (n + 1), 0 < i.val → i.val < m → m ≤ j.val →
        w i < w j) ∨
        (∃ m : ℕ, 1 < m ∧ m < (n + 1) ∧ ∀ i j : Fin (n + 1), 0 < (w i).val → (w i).val < m →
          m ≤ (w j).val → i < j) ∨
        (∃ m : ℕ, 0 < m ∧ m + 1 < (n + 1) ∧ ∀ i j : Fin (n + 1), i.val < m → m ≤ j.val →
          j.val + 1 < (n + 1) → w i < w j) ∨
        (∃ m : ℕ, 0 < m ∧ m + 1 < (n + 1) ∧ ∀ i j : Fin (n + 1), (w i).val < m → m ≤ (w j).val →
          (w j).val + 1 < (n + 1) → i < j))})
          ({w : Equiv.Perm (Fin (n + 1)) | (Avoids1324 w ∧ inversions w = k ∧
          ¬ (∃ t u : ℕ, 0 < t ∧ t < u ∧ u < n + 1 ∧ (∀ i : Fin (n + 1), i.val < t ↔ (w i).val < t) ∧
          (∀ i : Fin (n + 1), i.val < u ↔ (w i).val < u))) ∧
      ((∃ i : Fin (n + 1), (i.val ≤ 1 ∧ (w i).val = n) ∨ (i.val = n ∧ (w i).val ≤ 1)) ∨
        ¬ ((∃ m : ℕ, 1 < m ∧ m < (n + 1) ∧ ∀ i j : Fin (n + 1), 0 < i.val → i.val < m → m ≤ j.val →
          w i < w j) ∨
        (∃ m : ℕ, 1 < m ∧ m < (n + 1) ∧ ∀ i j : Fin (n + 1), 0 < (w i).val → (w i).val < m →
          m ≤ (w j).val → i < j) ∨
        (∃ m : ℕ, 0 < m ∧ m + 1 < (n + 1) ∧ ∀ i j : Fin (n + 1), i.val < m → m ≤ j.val →
          j.val + 1 < (n + 1) → w i < w j) ∨
        (∃ m : ℕ, 0 < m ∧ m + 1 < (n + 1) ∧ ∀ i j : Fin (n + 1), (w i).val < m → m ≤ (w j).val →
          (w j).val + 1 < (n + 1) → i < j)))}) := by
    refine Set.disjoint_left.2 ?_
    rintro w ⟨-,h₁,h₂⟩ ⟨-,h₃ | h₄⟩
    · exact h₁ h₃
    · exact h₄ h₂
  have hlast := Set.ncard_le_ncard sub (Set.toFinite _)
  rw [Set.ncard_union_eq dis (Set.toFinite _) (Set.toFinite _)] at hlast
  exact (Set.ncard_le_ncard split (Set.toFinite _)).trans
    ((Set.ncard_union_le _ _).trans ((Nat.add_le_add (almost_bound n k) h).trans hlast))

/-- The four elementary classes alone suffice on the first two diagonals. -/
theorem add_almost (n k : ℕ)
    (h : ({w : Equiv.Perm (Fin n) | (Avoids1324 w ∧ inversions w = k ∧ ¬ (∃ t : ℕ, 0 < t ∧ t < n ∧
      ∀ i : Fin n, i.val < t ↔ (w i).val < t)) ∧
      ¬ ((∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < i.val → i.val < m → m ≤ j.val → w i < w j) ∨
        (∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < (w i).val → (w i).val < m → m ≤ (w j).val →
          i < j) ∨
        (∃ m : ℕ, 0 < m ∧ m + 1 < n ∧ ∀ i j : Fin n, i.val < m → m ≤ j.val → j.val + 1 < n →
          w i < w j) ∨
        (∃ m : ℕ, 0 < m ∧ m + 1 < n ∧ ∀ i j : Fin n, (w i).val < m → m ≤ (w j).val → (w j).val + 1 < n →
          i < j))}).ncard ≤ ({w : Equiv.Perm (Fin (n + 1)) | (Avoids1324 w ∧ inversions w = k ∧
          ¬ (∃ t u : ℕ, 0 < t ∧ t < u ∧ u < n + 1 ∧ (∀ i : Fin (n + 1), i.val < t ↔ (w i).val < t) ∧
          (∀ i : Fin (n + 1), i.val < u ↔ (w i).val < u))) ∧
      (∃ i : Fin (n + 1), (i.val ≤ 1 ∧ (w i).val = n) ∨ (i.val = n ∧ (w i).val ≤ 1))}).ncard) :
    ({w : Equiv.Perm (Fin n) | (Avoids1324 w ∧ inversions w = k ∧ ¬ (∃ t : ℕ, 0 < t ∧ t < n ∧
      ∀ i : Fin n, i.val < t ↔ (w i).val < t))}).ncard ≤
      ({w : Equiv.Perm (Fin (n + 1)) | (Avoids1324 w ∧ inversions w = k ∧
      ¬ (∃ t u : ℕ, 0 < t ∧ t < u ∧ u < n + 1 ∧ (∀ i : Fin (n + 1), i.val < t ↔ (w i).val < t) ∧
      (∀ i : Fin (n + 1), i.val < u ↔ (w i).val < u)))}).ncard := by
  refine add_almost_full n k (h.trans (Set.ncard_le_ncard ?_ (Set.toFinite _)))
  exact fun _ hw => ⟨hw.1, Or.inl hw.2⟩

/-! ### Inserting the maximum in one of the first two positions -/

section Insertion

variable {n : ℕ} {p : Fin (n + 1)} {τ : Equiv.Perm (Fin n)}
    {σ : Equiv.Perm (Fin (n + 1))}

private lemma max_exists_lift (p : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
    ∃ σ : Equiv.Perm (Fin (n + 1)), (((σ p).val = n) ∧ ∀ i, (σ (p.succAbove i)).val = (τ i).val) := by
  let f : Fin (n + 1) → Fin (n + 1) :=
    Fin.insertNth (α := fun _ => Fin (n + 1)) p (Fin.last n) (fun i => (τ i).castSucc)
  have hp : (f p).val = n := by simp [f]
  have ho : ∀ i, (f (p.succAbove i)).val = (τ i).val := by
    intro i
    simp [f]
  have inj : Function.Injective f := by
    intro i j e
    by_cases hi : i = p
    · subst i
      by_contra hj
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hj)
      have := ho k
      omega
    by_cases hj : j = p
    · subst j
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hi
      have := ho k
      omega
    obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hi
    obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hj
    have := ho a
    have := ho b
    exact congrArg p.succAbove (τ.injective (by omega))
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨inj, rfl⟩),
    hp, ho⟩

private lemma max_underlying {τ' : Equiv.Perm (Fin n)} (a : (((σ p).val = n) ∧
    ∀ i, (σ (p.succAbove i)).val = (τ i).val))
    (b : (((σ p).val = n) ∧ ∀ i, (σ (p.succAbove i)).val = (τ' i).val)) : τ = τ' := by
  ext i
  exact (a.2 i).symm.trans (b.2 i)

private lemma max_avoids (a : (((σ p).val = n) ∧ ∀ i, (σ (p.succAbove i)).val = (τ i).val))
    (hp : p.val ≤ 1) (hav : Avoids1324 τ) :
    Avoids1324 σ := by
  rw [avoids_iff] at hav ⊢
  rintro ⟨i, j, k, t, ij, jk, kt, ik, kj, jt⟩
  have peak := a.1
  have hi : i ≠ p := by intro e; subst i; omega
  have hj : j ≠ p := by intro e; subst j; omega
  have hk : k ≠ p := by omega
  have ht : t ≠ p := by omega
  obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hi
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hj
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hk
  obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq ht
  have := a.2 i
  have := a.2 j
  have := a.2 k
  have := a.2 t
  exact hav ⟨i, j, k, t, Fin.succAbove_lt_succAbove_iff.1 ij,
    Fin.succAbove_lt_succAbove_iff.1 jk, Fin.succAbove_lt_succAbove_iff.1 kt,
    by omega, by omega, by omega⟩

private lemma max_count (a : (((σ p).val = n) ∧
    ∀ i, (σ (p.succAbove i)).val = (τ i).val)) : inversions σ = inversions τ + (n - p.val) := by
  let g : Fin n × Fin n → Fin (n + 1) × Fin (n + 1) :=
    fun z => (p.succAbove z.1, p.succAbove z.2)
  have inj : Function.Injective g := by
    rintro ⟨i,j⟩ ⟨k,t⟩ e
    exact Prod.ext (Fin.succAbove_right_injective (Prod.mk.inj e).1)
      (Fin.succAbove_right_injective (Prod.mk.inj e).2)
  let A := (Finset.univ.filter fun z : Fin n × Fin n =>
    z.1 < z.2 ∧ τ z.2 < τ z.1).image g
  let B := ({p} : Finset (Fin (n + 1))) ×ˢ Finset.Ioi p
  have dis : Disjoint A B := by
    refine Finset.disjoint_left.2 ?_
    intro z hz hb
    obtain ⟨⟨i,j⟩, -, rfl⟩ := Finset.mem_image.1 hz
    exact Fin.succAbove_ne p i (Finset.mem_singleton.1 (Finset.mem_product.1 hb).1)
  have eq : (Finset.univ.filter fun z : Fin (n + 1) × Fin (n + 1) =>
      z.1 < z.2 ∧ σ z.2 < σ z.1) = A ∪ B := by
    ext ⟨i,j⟩
    simp only [A, B, Finset.mem_union, Finset.mem_product, Finset.mem_singleton,
      Finset.mem_Ioi, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    have peak := a.1
    constructor
    · rintro ⟨hij, hji⟩
      by_cases hi : i = p
      · exact Or.inr ⟨hi, by omega⟩
      have hj : j ≠ p := by intro e; subst j; omega
      obtain ⟨x, rfl⟩ := Fin.exists_succAbove_eq hi
      obtain ⟨y, rfl⟩ := Fin.exists_succAbove_eq hj
      have := a.2 x
      have := a.2 y
      exact Or.inl ⟨(x,y), ⟨Fin.succAbove_lt_succAbove_iff.1 hij, by
        change τ y < τ x
        omega⟩, rfl⟩
    · rintro (⟨⟨x,y⟩, ⟨xy, yx⟩, eg⟩ | ⟨e, pj⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eg
        change x < y at xy
        change τ y < τ x at yx
        have := a.2 x
        have := a.2 y
        exact ⟨Fin.succAbove_lt_succAbove_iff.2 xy, by
          change σ (p.succAbove y) < σ (p.succAbove x)
          omega⟩
      · subst i
        have := σ.injective.ne (ne_of_lt pj)
        exact ⟨pj, by omega⟩
  unfold inversions
  rw [eq, Finset.card_union_of_disjoint dis]
  unfold A B
  rw [Finset.card_image_of_injective _ inj, Finset.card_product, Finset.card_singleton,
    one_mul, Fin.card_Ioi, Nat.add_sub_cancel]

end Insertion

section Deletion

variable {n : ℕ} {p : Fin (n + 1)} {τ : Equiv.Perm (Fin n)}
    {σ : Equiv.Perm (Fin (n + 1))}

private lemma max_unique {σ' : Equiv.Perm (Fin (n + 1))} (h : (((σ p).val = n) ∧
    ∀ i, (σ (p.succAbove i)).val = (τ i).val))
    (h' : (((σ' p).val = n) ∧ ∀ i, (σ' (p.succAbove i)).val = (τ i).val)) : σ = σ' := by
  ext i
  by_cases e : i = p
  · subst i; exact h.1.trans h'.1.symm
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq e
  exact (h.2 j).trans (h'.2 j).symm

private lemma max_delete (hp : (σ p).val = n) (hav : Avoids1324 σ) :
    ∃ τ : Equiv.Perm (Fin n), (((σ p).val = n) ∧ ∀ i, (σ (p.succAbove i)).val = (τ i).val) ∧
      Avoids1324 τ := by
  let f : Fin n → Fin n := fun i =>
    ⟨(σ (p.succAbove i)).val, by
      have := σ.injective.ne (Fin.succAbove_ne p i)
      omega⟩
  have inj : Function.Injective f := by
    intro i j e
    have h : (f i).val = (f j).val := congrArg Fin.val e
    exact Fin.succAbove_right_injective (p := p) (σ.injective (Fin.ext h))
  let τ := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨inj, rfl⟩)
  have he : ∀ i, (σ (p.succAbove i)).val = (τ i).val := fun _ => rfl
  refine ⟨τ, ⟨hp, he⟩, ?_⟩
  rw [avoids_iff] at hav ⊢
  rintro ⟨i, j, k, t, ij, jk, kt, ik, kj, jt⟩
  have := he i
  have := he j
  have := he k
  have := he t
  exact hav ⟨p.succAbove i, p.succAbove j, p.succAbove k, p.succAbove t,
    Fin.succAbove_lt_succAbove_iff.2 ij, Fin.succAbove_lt_succAbove_iff.2 jk,
    Fin.succAbove_lt_succAbove_iff.2 kt, by omega, by omega, by omega⟩

private lemma max_no_cut (h : (((σ p).val = n) ∧
    ∀ i, (σ (p.succAbove i)).val = (τ i).val)) (hσ : ¬ (∃ m : ℕ, 0 < m ∧ m + 1 < (n + 1) ∧
    ∀ i j : Fin (n + 1), (σ i).val < m → m ≤ (σ j).val → (σ j).val + 1 < (n + 1) → i < j)) : ¬ (∃ t : ℕ,
    0 < t ∧ t < n ∧ ∀ i : Fin n, i.val < t ↔ (τ i).val < t) := by
  rintro ⟨m, hm, hmn, hc⟩
  apply hσ
  refine ⟨m, hm, by omega, ?_⟩
  intro i j hi hj hjn
  have hp := h.1
  have ei : i ≠ p := by intro e; subst i; omega
  have ej : j ≠ p := by intro e; subst j; omega
  obtain ⟨x, rfl⟩ := Fin.exists_succAbove_eq ei
  obtain ⟨y, rfl⟩ := Fin.exists_succAbove_eq ej
  rw [h.2] at hi hj
  rw [Fin.succAbove_lt_succAbove_iff]
  have := hc x
  have := hc y
  omega

private lemma max_last (h : (((σ p).val = n) ∧ ∀ i, (σ (p.succAbove i)).val = (τ i).val))
    (hp : p.val ≤ 1) (hn : 2 ≤ n)
    (last : ∃ t, t.val = n ∧ (σ t).val ≤ 1) :
    ∃ i, i.val + 1 = n ∧ (τ i).val ≤ 1 := by
  obtain ⟨j,hj,hv⟩ := last
  have ej : j ≠ p := by omega
  obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq ej
  rw [h.2] at hv
  rw [succAbove_val] at hj
  exact ⟨i, by split_ifs at hj <;> omega, hv⟩

end Deletion

theorem count_as_set (n m : ℕ) : avoidanceCount n m =
    ({τ : Equiv.Perm (Fin n) | Avoids1324 τ ∧ inversions τ = m}).ncard := by
  classical
  unfold avoidanceCount
  rw [← Set.ncard_coe_finset]
  congr 1
  ext w
  simp

/-! ### The overlap corrections

The overlap of a distinguished maximum with a small last value is
bounded by deleting that last value. We explicitly assign a zero count
to a negative inversion index. Subtraction on naturals alone would
instead give the count at inversion number zero.
-/

private lemma last_value_bound (n m d : ℕ) :
    ({τ : Equiv.Perm (Fin n) | (Avoids1324 τ ∧ inversions τ = m) ∧
      ∃ i, i.val + 1 = n ∧ (τ i).val = d}).ncard ≤
      if n - 1 - d ≤ m then avoidanceCount (n - 1) (m - (n - 1 - d)) else 0 := by
  classical
  cases n with
  | zero =>
    have e : ({τ : Equiv.Perm (Fin 0) | (Avoids1324 τ ∧ inversions τ = m) ∧
      ∃ i, i.val + 1 = 0 ∧ (τ i).val = d}) = ∅ := by
      ext τ
      simp
    rw [e, Set.ncard_empty]
    exact Nat.zero_le _
  | succ n =>
    simp only [Nat.succ_sub_one]
    let T := {τ : Equiv.Perm (Fin (n + 1)) | (Avoids1324 τ ∧ inversions τ = m) ∧
      ∃ i, i.val + 1 = n + 1 ∧ (τ i).val = d}
    have key : ∀ τ ∈ T, ∃ ρ : Equiv.Perm (Fin n),
        (Avoids1324 ρ ∧ inversions ρ + (n - d) = m) ∧
        ∃ p : Fin (n + 1), p.val = d ∧ (((τ.symm p).val = n) ∧
          ∀ i, (τ.symm (p.succAbove i)).val = (ρ i).val) := by
      rintro τ ⟨⟨hav,he⟩,i,hi,hd⟩
      obtain ⟨ρ,hp,ha⟩ := max_delete (σ := τ.symm) (p := τ i)
        (by rw [Equiv.symm_apply_apply]; omega) ((avoids_symm τ).2 hav)
      have hh := max_count hp
      rw [inversions_symm, he, hd] at hh
      exact ⟨ρ, ⟨ha, hh.symm⟩, τ i, hd, hp⟩
    split_ifs with h
    · rw [count_as_set]
      choose! f hf using key
      refine Set.ncard_le_ncard_of_injOn f ?_ ?_ (Set.toFinite _)
      · intro τ ht
        have := (hf τ ht).1.2
        exact ⟨(hf τ ht).1.1, by omega⟩
      · intro τ ht υ hu e
        obtain ⟨p,hp,hτ⟩ := (hf τ ht).2
        obtain ⟨q,hq,hυ⟩ := (hf υ hu).2
        have ep : p = q := Fin.ext (hp.trans hq.symm)
        subst q
        rw [e] at hτ
        rw [← Equiv.symm_symm τ, max_unique hτ hυ, Equiv.symm_symm]
    · have h0 : T = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        intro τ ht
        obtain ⟨ρ,⟨-,he⟩,-⟩ := key τ ht
        omega
      change T.ncard ≤ 0
      rw [h0, Set.ncard_empty]

private lemma small_bound (n m : ℕ) :
    ({τ : Equiv.Perm (Fin n) | (Avoids1324 τ ∧ inversions τ = m) ∧
      ∃ i, i.val + 1 = n ∧ (τ i).val ≤ 1}).ncard ≤ ((if n - 1 ≤
        m then avoidanceCount (n - 1) (m - (n - 1)) else 0) +
      (if n - 2 ≤ m then avoidanceCount (n - 1) (m - (n - 2)) else 0)) := by
  have b := (Set.ncard_union_le _ _).trans
    (Nat.add_le_add (last_value_bound n m 0) (last_value_bound n m 1))
  rw [Nat.sub_zero, Nat.sub_sub] at b
  refine le_trans (Set.ncard_le_ncard ?_ (Set.toFinite _)) b
  rintro τ ⟨h,i,hi,hv⟩
  rcases Nat.eq_zero_or_pos (τ i).val with e | e
  · exact Or.inl ⟨h, i, hi, e⟩
  · exact Or.inr ⟨h, i, hi, by omega⟩

private lemma row_bounds {n m k c : ℕ} (hn : 2 ≤ n) (hc : c ≤ 1) (hk : k = m + (n - c)) :
    avoidanceCount n m ≤ ({σ : Equiv.Perm (Fin (n + 1)) | Avoids1324 σ ∧ inversions σ = k ∧
      (∃ i : Fin (n + 1), i.val = c ∧ (σ i).val = n)}).ncard ∧
    (({σ : Equiv.Perm (Fin (n + 1)) | Avoids1324 σ ∧ inversions σ = k ∧
      (∃ i : Fin (n + 1), i.val = c ∧ (σ i).val = n)}) ∩
        ({σ : Equiv.Perm (Fin (n + 1)) | ∃ i, i.val = n ∧ (σ i).val ≤ 1})).ncard ≤ ((if n - 1 ≤
        m then avoidanceCount (n - 1) (m - (n - 1)) else 0) +
      (if n - 2 ≤ m then avoidanceCount (n - 1) (m - (n - 2)) else 0)) ∧
    (({σ : Equiv.Perm (Fin (n + 1)) | Avoids1324 σ ∧ inversions σ = k ∧
      (∃ i : Fin (n + 1), i.val = c ∧ (σ i).val = n)}) ∩ ({σ : Equiv.Perm (Fin (n + 1)) | ¬ (∃ m : ℕ,
        0 < m ∧ m + 1 < (n + 1) ∧ ∀ i j : Fin (n + 1), (σ i).val < m → m ≤ (σ j).val → (σ j).val +
        1 < (n + 1) → i < j)})).ncard ≤ ({τ : Equiv.Perm (Fin n) | (Avoids1324 τ ∧ inversions τ = m ∧
        ¬ (∃ t : ℕ, 0 < t ∧ t < n ∧ ∀ i : Fin n, i.val < t ↔ (τ i).val < t))}).ncard := by
  classical
  let p : Fin (n + 1) := ⟨c, by omega⟩
  have ep : p.val = c := rfl
  have hp : p.val ≤ 1 := hc
  constructor
  · rw [count_as_set]
    choose f hf using max_exists_lift p
    refine Set.ncard_le_ncard_of_injOn f ?_ ?_ (Set.toFinite _)
    · rintro τ ⟨hav,he⟩
      exact ⟨max_avoids (hf τ) hp hav, by rw [max_count (hf τ), he, ep, hk],
        p, ep, (hf τ).1⟩
    · intro τ _ υ _ e
      refine max_underlying (hf τ) ?_
      rw [e]
      exact hf υ
  have key : ∀ σ ∈ ({σ : Equiv.Perm (Fin (n + 1)) | Avoids1324 σ ∧ inversions σ = k ∧
      (∃ i : Fin (n + 1), i.val = c ∧ (σ i).val = n)}), ∃ τ : Equiv.Perm (Fin n),
      (((σ p).val = n) ∧ ∀ i, (σ (p.succAbove i)).val = (τ i).val) ∧ (Avoids1324 τ ∧ inversions τ =
        m) := by
    rintro σ ⟨hav,he,q,hq,hmax⟩
    have e : p = q := Fin.ext (ep.trans hq.symm)
    rw [← e] at hmax
    obtain ⟨τ,h,ha⟩ := max_delete hmax hav
    have := max_count h
    exact ⟨τ,h,ha,by omega⟩
  choose! g hg using key
  have inj : Set.InjOn g ({σ : Equiv.Perm (Fin (n + 1)) | Avoids1324 σ ∧ inversions σ = k ∧
      (∃ i : Fin (n + 1), i.val = c ∧ (σ i).val = n)}) := by
    intro σ hs ρ hr e
    refine max_unique (hg σ hs).1 ?_
    rw [e]
    exact (hg ρ hr).1
  constructor
  · refine le_trans ?_ (small_bound n m)
    refine Set.ncard_le_ncard_of_injOn g ?_ (inj.mono Set.inter_subset_left) (Set.toFinite _)
    rintro σ ⟨hs,ht⟩
    exact ⟨(hg σ hs).2, max_last (hg σ hs).1 hp hn ht⟩
  · refine Set.ncard_le_ncard_of_injOn g ?_ (inj.mono Set.inter_subset_left) (Set.toFinite _)
    rintro σ ⟨hs,ht⟩
    exact ⟨(hg σ hs).2.1, (hg σ hs).2.2, max_no_cut (hg σ hs).1 ht⟩

private lemma row_member {n k c : ℕ} {σ : Equiv.Perm (Fin (n + 1))}
    (hc : c ≤ 1) (h : σ ∈ ({σ : Equiv.Perm (Fin (n + 1)) | Avoids1324 σ ∧ inversions σ = k ∧
      (∃ i : Fin (n + 1), i.val = c ∧ (σ i).val = n)})) :
    σ ∈ ({w : Equiv.Perm (Fin (n + 1)) | (Avoids1324 w ∧ inversions w = k ∧
      ¬ (∃ t u : ℕ, 0 < t ∧ t < u ∧ u < n + 1 ∧ (∀ i : Fin (n + 1), i.val < t ↔ (w i).val < t) ∧
      (∀ i : Fin (n + 1), i.val < u ↔ (w i).val < u))) ∧
      (∃ i : Fin (n + 1), (i.val ≤ 1 ∧ (w i).val = n) ∨ (i.val = n ∧ (w i).val ≤ 1))}) ∧
        (∃ i : Fin (n + 1), i.val ≤ 1 ∧ (σ i).val = n) := by
  obtain ⟨hav,he,p,hp,hmax⟩ := h
  refine ⟨⟨⟨hav,he,?_⟩, p, Or.inl ⟨by omega,hmax⟩⟩, p, by omega,hmax⟩
  rintro ⟨u,v,hu,huv,hvn,-,cut⟩
  have := (cut p).1 (by omega)
  omega

private lemma row_disjoint (n k : ℕ) : Disjoint
    ({σ : Equiv.Perm (Fin (n + 1)) | Avoids1324 σ ∧ inversions σ = k ∧
      (∃ i : Fin (n + 1), i.val = 0 ∧ (σ i).val = n)})
        ({σ : Equiv.Perm (Fin (n + 1)) | Avoids1324 σ ∧ inversions σ = k ∧
      (∃ i : Fin (n + 1), i.val = 1 ∧ (σ i).val = n)}) := by
  refine Set.disjoint_left.2 ?_
  rintro σ ⟨-, -, p,hp,e⟩ ⟨-, -, q,hq,e'⟩
  have := σ.injective (Fin.ext (e.trans e'.symm))
  omega

/-- Two bounds on the unused targets, valid also beyond the fixed strip.
The first counts four elementary classes with their overlaps removed.
The second also uses residuals at the next length and deducts an upper
bound for their intersection with the four classes. The numbers x and y
are the inversion counts after deleting the distinguished maximum.
The inequalities use addition on both sides to avoid truncated subtraction. -/
theorem complement_bounds {n k : ℕ} (hn : 2 ≤ n) (hk : n ≤ k) :
    let x := k - n
    let y := k - (n - 1)
    let elementary := 2 * (avoidanceCount n x + avoidanceCount n y)
    let overlap := ((if n - 1 ≤ x then avoidanceCount (n - 1) (x - (n - 1)) else 0) +
      (if n - 2 ≤ x then avoidanceCount (n - 1) (x - (n - 2)) else 0)) + ((if n - 1 ≤
        y then avoidanceCount (n - 1) (y - (n - 1)) else 0) +
      (if n - 2 ≤ y then avoidanceCount (n - 1) (y - (n - 2)) else 0))
    let correction := 2 * (({τ : Equiv.Perm (Fin n) | (Avoids1324 τ ∧ inversions τ = x ∧
        ¬ (∃ t : ℕ, 0 < t ∧ t < n ∧ ∀ i : Fin n, i.val < t ↔ (τ i).val < t))}).ncard +
        ({τ : Equiv.Perm (Fin n) | (Avoids1324 τ ∧ inversions τ = y ∧ ¬ (∃ t : ℕ, 0 < t ∧ t < n ∧
        ∀ i : Fin n, i.val < t ↔ (τ i).val < t))}).ncard)
    (elementary ≤ ({w : Equiv.Perm (Fin (n + 1)) | (Avoids1324 w ∧ inversions w = k ∧
      ¬ (∃ t u : ℕ, 0 < t ∧ t < u ∧ u < n + 1 ∧ (∀ i : Fin (n + 1), i.val < t ↔ (w i).val < t) ∧
      (∀ i : Fin (n + 1), i.val < u ↔ (w i).val < u))) ∧
      (∃ i : Fin (n + 1), (i.val ≤ 1 ∧ (w i).val = n) ∨
        (i.val = n ∧ (w i).val ≤ 1))}).ncard + overlap) ∧
    (elementary + ({w : Equiv.Perm (Fin (n + 1)) | (Avoids1324 w ∧ inversions w = k ∧
      ¬ (∃ t : ℕ, 0 < t ∧ t < (n + 1) ∧ ∀ i : Fin (n + 1), i.val < t ↔ (w i).val < t)) ∧
      ¬ ((∃ m : ℕ, 1 < m ∧ m < (n + 1) ∧ ∀ i j : Fin (n + 1), 0 < i.val → i.val < m → m ≤ j.val →
        w i < w j) ∨
        (∃ m : ℕ, 1 < m ∧ m < (n + 1) ∧ ∀ i j : Fin (n + 1), 0 < (w i).val → (w i).val < m →
          m ≤ (w j).val → i < j) ∨
        (∃ m : ℕ, 0 < m ∧ m + 1 < (n + 1) ∧ ∀ i j : Fin (n + 1), i.val < m → m ≤ j.val →
          j.val + 1 < (n + 1) → w i < w j) ∨
        (∃ m : ℕ, 0 < m ∧ m + 1 < (n + 1) ∧ ∀ i j : Fin (n + 1), (w i).val < m → m ≤ (w j).val →
          (w j).val + 1 < (n + 1) → i < j))}).ncard ≤
          ({w : Equiv.Perm (Fin (n + 1)) | (Avoids1324 w ∧ inversions w = k ∧
          ¬ (∃ t u : ℕ, 0 < t ∧ t < u ∧ u < n + 1 ∧ (∀ i : Fin (n + 1), i.val < t ↔ (w i).val < t) ∧
          (∀ i : Fin (n + 1), i.val < u ↔ (w i).val < u))) ∧
      ((∃ i : Fin (n + 1), (i.val ≤ 1 ∧ (w i).val = n) ∨ (i.val = n ∧ (w i).val ≤ 1)) ∨
        ¬ ((∃ m : ℕ, 1 < m ∧ m < (n + 1) ∧ ∀ i j : Fin (n + 1), 0 < i.val → i.val < m → m ≤ j.val →
          w i < w j) ∨
        (∃ m : ℕ, 1 < m ∧ m < (n + 1) ∧ ∀ i j : Fin (n + 1), 0 < (w i).val → (w i).val < m →
          m ≤ (w j).val → i < j) ∨
        (∃ m : ℕ, 0 < m ∧ m + 1 < (n + 1) ∧ ∀ i j : Fin (n + 1), i.val < m → m ≤ j.val →
          j.val + 1 < (n + 1) → w i < w j) ∨
        (∃ m : ℕ, 0 < m ∧ m + 1 < (n + 1) ∧ ∀ i j : Fin (n + 1), (w i).val < m → m ≤ (w j).val →
          (w j).val + 1 < (n + 1) → i < j)))}).ncard + overlap + correction) := by
  intro x y elementary overlap correction
  let U := ({σ : Equiv.Perm (Fin (n + 1)) | Avoids1324 σ ∧ inversions σ = k ∧
      (∃ i : Fin (n + 1), i.val = 0 ∧ (σ i).val = n)}) ∪
        ({σ : Equiv.Perm (Fin (n + 1)) | Avoids1324 σ ∧ inversions σ = k ∧
      (∃ i : Fin (n + 1), i.val = 1 ∧ (σ i).val = n)})
  let V := {σ : Equiv.Perm (Fin (n + 1)) | σ.symm ∈ U}
  let R := ({w : Equiv.Perm (Fin (n + 1)) | (Avoids1324 w ∧ inversions w = k ∧
      ¬ (∃ t : ℕ, 0 < t ∧ t < (n + 1) ∧ ∀ i : Fin (n + 1), i.val < t ↔ (w i).val < t)) ∧
      ¬ ((∃ m : ℕ, 1 < m ∧ m < (n + 1) ∧ ∀ i j : Fin (n + 1), 0 < i.val → i.val < m → m ≤ j.val →
        w i < w j) ∨
        (∃ m : ℕ, 1 < m ∧ m < (n + 1) ∧ ∀ i j : Fin (n + 1), 0 < (w i).val → (w i).val < m →
          m ≤ (w j).val → i < j) ∨
        (∃ m : ℕ, 0 < m ∧ m + 1 < (n + 1) ∧ ∀ i j : Fin (n + 1), i.val < m → m ≤ j.val →
          j.val + 1 < (n + 1) → w i < w j) ∨
        (∃ m : ℕ, 0 < m ∧ m + 1 < (n + 1) ∧ ∀ i j : Fin (n + 1), (w i).val < m → m ≤ (w j).val →
          (w j).val + 1 < (n + 1) → i < j))})
  obtain ⟨a₀,b₀,c₀⟩ := row_bounds (n := n) (m := x) (k := k) (c := 0)
    hn (by decide) (by unfold x; omega)
  obtain ⟨a₁,b₁,c₁⟩ := row_bounds (n := n) (m := y) (k := k) (c := 1)
    hn (by decide) (by unfold y; omega)
  have size : avoidanceCount n x + avoidanceCount n y ≤ U.ncard := by
    unfold U
    rw [Set.ncard_union_eq (row_disjoint n k) (Set.toFinite _) (Set.toFinite _)]
    exact Nat.add_le_add a₀ a₁
  have inj : Function.Injective (fun σ : Equiv.Perm (Fin (n + 1)) => σ.symm) := by
    intro σ ρ e
    change σ.symm = ρ.symm at e
    rw [← Equiv.symm_symm σ, e, Equiv.symm_symm]
  have uv : U.ncard ≤ V.ncard :=
    Set.ncard_le_ncard_of_injOn (fun σ => σ.symm) (fun _ h => h) inj.injOn (Set.toFinite _)
  have info : ∀ σ ∈ U, σ ∈ ({w : Equiv.Perm (Fin (n + 1)) | (Avoids1324 w ∧ inversions w = k ∧
      ¬ (∃ t u : ℕ, 0 < t ∧ t < u ∧ u < n + 1 ∧ (∀ i : Fin (n + 1), i.val < t ↔ (w i).val < t) ∧
      (∀ i : Fin (n + 1), i.val < u ↔ (w i).val < u))) ∧
      (∃ i : Fin (n + 1), (i.val ≤ 1 ∧ (w i).val = n) ∨ (i.val = n ∧ (w i).val ≤ 1))}) ∧
        ∃ i, i.val ≤ 1 ∧ (σ i).val = n := by
    rintro σ (h | h)
    · exact row_member (by decide) h
    · exact row_member (by decide) h
  have size_inter : (U ∩ V).ncard ≤ overlap := by
    have sub : U ∩ V ⊆ U ∩ ({σ : Equiv.Perm (Fin (n + 1)) | ∃ i, i.val = n ∧ (σ i).val ≤ 1}) := by
      rintro σ ⟨hu,hv⟩
      obtain ⟨i,hi,e⟩ := (info σ.symm hv).2
      exact ⟨hu, σ.symm i, e, by rw [Equiv.apply_symm_apply]; exact hi⟩
    refine le_trans (Set.ncard_le_ncard sub (Set.toFinite _)) ?_
    unfold U
    rw [Set.union_inter_distrib_right]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add b₀ b₁)
  have avoid_max : (U ∩ ({σ : Equiv.Perm (Fin (n + 1)) | ¬ (∃ m : ℕ, 0 < m ∧ m + 1 < (n + 1) ∧
      ∀ i j : Fin (n + 1), (σ i).val < m → m ≤ (σ j).val → (σ j).val + 1 < (n + 1) → i < j)})).ncard ≤
      ({τ : Equiv.Perm (Fin n) | (Avoids1324 τ ∧ inversions τ = x ∧ ¬ (∃ t : ℕ, 0 < t ∧ t < n ∧
      ∀ i : Fin n, i.val < t ↔ (τ i).val < t))}).ncard +
      ({τ : Equiv.Perm (Fin n) | (Avoids1324 τ ∧ inversions τ = y ∧ ¬ (∃ t : ℕ, 0 < t ∧ t < n ∧
      ∀ i : Fin n, i.val < t ↔ (τ i).val < t))}).ncard := by
    unfold U
    rw [Set.union_inter_distrib_right]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add c₀ c₁)
  have size_res : ((U ∪ V) ∩ R).ncard ≤ correction := by
    have left : (U ∩ R).ncard ≤ (U ∩ ({σ : Equiv.Perm (Fin (n + 1)) | ¬ (∃ m : ℕ,
        0 < m ∧ m + 1 < (n + 1) ∧ ∀ i j : Fin (n + 1), (σ i).val < m → m ≤ (σ j).val → (σ j).val +
        1 < (n + 1) → i < j)})).ncard := by
      refine Set.ncard_le_ncard ?_ (Set.toFinite _)
      rintro σ ⟨hu, -, hd⟩
      exact ⟨hu,fun h => hd (Or.inr (Or.inr (Or.inr h)))⟩
    have right : (V ∩ R).ncard ≤ (U ∩ ({σ : Equiv.Perm (Fin (n + 1)) | ¬ (∃ m : ℕ,
        0 < m ∧ m + 1 < (n + 1) ∧ ∀ i j : Fin (n + 1), (σ i).val < m → m ≤ (σ j).val → (σ j).val +
        1 < (n + 1) → i < j)})).ncard := by
      refine Set.ncard_le_ncard_of_injOn (fun σ => σ.symm) ?_ inj.injOn (Set.toFinite _)
      rintro σ ⟨hv, -, hd⟩
      refine ⟨hv, ?_⟩
      intro h
      have hh := (d4_iff σ.symm).1 h
      rw [Equiv.symm_symm] at hh
      exact hd (Or.inr (Or.inr (Or.inl hh)))
    unfold correction
    rw [Set.union_inter_distrib_right, two_mul]
    exact (Set.ncard_union_le _ _).trans
      (Nat.add_le_add (left.trans avoid_max) (right.trans avoid_max))
  have sub : U ∪ V ⊆ ({w : Equiv.Perm (Fin (n + 1)) | (Avoids1324 w ∧ inversions w = k ∧
      ¬ (∃ t u : ℕ, 0 < t ∧ t < u ∧ u < n + 1 ∧ (∀ i : Fin (n + 1), i.val < t ↔ (w i).val < t) ∧
      (∀ i : Fin (n + 1), i.val < u ↔ (w i).val < u))) ∧
      (∃ i : Fin (n + 1), (i.val ≤ 1 ∧ (w i).val = n) ∨ (i.val = n ∧ (w i).val ≤ 1))}) := by
    rintro σ (hu | hv)
    · exact (info σ hu).1
    · obtain ⟨⟨⟨ha, he, hc⟩, -⟩, i, hi, hmax⟩ := info σ.symm hv
      refine ⟨⟨(avoids_symm σ).1 ha, (inversions_symm σ).symm.trans he,
        fun h => hc ((two_cut_symm σ).2 h)⟩, σ.symm i, Or.inr ⟨hmax,?_⟩⟩
      rwa [Equiv.apply_symm_apply]
  have sub' : (U ∪ V) ∪ R ⊆ ({w : Equiv.Perm (Fin (n + 1)) | (Avoids1324 w ∧ inversions w = k ∧
      ¬ (∃ t u : ℕ, 0 < t ∧ t < u ∧ u < n + 1 ∧ (∀ i : Fin (n + 1), i.val < t ↔ (w i).val < t) ∧
      (∀ i : Fin (n + 1), i.val < u ↔ (w i).val < u))) ∧
      ((∃ i : Fin (n + 1), (i.val ≤ 1 ∧ (w i).val = n) ∨ (i.val = n ∧ (w i).val ≤ 1)) ∨
        ¬ ((∃ m : ℕ, 1 < m ∧ m < (n + 1) ∧ ∀ i j : Fin (n + 1), 0 < i.val → i.val < m → m ≤ j.val →
          w i < w j) ∨
        (∃ m : ℕ, 1 < m ∧ m < (n + 1) ∧ ∀ i j : Fin (n + 1), 0 < (w i).val → (w i).val < m →
          m ≤ (w j).val → i < j) ∨
        (∃ m : ℕ, 0 < m ∧ m + 1 < (n + 1) ∧ ∀ i j : Fin (n + 1), i.val < m → m ≤ j.val →
          j.val + 1 < (n + 1) → w i < w j) ∨
        (∃ m : ℕ, 0 < m ∧ m + 1 < (n + 1) ∧ ∀ i j : Fin (n + 1), (w i).val < m → m ≤ (w j).val →
          (w j).val + 1 < (n + 1) → i < j)))}) := by
    rintro σ (hu | ⟨⟨ha,he,hc⟩,hd⟩)
    · exact ⟨(sub hu).1, Or.inl (sub hu).2⟩
    · refine ⟨⟨ha,he,?_⟩, Or.inr hd⟩
      rintro ⟨t,u,ht,htu,hun,cut,-⟩
      exact hc ⟨t,ht,by omega,cut⟩
  have h₁ := Set.ncard_union_add_ncard_inter U V (Set.toFinite _) (Set.toFinite _)
  have h₂ := Set.ncard_union_add_ncard_inter (U ∪ V) R (Set.toFinite _) (Set.toFinite _)
  have hs := Set.ncard_le_ncard sub (Set.toFinite _)
  have hs' := Set.ncard_le_ncard sub' (Set.toFinite _)
  unfold elementary
  change _ ∧ 2 * _ + R.ncard ≤ _
  constructor <;> omega

/-- Numerical criterion for the remaining diagonals. The first alternative
is Meng's elementary comparison. The second is the strengthened comparison
using residuals at the next length, including the overlap correction. -/
theorem of_residual_counts {n k : ℕ} (hn : 2 ≤ n) (hk : n ≤ k)
    (h : let x := k - n
         let y := k - (n - 1)
         let elementary := 2 * (avoidanceCount n x + avoidanceCount n y)
         let overlap := ((if n - 1 ≤ x then avoidanceCount (n - 1) (x - (n - 1)) else 0) +
      (if n - 2 ≤ x then avoidanceCount (n - 1) (x - (n - 2)) else 0)) + ((if n - 1 ≤
        y then avoidanceCount (n - 1) (y - (n - 1)) else 0) +
      (if n - 2 ≤ y then avoidanceCount (n - 1) (y - (n - 2)) else 0))
         let correction := 2 * (({τ : Equiv.Perm (Fin n) | (Avoids1324 τ ∧ inversions τ = x ∧
             ¬ (∃ t : ℕ, 0 < t ∧ t < n ∧ ∀ i : Fin n, i.val < t ↔ (τ i).val < t))}).ncard +
             ({τ : Equiv.Perm (Fin n) | (Avoids1324 τ ∧ inversions τ = y ∧ ¬ (∃ t : ℕ, 0 < t ∧ t < n ∧
             ∀ i : Fin n, i.val < t ↔ (τ i).val < t))}).ncard)
         let residual := ({w : Equiv.Perm (Fin n) | (Avoids1324 w ∧ inversions w = k ∧
             ¬ (∃ t : ℕ, 0 < t ∧ t < n ∧ ∀ i : Fin n, i.val < t ↔ (w i).val < t)) ∧
      ¬ ((∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < i.val → i.val < m → m ≤ j.val → w i < w j) ∨
        (∃ m : ℕ, 1 < m ∧ m < n ∧ ∀ i j : Fin n, 0 < (w i).val → (w i).val < m → m ≤ (w j).val →
          i < j) ∨
        (∃ m : ℕ, 0 < m ∧ m + 1 < n ∧ ∀ i j : Fin n, i.val < m → m ≤ j.val → j.val + 1 < n →
          w i < w j) ∨
        (∃ m : ℕ, 0 < m ∧ m + 1 < n ∧ ∀ i j : Fin n, (w i).val < m → m ≤ (w j).val → (w j).val + 1 < n →
          i < j))}).ncard
         let nextResidual := ({w : Equiv.Perm (Fin (n + 1)) | (Avoids1324 w ∧ inversions w = k ∧
             ¬ (∃ t : ℕ, 0 < t ∧ t < (n + 1) ∧ ∀ i : Fin (n + 1), i.val < t ↔ (w i).val < t)) ∧
      ¬ ((∃ m : ℕ, 1 < m ∧ m < (n + 1) ∧ ∀ i j : Fin (n + 1), 0 < i.val → i.val < m → m ≤ j.val →
        w i < w j) ∨
        (∃ m : ℕ, 1 < m ∧ m < (n + 1) ∧ ∀ i j : Fin (n + 1), 0 < (w i).val → (w i).val < m →
          m ≤ (w j).val → i < j) ∨
        (∃ m : ℕ, 0 < m ∧ m + 1 < (n + 1) ∧ ∀ i j : Fin (n + 1), i.val < m → m ≤ j.val →
          j.val + 1 < (n + 1) → w i < w j) ∨
        (∃ m : ℕ, 0 < m ∧ m + 1 < (n + 1) ∧ ∀ i j : Fin (n + 1), (w i).val < m → m ≤ (w j).val →
          (w j).val + 1 < (n + 1) → i < j))}).ncard
         residual + overlap ≤ elementary ∨
           residual + overlap + correction ≤ elementary + nextResidual) :
    ({w : Equiv.Perm (Fin n) | (Avoids1324 w ∧ inversions w = k ∧ ¬ (∃ t : ℕ, 0 < t ∧ t < n ∧
      ∀ i : Fin n, i.val < t ↔ (w i).val < t))}).ncard ≤
      ({w : Equiv.Perm (Fin (n + 1)) | (Avoids1324 w ∧ inversions w = k ∧
      ¬ (∃ t u : ℕ, 0 < t ∧ t < u ∧ u < n + 1 ∧ (∀ i : Fin (n + 1), i.val < t ↔ (w i).val < t) ∧
      (∀ i : Fin (n + 1), i.val < u ↔ (w i).val < u)))}).ncard := by
  have b := complement_bounds hn hk
  dsimp only at h b
  rcases h with h | h
  · apply add_almost
    exact Nat.le_of_add_le_add_right (h.trans b.1)
  · apply add_almost_full
    exact Nat.le_of_add_le_add_right (Nat.le_of_add_le_add_right (h.trans b.2))

/-- Compare the residual sources on the first two new diagonals to
the four classes left unused by the almost decomposable injection. -/
def H1 : Prop :=
  ∀ n k : ℕ, 1 ≤ n → (k + 6 = 2 * n ∨ k + 5 = 2 * n) →
    ({w : Equiv.Perm (Fin n) |
      (Avoids1324 w ∧ inversions w = k ∧
        ¬ (∃ t : ℕ, 0 < t ∧ t < n ∧ ∀ i : Fin n, i.val < t ↔ (w i).val < t)) ∧
      ¬ ((∃ m : ℕ, 1 < m ∧ m < n ∧
            ∀ i j : Fin n, 0 < i.val → i.val < m → m ≤ j.val → w i < w j) ∨
         (∃ m : ℕ, 1 < m ∧ m < n ∧
            ∀ i j : Fin n, 0 < (w i).val → (w i).val < m → m ≤ (w j).val → i < j) ∨
         (∃ m : ℕ, 0 < m ∧ m + 1 < n ∧
            ∀ i j : Fin n, i.val < m → m ≤ j.val → j.val + 1 < n → w i < w j) ∨
         (∃ m : ℕ, 0 < m ∧ m + 1 < n ∧
            ∀ i j : Fin n, (w i).val < m → m ≤ (w j).val → (w j).val + 1 < n → i < j))}).ncard ≤
    ({w : Equiv.Perm (Fin (n + 1)) |
      (Avoids1324 w ∧ inversions w = k ∧
        ¬ (∃ t u : ℕ, 0 < t ∧ t < u ∧ u < n + 1 ∧
            (∀ i : Fin (n + 1), i.val < t ↔ (w i).val < t) ∧
            (∀ i : Fin (n + 1), i.val < u ↔ (w i).val < u))) ∧
      (∃ i : Fin (n + 1), (i.val ≤ 1 ∧ (w i).val = n) ∨ (i.val = n ∧ (w i).val ≤ 1))}).ncard

/-- The remaining eleven diagonals. At short lengths the four classes
alone can be too small, so this hypothesis retains the entire target. -/
def H2 : Prop :=
  ∀ n k : ℕ, 1 ≤ n → 2 * n ≤ k + 4 → k ≤ 2 * n + 6 →
    ({w : Equiv.Perm (Fin n) | Avoids1324 w ∧ inversions w = k ∧
      ¬ ∃ t : ℕ, 0 < t ∧ t < n ∧ ∀ i : Fin n, i.val < t ↔ (w i).val < t}).ncard ≤
    ({w : Equiv.Perm (Fin (n + 1)) | Avoids1324 w ∧ inversions w = k ∧
      ¬ ∃ t u : ℕ, 0 < t ∧ t < u ∧ u < n + 1 ∧
        (∀ i : Fin (n + 1), i.val < t ↔ (w i).val < t) ∧
        (∀ i : Fin (n + 1), i.val < u ↔ (w i).val < u)}).ncard

theorem main : H1 → H2 → OMA.R_arxiv_2609_06717_R1_H1_R1.H2 := by
  intro h₁ h₂ n k hn hlo hhi
  by_cases he : k + 6 = 2 * n ∨ k + 5 = 2 * n
  · exact add_almost n k (h₁ n k hn he)
  · exact h₂ n k hn (by omega) hhi

end OMA.R_arxiv_2609_06717_R1_H1_R1_H2_R1
