import OMAReductions.R_oeis_a208249_R1
import Mathlib

namespace PracAux

def Good (s : Finset ℕ) : Prop := ∀ k ≤ ∑ d ∈ s, d, ∃ t ⊆ s, ∑ d ∈ t, d = k

lemma good_empty : Good ∅ := by
  intro k hk
  exact ⟨∅, by simp, by simp at hk; simp [hk]⟩

lemma good_insert (s : Finset ℕ) (x : ℕ) (hs : Good s) (hx : x ∉ s)
    (hle : x ≤ ∑ d ∈ s, d + 1) : Good (insert x s) := by
  intro k hk
  rw [Finset.sum_insert hx] at hk
  by_cases h : k ≤ ∑ d ∈ s, d
  · obtain ⟨t, ht, hts⟩ := hs k h
    exact ⟨t, ht.trans (Finset.subset_insert _ _), hts⟩
  · obtain ⟨t, ht, hts⟩ := hs (k - x) (by omega)
    have hxt : x ∉ t := fun h => hx (ht h)
    refine ⟨insert x t, Finset.insert_subset_insert _ ht, ?_⟩
    rw [Finset.sum_insert hxt, hts]; omega

def ok (m : ℕ) : ℕ → ℕ → ℕ → Bool
  | _, _, 0 => true
  | d, s, r + 1 => if m % d = 0 then (decide (d ≤ s + 1) && ok m (d + 1) (s + d) r)
      else ok m (d + 1) s r

def F (m d : ℕ) : Finset ℕ := (Finset.Ico 1 d).filter (· ∣ m)

lemma F_succ (m d : ℕ) (hd : 1 ≤ d) :
    F m (d + 1) = if d ∣ m then insert d (F m d) else F m d := by
  unfold F
  rw [Nat.Ico_succ_right_eq_insert_Ico hd, Finset.filter_insert]

lemma ok_good (m : ℕ) : ∀ r d s, 1 ≤ d → Good (F m d) → s = ∑ e ∈ F m d, e →
    ok m d s r = true → Good (F m (d + r)) := by
  intro r
  induction r with
  | zero => intro d s _ h _ _; simpa using h
  | succ r ih =>
    intro d s hd hg hs hok
    have hnot : d ∉ F m d := by simp [F]
    rw [show d + (r + 1) = (d + 1) + r by omega]
    simp only [ok] at hok
    split_ifs at hok with hm
    · have hdm : d ∣ m := Nat.dvd_of_mod_eq_zero hm
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      apply ih (d + 1) (s + d) (by omega) _ _ hok.2
      · rw [F_succ m d hd, if_pos hdm]; exact good_insert _ _ hg hnot (by omega)
      · rw [F_succ m d hd, if_pos hdm, Finset.sum_insert hnot]; omega
    · have hdm : ¬ d ∣ m := fun h => hm (Nat.mod_eq_zero_of_dvd h)
      apply ih (d + 1) s (by omega) _ _ hok
      · rw [F_succ m d hd, if_neg hdm]; exact hg
      · rw [F_succ m d hd, if_neg hdm]; exact hs

lemma good_divisors (m : ℕ) (h : ok m 1 0 m = true) : Good m.divisors := by
  have := ok_good m m 1 0 le_rfl (by simp [F]; exact good_empty) (by simp [F]) h
  have e : F m (1 + m) = m.divisors := by
    ext x; simp [F, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; refine ⟨h3, ?_⟩; rintro rfl; omega
    · rintro ⟨h3, h4⟩; refine ⟨⟨Nat.pos_of_dvd_of_pos h3 (Nat.pos_of_ne_zero h4), ?_⟩, h3⟩
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero h4) h3; omega
  rwa [e] at this

end PracAux

open OMA.S_oeis_a208249 in
lemma prac_of (m : ℕ) (hm : 0 < m) (h : PracAux.ok m 1 0 m = true) : IsPractical m := by
  refine ⟨hm, fun k hk => PracAux.good_divisors m h k ?_⟩
  calc k ≤ m := hk
    _ ≤ ∑ d ∈ m.divisors, d := Finset.single_le_sum (f := id) (by simp) (by simp; omega)

open OMA.S_oeis_a208249 in
lemma w (p : ℕ) (hp : Nat.Prime p) (h1 : PracAux.ok (p-1) 1 0 (p-1) = true)
    (h2 : PracAux.ok (p+1) 1 0 (p+1) = true) (h0 : 2 ≤ p) :
    Nat.Prime p ∧ IsPractical (p - 1) ∧ IsPractical (p + 1) :=
  ⟨hp, prac_of _ (by omega) h1, prac_of _ (by omega) h2⟩

theorem OMA.solution : OMA.R_oeis_a208249_R1.H1 := by
  unfold OMA.R_oeis_a208249_R1.H1
  intro n h8 h3
  have k : ∀ p, Nat.Prime p → PracAux.ok (p-1) 1 0 (p-1) = true →
      PracAux.ok (p+1) 1 0 (p+1) = true → n < p → p < 2 * n →
      ∃ p : ℕ, n < p ∧ p < 2 * n ∧ Nat.Prime p ∧ OMA.S_oeis_a208249.IsPractical (p - 1) ∧
        OMA.S_oeis_a208249.IsPractical (p + 1) :=
    fun p hp a b c d => ⟨p, c, d, w p hp a b (hp.two_le)⟩
  by_cases c1 : n < 17
  · exact k 17 (by norm_num) (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  by_cases c2 : n < 31
  · exact k 31 (by norm_num) (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  by_cases c3 : n < 41
  · exact k 41 (by norm_num) (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  by_cases c4 : n < 79
  · exact k 79 (by norm_num) (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  by_cases c5 : n < 127
  · exact k 127 (by norm_num) (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  by_cases c6 : n < 199
  · exact k 199 (by norm_num) (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  by_cases c7 : n < 379
  · exact k 379 (by norm_num) (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  by_cases c8 : n < 727
  · exact k 727 (by norm_num) (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  by_cases c9 : n < 1409
  · exact k 1409 (by norm_num) (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  by_cases c10 : n < 2753
  · exact k 2753 (by norm_num) (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  · exact k 5237 (by norm_num) (by decide +kernel) (by decide +kernel) (by omega) (by omega)
