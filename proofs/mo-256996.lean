import OMAStatements.S_mo_256996
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open OMA.S_mo_256996

namespace OMA.P_mo_256996

def P (e : Nat → Int) (d k : Nat) : Int := (Finset.range k).sum (fun i => e i * e (i+d))

lemma P_succ (e : Nat → Int) (d k : Nat) : P e d (k+1) = P e d k + e k * e (k+d) := by
  simp [P, Finset.sum_range_succ]

lemma P_zero (e : Nat → Int) (d : Nat) : P e d 0 = 0 := by
  simp [P]

lemma scan_succ (e : Nat → Int) (d k : Nat) : scan e d (k+1) =
    ((scan e d k).1 + e k * e (k+d),
     min (scan e d k).2.1 ((scan e d k).1 + e k * e (k+d)),
     max (scan e d k).2.2 ((scan e d k).1 + e k * e (k+d))) := rfl

lemma scan_spec (e : Nat → Int) (d : Nat) : ∀ k, (scan e d k).1 = P e d k ∧
    (∀ i ≤ k, (scan e d k).2.1 ≤ P e d i ∧ P e d i ≤ (scan e d k).2.2) ∧
    (∃ a ≤ k, (scan e d k).2.1 = P e d a) ∧ (∃ b ≤ k, (scan e d k).2.2 = P e d b)
  | 0 => by
    have h0 : scan e d 0 = (0, 0, 0) := rfl
    rw [h0]
    refine ⟨(P_zero e d).symm, ?_, ⟨0, le_refl _, (P_zero e d).symm⟩, ⟨0, le_refl _, (P_zero e d).symm⟩⟩
    intro i hi
    have : i = 0 := by omega
    subst this
    rw [P_zero]
    exact ⟨le_refl _, le_refl _⟩
  | k+1 => by
    obtain ⟨h1, h2, ⟨a, ha, ha'⟩, ⟨b, hb, hb'⟩⟩ := scan_spec e d k
    have hP := P_succ e d k
    rw [scan_succ]
    refine ⟨by rw [h1, hP], ?_, ?_, ?_⟩
    · intro i hi
      rcases Nat.lt_or_ge i (k+1) with h | h
      · have := h2 i (by omega)
        exact ⟨le_trans (min_le_left _ _) this.1, le_trans this.2 (le_max_left _ _)⟩
      · have : i = k+1 := by omega
        subst this
        rw [h1, ← hP]
        exact ⟨min_le_right _ _, le_max_right _ _⟩
    · rcases le_total (scan e d k).2.1 ((scan e d k).1 + e k * e (k+d)) with h | h
      · exact ⟨a, by omega, by rw [min_eq_left h, ha']⟩
      · exact ⟨k+1, le_refl _, by rw [min_eq_right h, h1, hP]⟩
    · rcases le_total (scan e d k).2.2 ((scan e d k).1 + e k * e (k+d)) with h | h
      · exact ⟨k+1, le_refl _, by rw [max_eq_right h, h1, hP]⟩
      · exact ⟨b, by omega, by rw [max_eq_left h, hb']⟩

lemma window (e : Nat → Int) (d1 d m : Nat) :
    (Finset.range m).sum (fun i => e (i+d1) * e (i+(d1+d))) = P e d (d1+m) - P e d d1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, show d1 + (m+1) = (d1+m)+1 by omega, P_succ,
      show m + (d1+d) = d1+m+d by omega, show m + d1 = d1 + m by omega]
    ring

lemma fast_eq (N : Nat) (e : Nat → Int) : fast N e = (Finset.range N).sup (fun j =>
    ((scan e (j+1) (N-(j+1))).2.2 - (scan e (j+1) (N-(j+1))).2.1).toNat) := rfl

end OMA.P_mo_256996

open OMA.P_mo_256996 in
theorem OMA.solution : type_of% @OMA.S_mo_256996.main := by
  intro N e
  apply le_antisymm
  · unfold brute
    apply Finset.sup_le
    intro d2 hd2
    rw [Finset.mem_range] at hd2
    apply Finset.sup_le
    intro d1 hd1
    rw [Finset.mem_range] at hd1
    apply Finset.sup_le
    intro m hm
    rw [Finset.mem_range] at hm
    obtain ⟨d, rfl⟩ : ∃ d, d2 = d1 + d := ⟨d2 - d1, by omega⟩
    rw [window]
    obtain ⟨-, h2, -, -⟩ := scan_spec e d (N - d)
    have hj : d - 1 < N := by omega
    rw [fast_eq]
    apply Finset.le_sup_of_le (Finset.mem_range.2 hj)
    have hd : d - 1 + 1 = d := by omega
    simp only [hd]
    have ha := h2 d1 (by omega)
    have hb := h2 (d1 + m) (by omega)
    omega
  · rw [fast_eq]
    apply Finset.sup_le
    intro j hj
    rw [Finset.mem_range] at hj
    obtain ⟨-, -, ⟨a, ha, ha'⟩, ⟨b, hb, hb'⟩⟩ := scan_spec e (j+1) (N-(j+1))
    rw [ha', hb']
    by_cases hab : P e (j+1) b - P e (j+1) a ≤ 0
    · have : (P e (j+1) b - P e (j+1) a).toNat = 0 := by omega
      rw [this]
      exact Nat.zero_le _
    · have hne : a ≠ b := by
        intro h; subst h; simp at hab
      have key : (P e (j+1) b - P e (j+1) a).toNat =
          ((Finset.range (max a b - min a b)).sum
            (fun i => e (i + min a b) * e (i + (min a b + (j+1))))).natAbs := by
        rw [window]
        rcases le_total a b with h | h
        · rw [min_eq_left h, max_eq_right h]
          rw [show a + (b - a) = b by omega]
          omega
        · rw [min_eq_right h, max_eq_left h]
          rw [show b + (a - b) = a by omega]
          omega
      rw [key]
      unfold brute
      have hm1 : min a b < max a b := by omega
      apply Finset.le_sup_of_le (Finset.mem_range.2 (show min a b + (j+1) < N by omega))
      apply Finset.le_sup_of_le (Finset.mem_range.2 (show min a b < min a b + (j+1) by omega))
      apply Finset.le_sup_of_le (Finset.mem_range.2
        (show max a b - min a b < N - (min a b + (j+1)) + 1 by omega))
      exact le_refl _
