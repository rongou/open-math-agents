import OMAStatements.S_mo_513979
import Mathlib
open OMA.S_mo_513979
private theorem a {n} (E : Finset (Fin n × Fin n)) (S : Finset (Fin n)) : (missed E S).card = 0 ↔ Cover E S := by
  simp [missed, Cover, Classical.or_iff_not_imp_left]

private theorem b {n} {E : Finset (Fin n × Fin n)} {w : Fin n → ℕ} {S : Finset (Fin n)} (h : Cover E S) : value (code E w S) = ((S.sum w : ℕ) : Ordinal) := by simp [value, code, (a E S).2 h]
private theorem c {n} {E : Finset (Fin n × Fin n)} {w : Fin n → ℕ} {S : Finset (Fin n)} (h : ¬ Cover E S) : Ordinal.omega0 ≤ value (code E w S) := by
  have d : 1 ≤ (missed E S).card := Nat.one_le_iff_ne_zero.mpr (fun z => h ((a E S).1 z))
  have e : (1 : Ordinal.{0}) ≤ ((missed E S).card : Ordinal) := by exact_mod_cast d
  change Ordinal.omega0 ≤ Ordinal.omega0 * ((missed E S).card : Ordinal) + ((S.sum w : ℕ) : Ordinal)
  calc
    _ = Ordinal.omega0 * 1 := (mul_one _).symm
    _ ≤ Ordinal.omega0 * ((missed E S).card : Ordinal) := by gcongr
    _ ≤ _ := le_self_add

theorem OMA.solution : type_of% @OMA.S_mo_513979.main := by
  intro n E w S
  constructor
  · intro h
    have f : Cover E S := by
      by_contra i
      have j : Cover E Finset.univ := by intro e he; simp
      have k := h Finset.univ
      rw [b j] at k
      exact (Ordinal.natCast_lt_omega0 _).not_ge ((c (w := w) i).trans k)
    refine ⟨f, fun T ht => ?_⟩
    have l := h T
    rw [b f, b ht] at l
    exact_mod_cast l
  · rintro ⟨f, h⟩ T
    rw [b f]
    by_cases m : Cover E T
    · rw [b m]
      exact_mod_cast h T m
    · exact (Ordinal.natCast_lt_omega0 _).le.trans (c m)
