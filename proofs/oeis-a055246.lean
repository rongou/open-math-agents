import OMAStatements.S_oeis_a055246
import Mathlib

open OMA.S_oeis_a055246

def f (t : ℕ) : ℕ := Nat.ofDigits 3 (Nat.digits 2 t)

lemma fd (t : ℕ) : f (2 * t) = 3 * f t := by
  rcases t with _ | t
  · rfl
  · rw [f, Nat.digits_base_mul (by simp) (by simp), Nat.ofDigits_cons, ← f]; omega
lemma fo (t : ℕ) : f (2 * t + 1) = 3 * f t + 1 := by
  rw [f, Nat.digits_eq_cons_digits_div (by simp) (by omega), Nat.ofDigits_cons, ← f,
    show (2 * t + 1) / 2 = t by omega]
  omega
lemma gf (t : ℕ) : Gen (6 * f t + 1) := t.evenOddRec Gen.one
  (fun n ih => by rw [fd]; convert ih.f using 1; omega)
  (fun n ih => by rw [fo]; convert ih.g using 1; omega)

theorem OMA.solution : type_of% @OMA.S_oeis_a055246.main := by
  ext x
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨n, hn, rfl⟩
    have : a n = 6 * f (n - 1) + 1 := rfl
    rw [this]
    exact gf _
  · intro h
    have : ∃ t, x = 6 * f t + 1 := h.rec ⟨0, by simp [f]⟩
      (fun y _ ih => by obtain ⟨t, rfl⟩ := ih; exact ⟨2 * t, by rw [fd]; omega⟩)
      (fun y _ ih => by obtain ⟨t, rfl⟩ := ih; exact ⟨2 * t + 1, by rw [fo]; omega⟩)
    obtain ⟨t, rfl⟩ := this
    exact ⟨t + 1, by omega, by show a (t + 1) = 6 * f t + 1; simp [a, f]⟩
