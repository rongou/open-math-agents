import OMAReductions.R_oeis_a309200_R1


/-!
The Catalan recurrence gives `(n + 2) ∣ 6 * catalan n`. Thus every positive
integer divides Catalan numbers at an infinite arithmetic progression of
indices. If it were never chosen, the greedy choices at all these indices
would be distinct integers in a finite interval.
-/

namespace A309200Proof

open OMA.S_oeis_a309200

private lemma recurrence (n : ℕ) :
    (n + 2) * catalan (n + 1) = 2 * (2 * n + 1) * catalan n := by
  have h := Nat.succ_mul_centralBinom_succ n
  rw [← succ_mul_catalan_eq_centralBinom (n + 1), ← succ_mul_catalan_eq_centralBinom n] at h
  apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n)
  nlinarith only [h]

private lemma cat_pos (n : ℕ) : 0 < catalan n := by
  have h := Nat.centralBinom_pos n
  rw [← succ_mul_catalan_eq_centralBinom n] at h
  apply Nat.pos_of_ne_zero
  intro hz
  simp [hz] at h

private lemma cat_strict : StrictMono (fun n : ℕ => catalan (n + 1)) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have h := Nat.mul_lt_mul_of_pos_right
    (show (n + 1) + 2 < 2 * (2 * (n + 1) + 1) by omega) (cat_pos (n + 1))
  rw [← recurrence] at h
  exact Nat.lt_of_mul_lt_mul_left h

private lemma denominator_dvd (n : ℕ) : n + 2 ∣ 6 * catalan n := by
  have h : (n + 2) * (4 * catalan n) = (n + 2) * catalan (n + 1) + 6 * catalan n := by
    rw [recurrence]
    ring
  refine ⟨4 * catalan n - catalan (n + 1), ?_⟩
  rw [Nat.mul_sub]
  omega

private lemma mem_used {x : ℕ} (n : ℕ) : x ∈ used n ↔ ∃ j < n, a j = x := by
  induction n with
  | zero => simp [used]
  | succ n ih =>
    change (x = a n ∨ x ∈ used n) ↔ _
    rw [ih]
    constructor
    · rintro (rfl | ⟨j, hj, hx⟩)
      · exact ⟨n, Nat.lt_succ_self n, rfl⟩
      · exact ⟨j, by omega, hx⟩
    · rintro ⟨j, hj, hx⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
      · exact Or.inr ⟨j, h, hx⟩
      · exact Or.inl hx.symm

private lemma choice_mem (n : ℕ) : a n ∈ candidates n (used n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    apply Nat.sInf_mem
    refine ⟨catalan (n + 1), cat_pos _, dvd_rfl, ?_⟩
    intro h
    obtain ⟨j, hj, he⟩ := (mem_used n).mp h
    have hle := Nat.le_of_dvd (cat_pos (j + 1)) (ih j hj).2.1
    rw [he] at hle
    exact (not_lt_of_ge hle) (cat_strict hj)

private lemma choices_injective : Function.Injective a := by
  have sep {i j : ℕ} (hij : i < j) : a i ≠ a j := by
    intro h
    exact (choice_mem j).2.2 ((mem_used j).mpr ⟨i, hij, h⟩)
  intro i j h
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (sep hij h).elim
  · exact hij
  · exact (sep hij h.symm).elim

private lemma coverage (m : ℕ) : m + 1 ∈ Set.range a := by
  let idx (k : ℕ) := 6 * (m + 1) * k + (6 * m + 3)
  have hmono : StrictMono idx := by
    apply strictMono_nat_of_lt_succ
    intro k
    exact Nat.add_lt_add_right
      (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self k) (by omega : 0 < 6 * (m + 1))) _
  have hd (k : ℕ) : m + 1 ∣ catalan (idx k + 1) := by
    have hidx : 6 * (m + 1) ∣ (idx k + 1) + 2 := ⟨k + 1, by dsimp [idx]; ring⟩
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 6)).mp
      (dvd_trans hidx (denominator_dvd (idx k + 1)))
  by_contra absent
  apply Set.infinite_range_of_injective (choices_injective.comp hmono.injective)
  apply (Set.finite_Iic (m + 1)).subset
  rintro _ ⟨k, rfl⟩
  apply Nat.sInf_le
  refine ⟨Nat.succ_pos m, hd k, ?_⟩
  intro hu
  obtain ⟨j, _, hj⟩ := (mem_used _).mp hu
  exact absent ⟨j, hj⟩

theorem result : Function.Injective a ∧ Set.range a = {m | 0 < m} := by
  refine ⟨choices_injective, Set.ext fun m => ⟨?_, ?_⟩⟩
  · rintro ⟨j, rfl⟩
    exact (choice_mem j).1
  · cases m with
    | zero => exact fun h => (Nat.lt_irrefl 0 h).elim
    | succ n => exact fun _ => coverage n

end A309200Proof

theorem N5Wrap_oeis_a309200.rootMain : type_of% @OMA.S_oeis_a309200.main := A309200Proof.result

theorem OMA.solution : OMA.R_oeis_a309200_R1.H1 := N5Wrap_oeis_a309200.rootMain.1
