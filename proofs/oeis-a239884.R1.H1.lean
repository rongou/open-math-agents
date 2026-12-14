import OMAReductions.R_oeis_a239884_R1
import Mathlib.Tactic

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

private lemma smallPrimes_cover : ∀ q < 32, q.Prime → q ∈ smallPrimes := by decide +kernel
private lemma smallPrimes_ge2 : ∀ q ∈ smallPrimes, 2 ≤ q := by decide +kernel

private def isPrimeB (p : ℕ) : Bool :=
  decide (2 ≤ p) && smallPrimes.all (fun q => decide (p < q * q ∨ p % q ≠ 0))

private lemma isPrimeB_sound (p : ℕ) (hp : p < 1024) (h : isPrimeB p = true) : p.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with ⟨hp2, hall⟩
  by_contra hnp
  have h1 : p ≠ 1 := by omega
  have hmf : p.minFac.Prime := Nat.minFac_prime h1
  have hsq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
  have hlt : p.minFac < 32 := by nlinarith
  have hmem : p.minFac ∈ smallPrimes := smallPrimes_cover p.minFac hlt hmf
  have hq := hall p.minFac hmem
  have hdvd : p % p.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p)
  rcases hq with hlt2 | hne
  · nlinarith
  · exact hne hdvd

private lemma isPrimeB_complete (p : ℕ) (hp : p.Prime) : isPrimeB p = true := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨hp.two_le, fun q hq => ?_⟩
  by_cases hlt : p < q * q
  · exact Or.inl hlt
  · right
    intro hmod
    have hq2 := smallPrimes_ge2 q hq
    rcases hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hmod) with rfl | rfl
    · omega
    · nlinarith

private lemma isPrimeB_iff (p : ℕ) (hp : p < 1024) : isPrimeB p = true ↔ p.Prime :=
  ⟨isPrimeB_sound p hp, isPrimeB_complete p⟩

private def piTable : List ℕ := [
  0, 0, 1, 2, 2, 3, 3, 4, 4, 4, 4, 5, 5, 6, 6, 6, 6, 7, 7, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 10,
  10, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 13, 13, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 17,
  17, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 20, 20, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 24,
  24, 24, 24, 24, 24, 24, 24, 25, 25, 25, 25, 26, 26, 27, 27, 27, 27, 28, 28, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30,
  30, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 32, 32, 32, 32, 32, 32, 33, 33, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 35,
  35, 36, 36, 36, 36, 36, 36, 37, 37, 37, 37, 37, 37, 38, 38, 38, 38, 39, 39, 39, 39, 39, 39, 40, 40, 40, 40, 40, 40, 41,
  41, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 43, 43, 44, 44, 44, 44, 45, 45, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46,
  46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 48, 48, 48, 48, 49, 49, 50, 50, 50, 50, 51, 51, 51, 51, 51, 51, 52,
  52, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 54, 54, 54, 54, 54, 54, 55, 55, 55, 55, 55, 55, 56, 56, 56, 56, 56, 56, 57,
  57, 58, 58, 58, 58, 58, 58, 59, 59, 59, 59, 60, 60, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 62, 62, 62, 62, 62, 62, 62,
  62, 62, 62, 62, 62, 62, 62, 63, 63, 63, 63, 64, 64, 65, 65, 65, 65, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66,
  66, 67, 67, 67, 67, 67, 67, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 69, 69, 70, 70, 70, 70, 71, 71, 71, 71, 71, 71, 72,
  72, 72, 72, 72, 72, 72, 72, 73, 73, 73, 73, 73, 73, 74, 74, 74, 74, 74, 74, 75, 75, 75, 75, 76, 76, 76, 76, 76, 76, 77,
  77, 77, 77, 77, 77, 77, 77, 78, 78, 78, 78, 79, 79, 79, 79, 79, 79, 79, 79, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 81,
  81, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 83, 83, 84, 84, 84, 84, 84, 84, 85, 85, 85, 85, 86, 86, 86, 86, 86, 86, 87,
  87, 87, 87, 87, 87, 87, 87, 88, 88, 88, 88, 89, 89, 90, 90, 90, 90, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 92,
  92, 92, 92, 92, 92, 92, 92, 93, 93, 93, 93, 94, 94, 94, 94, 94, 94, 94, 94, 95, 95, 95, 95, 96, 96, 96, 96, 96, 96, 97,
  97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 98, 98, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99,
  99, 100, 100, 100, 100, 100, 100, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 102, 102, 102, 102, 102, 102, 103, 103, 103, 103, 103, 103, 104,
  104, 105, 105, 105, 105, 105, 105, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 107, 107, 107, 107, 107, 107, 108, 108, 108, 108, 108, 108, 109,
  109, 110, 110, 110, 110, 110, 110, 111, 111, 111, 111, 111, 111, 112, 112, 112, 112, 113, 113, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114,
  114, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 116, 116, 117, 117, 117, 117, 118, 118, 118, 118, 118, 118, 119, 119, 119, 119, 119, 119, 120,
  120, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 122, 122, 122, 122, 123, 123, 123, 123, 123, 123, 124, 124, 124, 124, 124, 124, 124,
  124, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 126, 126, 126, 126, 126, 126, 126, 126, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 128,
  128, 128, 128, 128, 128, 128, 128, 129, 129, 129, 129, 129, 129, 130, 130, 130, 130, 130, 130, 131, 131, 131, 131, 132, 132, 132, 132, 132, 132, 132,
  132, 133, 133, 133, 133, 133, 133, 134, 134, 134, 134, 135, 135, 135, 135, 135, 135, 135, 135, 136, 136, 136, 136, 137, 137, 137, 137, 137, 137, 137,
  137, 137, 137, 137, 137, 137, 137, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 140,
  140, 141, 141, 141, 141, 141, 141, 141, 141, 141, 141, 142, 142, 143, 143, 143, 143, 144, 144, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 146,
  146, 146, 146, 146, 146, 146, 146, 146, 146, 146, 146, 146, 146, 147, 147, 147, 147, 148, 148, 149, 149, 149, 149, 150, 150, 150, 150, 150, 150, 150,
  150, 150, 150, 150, 150, 150, 150, 151, 151, 151, 151, 152, 152, 153, 153, 153, 153, 154, 154, 154, 154, 154, 154, 154, 154, 154, 154, 154, 154, 154,
  154, 154, 154, 154, 154, 154, 154, 155, 155, 155, 155
]

private def checkPi : ℕ → ℕ → List ℕ → Bool
  | _, _, [] => true
  | m, c, v :: rest =>
    let c' := c + if isPrimeB m then 1 else 0
    decide (m < 1024 ∧ v = c') && checkPi (m + 1) c' rest

private lemma checkPi_sound : ∀ (L : List ℕ) (m c : ℕ),
    c = Nat.count Nat.Prime m →
    checkPi m c L = true →
    ∀ j : ℕ, j < L.length → L.getD j 0 = Nat.primeCounting (m + j) := by
  intro L
  induction L with
  | nil => intro _ _ _ _ j hj; simp at hj
  | cons v tl ih =>
    intro m c hc h j hj
    simp only [checkPi, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨hmlt, hv⟩, hrest⟩
    have hstep : c + (if isPrimeB m = true then 1 else 0) = Nat.count Nat.Prime (m + 1) := by
      rw [Nat.count_succ, hc]
      by_cases hp : m.Prime
      · have hb : isPrimeB m = true := isPrimeB_complete m hp
        simp [hp, hb]
      · have hb : isPrimeB m ≠ true := fun ht => hp (isPrimeB_sound m hmlt ht)
        simp [hp, hb]
    cases j with
    | zero =>
      simp only [List.getD_cons_zero, Nat.add_zero, Nat.primeCounting, Nat.primeCounting']
      rw [hv, hstep]
    | succ j' =>
      simp only [List.getD_cons_succ]
      simp only [List.length_cons] at hj
      have hrec := ih (m + 1) (c + if isPrimeB m = true then 1 else 0) hstep hrest j' (by omega)
      rw [show m + (j' + 1) = m + 1 + j' by omega]
      exact hrec

private lemma piTable_ok : checkPi 0 0 piTable = true := by decide +kernel
private lemma piTable_len : piTable.length = 911 := by decide +kernel

private lemma piTable_eq (m : ℕ) (hm : m ≤ 910) : piTable.getD m 0 = Nat.primeCounting m := by
  have h := checkPi_sound piTable 0 0 (by simp) piTable_ok m
  rw [piTable_len, Nat.zero_add] at h
  exact h (by omega)

private def witnesses : List (ℕ × ℕ) := [
  (1, 0), (1, 0), (1, 1), (1, 1), (4, 2), (3, 2), (3, 2), (3, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2),
  (6, 3), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2),
  (3, 3), (3, 3), (3, 3), (3, 3), (3, 3), (3, 3), (7, 4), (7, 4), (7, 4), (13, 5), (6, 4), (2, 3), (2, 3), (2, 3), (2, 3),
  (2, 3), (2, 3), (2, 3), (2, 3), (2, 3), (2, 3), (2, 3), (2, 3), (2, 3), (5, 4), (16, 6), (9, 5), (9, 5), (9, 5), (9, 5),
  (4, 4), (4, 4), (4, 4), (4, 4), (4, 4), (4, 4), (4, 4), (4, 4), (4, 4), (13, 6)
]

private def checkFrom : ℕ → List (ℕ × ℕ) → List ℕ → Bool
  | _, [], _ => true
  | n, (k, s) :: rest, P =>
    let p1 := P.getD (k * n) 0
    decide (1 ≤ k ∧ k ≤ n ∧ k * n ≤ 910 ∧ p1 ≤ 910 ∧ P.getD p1 0 = s * s) &&
      checkFrom (n + 1) rest P

private lemma checkFrom_sound : ∀ (i : ℕ) (L : List (ℕ × ℕ)) (P : List ℕ),
    (∀ m ≤ 910, P.getD m 0 = Nat.primeCounting m) →
    checkFrom i L P = true →
    ∀ n : ℕ, i ≤ n → n < i + L.length →
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ IsSquare (Nat.primeCounting (Nat.primeCounting (k * n))) := by
  intro i L P hP
  induction L generalizing i with
  | nil => intro _ n h1 h2; simp at h2; omega
  | cons hd tl ih =>
    rcases hd with ⟨k, s⟩
    intro h n h1 h2
    simp only [checkFrom, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨hk1, hkn, hknm, hp1m, hsq⟩, hrest⟩
    by_cases hni : n = i
    · subst hni
      have he1 : P.getD (k * n) 0 = Nat.primeCounting (k * n) := hP (k * n) hknm
      have he2 : P.getD (P.getD (k * n) 0) 0 = Nat.primeCounting (P.getD (k * n) 0) := hP _ hp1m
      rw [he2, he1] at hsq
      exact ⟨k, hk1, hkn, ⟨s, hsq⟩⟩
    · simp only [List.length_cons] at h2
      exact ih (i + 1) hrest n (by omega) (by omega)

private lemma witnesses_ok : checkFrom 1 witnesses piTable = true := by decide +kernel
private lemma witnesses_len : witnesses.length = 70 := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a239884_R1.H1 := by
  intro n hle hge
  have h := checkFrom_sound 1 witnesses piTable piTable_eq witnesses_ok n hge
  rw [witnesses_len] at h
  exact h (by omega)
