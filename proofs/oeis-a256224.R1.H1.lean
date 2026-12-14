import OMAReductions.R_oeis_a256224_R1
import Mathlib

/-!
The first 206 terms of A256224 are certified by a Boolean checker evaluated in the kernel.
For each new term v, checkStep verifies that v is admissible (not used, gcd with the last
term is 1, gcd with the term before is a prime power) and that every m < v is rejected, so
v is the sInf in the definition of f. Prime powers g < 512 are decided by ppB: g > 1 and
g divides (minFac g)^9, with minFac computed by a fuelled search proven equal to Nat.minFac.
The resulting list f 203 contains every m with 1 ≤ m ≤ 100.
-/

namespace OMA.P_oeis_a256224_R1_H1
open OMA.S_oeis_a256224
open OMA.R_oeis_a256224_R1

def sfA (g : ℕ) : ℕ → ℕ → ℕ
  | d, 0 => d
  | d, n + 1 => if g % d = 0 then d else sfA g (d + 1) n

def sf (g : ℕ) : ℕ := sfA g 2 g

lemma sfA_eq (g : ℕ) (hg : 2 ≤ g) : ∀ n d, 2 ≤ d → d ≤ g.minFac → g.minFac ≤ d + n →
    sfA g d n = g.minFac := by
  intro n
  induction n with
  | zero => intro d _ h1 h2; simp only [sfA]; omega
  | succ n ih =>
    intro d hd h1 h2
    simp only [sfA]
    split_ifs with h
    · have := Nat.minFac_le_of_dvd hd (Nat.dvd_of_mod_eq_zero h)
      omega
    · have hne : d ≠ g.minFac := by
        rintro rfl
        exact h (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd g))
      exact ih (d + 1) (by omega) (by omega) (by omega)

lemma sf_eq (g : ℕ) (hg : 2 ≤ g) : sf g = g.minFac :=
  sfA_eq g hg g 2 le_rfl (Nat.Prime.two_le (Nat.minFac_prime (by omega)))
    (by have := Nat.minFac_le (show 0 < g by omega); omega)

def ppB (g : ℕ) : Bool := 1 < g && (sf g) ^ 9 % g == 0

lemma ppB_iff (g : ℕ) (hg : g < 512) : ppB g = true ↔ IsPrimePow g := by
  unfold ppB
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨h1, h9⟩
    rw [sf_eq g h1] at h9
    have hp := Nat.minFac_prime (show g ≠ 1 by omega)
    obtain ⟨j, hj, hjg⟩ := (Nat.dvd_prime_pow hp).mp (Nat.dvd_of_mod_eq_zero h9)
    refine ⟨g.minFac, j, hp.prime, ?_, hjg.symm⟩
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp at hjg; omega
    · exact hj0
  · rintro ⟨q, j, hq, hj, rfl⟩
    have hq' : q.Prime := Nat.prime_iff.mpr hq
    have h1 : 1 < q ^ j := Nat.one_lt_pow hj.ne' hq'.one_lt
    refine ⟨h1, ?_⟩
    rw [sf_eq _ h1]
    have hmf : (q ^ j).minFac = q := by
      have hmp := Nat.minFac_prime (show q ^ j ≠ 1 by omega)
      exact (Nat.prime_dvd_prime_iff_eq hmp hq').mp
        (hmp.dvd_of_dvd_pow (Nat.minFac_dvd (q ^ j)))
    rw [hmf]
    have hj9 : j ≤ 9 := by
      by_contra hc
      have h2 : 2 ^ 10 ≤ q ^ j :=
        le_trans (Nat.pow_le_pow_left hq'.two_le 10) (Nat.pow_le_pow_right hq'.pos (by omega))
      omega
    exact Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow q hj9)

def rej (x y : ℕ) (L : List ℕ) (m : ℕ) : Bool :=
  !(Nat.gcd x m == 1) || !(ppB (Nat.gcd y m)) || L.contains m

def allRej (x y : ℕ) (L : List ℕ) : ℕ → Bool
  | 0 => true
  | m + 1 => rej x y L m && allRej x y L m

lemma allRej_spec {x y : ℕ} {L : List ℕ} :
    ∀ {n m : ℕ}, allRej x y L n = true → m < n → rej x y L m = true
  | 0, _, _, hm => by omega
  | n + 1, m, h, hm => by
    simp only [allRej, Bool.and_eq_true] at h
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hm) with hm' | rfl
    · exact allRej_spec h.2 hm'
    · exact h.1

def checkStep (L : List ℕ) (v : ℕ) : Bool :=
  0 < L.getD 1 0 && L.getD 1 0 < 512 && !(L.contains v) && Nat.gcd (L.getD 0 0) v == 1 &&
    ppB (Nat.gcd (L.getD 1 0) v) && allRej (L.getD 0 0) (L.getD 1 0) L v

lemma checkStep_spec {L : List ℕ} {v : ℕ} (h : checkStep L v = true) :
    sInf {m : ℕ | m ∉ L ∧ IsPrimePow (Nat.gcd (L.getD 1 0) m) ∧
      Nat.gcd (L.getD 0 0) m = 1} = v := by
  unfold checkStep at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hy0, hy1⟩, hvL⟩, hco⟩, hpp⟩, hmin⟩ := h
  have hgl : ∀ m, Nat.gcd (L.getD 1 0) m < 512 := fun m =>
    lt_of_le_of_lt (Nat.gcd_le_left m hy0) hy1
  set S := {m : ℕ | m ∉ L ∧ IsPrimePow (Nat.gcd (L.getD 1 0) m) ∧
      Nat.gcd (L.getD 0 0) m = 1}
  have hvS : v ∈ S := by
    refine ⟨fun hm => ?_, (ppB_iff _ (hgl v)).mp hpp, hco⟩
    have : L.contains v = true := List.contains_iff_mem.mpr hm
    simp_all
  have hle : sInf S ≤ v := Nat.sInf_le hvS
  have hmem : sInf S ∈ S := Nat.sInf_mem ⟨v, hvS⟩
  by_contra hne
  have hlt : sInf S < v := lt_of_le_of_ne hle hne
  have hr := allRej_spec hmin hlt
  obtain ⟨hmL, hmpp, hmco⟩ := hmem
  unfold rej at hr
  simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hr
  rcases hr with (hr | hr) | hr
  · rw [hmco] at hr
    exact absurd hr (by decide)
  · rw [← Bool.not_eq_true, ppB_iff _ (hgl _)] at hr
    exact hr hmpp
  · exact hmL (List.contains_iff_mem.mp hr)

def chk (L : List ℕ) : List ℕ → Bool
  | [] => true
  | v :: vs => checkStep L v && chk (v :: L) vs

lemma chk_append (L xs ys : List ℕ) :
    chk L (xs ++ ys) = (chk L xs && chk (xs.reverse ++ L) ys) := by
  induction xs generalizing L with
  | nil => simp [chk]
  | cons x xs ih =>
    simp [chk, ih, List.append_assoc, Bool.and_assoc]

lemma chk_f : ∀ (vs : List ℕ) (k : ℕ) (L : List ℕ), f k = L → chk L vs = true →
    f (k + vs.length) = vs.reverse ++ L
  | [], k, L, h, _ => by simp [h]
  | v :: vs, k, L, h, hc => by
    simp only [chk, Bool.and_eq_true] at hc
    have h1 : f (k + 1) = v :: L := by
      rw [f_succ, h, checkStep_spec hc.1]
    have ih := chk_f vs (k + 1) (v :: L) h1 hc.2
    have hlen : k + (v :: vs).length = (k + 1) + vs.length := by simp; omega
    rw [hlen, ih]
    simp
def c0 : List ℕ := [4, 9, 8, 15, 14, 5, 6, 25, 16, 35, 12, 7, 10, 21, 22, 27, 11, 18, 55, 26, 33, 13, 24, 65, 28]
def q0 : List ℕ := [3, 2, 1]
lemma chk0 : chk q0 c0 = true := by decide +kernel
def c1 : List ℕ := [39, 20, 51, 32, 17, 30, 119, 38, 49, 19, 42, 95, 34, 45, 44, 57, 40, 63, 46, 75, 23, 36, 115, 52, 69]
def q1 : List ℕ := [28, 65, 24, 13, 33, 26, 55, 18, 11, 27, 22, 21, 10, 7, 12, 35, 16, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1]
lemma chk1 : chk q1 c1 = true := by decide +kernel
def c2 : List ℕ := [50, 81, 56, 87, 62, 29, 31, 58, 93, 64, 99, 68, 77, 48, 91, 74, 105, 37, 54, 185, 76, 85, 66, 125, 82]
def q2 : List ℕ := [69, 52, 115, 36, 23, 75, 46, 63, 40, 57, 44, 45, 34, 95, 42, 19, 49, 38, 119, 30, 17, 32, 51, 20, 39, 28, 65, 24, 13, 33, 26, 55, 18, 11, 27, 22, 21, 10, 7, 12, 35, 16, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1]
lemma chk2 : chk q2 c2 = true := by decide +kernel
def c3 : List ℕ := [135, 41, 70, 123, 86, 111, 43, 60, 301, 88, 129, 80, 117, 92, 141, 98, 47, 72, 235, 104, 145, 84, 155, 94, 165]
def q3 : List ℕ := [82, 125, 66, 85, 76, 185, 54, 37, 105, 74, 91, 48, 77, 68, 99, 64, 93, 58, 31, 29, 62, 87, 56, 81, 50, 69, 52, 115, 36, 23, 75, 46, 63, 40, 57, 44, 45, 34, 95, 42, 19, 49, 38, 119, 30, 17, 32, 51, 20, 39, 28, 65, 24, 13, 33, 26, 55, 18, 11, 27, 22, 21, 10, 7, 12, 35, 16, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1]
lemma chk3 : chk q3 c3 = true := by decide +kernel
def c4 : List ℕ := [106, 121, 53, 110, 159, 112, 153, 100, 147, 116, 133, 78, 161, 118, 175, 59, 90, 413, 122, 177, 61, 96, 305, 124, 183]
def q4 : List ℕ := [165, 94, 155, 84, 145, 104, 235, 72, 47, 98, 141, 92, 117, 80, 129, 88, 301, 60, 43, 111, 86, 123, 70, 41, 135, 82, 125, 66, 85, 76, 185, 54, 37, 105, 74, 91, 48, 77, 68, 99, 64, 93, 58, 31, 29, 62, 87, 56, 81, 50, 69, 52, 115, 36, 23, 75, 46, 63, 40, 57, 44, 45, 34, 95, 42, 19, 49, 38, 119, 30, 17, 32, 51, 20, 39, 28, 65, 24, 13, 33, 26, 55, 18, 11, 27, 22, 21, 10, 7, 12, 35, 16, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1]
lemma chk4 : chk q4 c4 = true := by decide +kernel
def c5 : List ℕ := [128, 171, 130, 189, 134, 195, 67, 102, 335, 142, 201, 71, 108, 355, 136, 205, 114, 215, 146, 225, 73, 126, 365, 148, 219]
def q5 : List ℕ := [183, 124, 305, 96, 61, 177, 122, 413, 90, 59, 175, 118, 161, 78, 133, 116, 147, 100, 153, 112, 159, 110, 53, 121, 106, 165, 94, 155, 84, 145, 104, 235, 72, 47, 98, 141, 92, 117, 80, 129, 88, 301, 60, 43, 111, 86, 123, 70, 41, 135, 82, 125, 66, 85, 76, 185, 54, 37, 105, 74, 91, 48, 77, 68, 99, 64, 93, 58, 31, 29, 62, 87, 56, 81, 50, 69, 52, 115, 36, 23, 75, 46, 63, 40, 57, 44, 45, 34, 95, 42, 19, 49, 38, 119, 30, 17, 32, 51, 20, 39, 28, 65, 24, 13, 33, 26, 55, 18, 11, 27, 22, 21, 10, 7, 12, 35, 16, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1]
lemma chk5 : chk q5 c5 = true := by decide +kernel
def c6 : List ℕ := [140, 207, 152, 213, 154, 237, 143, 79, 132, 395, 164, 245, 138, 203, 158, 217, 120, 259, 166, 231, 83, 144, 415, 172, 249]
def q6 : List ℕ := [219, 148, 365, 126, 73, 225, 146, 215, 114, 205, 136, 355, 108, 71, 201, 142, 335, 102, 67, 195, 134, 189, 130, 171, 128, 183, 124, 305, 96, 61, 177, 122, 413, 90, 59, 175, 118, 161, 78, 133, 116, 147, 100, 153, 112, 159, 110, 53, 121, 106, 165, 94, 155, 84, 145, 104, 235, 72, 47, 98, 141, 92, 117, 80, 129, 88, 301, 60, 43, 111, 86, 123, 70, 41, 135, 82, 125, 66, 85, 76, 185, 54, 37, 105, 74, 91, 48, 77, 68, 99, 64, 93, 58, 31, 29, 62, 87, 56, 81, 50, 69, 52, 115, 36, 23, 75, 46, 63, 40, 57, 44, 45, 34, 95, 42, 19, 49, 38, 119, 30, 17, 32, 51, 20, 39, 28, 65, 24, 13, 33, 26, 55, 18, 11, 27, 22, 21, 10, 7, 12, 35, 16, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1]
lemma chk6 : chk q6 c6 = true := by decide +kernel
def c7 : List ℕ := [160, 243, 176, 255, 178, 187, 89, 170, 267, 182, 261, 169, 150, 221, 184, 247, 162, 209, 188, 253, 156, 275, 194, 265, 97]
def q7 : List ℕ := [249, 172, 415, 144, 83, 231, 166, 259, 120, 217, 158, 203, 138, 245, 164, 395, 132, 79, 143, 237, 154, 213, 152, 207, 140, 219, 148, 365, 126, 73, 225, 146, 215, 114, 205, 136, 355, 108, 71, 201, 142, 335, 102, 67, 195, 134, 189, 130, 171, 128, 183, 124, 305, 96, 61, 177, 122, 413, 90, 59, 175, 118, 161, 78, 133, 116, 147, 100, 153, 112, 159, 110, 53, 121, 106, 165, 94, 155, 84, 145, 104, 235, 72, 47, 98, 141, 92, 117, 80, 129, 88, 301, 60, 43, 111, 86, 123, 70, 41, 135, 82, 125, 66, 85, 76, 185, 54, 37, 105, 74, 91, 48, 77, 68, 99, 64, 93, 58, 31, 29, 62, 87, 56, 81, 50, 69, 52, 115, 36, 23, 75, 46, 63, 40, 57, 44, 45, 34, 95, 42, 19, 49, 38, 119, 30, 17, 32, 51, 20, 39, 28, 65, 24, 13, 33, 26, 55, 18, 11, 27, 22, 21, 10, 7, 12, 35, 16, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1]
lemma chk7 : chk q7 c7 = true := by decide +kernel
def c8 : List ℕ := [180, 679, 202]
def q8 : List ℕ := [97, 265, 194, 275, 156, 253, 188, 209, 162, 247, 184, 221, 150, 169, 261, 182, 267, 170, 89, 187, 178, 255, 176, 243, 160, 249, 172, 415, 144, 83, 231, 166, 259, 120, 217, 158, 203, 138, 245, 164, 395, 132, 79, 143, 237, 154, 213, 152, 207, 140, 219, 148, 365, 126, 73, 225, 146, 215, 114, 205, 136, 355, 108, 71, 201, 142, 335, 102, 67, 195, 134, 189, 130, 171, 128, 183, 124, 305, 96, 61, 177, 122, 413, 90, 59, 175, 118, 161, 78, 133, 116, 147, 100, 153, 112, 159, 110, 53, 121, 106, 165, 94, 155, 84, 145, 104, 235, 72, 47, 98, 141, 92, 117, 80, 129, 88, 301, 60, 43, 111, 86, 123, 70, 41, 135, 82, 125, 66, 85, 76, 185, 54, 37, 105, 74, 91, 48, 77, 68, 99, 64, 93, 58, 31, 29, 62, 87, 56, 81, 50, 69, 52, 115, 36, 23, 75, 46, 63, 40, 57, 44, 45, 34, 95, 42, 19, 49, 38, 119, 30, 17, 32, 51, 20, 39, 28, 65, 24, 13, 33, 26, 55, 18, 11, 27, 22, 21, 10, 7, 12, 35, 16, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1]
lemma chk8 : chk q8 c8 = true := by decide +kernel
def qEnd : List ℕ := [202, 679, 180, 97, 265, 194, 275, 156, 253, 188, 209, 162, 247, 184, 221, 150, 169, 261, 182, 267, 170, 89, 187, 178, 255, 176, 243, 160, 249, 172, 415, 144, 83, 231, 166, 259, 120, 217, 158, 203, 138, 245, 164, 395, 132, 79, 143, 237, 154, 213, 152, 207, 140, 219, 148, 365, 126, 73, 225, 146, 215, 114, 205, 136, 355, 108, 71, 201, 142, 335, 102, 67, 195, 134, 189, 130, 171, 128, 183, 124, 305, 96, 61, 177, 122, 413, 90, 59, 175, 118, 161, 78, 133, 116, 147, 100, 153, 112, 159, 110, 53, 121, 106, 165, 94, 155, 84, 145, 104, 235, 72, 47, 98, 141, 92, 117, 80, 129, 88, 301, 60, 43, 111, 86, 123, 70, 41, 135, 82, 125, 66, 85, 76, 185, 54, 37, 105, 74, 91, 48, 77, 68, 99, 64, 93, 58, 31, 29, 62, 87, 56, 81, 50, 69, 52, 115, 36, 23, 75, 46, 63, 40, 57, 44, 45, 34, 95, 42, 19, 49, 38, 119, 30, 17, 32, 51, 20, 39, 28, 65, 24, 13, 33, 26, 55, 18, 11, 27, 22, 21, 10, 7, 12, 35, 16, 25, 6, 5, 14, 15, 8, 9, 4, 3, 2, 1]
lemma hq0 : c0.reverse ++ q0 = q1 := by decide +kernel
lemma hq1 : c1.reverse ++ q1 = q2 := by decide +kernel
lemma hq2 : c2.reverse ++ q2 = q3 := by decide +kernel
lemma hq3 : c3.reverse ++ q3 = q4 := by decide +kernel
lemma hq4 : c4.reverse ++ q4 = q5 := by decide +kernel
lemma hq5 : c5.reverse ++ q5 = q6 := by decide +kernel
lemma hq6 : c6.reverse ++ q6 = q7 := by decide +kernel
lemma hq7 : c7.reverse ++ q7 = q8 := by decide +kernel
lemma hq8 : c8.reverse ++ q8 = qEnd := by decide +kernel
def call : List ℕ := [4, 9, 8, 15, 14, 5, 6, 25, 16, 35, 12, 7, 10, 21, 22, 27, 11, 18, 55, 26, 33, 13, 24, 65, 28, 39, 20, 51, 32, 17, 30, 119, 38, 49, 19, 42, 95, 34, 45, 44, 57, 40, 63, 46, 75, 23, 36, 115, 52, 69, 50, 81, 56, 87, 62, 29, 31, 58, 93, 64, 99, 68, 77, 48, 91, 74, 105, 37, 54, 185, 76, 85, 66, 125, 82, 135, 41, 70, 123, 86, 111, 43, 60, 301, 88, 129, 80, 117, 92, 141, 98, 47, 72, 235, 104, 145, 84, 155, 94, 165, 106, 121, 53, 110, 159, 112, 153, 100, 147, 116, 133, 78, 161, 118, 175, 59, 90, 413, 122, 177, 61, 96, 305, 124, 183, 128, 171, 130, 189, 134, 195, 67, 102, 335, 142, 201, 71, 108, 355, 136, 205, 114, 215, 146, 225, 73, 126, 365, 148, 219, 140, 207, 152, 213, 154, 237, 143, 79, 132, 395, 164, 245, 138, 203, 158, 217, 120, 259, 166, 231, 83, 144, 415, 172, 249, 160, 243, 176, 255, 178, 187, 89, 170, 267, 182, 261, 169, 150, 221, 184, 247, 162, 209, 188, 253, 156, 275, 194, 265, 97, 180, 679, 202]
lemma hcall : c0 ++ (c1 ++ (c2 ++ (c3 ++ (c4 ++ (c5 ++ (c6 ++ (c7 ++ (c8)))))))) = call := by decide +kernel
lemma chk_all : chk q0 call = true := by
  rw [← hcall]
  rw [chk_append, chk0, Bool.true_and, hq0]
  rw [chk_append, chk1, Bool.true_and, hq1]
  rw [chk_append, chk2, Bool.true_and, hq2]
  rw [chk_append, chk3, Bool.true_and, hq3]
  rw [chk_append, chk4, Bool.true_and, hq4]
  rw [chk_append, chk5, Bool.true_and, hq5]
  rw [chk_append, chk6, Bool.true_and, hq6]
  rw [chk_append, chk7, Bool.true_and, hq7]
  exact chk8

lemma f_end : f 203 = qEnd := by
  have h := chk_f call 0 q0 rfl chk_all
  have hlen : call.length = 203 := by decide +kernel
  have hrev : call.reverse ++ q0 = qEnd := by decide +kernel
  rw [hlen, hrev] at h
  simpa using h

lemma cover : (List.range 101).all (fun m => m == 0 ||
    (List.range 203).any (fun i => qEnd.reverse.getD i 0 == m)) = true := by
  decide +kernel

theorem sol : OMA.R_oeis_a256224_R1.H1 := by
  intro m hm1 hm100
  have hcov := cover
  rw [List.all_eq_true] at hcov
  have hchk := hcov m (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, List.mem_range] at hchk
  rcases hchk with hz | ⟨i, hi, heq⟩
  · omega
  · refine ⟨i + 1, by omega, ?_⟩
    rw [a_eq (i + 1) 203 (by omega), f_end, show i + 1 - 1 = i by omega, heq]
end OMA.P_oeis_a256224_R1_H1

theorem OMA.solution : OMA.R_oeis_a256224_R1.H1 := OMA.P_oeis_a256224_R1_H1.sol
