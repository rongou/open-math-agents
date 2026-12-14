import OMAStatements.S_mo_135382
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin

namespace OMA.P_mo_135382

open OMA.S_mo_135382

/-! ### Part 0: Constructive algebraic infrastructure on `QuadForm4` and `GL4Z` -/

private lemma quadForm4_ext {R : Type 0} {P Q : QuadForm4 R}
    (h11 : P.a11 = Q.a11) (h22 : P.a22 = Q.a22) (h33 : P.a33 = Q.a33) (h44 : P.a44 = Q.a44)
    (h12 : P.a12 = Q.a12) (h13 : P.a13 = Q.a13) (h14 : P.a14 = Q.a14)
    (h23 : P.a23 = Q.a23) (h24 : P.a24 = Q.a24) (h34 : P.a34 = Q.a34) : P = Q := by
  cases P; cases Q
  simp only at h11 h22 h33 h44 h12 h13 h14 h23 h24 h34
  subst h11 h22 h33 h44 h12 h13 h14 h23 h24 h34
  rfl

private lemma eval_zero {K : Type 0} [CommRing K] (x : Fin 4 → K) :
    QuadForm4.zero.eval x = 0 := by
  simp only [QuadForm4.zero, QuadForm4.eval]; ring

private lemma eval_add {K : Type 0} [CommRing K] (P Q : QuadForm4 K) (x : Fin 4 → K) :
    (QuadForm4.add P Q).eval x = P.eval x + Q.eval x := by
  simp only [QuadForm4.add, QuadForm4.eval]; ring

private lemma eval_smul {K : Type 0} [CommRing K] (c : K) (Q : QuadForm4 K) (x : Fin 4 → K) :
    (QuadForm4.smul c Q).eval x = c * Q.eval x := by
  simp only [QuadForm4.smul, QuadForm4.eval]; ring

private lemma eval_rank1 {K : Type 0} [CommRing K] (v x : Fin 4 → K) :
    (QuadForm4.rank1 v).eval x = (v 0 * x 0 + v 1 * x 1 + v 2 * x 2 + v 3 * x 3) ^ 2 := by
  simp only [QuadForm4.rank1, QuadForm4.eval]; ring

private lemma eval_castInt_rank1 {K : Type 0} [CommRing K] (v : Fin 4 → ℤ) (x : Fin 4 → K) :
    ((QuadForm4.rank1 v).castInt (R := K)).eval x =
      ((v 0 : K) * x 0 + (v 1 : K) * x 1 + (v 2 : K) * x 2 + (v 3 : K) * x 3) ^ 2 := by
  simp only [QuadForm4.rank1, QuadForm4.castInt, QuadForm4.eval, Int.cast_mul]; ring

private lemma castInt_add {K : Type 0} [CommRing K] (P Q : QuadForm4 ℤ) :
    (QuadForm4.add P Q).castInt (R := K) = QuadForm4.add (P.castInt) (Q.castInt) := by
  apply quadForm4_ext <;> simp [QuadForm4.add, QuadForm4.castInt]

private lemma castInt_smul {K : Type 0} [CommRing K] (c : ℤ) (Q : QuadForm4 ℤ) :
    (QuadForm4.smul c Q).castInt (R := K) = QuadForm4.smul (c : K) (Q.castInt) := by
  apply quadForm4_ext <;> simp [QuadForm4.smul, QuadForm4.castInt]

private lemma castInt_zero {K : Type 0} [CommRing K] :
    (QuadForm4.zero : QuadForm4 ℤ).castInt (R := K) = QuadForm4.zero := by
  apply quadForm4_ext <;> simp [QuadForm4.zero, QuadForm4.castInt]

private lemma castInt_sumFin {K : Type 0} [CommRing K] {m : ℕ} (f : Fin m → QuadForm4 ℤ) :
    (sumFin f).castInt (R := K) = sumFin (fun i => (f i).castInt) := by
  induction m with
  | zero => exact castInt_zero
  | succ m ih =>
    simp only [sumFin, castInt_add]
    rw [ih]

private lemma eval_sumFin_nonneg {K : Type 0} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {m : ℕ} (f : Fin m → QuadForm4 K) (x : Fin 4 → K)
    (hf : ∀ i, (0 : K) ≤ (f i).eval x) :
    (0 : K) ≤ (sumFin f).eval x := by
  induction m with
  | zero => rw [sumFin, eval_zero]
  | succ m ih =>
    rw [sumFin, eval_add]
    exact add_nonneg (ih (fun i => f i.castSucc) (fun i => hf i.castSucc)) (hf (Fin.last m))

private lemma sq_nonneg_of_ord {K : Type 0} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a : K) : (0 : K) ≤ a ^ 2 := by
  rw [sq]
  exact mul_self_nonneg a

private lemma sq_pos_of_ne_zero {K : Type 0} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {a : K} (ha : a ≠ 0) : (0 : K) < a ^ 2 := by
  rcases lt_trichotomy a 0 with hlt | heq | hgt
  · rw [sq]; exact mul_pos_of_neg_of_neg hlt hlt
  · exact (ha heq).elim
  · rw [sq]; exact mul_pos hgt hgt

private lemma two_pos_ord {K : Type 0} [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    (0 : K) < (2 : K) := by
  have h1 : (0 : K) < (1 : K) := zero_lt_one
  have h2 : (2 : K) = (1 : K) + (1 : K) := by ring
  rw [h2]
  exact add_pos h1 h1

private lemma two_ne_zero_ord {K : Type 0} [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    (2 : K) ≠ 0 :=
  ne_of_gt two_pos_ord

private def gl4Inv (g : GL4Z) : GL4Z :=
  ⟨g.Minv, g.M, g.inv_mul, g.mul_inv⟩

private def gl4Id : GL4Z :=
  ⟨fun i j => if i = j then 1 else 0, fun i j => if i = j then 1 else 0, by decide, by decide⟩

private lemma sum4_lin_L {R : Type 0} [CommRing R]
    (c : Fin 4 → R) (f : Fin 4 → Fin 4 → R) (w : Fin 4 → R) :
    (c 0 * f 0 0 + c 1 * f 1 0 + c 2 * f 2 0 + c 3 * f 3 0) * w 0 +
    (c 0 * f 0 1 + c 1 * f 1 1 + c 2 * f 2 1 + c 3 * f 3 1) * w 1 +
    (c 0 * f 0 2 + c 1 * f 1 2 + c 2 * f 2 2 + c 3 * f 3 2) * w 2 +
    (c 0 * f 0 3 + c 1 * f 1 3 + c 2 * f 2 3 + c 3 * f 3 3) * w 3 =
    c 0 * (f 0 0 * w 0 + f 0 1 * w 1 + f 0 2 * w 2 + f 0 3 * w 3) +
    c 1 * (f 1 0 * w 0 + f 1 1 * w 1 + f 1 2 * w 2 + f 1 3 * w 3) +
    c 2 * (f 2 0 * w 0 + f 2 1 * w 1 + f 2 2 * w 2 + f 2 3 * w 3) +
    c 3 * (f 3 0 * w 0 + f 3 1 * w 1 + f 3 2 * w 2 + f 3 3 * w 3) := by
  ring

private lemma sum4_lin_R {R : Type 0} [CommRing R]
    (u : Fin 4 → R) (f : Fin 4 → Fin 4 → R) (w : Fin 4 → R) :
    u 0 * (f 0 0 * w 0 + f 0 1 * w 1 + f 0 2 * w 2 + f 0 3 * w 3) +
    u 1 * (f 1 0 * w 0 + f 1 1 * w 1 + f 1 2 * w 2 + f 1 3 * w 3) +
    u 2 * (f 2 0 * w 0 + f 2 1 * w 1 + f 2 2 * w 2 + f 2 3 * w 3) +
    u 3 * (f 3 0 * w 0 + f 3 1 * w 1 + f 3 2 * w 2 + f 3 3 * w 3) =
    (u 0 * f 0 0 + u 1 * f 1 0 + u 2 * f 2 0 + u 3 * f 3 0) * w 0 +
    (u 0 * f 0 1 + u 1 * f 1 1 + u 2 * f 2 1 + u 3 * f 3 1) * w 1 +
    (u 0 * f 0 2 + u 1 * f 1 2 + u 2 * f 2 2 + u 3 * f 3 2) * w 2 +
    (u 0 * f 0 3 + u 1 * f 1 3 + u 2 * f 2 3 + u 3 * f 3 3) * w 3 := by
  ring

private lemma mat4_mul_id_cancel (A B C D : Fin 4 → Fin 4 → ℤ)
    (hBC : ∀ a b, B a 0 * C 0 b + B a 1 * C 1 b + B a 2 * C 2 b + B a 3 * C 3 b =
      if a = b then 1 else 0)
    (hAD : ∀ i j, A i 0 * D 0 j + A i 1 * D 1 j + A i 2 * D 2 j + A i 3 * D 3 j =
      if i = j then 1 else 0)
    (i j : Fin 4) :
    (A i 0 * B 0 0 + A i 1 * B 1 0 + A i 2 * B 2 0 + A i 3 * B 3 0) *
      (C 0 0 * D 0 j + C 0 1 * D 1 j + C 0 2 * D 2 j + C 0 3 * D 3 j) +
    (A i 0 * B 0 1 + A i 1 * B 1 1 + A i 2 * B 2 1 + A i 3 * B 3 1) *
      (C 1 0 * D 0 j + C 1 1 * D 1 j + C 1 2 * D 2 j + C 1 3 * D 3 j) +
    (A i 0 * B 0 2 + A i 1 * B 1 2 + A i 2 * B 2 2 + A i 3 * B 3 2) *
      (C 2 0 * D 0 j + C 2 1 * D 1 j + C 2 2 * D 2 j + C 2 3 * D 3 j) +
    (A i 0 * B 0 3 + A i 1 * B 1 3 + A i 2 * B 2 3 + A i 3 * B 3 3) *
      (C 3 0 * D 0 j + C 3 1 * D 1 j + C 3 2 * D 2 j + C 3 3 * D 3 j) =
    if i = j then 1 else 0 := by
  have h1 := sum4_lin_L (A i) B (fun k => C k 0 * D 0 j + C k 1 * D 1 j + C k 2 * D 2 j + C k 3 * D 3 j)
  have hrow : ∀ a : Fin 4,
      B a 0 * (C 0 0 * D 0 j + C 0 1 * D 1 j + C 0 2 * D 2 j + C 0 3 * D 3 j) +
      B a 1 * (C 1 0 * D 0 j + C 1 1 * D 1 j + C 1 2 * D 2 j + C 1 3 * D 3 j) +
      B a 2 * (C 2 0 * D 0 j + C 2 1 * D 1 j + C 2 2 * D 2 j + C 2 3 * D 3 j) +
      B a 3 * (C 3 0 * D 0 j + C 3 1 * D 1 j + C 3 2 * D 2 j + C 3 3 * D 3 j) = D a j := by
    intro a
    rw [sum4_lin_R (B a) C (fun b => D b j)]
    rw [hBC a 0, hBC a 1, hBC a 2, hBC a 3]
    fin_cases a <;> simp
  rw [h1, hrow 0, hrow 1, hrow 2, hrow 3]
  exact hAD i j

private def gl4Mul (g h : GL4Z) : GL4Z where
  M i j := g.M i 0 * h.M 0 j + g.M i 1 * h.M 1 j + g.M i 2 * h.M 2 j + g.M i 3 * h.M 3 j
  Minv i j :=
    h.Minv i 0 * g.Minv 0 j + h.Minv i 1 * g.Minv 1 j +
    h.Minv i 2 * g.Minv 2 j + h.Minv i 3 * g.Minv 3 j
  mul_inv i j := mat4_mul_id_cancel g.M h.M h.Minv g.Minv h.mul_inv g.mul_inv i j
  inv_mul i j := mat4_mul_id_cancel h.Minv g.Minv g.M h.M g.inv_mul h.inv_mul i j

private lemma entry_ext {K : Type 0} {P Q : QuadForm4 K}
    (h : ∀ i j : Fin 4, P.entry i j = Q.entry i j) : P = Q :=
  quadForm4_ext (h 0 0) (h 1 1) (h 2 2) (h 3 3) (h 0 1) (h 0 2) (h 0 3) (h 1 2) (h 1 3) (h 2 3)

private lemma entry_symm {K : Type 0} (Q : QuadForm4 K) (i j : Fin 4) :
    Q.entry i j = Q.entry j i := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma bilin4_symm {K : Type 0} [CommRing K] (Q : QuadForm4 K) (u v : Fin 4 → K) :
    u 0 * (Q.entry 0 0 * v 0 + Q.entry 0 1 * v 1 + Q.entry 0 2 * v 2 + Q.entry 0 3 * v 3) +
    u 1 * (Q.entry 1 0 * v 0 + Q.entry 1 1 * v 1 + Q.entry 1 2 * v 2 + Q.entry 1 3 * v 3) +
    u 2 * (Q.entry 2 0 * v 0 + Q.entry 2 1 * v 1 + Q.entry 2 2 * v 2 + Q.entry 2 3 * v 3) +
    u 3 * (Q.entry 3 0 * v 0 + Q.entry 3 1 * v 1 + Q.entry 3 2 * v 2 + Q.entry 3 3 * v 3) =
    v 0 * (Q.entry 0 0 * u 0 + Q.entry 0 1 * u 1 + Q.entry 0 2 * u 2 + Q.entry 0 3 * u 3) +
    v 1 * (Q.entry 1 0 * u 0 + Q.entry 1 1 * u 1 + Q.entry 1 2 * u 2 + Q.entry 1 3 * u 3) +
    v 2 * (Q.entry 2 0 * u 0 + Q.entry 2 1 * u 1 + Q.entry 2 2 * u 2 + Q.entry 2 3 * u 3) +
    v 3 * (Q.entry 3 0 * u 0 + Q.entry 3 1 * u 1 + Q.entry 3 2 * u 2 + Q.entry 3 3 * u 3) := by
  simp [QuadForm4.entry]
  ring

private lemma gl4Act_entry {K : Type 0} [CommRing K] (g : GL4Z) (Q : QuadForm4 K) (i j : Fin 4) :
    (gl4Act g Q).entry i j =
      (g.M i 0 : K) * (Q.entry 0 0 * (g.M j 0 : K) + Q.entry 0 1 * (g.M j 1 : K) +
                       Q.entry 0 2 * (g.M j 2 : K) + Q.entry 0 3 * (g.M j 3 : K)) +
      (g.M i 1 : K) * (Q.entry 1 0 * (g.M j 0 : K) + Q.entry 1 1 * (g.M j 1 : K) +
                       Q.entry 1 2 * (g.M j 2 : K) + Q.entry 1 3 * (g.M j 3 : K)) +
      (g.M i 2 : K) * (Q.entry 2 0 * (g.M j 0 : K) + Q.entry 2 1 * (g.M j 1 : K) +
                       Q.entry 2 2 * (g.M j 2 : K) + Q.entry 2 3 * (g.M j 3 : K)) +
      (g.M i 3 : K) * (Q.entry 3 0 * (g.M j 0 : K) + Q.entry 3 1 * (g.M j 1 : K) +
                       Q.entry 3 2 * (g.M j 2 : K) + Q.entry 3 3 * (g.M j 3 : K)) := by
  fin_cases i <;> fin_cases j
  · rfl
  · rfl
  · rfl
  · rfl
  · exact bilin4_symm Q (fun p => (g.M 0 p : K)) (fun p => (g.M 1 p : K))
  · rfl
  · rfl
  · rfl
  · exact bilin4_symm Q (fun p => (g.M 0 p : K)) (fun p => (g.M 2 p : K))
  · exact bilin4_symm Q (fun p => (g.M 1 p : K)) (fun p => (g.M 2 p : K))
  · rfl
  · rfl
  · exact bilin4_symm Q (fun p => (g.M 0 p : K)) (fun p => (g.M 3 p : K))
  · exact bilin4_symm Q (fun p => (g.M 1 p : K)) (fun p => (g.M 3 p : K))
  · exact bilin4_symm Q (fun p => (g.M 2 p : K)) (fun p => (g.M 3 p : K))
  · rfl

private lemma entry_add {K : Type 0} [Add K] (P Q : QuadForm4 K) (i j : Fin 4) :
    (QuadForm4.add P Q).entry i j = P.entry i j + Q.entry i j := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma entry_smul {K : Type 0} [Mul K] (c : K) (Q : QuadForm4 K) (i j : Fin 4) :
    (QuadForm4.smul c Q).entry i j = c * Q.entry i j := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma entry_zero {K : Type 0} [Zero K] (i j : Fin 4) :
    (QuadForm4.zero : QuadForm4 K).entry i j = 0 := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma entry_rank1 {K : Type 0} [CommRing K] (v : Fin 4 → K) (i j : Fin 4) :
    (QuadForm4.rank1 v).entry i j = v i * v j := by
  fin_cases i <;> fin_cases j <;> simp [QuadForm4.rank1, QuadForm4.entry] <;> ring

private lemma gl4Act_zero {K : Type 0} [CommRing K] (g : GL4Z) :
    gl4Act g (QuadForm4.zero : QuadForm4 K) = QuadForm4.zero := by
  apply entry_ext; intro i j
  rw [gl4Act_entry, entry_zero]
  simp only [entry_zero, zero_mul, add_zero, mul_zero]

private lemma gl4Act_add {K : Type 0} [CommRing K] (g : GL4Z) (P Q : QuadForm4 K) :
    gl4Act g (QuadForm4.add P Q) = QuadForm4.add (gl4Act g P) (gl4Act g Q) := by
  apply entry_ext; intro i j
  rw [entry_add, gl4Act_entry g (P.add Q) i j, gl4Act_entry g P i j, gl4Act_entry g Q i j]
  simp only [entry_add]
  ring

private lemma gl4Act_smul {K : Type 0} [CommRing K] (g : GL4Z) (c : K) (Q : QuadForm4 K) :
    gl4Act g (QuadForm4.smul c Q) = QuadForm4.smul c (gl4Act g Q) := by
  apply entry_ext; intro i j
  rw [entry_smul, gl4Act_entry g (QuadForm4.smul c Q) i j, gl4Act_entry g Q i j]
  simp only [entry_smul]
  ring

private lemma gl4Act_sumFin {K : Type 0} [CommRing K] {m : ℕ} (g : GL4Z) (f : Fin m → QuadForm4 K) :
    gl4Act g (sumFin f) = sumFin (fun i => gl4Act g (f i)) := by
  induction m with
  | zero => exact gl4Act_zero g
  | succ m ih =>
    simp only [sumFin, gl4Act_add]
    rw [ih]

private lemma entry_castInt {K : Type 0} [CommRing K] (Q : QuadForm4 ℤ) (i j : Fin 4) :
    (Q.castInt (R := K)).entry i j = (Q.entry i j : K) := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma gl4Act_castInt {K : Type 0} [CommRing K] (g : GL4Z) (Q : QuadForm4 ℤ) :
    gl4Act g (Q.castInt (R := K)) = (gl4Act g Q).castInt (R := K) := by
  apply entry_ext; intro i j
  rw [entry_castInt, gl4Act_entry g (Q.castInt (R := K)) i j, gl4Act_entry g Q i j]
  simp only [entry_castInt, Int.cast_add, Int.cast_mul, Int.cast_id]

private lemma eval_eq_sum4_entry {K : Type 0} [CommRing K] (Q : QuadForm4 K) (x : Fin 4 → K) :
    Q.eval x =
      x 0 * (Q.entry 0 0 * x 0 + Q.entry 0 1 * x 1 + Q.entry 0 2 * x 2 + Q.entry 0 3 * x 3) +
      x 1 * (Q.entry 1 0 * x 0 + Q.entry 1 1 * x 1 + Q.entry 1 2 * x 2 + Q.entry 1 3 * x 3) +
      x 2 * (Q.entry 2 0 * x 0 + Q.entry 2 1 * x 1 + Q.entry 2 2 * x 2 + Q.entry 2 3 * x 3) +
      x 3 * (Q.entry 3 0 * x 0 + Q.entry 3 1 * x 1 + Q.entry 3 2 * x 2 + Q.entry 3 3 * x 3) := by
  simp [QuadForm4.eval, QuadForm4.entry]
  ring

private lemma gl4Act_eval {K : Type 0} [CommRing K] (g : GL4Z) (Q : QuadForm4 K) (x : Fin 4 → K) :
    (gl4Act g Q).eval x =
      Q.eval (fun p => (g.M 0 p : K) * x 0 + (g.M 1 p : K) * x 1 +
                       (g.M 2 p : K) * x 2 + (g.M 3 p : K) * x 3) := by
  rw [eval_eq_sum4_entry, eval_eq_sum4_entry]
  let y : Fin 4 → K := fun p =>
    (g.M 0 p : K) * x 0 + (g.M 1 p : K) * x 1 + (g.M 2 p : K) * x 2 + (g.M 3 p : K) * x 3
  have hrow : ∀ i : Fin 4,
      (gl4Act g Q).entry i 0 * x 0 + (gl4Act g Q).entry i 1 * x 1 +
      (gl4Act g Q).entry i 2 * x 2 + (gl4Act g Q).entry i 3 * x 3 =
      (g.M i 0 : K) * (Q.entry 0 0 * y 0 + Q.entry 0 1 * y 1 + Q.entry 0 2 * y 2 + Q.entry 0 3 * y 3) +
      (g.M i 1 : K) * (Q.entry 1 0 * y 0 + Q.entry 1 1 * y 1 + Q.entry 1 2 * y 2 + Q.entry 1 3 * y 3) +
      (g.M i 2 : K) * (Q.entry 2 0 * y 0 + Q.entry 2 1 * y 1 + Q.entry 2 2 * y 2 + Q.entry 2 3 * y 3) +
      (g.M i 3 : K) * (Q.entry 3 0 * y 0 + Q.entry 3 1 * y 1 + Q.entry 3 2 * y 2 + Q.entry 3 3 * y 3) := by
    intro i
    rw [gl4Act_entry g Q i 0, gl4Act_entry g Q i 1, gl4Act_entry g Q i 2, gl4Act_entry g Q i 3]
    have hL := sum4_lin_L (fun p => (g.M i p : K))
      (fun p j => Q.entry p 0 * (g.M j 0 : K) + Q.entry p 1 * (g.M j 1 : K) +
                  Q.entry p 2 * (g.M j 2 : K) + Q.entry p 3 * (g.M j 3 : K)) x
    rw [hL]
    have hinner : ∀ p : Fin 4,
        (Q.entry p 0 * (g.M 0 0 : K) + Q.entry p 1 * (g.M 0 1 : K) +
         Q.entry p 2 * (g.M 0 2 : K) + Q.entry p 3 * (g.M 0 3 : K)) * x 0 +
        (Q.entry p 0 * (g.M 1 0 : K) + Q.entry p 1 * (g.M 1 1 : K) +
         Q.entry p 2 * (g.M 1 2 : K) + Q.entry p 3 * (g.M 1 3 : K)) * x 1 +
        (Q.entry p 0 * (g.M 2 0 : K) + Q.entry p 1 * (g.M 2 1 : K) +
         Q.entry p 2 * (g.M 2 2 : K) + Q.entry p 3 * (g.M 2 3 : K)) * x 2 +
        (Q.entry p 0 * (g.M 3 0 : K) + Q.entry p 1 * (g.M 3 1 : K) +
         Q.entry p 2 * (g.M 3 2 : K) + Q.entry p 3 * (g.M 3 3 : K)) * x 3 =
        Q.entry p 0 * y 0 + Q.entry p 1 * y 1 + Q.entry p 2 * y 2 + Q.entry p 3 * y 3 := by
      intro p
      dsimp only [y]
      ring
    rw [hinner 0, hinner 1, hinner 2, hinner 3]
  rw [hrow 0, hrow 1, hrow 2, hrow 3]
  have hR := sum4_lin_R x (fun i p => (g.M i p : K))
    (fun p => Q.entry p 0 * y 0 + Q.entry p 1 * y 1 + Q.entry p 2 * y 2 + Q.entry p 3 * y 3)
  rw [hR]
  have hy : ∀ p : Fin 4,
      x 0 * (g.M 0 p : K) + x 1 * (g.M 1 p : K) + x 2 * (g.M 2 p : K) + x 3 * (g.M 3 p : K) = y p := by
    intro p; dsimp only [y]; ring
  rw [hy 0, hy 1, hy 2, hy 3]

private lemma gl4Act_rank1 {K : Type 0} [CommRing K] (g : GL4Z) (v : Fin 4 → K) :
    gl4Act g (QuadForm4.rank1 v) =
      QuadForm4.rank1 (fun i => (g.M i 0 : K) * v 0 + (g.M i 1 : K) * v 1 +
                                (g.M i 2 : K) * v 2 + (g.M i 3 : K) * v 3) := by
  apply entry_ext; intro i j
  rw [gl4Act_entry, entry_rank1]
  simp only [entry_rank1]
  ring

private lemma sum4_lin {K : Type 0} [CommRing K] (c : Fin 4 → K) (f : Fin 4 → Fin 4 → K) (w : Fin 4 → K) :
    c 0 * (f 0 0 * w 0 + f 0 1 * w 1 + f 0 2 * w 2 + f 0 3 * w 3) +
    c 1 * (f 1 0 * w 0 + f 1 1 * w 1 + f 1 2 * w 2 + f 1 3 * w 3) +
    c 2 * (f 2 0 * w 0 + f 2 1 * w 1 + f 2 2 * w 2 + f 2 3 * w 3) +
    c 3 * (f 3 0 * w 0 + f 3 1 * w 1 + f 3 2 * w 2 + f 3 3 * w 3) =
    (c 0 * f 0 0 + c 1 * f 1 0 + c 2 * f 2 0 + c 3 * f 3 0) * w 0 +
    (c 0 * f 0 1 + c 1 * f 1 1 + c 2 * f 2 1 + c 3 * f 3 1) * w 1 +
    (c 0 * f 0 2 + c 1 * f 1 2 + c 2 * f 2 2 + c 3 * f 3 2) * w 2 +
    (c 0 * f 0 3 + c 1 * f 1 3 + c 2 * f 2 3 + c 3 * f 3 3) * w 3 := by ring

private lemma gl4Act_comp_entry {K : Type 0} [CommRing K] (A B : Fin 4 → Fin 4 → ℤ)
    (Q : QuadForm4 K) (i j : Fin 4)
    (hAB : ∀ p r : Fin 4,
      A p 0 * B 0 r + A p 1 * B 1 r + A p 2 * B 2 r + A p 3 * B 3 r = if p = r then 1 else 0) :
    let e (u v : Fin 4) : K :=
      (B u 0 : K) * (Q.entry 0 0 * (B v 0 : K) + Q.entry 0 1 * (B v 1 : K) +
                     Q.entry 0 2 * (B v 2 : K) + Q.entry 0 3 * (B v 3 : K)) +
      (B u 1 : K) * (Q.entry 1 0 * (B v 0 : K) + Q.entry 1 1 * (B v 1 : K) +
                     Q.entry 1 2 * (B v 2 : K) + Q.entry 1 3 * (B v 3 : K)) +
      (B u 2 : K) * (Q.entry 2 0 * (B v 0 : K) + Q.entry 2 1 * (B v 1 : K) +
                     Q.entry 2 2 * (B v 2 : K) + Q.entry 2 3 * (B v 3 : K)) +
      (B u 3 : K) * (Q.entry 3 0 * (B v 0 : K) + Q.entry 3 1 * (B v 1 : K) +
                     Q.entry 3 2 * (B v 2 : K) + Q.entry 3 3 * (B v 3 : K))
    (A i 0 : K) * (e 0 0 * (A j 0 : K) + e 0 1 * (A j 1 : K) + e 0 2 * (A j 2 : K) + e 0 3 * (A j 3 : K)) +
    (A i 1 : K) * (e 1 0 * (A j 0 : K) + e 1 1 * (A j 1 : K) + e 1 2 * (A j 2 : K) + e 1 3 * (A j 3 : K)) +
    (A i 2 : K) * (e 2 0 * (A j 0 : K) + e 2 1 * (A j 1 : K) + e 2 2 * (A j 2 : K) + e 2 3 * (A j 3 : K)) +
    (A i 3 : K) * (e 3 0 * (A j 0 : K) + e 3 1 * (A j 1 : K) + e 3 2 * (A j 2 : K) + e 3 3 * (A j 3 : K)) =
    Q.entry i j := by
  intro e
  have hcast : ∀ p r : Fin 4,
      (A p 0 : K) * (B 0 r : K) + (A p 1 : K) * (B 1 r : K) +
      (A p 2 : K) * (B 2 r : K) + (A p 3 : K) * (B 3 r : K) = if p = r then (1 : K) else (0 : K) := by
    intro p r
    have h := congrArg (Int.cast (R := K)) (hAB p r)
    simp only [Int.cast_add, Int.cast_mul, apply_ite (Int.cast (R := K)), Int.cast_one, Int.cast_zero] at h
    exact h
  -- First contract v against A j v inside e u v:
  have hinner : ∀ u : Fin 4,
      e u 0 * (A j 0 : K) + e u 1 * (A j 1 : K) + e u 2 * (A j 2 : K) + e u 3 * (A j 3 : K) =
      (B u 0 : K) * Q.entry 0 j + (B u 1 : K) * Q.entry 1 j +
      (B u 2 : K) * Q.entry 2 j + (B u 3 : K) * Q.entry 3 j := by
    intro u
    have hq : ∀ r : Fin 4,
        (Q.entry r 0 * (B 0 0 : K) + Q.entry r 1 * (B 0 1 : K) + Q.entry r 2 * (B 0 2 : K) + Q.entry r 3 * (B 0 3 : K)) * (A j 0 : K) +
        (Q.entry r 0 * (B 1 0 : K) + Q.entry r 1 * (B 1 1 : K) + Q.entry r 2 * (B 1 2 : K) + Q.entry r 3 * (B 1 3 : K)) * (A j 1 : K) +
        (Q.entry r 0 * (B 2 0 : K) + Q.entry r 1 * (B 2 1 : K) + Q.entry r 2 * (B 2 2 : K) + Q.entry r 3 * (B 2 3 : K)) * (A j 2 : K) +
        (Q.entry r 0 * (B 3 0 : K) + Q.entry r 1 * (B 3 1 : K) + Q.entry r 2 * (B 3 2 : K) + Q.entry r 3 * (B 3 3 : K)) * (A j 3 : K) =
        Q.entry r j := by
      intro r
      have h1 := sum4_lin (fun v => (A j v : K)) (fun v s => (B v s : K)) (fun s => Q.entry r s)
      have h2 :
          (Q.entry r 0 * (B 0 0 : K) + Q.entry r 1 * (B 0 1 : K) + Q.entry r 2 * (B 0 2 : K) + Q.entry r 3 * (B 0 3 : K)) * (A j 0 : K) +
          (Q.entry r 0 * (B 1 0 : K) + Q.entry r 1 * (B 1 1 : K) + Q.entry r 2 * (B 1 2 : K) + Q.entry r 3 * (B 1 3 : K)) * (A j 1 : K) +
          (Q.entry r 0 * (B 2 0 : K) + Q.entry r 1 * (B 2 1 : K) + Q.entry r 2 * (B 2 2 : K) + Q.entry r 3 * (B 2 3 : K)) * (A j 2 : K) +
          (Q.entry r 0 * (B 3 0 : K) + Q.entry r 1 * (B 3 1 : K) + Q.entry r 2 * (B 3 2 : K) + Q.entry r 3 * (B 3 3 : K)) * (A j 3 : K) =
          (A j 0 : K) * ((B 0 0 : K) * Q.entry r 0 + (B 0 1 : K) * Q.entry r 1 + (B 0 2 : K) * Q.entry r 2 + (B 0 3 : K) * Q.entry r 3) +
          (A j 1 : K) * ((B 1 0 : K) * Q.entry r 0 + (B 1 1 : K) * Q.entry r 1 + (B 1 2 : K) * Q.entry r 2 + (B 1 3 : K) * Q.entry r 3) +
          (A j 2 : K) * ((B 2 0 : K) * Q.entry r 0 + (B 2 1 : K) * Q.entry r 1 + (B 2 2 : K) * Q.entry r 2 + (B 2 3 : K) * Q.entry r 3) +
          (A j 3 : K) * ((B 3 0 : K) * Q.entry r 0 + (B 3 1 : K) * Q.entry r 1 + (B 3 2 : K) * Q.entry r 2 + (B 3 3 : K) * Q.entry r 3) := by ring
      rw [h2, h1, hcast j 0, hcast j 1, hcast j 2, hcast j 3]
      fin_cases j <;> simp
    have hstep : e u 0 * (A j 0 : K) + e u 1 * (A j 1 : K) + e u 2 * (A j 2 : K) + e u 3 * (A j 3 : K) =
        (B u 0 : K) * ((Q.entry 0 0 * (B 0 0 : K) + Q.entry 0 1 * (B 0 1 : K) + Q.entry 0 2 * (B 0 2 : K) + Q.entry 0 3 * (B 0 3 : K)) * (A j 0 : K) +
                       (Q.entry 0 0 * (B 1 0 : K) + Q.entry 0 1 * (B 1 1 : K) + Q.entry 0 2 * (B 1 2 : K) + Q.entry 0 3 * (B 1 3 : K)) * (A j 1 : K) +
                       (Q.entry 0 0 * (B 2 0 : K) + Q.entry 0 1 * (B 2 1 : K) + Q.entry 0 2 * (B 2 2 : K) + Q.entry 0 3 * (B 2 3 : K)) * (A j 2 : K) +
                       (Q.entry 0 0 * (B 3 0 : K) + Q.entry 0 1 * (B 3 1 : K) + Q.entry 0 2 * (B 3 2 : K) + Q.entry 0 3 * (B 3 3 : K)) * (A j 3 : K)) +
        (B u 1 : K) * ((Q.entry 1 0 * (B 0 0 : K) + Q.entry 1 1 * (B 0 1 : K) + Q.entry 1 2 * (B 0 2 : K) + Q.entry 1 3 * (B 0 3 : K)) * (A j 0 : K) +
                       (Q.entry 1 0 * (B 1 0 : K) + Q.entry 1 1 * (B 1 1 : K) + Q.entry 1 2 * (B 1 2 : K) + Q.entry 1 3 * (B 1 3 : K)) * (A j 1 : K) +
                       (Q.entry 1 0 * (B 2 0 : K) + Q.entry 1 1 * (B 2 1 : K) + Q.entry 1 2 * (B 2 2 : K) + Q.entry 1 3 * (B 2 3 : K)) * (A j 2 : K) +
                       (Q.entry 1 0 * (B 3 0 : K) + Q.entry 1 1 * (B 3 1 : K) + Q.entry 1 2 * (B 3 2 : K) + Q.entry 1 3 * (B 3 3 : K)) * (A j 3 : K)) +
        (B u 2 : K) * ((Q.entry 2 0 * (B 0 0 : K) + Q.entry 2 1 * (B 0 1 : K) + Q.entry 2 2 * (B 0 2 : K) + Q.entry 2 3 * (B 0 3 : K)) * (A j 0 : K) +
                       (Q.entry 2 0 * (B 1 0 : K) + Q.entry 2 1 * (B 1 1 : K) + Q.entry 2 2 * (B 1 2 : K) + Q.entry 2 3 * (B 1 3 : K)) * (A j 1 : K) +
                       (Q.entry 2 0 * (B 2 0 : K) + Q.entry 2 1 * (B 2 1 : K) + Q.entry 2 2 * (B 2 2 : K) + Q.entry 2 3 * (B 2 3 : K)) * (A j 2 : K) +
                       (Q.entry 2 0 * (B 3 0 : K) + Q.entry 2 1 * (B 3 1 : K) + Q.entry 2 2 * (B 3 2 : K) + Q.entry 2 3 * (B 3 3 : K)) * (A j 3 : K)) +
        (B u 3 : K) * ((Q.entry 3 0 * (B 0 0 : K) + Q.entry 3 1 * (B 0 1 : K) + Q.entry 3 2 * (B 0 2 : K) + Q.entry 3 3 * (B 0 3 : K)) * (A j 0 : K) +
                       (Q.entry 3 0 * (B 1 0 : K) + Q.entry 3 1 * (B 1 1 : K) + Q.entry 3 2 * (B 1 2 : K) + Q.entry 3 3 * (B 1 3 : K)) * (A j 1 : K) +
                       (Q.entry 3 0 * (B 2 0 : K) + Q.entry 3 1 * (B 2 1 : K) + Q.entry 3 2 * (B 2 2 : K) + Q.entry 3 3 * (B 2 3 : K)) * (A j 2 : K) +
                       (Q.entry 3 0 * (B 3 0 : K) + Q.entry 3 1 * (B 3 1 : K) + Q.entry 3 2 * (B 3 2 : K) + Q.entry 3 3 * (B 3 3 : K)) * (A j 3 : K)) := by
      simp only [e]; ring
    rw [hstep, hq 0, hq 1, hq 2, hq 3]
  rw [hinner 0, hinner 1, hinner 2, hinner 3]
  rw [sum4_lin (fun u => (A i u : K)) (fun u r => (B u r : K)) (fun r => Q.entry r j)]
  rw [hcast i 0, hcast i 1, hcast i 2, hcast i 3]
  fin_cases i <;> simp

private lemma gl4Act_inv_left {K : Type 0} [CommRing K] (g : GL4Z) (Q : QuadForm4 K) :
    gl4Act (gl4Inv g) (gl4Act g Q) = Q := by
  apply entry_ext
  intro i j
  rw [gl4Act_entry]
  simp only [gl4Act_entry, gl4Inv]
  exact gl4Act_comp_entry g.Minv g.M Q i j g.inv_mul

private lemma gl4Act_inv_right {K : Type 0} [CommRing K] (g : GL4Z) (Q : QuadForm4 K) :
    gl4Act g (gl4Act (gl4Inv g) Q) = Q := by
  apply entry_ext
  intro i j
  rw [gl4Act_entry]
  simp only [gl4Act_entry, gl4Inv]
  exact gl4Act_comp_entry g.M g.Minv Q i j g.mul_inv

private lemma gl4Act_mul {K : Type 0} [CommRing K] (g h : GL4Z) (Q : QuadForm4 K) :
    gl4Act ((gl4Mul g h)) Q = gl4Act g (gl4Act h Q) := by
  apply entry_ext
  intro i j
  rw [gl4Act_entry, gl4Act_entry]
  simp only [gl4Act_entry]
  have hstep1 : ∀ p : Fin 4,
      ((h.M p 0 : K) * (Q.entry 0 0 * (h.M 0 0 : K) + Q.entry 0 1 * (h.M 0 1 : K) + Q.entry 0 2 * (h.M 0 2 : K) + Q.entry 0 3 * (h.M 0 3 : K)) +
       (h.M p 1 : K) * (Q.entry 1 0 * (h.M 0 0 : K) + Q.entry 1 1 * (h.M 0 1 : K) + Q.entry 1 2 * (h.M 0 2 : K) + Q.entry 1 3 * (h.M 0 3 : K)) +
       (h.M p 2 : K) * (Q.entry 2 0 * (h.M 0 0 : K) + Q.entry 2 1 * (h.M 0 1 : K) + Q.entry 2 2 * (h.M 0 2 : K) + Q.entry 2 3 * (h.M 0 3 : K)) +
       (h.M p 3 : K) * (Q.entry 3 0 * (h.M 0 0 : K) + Q.entry 3 1 * (h.M 0 1 : K) + Q.entry 3 2 * (h.M 0 2 : K) + Q.entry 3 3 * (h.M 0 3 : K))) * (g.M j 0 : K) +
      ((h.M p 0 : K) * (Q.entry 0 0 * (h.M 1 0 : K) + Q.entry 0 1 * (h.M 1 1 : K) + Q.entry 0 2 * (h.M 1 2 : K) + Q.entry 0 3 * (h.M 1 3 : K)) +
       (h.M p 1 : K) * (Q.entry 1 0 * (h.M 1 0 : K) + Q.entry 1 1 * (h.M 1 1 : K) + Q.entry 1 2 * (h.M 1 2 : K) + Q.entry 1 3 * (h.M 1 3 : K)) +
       (h.M p 2 : K) * (Q.entry 2 0 * (h.M 1 0 : K) + Q.entry 2 1 * (h.M 1 1 : K) + Q.entry 2 2 * (h.M 1 2 : K) + Q.entry 2 3 * (h.M 1 3 : K)) +
       (h.M p 3 : K) * (Q.entry 3 0 * (h.M 1 0 : K) + Q.entry 3 1 * (h.M 1 1 : K) + Q.entry 3 2 * (h.M 1 2 : K) + Q.entry 3 3 * (h.M 1 3 : K))) * (g.M j 1 : K) +
      ((h.M p 0 : K) * (Q.entry 0 0 * (h.M 2 0 : K) + Q.entry 0 1 * (h.M 2 1 : K) + Q.entry 0 2 * (h.M 2 2 : K) + Q.entry 0 3 * (h.M 2 3 : K)) +
       (h.M p 1 : K) * (Q.entry 1 0 * (h.M 2 0 : K) + Q.entry 1 1 * (h.M 2 1 : K) + Q.entry 1 2 * (h.M 2 2 : K) + Q.entry 1 3 * (h.M 2 3 : K)) +
       (h.M p 2 : K) * (Q.entry 2 0 * (h.M 2 0 : K) + Q.entry 2 1 * (h.M 2 1 : K) + Q.entry 2 2 * (h.M 2 2 : K) + Q.entry 2 3 * (h.M 2 3 : K)) +
       (h.M p 3 : K) * (Q.entry 3 0 * (h.M 2 0 : K) + Q.entry 3 1 * (h.M 2 1 : K) + Q.entry 3 2 * (h.M 2 2 : K) + Q.entry 3 3 * (h.M 2 3 : K))) * (g.M j 2 : K) +
      ((h.M p 0 : K) * (Q.entry 0 0 * (h.M 3 0 : K) + Q.entry 0 1 * (h.M 3 1 : K) + Q.entry 0 2 * (h.M 3 2 : K) + Q.entry 0 3 * (h.M 3 3 : K)) +
       (h.M p 1 : K) * (Q.entry 1 0 * (h.M 3 0 : K) + Q.entry 1 1 * (h.M 3 1 : K) + Q.entry 1 2 * (h.M 3 2 : K) + Q.entry 1 3 * (h.M 3 3 : K)) +
       (h.M p 2 : K) * (Q.entry 2 0 * (h.M 3 0 : K) + Q.entry 2 1 * (h.M 3 1 : K) + Q.entry 2 2 * (h.M 3 2 : K) + Q.entry 2 3 * (h.M 3 3 : K)) +
       (h.M p 3 : K) * (Q.entry 3 0 * (h.M 3 0 : K) + Q.entry 3 1 * (h.M 3 1 : K) + Q.entry 3 2 * (h.M 3 2 : K) + Q.entry 3 3 * (h.M 3 3 : K))) * (g.M j 3 : K) =
      (h.M p 0 : K) * (Q.entry 0 0 * (((gl4Mul g h)).M j 0 : K) + Q.entry 0 1 * (((gl4Mul g h)).M j 1 : K) +
                       Q.entry 0 2 * (((gl4Mul g h)).M j 2 : K) + Q.entry 0 3 * (((gl4Mul g h)).M j 3 : K)) +
      (h.M p 1 : K) * (Q.entry 1 0 * (((gl4Mul g h)).M j 0 : K) + Q.entry 1 1 * (((gl4Mul g h)).M j 1 : K) +
                       Q.entry 1 2 * (((gl4Mul g h)).M j 2 : K) + Q.entry 1 3 * (((gl4Mul g h)).M j 3 : K)) +
      (h.M p 2 : K) * (Q.entry 2 0 * (((gl4Mul g h)).M j 0 : K) + Q.entry 2 1 * (((gl4Mul g h)).M j 1 : K) +
                       Q.entry 2 2 * (((gl4Mul g h)).M j 2 : K) + Q.entry 2 3 * (((gl4Mul g h)).M j 3 : K)) +
      (h.M p 3 : K) * (Q.entry 3 0 * (((gl4Mul g h)).M j 0 : K) + Q.entry 3 1 * (((gl4Mul g h)).M j 1 : K) +
                       Q.entry 3 2 * (((gl4Mul g h)).M j 2 : K) + Q.entry 3 3 * (((gl4Mul g h)).M j 3 : K)) := by
    intro p
    rw [sum4_lin_L (fun r => (h.M p r : K))
      (fun r s => Q.entry r 0 * (h.M s 0 : K) + Q.entry r 1 * (h.M s 1 : K) +
                  Q.entry r 2 * (h.M s 2 : K) + Q.entry r 3 * (h.M s 3 : K))
      (fun s => (g.M j s : K))]
    have hinner : ∀ r : Fin 4,
        (Q.entry r 0 * (h.M 0 0 : K) + Q.entry r 1 * (h.M 0 1 : K) + Q.entry r 2 * (h.M 0 2 : K) + Q.entry r 3 * (h.M 0 3 : K)) * (g.M j 0 : K) +
        (Q.entry r 0 * (h.M 1 0 : K) + Q.entry r 1 * (h.M 1 1 : K) + Q.entry r 2 * (h.M 1 2 : K) + Q.entry r 3 * (h.M 1 3 : K)) * (g.M j 1 : K) +
        (Q.entry r 0 * (h.M 2 0 : K) + Q.entry r 1 * (h.M 2 1 : K) + Q.entry r 2 * (h.M 2 2 : K) + Q.entry r 3 * (h.M 2 3 : K)) * (g.M j 2 : K) +
        (Q.entry r 0 * (h.M 3 0 : K) + Q.entry r 1 * (h.M 3 1 : K) + Q.entry r 2 * (h.M 3 2 : K) + Q.entry r 3 * (h.M 3 3 : K)) * (g.M j 3 : K) =
        Q.entry r 0 * (((gl4Mul g h)).M j 0 : K) + Q.entry r 1 * (((gl4Mul g h)).M j 1 : K) +
        Q.entry r 2 * (((gl4Mul g h)).M j 2 : K) + Q.entry r 3 * (((gl4Mul g h)).M j 3 : K) := by
      intro r; simp only [gl4Mul, Int.cast_add, Int.cast_mul]; ring
    rw [hinner 0, hinner 1, hinner 2, hinner 3]
  rw [hstep1 0, hstep1 1, hstep1 2, hstep1 3]
  symm
  rw [sum4_lin_R (fun p => (g.M i p : K)) (fun p r => (h.M p r : K))
    (fun r => Q.entry r 0 * (((gl4Mul g h)).M j 0 : K) + Q.entry r 1 * (((gl4Mul g h)).M j 1 : K) +
              Q.entry r 2 * (((gl4Mul g h)).M j 2 : K) + Q.entry r 3 * (((gl4Mul g h)).M j 3 : K))]
  simp only [gl4Mul, Int.cast_add, Int.cast_mul]

private lemma gl4Act_posDef {K : Type 0} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (g : GL4Z) (Q : QuadForm4 K) :
    IsPosDef Q → IsPosDef (gl4Act g Q) := by
  intro hQ x hx
  rw [gl4Act_eval]
  apply hQ
  by_contra h0
  have hall : ∀ p : Fin 4,
      (g.M 0 p : K) * x 0 + (g.M 1 p : K) * x 1 + (g.M 2 p : K) * x 2 + (g.M 3 p : K) * x 3 = 0 := by
    intro p
    by_contra hp
    exact h0 ⟨p, hp⟩
  rcases hx with ⟨k, hxk⟩
  apply hxk
  have hcast : ∀ r : Fin 4,
      (g.M r 0 : K) * (g.Minv 0 k : K) + (g.M r 1 : K) * (g.Minv 1 k : K) +
      (g.M r 2 : K) * (g.Minv 2 k : K) + (g.M r 3 : K) * (g.Minv 3 k : K) =
        if r = k then (1 : K) else (0 : K) := by
    intro r
    have h := congrArg (Int.cast (R := K)) (g.mul_inv r k)
    simp only [Int.cast_add, Int.cast_mul, apply_ite (Int.cast (R := K)), Int.cast_one, Int.cast_zero] at h
    exact h
  have hcomb :
      ((g.M 0 0 : K) * x 0 + (g.M 1 0 : K) * x 1 + (g.M 2 0 : K) * x 2 + (g.M 3 0 : K) * x 3) * (g.Minv 0 k : K) +
      ((g.M 0 1 : K) * x 0 + (g.M 1 1 : K) * x 1 + (g.M 2 1 : K) * x 2 + (g.M 3 1 : K) * x 3) * (g.Minv 1 k : K) +
      ((g.M 0 2 : K) * x 0 + (g.M 1 2 : K) * x 1 + (g.M 2 2 : K) * x 2 + (g.M 3 2 : K) * x 3) * (g.Minv 2 k : K) +
      ((g.M 0 3 : K) * x 0 + (g.M 1 3 : K) * x 1 + (g.M 2 3 : K) * x 2 + (g.M 3 3 : K) * x 3) * (g.Minv 3 k : K) = 0 := by
    rw [hall 0, hall 1, hall 2, hall 3]; ring
  have hre :
      ((g.M 0 0 : K) * x 0 + (g.M 1 0 : K) * x 1 + (g.M 2 0 : K) * x 2 + (g.M 3 0 : K) * x 3) * (g.Minv 0 k : K) +
      ((g.M 0 1 : K) * x 0 + (g.M 1 1 : K) * x 1 + (g.M 2 1 : K) * x 2 + (g.M 3 1 : K) * x 3) * (g.Minv 1 k : K) +
      ((g.M 0 2 : K) * x 0 + (g.M 1 2 : K) * x 1 + (g.M 2 2 : K) * x 2 + (g.M 3 2 : K) * x 3) * (g.Minv 2 k : K) +
      ((g.M 0 3 : K) * x 0 + (g.M 1 3 : K) * x 1 + (g.M 2 3 : K) * x 2 + (g.M 3 3 : K) * x 3) * (g.Minv 3 k : K) =
      x 0 * ((g.M 0 0 : K) * (g.Minv 0 k : K) + (g.M 0 1 : K) * (g.Minv 1 k : K) +
             (g.M 0 2 : K) * (g.Minv 2 k : K) + (g.M 0 3 : K) * (g.Minv 3 k : K)) +
      x 1 * ((g.M 1 0 : K) * (g.Minv 0 k : K) + (g.M 1 1 : K) * (g.Minv 1 k : K) +
             (g.M 1 2 : K) * (g.Minv 2 k : K) + (g.M 1 3 : K) * (g.Minv 3 k : K)) +
      x 2 * ((g.M 2 0 : K) * (g.Minv 0 k : K) + (g.M 2 1 : K) * (g.Minv 1 k : K) +
             (g.M 2 2 : K) * (g.Minv 2 k : K) + (g.M 2 3 : K) * (g.Minv 3 k : K)) +
      x 3 * ((g.M 3 0 : K) * (g.Minv 0 k : K) + (g.M 3 1 : K) * (g.Minv 1 k : K) +
             (g.M 3 2 : K) * (g.Minv 2 k : K) + (g.M 3 3 : K) * (g.Minv 3 k : K)) := by ring
  rw [hre, hcast 0, hcast 1, hcast 2, hcast 3] at hcomb
  fin_cases k <;> simp at hcomb <;> exact hcomb

private lemma coneEquiv_refl {K : Type 0} [CommRing K] [LE K] (A : Fin 10 → QuadForm4 K) :
    ConeEquiv A A := by
  refine ⟨gl4Id, fun Q => ?_⟩
  have hid : gl4Act gl4Id Q = Q := by
    apply quadForm4_ext <;> simp [gl4Id, gl4Act, QuadForm4.entry]
  rw [hid]

private lemma coneEquiv_trans {K : Type 0} [CommRing K] [LE K] {A B C : Fin 10 → QuadForm4 K}
    (h1 : ConeEquiv A B) (h2 : ConeEquiv B C) : ConeEquiv A C := by
  rcases h1 with ⟨g1, hg1⟩
  rcases h2 with ⟨g2, hg2⟩
  refine ⟨(gl4Mul g2 g1), fun Q => ?_⟩
  rw [gl4Act_mul]
  exact (hg1 Q).trans (hg2 (gl4Act g1 Q))

/-! ### Part 1: Triality partition, positive definiteness of `centralForm`, and 8-vertex Delaunay 16-cell -/

private lemma triality_sums :
    sumFin (fun i => secondPerfectRays (triad1 i)) = centralForm ∧
    sumFin (fun i => secondPerfectRays (triad2 i)) = centralForm ∧
    sumFin (fun i => secondPerfectRays (triad3 i)) = centralForm := by
  refine ⟨?_, ?_, ?_⟩ <;> (apply quadForm4_ext <;> decide)

private lemma centralForm_eval_sos {K : Type 0} [CommRing K] (x : Fin 4 → K) :
    (centralForm.castInt (R := K)).eval x =
      x 0 ^ 2 + x 1 ^ 2 + (x 2 - x 3) ^ 2 + (x 0 + x 1 - x 2 - x 3) ^ 2 := by
  simp only [centralForm, QuadForm4.castInt, QuadForm4.eval]
  push_cast
  ring

private lemma centralForm_posDef {K : Type 0} [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    IsPosDef (centralForm.castInt (R := K)) := by
  intro x hx
  rw [centralForm_eval_sos]
  have h0 : (0 : K) ≤ x 0 ^ 2 := sq_nonneg_of_ord _
  have h1 : (0 : K) ≤ x 1 ^ 2 := sq_nonneg_of_ord _
  have h2 : (0 : K) ≤ (x 2 - x 3) ^ 2 := sq_nonneg_of_ord _
  have h3 : (0 : K) ≤ (x 0 + x 1 - x 2 - x 3) ^ 2 := sq_nonneg_of_ord _
  have hsum : (0 : K) ≤ x 0 ^ 2 + x 1 ^ 2 + (x 2 - x 3) ^ 2 + (x 0 + x 1 - x 2 - x 3) ^ 2 :=
    add_nonneg (add_nonneg (add_nonneg h0 h1) h2) h3
  rcases lt_or_eq_of_le hsum with hpos | hzero
  · exact hpos
  · exfalso
    have heq : x 0 ^ 2 + x 1 ^ 2 + (x 2 - x 3) ^ 2 + (x 0 + x 1 - x 2 - x 3) ^ 2 = 0 := hzero.symm
    have h0' : x 0 ^ 2 = 0 := by
      have hrest : (0 : K) ≤ x 1 ^ 2 + (x 2 - x 3) ^ 2 + (x 0 + x 1 - x 2 - x 3) ^ 2 :=
        add_nonneg (add_nonneg h1 h2) h3
      have hle : x 0 ^ 2 ≤ 0 := by
        have hstep := add_le_add_left hrest (x 0 ^ 2)
        have hrew : x 1 ^ 2 + (x 2 - x 3) ^ 2 + (x 0 + x 1 - x 2 - x 3) ^ 2 + x 0 ^ 2 = 0 := by
          rw [← heq]; ring
        rw [zero_add, hrew] at hstep
        exact hstep
      exact le_antisymm hle h0
    have hx0 : x 0 = 0 := by
      by_contra hne; exact ne_of_gt (sq_pos_of_ne_zero hne) h0'
    have h1' : x 1 ^ 2 = 0 := by
      have hrest : (0 : K) ≤ (x 2 - x 3) ^ 2 + (x 0 + x 1 - x 2 - x 3) ^ 2 := add_nonneg h2 h3
      have hle : x 1 ^ 2 ≤ 0 := by
        have hstep := add_le_add_left hrest (x 1 ^ 2)
        have hrew : (x 2 - x 3) ^ 2 + (x 0 + x 1 - x 2 - x 3) ^ 2 + x 1 ^ 2 = 0 := by
          rw [← heq, hx0]; ring
        rw [zero_add, hrew] at hstep
        exact hstep
      exact le_antisymm hle h1
    have hx1 : x 1 = 0 := by
      by_contra hne; exact ne_of_gt (sq_pos_of_ne_zero hne) h1'
    have h2' : (x 2 - x 3) ^ 2 = 0 := by
      have hle : (x 2 - x 3) ^ 2 ≤ 0 := by
        have hstep := add_le_add_left h3 ((x 2 - x 3) ^ 2)
        have hrew : (x 0 + x 1 - x 2 - x 3) ^ 2 + (x 2 - x 3) ^ 2 = 0 := by
          rw [← heq, hx0, hx1]; ring
        rw [zero_add, hrew] at hstep
        exact hstep
      exact le_antisymm hle h2
    have hx23 : x 2 - x 3 = 0 := by
      by_contra hne; exact ne_of_gt (sq_pos_of_ne_zero hne) h2'
    have hx2_eq : x 2 = x 3 := sub_eq_zero.mp hx23
    have h3' : (x 0 + x 1 - x 2 - x 3) ^ 2 = 0 := by
      rw [hx0, hx1, hx23] at heq
      have hrew : (0 : K) ^ 2 + 0 ^ 2 + 0 ^ 2 + (0 + 0 - x 2 - x 3) ^ 2 =
          (x 0 + x 1 - x 2 - x 3) ^ 2 := by rw [hx0, hx1]; ring
      rw [← hrew]; exact heq
    have hx3_sum : x 0 + x 1 - x 2 - x 3 = 0 := by
      by_contra hne; exact ne_of_gt (sq_pos_of_ne_zero hne) h3'
    have hx3 : x 3 = 0 := by
      have h2x3 : (2 : K) * x 3 = 0 := by
        calc (2 : K) * x 3 = -(x 0 + x 1 - x 2 - x 3) + (x 0 + x 1) - (x 2 - x 3) := by ring
          _ = 0 := by rw [hx3_sum, hx0, hx1, hx23]; ring
      rcases mul_eq_zero.mp h2x3 with h20 | hx30
      · exact (two_ne_zero_ord h20).elim
      · exact hx30
    have hx2 : x 2 = 0 := by rw [hx2_eq, hx3]
    rcases hx with ⟨i, hi⟩
    fin_cases i
    · exact hi hx0
    · exact hi hx1
    · exact hi hx2
    · exact hi hx3

private lemma int_sq_nonneg (a : ℤ) : (0 : ℤ) ≤ a ^ 2 := by
  rw [sq]
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -a := by omega
    have := Int.mul_nonneg hneg hneg
    have hrew : (-a) * (-a) = a * a := by ring
    omega

private lemma int_sq_ge_one {a : ℤ} (ha : a ≠ 0) : (1 : ℤ) ≤ a ^ 2 := by
  have h1 : 1 ≤ a ∨ 1 ≤ -a := by omega
  rcases h1 with hpos | hneg
  · have hmul : 1 * 1 ≤ a * a := Int.mul_le_mul hpos hpos (by omega) (by omega)
    have hrew : a * a = a ^ 2 := by ring
    omega
  · have hmul : 1 * 1 ≤ (-a) * (-a) := Int.mul_le_mul hneg hneg (by omega) (by omega)
    have hrew : (-a) * (-a) = a ^ 2 := by ring
    omega

private lemma int_sq_eq_zero {a : ℤ} (ha : a ^ 2 = 0) : a = 0 := by
  by_contra hne
  have := int_sq_ge_one hne
  omega

private lemma int_sq_eq_one {a : ℤ} (ha : a ^ 2 = 1) : a = 1 ∨ a = -1 := by
  have hge4 : ∀ x : ℤ, 2 ≤ x → 4 ≤ x ^ 2 := fun x hx => by
    have hmul : 2 * 2 ≤ x * x := Int.mul_le_mul hx hx (by omega) (by omega)
    have hrew : x * x = x ^ 2 := by ring
    omega
  have hle : a ≤ 1 := by
    by_contra hlt
    have := hge4 a (by omega)
    omega
  have hge : -1 ≤ a := by
    by_contra hlt
    have h := hge4 (-a) (by omega)
    have hrew : (-a) ^ 2 = a ^ 2 := by ring
    omega
  have hne : a ≠ 0 := by intro h0; subst h0; omega
  omega

private lemma int_four_sq_ge_one (u : Fin 4 → ℤ) :
    (1 : ℤ) ≤ (u 0) ^ 2 + (u 1) ^ 2 + (u 2 - u 3) ^ 2 + (u 0 + u 1 - u 2 - u 3 + 1) ^ 2 := by
  have s0 := int_sq_nonneg (u 0)
  have s1 := int_sq_nonneg (u 1)
  have s2 := int_sq_nonneg (u 2 - u 3)
  have s3 := int_sq_nonneg (u 0 + u 1 - u 2 - u 3 + 1)
  by_cases h0 : u 0 = 0
  · by_cases h1 : u 1 = 0
    · by_cases h2 : u 2 - u 3 = 0
      · have h3 : u 0 + u 1 - u 2 - u 3 + 1 ≠ 0 := by omega
        have := int_sq_ge_one h3
        omega
      · have := int_sq_ge_one h2
        omega
    · have := int_sq_ge_one h1
      omega
  · have := int_sq_ge_one h0
    omega

private lemma int_four_sq_eq_one_iff (u : Fin 4 → ℤ) :
    (u 0) ^ 2 + (u 1) ^ 2 + (u 2 - u 3) ^ 2 + (u 0 + u 1 - u 2 - u 3 + 1) ^ 2 = 1 ↔
      hole1Vertices u := by
  constructor
  · intro h
    have s0 := int_sq_nonneg (u 0)
    have s1 := int_sq_nonneg (u 1)
    have s2 := int_sq_nonneg (u 2 - u 3)
    have s3 := int_sq_nonneg (u 0 + u 1 - u 2 - u 3 + 1)
    have hsplit :
        ((u 0) ^ 2 = 1 ∧ (u 1) ^ 2 = 0 ∧ (u 2 - u 3) ^ 2 = 0 ∧ (u 0 + u 1 - u 2 - u 3 + 1) ^ 2 = 0) ∨
        ((u 0) ^ 2 = 0 ∧ (u 1) ^ 2 = 1 ∧ (u 2 - u 3) ^ 2 = 0 ∧ (u 0 + u 1 - u 2 - u 3 + 1) ^ 2 = 0) ∨
        ((u 0) ^ 2 = 0 ∧ (u 1) ^ 2 = 0 ∧ (u 2 - u 3) ^ 2 = 1 ∧ (u 0 + u 1 - u 2 - u 3 + 1) ^ 2 = 0) ∨
        ((u 0) ^ 2 = 0 ∧ (u 1) ^ 2 = 0 ∧ (u 2 - u 3) ^ 2 = 0 ∧ (u 0 + u 1 - u 2 - u 3 + 1) ^ 2 = 1) := by
      omega
    simp only [hole1Vertices]
    rcases hsplit with ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩
    · have hb0 := int_sq_eq_zero hb; have hc0 := int_sq_eq_zero hc; have hd0 := int_sq_eq_zero hd
      rcases int_sq_eq_one ha with ha1 | ha1
      · right; right; right; right; right; right; right; exact ⟨by omega, by omega, by omega, by omega⟩
      · left; exact ⟨by omega, by omega, by omega, by omega⟩
    · have ha0 := int_sq_eq_zero ha; have hc0 := int_sq_eq_zero hc; have hd0 := int_sq_eq_zero hd
      rcases int_sq_eq_one hb with hb1 | hb1
      · right; right; right; right; right; right; left; exact ⟨by omega, by omega, by omega, by omega⟩
      · right; left; exact ⟨by omega, by omega, by omega, by omega⟩
    · have ha0 := int_sq_eq_zero ha; have hb0 := int_sq_eq_zero hb; have hd0 := int_sq_eq_zero hd
      rcases int_sq_eq_one hc with hc1 | hc1
      · right; right; right; right; left; exact ⟨by omega, by omega, by omega, by omega⟩
      · right; right; right; left; exact ⟨by omega, by omega, by omega, by omega⟩
    · have ha0 := int_sq_eq_zero ha; have hb0 := int_sq_eq_zero hb; have hc0 := int_sq_eq_zero hc
      rcases int_sq_eq_one hd with hd1 | hd1
      · right; right; left; exact ⟨by omega, by omega, by omega, by omega⟩
      · right; right; right; right; right; left; exact ⟨by omega, by omega, by omega, by omega⟩
  · intro h
    simp only [hole1Vertices] at h
    rcases h with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ |
      ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ <;>
      rw [h0, h1, h2, h3] <;> decide

private lemma centralForm_hole1_eval {K : Type 0} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (u : Fin 4 → ℤ) :
    (centralForm.castInt (R := K)).eval
      (fun i => (u i : K) - match i.val with | 2 => (2 : K)⁻¹ | 3 => (2 : K)⁻¹ | _ => 0) =
      (((u 0) ^ 2 + (u 1) ^ 2 + (u 2 - u 3) ^ 2 + (u 0 + u 1 - u 2 - u 3 + 1) ^ 2 : ℤ) : K) := by
  rw [centralForm_eval_sos]
  have hhalf : (2 : K)⁻¹ + (2 : K)⁻¹ = (1 : K) := by
    have h2 : (2 : K) * (2 : K)⁻¹ = 1 := mul_inv_cancel₀ two_ne_zero_ord
    calc (2 : K)⁻¹ + (2 : K)⁻¹ = (2 : K) * (2 : K)⁻¹ := by ring
      _ = 1 := h2
  push_cast
  have hstep :
      ((u 0 : K) - 0) ^ 2 + ((u 1 : K) - 0) ^ 2 +
      (((u 2 : K) - (2 : K)⁻¹) - ((u 3 : K) - (2 : K)⁻¹)) ^ 2 +
      (((u 0 : K) - 0) + ((u 1 : K) - 0) - ((u 2 : K) - (2 : K)⁻¹) - ((u 3 : K) - (2 : K)⁻¹)) ^ 2 =
      (u 0 : K) ^ 2 + (u 1 : K) ^ 2 + ((u 2 : K) - (u 3 : K)) ^ 2 +
      ((u 0 : K) + (u 1 : K) - (u 2 : K) - (u 3 : K) + ((2 : K)⁻¹ + (2 : K)⁻¹)) ^ 2 := by ring
  change ((u 0 : K) - 0) ^ 2 + ((u 1 : K) - 0) ^ 2 +
    (((u 2 : K) - (2 : K)⁻¹) - ((u 3 : K) - (2 : K)⁻¹)) ^ 2 +
    (((u 0 : K) - 0) + ((u 1 : K) - 0) - ((u 2 : K) - (2 : K)⁻¹) - ((u 3 : K) - (2 : K)⁻¹)) ^ 2 = _
  rw [hstep, hhalf]

private lemma nat_cast_nonneg_ord {K : Type 0} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (n : ℕ) : (0 : K) ≤ (n : K) := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact add_nonneg ih (le_of_lt zero_lt_one)

private lemma nat_cast_pos_ord {K : Type 0} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (n : ℕ) : (0 : K) < ((n + 1 : ℕ) : K) := by
  push_cast
  exact add_pos_of_nonneg_of_pos (nat_cast_nonneg_ord n) zero_lt_one

private lemma int_cast_le_iff_ord {K : Type 0} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a b : ℤ) : (a : K) ≤ (b : K) ↔ a ≤ b := by
  have hnonneg : ∀ z : ℤ, (0 : K) ≤ (z : K) ↔ 0 ≤ z := by
    intro z
    cases z with
    | ofNat n =>
      exact ⟨fun _ => Int.natCast_nonneg n, fun _ => by simp [nat_cast_nonneg_ord]⟩
    | negSucc n =>
      constructor
      · intro h
        exfalso
        have hpos : (0 : K) < ((n + 1 : ℕ) : K) := nat_cast_pos_ord n
        have hneg : ((Int.negSucc n : ℤ) : K) = -((n + 1 : ℕ) : K) := by
          rw [Int.cast_negSucc]
        rw [hneg] at h
        have hlt : -((n + 1 : ℕ) : K) < 0 := neg_lt_zero.mpr hpos
        exact not_lt_of_ge h hlt
      · intro h; omega
  constructor
  · intro h
    have hsub : (0 : K) ≤ ((b - a : ℤ) : K) := by
      push_cast; exact sub_nonneg.mpr h
    have := (hnonneg (b - a)).mp hsub
    omega
  · intro h
    have hsub : (0 : K) ≤ ((b - a : ℤ) : K) := (hnonneg (b - a)).mpr (by omega)
    push_cast at hsub
    exact sub_nonneg.mp hsub

private lemma centralForm_hole1_delaunay {K : Type 0} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (w : Fin 4 → ℤ) :
    IsDelaunayNearest (centralForm.castInt (R := K))
      (fun i => match i.val with | 2 => (2 : K)⁻¹ | 3 => (2 : K)⁻¹ | _ => 0) w ↔
      hole1Vertices w := by
  constructor
  · intro hw
    have h0 := hw (fun _ => 0)
    rw [centralForm_hole1_eval, centralForm_hole1_eval] at h0
    have h0' : ((((w 0) ^ 2 + (w 1) ^ 2 + (w 2 - w 3) ^ 2 + (w 0 + w 1 - w 2 - w 3 + 1) ^ 2 : ℤ)) : K) ≤
        ((1 : ℤ) : K) := by
      simpa using h0
    have hle : (w 0) ^ 2 + (w 1) ^ 2 + (w 2 - w 3) ^ 2 + (w 0 + w 1 - w 2 - w 3 + 1) ^ 2 ≤ 1 :=
      (int_cast_le_iff_ord _ _).mp h0'
    have hge := int_four_sq_ge_one w
    exact (int_four_sq_eq_one_iff w).mp (le_antisymm hle hge)
  · intro hw u
    rw [centralForm_hole1_eval, centralForm_hole1_eval]
    have heq := (int_four_sq_eq_one_iff w).mpr hw
    have hge := int_four_sq_ge_one u
    rw [heq]
    exact (int_cast_le_iff_ord _ _).mpr hge

/-! ### Part 2: Unimodular bases for `principalRays`, `voronoiConeII`, `voronoiConeIII` -/

private lemma sumFin10_expand {R : Type 0} (f : Fin 10 → QuadForm4 R) [Add R] [Zero R] :
    sumFin f =
      QuadForm4.add (QuadForm4.add (QuadForm4.add (QuadForm4.add (QuadForm4.add
        (QuadForm4.add (QuadForm4.add (QuadForm4.add (QuadForm4.add
          (QuadForm4.add QuadForm4.zero (f 0)) (f 1)) (f 2)) (f 3)) (f 4))
        (f 5)) (f 6)) (f 7)) (f 8)) (f 9) := rfl

private lemma principal_sumFin_eq (d : Fin 10 → ℤ) :
    sumFin (fun k => QuadForm4.smul (d k) (principalRays k)) =
      ⟨d 0 + d 4 + d 5 + d 6,
       d 1 + d 4 + d 7 + d 8,
       d 2 + d 5 + d 7 + d 9,
       d 3 + d 6 + d 8 + d 9,
       -d 4, -d 5, -d 6, -d 7, -d 8, -d 9⟩ := by
  rw [sumFin10_expand]
  have r0 : principalRays 0 = ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ := rfl
  have r1 : principalRays 1 = ⟨0, 1, 0, 0, 0, 0, 0, 0, 0, 0⟩ := rfl
  have r2 : principalRays 2 = ⟨0, 0, 1, 0, 0, 0, 0, 0, 0, 0⟩ := rfl
  have r3 : principalRays 3 = ⟨0, 0, 0, 1, 0, 0, 0, 0, 0, 0⟩ := rfl
  have r4 : principalRays 4 = ⟨1, 1, 0, 0, -1, 0, 0, 0, 0, 0⟩ := rfl
  have r5 : principalRays 5 = ⟨1, 0, 1, 0, 0, -1, 0, 0, 0, 0⟩ := rfl
  have r6 : principalRays 6 = ⟨1, 0, 0, 1, 0, 0, -1, 0, 0, 0⟩ := rfl
  have r7 : principalRays 7 = ⟨0, 1, 1, 0, 0, 0, 0, -1, 0, 0⟩ := rfl
  have r8 : principalRays 8 = ⟨0, 1, 0, 1, 0, 0, 0, 0, -1, 0⟩ := rfl
  have r9 : principalRays 9 = ⟨0, 0, 1, 1, 0, 0, 0, 0, 0, -1⟩ := rfl
  rw [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9]
  apply quadForm4_ext <;> dsimp only [QuadForm4.add, QuadForm4.smul, QuadForm4.zero] <;> ring

private lemma coneII_sumFin_eq (d : Fin 10 → ℤ) :
    sumFin (fun k => QuadForm4.smul (d k) (voronoiConeII k)) =
      ⟨2 * d 0 + d 3 + d 4 + d 6 + d 9,
       2 * d 0 + d 1 + d 3 + d 5 + d 6 + d 8 + d 9,
       2 * d 0 + d 2 + d 3 + d 4 + d 5 + d 7 + d 9,
       2 * d 0 + d 2 + d 3 + d 6 + d 8,
       d 0 + d 3 + d 6 + d 9,
       -d 0 - d 3 - d 4 - d 9,
       -d 0 - d 3 - d 6,
       -d 0 - d 3 - d 5 - d 9,
       -d 0 - d 3 - d 6 - d 8,
       -d 2 + d 3⟩ := by
  rw [sumFin10_expand]
  have r0 : voronoiConeII 0 = ⟨2, 2, 2, 2, 1, -1, -1, -1, -1, 0⟩ := rfl
  have r1 : voronoiConeII 1 = ⟨0, 1, 0, 0, 0, 0, 0, 0, 0, 0⟩ := rfl
  have r2 : voronoiConeII 2 = ⟨0, 0, 1, 1, 0, 0, 0, 0, 0, -1⟩ := rfl
  have r3 : voronoiConeII 3 = ⟨1, 1, 1, 1, 1, -1, -1, -1, -1, 1⟩ := rfl
  have r4 : voronoiConeII 4 = ⟨1, 0, 1, 0, 0, -1, 0, 0, 0, 0⟩ := rfl
  have r5 : voronoiConeII 5 = ⟨0, 1, 1, 0, 0, 0, 0, -1, 0, 0⟩ := rfl
  have r6 : voronoiConeII 6 = ⟨1, 1, 0, 1, 1, 0, -1, 0, -1, 0⟩ := rfl
  have r7 : voronoiConeII 7 = ⟨0, 0, 1, 0, 0, 0, 0, 0, 0, 0⟩ := rfl
  have r8 : voronoiConeII 8 = ⟨0, 1, 0, 1, 0, 0, 0, 0, -1, 0⟩ := rfl
  have r9 : voronoiConeII 9 = ⟨1, 1, 1, 0, 1, -1, 0, -1, 0, 0⟩ := rfl
  rw [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9]
  apply quadForm4_ext <;> dsimp only [QuadForm4.add, QuadForm4.smul, QuadForm4.zero] <;> ring

private lemma coneIII_sumFin_eq (d : Fin 10 → ℤ) :
    sumFin (fun k => QuadForm4.smul (d k) (voronoiConeIII k)) =
      ⟨2 * d 0 + d 3 + d 4 + d 6 + d 7 + d 9,
       2 * d 0 + d 1 + d 3 + d 5 + d 6 + d 8 + d 9,
       2 * d 0 + d 2 + d 3 + d 4 + d 5 + d 9,
       2 * d 0 + d 2 + d 3 + d 6 + d 7 + d 8,
       d 0 + d 3 + d 6 + d 9,
       -d 0 - d 3 - d 4 - d 9,
       -d 0 - d 3 - d 6 - d 7,
       -d 0 - d 3 - d 5 - d 9,
       -d 0 - d 3 - d 6 - d 8,
       -d 2 + d 3⟩ := by
  rw [sumFin10_expand]
  have r0 : voronoiConeIII 0 = ⟨2, 2, 2, 2, 1, -1, -1, -1, -1, 0⟩ := rfl
  have r1 : voronoiConeIII 1 = ⟨0, 1, 0, 0, 0, 0, 0, 0, 0, 0⟩ := rfl
  have r2 : voronoiConeIII 2 = ⟨0, 0, 1, 1, 0, 0, 0, 0, 0, -1⟩ := rfl
  have r3 : voronoiConeIII 3 = ⟨1, 1, 1, 1, 1, -1, -1, -1, -1, 1⟩ := rfl
  have r4 : voronoiConeIII 4 = ⟨1, 0, 1, 0, 0, -1, 0, 0, 0, 0⟩ := rfl
  have r5 : voronoiConeIII 5 = ⟨0, 1, 1, 0, 0, 0, 0, -1, 0, 0⟩ := rfl
  have r6 : voronoiConeIII 6 = ⟨1, 1, 0, 1, 1, 0, -1, 0, -1, 0⟩ := rfl
  have r7 : voronoiConeIII 7 = ⟨1, 0, 0, 1, 0, 0, -1, 0, 0, 0⟩ := rfl
  have r8 : voronoiConeIII 8 = ⟨0, 1, 0, 1, 0, 0, 0, 0, -1, 0⟩ := rfl
  have r9 : voronoiConeIII 9 = ⟨1, 1, 1, 0, 1, -1, 0, -1, 0, 0⟩ := rfl
  rw [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9]
  apply quadForm4_ext <;> dsimp only [QuadForm4.add, QuadForm4.smul, QuadForm4.zero] <;> ring

private lemma principalRays_unimodular : IsUnimodularBasis principalRays := by
  intro M
  let c : Fin 10 → ℤ := fun k =>
    match k.val with
    | 0 => M.a11 + M.a12 + M.a13 + M.a14
    | 1 => M.a22 + M.a12 + M.a23 + M.a24
    | 2 => M.a33 + M.a13 + M.a23 + M.a34
    | 3 => M.a44 + M.a14 + M.a24 + M.a34
    | 4 => -M.a12
    | 5 => -M.a13
    | 6 => -M.a14
    | 7 => -M.a23
    | 8 => -M.a24
    | _ => -M.a34
  refine ⟨c, ?_, ?_⟩
  · dsimp only
    rw [principal_sumFin_eq]
    have hc0 : c 0 = M.a11 + M.a12 + M.a13 + M.a14 := rfl
    have hc1 : c 1 = M.a22 + M.a12 + M.a23 + M.a24 := rfl
    have hc2 : c 2 = M.a33 + M.a13 + M.a23 + M.a34 := rfl
    have hc3 : c 3 = M.a44 + M.a14 + M.a24 + M.a34 := rfl
    have hc4 : c 4 = -M.a12 := rfl
    have hc5 : c 5 = -M.a13 := rfl
    have hc6 : c 6 = -M.a14 := rfl
    have hc7 : c 7 = -M.a23 := rfl
    have hc8 : c 8 = -M.a24 := rfl
    have hc9 : c 9 = -M.a34 := rfl
    rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9]
    apply quadForm4_ext <;> ring
  · intro d hd
    rw [principal_sumFin_eq] at hd
    have h11 := congrArg QuadForm4.a11 hd
    have h22 := congrArg QuadForm4.a22 hd
    have h33 := congrArg QuadForm4.a33 hd
    have h44 := congrArg QuadForm4.a44 hd
    have h12 := congrArg QuadForm4.a12 hd
    have h13 := congrArg QuadForm4.a13 hd
    have h14 := congrArg QuadForm4.a14 hd
    have h23 := congrArg QuadForm4.a23 hd
    have h24 := congrArg QuadForm4.a24 hd
    have h34 := congrArg QuadForm4.a34 hd
    dsimp only at h11 h22 h33 h44 h12 h13 h14 h23 h24 h34
    funext k
    fin_cases k
    · change d 0 = M.a11 + M.a12 + M.a13 + M.a14; omega
    · change d 1 = M.a22 + M.a12 + M.a23 + M.a24; omega
    · change d 2 = M.a33 + M.a13 + M.a23 + M.a34; omega
    · change d 3 = M.a44 + M.a14 + M.a24 + M.a34; omega
    · change d 4 = -M.a12; omega
    · change d 5 = -M.a13; omega
    · change d 6 = -M.a14; omega
    · change d 7 = -M.a23; omega
    · change d 8 = -M.a24; omega
    · change d 9 = -M.a34; omega

private lemma voronoiConeII_unimodular : IsUnimodularBasis voronoiConeII := by
  intro M
  let c : Fin 10 → ℤ := fun k =>
    match k.val with
    | 0 => M.a11 + M.a44 + M.a13 + M.a14 + M.a24 + M.a34
    | 1 => -M.a11 + M.a22 - M.a13 - M.a14 + M.a23 + M.a24
    | 2 => -M.a11 - M.a13 - M.a14 - M.a34
    | 3 => -M.a11 - M.a13 - M.a14
    | 4 => -M.a44 - M.a12 - M.a13 - M.a14 - M.a24 - M.a34
    | 5 => -M.a44 - M.a12 - M.a14 - M.a23 - M.a24 - M.a34
    | 6 => -M.a44 - M.a14 - M.a24 - M.a34
    | 7 => M.a33 + M.a12 + M.a13 + M.a14 + M.a23 + M.a34
    | 8 => M.a14 - M.a24
    | _ => M.a12 + M.a14
  refine ⟨c, ?_, ?_⟩
  · dsimp only
    rw [coneII_sumFin_eq]
    have hc0 : c 0 = M.a11 + M.a44 + M.a13 + M.a14 + M.a24 + M.a34 := rfl
    have hc1 : c 1 = -M.a11 + M.a22 - M.a13 - M.a14 + M.a23 + M.a24 := rfl
    have hc2 : c 2 = -M.a11 - M.a13 - M.a14 - M.a34 := rfl
    have hc3 : c 3 = -M.a11 - M.a13 - M.a14 := rfl
    have hc4 : c 4 = -M.a44 - M.a12 - M.a13 - M.a14 - M.a24 - M.a34 := rfl
    have hc5 : c 5 = -M.a44 - M.a12 - M.a14 - M.a23 - M.a24 - M.a34 := rfl
    have hc6 : c 6 = -M.a44 - M.a14 - M.a24 - M.a34 := rfl
    have hc7 : c 7 = M.a33 + M.a12 + M.a13 + M.a14 + M.a23 + M.a34 := rfl
    have hc8 : c 8 = M.a14 - M.a24 := rfl
    have hc9 : c 9 = M.a12 + M.a14 := rfl
    rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9]
    apply quadForm4_ext <;> ring
  · intro d hd
    rw [coneII_sumFin_eq] at hd
    have h11 := congrArg QuadForm4.a11 hd
    have h22 := congrArg QuadForm4.a22 hd
    have h33 := congrArg QuadForm4.a33 hd
    have h44 := congrArg QuadForm4.a44 hd
    have h12 := congrArg QuadForm4.a12 hd
    have h13 := congrArg QuadForm4.a13 hd
    have h14 := congrArg QuadForm4.a14 hd
    have h23 := congrArg QuadForm4.a23 hd
    have h24 := congrArg QuadForm4.a24 hd
    have h34 := congrArg QuadForm4.a34 hd
    dsimp only at h11 h22 h33 h44 h12 h13 h14 h23 h24 h34
    funext k
    fin_cases k
    · change d 0 = M.a11 + M.a44 + M.a13 + M.a14 + M.a24 + M.a34; omega
    · change d 1 = -M.a11 + M.a22 - M.a13 - M.a14 + M.a23 + M.a24; omega
    · change d 2 = -M.a11 - M.a13 - M.a14 - M.a34; omega
    · change d 3 = -M.a11 - M.a13 - M.a14; omega
    · change d 4 = -M.a44 - M.a12 - M.a13 - M.a14 - M.a24 - M.a34; omega
    · change d 5 = -M.a44 - M.a12 - M.a14 - M.a23 - M.a24 - M.a34; omega
    · change d 6 = -M.a44 - M.a14 - M.a24 - M.a34; omega
    · change d 7 = M.a33 + M.a12 + M.a13 + M.a14 + M.a23 + M.a34; omega
    · change d 8 = M.a14 - M.a24; omega
    · change d 9 = M.a12 + M.a14; omega

private lemma voronoiConeIII_unimodular : IsUnimodularBasis voronoiConeIII := by
  intro M
  let c : Fin 10 → ℤ := fun k =>
    match k.val with
    | 0 => M.a11 + M.a33 + M.a44 + M.a12 + 2 * M.a13 + 2 * M.a14 + M.a23 + M.a24 + 2 * M.a34
    | 1 => -M.a11 + M.a22 - M.a13 - M.a14 + M.a23 + M.a24
    | 2 => -M.a11 - M.a13 - M.a14 - M.a34
    | 3 => -M.a11 - M.a13 - M.a14
    | 4 => -M.a44 - M.a12 - M.a13 - M.a14 - M.a24 - M.a34
    | 5 => -M.a44 - M.a12 - M.a14 - M.a23 - M.a24 - M.a34
    | 6 => -M.a44 - M.a14 - M.a24 - M.a34
    | 7 => -M.a33 - M.a12 - M.a13 - M.a14 - M.a23 - M.a34
    | 8 => -M.a33 - M.a12 - M.a13 - M.a23 - M.a24 - M.a34
    | _ => -M.a33 - M.a13 - M.a23 - M.a34
  refine ⟨c, ?_, ?_⟩
  · dsimp only
    rw [coneIII_sumFin_eq]
    have hc0 : c 0 = M.a11 + M.a33 + M.a44 + M.a12 + 2 * M.a13 + 2 * M.a14 + M.a23 + M.a24 + 2 * M.a34 := rfl
    have hc1 : c 1 = -M.a11 + M.a22 - M.a13 - M.a14 + M.a23 + M.a24 := rfl
    have hc2 : c 2 = -M.a11 - M.a13 - M.a14 - M.a34 := rfl
    have hc3 : c 3 = -M.a11 - M.a13 - M.a14 := rfl
    have hc4 : c 4 = -M.a44 - M.a12 - M.a13 - M.a14 - M.a24 - M.a34 := rfl
    have hc5 : c 5 = -M.a44 - M.a12 - M.a14 - M.a23 - M.a24 - M.a34 := rfl
    have hc6 : c 6 = -M.a44 - M.a14 - M.a24 - M.a34 := rfl
    have hc7 : c 7 = -M.a33 - M.a12 - M.a13 - M.a14 - M.a23 - M.a34 := rfl
    have hc8 : c 8 = -M.a33 - M.a12 - M.a13 - M.a23 - M.a24 - M.a34 := rfl
    have hc9 : c 9 = -M.a33 - M.a13 - M.a23 - M.a34 := rfl
    rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9]
    apply quadForm4_ext <;> ring
  · intro d hd
    rw [coneIII_sumFin_eq] at hd
    have h11 := congrArg QuadForm4.a11 hd
    have h22 := congrArg QuadForm4.a22 hd
    have h33 := congrArg QuadForm4.a33 hd
    have h44 := congrArg QuadForm4.a44 hd
    have h12 := congrArg QuadForm4.a12 hd
    have h13 := congrArg QuadForm4.a13 hd
    have h14 := congrArg QuadForm4.a14 hd
    have h23 := congrArg QuadForm4.a23 hd
    have h24 := congrArg QuadForm4.a24 hd
    have h34 := congrArg QuadForm4.a34 hd
    dsimp only at h11 h22 h33 h44 h12 h13 h14 h23 h24 h34
    funext k
    fin_cases k
    · change d 0 = M.a11 + M.a33 + M.a44 + M.a12 + 2 * M.a13 + 2 * M.a14 + M.a23 + M.a24 + 2 * M.a34; omega
    · change d 1 = -M.a11 + M.a22 - M.a13 - M.a14 + M.a23 + M.a24; omega
    · change d 2 = -M.a11 - M.a13 - M.a14 - M.a34; omega
    · change d 3 = -M.a11 - M.a13 - M.a14; omega
    · change d 4 = -M.a44 - M.a12 - M.a13 - M.a14 - M.a24 - M.a34; omega
    · change d 5 = -M.a44 - M.a12 - M.a14 - M.a23 - M.a24 - M.a34; omega
    · change d 6 = -M.a44 - M.a14 - M.a24 - M.a34; omega
    · change d 7 = -M.a33 - M.a12 - M.a13 - M.a14 - M.a23 - M.a34; omega
    · change d 8 = -M.a33 - M.a12 - M.a13 - M.a23 - M.a24 - M.a34; omega
    · change d 9 = -M.a33 - M.a13 - M.a23 - M.a34; omega

/-! ### Part 3: Stabilizer generators, 16 + 48 orbit decomposition, and unimodularity of all 64 cones -/

private def mat4 (r00 r01 r02 r03 r10 r11 r12 r13 r20 r21 r22 r23 r30 r31 r32 r33 : ℤ) :
    Fin 4 → Fin 4 → ℤ :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => r00 | 0, 1 => r01 | 0, 2 => r02 | 0, 3 => r03
    | 1, 0 => r10 | 1, 1 => r11 | 1, 2 => r12 | 1, 3 => r13
    | 2, 0 => r20 | 2, 1 => r21 | 2, 2 => r22 | 2, 3 => r23
    | 3, 0 => r30 | 3, 1 => r31 | 3, 2 => r32 | _, _ => r33

private def stabGen (k : Fin 5) : GL4Z :=
  match k.val with
  | 0 => ⟨mat4 (-1) 0 (-1) (-1) 0 1 0 0 0 0 1 0 0 0 0 1,
          mat4 (-1) 0 (-1) (-1) 0 1 0 0 0 0 1 0 0 0 0 1, by decide, by decide⟩
  | 1 => ⟨mat4 1 0 0 0 0 (-1) (-1) (-1) 0 0 1 0 0 0 0 1,
          mat4 1 0 0 0 0 (-1) (-1) (-1) 0 0 1 0 0 0 0 1, by decide, by decide⟩
  | 2 => ⟨mat4 1 0 0 0 0 1 0 0 (-1) (-1) (-1) (-1) 0 0 0 1,
          mat4 1 0 0 0 0 1 0 0 (-1) (-1) (-1) (-1) 0 0 0 1, by decide, by decide⟩
  | 3 => ⟨mat4 0 1 1 0 0 1 0 0 1 (-1) 0 0 0 0 0 1,
          mat4 0 1 1 0 0 1 0 0 1 (-1) 0 0 0 0 0 1, by decide, by decide⟩
  | _ => ⟨mat4 0 1 1 1 0 0 0 1 0 (-1) 0 (-1) 1 0 0 0,
          mat4 0 0 0 1 0 (-1) (-1) 0 1 0 1 0 0 1 0 0, by decide, by decide⟩

private def perm12 (g : Fin 5) (k : Fin 12) : Fin 12 :=
  match g.val, k.val with
  | 0, 0 => ⟨0, by decide⟩ | 0, 1 => ⟨1, by decide⟩ | 0, 2 => ⟨4, by decide⟩ | 0, 3 => ⟨5, by decide⟩
  | 0, 4 => ⟨2, by decide⟩ | 0, 5 => ⟨3, by decide⟩ | 0, 6 => ⟨9, by decide⟩ | 0, 7 => ⟨10, by decide⟩
  | 0, 8 => ⟨8, by decide⟩ | 0, 9 => ⟨6, by decide⟩ | 0, 10 => ⟨7, by decide⟩ | 0, _ => ⟨11, by decide⟩
  | 1, 0 => ⟨0, by decide⟩ | 1, 1 => ⟨1, by decide⟩ | 1, 2 => ⟨6, by decide⟩ | 1, 3 => ⟨7, by decide⟩
  | 1, 4 => ⟨9, by decide⟩ | 1, 5 => ⟨10, by decide⟩ | 1, 6 => ⟨2, by decide⟩ | 1, 7 => ⟨3, by decide⟩
  | 1, 8 => ⟨8, by decide⟩ | 1, 9 => ⟨4, by decide⟩ | 1, 10 => ⟨5, by decide⟩ | 1, _ => ⟨11, by decide⟩
  | 2, 0 => ⟨4, by decide⟩ | 2, 1 => ⟨6, by decide⟩ | 2, 2 => ⟨2, by decide⟩ | 2, 3 => ⟨8, by decide⟩
  | 2, 4 => ⟨0, by decide⟩ | 2, 5 => ⟨5, by decide⟩ | 2, 6 => ⟨1, by decide⟩ | 2, 7 => ⟨7, by decide⟩
  | 2, 8 => ⟨3, by decide⟩ | 2, 9 => ⟨9, by decide⟩ | 2, 10 => ⟨11, by decide⟩ | 2, _ => ⟨10, by decide⟩
  | 3, 0 => ⟨2, by decide⟩ | 3, 1 => ⟨9, by decide⟩ | 3, 2 => ⟨0, by decide⟩ | 3, 3 => ⟨3, by decide⟩
  | 3, 4 => ⟨4, by decide⟩ | 3, 5 => ⟨8, by decide⟩ | 3, 6 => ⟨6, by decide⟩ | 3, 7 => ⟨11, by decide⟩
  | 3, 8 => ⟨5, by decide⟩ | 3, 9 => ⟨1, by decide⟩ | 3, 10 => ⟨10, by decide⟩ | 3, _ => ⟨7, by decide⟩
  | _, 0 => ⟨3, by decide⟩ | _, 1 => ⟨4, by decide⟩ | _, 2 => ⟨0, by decide⟩ | _, 3 => ⟨9, by decide⟩
  | _, 4 => ⟨5, by decide⟩ | _, 5 => ⟨11, by decide⟩ | _, 6 => ⟨2, by decide⟩ | _, 7 => ⟨1, by decide⟩
  | _, 8 => ⟨6, by decide⟩ | _, 9 => ⟨8, by decide⟩ | _, 10 => ⟨7, by decide⟩ | _, _ => ⟨10, by decide⟩

private lemma stabGen_central (g : Fin 5) :
    gl4Act (stabGen g) centralForm = centralForm := by
  fin_cases g <;> (apply quadForm4_ext <;> decide)

private lemma rank1_eq_of_vec_eq_or_neg {R : Type 0} [CommRing R] {u v : Fin 4 → R}
    (h : (∀ i, u i = v i) ∨ (∀ i, u i = -v i)) :
    QuadForm4.rank1 u = QuadForm4.rank1 v := by
  rcases h with h | h
  · apply entry_ext; intro i j; rw [entry_rank1, entry_rank1, h i, h j]
  · apply entry_ext; intro i j; rw [entry_rank1, entry_rank1, h i, h j]; ring

private lemma stabGen_rays (g : Fin 5) (k : Fin 12) :
    gl4Act (stabGen g) (secondPerfectRays k) = secondPerfectRays (perm12 g k) := by
  simp only [secondPerfectRays]
  rw [gl4Act_rank1]
  apply rank1_eq_of_vec_eq_or_neg
  revert g k
  decide

private def triadOf (k : Fin 12) : Fin 3 × Fin 4 :=
  match k.val with
  | 0 => (0, 0) | 1 => (0, 1) | 8 => (0, 2) | 11 => (0, 3)
  | 3 => (1, 0) | 4 => (1, 1) | 6 => (1, 2) | 10 => (1, 3)
  | 2 => (2, 0) | 5 => (2, 1) | 7 => (2, 2) | _ => (2, 3)

private def actTriple (g : Fin 5) (t : Fin 4 × Fin 4 × Fin 4) : Fin 4 × Fin 4 × Fin 4 :=
  let s1 := triadOf (perm12 g (triad1 t.1))
  let s2 := triadOf (perm12 g (triad2 t.2.1))
  let s3 := triadOf (perm12 g (triad3 t.2.2))
  let pick (tr : Fin 3) : Fin 4 :=
    if s1.1 = tr then s1.2 else if s2.1 = tr then s2.2 else s3.2
  (pick 0, pick 1, pick 2)

private def subdivIdx (a b c : Fin 4) (k : Fin 9) : Fin 12 :=
  match k.val with
  | 0 => triad1 (skip4 a 0) | 1 => triad1 (skip4 a 1) | 2 => triad1 (skip4 a 2)
  | 3 => triad2 (skip4 b 0) | 4 => triad2 (skip4 b 1) | 5 => triad2 (skip4 b 2)
  | 6 => triad3 (skip4 c 0) | 7 => triad3 (skip4 c 1) | _ => triad3 (skip4 c 2)

private lemma subdivConeRays_succ (a b c : Fin 4) (k : Fin 9) :
    subdivConeRays a b c k.succ = secondPerfectRays (subdivIdx a b c k) := by
  fin_cases k <;> rfl

private def perm12Inv (g : Fin 5) (k : Fin 12) : Fin 12 :=
  if g.val < 4 then perm12 g k
  else match k.val with
  | 0 => ⟨2, by decide⟩ | 1 => ⟨7, by decide⟩ | 2 => ⟨6, by decide⟩ | 3 => ⟨0, by decide⟩
  | 4 => ⟨1, by decide⟩ | 5 => ⟨4, by decide⟩ | 6 => ⟨8, by decide⟩ | 7 => ⟨10, by decide⟩
  | 8 => ⟨9, by decide⟩ | 9 => ⟨3, by decide⟩ | 10 => ⟨11, by decide⟩ | _ => ⟨5, by decide⟩

private lemma perm12_inv_left (g : Fin 5) (k : Fin 12) : perm12Inv g (perm12 g k) = k := by
  revert g k; decide

private lemma perm12_inv_right (g : Fin 5) (k : Fin 12) : perm12 g (perm12Inv g k) = k := by
  revert g k; decide

private def unskip4 (a j : Fin 4) : Fin 3 :=
  if h : j.val < a.val then ⟨j.val, by omega⟩ else ⟨j.val - 1, by omega⟩

private lemma skip4_unskip4 (a j : Fin 4) (hne : j ≠ a) : skip4 a (unskip4 a j) = j := by
  revert a j hne; decide

private lemma unskip4_skip4 (a : Fin 4) (k : Fin 3) : unskip4 a (skip4 a k) = k := by
  revert a k; decide

private lemma skip4_ne (a : Fin 4) (k : Fin 3) : skip4 a k ≠ a := by
  revert a k; decide

private def idxOf9 (a b c : Fin 4) (x : Fin 12) : Fin 9 :=
  let s := triadOf x
  match s.1.val with
  | 0 => ⟨(unskip4 a s.2).val, by omega⟩
  | 1 => ⟨3 + (unskip4 b s.2).val, by omega⟩
  | _ => ⟨6 + (unskip4 c s.2).val, by omega⟩

private lemma triad1_inj {i j : Fin 4} (h : triad1 i = triad1 j) : i = j := by
  revert i j h; decide

private lemma triad2_inj {i j : Fin 4} (h : triad2 i = triad2 j) : i = j := by
  revert i j h; decide

private lemma triad3_inj {i j : Fin 4} (h : triad3 i = triad3 j) : i = j := by
  revert i j h; decide

private lemma triad1_ne_triad2 (i j : Fin 4) : triad1 i ≠ triad2 j := by revert i j; decide
private lemma triad1_ne_triad3 (i j : Fin 4) : triad1 i ≠ triad3 j := by revert i j; decide
private lemma triad2_ne_triad3 (i j : Fin 4) : triad2 i ≠ triad3 j := by revert i j; decide

private lemma triadOf_triad1 (i : Fin 4) : triadOf (triad1 i) = (0, i) := by revert i; decide
private lemma triadOf_triad2 (i : Fin 4) : triadOf (triad2 i) = (1, i) := by revert i; decide
private lemma triadOf_triad3 (i : Fin 4) : triadOf (triad3 i) = (2, i) := by revert i; decide

private lemma subdivIdx_ne_drops (a b c : Fin 4) (k : Fin 9) :
    subdivIdx a b c k ≠ triad1 a ∧ subdivIdx a b c k ≠ triad2 b ∧ subdivIdx a b c k ≠ triad3 c := by
  fin_cases k
  · exact ⟨fun h => skip4_ne a 0 (triad1_inj h), triad1_ne_triad2 _ _, triad1_ne_triad3 _ _⟩
  · exact ⟨fun h => skip4_ne a 1 (triad1_inj h), triad1_ne_triad2 _ _, triad1_ne_triad3 _ _⟩
  · exact ⟨fun h => skip4_ne a 2 (triad1_inj h), triad1_ne_triad2 _ _, triad1_ne_triad3 _ _⟩
  · exact ⟨(triad1_ne_triad2 _ _).symm, fun h => skip4_ne b 0 (triad2_inj h), triad2_ne_triad3 _ _⟩
  · exact ⟨(triad1_ne_triad2 _ _).symm, fun h => skip4_ne b 1 (triad2_inj h), triad2_ne_triad3 _ _⟩
  · exact ⟨(triad1_ne_triad2 _ _).symm, fun h => skip4_ne b 2 (triad2_inj h), triad2_ne_triad3 _ _⟩
  · exact ⟨(triad1_ne_triad3 _ _).symm, (triad2_ne_triad3 _ _).symm, fun h => skip4_ne c 0 (triad3_inj h)⟩
  · exact ⟨(triad1_ne_triad3 _ _).symm, (triad2_ne_triad3 _ _).symm, fun h => skip4_ne c 1 (triad3_inj h)⟩
  · exact ⟨(triad1_ne_triad3 _ _).symm, (triad2_ne_triad3 _ _).symm, fun h => skip4_ne c 2 (triad3_inj h)⟩

private lemma idxOf9_subdivIdx (a b c : Fin 4) (k : Fin 9) :
    idxOf9 a b c (subdivIdx a b c k) = k := by
  have h0 : ∀ x : Fin 3, (⟨x.val, by omega⟩ : Fin 9) = ⟨x.val, by omega⟩ := fun _ => rfl
  fin_cases k <;>
    simp only [subdivIdx, idxOf9, triadOf_triad1, triadOf_triad2, triadOf_triad3, unskip4_skip4] <;>
    rfl

private lemma subdivIdx_fin3_0 (a b c : Fin 4) (u : Fin 3) :
    subdivIdx a b c ⟨u.val, by omega⟩ = triad1 (skip4 a u) := by
  fin_cases u <;> rfl

private lemma subdivIdx_fin3_1 (a b c : Fin 4) (u : Fin 3) :
    subdivIdx a b c ⟨3 + u.val, by omega⟩ = triad2 (skip4 b u) := by
  fin_cases u <;> rfl

private lemma subdivIdx_fin3_2 (a b c : Fin 4) (u : Fin 3) :
    subdivIdx a b c ⟨6 + u.val, by omega⟩ = triad3 (skip4 c u) := by
  fin_cases u <;> rfl

private lemma subdivIdx_idxOf9 (a b c : Fin 4) (x : Fin 12)
    (h1 : x ≠ triad1 a) (h2 : x ≠ triad2 b) (h3 : x ≠ triad3 c) :
    subdivIdx a b c (idxOf9 a b c x) = x := by
  have hdecomp : ∀ x : Fin 12,
      (x = triad1 (triadOf x).2 ∧ (triadOf x).1 = 0) ∨
      (x = triad2 (triadOf x).2 ∧ (triadOf x).1 = 1) ∨
      (x = triad3 (triadOf x).2 ∧ (triadOf x).1 = 2) := by
    decide
  rcases hdecomp x with ⟨hx, htr⟩ | ⟨hx, htr⟩ | ⟨hx, htr⟩
  · have hne : (triadOf x).2 ≠ a := fun h => h1 (by rw [hx, h])
    have hu := skip4_unskip4 a (triadOf x).2 hne
    have hidx : idxOf9 a b c x = ⟨(unskip4 a (triadOf x).2).val, by omega⟩ := by
      simp only [idxOf9, htr]; rfl
    rw [hidx, subdivIdx_fin3_0, hu, ← hx]
  · have hne : (triadOf x).2 ≠ b := fun h => h2 (by rw [hx, h])
    have hu := skip4_unskip4 b (triadOf x).2 hne
    have hidx : idxOf9 a b c x = ⟨3 + (unskip4 b (triadOf x).2).val, by omega⟩ := by
      simp only [idxOf9, htr]; rfl
    rw [hidx, subdivIdx_fin3_1, hu, ← hx]
  · have hne : (triadOf x).2 ≠ c := fun h => h3 (by rw [hx, h])
    have hu := skip4_unskip4 c (triadOf x).2 hne
    have hidx : idxOf9 a b c x = ⟨6 + (unskip4 c (triadOf x).2).val, by omega⟩ := by
      simp only [idxOf9, htr]
    rw [hidx, subdivIdx_fin3_2, hu, ← hx]

private def triadPerm (g : Fin 5) (tr : Fin 3) : Fin 3 :=
  match g.val, tr.val with
  | 0, 0 => 0 | 0, 1 => 2 | 0, _ => 1
  | 1, 0 => 0 | 1, 1 => 2 | 1, _ => 1
  | 2, 0 => 1 | 2, 1 => 0 | 2, _ => 2
  | 3, 0 => 2 | 3, 1 => 1 | 3, _ => 0
  | _, 0 => 1 | _, 1 => 2 | _, _ => 0

private lemma triadOf_perm12_fst (g : Fin 5) (x : Fin 12) :
    (triadOf (perm12 g x)).1 = triadPerm g (triadOf x).1 := by
  revert g x; decide

private lemma triad_recon (x : Fin 12) :
    ((triadOf x).1 = 0 → triad1 (triadOf x).2 = x) ∧
    ((triadOf x).1 = 1 → triad2 (triadOf x).2 = x) ∧
    ((triadOf x).1 = 2 → triad3 (triadOf x).2 = x) := by
  revert x; decide

private def allFin4 (p : Fin 4 → Bool) : Bool := p 0 && p 1 && p 2 && p 3
private def allFin5 (p : Fin 5 → Bool) : Bool := p 0 && p 1 && p 2 && p 3 && p 4

private lemma allFin4_spec (p : Fin 4 → Bool) (h : allFin4 p = true) (k : Fin 4) : p k = true := by
  simp only [allFin4, Bool.and_eq_true] at h
  rcases k with ⟨k, hk⟩
  match k, hk with
  | 0, _ => exact h.1.1.1
  | 1, _ => exact h.1.1.2
  | 2, _ => exact h.1.2
  | 3, _ => exact h.2

private lemma allFin5_spec (p : Fin 5 → Bool) (h : allFin5 p = true) (k : Fin 5) : p k = true := by
  simp only [allFin5, Bool.and_eq_true] at h
  rcases k with ⟨k, hk⟩
  match k, hk with
  | 0, _ => exact h.1.1.1.1
  | 1, _ => exact h.1.1.1.2
  | 2, _ => exact h.1.1.2
  | 3, _ => exact h.1.2
  | 4, _ => exact h.2

private def checkMapsDrops (g : Fin 5) (a b c : Fin 4) : Bool :=
  let t := actTriple g (a, b, c)
  ((perm12Inv g (triad1 t.1) == triad1 a) || (perm12Inv g (triad1 t.1) == triad2 b) || (perm12Inv g (triad1 t.1) == triad3 c)) &&
  ((perm12Inv g (triad2 t.2.1) == triad1 a) || (perm12Inv g (triad2 t.2.1) == triad2 b) || (perm12Inv g (triad2 t.2.1) == triad3 c)) &&
  ((perm12Inv g (triad3 t.2.2) == triad1 a) || (perm12Inv g (triad3 t.2.2) == triad2 b) || (perm12Inv g (triad3 t.2.2) == triad3 c)) &&
  ((perm12 g (triad1 a) == triad1 t.1) || (perm12 g (triad1 a) == triad2 t.2.1) || (perm12 g (triad1 a) == triad3 t.2.2)) &&
  ((perm12 g (triad2 b) == triad1 t.1) || (perm12 g (triad2 b) == triad2 t.2.1) || (perm12 g (triad2 b) == triad3 t.2.2)) &&
  ((perm12 g (triad3 c) == triad1 t.1) || (perm12 g (triad3 c) == triad2 t.2.1) || (perm12 g (triad3 c) == triad3 t.2.2))

private lemma checkMapsDrops_true :
    allFin5 (fun g => allFin4 (fun a => allFin4 (fun b => allFin4 (fun c => checkMapsDrops g a b c)))) = true :=
  rfl

private lemma perm12_maps_drops (g : Fin 5) (a b c : Fin 4) :
    let t := actTriple g (a, b, c)
    (perm12Inv g (triad1 t.1) = triad1 a ∨ perm12Inv g (triad1 t.1) = triad2 b ∨ perm12Inv g (triad1 t.1) = triad3 c) ∧
    (perm12Inv g (triad2 t.2.1) = triad1 a ∨ perm12Inv g (triad2 t.2.1) = triad2 b ∨ perm12Inv g (triad2 t.2.1) = triad3 c) ∧
    (perm12Inv g (triad3 t.2.2) = triad1 a ∨ perm12Inv g (triad3 t.2.2) = triad2 b ∨ perm12Inv g (triad3 t.2.2) = triad3 c) ∧
    (perm12 g (triad1 a) = triad1 t.1 ∨ perm12 g (triad1 a) = triad2 t.2.1 ∨ perm12 g (triad1 a) = triad3 t.2.2) ∧
    (perm12 g (triad2 b) = triad1 t.1 ∨ perm12 g (triad2 b) = triad2 t.2.1 ∨ perm12 g (triad2 b) = triad3 t.2.2) ∧
    (perm12 g (triad3 c) = triad1 t.1 ∨ perm12 g (triad3 c) = triad2 t.2.1 ∨ perm12 g (triad3 c) = triad3 t.2.2) := by
  have h := allFin4_spec _ (allFin4_spec _ (allFin4_spec _ (allFin5_spec _ checkMapsDrops_true g) a) b) c
  simp only [checkMapsDrops, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1.1.1.elim (fun x => x.elim Or.inl (Or.inr ∘ Or.inl)) (Or.inr ∘ Or.inr),
         h.1.1.1.1.2.elim (fun x => x.elim Or.inl (Or.inr ∘ Or.inl)) (Or.inr ∘ Or.inr),
         h.1.1.1.2.elim (fun x => x.elim Or.inl (Or.inr ∘ Or.inl)) (Or.inr ∘ Or.inr),
         h.1.1.2.elim (fun x => x.elim Or.inl (Or.inr ∘ Or.inl)) (Or.inr ∘ Or.inr),
         h.1.2.elim (fun x => x.elim Or.inl (Or.inr ∘ Or.inl)) (Or.inr ∘ Or.inr),
         h.2.elim (fun x => x.elim Or.inl (Or.inr ∘ Or.inl)) (Or.inr ∘ Or.inr)⟩

private lemma stabGen_subdiv_bij (g : Fin 5) (a b c : Fin 4) :
    let t := actTriple g (a, b, c)
    ∃ (p q : Fin 10 → Fin 10),
      (∀ i, q (p i) = i) ∧ (∀ j, p (q j) = j) ∧
      (∀ i, gl4Act (stabGen g) (subdivConeRays a b c i) = subdivConeRays t.1 t.2.1 t.2.2 (p i)) := by
  let t := actTriple g (a, b, c)
  let p9 (k : Fin 9) : Fin 9 := idxOf9 t.1 t.2.1 t.2.2 (perm12 g (subdivIdx a b c k))
  let q9 (k : Fin 9) : Fin 9 := idxOf9 a b c (perm12Inv g (subdivIdx t.1 t.2.1 t.2.2 k))
  have hdrops := perm12_maps_drops g a b c
  have hp_mem : ∀ k : Fin 9,
      perm12 g (subdivIdx a b c k) ≠ triad1 t.1 ∧
      perm12 g (subdivIdx a b c k) ≠ triad2 t.2.1 ∧
      perm12 g (subdivIdx a b c k) ≠ triad3 t.2.2 := by
    intro k
    have hk := subdivIdx_ne_drops a b c k
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have hi := congrArg (perm12Inv g) h
      rw [perm12_inv_left] at hi
      rcases hdrops.1 with h' | h' | h' <;> rw [h'] at hi
      · exact hk.1 hi
      · exact hk.2.1 hi
      · exact hk.2.2 hi
    · intro h
      have hi := congrArg (perm12Inv g) h
      rw [perm12_inv_left] at hi
      rcases hdrops.2.1 with h' | h' | h' <;> rw [h'] at hi
      · exact hk.1 hi
      · exact hk.2.1 hi
      · exact hk.2.2 hi
    · intro h
      have hi := congrArg (perm12Inv g) h
      rw [perm12_inv_left] at hi
      rcases hdrops.2.2.1 with h' | h' | h' <;> rw [h'] at hi
      · exact hk.1 hi
      · exact hk.2.1 hi
      · exact hk.2.2 hi
  have hq_mem : ∀ k : Fin 9,
      perm12Inv g (subdivIdx t.1 t.2.1 t.2.2 k) ≠ triad1 a ∧
      perm12Inv g (subdivIdx t.1 t.2.1 t.2.2 k) ≠ triad2 b ∧
      perm12Inv g (subdivIdx t.1 t.2.1 t.2.2 k) ≠ triad3 c := by
    intro k
    have hk := subdivIdx_ne_drops t.1 t.2.1 t.2.2 k
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have hi := congrArg (perm12 g) h
      rw [perm12_inv_right] at hi
      rcases hdrops.2.2.2.1 with h' | h' | h' <;> rw [h'] at hi
      · exact hk.1 hi
      · exact hk.2.1 hi
      · exact hk.2.2 hi
    · intro h
      have hi := congrArg (perm12 g) h
      rw [perm12_inv_right] at hi
      rcases hdrops.2.2.2.2.1 with h' | h' | h' <;> rw [h'] at hi
      · exact hk.1 hi
      · exact hk.2.1 hi
      · exact hk.2.2 hi
    · intro h
      have hi := congrArg (perm12 g) h
      rw [perm12_inv_right] at hi
      rcases hdrops.2.2.2.2.2 with h' | h' | h' <;> rw [h'] at hi
      · exact hk.1 hi
      · exact hk.2.1 hi
      · exact hk.2.2 hi
  have h3 : ∀ k : Fin 9, subdivIdx t.1 t.2.1 t.2.2 (p9 k) = perm12 g (subdivIdx a b c k) := by
    intro k
    have hm := hp_mem k
    exact subdivIdx_idxOf9 t.1 t.2.1 t.2.2 _ hm.1 hm.2.1 hm.2.2
  have h1 : ∀ k : Fin 9, q9 (p9 k) = k := by
    intro k
    dsimp only [q9]
    rw [h3 k, perm12_inv_left, idxOf9_subdivIdx]
  have h2 : ∀ k : Fin 9, p9 (q9 k) = k := by
    intro k
    dsimp only [p9, q9]
    have hm := hq_mem k
    rw [subdivIdx_idxOf9 a b c _ hm.1 hm.2.1 hm.2.2, perm12_inv_right, idxOf9_subdivIdx]
  let p : Fin 10 → Fin 10 := fun i =>
    if h : i.val = 0 then 0 else (p9 ⟨i.val - 1, by omega⟩).succ
  let q : Fin 10 → Fin 10 := fun j =>
    if h : j.val = 0 then 0 else (q9 ⟨j.val - 1, by omega⟩).succ
  refine ⟨p, q, ?_, ?_, ?_⟩
  · intro i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
    · rfl
    · have hp : p k.succ = (p9 k).succ := by
        simp only [p, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
          Nat.add_sub_cancel, Fin.eta]
      have hq : q (p9 k).succ = (q9 (p9 k)).succ := by
        simp only [q, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
          Nat.add_sub_cancel, Fin.eta]
      rw [hp, hq, h1 k]
  · intro j
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
    · rfl
    · have hq : q k.succ = (q9 k).succ := by
        simp only [q, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
          Nat.add_sub_cancel, Fin.eta]
      have hp : p (q9 k).succ = (p9 (q9 k)).succ := by
        simp only [p, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
          Nat.add_sub_cancel, Fin.eta]
      rw [hq, hp, h2 k]
  · intro i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
    · exact stabGen_central g
    · have hp : p k.succ = (p9 k).succ := by
        simp only [p, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
          Nat.add_sub_cancel, Fin.eta]
      rw [hp, subdivConeRays_succ, subdivConeRays_succ, stabGen_rays, h3 k]

private lemma sumFin_reindex_10 {R : Type 0} [CommRing R] (f : Fin 10 → QuadForm4 R)
    (p q : Fin 10 → Fin 10) (hqp : ∀ i, q (p i) = i) (hpq : ∀ j, p (q j) = j) :
    sumFin (fun i => f (p i)) = sumFin f := by
  have h10 : ∀ (g : Fin 10 → R),
      g (p 0) + g (p 1) + g (p 2) + g (p 3) + g (p 4) +
      g (p 5) + g (p 6) + g (p 7) + g (p 8) + g (p 9) =
      g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 + g 9 := by
    intro g
    -- Build via indicator decomposition: g (p i) = sum_j (if p i = j then g j else 0)
    have hind : ∀ i : Fin 10, g (p i) =
        (if p i = 0 then g 0 else 0) + (if p i = 1 then g 1 else 0) +
        (if p i = 2 then g 2 else 0) + (if p i = 3 then g 3 else 0) +
        (if p i = 4 then g 4 else 0) + (if p i = 5 then g 5 else 0) +
        (if p i = 6 then g 6 else 0) + (if p i = 7 then g 7 else 0) +
        (if p i = 8 then g 8 else 0) + (if p i = 9 then g 9 else 0) := by
      intro i
      generalize hp : p i = k
      fin_cases k <;> simp
    have hcol : ∀ j : Fin 10,
        (if p 0 = j then g j else 0) + (if p 1 = j then g j else 0) +
        (if p 2 = j then g j else 0) + (if p 3 = j then g j else 0) +
        (if p 4 = j then g j else 0) + (if p 5 = j then g j else 0) +
        (if p 6 = j then g j else 0) + (if p 7 = j then g j else 0) +
        (if p 8 = j then g j else 0) + (if p 9 = j then g j else 0) = g j := by
      intro j
      have hiff : ∀ i : Fin 10, p i = j ↔ i = q j := fun i =>
        ⟨fun h => by rw [← h, hqp i], fun h => by rw [h, hpq j]⟩
      simp only [hiff]
      generalize hqj : q j = k
      fin_cases k <;> simp
    rw [hind 0, hind 1, hind 2, hind 3, hind 4, hind 5, hind 6, hind 7, hind 8, hind 9]
    calc _ =
        ((if p 0 = 0 then g 0 else 0) + (if p 1 = 0 then g 0 else 0) + (if p 2 = 0 then g 0 else 0) +
         (if p 3 = 0 then g 0 else 0) + (if p 4 = 0 then g 0 else 0) + (if p 5 = 0 then g 0 else 0) +
         (if p 6 = 0 then g 0 else 0) + (if p 7 = 0 then g 0 else 0) + (if p 8 = 0 then g 0 else 0) +
         (if p 9 = 0 then g 0 else 0)) +
        ((if p 0 = 1 then g 1 else 0) + (if p 1 = 1 then g 1 else 0) + (if p 2 = 1 then g 1 else 0) +
         (if p 3 = 1 then g 1 else 0) + (if p 4 = 1 then g 1 else 0) + (if p 5 = 1 then g 1 else 0) +
         (if p 6 = 1 then g 1 else 0) + (if p 7 = 1 then g 1 else 0) + (if p 8 = 1 then g 1 else 0) +
         (if p 9 = 1 then g 1 else 0)) +
        ((if p 0 = 2 then g 2 else 0) + (if p 1 = 2 then g 2 else 0) + (if p 2 = 2 then g 2 else 0) +
         (if p 3 = 2 then g 2 else 0) + (if p 4 = 2 then g 2 else 0) + (if p 5 = 2 then g 2 else 0) +
         (if p 6 = 2 then g 2 else 0) + (if p 7 = 2 then g 2 else 0) + (if p 8 = 2 then g 2 else 0) +
         (if p 9 = 2 then g 2 else 0)) +
        ((if p 0 = 3 then g 3 else 0) + (if p 1 = 3 then g 3 else 0) + (if p 2 = 3 then g 3 else 0) +
         (if p 3 = 3 then g 3 else 0) + (if p 4 = 3 then g 3 else 0) + (if p 5 = 3 then g 3 else 0) +
         (if p 6 = 3 then g 3 else 0) + (if p 7 = 3 then g 3 else 0) + (if p 8 = 3 then g 3 else 0) +
         (if p 9 = 3 then g 3 else 0)) +
        ((if p 0 = 4 then g 4 else 0) + (if p 1 = 4 then g 4 else 0) + (if p 2 = 4 then g 4 else 0) +
         (if p 3 = 4 then g 4 else 0) + (if p 4 = 4 then g 4 else 0) + (if p 5 = 4 then g 4 else 0) +
         (if p 6 = 4 then g 4 else 0) + (if p 7 = 4 then g 4 else 0) + (if p 8 = 4 then g 4 else 0) +
         (if p 9 = 4 then g 4 else 0)) +
        ((if p 0 = 5 then g 5 else 0) + (if p 1 = 5 then g 5 else 0) + (if p 2 = 5 then g 5 else 0) +
         (if p 3 = 5 then g 5 else 0) + (if p 4 = 5 then g 5 else 0) + (if p 5 = 5 then g 5 else 0) +
         (if p 6 = 5 then g 5 else 0) + (if p 7 = 5 then g 5 else 0) + (if p 8 = 5 then g 5 else 0) +
         (if p 9 = 5 then g 5 else 0)) +
        ((if p 0 = 6 then g 6 else 0) + (if p 1 = 6 then g 6 else 0) + (if p 2 = 6 then g 6 else 0) +
         (if p 3 = 6 then g 6 else 0) + (if p 4 = 6 then g 6 else 0) + (if p 5 = 6 then g 6 else 0) +
         (if p 6 = 6 then g 6 else 0) + (if p 7 = 6 then g 6 else 0) + (if p 8 = 6 then g 6 else 0) +
         (if p 9 = 6 then g 6 else 0)) +
        ((if p 0 = 7 then g 7 else 0) + (if p 1 = 7 then g 7 else 0) + (if p 2 = 7 then g 7 else 0) +
         (if p 3 = 7 then g 7 else 0) + (if p 4 = 7 then g 7 else 0) + (if p 5 = 7 then g 7 else 0) +
         (if p 6 = 7 then g 7 else 0) + (if p 7 = 7 then g 7 else 0) + (if p 8 = 7 then g 7 else 0) +
         (if p 9 = 7 then g 7 else 0)) +
        ((if p 0 = 8 then g 8 else 0) + (if p 1 = 8 then g 8 else 0) + (if p 2 = 8 then g 8 else 0) +
         (if p 3 = 8 then g 8 else 0) + (if p 4 = 8 then g 8 else 0) + (if p 5 = 8 then g 8 else 0) +
         (if p 6 = 8 then g 8 else 0) + (if p 7 = 8 then g 8 else 0) + (if p 8 = 8 then g 8 else 0) +
         (if p 9 = 8 then g 8 else 0)) +
        ((if p 0 = 9 then g 9 else 0) + (if p 1 = 9 then g 9 else 0) + (if p 2 = 9 then g 9 else 0) +
         (if p 3 = 9 then g 9 else 0) + (if p 4 = 9 then g 9 else 0) + (if p 5 = 9 then g 9 else 0) +
         (if p 6 = 9 then g 9 else 0) + (if p 7 = 9 then g 9 else 0) + (if p 8 = 9 then g 9 else 0) +
         (if p 9 = 9 then g 9 else 0)) := by ring
      _ = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 + g 9 := by
        rw [hcol 0, hcol 1, hcol 2, hcol 3, hcol 4, hcol 5, hcol 6, hcol 7, hcol 8, hcol 9]
  rw [sumFin10_expand, sumFin10_expand]
  apply quadForm4_ext
  · dsimp only [QuadForm4.add, QuadForm4.zero]; rw [zero_add, zero_add]; exact h10 (fun i => (f i).a11)
  · dsimp only [QuadForm4.add, QuadForm4.zero]; rw [zero_add, zero_add]; exact h10 (fun i => (f i).a22)
  · dsimp only [QuadForm4.add, QuadForm4.zero]; rw [zero_add, zero_add]; exact h10 (fun i => (f i).a33)
  · dsimp only [QuadForm4.add, QuadForm4.zero]; rw [zero_add, zero_add]; exact h10 (fun i => (f i).a44)
  · dsimp only [QuadForm4.add, QuadForm4.zero]; rw [zero_add, zero_add]; exact h10 (fun i => (f i).a12)
  · dsimp only [QuadForm4.add, QuadForm4.zero]; rw [zero_add, zero_add]; exact h10 (fun i => (f i).a13)
  · dsimp only [QuadForm4.add, QuadForm4.zero]; rw [zero_add, zero_add]; exact h10 (fun i => (f i).a14)
  · dsimp only [QuadForm4.add, QuadForm4.zero]; rw [zero_add, zero_add]; exact h10 (fun i => (f i).a23)
  · dsimp only [QuadForm4.add, QuadForm4.zero]; rw [zero_add, zero_add]; exact h10 (fun i => (f i).a24)
  · dsimp only [QuadForm4.add, QuadForm4.zero]; rw [zero_add, zero_add]; exact h10 (fun i => (f i).a34)

private lemma coneEquiv_of_step {K : Type 0} [CommRing K] [LE K] (g : Fin 5) (a b c : Fin 4) :
    let t := actTriple g (a, b, c)
    ConeEquiv (fun i => (subdivConeRays a b c i).castInt (R := K))
              (fun i => (subdivConeRays t.1 t.2.1 t.2.2 i).castInt (R := K)) := by
  intro t
  rcases stabGen_subdiv_bij g a b c with ⟨p, q, hqp, hpq, hact⟩
  refine ⟨stabGen g, fun Q => ?_⟩
  constructor
  · rintro ⟨coeff, hnn, rfl⟩
    refine ⟨fun j => coeff (q j), fun j => hnn (q j), ?_⟩
    rw [gl4Act_sumFin]
    have hstep : (fun i => gl4Act (stabGen g) (QuadForm4.smul (coeff i) (subdivConeRays a b c i).castInt)) =
        (fun i => QuadForm4.smul (coeff (q (p i))) (subdivConeRays t.1 t.2.1 t.2.2 (p i)).castInt) := by
      funext i
      rw [gl4Act_smul, gl4Act_castInt, hact i, hqp i]
    rw [hstep]
    exact sumFin_reindex_10
      (fun j => QuadForm4.smul (coeff (q j)) (subdivConeRays t.1 t.2.1 t.2.2 j).castInt)
      p q hqp hpq
  · rintro ⟨coeff, hnn, hQ⟩
    refine ⟨fun i => coeff (p i), fun i => hnn (p i), ?_⟩
    have hinv := congrArg (gl4Act (gl4Inv (stabGen g))) hQ
    rw [gl4Act_inv_left, gl4Act_sumFin] at hinv
    rw [hinv]
    have hstep : (fun j => gl4Act (gl4Inv (stabGen g)) (QuadForm4.smul (coeff j) (subdivConeRays t.1 t.2.1 t.2.2 j).castInt)) =
        (fun j => QuadForm4.smul (coeff (p (q j))) (subdivConeRays a b c (q j)).castInt) := by
      funext j
      have h1 : subdivConeRays t.1 t.2.1 t.2.2 j = gl4Act (stabGen g) (subdivConeRays a b c (q j)) := by rw [hact (q j), hpq j]
      rw [gl4Act_smul, gl4Act_castInt, h1, gl4Act_inv_left, hpq j]
    rw [hstep]
    exact sumFin_reindex_10
      (fun i => QuadForm4.smul (coeff (p i)) (subdivConeRays a b c i).castInt)
      q p hpq hqp

private lemma unimodular_of_step (g : Fin 5) (a b c : Fin 4) :
    let t := actTriple g (a, b, c)
    IsUnimodularBasis (subdivConeRays t.1 t.2.1 t.2.2) →
    IsUnimodularBasis (subdivConeRays a b c) := by
  intro t ht M
  rcases stabGen_subdiv_bij g a b c with ⟨p, q, hqp, hpq, hact⟩
  rcases ht (gl4Act (stabGen g) M) with ⟨d, hd, huniq⟩
  refine ⟨fun i => d (p i), ?_, ?_⟩
  · have hinv := congrArg (gl4Act (gl4Inv (stabGen g))) hd
    rw [gl4Act_inv_left, gl4Act_sumFin] at hinv
    rw [hinv]
    have hstep : (fun j => gl4Act (gl4Inv (stabGen g)) (QuadForm4.smul (d j) (subdivConeRays t.1 t.2.1 t.2.2 j))) =
        (fun j => QuadForm4.smul (d (p (q j))) (subdivConeRays a b c (q j))) := by
      funext j
      have h1 : subdivConeRays t.1 t.2.1 t.2.2 j = gl4Act (stabGen g) (subdivConeRays a b c (q j)) := by rw [hact (q j), hpq j]
      rw [gl4Act_smul, h1, gl4Act_inv_left, hpq j]
    rw [hstep]
    exact sumFin_reindex_10
      (fun i => QuadForm4.smul (d (p i)) (subdivConeRays a b c i))
      q p hpq hqp
  · intro c' hc'
    have hactM := congrArg (gl4Act (stabGen g)) hc'
    rw [gl4Act_sumFin] at hactM
    have hstep : (fun i => gl4Act (stabGen g) (QuadForm4.smul (c' i) (subdivConeRays a b c i))) =
        (fun i => QuadForm4.smul (c' (q (p i))) (subdivConeRays t.1 t.2.1 t.2.2 (p i))) := by
      funext i
      rw [gl4Act_smul, hact i, hqp i]
    rw [hstep, sumFin_reindex_10
      (fun j => QuadForm4.smul (c' (q j)) (subdivConeRays t.1 t.2.1 t.2.2 j)) p q hqp hpq] at hactM
    have heq := huniq (fun j => c' (q j)) hactM
    funext i
    have hi := congrFun heq (p i)
    simpa only [hqp i] using hi

private def applyWord : List (Fin 5) → Fin 4 × Fin 4 × Fin 4 → Fin 4 × Fin 4 × Fin 4
  | [], t => t
  | g :: ws, t => applyWord ws (actTriple g t)

private lemma coneEquiv_of_word {K : Type 0} [CommRing K] [LE K] :
    ∀ (w : List (Fin 5)) (t : Fin 4 × Fin 4 × Fin 4),
      let r := applyWord w t
      ConeEquiv (fun i => (subdivConeRays t.1 t.2.1 t.2.2 i).castInt (R := K))
                (fun i => (subdivConeRays r.1 r.2.1 r.2.2 i).castInt (R := K))
  | [], _ => coneEquiv_refl _
  | g :: ws, t => coneEquiv_trans (coneEquiv_of_step g t.1 t.2.1 t.2.2) (coneEquiv_of_word ws (actTriple g t))

private lemma unimodular_of_word (w : List (Fin 5)) :
    ∀ (t : Fin 4 × Fin 4 × Fin 4),
      let r := applyWord w t
      IsUnimodularBasis (subdivConeRays r.1 r.2.1 r.2.2) →
      IsUnimodularBasis (subdivConeRays t.1 t.2.1 t.2.2) := by
  induction w with
  | nil => exact fun _ h => h
  | cons g ws ih => exact fun t h => unimodular_of_step g t.1 t.2.1 t.2.2 (ih (actTriple g t) h)

private def wordToRep (a b c : Fin 4) : List (Fin 5) :=
  match a.val, b.val, c.val with
  | 0, 0, 0 => []
  | 0, 0, 1 => []
  | 0, 0, 2 => [3, 4, 1, 0]
  | 0, 0, 3 => [4, 4, 1, 2]
  | 0, 1, 0 => [4]
  | 0, 1, 1 => [0]
  | 0, 1, 2 => [4, 4, 2, 1, 0]
  | 0, 1, 3 => [0, 4]
  | 0, 2, 0 => [4]
  | 0, 2, 1 => [3, 4, 4]
  | 0, 2, 2 => [1]
  | 0, 2, 3 => [4, 3]
  | 0, 3, 0 => [1, 3, 4, 4]
  | 0, 3, 1 => [3, 4, 1]
  | 0, 3, 2 => [1]
  | 0, 3, 3 => [1, 0]
  | 1, 0, 0 => [4, 0, 4]
  | 1, 0, 1 => [4, 2, 1, 0]
  | 1, 0, 2 => [4, 4, 2]
  | 1, 0, 3 => [1, 2, 1]
  | 1, 1, 0 => [4, 0]
  | 1, 1, 1 => [0, 4, 0, 4]
  | 1, 1, 2 => [2, 1]
  | 1, 1, 3 => [4, 2]
  | 1, 2, 0 => [4, 4]
  | 1, 2, 1 => [3, 1, 2]
  | 1, 2, 2 => [4, 4, 0]
  | 1, 2, 3 => [4, 2]
  | 1, 3, 0 => [3, 1, 0]
  | 1, 3, 1 => [4, 2, 1]
  | 1, 3, 2 => [4, 2, 1]
  | 1, 3, 3 => [0, 4, 4, 0]
  | 2, 0, 0 => [3]
  | 2, 0, 1 => [4, 4, 4, 1]
  | 2, 0, 2 => [4, 4, 2]
  | 2, 0, 3 => [4, 1, 2]
  | 2, 1, 0 => [2]
  | 2, 1, 1 => [2]
  | 2, 1, 2 => [0, 4, 1]
  | 2, 1, 3 => [0, 4, 4]
  | 2, 2, 0 => [4, 4]
  | 2, 2, 1 => [4, 3, 1]
  | 2, 2, 2 => [1, 3]
  | 2, 2, 3 => [1, 2]
  | 2, 3, 0 => [4, 1]
  | 2, 3, 1 => [0, 4, 4, 2]
  | 2, 3, 2 => [4, 4, 4, 0]
  | 2, 3, 3 => [1, 2]
  | 3, 0, 0 => [4, 1, 0]
  | 3, 0, 1 => [3, 4, 4, 2]
  | 3, 0, 2 => [4, 0, 4, 4, 0]
  | 3, 0, 3 => [1, 2, 1]
  | 3, 1, 0 => [4, 3, 4, 1]
  | 3, 1, 1 => [0, 4, 1, 0]
  | 3, 1, 2 => [2, 1]
  | 3, 1, 3 => [2, 1, 0]
  | 3, 2, 0 => [3, 1]
  | 3, 2, 1 => [1, 3, 1]
  | 3, 2, 2 => [4, 3, 1, 0]
  | 3, 2, 3 => [4, 4, 1]
  | 3, 3, 0 => [3, 1]
  | 3, 3, 1 => [3, 4, 4, 4, 0]
  | 3, 3, 2 => [4, 4, 2, 1]
  | _, _, _ => [3, 4, 2, 1]

private def det3 (v1 v2 v3 : Fin 4 → ℤ) (i j k : Fin 4) : ℤ :=
  v1 i * (v2 j * v3 k - v2 k * v3 j) -
  v1 j * (v2 i * v3 k - v2 k * v3 i) +
  v1 k * (v2 i * v3 j - v2 j * v3 i)

private def dep3Bool (v1 v2 v3 : Fin 4 → ℤ) : Bool :=
  (det3 v1 v2 v3 0 1 2 == 0) &&
  (det3 v1 v2 v3 0 1 3 == 0) &&
  (det3 v1 v2 v3 0 2 3 == 0) &&
  (det3 v1 v2 v3 1 2 3 == 0)

private def isCoplanarBool (a b c : Fin 4) : Bool :=
  dep3Bool (secondPerfectVecs (triad1 a)) (secondPerfectVecs (triad2 b)) (secondPerfectVecs (triad3 c))

private lemma det3_zero_of_dep {R : Type 0} [CommRing R] {v1 v2 v3 : Fin 4 → R}
    {u v w : R} (h0 : u * v1 0 + v * v2 0 + w * v3 0 = 0)
    (h1 : u * v1 1 + v * v2 1 + w * v3 1 = 0)
    (h2 : u * v1 2 + v * v2 2 + w * v3 2 = 0)
    (h3 : u * v1 3 + v * v2 3 + w * v3 3 = 0)
    (i j k : Fin 4) :
    let d := v1 i * (v2 j * v3 k - v2 k * v3 j) -
             v1 j * (v2 i * v3 k - v2 k * v3 i) +
             v1 k * (v2 i * v3 j - v2 j * v3 i)
    u * d = 0 ∧ v * d = 0 ∧ w * d = 0 := by
  have hi : ∀ p : Fin 4, u * v1 p + v * v2 p + w * v3 p = 0 := by
    intro p; fin_cases p <;> assumption
  have hi1 := hi i; have hj1 := hi j; have hk1 := hi k
  refine ⟨?_, ?_, ?_⟩
  · calc u * (v1 i * (v2 j * v3 k - v2 k * v3 j) -
              v1 j * (v2 i * v3 k - v2 k * v3 i) +
              v1 k * (v2 i * v3 j - v2 j * v3 i))
        = (u * v1 i + v * v2 i + w * v3 i) * (v2 j * v3 k - v2 k * v3 j) -
          (u * v1 j + v * v2 j + w * v3 j) * (v2 i * v3 k - v2 k * v3 i) +
          (u * v1 k + v * v2 k + w * v3 k) * (v2 i * v3 j - v2 j * v3 i) := by ring
      _ = 0 := by rw [hi1, hj1, hk1]; ring
  · calc v * (v1 i * (v2 j * v3 k - v2 k * v3 j) -
              v1 j * (v2 i * v3 k - v2 k * v3 i) +
              v1 k * (v2 i * v3 j - v2 j * v3 i))
        = -(u * v1 i + v * v2 i + w * v3 i) * (v1 j * v3 k - v1 k * v3 j) +
          (u * v1 j + v * v2 j + w * v3 j) * (v1 i * v3 k - v1 k * v3 i) -
          (u * v1 k + v * v2 k + w * v3 k) * (v1 i * v3 j - v1 j * v3 i) := by ring
      _ = 0 := by rw [hi1, hj1, hk1]; ring
  · calc w * (v1 i * (v2 j * v3 k - v2 k * v3 j) -
              v1 j * (v2 i * v3 k - v2 k * v3 i) +
              v1 k * (v2 i * v3 j - v2 j * v3 i))
        = (u * v1 i + v * v2 i + w * v3 i) * (v1 j * v2 k - v1 k * v2 j) -
          (u * v1 j + v * v2 j + w * v3 j) * (v1 i * v2 k - v1 k * v2 i) +
          (u * v1 k + v * v2 k + w * v3 k) * (v1 i * v2 j - v1 j * v2 i) := by ring
      _ = 0 := by rw [hi1, hj1, hk1]; ring

private lemma isCoplanarDrop_iff_bool (a b c : Fin 4) :
    IsCoplanarDrop a b c ↔ isCoplanarBool a b c = true := by
  constructor
  · rintro ⟨u, v, w, hne, hlin⟩
    have hdet : ∀ i j k : Fin 4, det3 (secondPerfectVecs (triad1 a)) (secondPerfectVecs (triad2 b))
        (secondPerfectVecs (triad3 c)) i j k = 0 := by
      intro i j k
      rcases det3_zero_of_dep (hlin 0) (hlin 1) (hlin 2) (hlin 3) i j k with ⟨hu, hv, hw⟩
      rcases hne with hu0 | hv0 | hw0
      · exact (mul_eq_zero.mp hu).resolve_left hu0
      · exact (mul_eq_zero.mp hv).resolve_left hv0
      · exact (mul_eq_zero.mp hw).resolve_left hw0
    simp only [isCoplanarBool, dep3Bool, hdet 0 1 2, hdet 0 1 3, hdet 0 2 3, hdet 1 2 3]
    rfl
  · intro hb
    let wit (a b c : Fin 4) : ℤ × ℤ × ℤ :=
      match a.val, b.val, c.val with
      | 0, 0, 1 => (-1, 1, 1)  | 0, 1, 0 => (-1, 1, 1)  | 0, 2, 3 => (-1, -1, 1) | 0, 3, 2 => (-1, 1, -1)
      | 1, 0, 2 => (-1, 1, 1)  | 1, 1, 3 => (-1, -1, 1) | 1, 2, 0 => (-1, 1, 1)  | 1, 3, 1 => (-1, 1, -1)
      | 2, 0, 0 => (-1, -1, 1) | 2, 1, 1 => (-1, -1, 1) | 2, 2, 2 => (-1, -1, 1) | 2, 3, 3 => (-1, 1, -1)
      | 3, 0, 3 => (-1, -1, 1) | 3, 1, 2 => (-1, 1, 1)  | 3, 2, 1 => (-1, 1, 1)  | _, _, _ => (-1, 1, -1)
    have hfind : ∀ a b c : Fin 4, isCoplanarBool a b c = true →
        let r := wit a b c
        (r.1 ≠ 0 ∨ r.2.1 ≠ 0 ∨ r.2.2 ≠ 0) ∧
        ∀ i : Fin 4, r.1 * secondPerfectVecs (triad1 a) i +
                     r.2.1 * secondPerfectVecs (triad2 b) i +
                     r.2.2 * secondPerfectVecs (triad3 c) i = 0 := by
      decide
    rcases hfind a b c hb with ⟨hne, hlin⟩
    exact ⟨(wit a b c).1, (wit a b c).2.1, (wit a b c).2.2, hne, hlin⟩

private lemma wordToRep_spec (a b c : Fin 4) :
    applyWord (wordToRep a b c) (a, b, c) =
      if isCoplanarBool a b c then (0, 0, 1) else (0, 0, 0) := by
  revert a b c
  decide

private lemma all_64_unimodular (a b c : Fin 4) :
    IsUnimodularBasis (subdivConeRays a b c) := by
  have hw := wordToRep_spec a b c
  have hstep := unimodular_of_word (wordToRep a b c) (a, b, c)
  rw [hw] at hstep
  cases hcb : isCoplanarBool a b c
  · simp only [hcb, Bool.false_eq_true, ↓reduceIte] at hstep
    exact hstep voronoiConeIII_unimodular
  · simp only [hcb, ↓reduceIte] at hstep
    exact hstep voronoiConeII_unimodular

private lemma orbit_classification {K : Type 0} [CommRing K] [LE K] :
    (∀ a b c : Fin 4,
      IsCoplanarDrop a b c →
      ConeEquiv (fun i => (subdivConeRays a b c i).castInt (R := K))
                (fun i => (voronoiConeII i).castInt (R := K))) ∧
    (∀ a b c : Fin 4,
      ¬ IsCoplanarDrop a b c →
      ConeEquiv (fun i => (subdivConeRays a b c i).castInt (R := K))
                (fun i => (voronoiConeIII i).castInt (R := K))) := by
  constructor
  · intro a b c hcop
    have hb : isCoplanarBool a b c = true := (isCoplanarDrop_iff_bool a b c).mp hcop
    have hw := wordToRep_spec a b c
    rw [hb] at hw
    have heq := coneEquiv_of_word (K := K) (wordToRep a b c) (a, b, c)
    rw [hw] at heq
    exact heq
  · intro a b c hncop
    have hb : isCoplanarBool a b c = false := by
      cases h : isCoplanarBool a b c
      · rfl
      · exact (hncop ((isCoplanarDrop_iff_bool a b c).mpr h)).elim
    have hw := wordToRep_spec a b c
    rw [hb] at hw
    have heq := coneEquiv_of_word (K := K) (wordToRep a b c) (a, b, c)
    rw [hw] at heq
    exact heq

/-! ### Part 4: Covering of $\Pi_2(4)$, interior positive definiteness, and exact fan intersection -/

private lemma exists_min_fin4 {K : Type 0} [LinearOrder K] (f : Fin 4 → K) :
    ∃ a : Fin 4, ∀ i : Fin 4, f a ≤ f i := by
  have h01 : ∃ a : Fin 4, f a ≤ f 0 ∧ f a ≤ f 1 := by
    rcases le_total (f 0) (f 1) with h | h
    · exact ⟨0, le_rfl, h⟩
    · exact ⟨1, h, le_rfl⟩
  have h23 : ∃ b : Fin 4, f b ≤ f 2 ∧ f b ≤ f 3 := by
    rcases le_total (f 2) (f 3) with h | h
    · exact ⟨2, le_rfl, h⟩
    · exact ⟨3, h, le_rfl⟩
  rcases h01 with ⟨a, ha0, ha1⟩
  rcases h23 with ⟨b, hb2, hb3⟩
  rcases le_total (f a) (f b) with hab | hba
  · refine ⟨a, fun i => ?_⟩
    fin_cases i
    · exact ha0
    · exact ha1
    · exact le_trans hab hb2
    · exact le_trans hab hb3
  · refine ⟨b, fun i => ?_⟩
    fin_cases i
    · exact le_trans hba ha0
    · exact le_trans hba ha1
    · exact hb2
    · exact hb3

private lemma sum_triad_split {K : Type 0} [CommRing K] (f : Fin 4 → QuadForm4 K) (a : Fin 4) :
    sumFin f =
      QuadForm4.add (f a)
        (QuadForm4.add (f (skip4 a 0))
          (QuadForm4.add (f (skip4 a 1)) (f (skip4 a 2)))) := by
  fin_cases a <;>
    apply quadForm4_ext <;>
    simp [sumFin, skip4, QuadForm4.add, QuadForm4.zero] <;> ring

private lemma sumFin12_by_triads {K : Type 0} [CommRing K] (c : Fin 12 → K) :
    sumFin (fun i => QuadForm4.smul (c i) (secondPerfectRays i).castInt) =
      QuadForm4.add
        (sumFin (fun i => QuadForm4.smul (c (triad1 i)) (secondPerfectRays (triad1 i)).castInt))
        (QuadForm4.add
          (sumFin (fun i => QuadForm4.smul (c (triad2 i)) (secondPerfectRays (triad2 i)).castInt))
          (sumFin (fun i => QuadForm4.smul (c (triad3 i)) (secondPerfectRays (triad3 i)).castInt))) := by
  apply quadForm4_ext <;>
    simp [sumFin, triad1, triad2, triad3, QuadForm4.smul, QuadForm4.add, QuadForm4.zero] <;> ring

private lemma smul_sumFin {K : Type 0} [CommRing K] {m : ℕ} (s : K) (f : Fin m → QuadForm4 K) :
    QuadForm4.smul s (sumFin f) = sumFin (fun i => QuadForm4.smul s (f i)) := by
  induction m with
  | zero => apply quadForm4_ext <;> simp [sumFin, QuadForm4.smul, QuadForm4.zero]
  | succ m ih =>
    simp only [sumFin]
    have hadd : ∀ P Q : QuadForm4 K,
        QuadForm4.smul s (QuadForm4.add P Q) = QuadForm4.add (QuadForm4.smul s P) (QuadForm4.smul s Q) := by
      intro P Q; apply quadForm4_ext <;> simp [QuadForm4.smul, QuadForm4.add] <;> ring
    rw [hadd, ih]

private lemma pi2_covering {K : Type 0} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (Q : QuadForm4 K) :
    InCone (fun i => (secondPerfectRays i).castInt) Q ↔
    ∃ a b c : Fin 4, InCone (fun i => (subdivConeRays a b c i).castInt) Q := by
  have ht1 : sumFin (fun i => (secondPerfectRays (triad1 i)).castInt (R := K)) = centralForm.castInt := by
    rw [← castInt_sumFin, triality_sums.1]
  have ht2 : sumFin (fun i => (secondPerfectRays (triad2 i)).castInt (R := K)) = centralForm.castInt := by
    rw [← castInt_sumFin, triality_sums.2.1]
  have ht3 : sumFin (fun i => (secondPerfectRays (triad3 i)).castInt (R := K)) = centralForm.castInt := by
    rw [← castInt_sumFin, triality_sums.2.2]
  constructor
  · rintro ⟨d, hdn, rfl⟩
    rcases exists_min_fin4 (fun i => d (triad1 i)) with ⟨a, ha⟩
    rcases exists_min_fin4 (fun i => d (triad2 i)) with ⟨b, hb⟩
    rcases exists_min_fin4 (fun i => d (triad3 i)) with ⟨c, hc⟩
    let coeff : Fin 10 → K := fun k =>
      match k.val with
      | 0 => d (triad1 a) + d (triad2 b) + d (triad3 c)
      | 1 => d (triad1 (skip4 a 0)) - d (triad1 a)
      | 2 => d (triad1 (skip4 a 1)) - d (triad1 a)
      | 3 => d (triad1 (skip4 a 2)) - d (triad1 a)
      | 4 => d (triad2 (skip4 b 0)) - d (triad2 b)
      | 5 => d (triad2 (skip4 b 1)) - d (triad2 b)
      | 6 => d (triad2 (skip4 b 2)) - d (triad2 b)
      | 7 => d (triad3 (skip4 c 0)) - d (triad3 c)
      | 8 => d (triad3 (skip4 c 1)) - d (triad3 c)
      | _ => d (triad3 (skip4 c 2)) - d (triad3 c)
    refine ⟨a, b, c, coeff, ?_, ?_⟩
    · intro k
      fin_cases k
      · exact add_nonneg (add_nonneg (hdn _) (hdn _)) (hdn _)
      · exact sub_nonneg.mpr (ha (skip4 a 0))
      · exact sub_nonneg.mpr (ha (skip4 a 1))
      · exact sub_nonneg.mpr (ha (skip4 a 2))
      · exact sub_nonneg.mpr (hb (skip4 b 0))
      · exact sub_nonneg.mpr (hb (skip4 b 1))
      · exact sub_nonneg.mpr (hb (skip4 b 2))
      · exact sub_nonneg.mpr (hc (skip4 c 0))
      · exact sub_nonneg.mpr (hc (skip4 c 1))
      · exact sub_nonneg.mpr (hc (skip4 c 2))
    · rw [sumFin12_by_triads]
      rw [sum_triad_split (fun i => QuadForm4.smul (d (triad1 i)) (secondPerfectRays (triad1 i)).castInt) a]
      rw [sum_triad_split (fun i => QuadForm4.smul (d (triad2 i)) (secondPerfectRays (triad2 i)).castInt) b]
      rw [sum_triad_split (fun i => QuadForm4.smul (d (triad3 i)) (secondPerfectRays (triad3 i)).castInt) c]
      have hs1 : QuadForm4.smul (d (triad1 a)) (centralForm.castInt (R := K)) =
          sumFin (fun i => QuadForm4.smul (d (triad1 a)) (secondPerfectRays (triad1 i)).castInt) := by
        rw [← ht1, smul_sumFin]
      have hs2 : QuadForm4.smul (d (triad2 b)) (centralForm.castInt (R := K)) =
          sumFin (fun i => QuadForm4.smul (d (triad2 b)) (secondPerfectRays (triad2 i)).castInt) := by
        rw [← ht2, smul_sumFin]
      have hs3 : QuadForm4.smul (d (triad3 c)) (centralForm.castInt (R := K)) =
          sumFin (fun i => QuadForm4.smul (d (triad3 c)) (secondPerfectRays (triad3 i)).castInt) := by
        rw [← ht3, smul_sumFin]
      rw [sum_triad_split (fun i => QuadForm4.smul (d (triad1 a)) (secondPerfectRays (triad1 i)).castInt) a] at hs1
      rw [sum_triad_split (fun i => QuadForm4.smul (d (triad2 b)) (secondPerfectRays (triad2 i)).castInt) b] at hs2
      rw [sum_triad_split (fun i => QuadForm4.smul (d (triad3 c)) (secondPerfectRays (triad3 i)).castInt) c] at hs3
      have hsc : QuadForm4.smul (d (triad1 a) + d (triad2 b) + d (triad3 c)) (centralForm.castInt (R := K)) =
          QuadForm4.add (QuadForm4.smul (d (triad1 a)) centralForm.castInt)
            (QuadForm4.add (QuadForm4.smul (d (triad2 b)) centralForm.castInt)
              (QuadForm4.smul (d (triad3 c)) centralForm.castInt)) := by
        apply quadForm4_ext <;> simp [QuadForm4.smul, QuadForm4.add] <;> ring
      have hsplit : sumFin (fun k => QuadForm4.smul (coeff k) (subdivConeRays a b c k).castInt) =
          QuadForm4.add (QuadForm4.smul (d (triad1 a) + d (triad2 b) + d (triad3 c)) centralForm.castInt)
            (QuadForm4.add
              (QuadForm4.add (QuadForm4.smul (coeff 1) (secondPerfectRays (triad1 (skip4 a 0))).castInt)
                (QuadForm4.add (QuadForm4.smul (coeff 2) (secondPerfectRays (triad1 (skip4 a 1))).castInt)
                  (QuadForm4.smul (coeff 3) (secondPerfectRays (triad1 (skip4 a 2))).castInt)))
              (QuadForm4.add
                (QuadForm4.add (QuadForm4.smul (coeff 4) (secondPerfectRays (triad2 (skip4 b 0))).castInt)
                  (QuadForm4.add (QuadForm4.smul (coeff 5) (secondPerfectRays (triad2 (skip4 b 1))).castInt)
                    (QuadForm4.smul (coeff 6) (secondPerfectRays (triad2 (skip4 b 2))).castInt)))
                (QuadForm4.add (QuadForm4.smul (coeff 7) (secondPerfectRays (triad3 (skip4 c 0))).castInt)
                  (QuadForm4.add (QuadForm4.smul (coeff 8) (secondPerfectRays (triad3 (skip4 c 1))).castInt)
                    (QuadForm4.smul (coeff 9) (secondPerfectRays (triad3 (skip4 c 2))).castInt))))) := by
        apply quadForm4_ext <;>
          simp [coeff, sumFin, subdivConeRays, QuadForm4.smul, QuadForm4.add, QuadForm4.zero] <;> ring
      rw [hsplit, hsc, hs1, hs2, hs3]
      apply quadForm4_ext <;> simp [coeff, QuadForm4.smul, QuadForm4.add] <;> ring
  · rintro ⟨a, b, c, coeff, hcn, rfl⟩
    let d1 : Fin 4 → K := fun i =>
      if i = a then coeff 0
      else if i = skip4 a 0 then coeff 0 + coeff 1
      else if i = skip4 a 1 then coeff 0 + coeff 2
      else coeff 0 + coeff 3
    let d2 : Fin 4 → K := fun i =>
      if i = b then 0
      else if i = skip4 b 0 then coeff 4
      else if i = skip4 b 1 then coeff 5
      else coeff 6
    let d3 : Fin 4 → K := fun i =>
      if i = c then 0
      else if i = skip4 c 0 then coeff 7
      else if i = skip4 c 1 then coeff 8
      else coeff 9
    let d : Fin 12 → K := fun k =>
      let p := triadOf k
      match p.1.val with
      | 0 => d1 p.2
      | 1 => d2 p.2
      | _ => d3 p.2
    refine ⟨d, ?_, ?_⟩
    · intro k
      have hd1 : ∀ i, (0 : K) ≤ d1 i := fun i => by
        simp only [d1]; split_ifs
        · exact hcn 0
        · exact add_nonneg (hcn 0) (hcn 1)
        · exact add_nonneg (hcn 0) (hcn 2)
        · exact add_nonneg (hcn 0) (hcn 3)
      have hd2 : ∀ i, (0 : K) ≤ d2 i := fun i => by
        simp only [d2]; split_ifs
        · exact le_rfl
        · exact hcn 4
        · exact hcn 5
        · exact hcn 6
      have hd3 : ∀ i, (0 : K) ≤ d3 i := fun i => by
        simp only [d3]; split_ifs
        · exact le_rfl
        · exact hcn 7
        · exact hcn 8
        · exact hcn 9
      simp only [d]
      split
      · exact hd1 _
      · exact hd2 _
      · exact hd3 _
    · rw [sumFin12_by_triads]
      have hd1_eq : ∀ i, d (triad1 i) = d1 i := fun i => by fin_cases i <;> rfl
      have hd2_eq : ∀ i, d (triad2 i) = d2 i := fun i => by fin_cases i <;> rfl
      have hd3_eq : ∀ i, d (triad3 i) = d3 i := fun i => by fin_cases i <;> rfl
      simp only [hd1_eq, hd2_eq, hd3_eq]
      rw [sum_triad_split (fun i => QuadForm4.smul (d1 i) (secondPerfectRays (triad1 i)).castInt) a]
      rw [sum_triad_split (fun i => QuadForm4.smul (d2 i) (secondPerfectRays (triad2 i)).castInt) b]
      rw [sum_triad_split (fun i => QuadForm4.smul (d3 i) (secondPerfectRays (triad3 i)).castInt) c]
      have hs0 : QuadForm4.smul (coeff 0) (centralForm.castInt (R := K)) =
          sumFin (fun i => QuadForm4.smul (coeff 0) (secondPerfectRays (triad1 i)).castInt) := by
        rw [← ht1, smul_sumFin]
      rw [sum_triad_split (fun i => QuadForm4.smul (coeff 0) (secondPerfectRays (triad1 i)).castInt) a] at hs0
      have hd1_a : d1 a = coeff 0 := by simp [d1]
      have hd1_0 : d1 (skip4 a 0) = coeff 0 + coeff 1 := by fin_cases a <;> simp [d1, skip4]
      have hd1_1 : d1 (skip4 a 1) = coeff 0 + coeff 2 := by fin_cases a <;> simp [d1, skip4]
      have hd1_2 : d1 (skip4 a 2) = coeff 0 + coeff 3 := by fin_cases a <;> simp [d1, skip4]
      have hd2_b : d2 b = 0 := by simp [d2]
      have hd2_0 : d2 (skip4 b 0) = coeff 4 := by fin_cases b <;> simp [d2, skip4]
      have hd2_1 : d2 (skip4 b 1) = coeff 5 := by fin_cases b <;> simp [d2, skip4]
      have hd2_2 : d2 (skip4 b 2) = coeff 6 := by fin_cases b <;> simp [d2, skip4]
      have hd3_c : d3 c = 0 := by simp [d3]
      have hd3_0 : d3 (skip4 c 0) = coeff 7 := by fin_cases c <;> simp [d3, skip4]
      have hd3_1 : d3 (skip4 c 1) = coeff 8 := by fin_cases c <;> simp [d3, skip4]
      have hd3_2 : d3 (skip4 c 2) = coeff 9 := by fin_cases c <;> simp [d3, skip4]
      rw [hd1_a, hd1_0, hd1_1, hd1_2, hd2_b, hd2_0, hd2_1, hd2_2, hd3_c, hd3_0, hd3_1, hd3_2]
      have hLHS : sumFin (fun k => QuadForm4.smul (coeff k) (subdivConeRays a b c k).castInt) =
          QuadForm4.add (QuadForm4.smul (coeff 0) centralForm.castInt)
            (QuadForm4.add
              (QuadForm4.add (QuadForm4.smul (coeff 1) (secondPerfectRays (triad1 (skip4 a 0))).castInt)
                (QuadForm4.add (QuadForm4.smul (coeff 2) (secondPerfectRays (triad1 (skip4 a 1))).castInt)
                  (QuadForm4.smul (coeff 3) (secondPerfectRays (triad1 (skip4 a 2))).castInt)))
              (QuadForm4.add
                (QuadForm4.add (QuadForm4.smul (coeff 4) (secondPerfectRays (triad2 (skip4 b 0))).castInt)
                  (QuadForm4.add (QuadForm4.smul (coeff 5) (secondPerfectRays (triad2 (skip4 b 1))).castInt)
                    (QuadForm4.smul (coeff 6) (secondPerfectRays (triad2 (skip4 b 2))).castInt)))
                (QuadForm4.add (QuadForm4.smul (coeff 7) (secondPerfectRays (triad3 (skip4 c 0))).castInt)
                  (QuadForm4.add (QuadForm4.smul (coeff 8) (secondPerfectRays (triad3 (skip4 c 1))).castInt)
                    (QuadForm4.smul (coeff 9) (secondPerfectRays (triad3 (skip4 c 2))).castInt))))) := by
        apply quadForm4_ext <;>
          simp [sumFin, subdivConeRays, QuadForm4.smul, QuadForm4.add, QuadForm4.zero] <;> ring
      rw [hLHS, hs0]
      apply quadForm4_ext <;> simp [QuadForm4.smul, QuadForm4.add] <;> ring

private lemma principal_open_posDef {K : Type 0} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (Q : QuadForm4 K) (hQ : InOpenCone (fun i => (principalRays i).castInt) Q) : IsPosDef Q := by
  rcases hQ with ⟨c, hcp, rfl⟩
  intro x hx
  have hev : (sumFin (fun i => QuadForm4.smul (c i) (principalRays i).castInt)).eval x =
      c 0 * x 0 ^ 2 + c 1 * x 1 ^ 2 + c 2 * x 2 ^ 2 + c 3 * x 3 ^ 2 +
      c 4 * (x 0 - x 1) ^ 2 + c 5 * (x 0 - x 2) ^ 2 + c 6 * (x 0 - x 3) ^ 2 +
      c 7 * (x 1 - x 2) ^ 2 + c 8 * (x 1 - x 3) ^ 2 + c 9 * (x 2 - x 3) ^ 2 := by
    rw [sumFin10_expand]
    simp only [eval_add, eval_zero, eval_smul, zero_add]
    have hpr : ∀ k : Fin 10, (principalRays k).castInt.eval x =
        ((principalVecs k 0 : K) * x 0 + (principalVecs k 1 : K) * x 1 +
         (principalVecs k 2 : K) * x 2 + (principalVecs k 3 : K) * x 3) ^ 2 :=
      fun k => eval_castInt_rank1 (principalVecs k) x
    rw [hpr 0, hpr 1, hpr 2, hpr 3, hpr 4, hpr 5, hpr 6, hpr 7, hpr 8, hpr 9]
    change c 0 * (((1 : ℤ) : K) * x 0 + ((0 : ℤ) : K) * x 1 + ((0 : ℤ) : K) * x 2 + ((0 : ℤ) : K) * x 3) ^ 2 +
           c 1 * (((0 : ℤ) : K) * x 0 + ((1 : ℤ) : K) * x 1 + ((0 : ℤ) : K) * x 2 + ((0 : ℤ) : K) * x 3) ^ 2 +
           c 2 * (((0 : ℤ) : K) * x 0 + ((0 : ℤ) : K) * x 1 + ((1 : ℤ) : K) * x 2 + ((0 : ℤ) : K) * x 3) ^ 2 +
           c 3 * (((0 : ℤ) : K) * x 0 + ((0 : ℤ) : K) * x 1 + ((0 : ℤ) : K) * x 2 + ((1 : ℤ) : K) * x 3) ^ 2 +
           c 4 * (((1 : ℤ) : K) * x 0 + ((-1 : ℤ) : K) * x 1 + ((0 : ℤ) : K) * x 2 + ((0 : ℤ) : K) * x 3) ^ 2 +
           c 5 * (((1 : ℤ) : K) * x 0 + ((0 : ℤ) : K) * x 1 + ((-1 : ℤ) : K) * x 2 + ((0 : ℤ) : K) * x 3) ^ 2 +
           c 6 * (((1 : ℤ) : K) * x 0 + ((0 : ℤ) : K) * x 1 + ((0 : ℤ) : K) * x 2 + ((-1 : ℤ) : K) * x 3) ^ 2 +
           c 7 * (((0 : ℤ) : K) * x 0 + ((1 : ℤ) : K) * x 1 + ((-1 : ℤ) : K) * x 2 + ((0 : ℤ) : K) * x 3) ^ 2 +
           c 8 * (((0 : ℤ) : K) * x 0 + ((1 : ℤ) : K) * x 1 + ((0 : ℤ) : K) * x 2 + ((-1 : ℤ) : K) * x 3) ^ 2 +
           c 9 * (((0 : ℤ) : K) * x 0 + ((0 : ℤ) : K) * x 1 + ((1 : ℤ) : K) * x 2 + ((-1 : ℤ) : K) * x 3) ^ 2 = _
    push_cast
    ring
  rw [hev]
  have hnn : ∀ (k : Fin 10) (t : K), (0 : K) ≤ c k * t ^ 2 :=
    fun k t => mul_nonneg (le_of_lt (hcp k)) (sq_nonneg_of_ord t)
  have htail : (0 : K) ≤
      c 4 * (x 0 - x 1) ^ 2 + c 5 * (x 0 - x 2) ^ 2 + c 6 * (x 0 - x 3) ^ 2 +
      c 7 * (x 1 - x 2) ^ 2 + c 8 * (x 1 - x 3) ^ 2 + c 9 * (x 2 - x 3) ^ 2 :=
    add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (hnn 4 _) (hnn 5 _)) (hnn 6 _))
      (hnn 7 _)) (hnn 8 _)) (hnn 9 _)
  have hhead : (0 : K) < c 0 * x 0 ^ 2 + c 1 * x 1 ^ 2 + c 2 * x 2 ^ 2 + c 3 * x 3 ^ 2 := by
    rcases hx with ⟨i, hi⟩
    fin_cases i
    · have hp : (0 : K) < c 0 * x 0 ^ 2 := mul_pos (hcp 0) (sq_pos_of_ne_zero hi)
      have hrest : (0 : K) ≤ c 1 * x 1 ^ 2 + c 2 * x 2 ^ 2 + c 3 * x 3 ^ 2 :=
        add_nonneg (add_nonneg (hnn 1 _) (hnn 2 _)) (hnn 3 _)
      have := add_lt_add_of_lt_of_le hp hrest
      simpa only [add_zero, add_assoc] using this
    · have hp : (0 : K) < c 1 * x 1 ^ 2 := mul_pos (hcp 1) (sq_pos_of_ne_zero hi)
      have hrest : (0 : K) ≤ c 0 * x 0 ^ 2 + c 2 * x 2 ^ 2 + c 3 * x 3 ^ 2 :=
        add_nonneg (add_nonneg (hnn 0 _) (hnn 2 _)) (hnn 3 _)
      have hsum := add_lt_add_of_lt_of_le hp hrest
      have hrew : c 1 * x 1 ^ 2 + (c 0 * x 0 ^ 2 + c 2 * x 2 ^ 2 + c 3 * x 3 ^ 2) =
          c 0 * x 0 ^ 2 + c 1 * x 1 ^ 2 + c 2 * x 2 ^ 2 + c 3 * x 3 ^ 2 := by ring
      rw [hrew, add_zero] at hsum; exact hsum
    · have hp : (0 : K) < c 2 * x 2 ^ 2 := mul_pos (hcp 2) (sq_pos_of_ne_zero hi)
      have hrest : (0 : K) ≤ c 0 * x 0 ^ 2 + c 1 * x 1 ^ 2 + c 3 * x 3 ^ 2 :=
        add_nonneg (add_nonneg (hnn 0 _) (hnn 1 _)) (hnn 3 _)
      have hsum := add_lt_add_of_lt_of_le hp hrest
      have hrew : c 2 * x 2 ^ 2 + (c 0 * x 0 ^ 2 + c 1 * x 1 ^ 2 + c 3 * x 3 ^ 2) =
          c 0 * x 0 ^ 2 + c 1 * x 1 ^ 2 + c 2 * x 2 ^ 2 + c 3 * x 3 ^ 2 := by ring
      rw [hrew, add_zero] at hsum; exact hsum
    · have hp : (0 : K) < c 3 * x 3 ^ 2 := mul_pos (hcp 3) (sq_pos_of_ne_zero hi)
      have hrest : (0 : K) ≤ c 0 * x 0 ^ 2 + c 1 * x 1 ^ 2 + c 2 * x 2 ^ 2 :=
        add_nonneg (add_nonneg (hnn 0 _) (hnn 1 _)) (hnn 2 _)
      have hsum := add_lt_add_of_lt_of_le hp hrest
      have hrew : c 3 * x 3 ^ 2 + (c 0 * x 0 ^ 2 + c 1 * x 1 ^ 2 + c 2 * x 2 ^ 2) =
          c 0 * x 0 ^ 2 + c 1 * x 1 ^ 2 + c 2 * x 2 ^ 2 + c 3 * x 3 ^ 2 := by ring
      rw [hrew, add_zero] at hsum; exact hsum
  have htot := add_lt_add_of_lt_of_le hhead htail
  simpa only [add_zero, add_assoc] using htot

private lemma subdiv_open_posDef {K : Type 0} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a b c : Fin 4) (Q : QuadForm4 K)
    (hQ : InOpenCone (fun i => (subdivConeRays a b c i).castInt) Q) : IsPosDef Q := by
  rcases hQ with ⟨coeff, hcp, rfl⟩
  intro x hx
  have htail_nn : ∀ k : Fin 10, k ≠ 0 →
      (0 : K) ≤ (QuadForm4.smul (coeff k) (subdivConeRays a b c k).castInt).eval x := by
    intro k hk
    rw [eval_smul]
    refine mul_nonneg (le_of_lt (hcp k)) ?_
    fin_cases k
    · exact (hk rfl).elim
    · simp only [subdivConeRays, secondPerfectRays, eval_castInt_rank1]; exact sq_nonneg_of_ord _
    · simp only [subdivConeRays, secondPerfectRays, eval_castInt_rank1]; exact sq_nonneg_of_ord _
    · simp only [subdivConeRays, secondPerfectRays, eval_castInt_rank1]; exact sq_nonneg_of_ord _
    · simp only [subdivConeRays, secondPerfectRays, eval_castInt_rank1]; exact sq_nonneg_of_ord _
    · simp only [subdivConeRays, secondPerfectRays, eval_castInt_rank1]; exact sq_nonneg_of_ord _
    · simp only [subdivConeRays, secondPerfectRays, eval_castInt_rank1]; exact sq_nonneg_of_ord _
    · simp only [subdivConeRays, secondPerfectRays, eval_castInt_rank1]; exact sq_nonneg_of_ord _
    · simp only [subdivConeRays, secondPerfectRays, eval_castInt_rank1]; exact sq_nonneg_of_ord _
    · simp only [subdivConeRays, secondPerfectRays, eval_castInt_rank1]; exact sq_nonneg_of_ord _
  have hhead : (0 : K) < (QuadForm4.smul (coeff 0) (subdivConeRays a b c 0).castInt).eval x := by
    rw [eval_smul]
    exact mul_pos (hcp 0) (centralForm_posDef x hx)
  rw [sumFin10_expand]
  simp only [eval_add, eval_zero, zero_add]
  have h1 := htail_nn 1 (by decide)
  have h2 := htail_nn 2 (by decide)
  have h3 := htail_nn 3 (by decide)
  have h4 := htail_nn 4 (by decide)
  have h5 := htail_nn 5 (by decide)
  have h6 := htail_nn 6 (by decide)
  have h7 := htail_nn 7 (by decide)
  have h8 := htail_nn 8 (by decide)
  have h9 := htail_nn 9 (by decide)
  have hsum : (0 : K) <
      (QuadForm4.smul (coeff 0) (subdivConeRays a b c 0).castInt).eval x +
      ((QuadForm4.smul (coeff 1) (subdivConeRays a b c 1).castInt).eval x +
       (QuadForm4.smul (coeff 2) (subdivConeRays a b c 2).castInt).eval x +
       (QuadForm4.smul (coeff 3) (subdivConeRays a b c 3).castInt).eval x +
       (QuadForm4.smul (coeff 4) (subdivConeRays a b c 4).castInt).eval x +
       (QuadForm4.smul (coeff 5) (subdivConeRays a b c 5).castInt).eval x +
       (QuadForm4.smul (coeff 6) (subdivConeRays a b c 6).castInt).eval x +
       (QuadForm4.smul (coeff 7) (subdivConeRays a b c 7).castInt).eval x +
       (QuadForm4.smul (coeff 8) (subdivConeRays a b c 8).castInt).eval x +
       (QuadForm4.smul (coeff 9) (subdivConeRays a b c 9).castInt).eval x) := by
    have ht := add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
      (add_nonneg (add_nonneg h1 h2) h3) h4) h5) h6) h7) h8) h9
    simpa only [add_zero] using add_lt_add_of_lt_of_le hhead ht
  have hrew :
      (QuadForm4.smul (coeff 0) (subdivConeRays a b c 0).castInt).eval x +
      ((QuadForm4.smul (coeff 1) (subdivConeRays a b c 1).castInt).eval x +
       (QuadForm4.smul (coeff 2) (subdivConeRays a b c 2).castInt).eval x +
       (QuadForm4.smul (coeff 3) (subdivConeRays a b c 3).castInt).eval x +
       (QuadForm4.smul (coeff 4) (subdivConeRays a b c 4).castInt).eval x +
       (QuadForm4.smul (coeff 5) (subdivConeRays a b c 5).castInt).eval x +
       (QuadForm4.smul (coeff 6) (subdivConeRays a b c 6).castInt).eval x +
       (QuadForm4.smul (coeff 7) (subdivConeRays a b c 7).castInt).eval x +
       (QuadForm4.smul (coeff 8) (subdivConeRays a b c 8).castInt).eval x +
       (QuadForm4.smul (coeff 9) (subdivConeRays a b c 9).castInt).eval x) =
      (QuadForm4.smul (coeff 0) (subdivConeRays a b c 0).castInt).eval x +
      (QuadForm4.smul (coeff 1) (subdivConeRays a b c 1).castInt).eval x +
      (QuadForm4.smul (coeff 2) (subdivConeRays a b c 2).castInt).eval x +
      (QuadForm4.smul (coeff 3) (subdivConeRays a b c 3).castInt).eval x +
      (QuadForm4.smul (coeff 4) (subdivConeRays a b c 4).castInt).eval x +
      (QuadForm4.smul (coeff 5) (subdivConeRays a b c 5).castInt).eval x +
      (QuadForm4.smul (coeff 6) (subdivConeRays a b c 6).castInt).eval x +
      (QuadForm4.smul (coeff 7) (subdivConeRays a b c 7).castInt).eval x +
      (QuadForm4.smul (coeff 8) (subdivConeRays a b c 8).castInt).eval x +
      (QuadForm4.smul (coeff 9) (subdivConeRays a b c 9).castInt).eval x := by ring
  rw [← hrew]
  exact hsum

private lemma sumFin12_expand {R : Type 0} [Add R] [Zero R] (f : Fin 12 → QuadForm4 R) :
    sumFin f =
      QuadForm4.add (QuadForm4.add (QuadForm4.add (QuadForm4.add (QuadForm4.add (QuadForm4.add
        (QuadForm4.add (QuadForm4.add (QuadForm4.add (QuadForm4.add (QuadForm4.add
          (QuadForm4.add QuadForm4.zero (f 0)) (f 1)) (f 2)) (f 3)) (f 4)) (f 5))
        (f 6)) (f 7)) (f 8)) (f 9)) (f 10)) (f 11) := rfl

private lemma secondPerfect_nullspace {K : Type 0} [CommRing K] (d : Fin 12 → K)
    (h : sumFin (fun i => QuadForm4.smul (d i) (secondPerfectRays i).castInt) = QuadForm4.zero) :
    (∀ i : Fin 4, d (triad1 i) = d 11) ∧
    (∀ i : Fin 4, d (triad2 i) = d 10) ∧
    (∀ i : Fin 4, d (triad3 i) = d 9) ∧
    d 9 + d 10 + d 11 = 0 := by
  rw [sumFin12_expand] at h
  have r0 : secondPerfectRays 0 = ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ := rfl
  have r1 : secondPerfectRays 1 = ⟨0, 1, 0, 0, 0, 0, 0, 0, 0, 0⟩ := rfl
  have r2 : secondPerfectRays 2 = ⟨0, 0, 1, 0, 0, 0, 0, 0, 0, 0⟩ := rfl
  have r3 : secondPerfectRays 3 = ⟨0, 0, 0, 1, 0, 0, 0, 0, 0, 0⟩ := rfl
  have r4 : secondPerfectRays 4 = ⟨1, 0, 1, 0, 0, -1, 0, 0, 0, 0⟩ := rfl
  have r5 : secondPerfectRays 5 = ⟨1, 0, 0, 1, 0, 0, -1, 0, 0, 0⟩ := rfl
  have r6 : secondPerfectRays 6 = ⟨0, 1, 1, 0, 0, 0, 0, -1, 0, 0⟩ := rfl
  have r7 : secondPerfectRays 7 = ⟨0, 1, 0, 1, 0, 0, 0, 0, -1, 0⟩ := rfl
  have r8 : secondPerfectRays 8 = ⟨0, 0, 1, 1, 0, 0, 0, 0, 0, -1⟩ := rfl
  have r9 : secondPerfectRays 9 = ⟨1, 1, 1, 0, 1, -1, 0, -1, 0, 0⟩ := rfl
  have r10 : secondPerfectRays 10 = ⟨1, 1, 0, 1, 1, 0, -1, 0, -1, 0⟩ := rfl
  have r11 : secondPerfectRays 11 = ⟨1, 1, 1, 1, 1, -1, -1, -1, -1, 1⟩ := rfl
  rw [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11] at h
  have h11 := congrArg QuadForm4.a11 h
  have h22 := congrArg QuadForm4.a22 h
  have h33 := congrArg QuadForm4.a33 h
  have h44 := congrArg QuadForm4.a44 h
  have h12 := congrArg QuadForm4.a12 h
  have h13 := congrArg QuadForm4.a13 h
  have h14 := congrArg QuadForm4.a14 h
  have h23 := congrArg QuadForm4.a23 h
  have h24 := congrArg QuadForm4.a24 h
  have h34 := congrArg QuadForm4.a34 h
  dsimp only [QuadForm4.castInt, QuadForm4.smul, QuadForm4.add, QuadForm4.zero] at h11 h22 h33 h44 h12 h13 h14 h23 h24 h34
  push_cast at h11 h22 h33 h44 h12 h13 h14 h23 h24 h34
  have hsum : d 9 + d 10 + d 11 = 0 := by
    calc d 9 + d 10 + d 11 =
          0 + d 0 * 0 + d 1 * 0 + d 2 * 0 + d 3 * 0 + d 4 * 0 + d 5 * 0 + d 6 * 0 + d 7 * 0 +
          d 8 * 0 + d 9 * 1 + d 10 * 1 + d 11 * 1 := by ring
      _ = 0 := h12
  have hd4 : d 4 = d 10 := by
    calc d 4 = -(0 + d 0 * 0 + d 1 * 0 + d 2 * 0 + d 3 * 0 + d 4 * -1 + d 5 * 0 + d 6 * 0 + d 7 * 0 +
           d 8 * 0 + d 9 * -1 + d 10 * 0 + d 11 * -1) - (d 9 + d 10 + d 11) + d 10 := by ring
      _ = -0 - 0 + d 10 := by rw [h13, hsum]
      _ = d 10 := by ring
  have hd5 : d 5 = d 9 := by
    calc d 5 = -(0 + d 0 * 0 + d 1 * 0 + d 2 * 0 + d 3 * 0 + d 4 * 0 + d 5 * -1 + d 6 * 0 + d 7 * 0 +
           d 8 * 0 + d 9 * 0 + d 10 * -1 + d 11 * -1) - (d 9 + d 10 + d 11) + d 9 := by ring
      _ = -0 - 0 + d 9 := by rw [h14, hsum]
      _ = d 9 := by ring
  have hd6 : d 6 = d 10 := by
    calc d 6 = -(0 + d 0 * 0 + d 1 * 0 + d 2 * 0 + d 3 * 0 + d 4 * 0 + d 5 * 0 + d 6 * -1 + d 7 * 0 +
           d 8 * 0 + d 9 * -1 + d 10 * 0 + d 11 * -1) - (d 9 + d 10 + d 11) + d 10 := by ring
      _ = -0 - 0 + d 10 := by rw [h23, hsum]
      _ = d 10 := by ring
  have hd7 : d 7 = d 9 := by
    calc d 7 = -(0 + d 0 * 0 + d 1 * 0 + d 2 * 0 + d 3 * 0 + d 4 * 0 + d 5 * 0 + d 6 * 0 + d 7 * -1 +
           d 8 * 0 + d 9 * 0 + d 10 * -1 + d 11 * -1) - (d 9 + d 10 + d 11) + d 9 := by ring
      _ = -0 - 0 + d 9 := by rw [h24, hsum]
      _ = d 9 := by ring
  have hd8 : d 8 = d 11 := by
    calc d 8 = -(0 + d 0 * 0 + d 1 * 0 + d 2 * 0 + d 3 * 0 + d 4 * 0 + d 5 * 0 + d 6 * 0 + d 7 * 0 +
           d 8 * -1 + d 9 * 0 + d 10 * 0 + d 11 * 1) + d 11 := by ring
      _ = -0 + d 11 := by rw [h34]
      _ = d 11 := by ring
  have hd0 : d 0 = d 11 := by
    calc d 0 = (0 + d 0 * 1 + d 1 * 0 + d 2 * 0 + d 3 * 0 + d 4 * 1 + d 5 * 1 + d 6 * 0 + d 7 * 0 +
           d 8 * 0 + d 9 * 1 + d 10 * 1 + d 11 * 1) - (d 4 - d 10) - (d 5 - d 9) -
           2 * (d 9 + d 10 + d 11) + d 11 := by ring
      _ = 0 - (d 10 - d 10) - (d 9 - d 9) - 2 * 0 + d 11 := by rw [h11, hd4, hd5, hsum]
      _ = d 11 := by ring
  have hd1 : d 1 = d 11 := by
    calc d 1 = (0 + d 0 * 0 + d 1 * 1 + d 2 * 0 + d 3 * 0 + d 4 * 0 + d 5 * 0 + d 6 * 1 + d 7 * 1 +
           d 8 * 0 + d 9 * 1 + d 10 * 1 + d 11 * 1) - (d 6 - d 10) - (d 7 - d 9) -
           2 * (d 9 + d 10 + d 11) + d 11 := by ring
      _ = 0 - (d 10 - d 10) - (d 9 - d 9) - 2 * 0 + d 11 := by rw [h22, hd6, hd7, hsum]
      _ = d 11 := by ring
  have hd2 : d 2 = d 9 := by
    calc d 2 = (0 + d 0 * 0 + d 1 * 0 + d 2 * 1 + d 3 * 0 + d 4 * 1 + d 5 * 0 + d 6 * 1 + d 7 * 0 +
           d 8 * 1 + d 9 * 1 + d 10 * 0 + d 11 * 1) - (d 4 - d 10) - (d 6 - d 10) - (d 8 - d 11) -
           2 * (d 9 + d 10 + d 11) + d 9 := by ring
      _ = 0 - (d 10 - d 10) - (d 10 - d 10) - (d 11 - d 11) - 2 * 0 + d 9 := by
        rw [h33, hd4, hd6, hd8, hsum]
      _ = d 9 := by ring
  have hd3 : d 3 = d 10 := by
    calc d 3 = (0 + d 0 * 0 + d 1 * 0 + d 2 * 0 + d 3 * 1 + d 4 * 0 + d 5 * 1 + d 6 * 0 + d 7 * 1 +
           d 8 * 1 + d 9 * 0 + d 10 * 1 + d 11 * 1) - (d 5 - d 9) - (d 7 - d 9) - (d 8 - d 11) -
           2 * (d 9 + d 10 + d 11) + d 10 := by ring
      _ = 0 - (d 9 - d 9) - (d 9 - d 9) - (d 11 - d 11) - 2 * 0 + d 10 := by
        rw [h44, hd5, hd7, hd8, hsum]
      _ = d 10 := by ring
  refine ⟨?_, ?_, ?_, hsum⟩
  · intro i; fin_cases i <;> simp [triad1, hd0, hd1, hd8]
  · intro i; fin_cases i <;> simp [triad2, hd3, hd4, hd6]
  · intro i; fin_cases i <;> simp [triad3, hd2, hd5, hd7]

private lemma fan_intersection {K : Type 0} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a b c a' b' c' : Fin 4) (coeff : Fin 10 → K) (hcn : ∀ i, (0 : K) ≤ coeff i)
    (hin : InCone (fun i => (subdivConeRays a' b' c' i).castInt)
      (sumFin (fun i => QuadForm4.smul (coeff i) (subdivConeRays a b c i).castInt))) :
    ∀ i : Fin 10,
      (∀ j : Fin 10, subdivConeRays a b c i ≠ subdivConeRays a' b' c' j) →
      coeff i = 0 := by
  rcases hin with ⟨coeff', hcn', heq⟩
  -- Embed both 10-tuples into Fin 12 → K (expanding centralForm = sum triad1)
  let ext1 (a : Fin 4) (u : Fin 10 → K) : Fin 4 → K := fun p =>
    if p = a then 0 else if p = skip4 a 0 then u 1 else if p = skip4 a 1 then u 2 else u 3
  let ext2 (b : Fin 4) (u : Fin 10 → K) : Fin 4 → K := fun p =>
    if p = b then 0 else if p = skip4 b 0 then u 4 else if p = skip4 b 1 then u 5 else u 6
  let ext3 (c : Fin 4) (u : Fin 10 → K) : Fin 4 → K := fun p =>
    if p = c then 0 else if p = skip4 c 0 then u 7 else if p = skip4 c 1 then u 8 else u 9
  have h1_a : ∀ a u, ext1 a u a = 0 := fun a u => by simp [ext1]
  have h1_0 : ∀ a u, ext1 a u (skip4 a 0) = u 1 := fun a u => by fin_cases a <;> simp [ext1, skip4]
  have h1_1 : ∀ a u, ext1 a u (skip4 a 1) = u 2 := fun a u => by fin_cases a <;> simp [ext1, skip4]
  have h1_2 : ∀ a u, ext1 a u (skip4 a 2) = u 3 := fun a u => by fin_cases a <;> simp [ext1, skip4]
  have h2_b : ∀ b u, ext2 b u b = 0 := fun b u => by simp [ext2]
  have h2_0 : ∀ b u, ext2 b u (skip4 b 0) = u 4 := fun b u => by fin_cases b <;> simp [ext2, skip4]
  have h2_1 : ∀ b u, ext2 b u (skip4 b 1) = u 5 := fun b u => by fin_cases b <;> simp [ext2, skip4]
  have h2_2 : ∀ b u, ext2 b u (skip4 b 2) = u 6 := fun b u => by fin_cases b <;> simp [ext2, skip4]
  have h3_c : ∀ c u, ext3 c u c = 0 := fun c u => by simp [ext3]
  have h3_0 : ∀ c u, ext3 c u (skip4 c 0) = u 7 := fun c u => by fin_cases c <;> simp [ext3, skip4]
  have h3_1 : ∀ c u, ext3 c u (skip4 c 1) = u 8 := fun c u => by fin_cases c <;> simp [ext3, skip4]
  have h3_2 : ∀ c u, ext3 c u (skip4 c 2) = u 9 := fun c u => by fin_cases c <;> simp [ext3, skip4]
  have hnn1 : ∀ a u, (∀ k, (0 : K) ≤ u k) → ∀ p, (0 : K) ≤ ext1 a u p := fun a u hu p => by
    simp only [ext1]; split_ifs <;> [exact le_rfl; exact hu 1; exact hu 2; exact hu 3]
  have hnn2 : ∀ b u, (∀ k, (0 : K) ≤ u k) → ∀ p, (0 : K) ≤ ext2 b u p := fun b u hu p => by
    simp only [ext2]; split_ifs <;> [exact le_rfl; exact hu 4; exact hu 5; exact hu 6]
  have hnn3 : ∀ c u, (∀ k, (0 : K) ≤ u k) → ∀ p, (0 : K) ≤ ext3 c u p := fun c u hu p => by
    simp only [ext3]; split_ifs <;> [exact le_rfl; exact hu 7; exact hu 8; exact hu 9]
  let d : Fin 12 → K := fun k =>
    let p := triadOf k
    match p.1.val with
    | 0 => (coeff 0 + ext1 a coeff p.2) - (coeff' 0 + ext1 a' coeff' p.2)
    | 1 => ext2 b coeff p.2 - ext2 b' coeff' p.2
    | _ => ext3 c coeff p.2 - ext3 c' coeff' p.2
  have hexpand : ∀ (a b c : Fin 4) (u : Fin 10 → K),
      sumFin (fun i => QuadForm4.smul (u i) (subdivConeRays a b c i).castInt) =
        QuadForm4.add
          (sumFin (fun i => QuadForm4.smul (u 0 + ext1 a u i) (secondPerfectRays (triad1 i)).castInt))
          (QuadForm4.add
            (sumFin (fun i => QuadForm4.smul (ext2 b u i) (secondPerfectRays (triad2 i)).castInt))
            (sumFin (fun i => QuadForm4.smul (ext3 c u i) (secondPerfectRays (triad3 i)).castInt))) := by
    intro a b c u
    have ht1 : sumFin (fun i => (secondPerfectRays (triad1 i)).castInt (R := K)) = centralForm.castInt := by
      rw [← castInt_sumFin, triality_sums.1]
    have hs0 : QuadForm4.smul (u 0) (centralForm.castInt (R := K)) =
        sumFin (fun i => QuadForm4.smul (u 0) (secondPerfectRays (triad1 i)).castInt) := by
      rw [← ht1, smul_sumFin]
    rw [sum_triad_split (fun i => QuadForm4.smul (u 0) (secondPerfectRays (triad1 i)).castInt) a] at hs0
    rw [sum_triad_split (fun i => QuadForm4.smul (u 0 + ext1 a u i) (secondPerfectRays (triad1 i)).castInt) a]
    rw [sum_triad_split (fun i => QuadForm4.smul (ext2 b u i) (secondPerfectRays (triad2 i)).castInt) b]
    rw [sum_triad_split (fun i => QuadForm4.smul (ext3 c u i) (secondPerfectRays (triad3 i)).castInt) c]
    rw [h1_a, h1_0, h1_1, h1_2, h2_b, h2_0, h2_1, h2_2, h3_c, h3_0, h3_1, h3_2]
    have hLHS : sumFin (fun k => QuadForm4.smul (u k) (subdivConeRays a b c k).castInt) =
        QuadForm4.add (QuadForm4.smul (u 0) centralForm.castInt)
          (QuadForm4.add
            (QuadForm4.add (QuadForm4.smul (u 1) (secondPerfectRays (triad1 (skip4 a 0))).castInt)
              (QuadForm4.add (QuadForm4.smul (u 2) (secondPerfectRays (triad1 (skip4 a 1))).castInt)
                (QuadForm4.smul (u 3) (secondPerfectRays (triad1 (skip4 a 2))).castInt)))
            (QuadForm4.add
              (QuadForm4.add (QuadForm4.smul (u 4) (secondPerfectRays (triad2 (skip4 b 0))).castInt)
                (QuadForm4.add (QuadForm4.smul (u 5) (secondPerfectRays (triad2 (skip4 b 1))).castInt)
                  (QuadForm4.smul (u 6) (secondPerfectRays (triad2 (skip4 b 2))).castInt)))
              (QuadForm4.add (QuadForm4.smul (u 7) (secondPerfectRays (triad3 (skip4 c 0))).castInt)
                (QuadForm4.add (QuadForm4.smul (u 8) (secondPerfectRays (triad3 (skip4 c 1))).castInt)
                  (QuadForm4.smul (u 9) (secondPerfectRays (triad3 (skip4 c 2))).castInt))))) := by
      apply quadForm4_ext <;>
        simp [sumFin, subdivConeRays, QuadForm4.smul, QuadForm4.add, QuadForm4.zero] <;> ring
    rw [hLHS, hs0]
    apply quadForm4_ext <;> simp [QuadForm4.smul, QuadForm4.add] <;> ring
  have hd_zero : sumFin (fun i => QuadForm4.smul (d i) (secondPerfectRays i).castInt) = QuadForm4.zero := by
    rw [sumFin12_by_triads]
    have hd1 : ∀ i, d (triad1 i) = (coeff 0 + ext1 a coeff i) - (coeff' 0 + ext1 a' coeff' i) :=
      fun i => by fin_cases i <;> rfl
    have hd2 : ∀ i, d (triad2 i) = ext2 b coeff i - ext2 b' coeff' i :=
      fun i => by fin_cases i <;> rfl
    have hd3 : ∀ i, d (triad3 i) = ext3 c coeff i - ext3 c' coeff' i :=
      fun i => by fin_cases i <;> rfl
    simp only [hd1, hd2, hd3]
    rw [hexpand a b c coeff, hexpand a' b' c' coeff'] at heq
    apply quadForm4_ext
    · have h := congrArg QuadForm4.a11 heq
      simp only [sumFin, QuadForm4.smul, QuadForm4.add, QuadForm4.zero] at h ⊢
      calc _ = (_ - _) := by ring
        _ = 0 := sub_eq_zero.mpr h
    · have h := congrArg QuadForm4.a22 heq
      simp only [sumFin, QuadForm4.smul, QuadForm4.add, QuadForm4.zero] at h ⊢
      calc _ = (_ - _) := by ring
        _ = 0 := sub_eq_zero.mpr h
    · have h := congrArg QuadForm4.a33 heq
      simp only [sumFin, QuadForm4.smul, QuadForm4.add, QuadForm4.zero] at h ⊢
      calc _ = (_ - _) := by ring
        _ = 0 := sub_eq_zero.mpr h
    · have h := congrArg QuadForm4.a44 heq
      simp only [sumFin, QuadForm4.smul, QuadForm4.add, QuadForm4.zero] at h ⊢
      calc _ = (_ - _) := by ring
        _ = 0 := sub_eq_zero.mpr h
    · have h := congrArg QuadForm4.a12 heq
      simp only [sumFin, QuadForm4.smul, QuadForm4.add, QuadForm4.zero] at h ⊢
      calc _ = (_ - _) := by ring
        _ = 0 := sub_eq_zero.mpr h
    · have h := congrArg QuadForm4.a13 heq
      simp only [sumFin, QuadForm4.smul, QuadForm4.add, QuadForm4.zero] at h ⊢
      calc _ = (_ - _) := by ring
        _ = 0 := sub_eq_zero.mpr h
    · have h := congrArg QuadForm4.a14 heq
      simp only [sumFin, QuadForm4.smul, QuadForm4.add, QuadForm4.zero] at h ⊢
      calc _ = (_ - _) := by ring
        _ = 0 := sub_eq_zero.mpr h
    · have h := congrArg QuadForm4.a23 heq
      simp only [sumFin, QuadForm4.smul, QuadForm4.add, QuadForm4.zero] at h ⊢
      calc _ = (_ - _) := by ring
        _ = 0 := sub_eq_zero.mpr h
    · have h := congrArg QuadForm4.a24 heq
      simp only [sumFin, QuadForm4.smul, QuadForm4.add, QuadForm4.zero] at h ⊢
      calc _ = (_ - _) := by ring
        _ = 0 := sub_eq_zero.mpr h
    · have h := congrArg QuadForm4.a34 heq
      simp only [sumFin, QuadForm4.smul, QuadForm4.add, QuadForm4.zero] at h ⊢
      calc _ = (_ - _) := by ring
        _ = 0 := sub_eq_zero.mpr h
  rcases secondPerfect_nullspace d hd_zero with ⟨hn1, hn2, hn3, _⟩
  have hc1_eq : ext1 a coeff a' = 0 := by
    have ha1 := hn1 a
    have ha2 := hn1 a'
    have hdiff : ext1 a coeff a - ext1 a' coeff' a = ext1 a coeff a' - ext1 a' coeff' a' := by
      have hda : d (triad1 a) = (coeff 0 + ext1 a coeff a) - (coeff' 0 + ext1 a' coeff' a) := by
        fin_cases a <;> rfl
      have hda' : d (triad1 a') = (coeff 0 + ext1 a coeff a') - (coeff' 0 + ext1 a' coeff' a') := by
        fin_cases a' <;> rfl
      have he : (coeff 0 + ext1 a coeff a) - (coeff' 0 + ext1 a' coeff' a) =
          (coeff 0 + ext1 a coeff a') - (coeff' 0 + ext1 a' coeff' a') := by
        rw [← hda, ← hda', ha1, ha2]
      calc ext1 a coeff a - ext1 a' coeff' a
          = ((coeff 0 + ext1 a coeff a) - (coeff' 0 + ext1 a' coeff' a)) - (coeff 0 - coeff' 0) := by ring
        _ = ((coeff 0 + ext1 a coeff a') - (coeff' 0 + ext1 a' coeff' a')) - (coeff 0 - coeff' 0) := by rw [he]
        _ = ext1 a coeff a' - ext1 a' coeff' a' := by ring
    rw [h1_a, h1_a, zero_sub, sub_zero] at hdiff
    have hle : ext1 a coeff a' ≤ 0 := by
      rw [← hdiff]
      exact neg_nonpos.mpr (hnn1 a' coeff' hcn' a)
    exact le_antisymm hle (hnn1 a coeff hcn a')
  have hc2_eq : ext2 b coeff b' = 0 := by
    have hb1 := hn2 b
    have hb2 := hn2 b'
    have hdb : d (triad2 b) = ext2 b coeff b - ext2 b' coeff' b := by fin_cases b <;> rfl
    have hdb' : d (triad2 b') = ext2 b coeff b' - ext2 b' coeff' b' := by fin_cases b' <;> rfl
    have hdiff : ext2 b coeff b - ext2 b' coeff' b = ext2 b coeff b' - ext2 b' coeff' b' := by
      rw [← hdb, ← hdb', hb1, hb2]
    rw [h2_b, h2_b, zero_sub, sub_zero] at hdiff
    have hle : ext2 b coeff b' ≤ 0 := by
      rw [← hdiff]
      exact neg_nonpos.mpr (hnn2 b' coeff' hcn' b)
    exact le_antisymm hle (hnn2 b coeff hcn b')
  have hc3_eq : ext3 c coeff c' = 0 := by
    have hc1 := hn3 c
    have hc2 := hn3 c'
    have hdc : d (triad3 c) = ext3 c coeff c - ext3 c' coeff' c := by fin_cases c <;> rfl
    have hdc' : d (triad3 c') = ext3 c coeff c' - ext3 c' coeff' c' := by fin_cases c' <;> rfl
    have hdiff : ext3 c coeff c - ext3 c' coeff' c = ext3 c coeff c' - ext3 c' coeff' c' := by
      rw [← hdc, ← hdc', hc1, hc2]
    rw [h3_c, h3_c, zero_sub, sub_zero] at hdiff
    have hle : ext3 c coeff c' ≤ 0 := by
      rw [← hdiff]
      exact neg_nonpos.mpr (hnn3 c' coeff' hcn' c)
    exact le_antisymm hle (hnn3 c coeff hcn c')
  intro i hnot
  have hskip_mem : ∀ (x y : Fin 4) (p : Fin 4), p ≠ y →
      p = skip4 y 0 ∨ p = skip4 y 1 ∨ p = skip4 y 2 := by
    intro x y p hp
    fin_cases y <;> fin_cases p <;> simp [skip4] at hp ⊢
  fin_cases i
  · exact (hnot 0 rfl).elim
  · have hne : skip4 a 0 = a' := by
      by_contra h
      rcases hskip_mem a a' (skip4 a 0) h with h0 | h1 | h2
      · exact hnot 1 (by simp [subdivConeRays, h0])
      · exact hnot 2 (by simp [subdivConeRays, h1])
      · exact hnot 3 (by simp [subdivConeRays, h2])
    change coeff 1 = 0
    rw [← h1_0 a coeff, hne]; exact hc1_eq
  · have hne : skip4 a 1 = a' := by
      by_contra h
      rcases hskip_mem a a' (skip4 a 1) h with h0 | h1 | h2
      · exact hnot 1 (by simp [subdivConeRays, h0])
      · exact hnot 2 (by simp [subdivConeRays, h1])
      · exact hnot 3 (by simp [subdivConeRays, h2])
    change coeff 2 = 0
    rw [← h1_1 a coeff, hne]; exact hc1_eq
  · have hne : skip4 a 2 = a' := by
      by_contra h
      rcases hskip_mem a a' (skip4 a 2) h with h0 | h1 | h2
      · exact hnot 1 (by simp [subdivConeRays, h0])
      · exact hnot 2 (by simp [subdivConeRays, h1])
      · exact hnot 3 (by simp [subdivConeRays, h2])
    change coeff 3 = 0
    rw [← h1_2 a coeff, hne]; exact hc1_eq
  · have hne : skip4 b 0 = b' := by
      by_contra h
      rcases hskip_mem b b' (skip4 b 0) h with h0 | h1 | h2
      · exact hnot 4 (by simp [subdivConeRays, h0])
      · exact hnot 5 (by simp [subdivConeRays, h1])
      · exact hnot 6 (by simp [subdivConeRays, h2])
    change coeff 4 = 0
    rw [← h2_0 b coeff, hne]; exact hc2_eq
  · have hne : skip4 b 1 = b' := by
      by_contra h
      rcases hskip_mem b b' (skip4 b 1) h with h0 | h1 | h2
      · exact hnot 4 (by simp [subdivConeRays, h0])
      · exact hnot 5 (by simp [subdivConeRays, h1])
      · exact hnot 6 (by simp [subdivConeRays, h2])
    change coeff 5 = 0
    rw [← h2_1 b coeff, hne]; exact hc2_eq
  · have hne : skip4 b 2 = b' := by
      by_contra h
      rcases hskip_mem b b' (skip4 b 2) h with h0 | h1 | h2
      · exact hnot 4 (by simp [subdivConeRays, h0])
      · exact hnot 5 (by simp [subdivConeRays, h1])
      · exact hnot 6 (by simp [subdivConeRays, h2])
    change coeff 6 = 0
    rw [← h2_2 b coeff, hne]; exact hc2_eq
  · have hne : skip4 c 0 = c' := by
      by_contra h
      rcases hskip_mem c c' (skip4 c 0) h with h0 | h1 | h2
      · exact hnot 7 (by simp [subdivConeRays, h0])
      · exact hnot 8 (by simp [subdivConeRays, h1])
      · exact hnot 9 (by simp [subdivConeRays, h2])
    change coeff 7 = 0
    rw [← h3_0 c coeff, hne]; exact hc3_eq
  · have hne : skip4 c 1 = c' := by
      by_contra h
      rcases hskip_mem c c' (skip4 c 1) h with h0 | h1 | h2
      · exact hnot 7 (by simp [subdivConeRays, h0])
      · exact hnot 8 (by simp [subdivConeRays, h1])
      · exact hnot 9 (by simp [subdivConeRays, h2])
    change coeff 8 = 0
    rw [← h3_1 c coeff, hne]; exact hc3_eq
  · have hne : skip4 c 2 = c' := by
      by_contra h
      rcases hskip_mem c c' (skip4 c 2) h with h0 | h1 | h2
      · exact hnot 7 (by simp [subdivConeRays, h0])
      · exact hnot 8 (by simp [subdivConeRays, h1])
      · exact hnot 9 (by simp [subdivConeRays, h2])
    change coeff 9 = 0
    rw [← h3_2 c coeff, hne]; exact hc3_eq

/-! ### Part 5: Pairwise $\operatorname{GL}_4(\mathbb{Z})$-inequivalence of $\Pi_1(4)$, $\sigma_{\mathrm{II}}$, $\sigma_{\mathrm{III}}$ -/

private lemma qf_smul_zero {K : Type 0} [CommRing K] (Q : QuadForm4 K) :
    QuadForm4.smul (0 : K) Q = QuadForm4.zero := by
  apply quadForm4_ext <;> simp only [QuadForm4.smul, QuadForm4.zero, zero_mul]

private lemma qf_smul_one {K : Type 0} [CommRing K] (Q : QuadForm4 K) :
    QuadForm4.smul (1 : K) Q = Q := by
  apply quadForm4_ext <;> simp only [QuadForm4.smul, one_mul]

private lemma qf_add_zero {K : Type 0} [CommRing K] (Q : QuadForm4 K) :
    QuadForm4.add Q QuadForm4.zero = Q := by
  apply quadForm4_ext <;> simp only [QuadForm4.add, QuadForm4.zero, add_zero]

private lemma qf_zero_add {K : Type 0} [CommRing K] (Q : QuadForm4 K) :
    QuadForm4.add QuadForm4.zero Q = Q := by
  apply quadForm4_ext <;> simp only [QuadForm4.add, QuadForm4.zero, zero_add]

private lemma sumFin_unit_10 {K : Type 0} [CommRing K] (f : Fin 10 → QuadForm4 K) (i : Fin 10) :
    sumFin (fun j => QuadForm4.smul (if j = i then (1 : K) else 0) (f j)) = f i := by
  rw [sumFin10_expand]
  fin_cases i <;> simp [qf_smul_zero, qf_smul_one, qf_add_zero, qf_zero_add]

private lemma sumFin10_add {R : Type 0} [CommRing R] (f g : Fin 10 → QuadForm4 R) :
    QuadForm4.add (sumFin f) (sumFin g) = sumFin (fun i => QuadForm4.add (f i) (g i)) := by
  rw [sumFin10_expand, sumFin10_expand, sumFin10_expand]
  apply quadForm4_ext <;> simp only [QuadForm4.add, QuadForm4.zero] <;> ring

private lemma sumFin10_smul {R : Type 0} [CommRing R] (c : R) (f : Fin 10 → QuadForm4 R) :
    QuadForm4.smul c (sumFin f) = sumFin (fun i => QuadForm4.smul c (f i)) := by
  rw [sumFin10_expand, sumFin10_expand]
  apply quadForm4_ext <;> simp only [QuadForm4.smul, QuadForm4.add, QuadForm4.zero] <;> ring

private lemma linIndep_of_unimodular {K : Type 0} [CommRing K]
    {rays : Fin 10 → QuadForm4 ℤ} (hu : IsUnimodularBasis rays) :
    ∀ c : Fin 10 → K,
      sumFin (fun i => QuadForm4.smul (c i) (rays i).castInt) = QuadForm4.zero →
      ∀ i : Fin 10, c i = 0 := by
  -- Use the 10 standard unit basis forms E_0 .. E_9 of QuadForm4 ℤ to construct the left-inverse!
  let eBasis (m : Fin 10) : QuadForm4 ℤ :=
    match m.val with
    | 0 => ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
    | 1 => ⟨0, 1, 0, 0, 0, 0, 0, 0, 0, 0⟩
    | 2 => ⟨0, 0, 1, 0, 0, 0, 0, 0, 0, 0⟩
    | 3 => ⟨0, 0, 0, 1, 0, 0, 0, 0, 0, 0⟩
    | 4 => ⟨0, 0, 0, 0, 1, 0, 0, 0, 0, 0⟩
    | 5 => ⟨0, 0, 0, 0, 0, 1, 0, 0, 0, 0⟩
    | 6 => ⟨0, 0, 0, 0, 0, 0, 1, 0, 0, 0⟩
    | 7 => ⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 0⟩
    | 8 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 1, 0⟩
    | _ => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 1⟩
  let coord (Q : QuadForm4 ℤ) (m : Fin 10) : ℤ :=
    match m.val with
    | 0 => Q.a11 | 1 => Q.a22 | 2 => Q.a33 | 3 => Q.a44 | 4 => Q.a12
    | 5 => Q.a13 | 6 => Q.a14 | 7 => Q.a23 | 8 => Q.a24 | _ => Q.a34
  -- Pull out the 10 integer vectors via Exists.elim (into Prop, ZERO Classical.choice!)
  rcases hu (eBasis 0) with ⟨w0, hw0, h0u⟩
  rcases hu (eBasis 1) with ⟨w1, hw1, _⟩
  rcases hu (eBasis 2) with ⟨w2, hw2, _⟩
  rcases hu (eBasis 3) with ⟨w3, hw3, _⟩
  rcases hu (eBasis 4) with ⟨w4, hw4, _⟩
  rcases hu (eBasis 5) with ⟨w5, hw5, _⟩
  rcases hu (eBasis 6) with ⟨w6, hw6, _⟩
  rcases hu (eBasis 7) with ⟨w7, hw7, _⟩
  rcases hu (eBasis 8) with ⟨w8, hw8, _⟩
  rcases hu (eBasis 9) with ⟨w9, hw9, _⟩
  let W (m : Fin 10) : Fin 10 → ℤ :=
    match m.val with
    | 0 => w0 | 1 => w1 | 2 => w2 | 3 => w3 | 4 => w4
    | 5 => w5 | 6 => w6 | 7 => w7 | 8 => w8 | _ => w9
  have hW : ∀ m : Fin 10, eBasis m = sumFin (fun i => QuadForm4.smul (W m i) (rays i)) := by
    intro m; fin_cases m <;> assumption
  -- For any j : Fin 10, rays j = sum_m (coord (rays j) m) • eBasis m = sum_i (sum_m coord (rays j) m * W m i) • rays i
  have hinv_id : ∀ j i : Fin 10,
      coord (rays j) 0 * W 0 i + coord (rays j) 1 * W 1 i + coord (rays j) 2 * W 2 i +
      coord (rays j) 3 * W 3 i + coord (rays j) 4 * W 4 i + coord (rays j) 5 * W 5 i +
      coord (rays j) 6 * W 6 i + coord (rays j) 7 * W 7 i + coord (rays j) 8 * W 8 i +
      coord (rays j) 9 * W 9 i = if i = j then 1 else 0 := by
    intro j
    let d : Fin 10 → ℤ := fun i =>
      coord (rays j) 0 * W 0 i + coord (rays j) 1 * W 1 i + coord (rays j) 2 * W 2 i +
      coord (rays j) 3 * W 3 i + coord (rays j) 4 * W 4 i + coord (rays j) 5 * W 5 i +
      coord (rays j) 6 * W 6 i + coord (rays j) 7 * W 7 i + coord (rays j) 8 * W 8 i +
      coord (rays j) 9 * W 9 i
    have hdeq : rays j = sumFin (fun i => QuadForm4.smul (d i) (rays i)) := by
      have hdecomp : rays j =
          QuadForm4.add (QuadForm4.smul (coord (rays j) 0) (eBasis 0))
          (QuadForm4.add (QuadForm4.smul (coord (rays j) 1) (eBasis 1))
          (QuadForm4.add (QuadForm4.smul (coord (rays j) 2) (eBasis 2))
          (QuadForm4.add (QuadForm4.smul (coord (rays j) 3) (eBasis 3))
          (QuadForm4.add (QuadForm4.smul (coord (rays j) 4) (eBasis 4))
          (QuadForm4.add (QuadForm4.smul (coord (rays j) 5) (eBasis 5))
          (QuadForm4.add (QuadForm4.smul (coord (rays j) 6) (eBasis 6))
          (QuadForm4.add (QuadForm4.smul (coord (rays j) 7) (eBasis 7))
          (QuadForm4.add (QuadForm4.smul (coord (rays j) 8) (eBasis 8))
            (QuadForm4.smul (coord (rays j) 9) (eBasis 9)))))))))) := by
        apply quadForm4_ext <;> simp [coord, eBasis, QuadForm4.smul, QuadForm4.add]
      rw [hdecomp, hW 0, hW 1, hW 2, hW 3, hW 4, hW 5, hW 6, hW 7, hW 8, hW 9]
      simp only [sumFin10_smul, sumFin10_add]
      congr 1; funext i
      apply quadForm4_ext <;> simp only [d, QuadForm4.smul, QuadForm4.add] <;> ring
    have hstd : rays j = sumFin (fun i => QuadForm4.smul (if i = j then (1 : ℤ) else 0) (rays i)) :=
      (sumFin_unit_10 rays j).symm
    rcases hu (rays j) with ⟨u, _, hun⟩
    have hd_u := hun d hdeq
    have hs_u := hun (fun i => if i = j then 1 else 0) hstd
    intro i
    exact congrFun (hd_u.trans hs_u.symm) i
  intro c hc i
  have hcoord_zero : ∀ m : Fin 10,
      c 0 * (coord (rays 0) m : K) + c 1 * (coord (rays 1) m : K) + c 2 * (coord (rays 2) m : K) +
      c 3 * (coord (rays 3) m : K) + c 4 * (coord (rays 4) m : K) + c 5 * (coord (rays 5) m : K) +
      c 6 * (coord (rays 6) m : K) + c 7 * (coord (rays 7) m : K) + c 8 * (coord (rays 8) m : K) +
      c 9 * (coord (rays 9) m : K) = 0 := by
    intro m
    fin_cases m
    · have h := congrArg QuadForm4.a11 hc
      rw [sumFin10_expand] at h
      simp only [QuadForm4.smul, QuadForm4.add, QuadForm4.zero, QuadForm4.castInt, zero_add] at h
      exact h
    · have h := congrArg QuadForm4.a22 hc
      rw [sumFin10_expand] at h
      simp only [QuadForm4.smul, QuadForm4.add, QuadForm4.zero, QuadForm4.castInt, zero_add] at h
      exact h
    · have h := congrArg QuadForm4.a33 hc
      rw [sumFin10_expand] at h
      simp only [QuadForm4.smul, QuadForm4.add, QuadForm4.zero, QuadForm4.castInt, zero_add] at h
      exact h
    · have h := congrArg QuadForm4.a44 hc
      rw [sumFin10_expand] at h
      simp only [QuadForm4.smul, QuadForm4.add, QuadForm4.zero, QuadForm4.castInt, zero_add] at h
      exact h
    · have h := congrArg QuadForm4.a12 hc
      rw [sumFin10_expand] at h
      simp only [QuadForm4.smul, QuadForm4.add, QuadForm4.zero, QuadForm4.castInt, zero_add] at h
      exact h
    · have h := congrArg QuadForm4.a13 hc
      rw [sumFin10_expand] at h
      simp only [QuadForm4.smul, QuadForm4.add, QuadForm4.zero, QuadForm4.castInt, zero_add] at h
      exact h
    · have h := congrArg QuadForm4.a14 hc
      rw [sumFin10_expand] at h
      simp only [QuadForm4.smul, QuadForm4.add, QuadForm4.zero, QuadForm4.castInt, zero_add] at h
      exact h
    · have h := congrArg QuadForm4.a23 hc
      rw [sumFin10_expand] at h
      simp only [QuadForm4.smul, QuadForm4.add, QuadForm4.zero, QuadForm4.castInt, zero_add] at h
      exact h
    · have h := congrArg QuadForm4.a24 hc
      rw [sumFin10_expand] at h
      simp only [QuadForm4.smul, QuadForm4.add, QuadForm4.zero, QuadForm4.castInt, zero_add] at h
      exact h
    · have h := congrArg QuadForm4.a34 hc
      rw [sumFin10_expand] at h
      simp only [QuadForm4.smul, QuadForm4.add, QuadForm4.zero, QuadForm4.castInt, zero_add] at h
      exact h
  have hcast_id : ∀ j : Fin 10,
      (coord (rays j) 0 : K) * (W 0 i : K) + (coord (rays j) 1 : K) * (W 1 i : K) +
      (coord (rays j) 2 : K) * (W 2 i : K) + (coord (rays j) 3 : K) * (W 3 i : K) +
      (coord (rays j) 4 : K) * (W 4 i : K) + (coord (rays j) 5 : K) * (W 5 i : K) +
      (coord (rays j) 6 : K) * (W 6 i : K) + (coord (rays j) 7 : K) * (W 7 i : K) +
      (coord (rays j) 8 : K) * (W 8 i : K) + (coord (rays j) 9 : K) * (W 9 i : K) =
        if i = j then (1 : K) else (0 : K) := by
    intro j
    have h := congrArg (Int.cast (R := K)) (hinv_id j i)
    simp only [Int.cast_add, Int.cast_mul, apply_ite (Int.cast (R := K)), Int.cast_one, Int.cast_zero] at h
    exact h
  have hcomb :
      (c 0 * (coord (rays 0) 0 : K) + c 1 * (coord (rays 1) 0 : K) + c 2 * (coord (rays 2) 0 : K) +
       c 3 * (coord (rays 3) 0 : K) + c 4 * (coord (rays 4) 0 : K) + c 5 * (coord (rays 5) 0 : K) +
       c 6 * (coord (rays 6) 0 : K) + c 7 * (coord (rays 7) 0 : K) + c 8 * (coord (rays 8) 0 : K) +
       c 9 * (coord (rays 9) 0 : K)) * (W 0 i : K) +
      (c 0 * (coord (rays 0) 1 : K) + c 1 * (coord (rays 1) 1 : K) + c 2 * (coord (rays 2) 1 : K) +
       c 3 * (coord (rays 3) 1 : K) + c 4 * (coord (rays 4) 1 : K) + c 5 * (coord (rays 5) 1 : K) +
       c 6 * (coord (rays 6) 1 : K) + c 7 * (coord (rays 7) 1 : K) + c 8 * (coord (rays 8) 1 : K) +
       c 9 * (coord (rays 9) 1 : K)) * (W 1 i : K) +
      (c 0 * (coord (rays 0) 2 : K) + c 1 * (coord (rays 1) 2 : K) + c 2 * (coord (rays 2) 2 : K) +
       c 3 * (coord (rays 3) 2 : K) + c 4 * (coord (rays 4) 2 : K) + c 5 * (coord (rays 5) 2 : K) +
       c 6 * (coord (rays 6) 2 : K) + c 7 * (coord (rays 7) 2 : K) + c 8 * (coord (rays 8) 2 : K) +
       c 9 * (coord (rays 9) 2 : K)) * (W 2 i : K) +
      (c 0 * (coord (rays 0) 3 : K) + c 1 * (coord (rays 1) 3 : K) + c 2 * (coord (rays 2) 3 : K) +
       c 3 * (coord (rays 3) 3 : K) + c 4 * (coord (rays 4) 3 : K) + c 5 * (coord (rays 5) 3 : K) +
       c 6 * (coord (rays 6) 3 : K) + c 7 * (coord (rays 7) 3 : K) + c 8 * (coord (rays 8) 3 : K) +
       c 9 * (coord (rays 9) 3 : K)) * (W 3 i : K) +
      (c 0 * (coord (rays 0) 4 : K) + c 1 * (coord (rays 1) 4 : K) + c 2 * (coord (rays 2) 4 : K) +
       c 3 * (coord (rays 3) 4 : K) + c 4 * (coord (rays 4) 4 : K) + c 5 * (coord (rays 5) 4 : K) +
       c 6 * (coord (rays 6) 4 : K) + c 7 * (coord (rays 7) 4 : K) + c 8 * (coord (rays 8) 4 : K) +
       c 9 * (coord (rays 9) 4 : K)) * (W 4 i : K) +
      (c 0 * (coord (rays 0) 5 : K) + c 1 * (coord (rays 1) 5 : K) + c 2 * (coord (rays 2) 5 : K) +
       c 3 * (coord (rays 3) 5 : K) + c 4 * (coord (rays 4) 5 : K) + c 5 * (coord (rays 5) 5 : K) +
       c 6 * (coord (rays 6) 5 : K) + c 7 * (coord (rays 7) 5 : K) + c 8 * (coord (rays 8) 5 : K) +
       c 9 * (coord (rays 9) 5 : K)) * (W 5 i : K) +
      (c 0 * (coord (rays 0) 6 : K) + c 1 * (coord (rays 1) 6 : K) + c 2 * (coord (rays 2) 6 : K) +
       c 3 * (coord (rays 3) 6 : K) + c 4 * (coord (rays 4) 6 : K) + c 5 * (coord (rays 5) 6 : K) +
       c 6 * (coord (rays 6) 6 : K) + c 7 * (coord (rays 7) 6 : K) + c 8 * (coord (rays 8) 6 : K) +
       c 9 * (coord (rays 9) 6 : K)) * (W 6 i : K) +
      (c 0 * (coord (rays 0) 7 : K) + c 1 * (coord (rays 1) 7 : K) + c 2 * (coord (rays 2) 7 : K) +
       c 3 * (coord (rays 3) 7 : K) + c 4 * (coord (rays 4) 7 : K) + c 5 * (coord (rays 5) 7 : K) +
       c 6 * (coord (rays 6) 7 : K) + c 7 * (coord (rays 7) 7 : K) + c 8 * (coord (rays 8) 7 : K) +
       c 9 * (coord (rays 9) 7 : K)) * (W 7 i : K) +
      (c 0 * (coord (rays 0) 8 : K) + c 1 * (coord (rays 1) 8 : K) + c 2 * (coord (rays 2) 8 : K) +
       c 3 * (coord (rays 3) 8 : K) + c 4 * (coord (rays 4) 8 : K) + c 5 * (coord (rays 5) 8 : K) +
       c 6 * (coord (rays 6) 8 : K) + c 7 * (coord (rays 7) 8 : K) + c 8 * (coord (rays 8) 8 : K) +
       c 9 * (coord (rays 9) 8 : K)) * (W 8 i : K) +
      (c 0 * (coord (rays 0) 9 : K) + c 1 * (coord (rays 1) 9 : K) + c 2 * (coord (rays 2) 9 : K) +
       c 3 * (coord (rays 3) 9 : K) + c 4 * (coord (rays 4) 9 : K) + c 5 * (coord (rays 5) 9 : K) +
       c 6 * (coord (rays 6) 9 : K) + c 7 * (coord (rays 7) 9 : K) + c 8 * (coord (rays 8) 9 : K) +
       c 9 * (coord (rays 9) 9 : K)) * (W 9 i : K) = 0 := by
    rw [hcoord_zero 0, hcoord_zero 1, hcoord_zero 2, hcoord_zero 3, hcoord_zero 4,
        hcoord_zero 5, hcoord_zero 6, hcoord_zero 7, hcoord_zero 8, hcoord_zero 9]; ring
  have hsum10 : ∀ (a : Fin 10 → Fin 10 → K) (w : Fin 10 → K),
      (c 0 * a 0 0 + c 1 * a 1 0 + c 2 * a 2 0 + c 3 * a 3 0 + c 4 * a 4 0 +
       c 5 * a 5 0 + c 6 * a 6 0 + c 7 * a 7 0 + c 8 * a 8 0 + c 9 * a 9 0) * w 0 +
      (c 0 * a 0 1 + c 1 * a 1 1 + c 2 * a 2 1 + c 3 * a 3 1 + c 4 * a 4 1 +
       c 5 * a 5 1 + c 6 * a 6 1 + c 7 * a 7 1 + c 8 * a 8 1 + c 9 * a 9 1) * w 1 +
      (c 0 * a 0 2 + c 1 * a 1 2 + c 2 * a 2 2 + c 3 * a 3 2 + c 4 * a 4 2 +
       c 5 * a 5 2 + c 6 * a 6 2 + c 7 * a 7 2 + c 8 * a 8 2 + c 9 * a 9 2) * w 2 +
      (c 0 * a 0 3 + c 1 * a 1 3 + c 2 * a 2 3 + c 3 * a 3 3 + c 4 * a 4 3 +
       c 5 * a 5 3 + c 6 * a 6 3 + c 7 * a 7 3 + c 8 * a 8 3 + c 9 * a 9 3) * w 3 +
      (c 0 * a 0 4 + c 1 * a 1 4 + c 2 * a 2 4 + c 3 * a 3 4 + c 4 * a 4 4 +
       c 5 * a 5 4 + c 6 * a 6 4 + c 7 * a 7 4 + c 8 * a 8 4 + c 9 * a 9 4) * w 4 +
      (c 0 * a 0 5 + c 1 * a 1 5 + c 2 * a 2 5 + c 3 * a 3 5 + c 4 * a 4 5 +
       c 5 * a 5 5 + c 6 * a 6 5 + c 7 * a 7 5 + c 8 * a 8 5 + c 9 * a 9 5) * w 5 +
      (c 0 * a 0 6 + c 1 * a 1 6 + c 2 * a 2 6 + c 3 * a 3 6 + c 4 * a 4 6 +
       c 5 * a 5 6 + c 6 * a 6 6 + c 7 * a 7 6 + c 8 * a 8 6 + c 9 * a 9 6) * w 6 +
      (c 0 * a 0 7 + c 1 * a 1 7 + c 2 * a 2 7 + c 3 * a 3 7 + c 4 * a 4 7 +
       c 5 * a 5 7 + c 6 * a 6 7 + c 7 * a 7 7 + c 8 * a 8 7 + c 9 * a 9 7) * w 7 +
      (c 0 * a 0 8 + c 1 * a 1 8 + c 2 * a 2 8 + c 3 * a 3 8 + c 4 * a 4 8 +
       c 5 * a 5 8 + c 6 * a 6 8 + c 7 * a 7 8 + c 8 * a 8 8 + c 9 * a 9 8) * w 8 +
      (c 0 * a 0 9 + c 1 * a 1 9 + c 2 * a 2 9 + c 3 * a 3 9 + c 4 * a 4 9 +
       c 5 * a 5 9 + c 6 * a 6 9 + c 7 * a 7 9 + c 8 * a 8 9 + c 9 * a 9 9) * w 9 =
      c 0 * (a 0 0 * w 0 + a 0 1 * w 1 + a 0 2 * w 2 + a 0 3 * w 3 + a 0 4 * w 4 +
             a 0 5 * w 5 + a 0 6 * w 6 + a 0 7 * w 7 + a 0 8 * w 8 + a 0 9 * w 9) +
      c 1 * (a 1 0 * w 0 + a 1 1 * w 1 + a 1 2 * w 2 + a 1 3 * w 3 + a 1 4 * w 4 +
             a 1 5 * w 5 + a 1 6 * w 6 + a 1 7 * w 7 + a 1 8 * w 8 + a 1 9 * w 9) +
      c 2 * (a 2 0 * w 0 + a 2 1 * w 1 + a 2 2 * w 2 + a 2 3 * w 3 + a 2 4 * w 4 +
             a 2 5 * w 5 + a 2 6 * w 6 + a 2 7 * w 7 + a 2 8 * w 8 + a 2 9 * w 9) +
      c 3 * (a 3 0 * w 0 + a 3 1 * w 1 + a 3 2 * w 2 + a 3 3 * w 3 + a 3 4 * w 4 +
             a 3 5 * w 5 + a 3 6 * w 6 + a 3 7 * w 7 + a 3 8 * w 8 + a 3 9 * w 9) +
      c 4 * (a 4 0 * w 0 + a 4 1 * w 1 + a 4 2 * w 2 + a 4 3 * w 3 + a 4 4 * w 4 +
             a 4 5 * w 5 + a 4 6 * w 6 + a 4 7 * w 7 + a 4 8 * w 8 + a 4 9 * w 9) +
      c 5 * (a 5 0 * w 0 + a 5 1 * w 1 + a 5 2 * w 2 + a 5 3 * w 3 + a 5 4 * w 4 +
             a 5 5 * w 5 + a 5 6 * w 6 + a 5 7 * w 7 + a 5 8 * w 8 + a 5 9 * w 9) +
      c 6 * (a 6 0 * w 0 + a 6 1 * w 1 + a 6 2 * w 2 + a 6 3 * w 3 + a 6 4 * w 4 +
             a 6 5 * w 5 + a 6 6 * w 6 + a 6 7 * w 7 + a 6 8 * w 8 + a 6 9 * w 9) +
      c 7 * (a 7 0 * w 0 + a 7 1 * w 1 + a 7 2 * w 2 + a 7 3 * w 3 + a 7 4 * w 4 +
             a 7 5 * w 5 + a 7 6 * w 6 + a 7 7 * w 7 + a 7 8 * w 8 + a 7 9 * w 9) +
      c 8 * (a 8 0 * w 0 + a 8 1 * w 1 + a 8 2 * w 2 + a 8 3 * w 3 + a 8 4 * w 4 +
             a 8 5 * w 5 + a 8 6 * w 6 + a 8 7 * w 7 + a 8 8 * w 8 + a 8 9 * w 9) +
      c 9 * (a 9 0 * w 0 + a 9 1 * w 1 + a 9 2 * w 2 + a 9 3 * w 3 + a 9 4 * w 4 +
             a 9 5 * w 5 + a 9 6 * w 6 + a 9 7 * w 7 + a 9 8 * w 8 + a 9 9 * w 9) := by
    intro a w; simp only [add_mul, mul_add, mul_assoc]; ac_rfl
  have hre := hsum10 (fun j m => (coord (rays j) m : K)) (fun m => (W m i : K))
  rw [hre, hcast_id 0, hcast_id 1, hcast_id 2, hcast_id 3, hcast_id 4,
      hcast_id 5, hcast_id 6, hcast_id 7, hcast_id 8, hcast_id 9] at hcomb
  fin_cases i <;> simp at hcomb <;> exact hcomb



private lemma sumFin_sub_10 {K : Type 0} [CommRing K] (c d : Fin 10 → K) (f : Fin 10 → QuadForm4 K)
    (heq : sumFin (fun i => QuadForm4.smul (c i) (f i)) = sumFin (fun i => QuadForm4.smul (d i) (f i))) :
    sumFin (fun i => QuadForm4.smul (c i - d i) (f i)) = QuadForm4.zero := by
  apply quadForm4_ext
  · have h := congrArg QuadForm4.a11 heq
    simp only [sumFin, QuadForm4.smul, QuadForm4.add, QuadForm4.zero] at h ⊢
    calc _ = (_ - _) := by ring
      _ = 0 := sub_eq_zero.mpr h
  · have h := congrArg QuadForm4.a22 heq
    simp only [sumFin, QuadForm4.smul, QuadForm4.add, QuadForm4.zero] at h ⊢
    calc _ = (_ - _) := by ring
      _ = 0 := sub_eq_zero.mpr h
  · have h := congrArg QuadForm4.a33 heq
    simp only [sumFin, QuadForm4.smul, QuadForm4.add, QuadForm4.zero] at h ⊢
    calc _ = (_ - _) := by ring
      _ = 0 := sub_eq_zero.mpr h
  · have h := congrArg QuadForm4.a44 heq
    simp only [sumFin, QuadForm4.smul, QuadForm4.add, QuadForm4.zero] at h ⊢
    calc _ = (_ - _) := by ring
      _ = 0 := sub_eq_zero.mpr h
  · have h := congrArg QuadForm4.a12 heq
    simp only [sumFin, QuadForm4.smul, QuadForm4.add, QuadForm4.zero] at h ⊢
    calc _ = (_ - _) := by ring
      _ = 0 := sub_eq_zero.mpr h
  · have h := congrArg QuadForm4.a13 heq
    simp only [sumFin, QuadForm4.smul, QuadForm4.add, QuadForm4.zero] at h ⊢
    calc _ = (_ - _) := by ring
      _ = 0 := sub_eq_zero.mpr h
  · have h := congrArg QuadForm4.a14 heq
    simp only [sumFin, QuadForm4.smul, QuadForm4.add, QuadForm4.zero] at h ⊢
    calc _ = (_ - _) := by ring
      _ = 0 := sub_eq_zero.mpr h
  · have h := congrArg QuadForm4.a23 heq
    simp only [sumFin, QuadForm4.smul, QuadForm4.add, QuadForm4.zero] at h ⊢
    calc _ = (_ - _) := by ring
      _ = 0 := sub_eq_zero.mpr h
  · have h := congrArg QuadForm4.a24 heq
    simp only [sumFin, QuadForm4.smul, QuadForm4.add, QuadForm4.zero] at h ⊢
    calc _ = (_ - _) := by ring
      _ = 0 := sub_eq_zero.mpr h
  · have h := congrArg QuadForm4.a34 heq
    simp only [sumFin, QuadForm4.smul, QuadForm4.add, QuadForm4.zero] at h ⊢
    calc _ = (_ - _) := by ring
      _ = 0 := sub_eq_zero.mpr h

private lemma extreme_ray_image {K : Type 0} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {A B : Fin 10 → QuadForm4 ℤ} (hA : IsUnimodularBasis A) (hB : IsUnimodularBasis B)
    (g : GL4Z) (hg : ∀ Q : QuadForm4 K, InCone (fun i => (A i).castInt) Q ↔
      InCone (fun i => (B i).castInt) (gl4Act g Q))
    (i : Fin 10) :
    ∃ j : Fin 10, ∃ c : K, (0 : K) < c ∧ gl4Act g (A i).castInt = QuadForm4.smul c (B j).castInt := by
  have hAi_in : InCone (fun k => (A k).castInt (R := K)) (A i).castInt := by
    refine ⟨fun k => if k = i then (1 : K) else 0, fun k => by dsimp only; split_ifs <;> [exact zero_le_one; exact le_rfl], ?_⟩
    exact (sumFin_unit_10 (fun k => (A k).castInt) i).symm
  rcases (hg (A i).castInt).mp hAi_in with ⟨c, hcn, hc_eq⟩
  -- For each j : Fin 10, B j is in InCone B, so gl4Act (gl4Inv g) (B j) is in InCone A!
  have hBj_in : ∀ j : Fin 10, InCone (fun k => (A k).castInt (R := K)) (gl4Act (gl4Inv g) (B j).castInt) := by
    intro j
    rw [hg, gl4Act_inv_right]
    refine ⟨fun k => if k = j then (1 : K) else 0, fun k => by dsimp only; split_ifs <;> [exact zero_le_one; exact le_rfl], ?_⟩
    exact (sumFin_unit_10 (fun k => (B k).castInt) j).symm
  -- Find some j with c j > 0 (since A i ≠ 0)
  have hAi_ne : (A i).castInt (R := K) ≠ QuadForm4.zero := by
    intro h0
    have hli := linIndep_of_unimodular (K := K) hA (fun k => if k = i then (1 : K) else 0)
      (by rw [sumFin_unit_10, h0]) i
    simp only [↓reduceIte] at hli
    exact one_ne_zero hli
  have hex_pos : ∃ j : Fin 10, (0 : K) < c j := by
    by_contra hall
    have hcz : ∀ j : Fin 10, c j = 0 := by
      intro j
      rcases lt_or_eq_of_le (hcn j) with hp | hz
      · exact (hall ⟨j, hp⟩).elim
      · exact hz.symm
    have hzero : gl4Act g ((A i).castInt (R := K)) = QuadForm4.zero := by
      rw [hc_eq]
      have hsf : (fun j => QuadForm4.smul (c j) (B j).castInt (R := K)) = fun _ => QuadForm4.zero := by
        funext j; rw [hcz j]; apply quadForm4_ext <;> simp [QuadForm4.smul, QuadForm4.zero]
      rw [hsf]
      rw [sumFin10_expand]; simp only [qf_add_zero]
    have hinv := congrArg (gl4Act (gl4Inv g)) hzero
    rw [gl4Act_inv_left, gl4Act_zero] at hinv
    exact hAi_ne hinv
  rcases hex_pos with ⟨j, hcj⟩
  -- Split gl4Act g (A i) = c j • B j + rest; apply gl4Act (gl4Inv g) to get A i = c j • (g⁻¹ B j) + rest'
  have hrest_in : InCone (fun k => (B k).castInt (R := K))
      (sumFin (fun k => QuadForm4.smul (if k = j then (0 : K) else c k) (B k).castInt)) :=
    ⟨fun k => if k = j then 0 else c k, fun k => by dsimp only; split_ifs <;> [exact le_rfl; exact hcn k], rfl⟩
  have hrest_A : InCone (fun k => (A k).castInt (R := K))
      (gl4Act (gl4Inv g) (sumFin (fun k => QuadForm4.smul (if k = j then (0 : K) else c k) (B k).castInt))) := by
    rw [hg, gl4Act_inv_right]; exact hrest_in
  rcases hBj_in j with ⟨u, hun, hu_eq⟩
  rcases hrest_A with ⟨v, hvn, hv_eq⟩
  have hsum_A : (A i).castInt (R := K) =
      sumFin (fun k => QuadForm4.smul (c j * u k + v k) (A k).castInt) := by
    have hadd_B : gl4Act g ((A i).castInt (R := K)) =
        QuadForm4.add (QuadForm4.smul (c j) (B j).castInt)
          (sumFin (fun k => QuadForm4.smul (if k = j then (0 : K) else c k) (B k).castInt)) := by
      rw [hc_eq]
      have hsplit : QuadForm4.smul (c j) (B j).castInt =
          sumFin (fun k => QuadForm4.smul (if k = j then c j else 0) (B k).castInt) := by
        rw [sumFin10_expand]
        fin_cases j <;> simp [qf_smul_zero, qf_add_zero, qf_zero_add]
      rw [hsplit, sumFin10_add]
      congr 1; funext k
      by_cases hkj : k = j
      · subst hkj; simp only [↓reduceIte, qf_smul_zero, qf_add_zero]
      · simp only [hkj, ↓reduceIte, qf_smul_zero, qf_zero_add]
    have hinv := congrArg (gl4Act (gl4Inv g)) hadd_B
    rw [gl4Act_inv_left, gl4Act_add, gl4Act_smul, hu_eq, hv_eq] at hinv
    rw [hinv, sumFin10_smul, sumFin10_add]
    congr 1; funext k
    apply quadForm4_ext <;> simp only [QuadForm4.smul, QuadForm4.add] <;> ring
  have hcoeff_eq : ∀ k : Fin 10, c j * u k + v k = if k = i then (1 : K) else 0 := by
    have heq0 := sumFin_sub_10 (fun k => c j * u k + v k) (fun k => if k = i then (1 : K) else 0)
      (fun k => (A k).castInt) (by rw [← hsum_A, sumFin_unit_10])
    intro k
    exact sub_eq_zero.mp (linIndep_of_unimodular hA _ heq0 k)
  -- For k ≠ i: c j * u k ≥ 0 and v k ≥ 0 and sum = 0 ⇒ u k = 0 and v k = 0!
  have hu_zero : ∀ k : Fin 10, k ≠ i → u k = 0 := by
    intro k hki
    have hk := hcoeff_eq k
    simp only [hki, ↓reduceIte] at hk
    have hcju_le : c j * u k ≤ 0 := by
      have := add_le_add_left (hvn k) (c j * u k)
      rw [zero_add, add_comm, hk] at this; exact this
    have hcju_ge : (0 : K) ≤ c j * u k := mul_nonneg (le_of_lt hcj) (hun k)
    have h0 := le_antisymm hcju_le hcju_ge
    exact (mul_eq_zero.mp h0).resolve_left (ne_of_gt hcj)
  have hu_eq' : gl4Act (gl4Inv g) ((B j).castInt (R := K)) = QuadForm4.smul (u i) (A i).castInt := by
    rw [hu_eq]
    have hsf : (fun k => QuadForm4.smul (u k) (A k).castInt (R := K)) =
        (fun k => QuadForm4.smul (if k = i then u i else 0) (A k).castInt (R := K)) := by
      funext k
      by_cases hki : k = i
      · subst hki; simp
      · simp [hki, hu_zero k hki]
    rw [hsf]
    rw [sumFin10_expand]
    fin_cases i <;> simp [qf_smul_zero, qf_add_zero, qf_zero_add]
  have hui_pos : (0 : K) < u i := by
    rcases lt_or_eq_of_le (hun i) with hp | hz
    · exact hp
    · exfalso
      have h0 : gl4Act (gl4Inv g) ((B j).castInt (R := K)) = QuadForm4.zero := by
        rw [hu_eq', ← hz]; apply quadForm4_ext <;> simp [QuadForm4.smul, QuadForm4.zero]
      have hB0 := congrArg (gl4Act g) h0
      rw [gl4Act_inv_right, gl4Act_zero] at hB0
      have hli := linIndep_of_unimodular (K := K) hB (fun k => if k = j then (1 : K) else 0)
        (by rw [sumFin_unit_10, hB0]) j
      simp only [↓reduceIte] at hli
      exact one_ne_zero hli
  refine ⟨j, (u i)⁻¹, inv_pos.mpr hui_pos, ?_⟩
  have h1 := congrArg (gl4Act g) hu_eq'
  rw [gl4Act_inv_right, gl4Act_smul] at h1
  have h2 := congrArg (QuadForm4.smul (u i)⁻¹) h1
  have hsmul_assoc : ∀ (r s : K) (Q : QuadForm4 K),
      QuadForm4.smul r (QuadForm4.smul s Q) = QuadForm4.smul (r * s) Q := by
    intro r s Q; apply quadForm4_ext <;> simp [QuadForm4.smul, mul_assoc]
  rw [hsmul_assoc, inv_mul_cancel₀ (ne_of_gt hui_pos)] at h2
  have hone : ∀ Q : QuadForm4 K, QuadForm4.smul (1 : K) Q = Q := by
    intro Q; apply quadForm4_ext <;> simp [QuadForm4.smul]
  rw [hone] at h2
  exact h2.symm

private lemma rank1_not_posDef {K : Type 0} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (v : Fin 4 → ℤ) : ¬ IsPosDef ((QuadForm4.rank1 v).castInt (R := K)) := by
  intro hpd
  -- Pick a nonzero vector orthogonal to v
  by_cases h0 : v 0 = 0
  · have h := hpd (fun i => if i = 0 then (1 : K) else 0) ⟨0, one_ne_zero⟩
    rw [eval_castInt_rank1] at h
    have h01 : (1 : Fin 4) ≠ 0 := by decide
    have h02 : (2 : Fin 4) ≠ 0 := by decide
    have h03 : (3 : Fin 4) ≠ 0 := by decide
    simp only [h0, Int.cast_zero, zero_mul, ↓reduceIte, h01, h02, h03, mul_zero, add_zero] at h
    have hz : ((0 : K) ^ 2) = 0 := by ring
    rw [hz] at h
    exact lt_irrefl 0 h
  · let x : Fin 4 → K := fun i =>
      match i.val with
      | 0 => -(v 1 : K)
      | 1 => (v 0 : K)
      | _ => 0
    have hne : ∃ i : Fin 4, x i ≠ 0 := ⟨1, Int.cast_ne_zero.mpr h0⟩
    have h := hpd x hne
    rw [eval_castInt_rank1] at h
    have hz : ((v 0 : K) * x 0 + (v 1 : K) * x 1 + (v 2 : K) * x 2 + (v 3 : K) * x 3) ^ 2 = 0 := by
      have hx0 : x 0 = -(v 1 : K) := rfl
      have hx1 : x 1 = (v 0 : K) := rfl
      have hx2 : x 2 = 0 := rfl
      have hx3 : x 3 = 0 := rfl
      rw [hx0, hx1, hx2, hx3]; ring
    rw [hz] at h
    exact lt_irrefl 0 h

private lemma principal_not_equiv_subdiv {K : Type 0} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a b c : Fin 4) :
    ¬ ConeEquiv (fun i => (principalRays i).castInt (R := K))
                (fun i => (subdivConeRays a b c i).castInt (R := K)) := by
  rintro ⟨g, hg⟩
  have hinv : ∀ Q : QuadForm4 K, InCone (fun i => (subdivConeRays a b c i).castInt) Q ↔
      InCone (fun i => (principalRays i).castInt) (gl4Act (gl4Inv g) Q) := by
    intro Q
    rw [hg, gl4Act_inv_right]
  rcases extreme_ray_image (all_64_unimodular a b c) principalRays_unimodular (gl4Inv g) hinv 0 with
    ⟨j, s, hsp, hEq⟩
  have hpd1 : IsPosDef (gl4Act (gl4Inv g) ((subdivConeRays a b c 0).castInt (R := K))) :=
    gl4Act_posDef (gl4Inv g) _ centralForm_posDef
  rw [hEq] at hpd1
  have hpd2 : IsPosDef ((principalRays j).castInt (R := K)) := by
    intro x hx
    have h := hpd1 x hx
    rw [eval_smul] at h
    rcases lt_trichotomy ((principalRays j).castInt (R := K) |>.eval x) 0 with hlt | heq | hgt
    · exact (not_lt.mpr (le_of_lt (mul_neg_of_pos_of_neg hsp hlt)) h).elim
    · rw [heq, mul_zero] at h; exact (lt_irrefl 0 h).elim
    · exact hgt
  exact rank1_not_posDef (principalVecs j) hpd2

private lemma rank1_smul_collinear {K : Type 0} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {u w : Fin 4 → K} {c : K} (hc : (0 : K) < c) (hw : ∃ k : Fin 4, w k ≠ 0)
    (heq : QuadForm4.rank1 u = QuadForm4.smul c (QuadForm4.rank1 w)) :
    ∃ r : K, r ≠ 0 ∧ ∀ k : Fin 4, u k = r * w k := by
  rcases hw with ⟨k0, hwk0⟩
  have hentry : ∀ i j : Fin 4, u i * u j = c * (w i * w j) := by
    intro i j
    have h := congrArg (fun Q => Q.entry i j) heq
    rw [entry_rank1, entry_smul, entry_rank1] at h
    exact h
  have huk0_ne : u k0 ≠ 0 := by
    intro h0
    have h := hentry k0 k0
    rw [h0, zero_mul] at h
    exact ne_of_gt (mul_pos hc (by rw [← sq]; exact sq_pos_of_ne_zero hwk0)) h.symm
  refine ⟨u k0 / w k0, div_ne_zero huk0_ne hwk0, fun k => ?_⟩
  have hsq : (u k * w k0 - u k0 * w k) ^ 2 = 0 := by
    calc (u k * w k0 - u k0 * w k) ^ 2
        = (u k * u k) * (w k0 * w k0) - 2 * (u k * u k0) * (w k * w k0) + (u k0 * u k0) * (w k * w k) := by ring
      _ = (c * (w k * w k)) * (w k0 * w k0) - 2 * (c * (w k * w k0)) * (w k * w k0) +
          (c * (w k0 * w k0)) * (w k * w k) := by rw [hentry k k, hentry k k0, hentry k0 k0]
      _ = 0 := by ring
  have hzero : u k * w k0 - u k0 * w k = 0 := by
    by_contra hne; exact ne_of_gt (sq_pos_of_ne_zero hne) hsq
  have hmul : u k * w k0 = u k0 * w k := sub_eq_zero.mp hzero
  calc u k = (u k * w k0) / w k0 := (mul_div_cancel_right₀ (u k) hwk0).symm
    _ = (u k0 * w k) / w k0 := by rw [hmul]
    _ = (u k0 / w k0) * w k := by rw [div_mul_eq_mul_div]

private def coneIIVec (k : Fin 9) : Fin 4 → ℤ :=
  match k.val with
  | 0 => secondPerfectVecs (triad1 (skip4 0 0))
  | 1 => secondPerfectVecs (triad1 (skip4 0 1))
  | 2 => secondPerfectVecs (triad1 (skip4 0 2))
  | 3 => secondPerfectVecs (triad2 (skip4 0 0))
  | 4 => secondPerfectVecs (triad2 (skip4 0 1))
  | 5 => secondPerfectVecs (triad2 (skip4 0 2))
  | 6 => secondPerfectVecs (triad3 (skip4 1 0))
  | 7 => secondPerfectVecs (triad3 (skip4 1 1))
  | _ => secondPerfectVecs (triad3 (skip4 1 2))

private def coneIIIVec (k : Fin 9) : Fin 4 → ℤ :=
  match k.val with
  | 0 => secondPerfectVecs (triad1 (skip4 0 0))
  | 1 => secondPerfectVecs (triad1 (skip4 0 1))
  | 2 => secondPerfectVecs (triad1 (skip4 0 2))
  | 3 => secondPerfectVecs (triad2 (skip4 0 0))
  | 4 => secondPerfectVecs (triad2 (skip4 0 1))
  | 5 => secondPerfectVecs (triad2 (skip4 0 2))
  | 6 => secondPerfectVecs (triad3 (skip4 0 0))
  | 7 => secondPerfectVecs (triad3 (skip4 0 1))
  | _ => secondPerfectVecs (triad3 (skip4 0 2))

private lemma coneII_ray_eq (k : Fin 9) :
    voronoiConeII k.succ = QuadForm4.rank1 (coneIIVec k) := by
  fin_cases k <;> rfl

private lemma coneIII_ray_eq (k : Fin 9) :
    voronoiConeIII k.succ = QuadForm4.rank1 (coneIIIVec k) := by
  fin_cases k <;> rfl

private lemma coneII_vec_ne_zero (k : Fin 9) : ∃ i : Fin 4, coneIIVec k i ≠ 0 := by
  fin_cases k <;> decide

private lemma coneIII_vec_ne_zero (k : Fin 9) : ∃ i : Fin 4, coneIIIVec k i ≠ 0 := by
  fin_cases k <;> decide

private def coneIINeighborBool (x u : Fin 9) : Bool :=
  match x.val with
  | 0 => u.val == 3 || u.val == 8 || u.val == 4 || u.val == 6
  | 1 => u.val == 4 || u.val == 7 || u.val == 5 || u.val == 8
  | 2 => u.val == 3 || u.val == 7 || u.val == 5 || u.val == 6
  | 3 => u.val == 0 || u.val == 8 || u.val == 2 || u.val == 7
  | 4 => u.val == 0 || u.val == 6 || u.val == 1 || u.val == 7
  | 5 => u.val == 1 || u.val == 8 || u.val == 2 || u.val == 6
  | 6 => u.val == 0 || u.val == 4 || u.val == 2 || u.val == 5
  | 7 => u.val == 1 || u.val == 4 || u.val == 2 || u.val == 3
  | _ => u.val == 0 || u.val == 3 || u.val == 1 || u.val == 5

private def allFin9 (p : Fin 9 → Bool) : Bool :=
  p 0 && p 1 && p 2 && p 3 && p 4 && p 5 && p 6 && p 7 && p 8

private lemma allFin9_spec (p : Fin 9 → Bool) (h : allFin9 p = true) (k : Fin 9) : p k = true := by
  simp only [allFin9, Bool.and_eq_true] at h
  rcases k with ⟨k, hk⟩
  match k, hk with
  | 0, _ => exact h.1.1.1.1.1.1.1.1
  | 1, _ => exact h.1.1.1.1.1.1.1.2
  | 2, _ => exact h.1.1.1.1.1.1.2
  | 3, _ => exact h.1.1.1.1.1.2
  | 4, _ => exact h.1.1.1.1.2
  | 5, _ => exact h.1.1.1.2
  | 6, _ => exact h.1.1.2
  | 7, _ => exact h.1.2
  | 8, _ => exact h.2

private def checkConeIINB (x u v : Fin 9) : Bool :=
  (u == x) || (v == x) || (u == v) ||
  !(dep3Bool (coneIIVec u) (coneIIVec v) (coneIIVec x)) ||
  coneIINeighborBool x u

private lemma checkConeIINB_true :
    allFin9 (fun x => allFin9 (fun u => allFin9 (fun v => checkConeIINB x u v))) = true :=
  rfl

private lemma coneII_neighbors_bound (x u v : Fin 9) (hux : u ≠ x) (hvx : v ≠ x) (huv : u ≠ v)
    (hdet : dep3Bool (coneIIVec u) (coneIIVec v) (coneIIVec x) = true) :
    coneIINeighborBool x u = true := by
  have h := allFin9_spec _ (allFin9_spec _ (allFin9_spec _ checkConeIINB_true x) u) v
  simp only [checkConeIINB, hdet, Bool.not_true, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (((h1 | h2) | h3) | h4) | h5
  · exact (hux h1).elim
  · exact (hvx h2).elim
  · exact (huv h3).elim
  · exact Bool.noConfusion h4
  · exact h5

private lemma pigeonhole_5_in_4 {a b c d y0 y1 y2 y3 y4 : Nat}
    (h0 : y0 = a ∨ y0 = b ∨ y0 = c ∨ y0 = d)
    (h1 : y1 = a ∨ y1 = b ∨ y1 = c ∨ y1 = d)
    (h2 : y2 = a ∨ y2 = b ∨ y2 = c ∨ y2 = d)
    (h3 : y3 = a ∨ y3 = b ∨ y3 = c ∨ y3 = d)
    (h4 : y4 = a ∨ y4 = b ∨ y4 = c ∨ y4 = d)
    (n01 : y0 ≠ y1) (n02 : y0 ≠ y2) (n03 : y0 ≠ y3) (n04 : y0 ≠ y4)
    (n12 : y1 ≠ y2) (n13 : y1 ≠ y3) (n14 : y1 ≠ y4)
    (n23 : y2 ≠ y3) (n24 : y2 ≠ y4) (n34 : y3 ≠ y4) : False := by
  rcases h0 with rfl | rfl | rfl | rfl <;>
  rcases h1 with rfl | rfl | rfl | rfl <;>
  first | exact n01 rfl |
  (rcases h2 with rfl | rfl | rfl | rfl <;>
   first | exact n02 rfl | exact n12 rfl |
   (rcases h3 with rfl | rfl | rfl | rfl <;>
    first | exact n03 rfl | exact n13 rfl | exact n23 rfl |
    (rcases h4 with rfl | rfl | rfl | rfl <;>
     first | exact n04 rfl | exact n14 rfl | exact n24 rfl | exact n34 rfl)))

private lemma coneII_neighbors_elim (x : Fin 9) :
    ∃ a b c d : Nat, ∀ u : Fin 9, coneIINeighborBool x u = true →
      u.val = a ∨ u.val = b ∨ u.val = c ∨ u.val = d := by
  fin_cases x
  · exact ⟨3, 8, 4, 6, by decide⟩
  · exact ⟨4, 7, 5, 8, by decide⟩
  · exact ⟨3, 7, 5, 6, by decide⟩
  · exact ⟨0, 8, 2, 7, by decide⟩
  · exact ⟨0, 6, 1, 7, by decide⟩
  · exact ⟨1, 8, 2, 6, by decide⟩
  · exact ⟨0, 4, 2, 5, by decide⟩
  · exact ⟨1, 4, 2, 3, by decide⟩
  · exact ⟨0, 3, 1, 5, by decide⟩

private lemma coneII_not_equiv_coneIII {K : Type 0} [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    ¬ ConeEquiv (fun i => (voronoiConeII i).castInt (R := K))
                (fun i => (voronoiConeIII i).castInt (R := K)) := by
  rintro ⟨g, hg⟩
  -- Work with (gl4Inv g) : ConeIII → ConeII so we map the 3 disjoint coplanar triples of ConeIII containing 6 into ConeII!
  have hginv : ∀ Q : QuadForm4 K, InCone (fun i => (voronoiConeIII i).castInt) Q ↔
      InCone (fun i => (voronoiConeII i).castInt) (gl4Act (gl4Inv g) Q) := by
    intro Q
    rw [hg, gl4Act_inv_right]
  have himg : ∀ k : Fin 9,
      ∃ j : Fin 9, ∃ r : K, r ≠ 0 ∧
        ∀ m : Fin 4,
          ((gl4Inv g).M m 0 : K) * (coneIIIVec k 0 : K) + ((gl4Inv g).M m 1 : K) * (coneIIIVec k 1 : K) +
          ((gl4Inv g).M m 2 : K) * (coneIIIVec k 2 : K) + ((gl4Inv g).M m 3 : K) * (coneIIIVec k 3 : K) =
          r * (coneIIVec j m : K) := by
    intro k
    rcases extreme_ray_image voronoiConeIII_unimodular voronoiConeII_unimodular (gl4Inv g) hginv k.succ with
      ⟨j10, c, hcp, heq⟩
    have hj_ne0 : j10 ≠ 0 := by
      intro hj0
      rw [hj0] at heq
      have hpd_rhs : IsPosDef (QuadForm4.smul c (voronoiConeII 0).castInt (R := K)) := by
        intro x hx; rw [eval_smul]; exact mul_pos hcp (centralForm_posDef x hx)
      rw [← heq] at hpd_rhs
      have hpd_lhs : IsPosDef ((voronoiConeIII k.succ).castInt (R := K)) := by
        have h := gl4Act_posDef g _ hpd_rhs
        rw [gl4Act_inv_right] at h
        exact h
      rw [coneIII_ray_eq k] at hpd_lhs
      exact rank1_not_posDef (coneIIIVec k) hpd_lhs
    let j : Fin 9 := ⟨j10.val - 1, by omega⟩
    have hj_eq : j.succ = j10 := by
      ext; simp only [j, Fin.val_succ]; omega
    rw [← hj_eq, coneIII_ray_eq k, coneII_ray_eq j] at heq
    have hcast_r1 : ∀ v : Fin 4 → ℤ,
        (QuadForm4.rank1 v).castInt (R := K) = QuadForm4.rank1 (fun i => (v i : K)) := by
      intro v; apply quadForm4_ext <;> simp [QuadForm4.rank1, QuadForm4.castInt]
    rw [hcast_r1, hcast_r1, gl4Act_rank1] at heq
    rcases coneII_vec_ne_zero j with ⟨m0, hm0⟩
    rcases rank1_smul_collinear hcp ⟨m0, Int.cast_ne_zero.mpr hm0⟩ heq with ⟨r, hr, hvec⟩
    exact ⟨j, r, hr, hvec⟩
  -- Pull out the images of the 7 indices 0, 1, 2, 3, 4, 5, 6 in ConeIII (ZERO Classical.choice!)
  rcases himg 0 with ⟨q0, r0, hr0, hv0⟩
  rcases himg 1 with ⟨q1, r1, hr1, hv1⟩
  rcases himg 2 with ⟨q2, r2, hr2, hv2⟩
  rcases himg 3 with ⟨q3, r3, hr3, hv3⟩
  rcases himg 4 with ⟨q4, r4, hr4, hv4⟩
  rcases himg 5 with ⟨q5, r5, hr5, hv5⟩
  rcases himg 6 with ⟨q6, r6, hr6, hv6⟩
  have hmulVec_inj : ∀ u v : Fin 4 → K,
      (∀ m : Fin 4,
        ((gl4Inv g).M m 0 : K) * u 0 + ((gl4Inv g).M m 1 : K) * u 1 + ((gl4Inv g).M m 2 : K) * u 2 + ((gl4Inv g).M m 3 : K) * u 3 =
        ((gl4Inv g).M m 0 : K) * v 0 + ((gl4Inv g).M m 1 : K) * v 1 + ((gl4Inv g).M m 2 : K) * v 2 + ((gl4Inv g).M m 3 : K) * v 3) →
      ∀ i : Fin 4, u i = v i := by
    intro u v huv i
    have hcast : ∀ r : Fin 4,
        (g.M i 0 : K) * ((gl4Inv g).M 0 r : K) + (g.M i 1 : K) * ((gl4Inv g).M 1 r : K) +
        (g.M i 2 : K) * ((gl4Inv g).M 2 r : K) + (g.M i 3 : K) * ((gl4Inv g).M 3 r : K) =
          if i = r then (1 : K) else (0 : K) := by
      intro r
      have h := congrArg (Int.cast (R := K)) (g.mul_inv i r)
      simp only [gl4Inv, Int.cast_add, Int.cast_mul, apply_ite (Int.cast (R := K)), Int.cast_one, Int.cast_zero] at h ⊢
      exact h
    have hcomb :
        (g.M i 0 : K) * (((gl4Inv g).M 0 0 : K) * u 0 + ((gl4Inv g).M 0 1 : K) * u 1 + ((gl4Inv g).M 0 2 : K) * u 2 + ((gl4Inv g).M 0 3 : K) * u 3) +
        (g.M i 1 : K) * (((gl4Inv g).M 1 0 : K) * u 0 + ((gl4Inv g).M 1 1 : K) * u 1 + ((gl4Inv g).M 1 2 : K) * u 2 + ((gl4Inv g).M 1 3 : K) * u 3) +
        (g.M i 2 : K) * (((gl4Inv g).M 2 0 : K) * u 0 + ((gl4Inv g).M 2 1 : K) * u 1 + ((gl4Inv g).M 2 2 : K) * u 2 + ((gl4Inv g).M 2 3 : K) * u 3) +
        (g.M i 3 : K) * (((gl4Inv g).M 3 0 : K) * u 0 + ((gl4Inv g).M 3 1 : K) * u 1 + ((gl4Inv g).M 3 2 : K) * u 2 + ((gl4Inv g).M 3 3 : K) * u 3) =
        (g.M i 0 : K) * (((gl4Inv g).M 0 0 : K) * v 0 + ((gl4Inv g).M 0 1 : K) * v 1 + ((gl4Inv g).M 0 2 : K) * v 2 + ((gl4Inv g).M 0 3 : K) * v 3) +
        (g.M i 1 : K) * (((gl4Inv g).M 1 0 : K) * v 0 + ((gl4Inv g).M 1 1 : K) * v 1 + ((gl4Inv g).M 1 2 : K) * v 2 + ((gl4Inv g).M 1 3 : K) * v 3) +
        (g.M i 2 : K) * (((gl4Inv g).M 2 0 : K) * v 0 + ((gl4Inv g).M 2 1 : K) * v 1 + ((gl4Inv g).M 2 2 : K) * v 2 + ((gl4Inv g).M 2 3 : K) * v 3) +
        (g.M i 3 : K) * (((gl4Inv g).M 3 0 : K) * v 0 + ((gl4Inv g).M 3 1 : K) * v 1 + ((gl4Inv g).M 3 2 : K) * v 2 + ((gl4Inv g).M 3 3 : K) * v 3) := by
      rw [huv 0, huv 1, huv 2, huv 3]
    rw [sum4_lin (fun p => (g.M i p : K)) (fun p r => ((gl4Inv g).M p r : K)) u] at hcomb
    rw [sum4_lin (fun p => (g.M i p : K)) (fun p r => ((gl4Inv g).M p r : K)) v] at hcomb
    rw [hcast 0, hcast 1, hcast 2, hcast 3] at hcomb
    fin_cases i <;> simpa using hcomb
  -- Helper: distinct indices in ConeIII map to distinct indices in ConeII
  have hneq_img : ∀ (a b : Fin 9) (qa qb : Fin 9) (ra rb : K),
      a ≠ b → ra ≠ 0 → rb ≠ 0 →
      (∀ m : Fin 4, ((gl4Inv g).M m 0 : K) * (coneIIIVec a 0 : K) + ((gl4Inv g).M m 1 : K) * (coneIIIVec a 1 : K) +
        ((gl4Inv g).M m 2 : K) * (coneIIIVec a 2 : K) + ((gl4Inv g).M m 3 : K) * (coneIIIVec a 3 : K) = ra * (coneIIVec qa m : K)) →
      (∀ m : Fin 4, ((gl4Inv g).M m 0 : K) * (coneIIIVec b 0 : K) + ((gl4Inv g).M m 1 : K) * (coneIIIVec b 1 : K) +
        ((gl4Inv g).M m 2 : K) * (coneIIIVec b 2 : K) + ((gl4Inv g).M m 3 : K) * (coneIIIVec b 3 : K) = rb * (coneIIVec qb m : K)) →
      qa ≠ qb := by
    intro a b qa qb ra rb hab hra hrb hva hvb hqeq
    have hzero : ∀ i : Fin 4, rb * (coneIIIVec a i : K) = ra * (coneIIIVec b i : K) := by
      apply hmulVec_inj
      intro m
      have h1 : ((gl4Inv g).M m 0 : K) * (rb * (coneIIIVec a 0 : K)) + ((gl4Inv g).M m 1 : K) * (rb * (coneIIIVec a 1 : K)) +
          ((gl4Inv g).M m 2 : K) * (rb * (coneIIIVec a 2 : K)) + ((gl4Inv g).M m 3 : K) * (rb * (coneIIIVec a 3 : K)) =
          rb * (((gl4Inv g).M m 0 : K) * (coneIIIVec a 0 : K) + ((gl4Inv g).M m 1 : K) * (coneIIIVec a 1 : K) +
            ((gl4Inv g).M m 2 : K) * (coneIIIVec a 2 : K) + ((gl4Inv g).M m 3 : K) * (coneIIIVec a 3 : K)) := by ring
      have h2 : ((gl4Inv g).M m 0 : K) * (ra * (coneIIIVec b 0 : K)) + ((gl4Inv g).M m 1 : K) * (ra * (coneIIIVec b 1 : K)) +
          ((gl4Inv g).M m 2 : K) * (ra * (coneIIIVec b 2 : K)) + ((gl4Inv g).M m 3 : K) * (ra * (coneIIIVec b 3 : K)) =
          ra * (((gl4Inv g).M m 0 : K) * (coneIIIVec b 0 : K) + ((gl4Inv g).M m 1 : K) * (coneIIIVec b 1 : K) +
            ((gl4Inv g).M m 2 : K) * (coneIIIVec b 2 : K) + ((gl4Inv g).M m 3 : K) * (coneIIIVec b 3 : K)) := by ring
      rw [h1, h2, hva m, hvb m, hqeq]; ring
    have hminor2 : ∀ a b : Fin 9, a ≠ b →
        ∃ i j : Fin 4, coneIIIVec a i * coneIIIVec b j - coneIIIVec a j * coneIIIVec b i ≠ 0 := by
      decide
    rcases hminor2 a b hab with ⟨i, j, hij⟩
    have hdet0 : rb * ((coneIIIVec a i : K) * (coneIIIVec b j : K) -
        (coneIIIVec a j : K) * (coneIIIVec b i : K)) = 0 := by
      calc rb * ((coneIIIVec a i : K) * (coneIIIVec b j : K) - (coneIIIVec a j : K) * (coneIIIVec b i : K))
          = (rb * (coneIIIVec a i : K)) * (coneIIIVec b j : K) -
            (rb * (coneIIIVec a j : K)) * (coneIIIVec b i : K) := by ring
        _ = (ra * (coneIIIVec b i : K)) * (coneIIIVec b j : K) -
            (ra * (coneIIIVec b j : K)) * (coneIIIVec b i : K) := by rw [hzero i, hzero j]
        _ = 0 := by ring
    have hmz : ((coneIIIVec a i * coneIIIVec b j - coneIIIVec a j * coneIIIVec b i : ℤ) : K) = 0 := by
      push_cast; exact (mul_eq_zero.mp hdet0).resolve_left hrb
    exact hij (Int.cast_eq_zero.mp hmz)
  -- Helper: a coplanar triple in ConeIII with integer relation u*va + v*vb + w*vc = 0 maps to a coplanar triple in ConeII
  have hdep_img : ∀ (a b c : Fin 9) (qa qb qc : Fin 9) (ra rb rc : K) (u v w : ℤ),
      u ≠ 0 → ra ≠ 0 → rb ≠ 0 → rc ≠ 0 →
      (∀ i : Fin 4, u * coneIIIVec a i + v * coneIIIVec b i + w * coneIIIVec c i = 0) →
      (∀ m : Fin 4, ((gl4Inv g).M m 0 : K) * (coneIIIVec a 0 : K) + ((gl4Inv g).M m 1 : K) * (coneIIIVec a 1 : K) +
        ((gl4Inv g).M m 2 : K) * (coneIIIVec a 2 : K) + ((gl4Inv g).M m 3 : K) * (coneIIIVec a 3 : K) = ra * (coneIIVec qa m : K)) →
      (∀ m : Fin 4, ((gl4Inv g).M m 0 : K) * (coneIIIVec b 0 : K) + ((gl4Inv g).M m 1 : K) * (coneIIIVec b 1 : K) +
        ((gl4Inv g).M m 2 : K) * (coneIIIVec b 2 : K) + ((gl4Inv g).M m 3 : K) * (coneIIIVec b 3 : K) = rb * (coneIIVec qb m : K)) →
      (∀ m : Fin 4, ((gl4Inv g).M m 0 : K) * (coneIIIVec c 0 : K) + ((gl4Inv g).M m 1 : K) * (coneIIIVec c 1 : K) +
        ((gl4Inv g).M m 2 : K) * (coneIIIVec c 2 : K) + ((gl4Inv g).M m 3 : K) * (coneIIIVec c 3 : K) = rc * (coneIIVec qc m : K)) →
      dep3Bool (coneIIVec qa) (coneIIVec qb) (coneIIVec qc) = true := by
    intro a b c qa qb qc ra rb rc u v w hu hra hrb hrc hlin hva hvb hvc
    have hlinK : ∀ i : Fin 4, (u : K) * (coneIIIVec a i : K) + (v : K) * (coneIIIVec b i : K) +
        (w : K) * (coneIIIVec c i : K) = 0 := fun i => by
      have h := congrArg (Int.cast (R := K)) (hlin i)
      simpa only [Int.cast_add, Int.cast_mul, Int.cast_zero] using h
    have hlinQ : ∀ m : Fin 4,
        ((u : K) * ra) * (coneIIVec qa m : K) + ((v : K) * rb) * (coneIIVec qb m : K) +
        ((w : K) * rc) * (coneIIVec qc m : K) = 0 := by
      intro m
      calc ((u : K) * ra) * (coneIIVec qa m : K) + ((v : K) * rb) * (coneIIVec qb m : K) +
           ((w : K) * rc) * (coneIIVec qc m : K)
          = (u : K) * (ra * (coneIIVec qa m : K)) + (v : K) * (rb * (coneIIVec qb m : K)) +
            (w : K) * (rc * (coneIIVec qc m : K)) := by ring
        _ = (u : K) * (((gl4Inv g).M m 0 : K) * (coneIIIVec a 0 : K) + ((gl4Inv g).M m 1 : K) * (coneIIIVec a 1 : K) +
                       ((gl4Inv g).M m 2 : K) * (coneIIIVec a 2 : K) + ((gl4Inv g).M m 3 : K) * (coneIIIVec a 3 : K)) +
            (v : K) * (((gl4Inv g).M m 0 : K) * (coneIIIVec b 0 : K) + ((gl4Inv g).M m 1 : K) * (coneIIIVec b 1 : K) +
                       ((gl4Inv g).M m 2 : K) * (coneIIIVec b 2 : K) + ((gl4Inv g).M m 3 : K) * (coneIIIVec b 3 : K)) +
            (w : K) * (((gl4Inv g).M m 0 : K) * (coneIIIVec c 0 : K) + ((gl4Inv g).M m 1 : K) * (coneIIIVec c 1 : K) +
                       ((gl4Inv g).M m 2 : K) * (coneIIIVec c 2 : K) + ((gl4Inv g).M m 3 : K) * (coneIIIVec c 3 : K)) := by
            rw [← hva m, ← hvb m, ← hvc m]
        _ = ((gl4Inv g).M m 0 : K) * ((u : K) * (coneIIIVec a 0 : K) + (v : K) * (coneIIIVec b 0 : K) + (w : K) * (coneIIIVec c 0 : K)) +
            ((gl4Inv g).M m 1 : K) * ((u : K) * (coneIIIVec a 1 : K) + (v : K) * (coneIIIVec b 1 : K) + (w : K) * (coneIIIVec c 1 : K)) +
            ((gl4Inv g).M m 2 : K) * ((u : K) * (coneIIIVec a 2 : K) + (v : K) * (coneIIIVec b 2 : K) + (w : K) * (coneIIIVec c 2 : K)) +
            ((gl4Inv g).M m 3 : K) * ((u : K) * (coneIIIVec a 3 : K) + (v : K) * (coneIIIVec b 3 : K) + (w : K) * (coneIIIVec c 3 : K)) := by ring
        _ = 0 := by rw [hlinK 0, hlinK 1, hlinK 2, hlinK 3]; ring
    have hdet : ∀ i j k : Fin 4, det3 (coneIIVec qa) (coneIIVec qb) (coneIIVec qc) i j k = 0 := by
      intro i j k
      have h1 := (det3_zero_of_dep (v1 := fun m => (coneIIVec qa m : K)) (v2 := fun m => (coneIIVec qb m : K)) (v3 := fun m => (coneIIVec qc m : K)) (u := (u : K) * ra) (v := (v : K) * rb) (w := (w : K) * rc) (hlinQ 0) (hlinQ 1) (hlinQ 2) (hlinQ 3) i j k).1
      have hne : (u : K) * ra ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hu) hra
      have hdK : (det3 (coneIIVec qa) (coneIIVec qb) (coneIIVec qc) i j k : K) = 0 := by
        have hcast : (det3 (coneIIVec qa) (coneIIVec qb) (coneIIVec qc) i j k : K) =
            (coneIIVec qa i : K) * ((coneIIVec qb j : K) * (coneIIVec qc k : K) - (coneIIVec qb k : K) * (coneIIVec qc j : K)) -
            (coneIIVec qa j : K) * ((coneIIVec qb i : K) * (coneIIVec qc k : K) - (coneIIVec qb k : K) * (coneIIVec qc i : K)) +
            (coneIIVec qa k : K) * ((coneIIVec qb i : K) * (coneIIVec qc j : K) - (coneIIVec qb j : K) * (coneIIVec qc i : K)) := by
          simp only [det3, Int.cast_add, Int.cast_sub, Int.cast_mul]
        rw [hcast]
        exact (mul_eq_zero.mp h1).resolve_left hne
      exact Int.cast_eq_zero.mp hdK
    simp only [dep3Bool, hdet 0 1 2, hdet 0 1 3, hdet 0 2 3, hdet 1 2 3]
    rfl
  -- The 3 disjoint coplanar triples in ConeIII containing index 6: (0,5,6), (1,3,6), (2,4,6)!
  have hrel056 : ∀ i : Fin 4, 1 * coneIIIVec 0 i + (-1) * coneIIIVec 5 i + 1 * coneIIIVec 6 i = 0 := by decide
  have hrel136 : ∀ i : Fin 4, (-1) * coneIIIVec 1 i + (-1) * coneIIIVec 3 i + 1 * coneIIIVec 6 i = 0 := by decide
  have hrel246 : ∀ i : Fin 4, (-1) * coneIIIVec 2 i + 1 * coneIIIVec 4 i + 1 * coneIIIVec 6 i = 0 := by decide
  have hrel316 : ∀ i : Fin 4, (-1) * coneIIIVec 3 i + (-1) * coneIIIVec 1 i + 1 * coneIIIVec 6 i = 0 := by decide
  have hrel426 : ∀ i : Fin 4, 1 * coneIIIVec 4 i + (-1) * coneIIIVec 2 i + 1 * coneIIIVec 6 i = 0 := by decide
  have hd056 := hdep_img 0 5 6 q0 q5 q6 r0 r5 r6 1 (-1) 1 (by decide) hr0 hr5 hr6 hrel056 hv0 hv5 hv6
  have hd136 := hdep_img 1 3 6 q1 q3 q6 r1 r3 r6 (-1) (-1) 1 (by decide) hr1 hr3 hr6 hrel136 hv1 hv3 hv6
  have hd316 := hdep_img 3 1 6 q3 q1 q6 r3 r1 r6 (-1) (-1) 1 (by decide) hr3 hr1 hr6 hrel316 hv3 hv1 hv6
  have hd246 := hdep_img 2 4 6 q2 q4 q6 r2 r4 r6 (-1) 1 1 (by decide) hr2 hr4 hr6 hrel246 hv2 hv4 hv6
  have hd426 := hdep_img 4 2 6 q4 q2 q6 r4 r2 r6 1 (-1) 1 (by decide) hr4 hr2 hr6 hrel426 hv4 hv2 hv6
  -- All 6 neighbors q0, q1, q2, q3, q4, q5 are distinct from q6 and from each other!
  have h06 := hneq_img 0 6 q0 q6 r0 r6 (by decide) hr0 hr6 hv0 hv6
  have h16 := hneq_img 1 6 q1 q6 r1 r6 (by decide) hr1 hr6 hv1 hv6
  have h26 := hneq_img 2 6 q2 q6 r2 r6 (by decide) hr2 hr6 hv2 hv6
  have h36 := hneq_img 3 6 q3 q6 r3 r6 (by decide) hr3 hr6 hv3 hv6
  have h46 := hneq_img 4 6 q4 q6 r4 r6 (by decide) hr4 hr6 hv4 hv6
  have h56 := hneq_img 5 6 q5 q6 r5 r6 (by decide) hr5 hr6 hv5 hv6
  have h05 := hneq_img 0 5 q0 q5 r0 r5 (by decide) hr0 hr5 hv0 hv5
  have h13 := hneq_img 1 3 q1 q3 r1 r3 (by decide) hr1 hr3 hv1 hv3
  have h24 := hneq_img 2 4 q2 q4 r2 r4 (by decide) hr2 hr4 hv2 hv4
  have h01 := hneq_img 0 1 q0 q1 r0 r1 (by decide) hr0 hr1 hv0 hv1
  have h02 := hneq_img 0 2 q0 q2 r0 r2 (by decide) hr0 hr2 hv0 hv2
  have h03 := hneq_img 0 3 q0 q3 r0 r3 (by decide) hr0 hr3 hv0 hv3
  have h04 := hneq_img 0 4 q0 q4 r0 r4 (by decide) hr0 hr4 hv0 hv4
  have h12 := hneq_img 1 2 q1 q2 r1 r2 (by decide) hr1 hr2 hv1 hv2
  have h14 := hneq_img 1 4 q1 q4 r1 r4 (by decide) hr1 hr4 hv1 hv4
  have h23 := hneq_img 2 3 q2 q3 r2 r3 (by decide) hr2 hr3 hv2 hv3
  have h34 := hneq_img 3 4 q3 q4 r3 r4 (by decide) hr3 hr4 hv3 hv4
  -- Yet 5 pairwise distinct indices q0..q4 must all lie in the 4-element neighbor set of q6!
  have b0 := coneII_neighbors_bound q6 q0 q5 h06 h56 h05 hd056
  have b1 := coneII_neighbors_bound q6 q1 q3 h16 h36 h13 hd136
  have b3 := coneII_neighbors_bound q6 q3 q1 h36 h16 h13.symm hd316
  have b2 := coneII_neighbors_bound q6 q2 q4 h26 h46 h24 hd246
  have b4 := coneII_neighbors_bound q6 q4 q2 h46 h26 h24.symm hd426
  have hval_ne : ∀ {x y : Fin 9}, x ≠ y → x.val ≠ y.val := fun h hv => h (Fin.ext hv)
  rcases coneII_neighbors_elim q6 with ⟨a, b, c, d, hmem⟩
  exact pigeonhole_5_in_4 (hmem q0 b0) (hmem q1 b1) (hmem q2 b2) (hmem q3 b3) (hmem q4 b4)
    (hval_ne h01) (hval_ne h02) (hval_ne h03) (hval_ne h04)
    (hval_ne h12) (hval_ne h13) (hval_ne h14)
    (hval_ne h23) (hval_ne h24) (hval_ne h34)

/-! ### Final Assembly -/

private lemma main_proof : type_of% @OMA.S_mo_135382.main := by
  refine ⟨triality_sums, ?_, ⟨principalRays_unimodular, all_64_unimodular⟩, ?_, ?_, ?_⟩
  · intro K _ _ _
    exact ⟨centralForm_posDef, centralForm_hole1_delaunay⟩
  · intro K _ _ _
    exact ⟨pi2_covering, principal_open_posDef, subdiv_open_posDef, fan_intersection⟩
  · intro K _ _ _
    exact orbit_classification
  · intro K _ _ _
    exact ⟨principal_not_equiv_subdiv 0 0 1,
           principal_not_equiv_subdiv 0 0 0,
           coneII_not_equiv_coneIII⟩

end OMA.P_mo_135382

theorem OMA.solution : type_of% @OMA.S_mo_135382.main :=
  OMA.P_mo_135382.main_proof
