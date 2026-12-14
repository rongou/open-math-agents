import OMAReductions.R_oeis_a010048_R2
import Mathlib

/-!
For each row, reduce the monic integral polynomial at one or more primes.
The divisibility and coprimality tests against `X^(p^j) - X` constrain the degrees
of irreducible factors over the finite fields, and hence the degrees of integral divisors.
-/

namespace A010048

open Polynomial OMA.S_oeis_a010048

/-- Interpret a list of coefficients, starting with the constant coefficient. -/
private noncomputable def poly (R : Type*) [Semiring R] : List ℕ → R[X]
  | [] => 0
  | c :: cs => C (c : R) + X * poly R cs

private theorem poly_append (R : Type*) [Semiring R] (a b : List ℕ) :
    poly R (a ++ b) = poly R a + X ^ a.length * poly R b := by
  induction a with
  | nil => simp [poly]
  | cons c cs ih =>
    simp only [List.cons_append, List.length_cons, poly, ih, mul_add]
    rw [pow_succ', mul_assoc, add_assoc]

private theorem poly_zeros (R : Type*) [Semiring R] (n : ℕ) :
    poly R (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, poly, ih]

private def addMod (p : ℕ) : List ℕ → List ℕ → List ℕ
  | [], b => b
  | a :: as, [] => a :: as
  | a :: as, b :: bs => (a + b) % p :: addMod p as bs

private theorem length_addMod (p : ℕ) (a b : List ℕ) :
    (addMod p a b).length = max a.length b.length := by
  induction a generalizing b with
  | nil => simp [addMod]
  | cons c cs ih =>
    cases b with
    | nil => simp [addMod]
    | cons d ds => simp [addMod, ih, Nat.succ_max_succ]

private theorem poly_addMod (p : ℕ) (a b : List ℕ) :
    poly (ZMod p) (addMod p a b) = poly (ZMod p) a + poly (ZMod p) b := by
  induction a generalizing b with
  | nil => simp [addMod, poly]
  | cons c cs ih =>
    cases b with
    | nil => simp [addMod, poly]
    | cons d ds =>
      simp only [addMod, poly, ih, ZMod.natCast_mod, Nat.cast_add, map_add]
      ring

private def scaleMod (p c : ℕ) (a : List ℕ) : List ℕ :=
  a.map (fun d => c * d % p)

private theorem poly_scaleMod (p c : ℕ) (a : List ℕ) :
    poly (ZMod p) (scaleMod p c a) = C (c : ZMod p) * poly (ZMod p) a := by
  induction a with
  | nil => simp [scaleMod, poly]
  | cons d ds ih =>
    simp only [scaleMod, List.map_cons, poly, ZMod.natCast_mod, Nat.cast_mul, map_mul]
    rw [show poly (ZMod p) (List.map (fun d => c * d % p) ds) =
      C (c : ZMod p) * poly (ZMod p) ds from ih]
    ring

/-- The list `f` specifies the relation `X ^ f.length = poly f`. -/
private noncomputable def modulus (p : ℕ) (f : List ℕ) : (ZMod p)[X] :=
  X ^ f.length - poly (ZMod p) f

private noncomputable def residue (p : ℕ) (f a : List ℕ) : AdjoinRoot (modulus p f) :=
  AdjoinRoot.mk (modulus p f) (poly (ZMod p) a)

private def mulX (p : ℕ) (f a : List ℕ) : List ℕ :=
  addMod p (0 :: a.dropLast) (scaleMod p (a.getLastD 0) f)

private theorem length_mulX (p : ℕ) {f a : List ℕ} (ha : a.length = f.length)
    (hf : 0 < f.length) : (mulX p f a).length = f.length := by
  simp only [mulX, length_addMod, List.length_cons, List.length_dropLast, scaleMod,
    List.length_map, ha]
  omega

private theorem residue_mulX (p : ℕ) {f a : List ℕ}
    (ha : a.length = f.length) (hf : 0 < f.length) :
    residue p f (mulX p f a) = AdjoinRoot.root (modulus p f) * residue p f a := by
  induction a using List.reverseRecOn with
  | nil => simp at ha; omega
  | append_singleton a c =>
    have hlen : a.length + 1 = f.length := by simpa using ha
    have hrel : (AdjoinRoot.mk (modulus p f) X) ^ (a.length + 1) =
        AdjoinRoot.mk (modulus p f) (poly (ZMod p) f) := by
      rw [← map_pow, hlen]
      apply sub_eq_zero.mp
      rw [← map_sub]
      exact AdjoinRoot.mk_self
    have hlast : (a ++ [c]).getLastD 0 = c := List.getLastD_concat
    simp only [residue, mulX, List.dropLast_append_cons, List.dropLast_singleton, List.append_nil,
      hlast, poly_addMod, poly_scaleMod, poly_append, poly, Nat.cast_zero, map_zero, zero_add,
      mul_zero, add_zero, map_add, map_mul, map_pow, AdjoinRoot.root]
    rw [← hrel, pow_succ]
    ring

private def mulMod (p : ℕ) (f : List ℕ) (a b : List ℕ) : List ℕ :=
  match a with
  | [] => List.replicate f.length 0
  | c :: cs => addMod p (scaleMod p c b) (mulX p f (mulMod p f cs b))

private theorem length_mulMod (p : ℕ) {f : List ℕ} (hf : 0 < f.length)
    (a : List ℕ) {b : List ℕ} (hb : b.length ≤ f.length) :
    (mulMod p f a b).length = f.length := by
  induction a with
  | nil => simp [mulMod]
  | cons c cs ih =>
    simp only [mulMod, length_addMod, scaleMod, List.length_map, length_mulX p ih hf,
      max_eq_right hb]

private theorem residue_mulMod (p : ℕ) {f : List ℕ} (hf : 0 < f.length)
    (a : List ℕ) {b : List ℕ} (hb : b.length ≤ f.length) :
    residue p f (mulMod p f a b) = residue p f a * residue p f b := by
  induction a with
  | nil => simp [mulMod, residue, poly, poly_zeros]
  | cons c cs ih =>
    simp only [mulMod, residue, poly_addMod, poly_scaleMod, map_add, map_mul]
    rw [show AdjoinRoot.mk (modulus p f) (poly (ZMod p) (mulX p f (mulMod p f cs b))) =
      AdjoinRoot.root (modulus p f) * residue p f (mulMod p f cs b) from
      residue_mulX p (length_mulMod p hf cs hb) hf, ih]
    simp only [residue, poly, map_add, map_mul, AdjoinRoot.root]
    ring

private def oneVec (f : List ℕ) : List ℕ := 1 :: List.replicate (f.length - 1) 0

private def xVec (f : List ℕ) : List ℕ := 0 :: 1 :: List.replicate (f.length - 2) 0

private theorem poly_oneVec (p : ℕ) (f : List ℕ) : poly (ZMod p) (oneVec f) = 1 := by
  simp [oneVec, poly, poly_zeros]

private theorem poly_xVec (p : ℕ) (f : List ℕ) : poly (ZMod p) (xVec f) = X := by
  simp [xVec, poly, poly_zeros]

private def powX (p : ℕ) (f : List ℕ) (k : ℕ) : List ℕ :=
  Nat.binaryRec (oneVec f) (fun bit _ r =>
    let square := mulMod p f r r
    if bit then mulX p f square else square) k

private theorem powX_spec (p : ℕ) {f : List ℕ} (hf : 0 < f.length) (k : ℕ) :
    (powX p f k).length = f.length ∧
    residue p f (powX p f k) = AdjoinRoot.root (modulus p f) ^ k := by
  induction k using Nat.binaryRec with
  | zero =>
    simp [powX, oneVec, residue, poly, poly_zeros]
    omega
  | bit bit k ih =>
    by_cases hz : k = 0 ∧ bit = false
    · obtain ⟨rfl, rfl⟩ := hz
      simpa using ih
    have hstep : powX p f (Nat.bit bit k) =
        (let r := powX p f k
         let square := mulMod p f r r
         if bit then mulX p f square else square) := by
      apply Nat.binaryRec_eq
      right
      intro hk
      cases bit <;> simp_all
    rw [hstep]
    have hlen := length_mulMod p hf (powX p f k) ih.1.le
    have hval := residue_mulMod p hf (powX p f k) ih.1.le
    cases bit
    · exact ⟨hlen, by simpa [Nat.bit, Nat.two_mul, pow_add, ih.2] using hval⟩
    · refine ⟨length_mulX p hlen hf, ?_⟩
      change residue p f (mulX p f (mulMod p f (powX p f k) (powX p f k))) = _
      rw [residue_mulX p hlen hf, hval, ih.2]
      simp only [Nat.bit, Bool.cond_true, Nat.two_mul, pow_add, pow_one]
      ring

private theorem dvd_frobenius (p : ℕ) {f : List ℕ} (hf : 0 < f.length) {j : ℕ}
    (h : powX p f (p ^ j) = xVec f) : modulus p f ∣ X ^ (p ^ j) - X := by
  apply AdjoinRoot.mk_eq_zero.mp
  rw [map_sub, map_pow, sub_eq_zero]
  have hv := (powX_spec p hf (p ^ j)).2
  rw [h, residue, poly_xVec, AdjoinRoot.root] at hv
  exact hv.symm

private def frobeniusDiff (p : ℕ) (f : List ℕ) (j : ℕ) : List ℕ :=
  addMod p (powX p f (p ^ j)) [0, p - 1]

private theorem residue_frobeniusDiff {p : ℕ} [Fact p.Prime] {f : List ℕ}
    (hf : 0 < f.length) (j : ℕ) :
    residue p f (frobeniusDiff p f j) = AdjoinRoot.mk (modulus p f) (X ^ (p ^ j) - X) := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hcast : ((p - 1 : ℕ) : ZMod p) = -1 := by
    rw [Nat.cast_sub hp, ZMod.natCast_self, Nat.cast_one, zero_sub]
  have h : poly (ZMod p) [0, p - 1] = -X := by simp [poly, hcast]
  change AdjoinRoot.mk (modulus p f) (poly (ZMod p) (addMod p _ _)) = _
  rw [poly_addMod, map_add, h, map_neg, map_sub, map_pow, sub_eq_add_neg]
  exact congrArg (· + -(AdjoinRoot.mk (modulus p f) X)) (powX_spec p hf (p ^ j)).2

private theorem coprime_frobenius {p : ℕ} [Fact p.Prime] {f inv : List ℕ}
    (hf : 0 < f.length) (hi : inv.length ≤ f.length) {j : ℕ}
    (h : mulMod p f (frobeniusDiff p f j) inv = oneVec f) :
    IsCoprime (modulus p f) (X ^ (p ^ j) - X) := by
  have hv := residue_mulMod p hf (frobeniusDiff p f j) hi
  rw [h, residue_frobeniusDiff hf, residue, poly_oneVec, map_one] at hv
  have hv' : AdjoinRoot.mk (modulus p f)
      ((X ^ (p ^ j) - X) * poly (ZMod p) inv - 1) = 0 := by
    rw [map_sub, map_mul, map_one, sub_eq_zero]
    exact hv.symm
  obtain ⟨q, hq⟩ := AdjoinRoot.mk_eq_zero.mp hv'
  exact ⟨-q, poly (ZMod p) inv, by linear_combination hq⟩

/--
An irreducible factor of degree `d` divides `X^(p^j) - X` exactly when `d ∣ j`.
If the tests force every irreducible factor degree to be a multiple of `m`,
then every divisor degree is also a multiple of `m`.
-/
private theorem modular_degree_constraint {p : ℕ} [Fact p.Prime] {f : List ℕ}
    (hf : 0 < f.length) {a m : ℕ} (ha0 : 0 < a) (hpow : powX p f (p ^ a) = xVec f)
    (tests : List (ℕ × List ℕ))
    (htests : ∀ t ∈ tests, t.2.length ≤ f.length ∧
      mulMod p f (frobeniusDiff p f t.1) t.2 = oneVec f)
    (harith : ∀ d ∈ Finset.Icc 1 a, d ∣ a → (∀ t ∈ tests, ¬ d ∣ t.1) → m ∣ d)
    (q : (ZMod p)[X]) (hq : q ∣ modulus p f) : m ∣ q.natDegree := by
  have h_irred : ∀ g : (ZMod p)[X], Irreducible g → g ∣ modulus p f → m ∣ g.natDegree := by
    intro g hg hdvd
    have hF (j : ℕ) : g.natDegree ∣ j ↔ g ∣ X ^ (p ^ j) - X := by
      simpa only [Nat.card_zmod] using hg.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := j)
    have ha := (hF a).mpr (hdvd.trans (dvd_frobenius p hf hpow))
    have hmem := Finset.mem_Icc.mpr ⟨hg.natDegree_pos, Nat.le_of_dvd ha0 ha⟩
    refine harith _ hmem ha ?_
    intro t ht hb
    have hc := coprime_frobenius hf (htests t ht).1 (htests t ht).2
    exact hg.not_isUnit (hc.isUnit_of_dvd' hdvd ((hF t.1).mp hb))
  induction q using WfDvdMonoid.induction_on_irreducible with
  | zero => simp
  | unit u hu => simp [natDegree_eq_zero_of_isUnit hu]
  | mul g i hg hi ih =>
    rw [natDegree_mul hi.ne_zero hg]
    exact dvd_add (h_irred i hi ((dvd_mul_right i g).trans hq))
      (ih ((dvd_mul_left g i).trans hq))

private def fibCoeff (n k : ℕ) : ℕ :=
  ((List.range k).map (fun i => Nat.fastFib (n - i))).prod /
    ((List.range k).map (fun i => Nat.fastFib (i + 1))).prod

private theorem fibCoeff_eq (n k : ℕ) : fibCoeff n k = fibonomial n k := by
  have h (f : ℕ → ℕ) (k : ℕ) :
      ((List.range k).map f).prod = ∏ i ∈ Finset.range k, f i := by
    induction k with
    | zero => simp
    | succ k ih => rw [List.range_succ, List.map_append, List.prod_append, ih,
        Finset.prod_range_succ]; simp
  simp only [fibCoeff, fibonomial, Nat.fastFib_eq, h]

private theorem fibonomial_self (n : ℕ) : fibonomial n n = 1 := by
  have h : (∏ i ∈ Finset.range n, Nat.fib (n - i)) =
      ∏ i ∈ Finset.range n, Nat.fib (i + 1) := by
    calc
      _ = ∏ i ∈ Finset.range n, Nat.fib (n - 1 - i + 1) := by
        apply Finset.prod_congr rfl
        intro i hi
        have := Finset.mem_range.mp hi
        congr 1
        omega
      _ = _ := Finset.prod_range_reflect (fun i => Nat.fib (i + 1)) n
  rw [fibonomial, h, Nat.div_self (Finset.prod_pos fun i _ => Nat.fib_pos.mpr (Nat.succ_pos i))]

private def row (n : ℕ) : List ℕ := (List.range n).map (fibCoeff n)

private noncomputable def intRow (n : ℕ) : ℤ[X] := X ^ n + poly ℤ (row n)

private theorem poly_map (R S : Type*) [Semiring R] [Semiring S] (φ : R →+* S)
    (a : List ℕ) : (poly R a).map φ = poly S a := by
  induction a with
  | nil => simp [poly]
  | cons c cs ih => simp [poly, ih]

private theorem poly_range (R : Type*) [CommSemiring R] (f : ℕ → ℕ) (n : ℕ) :
    poly R ((List.range n).map f) = ∑ k ∈ Finset.range n, C (f k : R) * X ^ k := by
  induction n with
  | zero => simp [poly]
  | succ n ih =>
    rw [List.range_succ, List.map_append, poly_append, ih, Finset.sum_range_succ]
    simp [poly, mul_comm]

private theorem intRow_map_rat (n : ℕ) : (intRow n).map (Int.castRingHom ℚ) = fibPoly n := by
  rw [intRow, Polynomial.map_add, Polynomial.map_pow, map_X, poly_map]
  simp only [row, poly_range, fibCoeff_eq, fibPoly, Finset.sum_range_succ, fibonomial_self,
    Nat.cast_one, map_one, one_mul]
  exact add_comm _ _

private theorem degree_poly_lt_length (R : Type*) [Semiring R] (a : List ℕ) :
    (poly R a).degree < a.length := by
  rw [degree_lt_iff_coeff_zero]
  induction a with
  | nil => simp [poly]
  | cons c cs ih =>
    intro i hi
    cases i with
    | zero => simp at hi
    | succ i =>
      have h : cs.length ≤ i := by simpa using hi
      simp [poly, coeff_X_mul, ih i h]

private theorem intRow_monic (n : ℕ) : (intRow n).Monic := by
  apply monic_X_pow_add
  simpa [row] using degree_poly_lt_length ℤ (row n)

private theorem intRow_degree (n : ℕ) : (intRow n).natDegree = n := by
  apply natDegree_eq_of_degree_eq_some
  have h : (poly ℤ (row n)).degree < (X ^ n : ℤ[X]).degree := by
    rw [degree_X_pow]
    simpa [row] using degree_poly_lt_length ℤ (row n)
  rw [intRow, degree_add_eq_left_of_degree_lt h, degree_X_pow]

private def negRow (p n : ℕ) : List ℕ := (row n).map (fun c => p - c % p)

private theorem poly_negMod {p : ℕ} [Fact p.Prime] (a : List ℕ) :
    poly (ZMod p) (a.map (fun c => p - c % p)) = -poly (ZMod p) a := by
  induction a with
  | nil => simp [poly]
  | cons c cs ih =>
    simp only [List.map_cons, poly, ih,
      Nat.cast_sub (Nat.mod_lt c (Fact.out : p.Prime).pos).le, ZMod.natCast_self,
      ZMod.natCast_mod, zero_sub, map_neg]
    ring

private theorem intRow_map_zmod {p : ℕ} [Fact p.Prime] (n : ℕ) :
    (intRow n).map (Int.castRingHom (ZMod p)) = modulus p (negRow p n) := by
  rw [intRow, modulus, negRow, Polynomial.map_add, Polynomial.map_pow, map_X, poly_map,
    poly_negMod, sub_neg_eq_add]
  simp [row]

private theorem row_degree_constraint {p n m a : ℕ} [Fact p.Prime] (hn : 0 < n) (ha : 0 < a)
    (hpow : powX p (negRow p n) (p ^ a) = xVec (negRow p n))
    (tests : List (ℕ × List ℕ))
    (htests : ∀ t ∈ tests, t.2.length ≤ (negRow p n).length ∧
      mulMod p (negRow p n) (frobeniusDiff p (negRow p n) t.1) t.2 = oneVec (negRow p n))
    (harith : ∀ d ∈ Finset.Icc 1 a, d ∣ a → (∀ t ∈ tests, ¬ d ∣ t.1) → m ∣ d)
    (q : ℤ[X]) (hmonic : q.Monic) (hq : q ∣ intRow n) : m ∣ q.natDegree := by
  let φ := Int.castRingHom (ZMod p)
  have hdvd := Polynomial.map_dvd φ hq
  rw [intRow_map_zmod] at hdvd
  have hlen : 0 < (negRow p n).length := by simpa [negRow, row] using hn
  rw [← hmonic.natDegree_map φ]
  exact modular_degree_constraint hlen ha hpow tests htests harith _ hdvd

private theorem irreducible_row {n : ℕ} (hn : 0 < n)
    (h : ∀ q : ℤ[X], q.Monic → q ∣ intRow n → n ∣ q.natDegree) :
    Irreducible (fibPoly n) := by
  rw [← intRow_map_rat]
  apply (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    (intRow_monic n).isPrimitive).mp
  have hne : intRow n ≠ 1 := by
    intro heq
    have hz : n = 0 := by rw [← intRow_degree n, heq, natDegree_one]
    omega
  apply ((intRow_monic n).irreducible_iff_lt_natDegree_lt hne).mpr
  intro q hq hmem hdvd
  have ⟨hq0, hqle⟩ := Finset.mem_Ioc.mp hmem
  rw [intRow_degree] at hqle
  have := Nat.le_of_dvd hq0 (h q hq hdvd)
  omega

/-!
In each test pair, the first entry is the Frobenius index and the second is a list of
coefficients of the inverse of `X^(p^j) - X` in the quotient by the reduced row polynomial.
-/

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem irreducible_4 : Irreducible (fibPoly 4) := by
  apply irreducible_row (by decide)
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact row_degree_constraint (p := 5) (n := 4) (m := 4) (a := 4)
    (by decide) (by decide) (by decide +kernel)
    [(2, [2, 1, 1, 1])]
    (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem irreducible_6 : Irreducible (fibPoly 6) := by
  apply irreducible_row (by decide)
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  exact row_degree_constraint (p := 19) (n := 6) (m := 6) (a := 6)
    (by decide) (by decide) (by decide +kernel)
    [(2, [1, 4, 10, 6, 7, 1]), (3, [0, 4, 5, 10, 14, 16])]
    (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem irreducible_8 : Irreducible (fibPoly 8) := by
  apply irreducible_row (by decide)
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact row_degree_constraint (p := 5) (n := 8) (m := 8) (a := 8)
    (by decide) (by decide) (by decide +kernel)
    [(4, [2, 2, 2, 3, 0, 2, 4, 1])]
    (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem irreducible_10 : Irreducible (fibPoly 10) := by
  apply irreducible_row (by decide)
  have : Fact (Nat.Prime 23) := ⟨by decide⟩
  exact row_degree_constraint (p := 23) (n := 10) (m := 10) (a := 10)
    (by decide) (by decide) (by decide +kernel)
    [(2, [2, 19, 12, 12, 5, 8, 18, 16, 11, 21]),
     (5, [1, 7, 4, 2, 10, 0, 21, 15, 3, 3])]
    (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem irreducible_12 : Irreducible (fibPoly 12) := by
  apply irreducible_row (by decide)
  have : Fact (Nat.Prime 79) := ⟨by decide⟩
  exact row_degree_constraint (p := 79) (n := 12) (m := 12) (a := 12)
    (by decide) (by decide) (by decide +kernel)
    [(4, [74, 6, 19, 74, 3, 42, 58, 1, 43, 20, 3, 63]),
     (6, [42, 72, 25, 18, 2, 16, 11, 35, 40, 75, 20, 52])]
    (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem irreducible_14 : Irreducible (fibPoly 14) := by
  apply irreducible_row (by decide)
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact row_degree_constraint (p := 13) (n := 14) (m := 14) (a := 14)
    (by decide) (by decide) (by decide +kernel)
    [(2, [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5]),
     (7, [11, 4, 11, 4, 11, 4, 11, 10, 2, 10, 2, 10, 2, 10])]
    (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem irreducible_16 : Irreducible (fibPoly 16) := by
  apply irreducible_row (by decide)
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact row_degree_constraint (p := 5) (n := 16) (m := 16) (a := 16)
    (by decide) (by decide) (by decide +kernel)
    [(8, [2, 4, 0, 4, 0, 1, 0, 3, 0, 3, 1, 2, 0, 2, 0, 1])]
    (by decide +kernel) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem irreducible_18 : Irreducible (fibPoly 18) := by
  apply irreducible_row (by decide)
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : Fact (Nat.Prime 73) := ⟨by decide⟩
  intro q hq hdvd
  -- Modulo 5 the factor degrees are even. Modulo 73 they are multiples of 9.
  have h2 := row_degree_constraint (p := 5) (n := 18) (m := 2) (a := 6)
    (by decide) (by decide) (by decide +kernel)
    [(3, [2, 4, 2, 1, 0, 0, 4, 0, 2, 3, 3, 4, 1, 1, 3, 4, 4, 2])]
    (by decide +kernel) (by decide) q hq hdvd
  have h9 := row_degree_constraint (p := 73) (n := 18) (m := 9) (a := 9)
    (by decide) (by decide) (by decide +kernel)
    [(3, [53, 13, 26, 57, 57, 49, 37, 48, 25, 22, 15, 67, 63, 61, 54, 61, 25, 59])]
    (by decide +kernel) (by decide) q hq hdvd
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 9) h2 h9

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem irreducible_20 : Irreducible (fibPoly 20) := by
  apply irreducible_row (by decide)
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact row_degree_constraint (p := 13) (n := 20) (m := 20) (a := 20)
    (by decide) (by decide) (by decide +kernel)
    [(4, [10, 10, 10, 5, 11, 1, 6, 2, 12, 8, 9, 12, 11, 12, 11, 12, 3, 2, 6, 1]),
     (10, [2, 1, 6, 1, 10, 1, 1, 10, 6, 10, 11, 10, 3, 10, 1, 10, 5, 10, 9, 10])]
    (by decide +kernel) (by decide)

end A010048

theorem OMA.solution : OMA.R_oeis_a010048_R2.H2 := by
  intro n hn hlow hhigh
  obtain ⟨k, hk⟩ := hn
  have hn' : n = 4 ∨ n = 6 ∨ n = 8 ∨ n = 10 ∨ n = 12 ∨
      n = 14 ∨ n = 16 ∨ n = 18 ∨ n = 20 := by omega
  rcases hn' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact A010048.irreducible_4
  · exact A010048.irreducible_6
  · exact A010048.irreducible_8
  · exact A010048.irreducible_10
  · exact A010048.irreducible_12
  · exact A010048.irreducible_14
  · exact A010048.irreducible_16
  · exact A010048.irreducible_18
  · exact A010048.irreducible_20
