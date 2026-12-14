import OMAReductions.R_oeis_a002893_R1_H2_R1
import Mathlib

open Polynomial

namespace SunFinite

abbrev Coeffs := List ℕ

private noncomputable def poly (p : ℕ) : Coeffs → (ZMod p)[X]
  | [] => 0
  | c :: cs => C (c : ZMod p) + X * poly p cs

private def add (p : ℕ) : Coeffs → Coeffs → Coeffs
  | [], b => b
  | a, [] => a
  | c :: cs, d :: ds => (c + d) % p :: add p cs ds

private def scale (p c : ℕ) (a : Coeffs) : Coeffs := a.map fun x => (c * x) % p

private def mul (p : ℕ) (a b : Coeffs) : Coeffs :=
  a.foldr (fun c acc => add p (scale p c b) (0 :: acc)) []

/-- Remove all high zero coefficients so list length measures degree. -/
private def trim : Coeffs → Coeffs
  | [] => []
  | c :: cs =>
    let tail := trim cs
    if tail.isEmpty && c == 0 then [] else c :: tail

private theorem poly_add (p : ℕ) (a b : Coeffs) :
    poly p (add p a b) = poly p a + poly p b := by
  induction a generalizing b with
  | nil => simp [add, poly]
  | cons c a ih =>
    cases b with
    | nil => simp [add, poly]
    | cons d b =>
      simp [add, poly, ZMod.natCast_mod, Nat.cast_add, ih, mul_add, add_assoc, add_left_comm]

private theorem poly_scale (p c : ℕ) (a : Coeffs) :
    poly p (scale p c a) = C (c : ZMod p) * poly p a := by
  induction a with
  | nil => simp [scale, poly]
  | cons x xs ih =>
    simp only [scale, List.map_cons, poly, ZMod.natCast_mod, Nat.cast_mul, map_mul] at ih ⊢
    rw [ih]
    ring

private theorem poly_trim (p : ℕ) (a : Coeffs) : poly p (trim a) = poly p a := by
  induction a with
  | nil => rfl
  | cons c cs ih =>
    change poly p (if (trim cs).isEmpty && c == 0 then [] else c :: trim cs) = _
    split
    · rename_i h
      simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at h
      rcases h with ⟨ht, rfl⟩
      rw [ht, poly] at ih
      simp [poly, ← ih]
    · rw [poly, ih, poly]

private theorem poly_shift (p e : ℕ) (a : Coeffs) :
    poly p (List.replicate e 0 ++ a) = X ^ e * poly p a := by
  induction e with
  | zero => simp
  | succ e ih => simp [List.replicate_succ, poly, ih, pow_succ', mul_assoc]

private theorem ofDigits_add {R : Type*} [Semiring R] (x : R) (a b : Coeffs) :
    Nat.ofDigits x (add 0 a b) = Nat.ofDigits x a + Nat.ofDigits x b := by
  induction a generalizing b with
  | nil => simp [add, Nat.ofDigits]
  | cons c a ih =>
    cases b with
    | nil => simp [add, Nat.ofDigits]
    | cons d b =>
      simp [add, Nat.ofDigits, Nat.cast_add, ih, mul_add, add_assoc, add_left_comm]

private theorem ofDigits_scale {R : Type*} [CommSemiring R] (x : R) (c : ℕ) (a : Coeffs) :
    Nat.ofDigits x (scale 0 c a) = (c : R) * Nat.ofDigits x a := by
  induction a with
  | nil => simp [scale, Nat.ofDigits]
  | cons d a ih =>
    simp only [scale, List.map_cons, Nat.mod_zero, Nat.ofDigits, Nat.cast_mul] at ih ⊢
    rw [ih]
    ring

private theorem ofDigits_mul {R : Type*} [CommSemiring R] (x : R) (a b : Coeffs) :
    Nat.ofDigits x (mul 0 a b) = Nat.ofDigits x a * Nat.ofDigits x b := by
  induction a with
  | nil => simp [mul, Nat.ofDigits]
  | cons c a ih =>
    simp only [mul, List.foldr_cons] at ih ⊢
    rw [ofDigits_add, ofDigits_scale, Nat.ofDigits, Nat.cast_zero, zero_add, ih, Nat.ofDigits]
    ring

private theorem poly_ofDigits (p : ℕ) (a : Coeffs) : poly p a = Nat.ofDigits (X : (ZMod p)[X]) a := by
  induction a with
  | nil => rfl
  | cons c a ih => simp [poly, Nat.ofDigits, ih]

private theorem poly_add_raw (p : ℕ) (a b : Coeffs) :
    poly p (add 0 a b) = poly p a + poly p b := by
  simp [poly_ofDigits, ofDigits_add]

private theorem poly_scale_raw (p c : ℕ) (a : Coeffs) :
    poly p (scale 0 c a) = C (c : ZMod p) * poly p a := by
  rw [poly_ofDigits, ofDigits_scale, ← poly_ofDigits]
  simp

private theorem poly_append_zeroes (p : ℕ) (a : Coeffs) (k : ℕ) :
    poly p (a ++ List.replicate k 0) = poly p a := by
  induction a with
  | nil => simpa [poly] using (poly_shift p k [])
  | cons c a ih => simp [poly, ih]

/-- A base-`base` encoding determines the polynomial of its digits, even with high zeroes. -/
private theorem poly_eq_of_encoding (p : ℕ) {base : ℕ} (hb : 1 < base) {a b : Coeffs}
    (ha : ∀ x ∈ a, x < base) (hc : ∀ x ∈ b, x < base)
    (heq : Nat.ofDigits base a = Nat.ofDigits base b) : poly p a = poly p b := by
  let size := max a.length b.length
  let aa := a ++ List.replicate (size - a.length) 0
  let bb := b ++ List.replicate (size - b.length) 0
  have hlen : aa.length = bb.length := by
    simp only [aa, bb, List.length_append, List.length_replicate]
    dsimp [size]
    omega
  have hdigits : Nat.ofDigits base aa = Nat.ofDigits base bb := by
    simpa [aa, bb, Nat.ofDigits_append, Nat.ofDigits_replicate_zero] using heq
  have hbound (l : Coeffs) (k : ℕ) (hl : ∀ x ∈ l, x < base) :
      ∀ x ∈ l ++ List.replicate k 0, x < base := by
    intro x hx
    rcases List.mem_append.mp hx with hm | hm
    · exact hl x hm
    · have he : x = 0 := List.eq_of_mem_replicate hm
      omega
  have h := Nat.ofDigits_inj_of_len_eq hb hlen (hbound _ _ ha) (hbound _ _ hc) hdigits
  simpa [aa, bb, poly_append_zeroes] using congrArg (poly p) h

/-- Multiply coefficient lists by packing them into a base larger than the resulting coefficients. -/
private def packedMul (p : ℕ) (a b : Coeffs) : Coeffs :=
  let base := a.sum * b.sum + 2
  (Nat.digits base (Nat.ofDigits base a * Nat.ofDigits base b)).map (· % p)

private theorem poly_modCoeffs (p : ℕ) (a : Coeffs) :
    poly p (a.map (· % p)) = poly p a := by
  induction a with
  | nil => rfl
  | cons c a ih => simp [poly, ZMod.natCast_mod, ih]

private theorem packedMul_sound (p : ℕ) (a b : Coeffs) :
    poly p (packedMul p a b) = poly p a * poly p b := by
  let base := a.sum * b.sum + 2
  have hb : 1 < base := by dsimp [base]; omega
  have hsum : (mul 0 a b).sum = a.sum * b.sum := by
    simp only [← Nat.ofDigits_one, ofDigits_mul]
  rw [packedMul, poly_modCoeffs]
  change poly p (Nat.digits base (Nat.ofDigits base a * Nat.ofDigits base b)) = _
  calc
    _ = poly p (mul 0 a b) := poly_eq_of_encoding p hb
      (fun _ hx => Nat.digits_lt_base hb hx)
      (fun x hx => by
        have hle := List.le_sum_of_mem hx
        dsimp [base]
        omega)
      (by rw [Nat.ofDigits_digits, ofDigits_mul])
    _ = _ := by simp [poly_ofDigits, ofDigits_mul]

private def combination : Coeffs → List Coeffs → Coeffs
  | c :: cs, b :: bs => add 0 (scale 0 c b) (combination cs bs)
  | _, _ => []

private def packedCombinationValue (base : ℕ) (a : Coeffs) (basis : List Coeffs) : ℕ :=
  (List.zipWith (fun c b => c * Nat.ofDigits base b) a basis).sum

private theorem ofDigits_combination (base : ℕ) (a : Coeffs) (basis : List Coeffs) :
    Nat.ofDigits base (combination a basis) = packedCombinationValue base a basis := by
  induction a generalizing basis with
  | nil => simp [combination, packedCombinationValue]
  | cons c cs ih =>
    cases basis with
    | nil => simp [combination, packedCombinationValue]
    | cons b bs => simp [combination, packedCombinationValue, ih, ofDigits_add, ofDigits_scale]

/-- Certificate coefficients are stored as digits in base 4096, least significant first. -/
private def decode (packed : ℕ) : Coeffs := Nat.digits 4096 packed

private theorem poly_one (p : ℕ) : poly p [1] = 1 := by simp [poly]

private theorem poly_X (p : ℕ) : poly p [0, 1] = X := by simp [poly]

/-- Reuse the integer encodings of the basis throughout the Frobenius orbit. -/
private def encodeBasis (basis : List Coeffs) : ℕ × List ℕ :=
  let base := 4096 * (basis.map List.sum).sum + 2
  (base, basis.map (Nat.ofDigits base))

private def applyPackedBasis (p : ℕ) (a : Coeffs) (basis : ℕ × List ℕ) : Coeffs :=
  (Nat.digits basis.1 ((List.zipWith (· * ·) a basis.2).sum)).map (· % p)

private theorem packed_weight_le (a : Coeffs) (basis : List Coeffs)
    (h : ∀ c ∈ a, c < 4096) :
    packedCombinationValue 1 a basis ≤ 4096 * (basis.map List.sum).sum := by
  induction a generalizing basis with
  | nil => simp [packedCombinationValue]
  | cons c cs ih =>
    cases basis with
    | nil => simp [packedCombinationValue]
    | cons b bs =>
      have hc : c ≤ 4096 := (h c List.mem_cons_self).le
      have ht := ih bs (fun d hd => h d (List.mem_cons_of_mem _ hd))
      simp only [packedCombinationValue, List.zipWith_cons_cons, List.sum_cons, List.map_cons,
        Nat.ofDigits_one] at ht ⊢
      rw [mul_add]
      exact Nat.add_le_add (Nat.mul_le_mul_right b.sum hc) ht

private theorem packed_zip_sum (base : ℕ) (a : Coeffs) (basis : List Coeffs) :
    (List.zipWith (· * ·) a (basis.map (Nat.ofDigits base))).sum =
      packedCombinationValue base a basis := by
  induction a generalizing basis with
  | nil => simp [packedCombinationValue]
  | cons c cs ih => cases basis <;> simp [packedCombinationValue, ih]

private theorem applyPackedBasis_sound (p : ℕ) (a : Coeffs) (basis : List Coeffs)
    (h : ∀ c ∈ a, c < 4096) :
    poly p (applyPackedBasis p a (encodeBasis basis)) = poly p (combination a basis) := by
  let base := 4096 * (basis.map List.sum).sum + 2
  have hb : 1 < base := by dsimp [base]; omega
  have hsum : (combination a basis).sum ≤ 4096 * (basis.map List.sum).sum := by
    rw [← Nat.ofDigits_one, ofDigits_combination]
    exact packed_weight_le a basis h
  simp only [applyPackedBasis, encodeBasis, poly_modCoeffs, packed_zip_sum]
  exact poly_eq_of_encoding p hb (fun _ hx => Nat.digits_lt_base hb hx)
    (fun x hx => by
      have hle := List.le_sum_of_mem hx
      dsimp [base]
      omega)
    (by rw [Nat.ofDigits_digits, ofDigits_combination])

private def checkBezout (p : ℕ) (f a : Coeffs) (w : ℕ × ℕ) : Bool :=
  trim (add p (packedMul p (decode w.1) f) (packedMul p (decode w.2) a)) == [1]

private theorem bezout_sound {p : ℕ} {f a : Coeffs} {w : ℕ × ℕ}
    (h : checkBezout p f a w = true) : IsCoprime (poly p f) (poly p a) := by
  refine ⟨poly p (decode w.1), poly p (decode w.2), ?_⟩
  have e := congrArg (poly p) (beq_iff_eq.mp h)
  rwa [poly_trim, poly_add, packedMul_sound, packedMul_sound, poly_one] at e

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a002893.R2.H3.R1.H2.R1.lean (via LTS Wiki)
private theorem coprime_of_remainder {p : ℕ} {f a r : (ZMod p)[X]}
    (hm : AdjoinRoot.mk f a = AdjoinRoot.mk f r) (hc : IsCoprime f r) :
    IsCoprime f a := by
  have hd : f ∣ a - r := AdjoinRoot.mk_eq_zero.mp (by rw [map_sub, hm, sub_self])
  obtain ⟨q, hq⟩ := hd
  obtain ⟨u, v, hv⟩ := hc
  refine ⟨u - v * q, v, ?_⟩
  linear_combination hv + v * hq

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a002893.R2.H3.R1.H2.R1.lean (via LTS Wiki)
private theorem frobenius_transport {p : ℕ} [Fact p.Prime] {f a b : (ZMod p)[X]}
    (h : AdjoinRoot.mk f (X ^ p) = AdjoinRoot.mk f b) :
    (AdjoinRoot.mk f a) ^ p = aeval (AdjoinRoot.mk f b) a := by
  rw [← map_pow, ← ZMod.expand_card, Polynomial.expand_eq_comp_X_pow, ← AdjoinRoot.aeval_eq,
    Polynomial.aeval_comp, AdjoinRoot.aeval_eq, h]

private theorem poly_negX {p : ℕ} [Fact p.Prime] : poly p [0, p - 1] = -X := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_le
  simp [poly, Nat.cast_sub hp]

/-- Cancels the high coefficient when `inverse` inverts the leading coefficient of `b`.
Soundness only needs the fact that the step adds a multiple of `b`. -/
private def subtractLead (p : ℕ) (b : Coeffs) (inverse : ℕ) (a : Coeffs) : Coeffs :=
  let coefficient := p - a.getLastD 0 * inverse % p
  trim (add p a (List.replicate (a.length - b.length) 0 ++ scale p coefficient b))

private def reduce (p : ℕ) (b : Coeffs) (inverse : ℕ) : ℕ → Coeffs → Coeffs
  | 0, a => a
  | fuel + 1, a =>
    if a.length < b.length then a else
      reduce p b inverse fuel (subtractLead p b inverse a)

private def rem (p : ℕ) (b : Coeffs) (inverse : ℕ) (a : Coeffs) : Coeffs :=
  reduce p b inverse a.length (trim a)

private theorem reduce_sound (p : ℕ) (b : Coeffs) (inverse fuel : ℕ) (a : Coeffs) :
    AdjoinRoot.mk (poly p b) (poly p (reduce p b inverse fuel a)) =
      AdjoinRoot.mk (poly p b) (poly p a) := by
  induction fuel generalizing a with
  | zero => rfl
  | succ fuel ih =>
    unfold reduce
    split
    · rfl
    · rw [ih]
      simp [subtractLead, poly_trim, poly_add, poly_scale, poly_shift,
        AdjoinRoot.mk_self]

private theorem rem_sound (p : ℕ) (b : Coeffs) (inverse : ℕ) (a : Coeffs) :
    AdjoinRoot.mk (poly p b) (poly p (rem p b inverse a)) =
      AdjoinRoot.mk (poly p b) (poly p a) := by
  rw [rem, reduce_sound, poly_trim]


private def iterBasis (next : Coeffs → Coeffs) : ℕ → Coeffs → List Coeffs
  | 0, _ => []
  | n + 1, a => a :: iterBasis next n (next a)

@[simp] private theorem iterBasis_length (next : Coeffs → Coeffs) (n : ℕ) (a : Coeffs) :
    (iterBasis next n a).length = n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp [iterBasis, ih]

private theorem iterBasis_sound (p : ℕ) (f a c x : Coeffs) (next : Coeffs → Coeffs) (n : ℕ)
    (hnext : ∀ v, AdjoinRoot.mk (poly p f) (poly p (next v)) =
      AdjoinRoot.mk (poly p f) (poly p v) * AdjoinRoot.mk (poly p f) (poly p x))
    (hn : a.length ≤ n) :
    AdjoinRoot.mk (poly p f) (poly p (combination a (iterBasis next n c))) =
      AdjoinRoot.mk (poly p f) (poly p c) *
      aeval (AdjoinRoot.mk (poly p f) (poly p x)) (poly p a) := by
  induction a generalizing c n with
  | nil => simp [poly, combination]
  | cons d ds ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      simp only [iterBasis, combination, poly_add_raw, poly_scale_raw, poly, map_add, map_mul,
        aeval_C, aeval_X]
      rw [ih _ _ (by simpa using hn), hnext]
      simp only [map_natCast]
      ring

private def reductionBasis (p n : ℕ) (f : Coeffs) : List Coeffs :=
  iterBasis (fun a => rem p f 1 (0 :: a)) (2 * n + 1) [1]

private def multiplyMod (p n : ℕ) (f : Coeffs) (basis : ℕ × List ℕ) (a b : Coeffs) : Coeffs :=
  let product := packedMul p a b
  if product.length ≤ 2 * n + 1 then trim (applyPackedBasis p product basis)
  else rem p f 1 product

private theorem map_modCoeffs_small {p : ℕ} (hp : 0 < p) (hpbound : p ≤ 4096) (a : Coeffs) :
    ∀ c ∈ a.map (· % p), c < 4096 := by
  intro c hc
  obtain ⟨d, _, rfl⟩ := List.mem_map.mp hc
  exact (Nat.mod_lt d hp).trans_le hpbound

private theorem multiplyMod_sound {p n : ℕ} (hp : 0 < p) (hpbound : p ≤ 4096) (f a b : Coeffs) :
    AdjoinRoot.mk (poly p f)
        (poly p (multiplyMod p n f (encodeBasis (reductionBasis p n f)) a b)) =
      AdjoinRoot.mk (poly p f) (poly p a) * AdjoinRoot.mk (poly p f) (poly p b) := by
  unfold multiplyMod
  dsimp only
  split
  · rename_i hlen
    have hstep (v : Coeffs) : AdjoinRoot.mk (poly p f) (poly p (rem p f 1 (0 :: v))) =
        AdjoinRoot.mk (poly p f) (poly p v) * AdjoinRoot.mk (poly p f) (poly p [0, 1]) := by
      rw [rem_sound, poly, Nat.cast_zero, map_zero, zero_add, poly_X, map_mul, mul_comm]
    have hsmall : ∀ c ∈ packedMul p a b, c < 4096 := by
      intro c hc
      unfold packedMul at hc
      exact map_modCoeffs_small hp hpbound _ c hc
    rw [poly_trim, applyPackedBasis_sound _ _ _ hsmall,
      reductionBasis, iterBasis_sound p f _ [1] [0, 1] _ _ hstep hlen,
      poly_one, map_one, one_mul, poly_X]
    change aeval (AdjoinRoot.root (poly p f)) (poly p (packedMul p a b)) = _
    rw [AdjoinRoot.aeval_eq, packedMul_sound, map_mul]
  · rw [rem_sound, packedMul_sound, map_mul]

private def powMod (p n : ℕ) (f : Coeffs) (basis : ℕ × List ℕ) (a : Coeffs) : ℕ → Coeffs :=
  Nat.binaryRec [1] fun b _ r =>
    let square := multiplyMod p n f basis r r
    if b then multiplyMod p n f basis square a else square

private theorem powMod_sound (p n : ℕ) (hp : 0 < p) (hpbound : p ≤ 4096) (f a : Coeffs) (e : ℕ) :
    AdjoinRoot.mk (poly p f)
        (poly p (powMod p n f (encodeBasis (reductionBasis p n f)) a e)) =
      (AdjoinRoot.mk (poly p f) (poly p a)) ^ e := by
  induction e using Nat.binaryRec' with
  | zero => simp [powMod, poly_one]
  | bit b e hb ih =>
    unfold powMod at ih ⊢
    rw [Nat.binaryRec_eq b e (Or.inr hb)]
    cases b
    · simp only [Nat.bit_false, Bool.false_eq_true, if_false]
      rw [multiplyMod_sound hp hpbound, ih, mul_comm 2 e, pow_mul, pow_two]
    · simp only [Nat.bit_true, if_true]
      rw [multiplyMod_sound hp hpbound, multiplyMod_sound hp hpbound, ih,
        mul_comm 2 e, pow_succ, pow_mul, pow_two]

private def frobeniusBasis (p n : ℕ) (f x : Coeffs) : List Coeffs :=
  let basis := encodeBasis (reductionBasis p n f)
  iterBasis (fun a => multiplyMod p n f basis a x) n [1]

private theorem fast_frobenius_sound {p n : ℕ} [Fact p.Prime] (hpbound : p ≤ 4096)
    (f x a : Coeffs) (hlen : a.length ≤ n) (hsmall : ∀ c ∈ a, c < 4096)
    (hx : AdjoinRoot.mk (poly p f) (X ^ p) = AdjoinRoot.mk (poly p f) (poly p x)) :
    AdjoinRoot.mk (poly p f) (poly p (applyPackedBasis p a (encodeBasis (frobeniusBasis p n f x)))) =
      (AdjoinRoot.mk (poly p f) (poly p a)) ^ p := by
  rw [applyPackedBasis_sound _ _ _ hsmall, frobeniusBasis,
    iterBasis_sound p f a [1] x _ _ (fun a => multiplyMod_sound (Fact.out : p.Prime).pos hpbound f a x) hlen,
    poly_one, map_one, one_mul, frobenius_transport hx]

private def testAt (p n d : ℕ) (f a : Coeffs) (w : List (ℕ × ℕ × ℕ)) : Bool :=
  if d ∣ n ∧ (n / d).Prime then
    match w.find? (fun entry => entry.1 == d) with
    | none => false
    | some (_, u, v) => checkBezout p f (add p a [0, p - 1]) (u, v)
  else true

private theorem testAt_sound {p n d : ℕ} [Fact p.Prime] {f a : Coeffs} {w : List (ℕ × ℕ × ℕ)}
    (h : testAt p n d f a w = true) (hd : d ∣ n) (hq : (n / d).Prime) :
    IsCoprime (poly p f) (poly p a - X) := by
  rw [testAt, if_pos ⟨hd, hq⟩] at h
  cases hfind : w.find? (fun entry => entry.1 == d) with
  | none => simp [hfind] at h
  | some entry =>
    rcases entry with ⟨j, u, v⟩
    rw [hfind] at h
    simpa [poly_add, poly_negX, sub_eq_add_neg] using bezout_sound h

private def checkOrbit (p n : ℕ) (f : Coeffs) (basis : ℕ × List ℕ) (w : List (ℕ × ℕ × ℕ)) :
    ℕ → ℕ → Coeffs → Bool
  | 0, _, a => trim a == [0, 1]
  | fuel + 1, k, a =>
    let next := applyPackedBasis p a basis
    decide (a.length ≤ n) && testAt p n (k + 1) f next w &&
      checkOrbit p n f basis w fuel (k + 1) next

private theorem checkOrbit_sound {p n k fuel : ℕ} [Fact p.Prime] {f x a : Coeffs}
    {w : List (ℕ × ℕ × ℕ)} (hpbound : p ≤ 4096)
    (hx : AdjoinRoot.mk (poly p f) (X ^ p) = AdjoinRoot.mk (poly p f) (poly p x))
    (ha : AdjoinRoot.mk (poly p f) (X ^ (p ^ k)) = AdjoinRoot.mk (poly p f) (poly p a))
    (hsmall : ∀ c ∈ a, c < 4096)
    (h : checkOrbit p n f (encodeBasis (frobeniusBasis p n f x)) w fuel k a = true) :
    AdjoinRoot.mk (poly p f) (X ^ (p ^ (k + fuel))) = AdjoinRoot.mk (poly p f) X ∧
    ∀ d : ℕ, k < d → d ≤ k + fuel → d ∣ n → (n / d).Prime →
      IsCoprime (poly p f) (X ^ (p ^ d) - X) := by
  induction fuel generalizing k a with
  | zero =>
    have e : trim a = [0, 1] := by simpa [checkOrbit] using h
    have he : poly p a = X := by simpa [poly_trim, poly_X] using congrArg (poly p) e
    exact ⟨by simpa [he] using ha, fun _ hlt hle => (not_lt_of_ge hle hlt).elim⟩
  | succ fuel ih =>
    simp only [checkOrbit, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hlen, htest⟩, hnext⟩ := h
    let r := applyPackedBasis p a (encodeBasis (frobeniusBasis p n f x))
    have hr : AdjoinRoot.mk (poly p f) (X ^ (p ^ (k + 1))) =
        AdjoinRoot.mk (poly p f) (poly p r) := by
      rw [pow_succ, pow_mul, map_pow, ha, ← fast_frobenius_sound hpbound f x a hlen hsmall hx]
    have hsmall' : ∀ c ∈ r, c < 4096 := map_modCoeffs_small (Fact.out : p.Prime).pos hpbound _
    obtain ⟨hfinish, hlater⟩ := ih hr hsmall' hnext
    refine ⟨by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hfinish, ?_⟩
    intro d hlt hle hd hp
    by_cases hfirst : d = k + 1
    · subst d
      apply coprime_of_remainder _ (testAt_sound htest hd hp)
      rw [map_sub, map_sub, hr]
    · exact hlater d (by omega) (by omega) hd hp

private def sunCoefficients (n p : ℕ) : Coeffs :=
  (List.range (n + 1)).map fun i =>
    (Nat.fast_choose n (n - i) ^ 2 * Nat.fast_choose (2 * (n - i)) (n - i)) % p

private abbrev Certificate := List (ℕ × ℕ × ℕ)

private def certificate (n p : ℕ) (c : Certificate) : Bool :=
  let f := sunCoefficients n p
  let x := powMod p n f (encodeBasis (reductionBasis p n f)) [0, 1] p
  checkOrbit p n f (encodeBasis (frobeniusBasis p n f x)) c n 0 [0, 1]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a002893.R2.H3.R1.H2.R1.lean (via LTS Wiki)
-- This version checks only the exponents n/q for prime factors q of n.
private theorem irreducible_of_frobenius {p n : ℕ} [Fact p.Prime]
    {f : (ZMod p)[X]} (hf : f.Monic) (hdeg : f.natDegree = n) (hn : 0 < n)
    (hall : f ∣ X ^ (p ^ n) - X)
    (hcheck : ∀ d : ℕ, 0 < d → d ≤ n → d ∣ n → (n / d).Prime →
      IsCoprime f (X ^ (p ^ d) - X)) : Irreducible f := by
  have hf1 : f ≠ 1 := by
    intro he
    rw [he, natDegree_one] at hdeg
    omega
  apply (hf.irreducible_iff_degree_lt hf1).2
  intro q hq hqd
  by_contra hnu
  have hq0 : q ≠ 0 := by
    intro he
    subst q
    exact hf.ne_zero (zero_dvd_iff.mp hqd)
  have hqPos : 0 < q.degree := degree_pos_of_not_isUnit_of_dvd_monic hf hnu hqd
  obtain ⟨g, hg, hgd⟩ := exists_irreducible_of_degree_pos hqPos
  have hqBound : q.natDegree ≤ n / 2 := by
    rw [← hdeg]
    exact natDegree_le_iff_degree_le.mpr hq
  have hgBound := (natDegree_le_of_dvd hgd hq0).trans hqBound
  have hgPos := hg.natDegree_pos
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hdiv : g.natDegree ∣ n :=
    hg.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mpr (by
      simpa only [Nat.card_zmod] using (hgd.trans hqd).trans hall)
  obtain ⟨c, hc⟩ := hdiv
  have hc' : 1 < c := by
    by_contra! hbad
    have hsmall := Nat.mul_le_mul_left g.natDegree hbad
    omega
  let ell := c.minFac
  have hell : ell.Prime := Nat.minFac_prime (by omega : c ≠ 1)
  obtain ⟨v, hv⟩ := Nat.minFac_dvd c
  let d := g.natDegree * v
  have hnd : n = d * ell := by rw [hc, hv]; simp only [d, ell]; ring
  have hd : 0 < d := by
    by_contra! hzero
    have hd0 : d = 0 := by omega
    rw [hd0, zero_mul] at hnd
    omega
  have hdn : d ∣ n := ⟨ell, hnd⟩
  have hprime : (n / d).Prime := by rw [hnd, Nat.mul_div_cancel_left _ hd]; exact hell
  have hFrob : g ∣ (X ^ (p ^ d) - X : (ZMod p)[X]) := by
    have e := hg.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp (show g.natDegree ∣ d from ⟨v, rfl⟩)
    simpa only [Nat.card_zmod] using e
  exact hg.not_isUnit
    ((hcheck d hd (Nat.le_of_dvd hn hdn) hdn hprime).isUnit_of_dvd' (hgd.trans hqd) hFrob)


private theorem certificate_sound {p n : ℕ} [Fact p.Prime] {c : Certificate}
    (hn : 0 < n) (hpbound : p ≤ 4096) (hm : (poly p (sunCoefficients n p)).Monic)
    (hdeg : (poly p (sunCoefficients n p)).natDegree = n)
    (h : certificate n p c = true) : Irreducible (poly p (sunCoefficients n p)) := by
  let f := sunCoefficients n p
  let basis := encodeBasis (reductionBasis p n f)
  let x := powMod p n f basis [0, 1] p
  have hx : AdjoinRoot.mk (poly p f) (X ^ p) = AdjoinRoot.mk (poly p f) (poly p x) := by
    simp [x, basis, powMod_sound p n (Fact.out : p.Prime).pos hpbound, poly_X]
  have ⟨hfinish, htests⟩ := checkOrbit_sound (k := 0) (fuel := n) hpbound hx
    (a := [0, 1]) (by simp [poly_X]) (by simp) h
  apply irreducible_of_frobenius hm hdeg hn
  · apply AdjoinRoot.mk_eq_zero.mp
    simp only [Nat.zero_add] at hfinish
    rw [map_sub, hfinish, sub_self]
  · simpa using htests

end SunFinite

namespace SunFinite

private theorem poly_coeff (p : ℕ) (a : Coeffs) (i : ℕ) :
    (poly p a).coeff i = (a.getD i 0 : ZMod p) := by
  induction a generalizing i with
  | nil => simp [poly]
  | cons c cs ih => cases i <;> simp [poly, coeff_X_mul, ih]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a002893.R2.H3.R1.H2.R1.lean (via LTS Wiki)
private def coefficient (n k : ℕ) : ℕ := (n.choose k) ^ 2 * (2 * k).choose k

private noncomputable def reversePolynomial (n : ℕ) : ℤ[X] :=
  ∑ k ∈ Finset.range (n + 1), C (coefficient n (n - k) : ℤ) * X ^ k

private theorem reverse_coeff (n i : ℕ) :
    (reversePolynomial n).coeff i = if i ≤ n then (coefficient n (n - i) : ℤ) else 0 := by
  classical
  simp [reversePolynomial, finsetSum_coeff, coeff_X_pow, Finset.mem_range]

private theorem reverse_degree (n : ℕ) : (reversePolynomial n).natDegree = n := by
  refine natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_) ?_
  · simp [reverse_coeff, hi.not_ge]
  · simp [reverse_coeff, coefficient]

private theorem reverse_monic (n : ℕ) : (reversePolynomial n).Monic := by
  simp [Monic, leadingCoeff, reverse_degree, reverse_coeff, coefficient]

private theorem map_reverse (n p : ℕ) :
    (reversePolynomial n).map (Int.castRingHom (ZMod p)) = poly p (sunCoefficients n p) := by
  ext i
  rw [coeff_map, reverse_coeff, poly_coeff]
  by_cases hi : i ≤ n
  · simp [sunCoefficients, List.getD_eq_getElem?_getD, hi,
      ZMod.natCast_mod, coefficient, Nat.choose_eq_fast_choose]
  · have hlt : ¬ i < n + 1 := by omega
    simp [sunCoefficients, List.getD_eq_getElem?_getD, hlt, hi]

private theorem irreducible_of_reverse (n : ℕ) (hZ : Irreducible (reversePolynomial n)) :
    Irreducible (OMA.S_oeis_a002893.g n) := by
  have hQ : Irreducible ((reversePolynomial n).map (Int.castRingHom Rat)) :=
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast (reverse_monic n).isPrimitive).mp hZ
  change Irreducible (∑ k ∈ Finset.range (n + 1), C (coefficient n k : Rat) * X ^ k)
  apply OMA.R_oeis_a002893_R1.PrimePower.irreducible_of_reciprocal n (coefficient n)
  · simp [coefficient]
  · have hpos : 0 < (2 * n).choose n := Nat.choose_pos (by omega)
    simpa [coefficient] using hpos.ne'
  · have h :
        (∑ k ∈ Finset.range (n + 1), C (coefficient n k : Rat) * X ^ (n - k)) =
         ∑ k ∈ Finset.range (n + 1), C (coefficient n (n - k) : Rat) * X ^ k := by
      rw [← Finset.sum_range_reflect (fun k => C (coefficient n k : Rat) * X ^ (n - k)) (n + 1)]
      apply Finset.sum_congr rfl
      intro k hk
      have hk' := Finset.mem_range.mp hk
      congr 2
      omega
    rw [h]
    simpa [reversePolynomial, Polynomial.map_sum] using hQ

private theorem irreducible_from_certificate (n p : ℕ) (hn : 0 < n) (hp : p.Prime) (hpbound : p ≤ 4096)
    {c : Certificate} (h : certificate n p c = true) : Irreducible (OMA.S_oeis_a002893.g n) := by
  let : Fact p.Prime := ⟨hp⟩
  have hm : (poly p (sunCoefficients n p)).Monic := by
    rw [← map_reverse]
    exact (reverse_monic n).map _
  have hd : (poly p (sunCoefficients n p)).natDegree = n := by
    rw [← map_reverse, (reverse_monic n).natDegree_map, reverse_degree]
  refine irreducible_of_reverse n (Monic.irreducible_of_irreducible_map
    (Int.castRingHom (ZMod p)) _ (reverse_monic n) ?_)
  rw [map_reverse]
  exact certificate_sound hn hpbound hm hd h

end SunFinite

namespace SunFinite

private def data6 : Certificate :=
  [(2, 0x1600600b015001, 0xd00d01700001d00b),
   (3, 0x1e00300800c001, 0x1800401c00a015011)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked6 : Irreducible (OMA.S_oeis_a002893.g 6) :=
  irreducible_from_certificate 6 31 (by decide) (by norm_num) (by decide)
    (c := data6) (by decide +kernel)

private def data10 : Certificate :=
  [(2, 0x9003018019022019025016, 0x1702201301500c028009028010),
   (5, 0x1502900200702400b00d024013, 0xc00a02701300f006016012023022)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked10 : Irreducible (OMA.S_oeis_a002893.g 10) :=
  irreducible_from_certificate 10 43 (by decide) (by norm_num) (by decide)
    (c := data10) (by decide +kernel)

private def data12 : Certificate :=
  [(4, 0x1c03e03f02103702f03f04604d044010, 0x3800f01905001402403404b001036047019),
   (6, 0x4c04000c01f03e04e02a02a049047002, 0x2904c05202702101e04802d02c01101b010)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked12 : Irreducible (OMA.S_oeis_a002893.g 12) :=
  irreducible_from_certificate 12 83 (by decide) (by norm_num) (by decide)
    (c := data12) (by decide +kernel)

private def data14 : Certificate :=
  [(2, 0x1402000d02000000002702702301800700f003, 0x1b00701c01e01201801800c022023023005013009),
   (7, 0x2202401902000f00500000f02100900b00d, 0xe00201801e02201700201800e00c01400e012)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked14 : Irreducible (OMA.S_oeis_a002893.g 14) :=
  irreducible_from_certificate 14 41 (by decide) (by norm_num) (by decide)
    (c := data14) (by decide +kernel)

private def data15 : Certificate :=
  [(3, 0xf02203901801e00400f03003702701603a01a005, 0x3902f00d03b00602400101f00301c00700a00601201e),
   (5, 0x2a01a03800c02200901001203c00c026012029023, 0x3c00d02b00f02e01500703003703b026005039003037)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked15 : Irreducible (OMA.S_oeis_a002893.g 15) :=
  irreducible_from_certificate 15 61 (by decide) (by norm_num) (by decide)
    (c := data15) (by decide +kernel)

private def data18 : Certificate :=
  [(6, 0x3001d00703802700900801802f03102300700e00701602b031, 0x903202401c01900e03a00501c00b00500101402f01501802e021),
   (9, 0x201a00601200a01001803c03002900800f00900c02a00d00e, 0x3302d00d02c00200802a02900702400302302b01403301e00d033)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked18 : Irreducible (OMA.S_oeis_a002893.g 18) :=
  irreducible_from_certificate 18 61 (by decide) (by norm_num) (by decide)
    (c := data18) (by decide +kernel)

private def data20 : Certificate :=
  [(4, 0xe01904b00e00806006001803702704502502805f00800802f039043, 0x5f01605102804305e01d04b01405602b04401e00605203d00604c03504c),
   (10, 0x2103605b00304503703a03102204202005604402801501805905c029, 0x804300504201901b00301903e03b00605504403e06002a04005201b059)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked20 : Irreducible (OMA.S_oeis_a002893.g 20) :=
  irreducible_from_certificate 20 97 (by decide) (by norm_num) (by decide)
    (c := data20) (by decide +kernel)

private def data21 : Certificate :=
  [(3, 0xa10a403608400601c0690a90b009c0510e90740460b907b0750cc0e4017, 0x330710a208201b03c01d0b002d0be0ba00a01c0630ec06000308501105104d),
   (7, 0xb30800660c50c80c70c20180310cf05b0700d70700770040180ae0e3, 0x4e0bf0620aa08602708b0c70b905104f0950780bb02b0a509b0e20b20d7087)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked21 : Irreducible (OMA.S_oeis_a002893.g 21) :=
  irreducible_from_certificate 21 239 (by decide) (by norm_num) (by decide)
    (c := data21) (by decide +kernel)

private def data22 : Certificate :=
  [(2, 0x6205107306a07700608b08109501a02405106500f02a0aa0060a204a087005, 0x6409c01d0390a502a0aa08908c06b02803501e09f05209c08605007c090048075),
   (11, 0x2d00104605a06c08405e09f05201801c01b01f07002808806b07e09e07f009, 0x2509403604f04f09001c08a04b02507607a0590a104204d07206102100e09204f)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked22 : Irreducible (OMA.S_oeis_a002893.g 22) :=
  irreducible_from_certificate 22 173 (by decide) (by norm_num) (by decide)
    (c := data22) (by decide +kernel)

private def data24 : Certificate :=
  [(8, 0x2403802b00b02702a03b00c03104a04400301404b01003b04701701002300000b008, 0x1500901801702801b04c04e04c01302501203400f02902103d02802e047004000012020),
   (12, 0x1004000f03b00204a04102f01c00200f01d03202601802b04300000e02902200f006, 0x3000100a04301200004601403f01d04a00d02803902902a04101f01d03b03904004902c)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked24 : Irreducible (OMA.S_oeis_a002893.g 24) :=
  irreducible_from_certificate 24 79 (by decide) (by norm_num) (by decide)
    (c := data24) (by decide +kernel)

private def data26 : Certificate :=
  [(2, 0x5504406a06e00005601505305d02300e06304903300202e015005038030021025025061014, 0x903e06104801001d03702b02c00f05a01200402606401e05c06e00304904d06004606a00202b),
   (13, 0x5903b06302300b01807006004b00207001c04300c03402403504b03005f06e05201003d02f, 0x2804103302301603a01700e03f03f03b02905606504802403505905f06005603501f06104a004)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked26 : Irreducible (OMA.S_oeis_a002893.g 26) :=
  irreducible_from_certificate 26 113 (by decide) (by norm_num) (by decide)
    (c := data26) (by decide +kernel)

private def data28 : Certificate :=
  [(4, 0x2f00303901102b02d02500900201e02102c00300400302702202d02a01701502200202f00f02501a, 0x1602601d00403401c00500e02200a00a01803703802200602a00602001b02d02101900f02502d01b003),
   (14, 0x2901801e03800c02f02701e01d01903602601f01a03403200b03803403900e00303902a00200d033, 0x1d02f02b02302e02103000e01101602b00901d03a01603902f00601a03700802600600202002703a036)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked28 : Irreducible (OMA.S_oeis_a002893.g 28) :=
  irreducible_from_certificate 28 59 (by decide) (by norm_num) (by decide)
    (c := data28) (by decide +kernel)

private def data30 : Certificate :=
  [(6, 0xa02301304000002800901502402600900401d01303302701c03901d00a00703c03a02200c00800e00c026, 0x3401e01f01703200501702b00904103f02f03604002900e03500500901203403901500c03f02803c00d012007),
   (10, 0x3502f04103303304203302700002100f03602001f01800c01900c02203a02702903003f00d00301f01d021, 0x403201e02103f01e01304200b01d03603c00200800803203d04002003d04201403c00a01f00102c00c01e012),
   (15, 0x2702703201600b00200a00301202c02401c01701801003001b00d01d02703300d02b00f02401f040023040, 0xd00802204102b03d02000d02302202a03802d03701501e01400103002903802f01001100601202200a042042)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked30 : Irreducible (OMA.S_oeis_a002893.g 30) :=
  irreducible_from_certificate 30 67 (by decide) (by norm_num) (by decide)
    (c := data30) (by decide +kernel)

private def data33 : Certificate :=
  [(3, 0x3c06305401105303104e00f01601e06205100601c04801701f01005700f03f04903a04302305005a03c05d022012057, 0x2c05a02b03104100d04a05e02500d02e02604705c01e02103201002a03502001502800904f05505900203400805704b01a),
   (11, 0x4103905f01c01704e01100503a02602605404004005904a00500a014021001026018050010019057046024002058033, 0x5103700403605901903601505902400800201c01805804403904d01b01305a03303c02d00e06100505302100300c027026)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked33 : Irreducible (OMA.S_oeis_a002893.g 33) :=
  irreducible_from_certificate 33 101 (by decide) (by norm_num) (by decide)
    (c := data33) (by decide +kernel)

private def data34 : Certificate :=
  [(2, 0x10e08508a0411470e10840ef0980c501c0f40ba0e112a1050b50490b20ac03800a1480af05f0c71391441070bc0c8048079, 0xa51430380fb09d07405f0a20320d009306501000e0e209410714003b0e31310c70e11490ff0b906a1080dc10011400c13507b),
   (17, 0x4908407b12c0fa0150f413f0f500305a09e0d30bd04300806b0f90860ad0e00c805e0e603f0060670f013b0a605f09c0c4, 0xdd0fc0ba12904710307112108e0260b700207102003a04a0c80060af06f0690361370000b601910303400a0890f0119044086)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked34 : Irreducible (OMA.S_oeis_a002893.g 34) :=
  irreducible_from_certificate 34 331 (by decide) (by norm_num) (by decide)
    (c := data34) (by decide +kernel)

private def data35 : Certificate :=
  [(5, 0xd909809d0450880bd0220030800ab0190d80a30b609705d0160370820c309f0b50510d00c800302609809e0000c008b0ad010, 0xab0b20d608001f09f0aa0490a60d305f0810a70080650280230560b20a60860be00004504c0c608203e07c0110010090b00cd079),
   (7, 0x1b0ad0b209e0a705a0290b702c0bc00f0140cd0590510290d30b80840de0b207d0080cf06a01702604506d0180860c104c008, 0xb703e0980730dd0930c70cb0ad06f07c0de01f0420b900709507906309f02100601807203608b02801901e0da04d0840b705b0d4)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked35 : Irreducible (OMA.S_oeis_a002893.g 35) :=
  irreducible_from_certificate 35 223 (by decide) (by norm_num) (by decide)
    (c := data35) (by decide +kernel)

private def data36 : Certificate :=
  [(12, 0x7108d0a20ec2251bc19907019d0b52441e412805a2770190a215f1d61c427e14f24621d0921071821d30ae2661510940d8240079, 0x15918a08925d12221607d1fe04f22a01b03b0a205b1ff23204f17125408d10b1e91210832521570e60930cb03d05126127a1140a90dc),
   (18, 0x101660460041251f520821b0ca1361b41260da03c01b18808c25e06d21e18c0fb0db1010b305121707f19411104319418010b0a7, 0x4a1a714725f02518e0a80bf02417c12c2681631651a825014a21002d1f614e1a411022b0280a31b12450ab08512b1f20611ea11526d)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked36 : Irreducible (OMA.S_oeis_a002893.g 36) :=
  irreducible_from_certificate 36 647 (by decide) (by norm_num) (by decide)
    (c := data36) (by decide +kernel)

private def data38 : Certificate :=
  [(2, 0x7004e04c04d02300e07402106d05804007603506304204804107e04707005d00d02701c00804103006107905f02d03e02d06002f06e051, 0x3105c03904705d04b02605305203c04107903707107b03603f07e06005600a07a07107e02c07105203c03501901e06901a05b06f07d04c069),
   (19, 0x6400b01505702a01904803e00304e04f06600205e04a03d03505305901c01904303702803c07104d05a01107907300905c04905e04a05e, 0x6e02a05501f00403603e03f04106306d00d06a00b01300003004401304600105f00203302003d01d04505c04401706103607c06807a01d04a)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked38 : Irreducible (OMA.S_oeis_a002893.g 38) :=
  irreducible_from_certificate 38 127 (by decide) (by norm_num) (by decide)
    (c := data38) (by decide +kernel)

private def data39 : Certificate :=
  [(3, 0x5c02806502a00e04b04f06307907800808808107308707200d07107600f06301804100900b07d02000705808708606e06201803d068058017, 0x800006207d08805306308405201705705100b04607502c01402004601a04304d07506306b06a07a06307a06d01d07504800001407503107104a),
   (13, 0x7903901202602f02306e08a04004905008703f03004503b05c07a00b05b02a05c04200805a04e08608205307003307101c06c03d01103e02d, 0x7205401d08501003201500b07f06e00307e01108607204a08400908904905106205508804407202301400f01d07303704c00001504906403d038)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked39 : Irreducible (OMA.S_oeis_a002893.g 39) :=
  irreducible_from_certificate 39 139 (by decide) (by norm_num) (by decide)
    (c := data39) (by decide +kernel)

private def data40 : Certificate :=
  [(8, 0xa01904f02d02400501e04800500e03103d01d01203f03d00e03603a01e03b00c02f03400402102d02204600604904704600d04801202504d010, 0x1203803a01502f00500a00304000200b02e00e02704804a04400502101d03c04202904e03200001403b02d04901102504902304a04904b044002010),
   (20, 0x3901502501304903e00103902e00601d04a01703202600200600104804b03b02105100b03101901b01a01400c02b00a01a02f00905201000700c, 0x4e00501c03d01f04001104d02e02d03a04d03302800a04b01103404403f03104f05003501b02c00b04802603303f01200603704905004203a03e00e)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked40 : Irreducible (OMA.S_oeis_a002893.g 40) :=
  irreducible_from_certificate 40 83 (by decide) (by norm_num) (by decide)
    (c := data40) (by decide +kernel)

private def data42 : Certificate :=
  [(6, 0x730a304b03907000003207a0b601a05d0140bc0580b106803205d08c0be02401e07500a0660250c00a80270bf0a207808603a02300905404800e0af09a, 0xc005408608f0ac06806001906c0ad0050590710190850b90610480ad07008703908900f01501d09d0810a307b0a707f0250640640890a102e07c05d0740bd),
   (14, 0xa105e0580510090200730c506f0aa0990710900150c50a80280a904204103303f0200310a907e0aa0360c00bf0a40720430140a409300308e0ba06c010, 0x9005e0090060a102f09103f06d0030720bb0510b20320ae0c505505303b0a908a03509407307d01806006101e01d07c04e0c60310be04c06c039064040093),
   (21, 0x50b60b70560b30810560390a10c401703405508c02e0c404d0660710c205e04508603f08d08406f02c07b0560580700a100105605306d0360c20be014, 0x6d00c06f07608800f00d0970c608e08605503204b0ac09001d0800b60b708100f0b100008209500702803d09308403507608105a0860100b701108409609d)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked42 : Irreducible (OMA.S_oeis_a002893.g 42) :=
  irreducible_from_certificate 42 199 (by decide) (by norm_num) (by decide)
    (c := data42) (by decide +kernel)

private def data44 : Certificate :=
  [(4, 0xe709008306803d00308607a08202509c0e204909702d0a400d00610206902600e0ac0a30e605a0f508c0af0b60780af0e604110401c0a70c706b0a902c0da0bb, 0xe09d0570860280f30860ba0d105509108002809a1000f000f04a07101d01d0060c80a00f000e1050ea00f0390a20680610f00d00a81060560490750f30ad0bd0b1),
   (22, 0x4a0de0c20220810b607d0b01060a50b304c0fe0010980510c00fd0f60d10c807a0270d90de0470500fb07f0c50e70da0ab0c40c007f01007d0e60330b306d09c, 0x880a80010b40780930e608f0450d201e0cc07c0510f003f0280180110ce0ea0ed05c0bb0460da1030a20490aa07a00a0f005a08d06607507f02301a02209f067043)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked44 : Irreducible (OMA.S_oeis_a002893.g 44) :=
  irreducible_from_certificate 44 263 (by decide) (by norm_num) (by decide)
    (c := data44) (by decide +kernel)

private def data45 : Certificate :=
  [(9, 0x7d02804c08a0600a906402901105704902d05b09005806500d01e0a603008804100705300d0ab03703004203901f0cc0d302f03d05c06009600d0880c4094008015, 0x850210c50b901500c04d09106506c0580a60ac0db0970ce0620580c00de08407a02f0640440260bf08402c07f02d01507b01105805e01f0b109603b00003608303b0a6),
   (15, 0x9102c08202e0850ac05d08a0df0630d70b706702f04f0720ae05402506307d05206e05b02307802003e0dc0240be05f03a0cf0c10110af04e0460c20390d70a5043, 0x280760a10c807f0090610590610ce05a03107c00a04f05a04d0720c00c80200ac0360c106b06e0a903408c0b505c0900670bb09f04901c0100cf07d01c0a10bc09a0a1)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked45 : Irreducible (OMA.S_oeis_a002893.g 45) :=
  irreducible_from_certificate 45 227 (by decide) (by norm_num) (by decide)
    (c := data45) (by decide +kernel)

private def data46 : Certificate :=
  [(2, 0xbd0250b90aa0ad07719e0350720550e50e91320b202700b03717102a16c0390a109210003d14f0e20c218a0f212612206301f18a0701200720e517c15b06716d001083, 0x19c03312206e05f09004d1150b615218115f14a01101e0b905e1880e206303c09211b1600160110960e404910f12a0d414a1830d912c0590531641970f709d0000930f6167),
   (23, 0x6415715b0b50d808c05103b17110c06c0a813615a1a000005803300109615419617a18814c0560d107d0460540a611c16d0e71930900d80b10d41680fd10003018c10f, 0x12b09e19802415806c03718f0a300d14114005502115816f14d11210714f0800420d216010300015411b14702700111319509e01b0080820210ad0ce00704c0a600f141126)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked46 : Irreducible (OMA.S_oeis_a002893.g 46) :=
  irreducible_from_certificate 46 419 (by decide) (by norm_num) (by decide)
    (c := data46) (by decide +kernel)

private def data48 : Certificate :=
  [(16, 0xd304506f03903a07001d0d310802001508a0a60110c003f11800a07b0ef0360fe0f40a60fe0f907502b03e08e05504206702e05f0450940d00040fb0580920240c60ee00806b, 0x5203e04507e0060e403303b06f0c810609f0a10f705202a03705404a0d40a60a102a0b20050300e40550090140580030fc0a00bf0010280e40c704910e10603401605f050112010),
   (24, 0x1070c511007105501805809a0300df0aa09a0090d207100601410601302a10301e0c809f1020fb0d201e08c0e404b00509e0720c500b01d0a20940be07b09407010101c10f0ca, 0xad08d0a805a06506608809c00d09208f0cb1060cb06303705e0c20c903d1111080e802806008b08d01004810808305105c07104f0c80ac0fa07e0340540b906a0520540a30d200d)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked48 : Irreducible (OMA.S_oeis_a002893.g 48) :=
  irreducible_from_certificate 48 281 (by decide) (by norm_num) (by decide)
    (c := data48) (by decide +kernel)

private def data50 : Certificate :=
  [(10, 0x1607307f05501400e04e03502003400502505107e04301405907502102e05e05b07f00b00506604f04104300601a08201606505f06e07c06a04602508206506404802c07703402300b, 0x2d07a03c07c04001c01208204f01c00702e03204900e04205e00b04804206904f06906101d07507f04502c02a06102306e03a00e07b03501500206b01a00b06901f049027080036019002),
   (25, 0x5702004003a04a07503207104006b05d06306903d01b00100203306000701001801a02b05f03e02d04f07305403d05a06305d00201106501a06702202306807d05d04400705900c05c, 0x5802806004e06e02404701a04403904e03b00f04f06700f00603202802a04507903602602604800407a03504202606f01802b04106c01803d04401d08006408204b02100a04b05806305d)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked50 : Irreducible (OMA.S_oeis_a002893.g 50) :=
  irreducible_from_certificate 50 131 (by decide) (by norm_num) (by decide)
    (c := data50) (by decide +kernel)

private def data51 : Certificate :=
  [(3, 0x16b18d1ae13a1161aa0fa18424a0b012c2300112020d50ff2102000912081562340240d41800ed05416b1010e918c2482330e02251670f22790fd2401991bc25f2041c725b17d0b20f1110, 0x1121e1fe15413d19219721c05f06d1e219423912c16f0c20e614209827105005608f2861d31dd17d08214319719323221327f18c12825914006f1c20610bc1421a019b0431e321e17a014141),
   (17, 0x3c2751381af0071f51db13a00a24016913623c02f0ed26813620b28123124f20c1041051ad14008c0d425f0f315904b1c90650a40b513d0f71661f705a03f22e13b27d0240fa0b504f117, 0xcd07403314e1fb19826725c09704b10925e18f2321921812241f518d13b0a701e05c1661fe13822416e23e24205e23a0e60b61d91c110418712711a1cd0a208102a1cf0b41e512302d116177)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked51 : Irreducible (OMA.S_oeis_a002893.g 51) :=
  irreducible_from_certificate 51 647 (by decide) (by norm_num) (by decide)
    (c := data51) (by decide +kernel)

private def data52 : Certificate :=
  [(4, 0x1921ad19d1001b706201104a0560760550bd1ad05b16f0201be14601e00f0a117b1030db0f00e503013c1d11ad0990350271cc09812010210c09715c1830b200d00a1bd0a80a211c1b401e11f, 0x670071621c70f61621511670ef05205405a0a510309115603c11402607300d18a14e15c0fa0590a302f1191740b20c902318e0791b601e04107111716018013c07d0bc1be0690f70330ff1b2018),
   (26, 0xc00bd1bb0bb0ef00418b12a1c60a102209407e1a915f11414d0a91231d819c09504900904018a0091b207a1851850aa0a21dc04707a16208f15a0a211f0891d402315107209713f1d814b013, 0x1bd0f91cd05a01a1470381d50561690f215f10000b06a0a30671ca1120381b204510b1431d60841171170740c71cc1330f215409a0661d002d0a408601d1601d30c10b911c0a30241a615d1570b5)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked52 : Irreducible (OMA.S_oeis_a002893.g 52) :=
  irreducible_from_certificate 52 479 (by decide) (by norm_num) (by decide)
    (c := data52) (by decide +kernel)

private def data54 : Certificate :=
  [(18, 0xd31a703912b1290cc05a16606113a01519a0960ab0ce1071580b41900d609c1841430ce09e06c1110bd0a813f0550e00dc04918d0470c20001041c206a0200d910b1a319a13e15808216009d0380e0, 0x1390321810c504d0e901c0580e30290b40240d20880940d401d10510b0ec0c61330610370211100240fa11c1a50290da1bd09302311a15f0ee0f00d903714c0a318810408c0c61271bd1831b0184182158),
   (27, 0x11b0fa08b1220c110119b0bb1080401a015815013d04d0cd09b1a50320390751220c50bd07b0b90c105b0350e216f14907e0200a50021b808500b05905e12301311a0a71a312908710b16b1330a00e7, 0x4000712e0ec0d806812c0030f504203f03a0f00bb15503606c0e810106109c19400a0e41a50f409f05508900d0a00e30d60ab0710d40e709c03f02c14a0db0cb09316010f0ff0df0ed1040d710c19c05a)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked54 : Irreducible (OMA.S_oeis_a002893.g 54) :=
  irreducible_from_certificate 54 457 (by decide) (by norm_num) (by decide)
    (c := data54) (by decide +kernel)

private def data55 : Certificate :=
  [(5, 0xf714118d0b10451bc04f0e00d50321661b91a201808406118e1b815b0130781961851090581890cf0e712113317d0d40cd0770a00eb0711a50550800271021b90c80520611b70b11381250b31480ed01f, 0x102117f12f0711860c90e11b50d402304106711405b0cb1371460621bd1390b405004012903e0701640af18e1221b81a004715512b08417d07711e0440690391ab16719414e0c913216e0380a502b18e0ac),
   (11, 0x1b61a20701400860f609803712802303916b1bb14a0910d01aa0a113d04b1b91710d40440c60410a105207e0830b40ab17d1270ff13404204409d02c00b0d51170da0720aa0831b900e1341080b40ff143, 0x4d00d0eb0120e804b16212703f0b300e0191b507a13f0d90070eb12c05d1971581110a819811c00717f1a40111a20470820051be0880d80051271980d20a701201c16819a05409b02e08b07906d07c17e149)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked55 : Irreducible (OMA.S_oeis_a002893.g 55) :=
  irreducible_from_certificate 55 449 (by decide) (by norm_num) (by decide)
    (c := data55) (by decide +kernel)

private def data56 : Certificate :=
  [(8, 0x3890493e40620001095924e51a10975a238404b60961f1ba62c17d37742957c37404839046a6405c327a5ec37e14047d6985b333d3cb4c23b21fc53b06436a5b93b30154b345a3ec5031ec1b14db07a38e4d2, 0x40634528e3520781d02703284382503fc0125504b723a5e04261854b929a67b3cd5ba2b56134412e81d055825b34558352c3e929505738e1cb18724742423425a1f627f53956b29612e16544436d4f931d331112),
   (28, 0x5424db4f94086822df34256c56968b15416637f3b445e2b95824271af45b6861b63ab36a5a83ba21f00265604a4331ea64f23c05c1e23fc3b64cd06c5d55ed51158a53b2554e928f1b14104113405ac1b81a0, 0x24a1413d925e1200ba36e65b31b0e52a63ec2f75233e70900041be05a28b3364f91ed21631f21a09169049b01d36424f1a80461815c15ea0922dd0e933b0421fe4284af5ea28f56f0e73372df56047b41e2d234b)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked56 : Irreducible (OMA.S_oeis_a002893.g 56) :=
  irreducible_from_certificate 56 1699 (by decide) (by norm_num) (by decide)
    (c := data56) (by decide +kernel)

private def data57 : Certificate :=
  [(3, 0x7202100606a06304603e03002705605605207502007d06f06801505a07504003300205506301803900400602207408106606000606101300000901502608204701f01d07806b07008005703701f028008057035, 0x1806d05e06802e04105600907b06e07b00b01901206c07302002602d06d02600803e05c06a03d02e00901e02802701c03207c02c01d04003803e02407001905e05806403107203c02604d05b00308203304c048066),
   (19, 0x7e05903102804e02400400905200b05402a06a07203f02c04502602100e06300703702d07c02703702d07201403a02f04605006e03307f05900b02907403b05901708006f07307002204804403504607a03701f, 0x4602504f03e00806304505a00201c02307607002900605601302707407a01404c07903f00103403203506805307705805c06506a04806a00108105e04805005500503002901704e02705601b03d03c05904103a06c)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked57 : Irreducible (OMA.S_oeis_a002893.g 57) :=
  irreducible_from_certificate 57 131 (by decide) (by norm_num) (by decide)
    (c := data57) (by decide +kernel)

private def data58 : Certificate :=
  [(2, 0x13d0f90e617b16b1100fd14a04c06c0e402a07c0180af15115b0b21790ec0a414a09a0370920b30e41850560a417b1740961650440961620cd0530040d417f0000220fe0400240771791781530e80a20a70820fb049, 0x4a06807208808804611c18f0670a700610a09706815405b03a04508417510b12402d10601802510f01b06a0b307b02217917c11009e0f408b0e300011c02100207a0780aa1150480190f717518b11914c02e00f13c09b),
   (29, 0x15110400905112f18112902313106408a01b0e30d70760620e80ed0540cc1110aa16b09a12415212a0f60110130490fc04d06100508c09e0a818611401303a13a0d104a0991560f90690c501f18d04310909e12d0b3, 0x12001f11c1580bf07a10a06c1111210c000f03c17506d02a04511e0eb18405903c14008813f1780111820590b109503116914711210410d12517805d0150590d118701015606116804a0c014401e11007a00a12214018f)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked58 : Irreducible (OMA.S_oeis_a002893.g 58) :=
  irreducible_from_certificate 58 401 (by decide) (by norm_num) (by decide)
    (c := data58) (by decide +kernel)

private def data60 : Certificate :=
  [(12, 0x730930030ac0500450c306a0bf06605c04a02e0b60790810040b102e0920c500506802e0310470460b202904d0460b00bc08d0c20340730640b50400890800a804f06506a09a04006e0800180aa05c03f08d0cf03209406b, 0x3705a08d00a03302a01100d02105f0c00a90bd0300a100207b08403600f0b606800f00e0b80d00350190ce0640ab0a007401501c08602d01b0730830b609905600308009604d06d06e04e00b0be0c30a200d065089047031026),
   (20, 0x350ba06503e0040210bf02a0c300d02005a0850580840ac09e0960380b503c07f0b10b408e02d09808d01c0570450ca0c906c0bb0cd07d08c0440270c504c0b00400c60180010830a306a03a0b104904202f09f01104302d, 0x260aa07209409809906602e08f07705b00b08c07400b02901703c0ba08a09601504f08809f0ae06603d0610510490270b809f0470420ad04b03606101203205a0650a501d06f00503c0ae09e08c08205804b0b60690800bf006),
   (30, 0x5306d03e03007006102b0b302c08c0c20b60270c606f0a209f0770260bf06301300b0c20b40260bb04e0270800c506a03608905b04408002a04f0bf0a000505400c0d109a01302b0990b80b604106303b0020990a60270cb, 0x6a0200580ac0410bb0100c500b0be01602a0020380c803900609400f08003e0480100b103903305c0960ab03804e09c00d0b80a505001f0650ca02606206e09509606b00c0a80b109001a02c05c01e03804f02e03408b0ac0c7)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked60 : Irreducible (OMA.S_oeis_a002893.g 60) :=
  irreducible_from_certificate 60 211 (by decide) (by norm_num) (by decide)
    (c := data60) (by decide +kernel)

private def data62 : Certificate :=
  [(2, 0x1531423ed19c13727128820708628310236d0cc37125b02d20b3311602613c32802a93a708c0953421032bc0873951843860fd0ee1880d02b63c300636d0b00020da22639713b3a52010830271c52243091501533a53091de28720d, 0x12a1da27e3980311041220d129e32e0102882780fb17b20c27334513e3203fc05a3cc1fd3be09b2e62cc0ef17b19d35920536335114d24f0502f22982951d51f20e23732322ab0c623509c1f132a17d25e04030f2b91870af26e372117),
   (31, 0x1ba3ee1aa1bc37334709d2772e932b27014214806a35e2fa0cd1400a806e00908825910b3b417a3243990f733029a24c3b91ab33622f3403d53bd27208a3bc2e808b2501f20f51b41a634336d29a0d300405c05907d0b00f433011e, 0x28107812f0fe3022941022382ae1b734c0931be3460661451c71803df1a815d15330016c3de18827616e17f38307e22a0e124f1f33011580182b711a1b00f304b0a43d10060e90d41b20c63c806136222b1223f833d20f3853a12b2082)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked62 : Irreducible (OMA.S_oeis_a002893.g 62) :=
  irreducible_from_certificate 62 1021 (by decide) (by norm_num) (by decide)
    (c := data62) (by decide +kernel)

private def data63 : Certificate :=
  [(9, 0xfe0500b00a010f0d70100e701510011e12b09c1571120790b311516d07611908e16c07f0ef02208209f0d907509b0ac0850160490d814d0cf14b0c30b702e10d1310431191620240840420120e70200700560e900b04008104811f0a4, 0x1580701490210e215d13c0fe0200a404e0f805a0590af0c61641130300890640010331480eb1180ea0710840220c51640d002411502801f0fd0540ba16e16a15a10f11b06a0f705203508b0cf14913713e14e04f16b12011102c06f008027),
   (21, 0xa80770f209a0cd00c04a10a0f40be09c11706401c0531181170bc04912610409c1120cb09400509a0580da0711490690b602916008300916910f08b0090a90380cf15602c1170ed1670e61000a91400290e711e08a10512203d1480fc, 0xa70f213009a12913c02111e1671171101060ed0fa03a04d02413305c1291381660140010f311d0d008b0fa0340670ff0cb0580c114f0ea04d15106508a00a1171111070fd03c14b0a402a00f15506101a06a10809c03b0ed0a011203614a)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked63 : Irreducible (OMA.S_oeis_a002893.g 63) :=
  irreducible_from_certificate 63 367 (by decide) (by norm_num) (by decide)
    (c := data63) (by decide +kernel)

private def data65 : Certificate :=
  [(5, 0x3b07d08c04600208a08f04c05c06408407502806f06403702f08307a03905d01806e00f02e06202901e01d06502800608103e06b00402d01006d08801606609004803e05b06001501004d04704d03c06d00a02d09308b04a071066014042044, 0x6d00a08e09103a06803f09107e03e09402c03604408703007e06901c01603d03701208a08106403e08207106a07006b01706605002307607104106701f07905b01105206101803006002002700e06307202808d08304b02808805306604c03f008),
   (13, 0x5b01802207300c01005808404906304608001400305306f01f08305d07406803308701806b02c03500707905b08803602502107603303005b06709005c01b01405d02004c02401005909200706401107304607a05200608107a060078060085, 0x6804802805607501308c05004903b03301506604f02906204604006606707705b07301b02906c01d04707500108b02d01006804808800d02706b05701a04c04e07608b04100503703204805600702402a05e064039028035046059045067091085)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked65 : Irreducible (OMA.S_oeis_a002893.g 65) :=
  irreducible_from_certificate 65 149 (by decide) (by norm_num) (by decide)
    (c := data65) (by decide +kernel)

private def data66 : Certificate :=
  [(6, 0x9707a0fe08e0bc1ba1a21f12110eb0de16421903011f13222622a2040bc1aa1792112081a51a800f2140cf06f17e0f317801c1e41630081e11361a401619a09902c2280f40890810201ae12e0831940ee0380802261e008f08a00e1b61580e71d9, 0xb916009a0ad0452020171cc1080480b021a14708718712607f0e51f61dc2261c31e31f915a07912c0d005a18821802b17101807b2070791cc1be14e1691e10232090e91f310110e12c0920460d400a21022607c20001e0e90f30f11ac21b1c703400e),
   (22, 0x15a21b17a0291de1891b20d319b12b02d0df0860cf08309b0650900b30810301c71381cd16002e05904c03218620102412b0fa22507e09e03722a1601cc0810211db13014111a1301030f80491510941fa1ca12413314b04c1701a208d0d81221ea, 0xb512909920b0fd0091501b214d15400e09a05c0af03b06a1291401e103f2241bd00706413420207a1c81490661170540b90460080be0341170d51fb1d31a61d821f0f707e1c513a0470100451db21e0cd1fe0fa1f51fd0e00760bd02e0a11a203a1b5),
   (33, 0xe21c508507522c1a313516e1ae1021d402214903d1c40d317902c1f407418c0861111960d10810a00cf0432060a220b1010ef13015f0071d018422920b01d14b1341f80d207216312121922c06619f1a12240c705101d09e06d04a04f12f0eb192, 0x1600a20b114c01608118e07210605f0391b615e1270e01400b90a20f21f40501370f11ae1521e10410030570561560ec0220481501230c518621605a04807910308d1ec02a1ce1571b80e91531aa1051a717e1a20661bb1950a518d1611500ae1bd0f7)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked66 : Irreducible (OMA.S_oeis_a002893.g 66) :=
  irreducible_from_certificate 66 557 (by decide) (by norm_num) (by decide)
    (c := data66) (by decide +kernel)

private def data68 : Certificate :=
  [(4, 0x840d020413e17b04524b2b801f2dc22929e04a0f919c1cc17a2090dc2f821e0bb30909a2c22fb2482be1c92892902932b405d0572960b70990450271032b30ff07b2921390c71572450070e52a62740cb27f01d21c08b2b101b1d00532b325d0f10bd104, 0xf229c1290bb1150491b428e0a20111f52b82960a931414713528b18205715b15a27021d0ce04b19d01817a0fb0e81b401531405a0452e30553140a82252511161fe0c72312ac00b2fc1fc1e31e513c0502e90e527b19e0890091032a211e0fa1e1139200270),
   (34, 0x3031c903e00718624705b17a0701b31f00022001962a63102b01a514825f29902529014e0731362870d10870e20b01a707117325913b22726125c27a0d92272cd10e27d2571531941950081ff1a615b19b3072a103830d11e1e40a82d221b2da0ad1df17b, 0x29406f11c15c22f18b0c428000303422420421328209b1041b21961c82be08c0f01840882021a72542cb14f02d18d03920a0cd0d42f52cb06c1f52c21232290dd21e1b01b111912d08d2de2eb0e50bd2a722709704a0411c928a10d13a0072511c013917e030)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked68 : Irreducible (OMA.S_oeis_a002893.g 68) :=
  irreducible_from_certificate 68 797 (by decide) (by norm_num) (by decide)
    (c := data68) (by decide +kernel)

private def data69 : Certificate :=
  [(3, 0x740ab08607601906f0180640a70af02100205600203b03c0490940450b608f02b0a209e07109706b07107b06e06a04302202d01006404501d07202607d0b608c0ad09b02a00409404909709104301e00803b0a109809009309a0a202708804e0a7039012031, 0x6c0bc0be06b0850a406002b05707f01b0560010300860b10850540690460600a709d04a03e06a02008101708504e05709509c01707508603406506106c0a50410b40ba0760a706501e0810a604700705904005b02400404e0150a702f02501f0550360bc062065),
   (23, 0x8a0630ae05a04204d0710100210bb0100860780570740610820a606a0b70a70260180740b306b0b806b00a0ab0280090b108a0050680240750460670630a408409c05502d02c04d00b01f04c02e04106d0380b507c0530300800b30b10120b803b00302b068, 0x330650a30a301600800e0830ba09a05304500405b0ab0ba07b09000d00b0860a30af0270bd00700d09b0a406809207c0940a20030220270a503404b0be04f05a0a103b01308f0570a402c09907a0350b100109007007903d0b802c0810730640b001f084070045)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked69 : Irreducible (OMA.S_oeis_a002893.g 69) :=
  irreducible_from_certificate 69 191 (by decide) (by norm_num) (by decide)
    (c := data69) (by decide +kernel)

private def data70 : Certificate :=
  [(10, 0x3072a11210842c52f516f2cc0b300604605806d0ac25c2842252370911d219006e21c0f912429d31703613f1e718612b00a1dc2a115505215322f0c50122132d718b0b431314e13b0812c80be1b433013523301131b2420352c22e208504d2511980691dd21607b, 0x1a30d0800232060c22440921a61e705701f3192fc1c83202850732d330923b13318e16200e05c12f2170cd2271450db1901490cb1a91dc13130e2cc24031804620c32d2d60d61010b008713a03825d0492aa2ef1390762ef2a806c2b52da2eb32d1c310700c06527f),
   (14, 0x1090401803102e407c2dc2f50072380c72c324d16907e1f409f2360263040240b229f24e17500614b17328317f1ed01a0d62860753202a20942681ea31b31320c0461be08d0ff19e12006b25c32e3102040fd19f30b24002c1ae13f1290eb0a91192071d81c02c1, 0x1912e30462be2812d404d0fb20130a1272f62342bb30d24025c0521be0b11d019514112b1942131cb22614a0b20eb1131932811861c40c32b80970012281ea30d23c04a0932ad22c1900070151ce0e31160112791c40922ae2202d70301d22cf04a07b2c120c278291),
   (35, 0x400af1fa0790962c10a520500c14c27703a18104a3253230c019c01230e1ce1591df03201c0a82e928119d00413f1ec12d28b21816b2fc03a2fd18227d0862851bc16d2062fd0f91ab0b133431d0132e312701102114e23525d1f222724e0b02ad0d126f0e810c, 0x118c08e24417c2a30201732e91512861b91c42df1321091f318403325a2d215207720119d1ee0e71611ab0dc11d0262bf2f212712b2331e61a92db2cb15c1b319e2ee1140580c016b13804f3062840282a02cb2da1af21d01007f0d728a11b21a2a622c21c11e0fb)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked70 : Irreducible (OMA.S_oeis_a002893.g 70) :=
  irreducible_from_certificate 70 821 (by decide) (by norm_num) (by decide)
    (c := data70) (by decide +kernel)

private def data72 : Certificate :=
  [(24, 0x11c0ca13f00504f08b1e62001180881a40991f11761680841fc1b71b61731f50111a30bf1ed13312d1cb0f607006f0bf01a1ac1b605c19302600420204711111e1e520a1d90000c91b212611e12118c0b11da1ad2060460c916f1920051a502c09c0661a115c146032080, 0x9603a0080331991651960e820802a0bb2070eb05b0c31b910310915e1901301a31971e61551810e50151ba0a81c10830aa17919108e12716610e10515d01e0360940171c005c17c1a413017f1061d81aa05c1b600b01012a1871b11d70ed1b800c12313810b0f41fc012046),
   (36, 0x910cb0fa10e1e81b70920670de0680181081f409b1c30a601a0191561770b60fb0380001a10db1b404809203e0dd1e511d0bd0ee0f90360d11750cf0ff01103e04e1a516612206c00b13408e0551a909617c1531f104b1a20d40ae1df13f13c1760a00f60e40b20ec1aa, 0x1ef0060ae11217f0300820981bc05e0260001a916118d1740ac0011771e61ec1081961830be0b10521230940a71aa0260dc1500c704e2040d312009702204e13e0b716320516c1e111e0ec1bc06806c1950931631c309f0201dd0d81db09a11708805f08510c1fa0e814c050)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked72 : Irreducible (OMA.S_oeis_a002893.g 72) :=
  irreducible_from_certificate 72 523 (by decide) (by norm_num) (by decide)
    (c := data72) (by decide +kernel)

private def data74 : Certificate :=
  [(2, 0xe60b409801310002f0271290570360e20e310008704f07f09c09e0c50100bc09007c1101050320780f310c0990dd0180e40f80f50580500c00e703d0fa0401280cf09b0370d902b05200006111c0340ec0310090fe12110f0070ae02707501007907905c1190e804c05b05b046, 0x250b605b09e05c03408612609f02b0c80540e704512800f0250421110bf0560130780cc0df0e10700420a900d0f00840ff12e05c11910600f0a80750d50d60cf0e80b504c0c007f0b002c04a1070d80dc04d0920b40d012102f0a512910d08c02e0eb0f50290fe11b0d91030960a3),
   (37, 0xaf0960510b00310200bb08410b05110009401702204f07505d0340b30e81210b403b0a70a305e0470c905607b08b0b40450c609e0780db1170700a70ba05b0750d500c0fa0d00fb12109c0ca0c00f413001f01c09f0890b90ab0510c613109712c0710840ac0bc04406203502f, 0x7a0150fc01303e0541060a410704504c07a0400ed0460730831310450670eb1090c108f1010de06110a09806f08005c0160db0910a50711100fa0aa0140f60da0db0b80a410512b10206d0020ca13105c0f500b03c02509403c0f50b50ac0e802a0090c90cb0d310209505101d0d4)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked74 : Irreducible (OMA.S_oeis_a002893.g 74) :=
  irreducible_from_certificate 74 307 (by decide) (by norm_num) (by decide)
    (c := data74) (by decide +kernel)

private def data75 : Certificate :=
  [(15, 0xb20900270d410d0200d508301204d0fd0271101020810580e60e710400308803408c00f08a0170b00cc0ec0b40620010c70150e40690ab06707e0300521110ec0fb1120b70e607d03105e09b00d0fc05a0210221060f909809f0680f605b09e03004c08b0ad0240a90c10c00e410e, 0x10d00801d0420c50f40b808f0ad06609500f07406c0e202103401d0b00b71100ef07008906709710410604003c08705f01907a0741070d604908a06d0b40cf0b00480040780ab0ee0520ea0ca0401080a60cc0310fe0ea0f40cb10004207e0a205a11300109308005409e0b20150b408e),
   (25, 0xa60ec06809305107b0920f50e607102a0d40c10c10390490251070400440d801a0371100800130ae0550400ca00500407b11408f00f10c0c700606e03202003801a0e30ab0740940531090870a101011002e03b0e00c20d10bf0980e10d40e60fc0fd0ab0dc0ee0ff0fb10a0fd062, 0x580c70241050b309901f02100a0ba0730b60e70130db0aa0c80d110604902703d0760d50580a30590c209006600a0ac0290b80c20430ad03f0c10b80260880800b10bc0bf0d60f905b01600c0f000e01c0920e90ea05006610009901405103b03c08603507607d05507400e08a01b042)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked75 : Irreducible (OMA.S_oeis_a002893.g 75) :=
  irreducible_from_certificate 75 281 (by decide) (by norm_num) (by decide)
    (c := data75) (by decide +kernel)

private def data76 : Certificate :=
  [(4, 0x7b06904509506408208702002f08002c03306b09102b05006702b01908605006302905600a08404500e04e03e01000d02602f04301501005e02b06508005703607406b00606c09005308701905302d01403300d05f0720370250050a607402b02203401b01404802508003006606b06c, 0x6407a08408401603d05307004003103701404b02400200807204000a08b09701006303e0000430a606e0080960900850270a409807405501808e02c06605204f06b0a505607d08701a07e03201c00305707900804c09a0300650a006204708b04803405c07a01002001c06d02003802a05a),
   (38, 0xf07f02a00107102a04d00d08a06602b02108505106201c06d07e06a00609802302f02d07906804a07500207205b08101a08109402304e00d0140a307802c0440a402d08500705004108008709c02e0970330a607b04504605c07508a0050790450a10a509906e01e07103601d05e08f, 0x5e08a05804700506f09d07500f01508c0a106002c0a306a02506905f00406d00704c07802e04a06207c06801509700d03d08b06a04004405508209000204002f00006306309b01905608300803902d02c06c07d05a06d05803a08301b01709806605d06707c00006c08104408d03501b06f)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked76 : Irreducible (OMA.S_oeis_a002893.g 76) :=
  irreducible_from_certificate 76 167 (by decide) (by norm_num) (by decide)
    (c := data76) (by decide +kernel)

private def data77 : Certificate :=
  [(7, 0x18f06914301e12a08e1021580870e317a12c0691660670e207a14313814e0480100241a31451a412f1310fc15c1261231980560b410e16b14c1791650770c909e05e0670700ca13c17210c0671110b60510860550bb1830ad0e71210150be01f0a00d10710f41441300f118e13217e14318a, 0xb701c07e1030400510a60600bd01e18b04f02e0cc18619d01400114812b1380670e710319a15b0400db09c0200081230810c905f15e10205602009a1940e20280ae19606217806a0eb09a04603d04b02605e1941360a41340561620bd13d02618f01e0e009c18813d1070e70dd059058187157),
   (11, 0x1731580b304d13016d01105602901b17d03612718e0f219107d11508907f13604f0d71530dc0de0110f21610bd1641050a214e0901260a101918911a1670e303200410b00004711301f0340631480d119e0bc17a12c05f07518e06211901b0f219e05a1130bf13617314c01d0160a8056015, 0x19003815710e0fd15f03501a09f08f00d13e1800fc05a01e0250c41a105c16f06316212110b05e12f18104c0fc0f515f14f16b02b05719517e0880271430dc09309f0d101f1510d316e1220590720cf0a109a01200c18716a19903b00e03b09f00914c12a1570fa15a0b112308e1050830e0090)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked77 : Irreducible (OMA.S_oeis_a002893.g 77) :=
  irreducible_from_certificate 77 421 (by decide) (by norm_num) (by decide)
    (c := data77) (by decide +kernel)

private def data78 : Certificate :=
  [(6, 0x603015f0ca15d08500d15f02319416c02908a01f07f02303c12c01d16218a00904313d0d700c0711a305e0a90fc0451530e01430fe06e01b0ba13617703b0d809503e0c602a15a1250fc11119a08b13d18f05a0071600a90ea16917c06019e1490b01990701851740cb13114e00b17215e14b, 0x17501a13e0f10540310e41900730e40ee02f04d02917e0d611410f1a21310a518914d0e512c19a17204f0eb0a311a0c113715909218f07806412205d0c319d19d0940d61680880a011703e05c17010b0b312a0340ca1361ac0ed16902200b0da06802e16a04904f0cf0251480780380080df01016c),
   (26, 0xaa0b90421a80af1110b416911807919a1710560c512f09013b1a70b01831511790921860ad00f0c913a10f1811720cb00514510c18508505701910e0f70771a00b011e1090e305c11e0f002313411b0ab01603c1440430d30a80c711f02b01616706c12419109812a0640db1820970fc04316f, 0x15608e08505108b0730c30b315b1041a20910b207f15d0a305c03008905d1361111481320ee0360f807f0551a014c0f60220f213c0b10d60d018d13019a09a1251531080fc11f0f013313c1620b210a0841a213f0a005812305802e1380f408918614b0bf12202211017814606f0521ab0f815206e),
   (39, 0x1491251a90b20bd09c14c1201120240730041ad1ad06101b0ff1ad09a0561280f711a01a00915c1700b512a0680d00a40570e100805310b1090ae18d15012414010003f14112e0fd1ae00a0550ee0a708702604d0b20e70f71071080141730ee10702302f08a09905410a17e14516a11d0220f6, 0x1512e09314e02f09d03114a0220a70320e407708608509018500119615100015e0920a505808e0b202908213d0350180c507d0730470e506a10b03714719a05406419503f0660c31aa03514400419d10c06212a00210608a0e101602f0b018c17e11a0bb06208204b00c06a08011f0c216e00315e)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked78 : Irreducible (OMA.S_oeis_a002893.g 78) :=
  irreducible_from_certificate 78 431 (by decide) (by norm_num) (by decide)
    (c := data78) (by decide +kernel)

private def data80 : Certificate :=
  [(16, 0x4704106901d08108c07509005c0570000ac07101c06703201306c05b0a105409a02a02403c06109b04b08209106401a09600f01600706f05c03906d0ac05c00608802500803502406f09f02b09f00504604206c09f01401c0640850130460a305a09300701407d0480a002600b04105403109206f033, 0x220690090060b002707c08d05a0b001b03401507308103606c04402f0ae01403108709b0330a305006d02201c07f09100b09902905f00904901605400602005903e01d00401207d0a705a00802b01d01f07708905605d00f0580120a906105006508103903101304208b07808b04407f05103b085085093),
   (40, 0xa505005604602d0690430a102704606a05c0560a00ae08301201602406f0370310200110400aa0470b205804502904e0a303806307e00a05501e02a04203a0930000a00af05f06007601600a05106708106400900a07d0af08e02107e03608700b01f05d03909904406d05b06e0ad0a104b02503800b, 0x8608705907c04209302502105305700108b06202e03602c02c0120710680ae02e04503606202308d05c01b01c06803d09e06900f09e06002100a08c04503408700c08e0500b101c00400004b05600004a02003e0a608908801309b03807f05c05a00c0630a505302e03a08605407c05900d02104606a020)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked80 : Irreducible (OMA.S_oeis_a002893.g 80) :=
  irreducible_from_certificate 80 179 (by decide) (by norm_num) (by decide)
    (c := data80) (by decide +kernel)

private def data82 : Certificate :=
  [(2, 0x38919e1d420d1b23502d536414515f2f72281e325d29425e3a131730d2e815616e25c32c1c400b0ac3af25235918213315428429532804b0db0353873531501c008d37600a1d331e2fa1042192a218d1900152311ee1222b71002e118e2d00db3372a233a2f517e14d1d23af1ee0440322843690951002b61d8, 0x19e0d71472d32352d51f50a137c2fd14f0f52c128922d38c03905e20a0e11f73a91132111492a326e1b302d2f637627115639d1822a136e1a408b08c2012d917134c02b04f1b210935f07a2ec2a32f301a33d33511c2272e32011e710a1470842fc1731e52312f73ab0392d40360fb31513235b2852f033f113353),
   (41, 0x921b801f24c18700d1bb39e36f3631db2953ae3341162b11391c23193021fd0e225526633615634c29a20b2c42640a504f31e3b12ed2af17f3440901192102282713142e03b402325316f2a60392c23ad2922aa2da2b835d33034808c0451090fb09f0312ef19b2f70e31473b30d33b80552e11032bf38819c, 0x4d2e81813162b505b1c309f3592c20a116f1340c70b635415a02f0eb3361160bb0a634901b38a05116b27b17b0ba37925e0bd1713b801a1573a407b15d0981ea0d009b0bc11730f23c17909b0a12bb3871751fa3702c12fc2021013863a227a2112f038a0830f41c905d13335126800204a1cd1282d10e50f7229)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked82 : Irreducible (OMA.S_oeis_a002893.g 82) :=
  irreducible_from_certificate 82 953 (by decide) (by norm_num) (by decide)
    (c := data82) (by decide +kernel)

private def data84 : Certificate :=
  [(12, 0x1280da1e80be0a125d0072470102140ef21c22c1f816914120409b0dd17b22a2590591791021c221b0f607b0071b81ab03b02b10b14903e10c0992260d20551612550f409015524509d1090fb15c15405d1e00852370ca0b725b1e81031b50780490d80d60ea03015409b1c606723a0a503a0a312608d05726822e1d0, 0xfd03b1671c221f0541132131d504b04301602b25b0b410425620f0c318f0181e111c17511c00513218d0201e908d14a19e19c13525621415b09e1b12610240620ac0071c407004d0e723822e22a0f617a1db0ec1e20430ba0ff1e124819a2140ce21c1f91f10fe14913c03924407722207707e07a1721b601816512b096),
   (28, 0x2640a109f0e700e14f06005e0f518c1b40e50c01ca0dc2471210911d011226301f08b0a510c1cd0fc2150fc1970c215718e19502e21c0e12380152671c925e0e810611d14f03711e14310b17c23c19418121721f18313e24d1690f015513f0210e11f313312c0130e00c51710381561ee22515b02306e167131090051, 0x1d81a609c1691a005216720120f1b80460d41c106a2401e52641b51dd25922e09907e10224a11501d21822717513603f0d20fa10e0dd09b04e11214721511423104f1660ae0b72190f91b116123408024921b0a303704803424606b0d315114e0d406206c1fc0842060640f81d51ac2630f419a18d01108220e1ed1611b3),
   (42, 0x23923e0870bf13602916c12f0cb0020a20ed1d21f618f21619125f1350bd05f03619111815226501e20a0eb10d1030d415a1ad1bf0c10522660a61741a50a30bb22d0d40f80b11231dc09f15622b0cd1b310524f1ed0cf04809315f1e915603318f0c60751b51d622f0cc0f90f81a31d11ea10317824021e102060164, 0x4d1f31c80d70841191bd06910308b0f20440bb02606823d0e81ef17724611a0650d02210f52030622680f10040031f422a0031c21460a426822e10b1561e70901c70af21e2212390ca14d1901c20c80710c009f0c702611e07f15012126109b1491bf21408803b1c924919e2420f90c00a200a12203118d22619009a18c)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked84 : Irreducible (OMA.S_oeis_a002893.g 84) :=
  irreducible_from_certificate 84 619 (by decide) (by norm_num) (by decide)
    (c := data84) (by decide +kernel)

private def data85 : Certificate :=
  [(5, 0x22e2a02230bb05e2710cc3643d313b23e3162a028a33c0ee16009e11a35a3a100f22a0163631db0723091d723f0ea1d526435006100d1740153a636637018007b2280cb1b60e32583ac27436b1e315b32613220c03935911f21d0300940bb1e83c40203450232bb3cf2740872c927021b2cc37225e2c60401ca074369307, 0x1c027c1df2072322080fe2753041531fd06030b05408e3970141eb0853df38c30f1e619922c2ce2220143983211772de0711050f31eb1a70c416437e0bc2ce07231b2f834f29005c2901db27904e2d515c32701627b01716505d0fe10e3c125a3e20622502eb17e03c2e028d2b500d2d20982343cd32009231936a3611b8285),
   (17, 0x2c01543430b70be07c0b13ac10f0ab0d81ed3471913023d537b0f40591cb25625920738915f2161df36c15a2940b61ce1cd2110d31d23ac0c103425e0792e93ae2e73c20c72c81512191640ca13f2f81d637d0e137b39f2b83110463ab0672c837600f0fc16410f07e37d1a124631926f0b31651a82a71f608513b29117f, 0x16100a1bf1421d80f81482980eb1c826f24614b1fe2722a633406c1c72010f71cb1ef23b3e00f03a83043cf1d70ac2b704315909828608f3501db31106432c2282300f53c00ad19220b2363513d92a00021b620d22638c36833138a0a110338c1560ca08909319c1ea31d18408f36c3c02061cc2a63b217d1a13e0316190001)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked85 : Irreducible (OMA.S_oeis_a002893.g 85) :=
  irreducible_from_certificate 85 997 (by decide) (by norm_num) (by decide)
    (c := data85) (by decide +kernel)

private def data86 : Certificate :=
  [(2, 0x3514f1250c80321370660070350c211c11011512115705212815b14100a03a0ed0d11360280a80460760c80cb0010dd00010415b0591480630be05c0151420e30980ed00906600914311a10115306d0430610331560aa0120aa09c1310e51160fd0b413702b0ac09f0da0251360ef12f12d01407511209305d0460fe12508a, 0x1815a10a03e0cf1200f507107814d0bf04504708d0d701a0480f100012706515c11f02b02313d06713a13a13910606b04400304c11a0bc0b20180f601302f12405d13107e00710b0860cf0b10d100e02502e0bc0b112a0f300e08b07f01d06f05606c05b08109a01e03a04f03a09d0da01102d09800a1350b703512e004007068),
   (43, 0x330f911912a0520930e40b60ea0f210201407600a10c0500f710611d03d0990211591151260800ae06013915606b0af0370fd1520cb0fa10b08808502a06f0a80570e90330a40a60810fa08904306211b15c05f00d08714d06700509c0d911a06505f1391060360570d80a30f605a0e909f02502a0561090270b912609c07c, 0x1350a809508811d0d300215b12a07803f09212808a15b0bc0ac0d90ec0180dc12102e01e0470110e201013108408608414415705d1420da09c1070610c11300ae0000fb05e04f0ec06014e14509b01715c0ae0ff0a713002e10109c05302a0e61400da1580c60ee06e0b502200f0e210c11700506513312c07512a1070dd029028)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked86 : Irreducible (OMA.S_oeis_a002893.g 86) :=
  irreducible_from_certificate 86 349 (by decide) (by norm_num) (by decide)
    (c := data86) (by decide +kernel)

private def data87 : Certificate :=
  [(3, 0x8704f0970cd00407e0e70b00d808b07f0860fa11210e0fc0940d90450bf0a00240b30130ec0e40bc0ea1010740d11100b611504c0a709f0ea0740250ad0d00660bc0f306c0620050a31040161070a204a0e70b109a0640f70990220e60bc10d0570c805c0830b40850b700705408c0130eb0a91150df02607800b0670b80fe0ad, 0x6003b06c06506910a03406203405c0a90fa0770d402d0950fb01c0fa0240d210609802b00a0400140810580a402f06006a0f30ff05f01f0240291090ca0b80e708b06f0061170640cd0900370410e407f10c02d10c09b1190aa0700fe06801704100f0d600e0ee0e701006604510f00510310c10111000701808a00b07f03f0a70cd),
   (29, 0x5b0340560180970fc0800980f308007a08f0ac04306d0410ce04704a1110470a90730ad05f1160ad00210a0201001190d20a102505f08009003100505708407700601410a05407006e01a0b71150980f900d1100b304a07908a08d0ec01a0420840df03107f03a0910ee0c306111109602104f0fb0f60db0a002300e0eb06d01c, 0x2f11502e0db0830520b103a0000e40ef0ff08c0490e20b30410be0bc0cf02709a08d11106e0da00401d0ef0d60fc00c07209d1070a700f0a402f0e70bc10611a0330440f50890580930dc02e01a07202006907e00e0eb0331100af0960751020ae0130c411207f1100e602b06a08603004804a0000f609700f032109064103061082)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked87 : Irreducible (OMA.S_oeis_a002893.g 87) :=
  irreducible_from_certificate 87 283 (by decide) (by norm_num) (by decide)
    (c := data87) (by decide +kernel)

private def data88 : Certificate :=
  [(8, 0x9502a0340910ee0140c20010230ac0910a60930d907b0c510701704d0290110990180c802703e00900008807e04107800009909b0a607b0860f30f705a0f10a505e05108c05a05d0310230d50b900d0690530b409006910503d0b80a00500000b705c0ac0af0ad0780f410e03103705c0eb01608408102800a0aa04c0b805d03c0f8, 0xa10601702704001f10a0760e40c004c06a0af0a40ab0f60df0b00e907f0780740bc00d01b02009b00a0e60460850d810307c0c10830990920090930000220a507b0dc08c0f00d30a80f40300610600e601f01a0320f502d06f0ae03303200c01602b03905e0250120470890a803d0820e60c202705202409707303f09507103d109071),
   (44, 0x670e010a01f0cd02b0990080bb0f510909d0420dc0cb0be0780490e501608801300a0ca0ac0fd0020f80f70fc0f108f0e208708f0fb0da0a803b0680c403b09803f06b08507e0f804e0de0df0ab08e0960a00480850570f109106509a05c0710300d902d02309006105d0150a90200200320e700a0580b602d0780600370b90d908c, 0x9807f10a0f50830ea08d09109710d0c104505200c08402906009d0fd0140bf0220e60a30f50aa0200320cc0840fe00f06c0300720620a41080b610a07f0c404800e0100260a91090460650f70180c40e10f205607f0250140f709f0b70a10b402610806a1000810920570e002801a0510ec0200bb00a07005a02708805f07110e0660de)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked88 : Irreducible (OMA.S_oeis_a002893.g 88) :=
  irreducible_from_certificate 88 271 (by decide) (by norm_num) (by decide)
    (c := data88) (by decide +kernel)

private def data90 : Certificate :=
  [(18, 0x780820390280d010d0630a70cc0bc0ae0d104511705512204c1290f00ae02203808908204009e0470ee0ee04208c09106c0830e50090e205e0720d81100ab0ed0f50820080720bc03d02c03511302211a0c10990d50c90621140840b505d0360000760fe0ef0a90640d509611306d09601b0c10481280910d405a0870750c309102300c, 0xc002b1320fb07106e1330870be0e91371300b01090f80540f20ec06b0d613508811f0fe00004e03206d0d302609d1090a40c812c0f607600100d0ea0ff0a406913205c04101b03f07407e01c01707110907e08407202c11301a1340ef05003212b0b41110860dc0f902a09910904004907311808e08d0f813408d0210940080a20a10b0017),
   (30, 0x1060f604903d12803a09f06912303e0ef06913402c0bb0f20c60410a80ec0730940fe00c0901020800cc0560b90500e900511f0e71360d005a08106d0090c813601501a0990da01612a01507f0890e90e60df05b08706d0ae08112608002d0c011005a0f21161111310fc0a200512d1320a602f03d0cd00f02b0fc10c0fb12a1050740560c0, 0x1270b909812b0640ea05b0640f404111306a11009c1200c108b0890ad02a06b0bc10d0b611306f0cc0e00e40300d606f0c00720a80b403f04206603406c12400f02a06c0470000290cf0470cb13709006a0ef0830fa13008207a1020750f40000e812e0e508001105804b1141190440a407c0fa0e90f510a0250f205700703a0230420b40c20ec),
   (45, 0x471170450720320c10af10907f0c905d0650d30c20930a600009806803401c00e0bf08004a12c13200a10a0ae0950b30d404906e05e0490820330d20ce12d12a07f08610302203105801403408a10c11501c1110230a610907703704c13705a0760b20091290b30550c610e0400ca0970bf06d07702203f0270e60b60fe0b90a407a10b0b8, 0xc10880cd0ff03f05c0610d81210a312000303a03600f0760b60c20e50a70e40ca01c09c07e0e30b905e0290530ee0210e40300cc0c70c30641300bb0f01120301080540a803106b0e007509e0bc0e012f07c1010d80030cb0b31070d311c0200ff12e0470740b60e903a11b0250fa0dc0b106702d06c10408006f0730280ad0b308e0ec0910ce)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked90 : Irreducible (OMA.S_oeis_a002893.g 90) :=
  irreducible_from_certificate 90 313 (by decide) (by norm_num) (by decide)
    (c := data90) (by decide +kernel)

private def data91 : Certificate :=
  [(7, 0x13211302616d1871660b30600ab11905a13f0d70da0fb0e014d11914400207a15015405d18904908f0ec1541130381070eb1460820c906d11a05103409512e00110408b0c113f0960560501100a40ad1510090e70cd13005a0ea0890e808b0091110820890ad15b13513a08a15608605309e0710b40ac09e07519815a16a10805a04e0b107f018, 0xa21300ee18302d01c02a03f04b0ab0390d813808616c11616a0530c704a0a31040cc00c0a50300360c915e05f03718c16009a14b0e518c0530d10e315c0fc02c1351410f517a15814b10512314e0ec0ad08302e09116506d13e15a0861270bd06112f0470a514900c0f504a02e0030c208319010e1480a30fc00e16a10413100a0091191340d2141),
   (13, 0x10e0631201790400be1610b00d514b15d16004410f0b404217e0910a116b19217b10214417e01803e15307f0d50c00ed15914f13e17b0ec13c07c1521811730eb05701b00f0ce0e016002606b1210220810c60c719415f03209f04f13b1550e01420e510814f0a913b16316406515b11c01f15f0ff0dc0720d20b00e208e14308f15d00301116c, 0xbb0e21050fb02b0381690f109215e1000e419807307810e16c0250aa10c0fb0100ea1240b91660d91740a30ac14206e18f0e309806b1360df09e16505a0b90210101830900a615b09401810707e0a609111e0bb1630d502d0fd0411901170df16c0841290eb14a0380e20bc09000a06217c18d06807a18016e1520310100d315317a053012020087)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked91 : Irreducible (OMA.S_oeis_a002893.g 91) :=
  irreducible_from_certificate 91 409 (by decide) (by norm_num) (by decide)
    (c := data91) (by decide +kernel)

private def data92 : Certificate :=
  [(4, 0x66922e0892a827f2304d72d902c4c08b65230ae87755276b55667a3484b38878961e03985a097790106a9333af01d4a087a02243b2e971e49c16d19f80e2510984e16ef52530076d31852022e4837705d702f34e5f383571948911014b6fa0c714f5458ad65c0610330c922910559130b48a7253fc88b6663f361032e2b73b380e35666386a48b844, 0x5ef5598396e04a976b4b40fe37f8148b99297235ef43251a1850d46aa54b5da0774b267e0fc38768b1b84b98413b67ee5f92a759137232c50694f21c2ac28e4d38b400829f2dc59a2ec22a0105ae62d5e00ee45f29470a7922039005e61be1de0504c27ec2206186433e88b37654a41aa7d980e43482d8575606c16806302682ab7196d37b64cd414065),
   (46, 0x98992889e90133d9a810c93c0f78b86de9425e77627da3073473b664a04208515b1a46cf0cc6de6847e757186f3c408e4921762d14642ab0de92c92d09e07612114343a8498981033498820607f402337e2a900914703614f7fe2398b10720ab5825544773838d18282c67742207bf0360d00860134ea2144403420023e858f5638cb00e79992b723, 0x82b8c16d251411f1f50b164a1713133d02a80067287fa96317b8095e43ce31b6b710168655b60420e10f44f2dd3036117d625c8c65657b616188d25347e30f58641316593b71d3589592e42269352bc0f23618d978448f8fe2b824d1593e87b73e28851c87b281414d2ec7467053dc04f3760e30935588981d50637665eb4aa1d20932d82151c7253741)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked92 : Irreducible (OMA.S_oeis_a002893.g 92) :=
  irreducible_from_certificate 92 2473 (by decide) (by norm_num) (by decide)
    (c := data92) (by decide +kernel)

private def data93 : Certificate :=
  [(3, 0xe205c1280030890aa0890fa01b0b309a15b11b05816606316d15f15a04205016c05915404104e06602704e16a09e15602615f00d09704308c0bc0ba0d404214d0b213e15a0f803d0a10a515301401a0f70ba0c716b1300f405003b0de06c16c00e0f20c403c03407213c0bb0060620cc14a09b1650f109d0200530db0fd1561450c21560420400760fd, 0xa812b05f14b0a308914601513405503a16114b0e60530d30340fe0de1380a20ca0cb01f01a12a0660f20c310902411a08b0aa1260fe16716e12608706a05c0750cf11a04c0340a308e0ff0a60fa16812c0770e90801430a91330ea04d00215e03216608d1470d406b12d16606604c01c05b0b60a913312012e10911f05e05a0890ca03c16c14210c01f0b1),
   (31, 0x11f0fa0380b70ca0390800db1660830f808e02615812513a1430950eb04b0d007d0dd1140991130cf04103307201e09907410e12f0c30d008a0140f11481331470770250871091350fd16d12c1190de0330cb11d0f607a0130140b91400511030641300d709c03816a07012708e09f0450d713b11410a03b0ba1220c608515b0ce0191560f705f133122, 0xee09f03b01f09a04d0c40ae0a61170cf16e00e0850620fa0c00d10ae07f05400813f00016100914f0020d610813a11a06c09d01b0b00c805d12a0221580830b70f50811250170ac0a813d12903a11e10c0180c20bb0c00ea0c212c07a1140e909300e09203906f07c0150a310d07f0ba0a510603a1550c61540230cd0a51151670b809f10312f0ba16716b)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked93 : Irreducible (OMA.S_oeis_a002893.g 93) :=
  irreducible_from_certificate 93 367 (by decide) (by norm_num) (by decide)
    (c := data93) (by decide +kernel)

private def data94 : Certificate :=
  [(2, 0xb70ef0e904e0f10830420390660b00040700cd02204b0020580120aa0980370b40330100b50850170a20b90dd0ab0290a40d00cc11b0870d80d30700400480cb0281201021220731230a404307504501a0f501b0671170f410f0460880cb08d08e06903f02d09906f05d1210d50c80a30fb02109d10802603a05009d02301107110e0dd00600305c067006, 0x890e703e0280bd0b409c09a0c10ce0d004701e01711a0640870a41170da10b09f0961190630a50380820b708e08e0fb0130870fc0ca0e502f0e00370b409210e0fd0fe03601d06705b00e0460a20640d709e1240b30be0800b603402004900a0e408d0db02300301003501410d0a90c10180550db01507904a0de05b1090900ce0f71120b00f712107410b0ea),
   (47, 0x1220ff1050571220f90600fa0980c10560df0900550c800011702d10000a07b0f30770de03801b1220bf0d405e0610980430630c901d07a05a02002d0750d50e70ee08803e0f61181051180e60090bf0540231090ea09e0ae0be07504c03802d03c0620cb0d807c06610d0dd07109a0be0160910b10a70f80090de10504008c0ca0350a10c20de0b70d6047, 0x8a12402a0c60d903c06611a03f05010f05a05f04f0230c305a0220640e00400bb0090180440690cd01305c10205201301702c10509400d03d0d70460600d60770cc0a20c202b0ef0320b80f41210020c50e904a05a0fa02d0ad00401500700e10202900a0520f20550b209f0180a70570650ce0c80dd07b05411907c0b90a412308f03310b0e105309001f124)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked94 : Irreducible (OMA.S_oeis_a002893.g 94) :=
  irreducible_from_certificate 94 293 (by decide) (by norm_num) (by decide)
    (c := data94) (by decide +kernel)

private def data95 : Certificate :=
  [(5, 0x11710d05d07104300d0c805a0eb08c10504509f05902c0e30530b40cf0680a606d10c06806c0580a10360000840020320680ae0600b002d0c00f904b0300230770a30140ce10e0f605500111207510a0220030681170b710a08c0e201910806c05305d0b500c1170ec0bf00d0100410b10360f70220da04b0260670030580f90470620eb08910405c0cb09a023, 0x571000170b307e07d0450eb02b0380360ec0ad00f09506a05f02f0f80870e502711211206210e06f0ec0630240000820fd07b07a0ef03b0e80d406b07a0fe0930bd0a60ea04d0d20990fa06c0fc0e01060a20c310a0b406808f06e0510810dc01506e10b05e03801b06808f0050740090b807804701e10405c0190c201d0940b110e0fa0240b202005800601e026),
   (19, 0xa500406701402803d0fe07f01011508807c0390da0b004605f02300f10911009f01b0620f505f0920b50f509c0d900d09711109e0920911050fd0a50df1061090060b40f105a10f0c30530980b208009b07b0df0b801808f00709101c0e10d40c10ff11403e10c04109f0220050a608806c0a804306b1180bf10010b00609e0150a903f0190850d50fa03e104, 0xac07c0380bf0d803600b0891100501101050520660060740ec0b506f0c60540ea01d04402909b02f0d80100c00090ae06d0a00a60c000a0ab0100560400a610d0d50f40280340d80470950880df09410900d09906c0ae04c0a31140e00dc10801a07709e0d50e90390aa0f50770150dc0c00d800508c0990c00bc0730d10d20260381150b91100ad0dd0a809f0df)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked95 : Irreducible (OMA.S_oeis_a002893.g 95) :=
  irreducible_from_certificate 95 281 (by decide) (by norm_num) (by decide)
    (c := data95) (by decide +kernel)

private def data96 : Certificate :=
  [(32, 0xf50b10830540fe0070f609000308b0a404c0d00e003205a0a302d0310fd0d404203e04c0e30a20270870ee0450e008204e02101109805e0e60f40910900180b901505d03b0b004a0be0e10230050a000d01b0080810e907009f0dd06f07200608a04d0cc0b30380540700240c60890c20b80ae0750b20cc0a807c02c0320d403909e05a0b207906401908003409d, 0x8d07c0bc0c10430a704606506b0b20db0a20870c80770500090660600c30c10760c80510ce07003909c0740570d70cd02401d0370fa0010b40a404e0a80b00bf02f07b0ac0440850090fb09c0ef0e904008609f0210d30100ce10003e0aa03a06409c0cf01800e0970350700fd0da00d0b20ec0e10550350690f30420d70d80120ae0e30450920ec0f9099087034003),
   (48, 0xa40610950bc0bc0440710110040cb0170ef06c07902b0010fb0600190fd09800e07202f0c00c10330dc0da0f60630fc0ac0480670b009f0400af0da0f20030250d609903f09604c0cf0b10f600e0390960600190140070e600c06408308d0410bc0870e509b0630fa01c08b0180da0b203c0db0650df0e302303d0a90590d607e0b807b03408f05c0920b0068089, 0x700240fe0d305c0750980eb0590b80470f70eb05b09b05a0850fa04302305b0750c60bc0d807e02a02c0ab0100b70020d70cd01b05206a02601d0b40960de0c00f605b0550ac0bd0c10330670d708b0470d30a10f90bb01803b0dc08904a05d05b0db0c300a09b0590660ac05d0ba0900de0b908809705c03504e0f505403102602b07c0ad08d0960c501a03b07e100)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked96 : Irreducible (OMA.S_oeis_a002893.g 96) :=
  irreducible_from_certificate 96 257 (by decide) (by norm_num) (by decide)
    (c := data96) (by decide +kernel)

private def data98 : Certificate :=
  [(14, 0x14954f2262a643a1114dc06827c0882d61fc38416a5623315731040921461c809d36d57613308327f4a55420e839715d2184a01d130e20e4f334e40d21330f32517236e2ec10e3ab17a03a25c06f5224e83613791cf1751b557933e1b149f4192ee2073fc3d13b234f1534230f224b37e19e1291c50fd4704b537f58327f06059e0883d101430639b10f5a61173a004f570, 0x54a1851ba2200da14252e2795561ac2fe05c3fd4363b844d4d00624f70431351fc0310201232bf29f04802d33a1823224f646a2a839a31935f0193c12023a230c0604ec1783c244a29c43d36c1cb00b24a29347f4c61a92832c810c0240704ae13e02e4be1090344a24e918925a0dd51345b3134be4a33711bd3f82151443031741ce01813838b0f84584872cd0e314b4a7450),
   (49, 0x3a75290af5051cc02619e0fe41219a2f33df25e56c35e3bd46735100b2193af08b4834691fc1ee20240354c31445407d3a207756a0fc58f1c909246d5142df2c73b027703d0511e02bf11416f1da09348e5a159c1850fe41d0903564a44c60333694f33a73b12a13272b604f38902b3882ae55a2ff21940835817455544240a3a24335443a227e41b2e22362c14033543cc, 0x3ee27b24952d45430458a1df0973da16545b0470de3771e00f74312811d452a0af09a0c83e52a91f222e1fe2734e200d5960ff5a636816b3ff32c15b04f2a500f4bb0ce05851c13d3790581162ac1680a418155943c23025945e4794fb0f30893003491213714200e53e905f3ff07c4253003c52212ae1f356607b09103b26517938e1534403ee3cc3cc1f101e09e0ba15f0eb)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked98 : Irreducible (OMA.S_oeis_a002893.g 98) :=
  irreducible_from_certificate 98 1447 (by decide) (by norm_num) (by decide)
    (c := data98) (by decide +kernel)

private def data99 : Certificate :=
  [(9, 0x17717b2902870e813c15e2e92de1fc08804f0ef1a608a00e1cd1591332e03050bd2f42790ee0102dd10f05e2352ba01703500923b11c15a3262b124431a1370e90b80e20462371d124f1110d912b0971ef2390f31590c526d19914d22400a21c14011b3251d627819830b30021b02600d2ab16819c0152da0802870a20dc25820c0a924020700e2440e92c403107b26b043271, 0x23e23d1fc1c22781a22082722c12802070020442e809921f28e2d31ed07307910d26220b31c1c621506700d2713070de15c2c51c912a1c321c1570460181490ca0d82aa27504530c2820e81d70c43091ac05c03c0e31f21512a20aa2461502a61181be1ac32320a2a12a51c01f129130e0bd20b0420621f420019018728a12f0d415325b2e11740b92821c92061ca1b11d229d316),
   (33, 0x28f16a06314a09412d1a71c807a3270e401809317812c04f0112461a314412f0831011d601715c2b71742a81d400d0ef0332b022230112e0b224817b08c1712fc1fe01620809c29c1322b130a0ed2f826615e15c1541ad23019a1f808409006016327e16f1aa1c62163230bf25a30117324d0fd0171261a61311eb1f11c41611f42211811f91de2962872fd24d0aa0452772fd, 0x1ba2e706030e29d12c19b16c2c02e00eb0ef24f14d17e1cc1b51380f12a71c92e91ba1551992e921a29605304c1641b806d02b2411ae2340e41032bc2640ba30b0f72a90181da22a2260022c02720d624b32706c18c0b330a1fe1ed1fe1401d927523510c01406902b28f1be1b11950732cf2030c71401d132809928d0b81d81830910fe0e11f732500a2c609a21a07917007c1ba)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked99 : Irreducible (OMA.S_oeis_a002893.g 99) :=
  irreducible_from_certificate 99 809 (by decide) (by norm_num) (by decide)
    (c := data99) (by decide +kernel)

private def data100 : Certificate :=
  [(20, 0xe80770a00811e81231970cb0e21031de0fb1d30610d118d19c1031191a50c81110fb10b15c11c0041100781d80790b41d91850ed01513f11f01f06d1541190f902d0740830d71ad00a1251a208511609a1480251c81df1390a91351a10af0db11117b1521b70c30b31970dc12f0a50b112201a05113408d1070220230cd09b1a103e0d809700c0740fb0ac1af1db1550c90921b5, 0x14112109f06009c15b1cf0ef03c15302014411a13f19414d07117d1080eb04014904b15703519809f0a11d81a817d0d61831ac0a51e01d116e0ae1700400cc1da02d0321361081950de03d09111915c12f1d20f303d0ed1dc1ba03f0050371bf07d0211a01731e019a1e211813900c0921740641880a11d314d01b04818c0e80c607d1c11c00870081c312f1cf10312606c1c31bd049),
   (50, 0x3b06a04b12c1a30e20bf05d0390ab0340670dc14c08c0da12f15214b0c111413e1330b60fe1ad1080c40021270770970c40000990d01dc1be1d819015e1ae09c18a0e90e00df0010ce16f0010040a604402913f14d1cc0be08c0a80ae04417e0190780df18e0bb00c0270411cd1271620e21901b20971c50071e714715b14a0d50d80931100bd08316c1ba02a0571e105d1471c3, 0x1920b301d1d115a09e18a0e712412e0960dd07218b08d0cc1d217e19104a15505105606f0711e50081d613a09a0fe19f15d0100af04a08f0b212d0b810d04b05a05c0e90a91261911981450be09f16119319213210506516e03b00615a01406405a0d90e515f0960c312116f11e10c1c81331970a10611511bf03f1ba1e60a610e0da0b81da19616c10401a17f09204f12e04209b17f)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked100 : Irreducible (OMA.S_oeis_a002893.g 100) :=
  irreducible_from_certificate 100 491 (by decide) (by norm_num) (by decide)
    (c := data100) (by decide +kernel)

end SunFinite

theorem OMA.solution : OMA.R_oeis_a002893_R1_H2_R1.H1 := by
  intro n hn hbound hprimePower
  interval_cases n
  · exact (hprimePower 2 0 (by norm_num) (by norm_num)).elim
  · exact (hprimePower 3 0 (by norm_num) (by norm_num)).elim
  · exact (hprimePower 2 1 (by norm_num) (by norm_num)).elim
  · exact (hprimePower 5 0 (by norm_num) (by norm_num)).elim
  · exact SunFinite.checked6
  · exact (hprimePower 7 0 (by norm_num) (by norm_num)).elim
  · exact (hprimePower 2 2 (by norm_num) (by norm_num)).elim
  · exact (hprimePower 3 1 (by norm_num) (by norm_num)).elim
  · exact SunFinite.checked10
  · exact (hprimePower 11 0 (by norm_num) (by norm_num)).elim
  · exact SunFinite.checked12
  · exact (hprimePower 13 0 (by norm_num) (by norm_num)).elim
  · exact SunFinite.checked14
  · exact SunFinite.checked15
  · exact (hprimePower 2 3 (by norm_num) (by norm_num)).elim
  · exact (hprimePower 17 0 (by norm_num) (by norm_num)).elim
  · exact SunFinite.checked18
  · exact (hprimePower 19 0 (by norm_num) (by norm_num)).elim
  · exact SunFinite.checked20
  · exact SunFinite.checked21
  · exact SunFinite.checked22
  · exact (hprimePower 23 0 (by norm_num) (by norm_num)).elim
  · exact SunFinite.checked24
  · exact (hprimePower 5 1 (by norm_num) (by norm_num)).elim
  · exact SunFinite.checked26
  · exact (hprimePower 3 2 (by norm_num) (by norm_num)).elim
  · exact SunFinite.checked28
  · exact (hprimePower 29 0 (by norm_num) (by norm_num)).elim
  · exact SunFinite.checked30
  · exact (hprimePower 31 0 (by norm_num) (by norm_num)).elim
  · exact (hprimePower 2 4 (by norm_num) (by norm_num)).elim
  · exact SunFinite.checked33
  · exact SunFinite.checked34
  · exact SunFinite.checked35
  · exact SunFinite.checked36
  · exact (hprimePower 37 0 (by norm_num) (by norm_num)).elim
  · exact SunFinite.checked38
  · exact SunFinite.checked39
  · exact SunFinite.checked40
  · exact (hprimePower 41 0 (by norm_num) (by norm_num)).elim
  · exact SunFinite.checked42
  · exact (hprimePower 43 0 (by norm_num) (by norm_num)).elim
  · exact SunFinite.checked44
  · exact SunFinite.checked45
  · exact SunFinite.checked46
  · exact (hprimePower 47 0 (by norm_num) (by norm_num)).elim
  · exact SunFinite.checked48
  · exact (hprimePower 7 1 (by norm_num) (by norm_num)).elim
  · exact SunFinite.checked50
  · exact SunFinite.checked51
  · exact SunFinite.checked52
  · exact (hprimePower 53 0 (by norm_num) (by norm_num)).elim
  · exact SunFinite.checked54
  · exact SunFinite.checked55
  · exact SunFinite.checked56
  · exact SunFinite.checked57
  · exact SunFinite.checked58
  · exact (hprimePower 59 0 (by norm_num) (by norm_num)).elim
  · exact SunFinite.checked60
  · exact (hprimePower 61 0 (by norm_num) (by norm_num)).elim
  · exact SunFinite.checked62
  · exact SunFinite.checked63
  · exact (hprimePower 2 5 (by norm_num) (by norm_num)).elim
  · exact SunFinite.checked65
  · exact SunFinite.checked66
  · exact (hprimePower 67 0 (by norm_num) (by norm_num)).elim
  · exact SunFinite.checked68
  · exact SunFinite.checked69
  · exact SunFinite.checked70
  · exact (hprimePower 71 0 (by norm_num) (by norm_num)).elim
  · exact SunFinite.checked72
  · exact (hprimePower 73 0 (by norm_num) (by norm_num)).elim
  · exact SunFinite.checked74
  · exact SunFinite.checked75
  · exact SunFinite.checked76
  · exact SunFinite.checked77
  · exact SunFinite.checked78
  · exact (hprimePower 79 0 (by norm_num) (by norm_num)).elim
  · exact SunFinite.checked80
  · exact (hprimePower 3 3 (by norm_num) (by norm_num)).elim
  · exact SunFinite.checked82
  · exact (hprimePower 83 0 (by norm_num) (by norm_num)).elim
  · exact SunFinite.checked84
  · exact SunFinite.checked85
  · exact SunFinite.checked86
  · exact SunFinite.checked87
  · exact SunFinite.checked88
  · exact (hprimePower 89 0 (by norm_num) (by norm_num)).elim
  · exact SunFinite.checked90
  · exact SunFinite.checked91
  · exact SunFinite.checked92
  · exact SunFinite.checked93
  · exact SunFinite.checked94
  · exact SunFinite.checked95
  · exact SunFinite.checked96
  · exact (hprimePower 97 0 (by norm_num) (by norm_num)).elim
  · exact SunFinite.checked98
  · exact SunFinite.checked99
  · exact SunFinite.checked100
