import OMAReductions.R_mo_289554_R1
import Mathlib.NumberTheory.Pell

/-!
Dem'yanenko, “Sums of four cubes” (1966), Theorem 1.
https://www.mathnet.ru/eng/ivm2756

The nonexceptional residue classes are obtained from a finite orbit of a
quadratic unit. For the remaining residue classes, explicit representations
give initial points on indefinite quadratics, and Pell units extend them.
-/

open OMA.R_mo_289554_R1

private abbrev q0 := ℤ × ℤ × ℤ × ℤ

private def q1 (v : q0) : ℤ :=
  v.1 ^ 3 + v.2.1 ^ 3 + v.2.2.1 ^ 3 + v.2.2.2 ^ 3

private def q2 {R : Type*} [CommRing R] (d : R) (p q : R × R) : R × R :=
  (p.1 * q.1 + d * p.2 * q.2, p.1 * q.2 + p.2 * q.1)

private theorem q3 {R : Type*} [CommRing R] (d : R) (p : R × R) :
    q2 d (1, 0) p = p := by
  ext <;> simp [q2]

private theorem q4 {R : Type*} [CommRing R] (d : R) (p : R × R) :
    q2 d p (1, 0) = p := by
  ext <;> simp [q2]

private theorem q5 {R : Type*} [CommRing R] (d : R) (p q r : R × R) :
    q2 d (q2 d p q) r = q2 d p (q2 d q r) := by
  ext <;> dsimp [q2] <;> ring

private def q6 {R : Type*} [CommRing R] (d : R) (u : R × R) : ℕ → R × R
  | 0 => (1, 0)
  | n + 1 => q2 d (q6 d u n) u

private theorem q7 {R : Type*} [CommRing R] (d : R) (u : R × R) (n m : ℕ) :
    q6 d u (n + m) = q2 d (q6 d u n) (q6 d u m) := by
  induction m with
  | zero => simp [q6, q4]
  | succ m ih =>
      rw [Nat.add_succ, q6, q6, ih, q5]

private def q8 (d : ℤ) (p : ℤ × ℤ) : ℤ := p.1 ^ 2 - d * p.2 ^ 2

private theorem q9 (d : ℤ) (p q : ℤ × ℤ) :
    q8 d (q2 d p q) = q8 d p * q8 d q := by
  dsimp [q8, q2]
  ring

private theorem q10 (d : ℤ) (u : ℤ × ℤ) (hu : q8 d u = 1) (i : ℕ) :
    q8 d (q6 d u i) = 1 := by
  induction i with
  | zero => simp [q6, q8]
  | succ i ih => rw [q6, q9, ih, hu, one_mul]

private def q11 : ℤ × ℤ := (-112488782561, -1923517596)

private def q12 {R : Type*} [CommRing R] : R × R :=
  (-112488782561, -1923517596)

private def q13 {R : Type*} [CommRing R] (v : R × R) : R :=
  (v.1 - 2 * v.2) ^ 3 + (163 * v.1 + 7563 * v.2) ^ 3 -
    (173 * v.1 + 7309 * v.2) ^ 3 + (89 * v.1 + 2693 * v.2) ^ 3

private abbrev q14 := ZMod 59814

private def q15 : ℕ → q14 × q14 → List ℕ
  | 0, _ => []
  | i + 1, p => (q13 p).val :: q15 i (q2 3420 p q12)

private def q16 : List ℕ :=
  ((List.range 3323).map (fun i => 18 * i + 2)).filter (fun x => x != 33230)

private def q17 : List ℕ → ℕ
  | [] => 0
  | r :: rs => (2 ^ r) ||| q17 rs

private theorem q18 (rs : List ℕ) (r : ℕ) :
    (q17 rs).testBit r = true ↔ r ∈ rs := by
  induction rs with
  | nil => simp [q17]
  | cons x xs ih =>
      rw [q17, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, ih, List.mem_cons]
      simp only [true_eq_decide_iff, eq_comm]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem q19 :
    q17 (q15 3322 (1, 0)) = q17 q16 := by
  decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem q20 : q6 (3420 : q14) q12 9966 = (1, 0) := by
  decide +kernel

private theorem q21 (m : ℕ) (p : q14 × q14) (r : ℕ)
    (hr : r ∈ q15 m p) :
    ∃ i < m, r = (q13 (q2 3420 p (q6 3420 q12 i))).val := by
  induction m generalizing p with
  | zero => simp [q15] at hr
  | succ m ih =>
      rw [q15, List.mem_cons] at hr
      rcases hr with rfl | hr
      · exact ⟨0, Nat.zero_lt_succ _, by simp [q6, q4]⟩
      · obtain ⟨i, hi, hri⟩ := ih _ hr
        refine ⟨i + 1, Nat.succ_lt_succ hi, hri.trans ?_⟩
        rw [q6, ← q5]
        congr 2
        ext <;> dsimp [q2] <;> ring

private theorem q22 (i : ℕ) :
    (((q6 3420 q11 i).1 : q14), ((q6 3420 q11 i).2 : q14)) =
      q6 3420 q12 i := by
  induction i with
  | zero => simp [q6]
  | succ i ih =>
      have h1 := congrArg Prod.fst ih
      have h2 := congrArg Prod.snd ih
      change (↑(q6 3420 q11 i).1 : q14) = (q6 3420 q12 i).1 at h1
      change (↑(q6 3420 q11 i).2 : q14) = (q6 3420 q12 i).2 at h2
      rw [q6, q6]
      simp only [q11, q12] at h1 h2
      ext <;> dsimp [q2, q11, q12] <;>
        push_cast <;> rw [h1, h2]

private theorem q23 (i t : ℕ) :
    q6 (3420 : q14) q12 (i + 9966 * t) = q6 3420 q12 i := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, q7, ih, q20, q4]

private theorem q24 (k a b : ℤ) :
    q1 (24 * k + 163 * a + 7563 * b, -(27 * k + 173 * a + 7309 * b),
      19 * k + 89 * a + 2693 * b, -(10 * k - a + 2 * b)) =
      q13 (a,b) - 59814 * k * q8 3420 (a,b) := by
  dsimp [q1, q13, q8]
  ring



private theorem q25 (N : ℤ) (h18 : N % 18 = 2) (hne : N % 3323 ≠ 0) :
    ∃ i : ℕ, (N : q14) = q13 (q6 3420 q12 i) := by
  let r := (N : q14).val
  have hlt : r < 59814 := ZMod.val_lt _
  have hrem : (r : ℤ) = N % 59814 := ZMod.val_intCast _
  have hrem18 : r % 18 = 2 := by omega
  have hrne : r ≠ 33230 := by
    intro h
    rw [h] at hrem
    apply hne
    omega
  have hmem : r ∈ q16 := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_map.mpr ⟨r / 18, List.mem_range.mpr (by omega), by omega⟩, ?_⟩
    simpa using hrne
  have hmemOrbit : r ∈ q15 3322 (1, 0) := by
    apply (q18 _ _).mp
    rw [q19]
    exact (q18 _ _).mpr hmem
  obtain ⟨i, -, hi⟩ := q21 _ _ _ hmemOrbit
  rw [q3] at hi
  refine ⟨i, ?_⟩
  calc
    (N : q14) = (r : q14) := (ZMod.natCast_zmod_val _).symm
    _ = (((q13 (q6 3420 q12 i) : q14).val : ℕ) : q14) :=
      congrArg (fun x : ℕ => (x : q14)) hi
    _ = _ := ZMod.natCast_zmod_val _

private theorem q26 (i : ℕ) :
    ((q13 (q6 3420 q11 i) : ℤ) : q14) =
      q13 (q6 3420 q12 i) := by
  rw [← q22]
  simp only [q13, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow,
    Int.cast_ofNat]

private def q27 : ℤ × ℤ := (112488782561, 1923517596)

private theorem q28 (i : ℕ) :
    0 < (q6 3420 q27 i).1 ∧ 0 ≤ (q6 3420 q27 i).2 := by
  induction i with
  | zero => simp [q6]
  | succ i ih =>
      obtain ⟨h1,h2⟩ := ih
      rw [q6]
      dsimp only [q2, q27] at *
      constructor <;> linarith

private theorem q29 (i : ℕ) :
    (q6 3420 q11 i).1 = (-1 : ℤ) ^ i * (q6 3420 q27 i).1 ∧
    (q6 3420 q11 i).2 = (-1 : ℤ) ^ i * (q6 3420 q27 i).2 := by
  induction i with
  | zero => simp [q6]
  | succ i ih =>
      obtain ⟨h1,h2⟩ := ih
      rw [q6, q6]
      simp only [q11, q27] at h1 h2
      constructor <;> dsimp only [q2, q27, q11] <;>
        rw [h1, h2, pow_succ (-1 : ℤ) i] <;> ring

private theorem q30 :
    StrictMono (fun i => |(q6 3420 q11 i).1|) := by
  have h (i : ℕ) : |(q6 3420 q11 i).1| = (q6 3420 q27 i).1 := by
    rw [(q29 i).1, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (q28 i).1]
  apply strictMono_nat_of_lt_succ
  intro i
  rw [h, h, q6]
  obtain ⟨hp, hq⟩ := q28 i
  dsimp only [q2, q27] at *
  linarith

private def q31 (k a b : ℤ) : q0 :=
  (24 * k + 163 * a + 7563 * b, -(27 * k + 173 * a + 7309 * b),
    19 * k + 89 * a + 2693 * b, -(10 * k - a + 2 * b))

private theorem q32 {k a b l c d : ℤ}
    (h : q31 k a b = q31 l c d) : a = c := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg (fun v : q0 => v.2.1) h
  have h3 := congrArg (fun v : q0 => v.2.2.1) h
  dsimp only [q31] at h1 h2 h3
  linarith only [h1,h2,h3]

private theorem q33 (N : ℤ) (h18 : N % 18 = 2) (hne : N % 3323 ≠ 0) :
    {v : q0 | q1 v = N}.Infinite := by
  obtain ⟨i, hi⟩ := q25 N h18 hne
  let index (t : ℕ) := i + 9966 * t
  let coeff (t : ℕ) := q6 3420 q11 (index t)
  let shift (t : ℕ) := (q13 (coeff t) - N) / 59814
  let family (t : ℕ) := q31 (shift t) (coeff t).1 (coeff t).2
  have hinj : Function.Injective family := by
    intro r s hrs
    have he := q32 hrs
    have hin := q30.injective (congrArg abs he)
    change i + 9966 * r = i + 9966 * s at hin
    omega
  apply (Set.infinite_range_of_injective hinj).mono
  rintro _ ⟨t, rfl⟩
  change q1 (family t) = N
  have hunit : q8 3420 (coeff t) = 1 := q10 _ _ (by decide) _
  have hmod : (N : q14) = (↑(q13 (coeff t) : ℤ) : q14) := by
    change (N : q14) = ↑(q13 (q6 3420 q11 (i + 9966 * t)) : ℤ)
    rw [q26, q23]
    exact hi
  have hd : (59814 : ℤ) ∣ q13 (coeff t) - N :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 59814).mp hmod
  have hshift : 59814 * shift t = q13 (coeff t) - N := by
    have h := Int.emod_add_mul_ediv (q13 (coeff t) - N) 59814
    rw [Int.emod_eq_zero_of_dvd hd, zero_add] at h
    exact h
  change q1 (q31 (shift t) (coeff t).1 (coeff t).2) = N
  rw [q31, q24]
  have hc : ((coeff t).1, (coeff t).2) = coeff t := Prod.eta _
  rw [hc, hunit, mul_one, hshift]
  ring



private def q34 (step : ℤ × ℤ → ℤ × ℤ) (v : ℤ × ℤ) : ℕ → ℤ × ℤ
  | 0 => v
  | n + 1 => step (q34 step v n)

private def q35 (p q u v : ℤ) : q0 :=
  ((p + u) / 2, (p - u) / 2, (q + v) / 2, (q - v) / 2)

private theorem q36 (p q u v : ℤ)
    (hu : u ≡ p [ZMOD 2]) (hv : v ≡ q [ZMOD 2]) :
    4 * q1 (q35 p q u v) = p ^ 3 + q ^ 3 + 3 * (p * u ^ 2 + q * v ^ 2) := by
  change u % 2 = p % 2 at hu
  change v % 2 = q % 2 at hv
  have ha : 2 * ((p + u) / 2) = p + u := by omega
  have hb : 2 * ((p - u) / 2) = p - u := by omega
  have hc : 2 * ((q + v) / 2) = q + v := by omega
  have hd : 2 * ((q - v) / 2) = q - v := by omega
  have h : 8 * q1 (q35 p q u v) =
      2 * (p ^ 3 + q ^ 3 + 3 * (p * u ^ 2 + q * v ^ 2)) := by
    calc
      _ = (2 * ((p + u) / 2)) ^ 3 + (2 * ((p - u) / 2)) ^ 3 +
          (2 * ((q + v) / 2)) ^ 3 + (2 * ((q - v) / 2)) ^ 3 := by
        dsimp [q1, q35]
        ring
      _ = _ := by rw [ha, hb, hc, hd]; ring
  linarith only [h]

private theorem q37 (x y : ℤ) : |x - y| ≡ x + y [ZMOD 2] := by
  change |x-y| % 2 = (x+y) % 2
  rcases le_total y x with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    omega
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    omega

private theorem q38 (x y z t : ℤ) (hp : 0 < x + y) (hq : z + t < 0)
    (hn : ¬ IsSquare (-((x+y)*(z+t)))) (hne : x ≠ y ∨ z ≠ t) :
    {v : q0 | q1 v = q1 (x,y,z,t)}.Infinite := by
  let p := x + y
  let q := z + t
  let d := -(p*q)
  have hd : 0 < d := neg_pos.mpr (mul_neg_of_pos_of_neg hp hq)
  obtain ⟨u, hux, huy⟩ := Pell.Solution₁.exists_pos_of_not_isSquare hd hn
  let a := 1 + 2 * (d * u.y ^ 2)
  let b := 2 * (u.x * u.y)
  have ha : 1 < a := by
    have h : 0 < 2 * (d * u.y ^ 2) := by positivity
    dsimp [a]
    linarith
  have hb : 0 < b := by dsimp [b]; positivity
  have hax : a = (u*u).x := by
    rw [Pell.Solution₁.x_mul]
    dsimp [a]
    nlinarith only [u.prop]
  have hby : b = (u*u).y := by
    rw [Pell.Solution₁.y_mul]
    dsimp [b]
    ring
  have hab : a ^ 2 + p*q*b^2 = 1 := by
    have h := (u*u).prop
    rw [← hax, ← hby] at h
    dsimp [d] at h
    linear_combination h
  have ha2 : a ≡ 1 [ZMOD 2] := by change a % 2 = 1 % 2; dsimp [a]; omega
  have hb2 : b ≡ 0 [ZMOD 2] := by change b % 2 = 0 % 2; dsimp [b]; omega
  let step (w : ℤ × ℤ) : ℤ × ℤ :=
    (a*w.1 + ((-q)*b)*w.2, a*w.2 + (p*b)*w.1)
  let diffs (j : ℕ) := q34 step (|x-y|, |z-t|) j
  have hstep (j : ℕ) : diffs (j+1) = step (diffs j) := rfl
  have nonneg_at (j : ℕ) :
      0 ≤ (diffs j).1 ∧ 0 ≤ (diffs j).2 ∧ (0 < (diffs j).1 ∨ 0 < (diffs j).2) := by
    have hq' : 0 < -q := neg_pos.mpr hq
    have ha' : 0 < a := by omega
    induction j with
    | zero =>
        refine ⟨abs_nonneg _, abs_nonneg _, ?_⟩
        exact hne.imp (fun h => abs_pos.mpr (sub_ne_zero.mpr h))
          (fun h => abs_pos.mpr (sub_ne_zero.mpr h))
    | succ j ih =>
        obtain ⟨h1,h2,hnz⟩ := ih
        rw [hstep]
        dsimp only [step]
        refine ⟨by positivity, by positivity, Or.inl ?_⟩
        rcases hnz with hl | hr <;> positivity
  have strictFirst : StrictMono (fun j => (diffs j).1) := by
    apply strictMono_nat_of_lt_succ
    intro j
    obtain ⟨h1,h2,hnz⟩ := nonneg_at j
    have hq' : 0 < -q := neg_pos.mpr hq
    rw [hstep]
    dsimp only [step]
    rcases hnz with hl | hr
    · calc
        (diffs j).1 < a * (diffs j).1 := by
          simpa only [one_mul] using mul_lt_mul_of_pos_right ha hl
        _ ≤ _ := le_add_of_nonneg_right (by positivity)
    · have hl : (diffs j).1 ≤ a * (diffs j).1 := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right ha.le h1
      exact hl.trans_lt (lt_add_of_pos_right _ (by positivity))
  have parity (j : ℕ) : (diffs j).1 ≡ p [ZMOD 2] ∧ (diffs j).2 ≡ q [ZMOD 2] := by
    induction j with
    | zero => exact ⟨q37 _ _, q37 _ _⟩
    | succ j ih =>
        rw [hstep]
        dsimp only [step]
        constructor
        · have h := (ha2.mul ih.1).add (((Int.ModEq.refl (-q)).mul hb2).mul ih.2)
          simpa only [one_mul, mul_zero, zero_mul, add_zero] using h
        · have h := (ha2.mul ih.2).add (((Int.ModEq.refl p).mul hb2).mul ih.1)
          simpa only [one_mul, mul_zero, zero_mul, add_zero] using h
  have preserved (j : ℕ) :
      p * (diffs j).1 ^ 2 + q * (diffs j).2 ^ 2 = p * |x-y| ^ 2 + q * |z-t| ^ 2 := by
    induction j with
    | zero => rfl
    | succ j ih =>
        rw [hstep]
        calc
          _ = (a ^ 2 + p*q*b^2) * (p * (diffs j).1 ^ 2 + q * (diffs j).2 ^ 2) := by
            dsimp only [step]
            ring
          _ = _ := by rw [hab, one_mul, ih]
  let family (j : ℕ) := q35 p q (diffs j).1 (diffs j).2
  have hx (j : ℕ) : 2 * (family j).1 = p + (diffs j).1 := by
    have h := (parity j).1
    change (diffs j).1 % 2 = p % 2 at h
    change 2 * ((p + (diffs j).1) / 2) = p + (diffs j).1
    omega
  have hinj : Function.Injective family := by
    intro j k h
    have heq := congrArg Prod.fst h
    apply strictFirst.injective
    change (diffs j).1 = (diffs k).1
    have hj := hx j
    have hk := hx k
    omega
  apply (Set.infinite_range_of_injective hinj).mono
  rintro _ ⟨j,rfl⟩
  change q1 (family j) = q1 (x,y,z,t)
  have h := q36 p q _ _ (parity j).1 (parity j).2
  rw [preserved] at h
  have hseed : 4 * q1 (x,y,z,t) =
      p ^ 3 + q ^ 3 + 3 * (p * |x-y| ^ 2 + q * |z-t| ^ 2) := by
    rw [sq_abs, sq_abs]
    dsimp [q1, p, q]
    ring
  change 4 * q1 (family j) = _ at h
  linarith only [h, hseed]

private theorem q39 (x y z t : ℤ)
    (hd : 0 < -((x+y)*(z+t))) (hn : ¬ IsSquare (-((x+y)*(z+t))))
    (hne : x ≠ y ∨ z ≠ t) :
    {v : q0 | q1 v = q1 (x,y,z,t)}.Infinite := by
  have hmul : (x+y)*(z+t) < 0 := neg_pos.mp hd
  rcases mul_neg_iff.mp hmul with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exact q38 x y z t h1 h2 hn hne
  · have hs : q1 (z,t,x,y) = q1 (x,y,z,t) := by dsimp [q1]; ring
    rw [← hs]
    apply q38 z t x y h2 h1
    · simpa only [mul_comm] using hn
    · exact hne.symm



private theorem q40 (a b c x : ℤ) (ha : 0 < a) (hd : b^2 < 4*a*c) :
    0 < a*x^2+b*x+c := by
  have he : 4*a*(a*x^2+b*x+c) = (2*a*x+b)^2 + (4*a*c-b^2) := by ring
  have hp : 0 < 4*a*(a*x^2+b*x+c) := by
    rw [he]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sub_pos.mpr hd)
  by_contra! h
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 4*a) h)) hp

private theorem q41 {D m : ℤ} (hm : 0 ≤ m) (hl : m^2 < D) (hu : D < (m+1)^2) :
    ¬ IsSquare D := by
  rintro ⟨z,hz⟩
  have hs : |z|^2 = D := by rw [sq_abs, pow_two, ← hz]
  rcases le_or_gt |z| m with hh | hh
  · have h := mul_self_le_mul_self (abs_nonneg z) hh
    nlinarith only [h, hs, hl]
  · have hh' : m+1 ≤ |z| := by omega
    have h := mul_self_le_mul_self (show 0 ≤ m+1 by omega) hh'
    nlinarith only [h, hs, hu]

private theorem q42 {D m w : ℤ} (he : D = m^2-w^2)
    (hn : w ≠ 0) (hs : w^2 < 2*m-1) : 0 < D ∧ ¬ IsSquare D := by
  have hm : 0 ≤ m-1 := by have h := sq_nonneg w; omega
  have hl : (m-1)^2 < D := by nlinarith only [he, hs]
  have hu : D < (m-1+1)^2 := by
    nlinarith only [he, sq_pos_of_ne_zero hn]
  exact ⟨(sq_nonneg _).trans_lt hl, q41 hm hl hu⟩

private theorem q43 {D m w : ℤ} (he : D = m^2-w^2)
    (hl : 2*m-1 < w^2) (hu : w^2 < 4*m-4) : 0 < D ∧ ¬ IsSquare D := by
  have hm : 0 ≤ m-2 := by have h := sq_nonneg w; omega
  have hlo : (m-2)^2 < D := by nlinarith only [he, hu]
  have hup : D < (m-2+1)^2 := by nlinarith only [he, hl]
  exact ⟨(sq_nonneg _).trans_lt hlo, q41 hm hlo hup⟩

private theorem q44 (m : ℕ) (s a b c r : ℤ) (hd : (a*s+b) % m = 0)
    (hc : (c : ZMod m) * (a : ZMod m) = 1) (hr : (a : ZMod m)*r+b = 0) :
    (s : ZMod m) = r := by
  have h : ((a*s+b : ℤ) : ZMod m) = 0 := by
    simpa only [Int.cast_zero] using
      (ZMod.intCast_eq_intCast_iff' (a*s+b) 0 m).mpr (by simpa using hd)
  push_cast at h
  have hmul : (a : ZMod m)*(s : ZMod m) = (a : ZMod m)*(r : ZMod m) :=
    add_right_cancel (h.trans hr.symm)
  have hscaled := congrArg (fun v : ZMod m => (c : ZMod m)*v) hmul
  simpa only [← mul_assoc, hc, one_mul] using hscaled
private theorem q45 (s : ℤ) :
    {v : q0 | q1 v = 54*s+2}.Infinite := by
  let x := 29484*s^2+2211*s+43
  let y := 9828*s^2+485*s+4
  let z := -(29484*s^2+2157*s+41)
  let t := -(9828*s^2+971*s+22)
  let m := 39312*s^2+2912*s+55
  let w := 216*s+8
  have hid : -((x+y)*(z+t)) = m^2-w^2 := by dsimp [x,y,z,t,m,w]; ring
  have hs : w^2 < 2*m-1 := by
    dsimp [w,m]
    nlinarith only [q40 31968 2368 45 s (by decide) (by decide)]
  have hn : w ≠ 0 := by dsimp [w]; omega
  have ⟨hp,hns⟩ := q42 hid hn hs
  have hxy : x ≠ y := by
    have hpos := q40 19656 1726 39 s (by decide) (by decide)
    dsimp [x,y]
    intro h
    nlinarith only [h, hpos]
  have hsum : q1 (x,y,z,t) = 54*s+2 := by dsimp [q1,x,y,z,t]; ring
  rw [← hsum]
  exact q39 x y z t hp hns (Or.inl hxy)

private theorem q46 (s : ℤ) (hd : (54*s+20)%3323 = 0) :
    {v : q0 | q1 v = 54*s+20}.Infinite := by
  let x := 3*s-11
  let y := s+2
  let z := -3*s+10
  let t := -s+7
  let m := |4*s-13|
  have hsr : (s : ZMod 3323) = 615 :=
    q44 3323 s 54 20 800 615 hd (by decide) (by decide)
  have hs : s % 3323 = 615 := (ZMod.intCast_eq_intCast_iff' s 615 3323).mp hsr
  have hm : 9 ≤ m := by
    dsimp only [m]
    rcases le_total 0 (4*s-13) with h | h
    · rw [abs_of_nonneg h]
      omega
    · rw [abs_of_nonpos h]
      omega
  have hid : -((x+y)*(z+t)) = m^2-(4 : ℤ)^2 := by
    dsimp only [m,x,y,z,t]
    rw [sq_abs]
    ring
  have ⟨hp,hns⟩ := q42 hid (by decide) (by omega)
  have hxy : x ≠ y := by dsimp [x,y]; omega
  have hsum : q1 (x,y,z,t) = 54*s+20 := by dsimp [q1,x,y,z,t]; ring
  rw [← hsum]
  exact q39 x y z t hp hns (Or.inl hxy)

private theorem q47 (s : ℤ) (hd : (216*s+92)%3323 = 0) :
    {v : q0 | q1 v = 216*s+92}.Infinite := by
  let x := 3*s-164
  let y := -s+71
  let z := -3*s+160
  let t := s-35
  let m := |2*s-109|
  have hsr : (s : ZMod 3323) = 1538 :=
    q44 3323 s 216 92 200 1538 hd (by decide) (by decide)
  have hs : s % 3323 = 1538 := (ZMod.intCast_eq_intCast_iff' s 1538 3323).mp hsr
  have hm : 129 ≤ m := by
    dsimp only [m]
    rcases le_total 0 (2*s-109) with h | h
    · rw [abs_of_nonneg h]
      omega
    · rw [abs_of_nonpos h]
      omega
  have hid : -((x+y)*(z+t)) = m^2-(16 : ℤ)^2 := by
    dsimp only [m,x,y,z,t]
    rw [sq_abs]
    ring
  have ⟨hp,hns⟩ := q42 hid (by decide) (by omega)
  have hxy : x ≠ y := by dsimp [x,y]; omega
  have hsum : q1 (x,y,z,t) = 216*s+92 := by dsimp [q1,x,y,z,t]; ring
  rw [← hsum]
  exact q39 x y z t hp hns (Or.inl hxy)

private theorem q48 (s : ℤ) :
    {v : q0 | q1 v = 216*s-16}.Infinite := by
  let x := 14742*s^2-2157*s+82
  let y := 4914*s^2-971*s+44
  let z := -(14742*s^2-2211*s+86)
  let t := -(4914*s^2-485*s+8)
  let m := 19656*s^2-2912*s+110
  let w := 216*s-16
  have hid : -((x+y)*(z+t)) = m^2-w^2 := by dsimp [x,y,z,t,m,w]; ring
  have hl : 2*m-1 < w^2 := by
    dsimp [m,w]
    by_cases h : 0 < s
    · have hh := mul_nonneg (show 0 ≤ s by omega) (show 0 ≤ s-1 by omega)
      nlinarith only [hh, h]
    · nlinarith only [sq_nonneg s, (show s ≤ 0 by omega)]
  have hu : w^2 < 4*m-4 := by
    dsimp [w,m]
    nlinarith only [q40 31968 (-4736) 180 s (by decide) (by decide)]
  have ⟨hp,hns⟩ := q43 hid hl hu
  have hxy : x ≠ y := by
    have hpos := q40 9828 (-1186) 38 s (by decide) (by decide)
    dsimp [x,y]
    intro h
    nlinarith only [h,hpos]
  have hsum : q1 (x,y,z,t) = 216*s-16 := by dsimp [q1,x,y,z,t]; ring
  rw [← hsum]
  exact q39 x y z t hp hns (Or.inl hxy)

private theorem q49 (s : ℤ) :
    {v : q0 | q1 v = 3323*(108*s+46)}.Infinite := by
  let x := 29484*s^2+25143*s+5731
  let y := 9828*s^2+8129*s+1802
  let z := -(29484*s^2+25089*s+5708)
  let t := -(9828*s^2+8615*s+2009)
  let m := 39312*s^2+33488*s+7625
  let w := 216*s+92
  have hid : -((x+y)*(z+t)) = m^2-w^2 := by dsimp [x,y,z,t,m,w]; ring
  have hs : w^2 < 2*m-1 := by
    dsimp [w,m]
    nlinarith only [q40 31968 27232 6785 s (by decide) (by decide)]
  have hn : w ≠ 0 := by dsimp [w]; omega
  have ⟨hp,hns⟩ := q42 hid hn hs
  have hxy : x ≠ y := by
    have hpos := q40 19656 17014 3929 s (by decide) (by decide)
    dsimp [x,y]
    intro h
    nlinarith only [h,hpos]
  have hsum : q1 (x,y,z,t) = 3323*(108*s+46) := by
    dsimp [q1,x,y,z,t]
    ring
  rw [← hsum]
  exact q39 x y z t hp hns (Or.inl hxy)

private theorem q50 (k : ℤ) (h0 : k%3 ≠ 0) (h1 : k%3 ≠ 1)
    (h5 : k%12 ≠ 5) (h11 : k%12 ≠ 11) : k%6 = 2 := by
  have h3 := Int.emod_emod_of_dvd k (show (3 : ℤ) ∣ 12 from ⟨4, rfl⟩)
  have h6 := Int.emod_emod_of_dvd k (show (6 : ℤ) ∣ 12 from ⟨2, rfl⟩)
  omega

private theorem q51 (k : ℤ) (hD : (18*k+2)%3323 = 0) :
    {v : q0 | q1 v = 18*k+2}.Infinite := by
  have h3 := Int.emod_add_mul_ediv k 3
  have h12 := Int.emod_add_mul_ediv k 12
  by_cases h0 : k%3 = 0
  · have he : 18*k+2 = 54*(k/3)+2 := by linarith only [h0,h3]
    rw [he]
    exact q45 (k/3)
  by_cases h1 : k%3 = 1
  · have he : 18*k+2 = 54*(k/3)+20 := by linarith only [h1,h3]
    rw [he] at hD ⊢
    exact q46 (k/3) hD
  by_cases h5 : k%12 = 5
  · have he : 18*k+2 = 216*(k/12)+92 := by linarith only [h5,h12]
    rw [he] at hD ⊢
    exact q47 (k/12) hD
  by_cases h11 : k%12 = 11
  · have he : 18*k+2 = 216*(k/12+1)-16 := by linarith only [h11,h12]
    rw [he]
    exact q48 (k/12+1)
  have h2 := q50 k h0 h1 h5 h11
  have h6 := Int.emod_add_mul_ediv k 6
  have hform : 18*k+2 = 38+108*(k/6) := by linarith only [h2,h6]
  have h38 : (18*k+2) % 108 = 38 := by
    rw [hform, Int.add_mul_emod_self_left]
    decide
  let q := (18*k+2)/3323
  have hq : 18*k+2 = 3323*q := by
    have hd := Int.emod_add_mul_ediv (18*k+2) 3323
    rw [hD, zero_add] at hd
    exact hd.symm
  have hdiv : (3323*q + (-38)) % 108 = 0 := by
    rw [← hq]
    exact (Int.emod_eq_emod_iff_emod_sub_eq_zero).mp h38
  have hc : (q : ZMod 108) = 46 :=
    q44 108 q 3323 (-38) 95 46 hdiv (by decide) (by decide)
  have hcongr : q % 108 = 46 := (ZMod.intCast_eq_intCast_iff' q 46 108).mp hc
  have h108 := Int.emod_add_mul_ediv q 108
  have he : 18*k+2 = 3323*(108*(q/108)+46) := by linarith only [hq,hcongr,h108]
  rw [he]
  exact q49 (q/108)

theorem OMA.solution : OMA.R_mo_289554_R1.H2 := by
  intro N hN
  change {v : q0 | q1 v = N}.Infinite
  by_cases hD : N % 3323 = 0
  · let k := N / 18
    have hNk : N = 18*k+2 := by
      have h := Int.emod_add_mul_ediv N 18
      rw [hN, add_comm] at h
      exact h.symm
    rw [hNk] at hD ⊢
    exact q51 k hD
  · exact q33 N hN hD
