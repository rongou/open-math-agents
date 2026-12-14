import OMAStatements.S_mo_295559
import Mathlib.Tactic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.ModEq
import Mathlib.Data.ZMod.Basic

/- The crux is the normalized S-factorization.
∀ (n r s t : Int), n % 2 = 1 → StarkTriple n r s t →
  ∃ (gamma : Mat2Z) (r' s' t' : Int),
    InGammaTheta gamma ∧ 16 ∣ gamma.a ∧ 16 ∣ gamma.d ∧
    StarkTriple n r' s' t' ∧
    matMul (upperMat r s t) matS = matMul gamma (upperMat r' s' t') ∧
    weberPsi gamma = 0
-/

open OMA.S_mo_295559

private theorem matrix_eq {M N : Mat2Z}
    (ha : M.a = N.a) (hb : M.b = N.b) (hc : M.c = N.c) (hd : M.d = N.d) :
    M = N := by
  cases M
  cases N
  congr

private theorem det_mul (M N : Mat2Z) : matDet (matMul M N) = matDet M * matDet N := by
  unfold matDet matMul
  dsimp only
  ring

private theorem matrix_assoc (L M N : Mat2Z) :
    matMul (matMul L M) N = matMul L (matMul M N) := by
  apply matrix_eq <;> simp only [matMul] <;> ring

private theorem matrix_one_mul (M : Mat2Z) : matMul matOne M = M := by
  apply matrix_eq <;> simp [matMul, matOne]

private theorem gamma_mul {M N : Mat2Z} (hM : InGammaTheta M) (hN : InGammaTheta N) :
    InGammaTheta (matMul M N) := by
  rcases hM with ⟨hm, ha, hb⟩
  rcases hN with ⟨hn, he, hf⟩
  change M.a ≡ M.d [ZMOD 2] at ha
  change M.b ≡ M.c [ZMOD 2] at hb
  change N.a ≡ N.d [ZMOD 2] at he
  change N.b ≡ N.c [ZMOD 2] at hf
  refine ⟨by simp [det_mul, hm, hn], ?_, ?_⟩
  · simpa only [matMul, Int.ModEq, add_comm (M.d * N.d)] using
      (ha.mul he).add (hb.mul hf.symm)
  · simpa only [matMul, Int.ModEq, add_comm (M.d * N.c)] using
      (ha.mul hf).add (hb.mul he.symm)

private theorem gamma_inv {M : Mat2Z} (hM : InGammaTheta M) :
    InGammaTheta (matInv M) ∧ matMul M (matInv M) = matOne ∧
      matMul (matInv M) M = matOne := by
  rcases hM with ⟨hm, ha, hb⟩
  change M.b ≡ M.c [ZMOD 2] at hb
  unfold matDet at hm
  refine ⟨⟨?_, ha.symm, hb.neg⟩, ?_, ?_⟩
  · simp only [matDet, matInv]
    linear_combination hm
  · apply matrix_eq <;> simp only [matMul, matInv, matOne]
    · linear_combination hm
    · ring
    · ring
    · linear_combination hm
  · apply matrix_eq <;> simp only [matMul, matInv, matOne]
    · linear_combination hm
    · ring
    · ring
    · linear_combination hm

private theorem odd_of_product {r t : Int} (h : (r * t) % 2 = 1) :
    r % 2 = 1 ∧ t % 2 = 1 := by
  rw [Int.mul_emod] at h
  have hr : r % 2 = 0 ∨ r % 2 = 1 := by omega
  have ht : t % 2 = 0 ∨ t % 2 = 1 := by omega
  rcases hr with hr | hr <;> rcases ht with ht | ht <;> simp_all

private theorem odd_bezout_sixteen (t : Int) (ht : t % 2 = 1) :
    ∃ x y : Int, t * x + 16 * y = 1 := by
  obtain ⟨u, rfl⟩ : ∃ u : Int, t = 2 * u + 1 := ⟨t / 2, by omega⟩
  exact ⟨1 - 2*u + 4*u^2 - 8*u^3, u^4, by ring⟩

private theorem sixteen_cancel_odd {t a : Int} (ht : t % 2 = 1) (h : 16 ∣ a * t) :
    16 ∣ a := by
  obtain ⟨x, y, hxy⟩ := odd_bezout_sixteen t ht
  obtain ⟨z, hz⟩ := h
  refine ⟨z * x + a * y, ?_⟩
  linear_combination -a * hxy + x * hz

private theorem stark_swap (n r s t : Int) (hn : n % 2 = 1)
    (hst : StarkTriple n r s t) :
    ∃ (gamma : Mat2Z) (r' s' t' : Int),
      InGammaTheta gamma ∧ 16 ∣ gamma.a ∧ 16 ∣ gamma.d ∧
      StarkTriple n r' s' t' ∧
      matMul (upperMat r s t) matS = matMul gamma (upperMat r' s' t') ∧
      weberPsi gamma = 0 := by
  rcases hst with ⟨hr, ht, hnrt, hs16, _, _, u₀, v₀, w₀, hprimitive⟩
  obtain ⟨s₀, rfl⟩ := hs16
  have htodd := (odd_of_product (hnrt ▸ hn)).2
  let R : Int := Int.gcd s₀ t
  have hR : 0 < R := by
    change (0 : Int) < (Int.gcd s₀ t : Int)
    exact_mod_cast Int.gcd_pos_of_ne_zero_right s₀ (ne_of_gt ht)
  obtain ⟨A, hA⟩ : R ∣ s₀ := Int.gcd_dvd_left s₀ t
  obtain ⟨C, hC⟩ : R ∣ t := Int.gcd_dvd_right s₀ t
  have hCpos : 0 < C := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos hR.le h
    omega
  have hCodd := (odd_of_product (hC ▸ htodd)).2
  let u := Int.gcdA s₀ t
  let v := Int.gcdB s₀ t
  have hAC : A * u + C * v = 1 := by
    apply Int.eq_of_mul_eq_mul_left (ne_of_gt hR)
    have h : R = s₀ * u + t * v := Int.gcd_eq_gcd_ab s₀ t
    rw [hA, hC] at h
    linear_combination -h
  obtain ⟨x, y, hxy⟩ := odd_bezout_sixteen C hCodd
  let j := (-(u * y * y)) % C
  let q := (-(u * y * y)) / C
  let b := 256 * A * q - v - 2 * A * u * x + A * u * C * x^2
  have hj0 : 0 ≤ j := Int.emod_nonneg _ (ne_of_gt hCpos)
  have hjc : j < C := Int.emod_lt_of_pos _ hCpos
  have hjq : j + C * q = -(u * y * y) := Int.emod_add_mul_ediv _ _
  have hd : -16 * j = 16 * u * y * y + 16 * C * q := by
    linear_combination -16 * hjq
  have hdet : 16 * A * (-16 * j) - b * C = 1 := by
    rw [hd]
    dsimp only [b]
    linear_combination hAC + A * u * (16 * y + 1 - C * x) * hxy
  have hb : b % 2 = 1 := by
    have h := congrArg (fun z : Int => z % 2) hdet
    change (16 * A * (-16 * j) - b * C) % 2 = 1 at h
    rw [Int.sub_emod, Int.mul_emod (16 * A), Int.mul_emod b, hCodd] at h
    have ha₀ : (16 * A) % 2 = 0 := by omega
    rw [ha₀] at h
    omega
  have hs : 16 * s₀ = 16 * A * R := by
    rw [hA]
    ring
  have hprod : R * (r * C) = n := by
    rw [← hnrt, hC]
    ring
  have htop : -r = 16 * A * (r * (16 * j)) + b * (r * C) := by
    linear_combination r * hdet
  have hnew0 : 0 ≤ r * (16 * j) := mul_nonneg hr.le (by omega)
  have hnewlt : r * (16 * j) < 16 * (r * C) := by
    calc
      r * (16 * j) = (16 * r) * j := by ring
      _ < (16 * r) * C := mul_lt_mul_of_pos_left hjc (by omega)
      _ = 16 * (r * C) := by ring
  let gamma : Mat2Z := ⟨16 * A, b, C, -16 * j⟩
  refine ⟨gamma, R, r * (16 * j), r * C, ⟨hdet, ?_, hb.trans hCodd.symm⟩,
    ⟨A, rfl⟩, ⟨-j, by dsimp [gamma]; ring⟩, ?_, ?_, ?_⟩
  · change (16 * A) % 2 = (-16 * j) % 2
    omega
  · refine ⟨hR, mul_pos hr hCpos, hprod, ⟨r * j, by ring⟩, hnew0, hnewlt, ?_⟩
    refine ⟨v₀ * (16 * A) + w₀ * C, -u₀ * (16 * A), -u₀ * b, ?_⟩
    rw [hs, hC] at hprimitive
    linear_combination hprimitive + u₀ * htop
  · apply matrix_eq <;> simp [matMul, upperMat, matS, gamma]
    · exact hs
    · simpa using htop
    · simpa [mul_comm] using hC
    · ring
  · have ha₀ : (16 * A) % 2 ≠ 1 := by omega
    have hd₂ : (16 * A + -16 * j) / 2 = 8 * (A - j) := by omega
    simp only [weberPsi, gamma, ha₀, if_false, hd₂]
    rw [mul_assoc, Int.mul_emod_right]

private theorem odd_square {t : Int} (ht : t % 2 = 1) : 8 ∣ 1 - t * t := by
  have h : t = 4 * (t / 4) + 1 ∨ t = 4 * (t / 4) + 3 := by omega
  generalize t / 4 = u at h
  rcases h with h | h
  · refine ⟨-(2*u^2 + u), ?_⟩
    rw [h]
    ring
  · refine ⟨-(2*u^2 + 3*u + 1), ?_⟩
    rw [h]
    ring

private abbrev Residue := ZMod 16

private theorem residue_modulus : (16 : Residue) = 0 := ZMod.natCast_self 16

private theorem cast_congr (x y : Int) :
    (x : Residue) = (y : Residue) ↔ x % 16 = y % 16 :=
  ZMod.intCast_eq_intCast_iff x y 16

private theorem parity_of_cast_eq {x y : Int} (h : (x : Residue) = (y : Residue)) :
    x % 2 = y % 2 :=
  Int.ModEq.of_dvd (by norm_num : (2 : Int) ∣ 16) ((cast_congr x y).mp h)

private theorem cast_even (z : Int) (hz : z % 2 = 0) :
    (z : Residue) = 2 * ((z / 2 : Int) : Residue) := by
  have h := congrArg (fun w : Int => (w : Residue)) (show z = 2 * (z / 2) by omega)
  simpa only [Int.cast_mul, Int.cast_ofNat] using h

private def weberNumerator (M : Mat2Z) : Residue :=
  if M.a % 2 = 1 then ((M.c : Residue) - M.b) * M.a
  else ((M.a : Residue) + M.d) * M.b

private theorem gamma_parities {M : Mat2Z} (hM : InGammaTheta M) :
    (M.a % 2 = 1 ∧ M.b % 2 = 0 ∧ M.c % 2 = 0 ∧ M.d % 2 = 1) ∨
    (M.a % 2 = 0 ∧ M.b % 2 = 1 ∧ M.c % 2 = 1 ∧ M.d % 2 = 0) := by
  rcases hM with ⟨hdet, had, hbc⟩
  have h := congrArg (fun z : Int => z % 2) hdet
  change (M.a * M.d - M.b * M.c) % 2 = 1 at h
  rw [Int.sub_emod, Int.mul_emod M.a, Int.mul_emod M.b, ← had, ← hbc] at h
  rcases Int.emod_two_eq_zero_or_one M.a with ha | ha <;>
    rcases Int.emod_two_eq_zero_or_one M.b with hb | hb <;>
    norm_num [ha, hb] at h <;> omega

private theorem gamma_det_cast {M : Mat2Z} (hM : InGammaTheta M) :
    (M.a : Residue) * M.d - (M.b : Residue) * M.c = 1 := by
  have h := congrArg (fun z : Int => (z : Residue)) hM.1
  unfold matDet at h
  push_cast at h
  exact h

private theorem odd_square_mul_double (a : Int) (ha : a % 2 = 1) (z : Residue) :
    ((a : Residue)^2 - 1) * (2 * z) = 0 := by
  obtain ⟨p, hp⟩ := odd_square ha
  have h := congrArg (fun w : Int => (w : Residue)) hp
  push_cast at h
  calc
    _ = -(1 - (a : Residue) * a) * (2 * z) := by ring
    _ = 16 * (-(p : Residue) * z) := by rw [h]; ring
    _ = 0 := by rw [residue_modulus, zero_mul]

private theorem gamma_S : InGammaTheta matS := by
  norm_num [InGammaTheta, matDet, matS]

private theorem numerator_right_S {M : Mat2Z} (hM : InGammaTheta M) :
    weberNumerator (matMul M matS) = weberNumerator M := by
  have hshape : matMul M matS = ⟨M.b, -M.a, M.d, -M.c⟩ := by
    apply matrix_eq <;> simp [matMul, matS]
  rw [hshape]
  rcases gamma_parities hM with ⟨ha, hb, _, _⟩ | ⟨ha, hb, _, _⟩ <;>
    simp [weberNumerator, ha, hb] <;> ring

private theorem T2_power_gamma (q : Int) : InGammaTheta (matT2Pow q) := by
  simp only [InGammaTheta, matDet, matT2Pow, mul_one, mul_zero, sub_zero, true_and]
  omega

private theorem numerator_right_T2 (q : Int) {M : Mat2Z} (hM : InGammaTheta M) :
    weberNumerator (matMul M (matT2Pow q)) = weberNumerator M - 2 * (q : Residue) := by
  have hshape : matMul M (matT2Pow q) =
      ⟨M.a, M.a * (2*q) + M.b, M.c, M.c * (2*q) + M.d⟩ := by
    apply matrix_eq <;> simp [matMul, matT2Pow]
  rw [hshape]
  rcases gamma_parities hM with ⟨ha, _, _, _⟩ | ⟨ha, _, hc, hd⟩
  · simp only [weberNumerator, ha, if_true, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    linear_combination -odd_square_mul_double M.a ha (q : Residue)
  · let A := M.a / 2
    let D := M.d / 2
    have hA : M.a = 2 * A := by dsimp [A]; omega
    have hD : M.d = 2 * D := by dsimp [D]; omega
    have hEven : (q * A * (A + 2 * D + q * M.c)) % 2 = 0 := by
      rw [Int.mul_emod (q * A), Int.mul_emod q A, Int.add_emod (A + 2 * D),
        Int.mul_emod q M.c, hc]
      have hAD : (A + 2 * D) % 2 = A % 2 := by omega
      rw [hAD]
      rcases Int.emod_two_eq_zero_or_one q with hq | hq <;>
        rcases Int.emod_two_eq_zero_or_one A with hA₂ | hA₂ <;> norm_num [hq, hA₂]
    obtain ⟨z, hz⟩ := Int.dvd_iff_emod_eq_zero.mpr hEven
    have hzc := congrArg (fun w : Int => (w : Residue)) hz
    have hAc := congrArg (fun w : Int => (w : Residue)) hA
    have hDc := congrArg (fun w : Int => (w : Residue)) hD
    push_cast at hzc hAc hDc
    have hzero : (2 * (q : Residue)) * M.a *
        ((M.a : Residue) + 2 * M.d + 2 * (q : Residue) * M.c) = 0 := by
      rw [hAc, hDc]
      calc
        _ = 8 * ((q : Residue) * A * ((A : Residue) + 2 * D + q * (M.c : Residue))) := by ring
        _ = 16 * (z : Residue) := by rw [hzc]; ring
        _ = 0 := by rw [residue_modulus, zero_mul]
    simp only [weberNumerator, ha, Int.zero_ne_one, if_false, Int.cast_add,
      Int.cast_mul, Int.cast_ofNat]
    linear_combination hzero - (2 * (q : Residue)) * gamma_det_cast hM

private def negativeLower (p : Int) : Mat2Z :=
  matMul (matMul matS (matT2Pow (-p))) matS

private theorem negativeLower_eq (p : Int) : negativeLower p = ⟨-1, 0, -2*p, -1⟩ := by
  apply matrix_eq <;> simp [negativeLower, matMul, matS, matT2Pow]

private theorem numerator_right_lower (p : Int) {M : Mat2Z} (hM : InGammaTheta M) :
    weberNumerator (matMul M (negativeLower p)) = weberNumerator M + 2 * (p : Residue) := by
  unfold negativeLower
  rw [← matrix_assoc, ← matrix_assoc,
    numerator_right_S (gamma_mul (gamma_mul hM gamma_S) (T2_power_gamma (-p))),
    numerator_right_T2 (-p) (gamma_mul hM gamma_S), numerator_right_S hM]
  push_cast
  ring

private theorem kill_even (a b : Int) (ha : a % 2 = 1) (hb : b % 2 = 0) :
    ∃ q : Int, (b : Residue) + (a : Residue) * (2 * (q : Residue)) = 0 := by
  obtain ⟨x, y, hxy⟩ := odd_bezout_sixteen a ha
  have h := congrArg (fun z : Int => (z : Residue)) hxy
  push_cast at h
  rw [residue_modulus, zero_mul, add_zero] at h
  refine ⟨-(b / 2) * x, ?_⟩
  push_cast
  linear_combination cast_even b hb - (2 * ((b / 2 : Int) : Residue)) * h

private theorem numerator_diagonal {M N : Mat2Z} (hM : InGammaTheta M) (hN : InGammaTheta N)
    (hb : (N.b : Residue) = 0) (hc : (N.c : Residue) = 0) :
    weberNumerator (matMul M N) = weberNumerator M + weberNumerator N := by
  have hb₂ : N.b % 2 = 0 := parity_of_cast_eq (y := 0) hb
  have hc₂ : N.c % 2 = 0 := parity_of_cast_eq (y := 0) hc
  have hodd := (gamma_parities hN).resolve_right (by omega)
  have ha := hodd.1
  have hd := hodd.2.2.2
  have hdet : (N.a : Residue) * N.d = 1 := by simpa [hb] using gamma_det_cast hN
  have hp : (matMul M N).a % 2 = M.a % 2 := by
    change (M.a * N.a + M.b * N.c) % 2 = M.a % 2
    rw [Int.add_emod, Int.mul_emod M.a, Int.mul_emod M.b, ha, hc₂]
    omega
  have hnum : weberNumerator N = 0 := by simp [weberNumerator, ha, hb, hc]
  rw [hnum, add_zero]
  simp only [weberNumerator, hp]
  simp only [matMul, Int.cast_add, Int.cast_mul, hb, hc, mul_zero, zero_add, add_zero]
  rcases gamma_parities hM with ⟨haM, _, hcM, _⟩ | ⟨haM, _, _, hdM⟩
  · simp only [haM, if_true]
    have hsq := odd_square_mul_double N.a ha ((M.c / 2 : Int) : Residue)
    rw [← cast_even M.c hcM] at hsq
    linear_combination (M.a : Residue) * hsq - ((M.b : Residue) * M.a) * hdet
  · simp only [haM, Int.zero_ne_one, if_false]
    have hsq := odd_square_mul_double N.d hd ((M.d / 2 : Int) : Residue)
    rw [← cast_even M.d hdM] at hsq
    linear_combination (M.b : Residue) * hsq + ((M.a : Residue) * M.b) * hdet

private theorem numerator_cancel_right {M N W : Mat2Z} {z : Residue}
    (hM : InGammaTheta M) (hN : InGammaTheta N)
    (hw : ∀ X, InGammaTheta X →
      weberNumerator (matMul X W) = weberNumerator X + z)
    (h : weberNumerator (matMul M (matMul N W)) =
      weberNumerator M + weberNumerator (matMul N W)) :
    weberNumerator (matMul M N) = weberNumerator M + weberNumerator N := by
  rw [← matrix_assoc, hw _ (gamma_mul hM hN), hw _ hN, ← add_assoc] at h
  exact add_right_cancel h

-- Clear the two off-diagonal residues using right multiplication.
private theorem numerator_mul_odd {M N : Mat2Z} (hM : InGammaTheta M) (hN : InGammaTheta N)
    (ha : N.a % 2 = 1) :
    weberNumerator (matMul M N) = weberNumerator M + weberNumerator N := by
  have hb := ((gamma_parities hN).resolve_right (by omega)).2.1
  obtain ⟨q, hq⟩ := kill_even N.a N.b ha hb
  let V := matMul N (matT2Pow q)
  have hV : InGammaTheta V := gamma_mul hN (T2_power_gamma q)
  have hbV : (V.b : Residue) = 0 := by
    simp only [V, matMul, matT2Pow, mul_one, Int.cast_mul, Int.cast_add, Int.cast_ofNat]
    simpa only [add_comm] using hq
  have hbV₂ : V.b % 2 = 0 := parity_of_cast_eq (y := 0) hbV
  have hdV := ((gamma_parities hV).resolve_right (by omega)).2.2.2
  have hcV := hV.2.2.symm.trans hbV₂
  obtain ⟨p, hp⟩ := kill_even V.d V.c hdV hcV
  let W := negativeLower p
  have hW : InGammaTheta W := gamma_mul (gamma_mul gamma_S (T2_power_gamma (-p))) gamma_S
  refine numerator_cancel_right (W := matT2Pow q) (z := -(2 * (q : Residue))) hM hN
    (fun X hx => by simpa only [sub_eq_add_neg] using numerator_right_T2 q hx) ?_
  change weberNumerator (matMul M V) = weberNumerator M + weberNumerator V
  refine numerator_cancel_right (W := W) hM hV (fun X hx => numerator_right_lower p hx) ?_
  apply numerator_diagonal hM (gamma_mul hV hW)
  · rw [show W = _ from negativeLower_eq p]
    change ((V.a * 0 + V.b * (-1) : Int) : Residue) = 0
    push_cast
    simp [hbV]
  · rw [show W = _ from negativeLower_eq p]
    change ((V.c * (-1) + V.d * (-2*p) : Int) : Residue) = 0
    push_cast
    linear_combination -hp

private theorem numerator_mul {M N : Mat2Z} (hM : InGammaTheta M) (hN : InGammaTheta N) :
    weberNumerator (matMul M N) = weberNumerator M + weberNumerator N := by
  by_cases ha : N.a % 2 = 1
  · exact numerator_mul_odd hM hN ha
  · have hb := ((gamma_parities hN).resolve_left (by omega)).2.1
    have hNS : (matMul N matS).a % 2 = 1 := by simpa [matMul, matS] using hb
    exact numerator_cancel_right (W := matS) (z := 0) hM hN
      (fun X hx => by simpa only [add_zero] using numerator_right_S hx)
      (numerator_mul_odd hM (gamma_mul hN gamma_S) hNS)

private theorem cast_twice_mod8 (z : Int) :
    ((2 * (z % 8) : Int) : Residue) = ((2 * z : Int) : Residue) :=
  (cast_congr _ _).mpr (by omega)

private theorem cast_twice_psi (M : Mat2Z) (hM : InGammaTheta M) :
    ((2 * weberPsi M : Int) : Residue) = weberNumerator M := by
  unfold weberPsi weberNumerator
  rcases gamma_parities hM with ⟨ha, hb, hc, _⟩ | ⟨ha, _, _, hd⟩
  · simp only [ha, if_true]
    have hdiv : 2 * ((M.c - M.b) / 2) = M.c - M.b := by omega
    have hprod : 2 * (((M.c - M.b) / 2) * M.a) = (M.c - M.b) * M.a := by
      linear_combination M.a * hdiv
    rw [cast_twice_mod8, hprod, Int.cast_mul, Int.cast_sub]
  · simp only [ha, Int.zero_ne_one, if_false]
    have hdiv : 2 * ((M.a + M.d) / 2) = M.a + M.d := by omega
    have hprod : 2 * (((M.a + M.d) / 2) * M.b) = (M.a + M.d) * M.b := by
      linear_combination M.b * hdiv
    rw [cast_twice_mod8, hprod, Int.cast_mul, Int.cast_add]

private theorem weber_mul (M N : Mat2Z) (hM : InGammaTheta M) (hN : InGammaTheta N) :
    weberPsi (matMul M N) = (weberPsi M + weberPsi N) % 8 := by
  have h := numerator_mul hM hN
  rw [← cast_twice_psi _ (gamma_mul hM hN), ← cast_twice_psi _ hM,
    ← cast_twice_psi _ hN, ← Int.cast_add, cast_congr] at h
  have hb : 0 ≤ weberPsi (matMul M N) ∧ weberPsi (matMul M N) < 8 := by
    unfold weberPsi
    split <;> omega
  omega

private theorem stark_shift (n k r s t : Int) (hn : n % 2 = 1)
    (hk : 3 ∣ k) (hst : StarkTriple n r s t) :
    let s' := starkT2S r s t
    let q := starkT2Q n r s t
    StarkTriple n r s' t ∧
    InGammaTheta (matT2Pow q) ∧
    matMul (upperMat r s t) matT2 = matMul (matT2Pow q) (upperMat r s' t) ∧
    (weberPsi (matT2Pow q) * k + weberPsi matT2 * (23 * n * k)) % 24 = 0 ∧
    starkT2InvS r s' t = s ∧
    starkT2S r (starkT2InvS r s t) t = s := by
  rcases hst with ⟨hr, ht, hrt, hs16, hs0, hslt, u, v, w, hprimitive⟩
  have htodd := (odd_of_product (hrt ▸ hn)).2
  obtain ⟨p, hp⟩ := odd_square htodd
  obtain ⟨s₀, hs⟩ := hs16
  let m := 16 * t
  let shift := 2 * r * (1 - t * t)
  let j := (s + shift) / m
  let S := (s + shift) % m
  let q := n + 8 * j
  have hm : 0 < m := by dsimp [m]; omega
  have hi : S + 16 * t * j = s + 2 * r * (1 - t*t) :=
    Int.emod_add_mul_ediv (s + shift) m
  change StarkTriple n r S t ∧ InGammaTheta (matT2Pow q) ∧
    matMul (upperMat r s t) matT2 = matMul (matT2Pow q) (upperMat r S t) ∧
    (weberPsi (matT2Pow q) * k + weberPsi matT2 * (23 * n * k)) % 24 = 0 ∧
    (S - shift) % m = s ∧ ((s - shift) % m + shift) % m = s
  refine ⟨⟨hr, ht, hrt, ?_, Int.emod_nonneg _ hm.ne', Int.emod_lt_of_pos _ hm, ?_⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨s₀ + r * p - t * j, ?_⟩
    linear_combination hi + hs + 2 * r * hp
  · refine ⟨u - 2 * (1 - t*t) * v, v, w + 16 * j * v, ?_⟩
    linear_combination hprimitive + v * hi
  · exact T2_power_gamma q
  · apply matrix_eq <;> simp [matMul, upperMat, matT2Pow, matT2]
    dsimp only [q]
    linear_combination -hi + 2 * t * hrt
  · have hpsi : weberPsi (matT2Pow q) = (-q) % 8 := by
      norm_num [weberPsi, matT2Pow]
      congr 1
      omega
    have hT : weberPsi matT2 = 7 := by decide
    have h8 : ((-q) % 8 + 7 * 23 * n) % 8 = 0 := by
      dsimp only [q]
      omega
    obtain ⟨z, hz⟩ := Int.dvd_iff_emod_eq_zero.mpr h8
    obtain ⟨k₀, rfl⟩ := hk
    rw [hpsi, hT, ← Int.dvd_iff_emod_eq_zero]
    refine ⟨z * k₀, ?_⟩
    linear_combination 3 * k₀ * hz
  · change (((s + shift) % m) - shift) % m = s
    rw [Int.sub_emod ((s + shift) % m), Int.emod_emod, ← Int.sub_emod,
      add_sub_cancel_right, Int.emod_eq_of_lt hs0 hslt]
  · rw [Int.add_emod ((s - shift) % m), Int.emod_emod, ← Int.add_emod,
      sub_add_cancel, Int.emod_eq_of_lt hs0 hslt]

private theorem upper_unique {n r₁ s₁ t₁ r₂ s₂ t₂ : Int} {g : Mat2Z}
    (hn : n % 2 = 1) (h₁ : StarkTriple n r₁ s₁ t₁) (h₂ : StarkTriple n r₂ s₂ t₂)
    (hg : InGammaTheta g)
    (h : upperMat r₁ s₁ t₁ = matMul g (upperMat r₂ s₂ t₂)) :
    r₁ = r₂ ∧ s₁ = s₂ ∧ t₁ = t₂ := by
  rcases h₁ with ⟨hr₁, _, _, hs₁, hs₁₀, hs₁lt, _⟩
  rcases h₂ with ⟨hr₂, ht₂, hrt₂, hs₂, hs₂₀, hs₂lt, _⟩
  have ha : r₁ = g.a * r₂ := by simpa [upperMat, matMul] using congrArg Mat2Z.a h
  have hb : s₁ = g.a * s₂ + g.b * t₂ := congrArg Mat2Z.b h
  have hc : 0 = g.c * r₂ := by simpa [upperMat, matMul] using congrArg Mat2Z.c h
  have hd : t₁ = g.c * s₂ + g.d * t₂ := congrArg Mat2Z.d h
  have hc₀ := (mul_eq_zero.mp hc.symm).resolve_right hr₂.ne'
  have had : g.a * g.d = 1 := by simpa [matDet, hc₀] using hg.1
  have ha₀ : 0 < g.a := by
    by_contra! hneg
    have hbound := mul_nonpos_of_nonpos_of_nonneg hneg hr₂.le
    omega
  have hd₀ : 0 < g.d := by
    by_contra! hneg
    have hbound := mul_nonpos_of_nonneg_of_nonpos ha₀.le hneg
    omega
  have hal : 1 ≤ g.a := by omega
  have hdl : 1 ≤ g.d := by omega
  have hbound := mul_nonneg (show 0 ≤ g.a - 1 by omega) (show 0 ≤ g.d - 1 by omega)
  have ha₁ : g.a = 1 := by nlinarith only [had, hal, hdl, hbound]
  have hd₁ : g.d = 1 := by simpa [ha₁] using had
  have hr : r₁ = r₂ := by simpa [ha₁] using ha
  have ht : t₁ = t₂ := by simpa [hc₀, hd₁] using hd
  rw [ha₁, one_mul] at hb
  have hbt : 16 ∣ g.b * t₂ := by
    have hdifference : s₁ - s₂ = g.b * t₂ := by omega
    rw [← hdifference]
    exact dvd_sub hs₁ hs₂
  have ht₂odd := (odd_of_product (hrt₂ ▸ hn)).2
  obtain ⟨j, hj⟩ := sixteen_cancel_odd ht₂odd hbt
  have hj₀ : j = 0 := by
    rcases lt_trichotomy j 0 with hneg | hzero | hpos
    · have hle := mul_le_mul_of_nonneg_right (show g.b ≤ -16 by omega) ht₂.le
      omega
    · exact hzero
    · have hle := mul_le_mul_of_nonneg_right (show 16 ≤ g.b by omega) ht₂.le
      omega
  have hb₀ : g.b = 0 := by omega
  exact ⟨hr, by simpa [hb₀] using hb, ht⟩

private theorem swap_unique (n r s t r₁ s₁ t₁ r₂ s₂ t₂ : Int) (g₁ g₂ : Mat2Z)
    (hn : n % 2 = 1) (h₁ : StarkTriple n r₁ s₁ t₁) (h₂ : StarkTriple n r₂ s₂ t₂)
    (hg₁ : InGammaTheta g₁) (hg₂ : InGammaTheta g₂)
    (he₁ : matMul (upperMat r s t) matS = matMul g₁ (upperMat r₁ s₁ t₁))
    (he₂ : matMul (upperMat r s t) matS = matMul g₂ (upperMat r₂ s₂ t₂)) :
    r₁ = r₂ ∧ s₁ = s₂ ∧ t₁ = t₂ := by
  have he : upperMat r₁ s₁ t₁ = matMul (matMul (matInv g₁) g₂) (upperMat r₂ s₂ t₂) := by
    rw [matrix_assoc, ← he₂, he₁, ← matrix_assoc, (gamma_inv hg₁).2.2, matrix_one_mul]
  exact upper_unique hn h₁ h₂ (gamma_mul (gamma_inv hg₁).1 hg₂) he

private theorem swap_involutive (n r s t r₁ s₁ t₁ r₂ s₂ t₂ : Int) (g₁ g₂ : Mat2Z)
    (hn : n % 2 = 1) (h₀ : StarkTriple n r s t) (h₂ : StarkTriple n r₂ s₂ t₂)
    (hg₁ : InGammaTheta g₁) (hg₂ : InGammaTheta g₂)
    (he₁ : matMul (upperMat r s t) matS = matMul g₁ (upperMat r₁ s₁ t₁))
    (he₂ : matMul (upperMat r₁ s₁ t₁) matS = matMul g₂ (upperMat r₂ s₂ t₂)) :
    r₂ = r ∧ s₂ = s ∧ t₂ = t := by
  let Q := matMul matS matS
  have hQQ : matMul Q Q = matOne := by apply matrix_eq <;> decide
  have hc : matMul Q (upperMat r s t) = matMul (upperMat r s t) Q := by
    apply matrix_eq <;> simp [Q, matMul, matS, upperMat]
  have he : matMul Q (upperMat r s t) = matMul (matMul g₁ g₂) (upperMat r₂ s₂ t₂) := by
    rw [hc]
    change matMul (upperMat r s t) (matMul matS matS) = _
    rw [← matrix_assoc, he₁, matrix_assoc, he₂, ← matrix_assoc]
  have hf : upperMat r s t = matMul (matMul Q (matMul g₁ g₂)) (upperMat r₂ s₂ t₂) := by
    rw [matrix_assoc, ← he, ← matrix_assoc, hQQ, matrix_one_mul]
  obtain ⟨hr, hss, ht⟩ :=
    upper_unique hn h₀ h₂ (gamma_mul (gamma_mul gamma_S gamma_S) (gamma_mul hg₁ hg₂)) hf
  exact ⟨hr.symm, hss.symm, ht.symm⟩

theorem OMA.solution : type_of% @OMA.S_mo_295559.main := by
  refine ⟨⟨⟨by norm_num [InGammaTheta, matDet, matOne],
    gamma_S, T2_power_gamma 1, ?_, ?_⟩,
    by decide, by decide, by decide, weber_mul⟩, stark_shift,
    ⟨stark_swap, swap_unique, swap_involutive⟩, ?_⟩
  · exact fun _ _ => gamma_mul
  · exact fun _ => gamma_inv
  · refine ⟨?_, ?_, ?_, ?_, by decide, by decide, by decide, by decide, ?_, ?_⟩
    · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, 0, 0, 1, by decide⟩
    · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, 1, 0, 0, by decide⟩
    · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, 1, 0, 0, by decide⟩
    · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, 1, 0, 0, by decide⟩
    · apply matrix_eq <;> decide
    · refine ⟨by norm_num [InGammaTheta, matDet], by decide, ?_⟩
      apply matrix_eq <;> decide
