import OMAReductions.R_OeisA37274_home_prime_conjecture_R1

/-!
# OEIS A37274: finite home-prime verification (2 through 48)

Deterministic verified splicing transitions, modular exponentiation, and recursive
Pratt/Lucas prime certificates. The tail n ≥ 49 is not claimed solved.
-/


/- Fast certified modular exponentiation, by repeated squaring. -/


def fastPow (a e m : ℕ) : ℕ :=
  if h : e = 0 then 1 % m
  else
    let r := fastPow a (e / 2) m
    if e % 2 = 0 then r * r % m else a * r * r % m
termination_by e
decreasing_by
  omega



set_option maxRecDepth 8192 in
theorem fastPow_step (a e m : ℕ) (he : e ≠ 0) :
    fastPow a e m =
      (let r := fastPow a (e / 2) m
       if e % 2 = 0 then r * r % m else a * r * r % m) := by
  conv_lhs => rw [fastPow]
  simp only [dif_neg he]

set_option maxRecDepth 8192 in
theorem fastPow_correct (a e m : ℕ) :
    (a : ZMod m) ^ e = (fastPow a e m : ZMod m) := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    by_cases he : e = 0
    · subst e
      simp [fastPow]
    · have hlt : e / 2 < e := Nat.div_lt_self (Nat.pos_of_ne_zero he) (by norm_num)
      have hdiv : e = (e / 2) * 2 + e % 2 := by omega
      let r := fastPow a (e / 2) m
      have hpow : (a : ZMod m) ^ e = (r : ZMod m) ^ 2 * (a : ZMod m) ^ (e % 2) := by
        calc
          _ = (a : ZMod m) ^ ((e / 2) * 2 + e % 2) := by rw [← hdiv]
          _ = ((a : ZMod m) ^ (e / 2)) ^ 2 * (a : ZMod m) ^ (e % 2) := by
            rw [pow_add, pow_mul]
          _ = (r : ZMod m) ^ 2 * (a : ZMod m) ^ (e % 2) := by
            rw [ih (e / 2) hlt]
      by_cases h0 : e % 2 = 0
      · have hf : fastPow a e m = r ^ 2 % m := by
          rw [fastPow_step a e m he]
          simp only [h0, ite_true]
          dsimp [r]
          rw [pow_two]
        calc
          _ = (r : ZMod m) ^ 2 := by simpa [h0] using hpow
          _ = (fastPow a e m : ZMod m) := by
            rw [hf, ZMod.natCast_mod]
            norm_cast
      · have h1 : e % 2 = 1 := by omega
        have hf : fastPow a e m = a * r * r % m := by
          rw [fastPow_step a e m he]
          simp only [h0, ite_false]
          rfl
        calc
          _ = (r : ZMod m) ^ 2 * (a : ZMod m) := by simpa [h1] using hpow
          _ = (fastPow a e m : ZMod m) := by
            rw [hf, ZMod.natCast_mod]
            push_cast
            ring

/- Pratt/Lucas certificate using efficient binary modular exponentiation. -/
set_option maxRecDepth 8192 in
theorem primeOfFastLucas (p a : ℕ) (fs : List ℕ)
    (hprod : fs.prod = p - 1)
    (hpr : ∀ q ∈ fs, q.Prime)
    (ha : (fastPow a (p - 1) p : ZMod p) = 1)
    (hneq : ∀ q ∈ fs, (fastPow a ((p - 1) / q) p : ZMod p) ≠ 1) :
    p.Prime := by
  apply lucas_primality p (a : ZMod p)
  · calc
      _ = (fastPow a (p - 1) p : ZMod p) := fastPow_correct a (p - 1) p
      _ = 1 := ha
  · intro q hq hqd
    have hm : q ∈ fs := by
      have hd : q ∣ fs.prod := by simpa [hprod] using hqd
      obtain ⟨b, hb, hqb⟩ := (hq.prime.dvd_prod_iff).mp hd
      have hbp : b.Prime := hpr b hb
      have hqe : q = b := ((Nat.dvd_prime hbp).mp hqb).resolve_left hq.ne_one
      simpa [hqe] using hb
    intro h
    have hf : (fastPow a ((p - 1) / q) p : ZMod p) = 1 :=
      (fastPow_correct a ((p - 1) / q) p).symm.trans h
    exact hneq q hm hf


/-- The same certificate with its arithmetic side conditions as defaults: each call site
    supplies only the Pratt data, and the defaults are elaborated there with `by norm_num`,
    `by simp` (the `@[simp]` certificates above) and `by decide +kernel`. -/
theorem primeOfFastLucas' (p a : ℕ) (fs : List ℕ)
    (hprod : fs.prod = p - 1 := by norm_num)
    (hpr : ∀ q ∈ fs, q.Prime := by simp)
    (ha : (fastPow a (p - 1) p : ZMod p) = 1 := by decide +kernel)
    (hneq : ∀ q ∈ fs, (fastPow a ((p - 1) / q) p : ZMod p) ≠ 1 := by decide +kernel) :
    p.Prime :=
  primeOfFastLucas p a fs hprod hpr ha hneq

/- Independently generated Pratt/Lucas certificates. Each modular exponent is checked in Lean kernel via fastPow. -/


set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_2 : Nat.Prime 2 := by norm_num

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_3 : Nat.Prime 3 := primeOfFastLucas' 3 2 [2]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_5 : Nat.Prime 5 := primeOfFastLucas' 5 2 [2, 2]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_7 : Nat.Prime 7 := primeOfFastLucas' 7 3 [2, 3]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_11 : Nat.Prime 11 := primeOfFastLucas' 11 2 [2, 5]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_13 : Nat.Prime 13 := primeOfFastLucas' 13 2 [2, 2, 3]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_17 : Nat.Prime 17 := primeOfFastLucas' 17 3 [2, 2, 2, 2]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_19 : Nat.Prime 19 := primeOfFastLucas' 19 2 [2, 3, 3]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_23 : Nat.Prime 23 := primeOfFastLucas' 23 5 [2, 11]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_29 : Nat.Prime 29 := primeOfFastLucas' 29 2 [2, 2, 7]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_31 : Nat.Prime 31 := primeOfFastLucas' 31 3 [2, 3, 5]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_37 : Nat.Prime 37 := primeOfFastLucas' 37 2 [2, 2, 3, 3]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_41 : Nat.Prime 41 := primeOfFastLucas' 41 6 [2, 2, 2, 5]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_43 : Nat.Prime 43 := primeOfFastLucas' 43 3 [2, 3, 7]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_47 : Nat.Prime 47 := primeOfFastLucas' 47 5 [2, 23]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_53 : Nat.Prime 53 := primeOfFastLucas' 53 2 [2, 2, 13]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_59 : Nat.Prime 59 := primeOfFastLucas' 59 2 [2, 29]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_61 : Nat.Prime 61 := primeOfFastLucas' 61 2 [2, 2, 3, 5]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_67 : Nat.Prime 67 := primeOfFastLucas' 67 2 [2, 3, 11]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_71 : Nat.Prime 71 := primeOfFastLucas' 71 7 [2, 5, 7]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_73 : Nat.Prime 73 := primeOfFastLucas' 73 5 [2, 2, 2, 3, 3]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_79 : Nat.Prime 79 := primeOfFastLucas' 79 3 [2, 3, 13]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_83 : Nat.Prime 83 := primeOfFastLucas' 83 2 [2, 41]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_89 : Nat.Prime 89 := primeOfFastLucas' 89 3 [2, 2, 2, 11]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_97 : Nat.Prime 97 := primeOfFastLucas' 97 5 [2, 2, 2, 2, 2, 3]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_101 : Nat.Prime 101 := primeOfFastLucas' 101 2 [2, 2, 5, 5]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_103 : Nat.Prime 103 := primeOfFastLucas' 103 5 [2, 3, 17]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_107 : Nat.Prime 107 := primeOfFastLucas' 107 2 [2, 53]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_109 : Nat.Prime 109 := primeOfFastLucas' 109 6 [2, 2, 3, 3, 3]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_113 : Nat.Prime 113 := primeOfFastLucas' 113 3 [2, 2, 2, 2, 7]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_127 : Nat.Prime 127 := primeOfFastLucas' 127 3 [2, 3, 3, 7]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_131 : Nat.Prime 131 := primeOfFastLucas' 131 2 [2, 5, 13]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_137 : Nat.Prime 137 := primeOfFastLucas' 137 3 [2, 2, 2, 17]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_139 : Nat.Prime 139 := primeOfFastLucas' 139 2 [2, 3, 23]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_149 : Nat.Prime 149 := primeOfFastLucas' 149 2 [2, 2, 37]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_151 : Nat.Prime 151 := primeOfFastLucas' 151 6 [2, 3, 5, 5]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_157 : Nat.Prime 157 := primeOfFastLucas' 157 5 [2, 2, 3, 13]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_163 : Nat.Prime 163 := primeOfFastLucas' 163 2 [2, 3, 3, 3, 3]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_167 : Nat.Prime 167 := primeOfFastLucas' 167 5 [2, 83]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_173 : Nat.Prime 173 := primeOfFastLucas' 173 2 [2, 2, 43]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_179 : Nat.Prime 179 := primeOfFastLucas' 179 2 [2, 89]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_181 : Nat.Prime 181 := primeOfFastLucas' 181 2 [2, 2, 3, 3, 5]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_193 : Nat.Prime 193 := primeOfFastLucas' 193 5 [2, 2, 2, 2, 2, 2, 3]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_199 : Nat.Prime 199 := primeOfFastLucas' 199 3 [2, 3, 3, 11]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_211 : Nat.Prime 211 := primeOfFastLucas' 211 2 [2, 3, 5, 7]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_223 : Nat.Prime 223 := primeOfFastLucas' 223 3 [2, 3, 37]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_227 : Nat.Prime 227 := primeOfFastLucas' 227 2 [2, 113]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_229 : Nat.Prime 229 := primeOfFastLucas' 229 6 [2, 2, 3, 19]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_233 : Nat.Prime 233 := primeOfFastLucas' 233 3 [2, 2, 2, 29]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_239 : Nat.Prime 239 := primeOfFastLucas' 239 7 [2, 7, 17]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_251 : Nat.Prime 251 := primeOfFastLucas' 251 6 [2, 5, 5, 5]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_271 : Nat.Prime 271 := primeOfFastLucas' 271 6 [2, 3, 3, 3, 5]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_277 : Nat.Prime 277 := primeOfFastLucas' 277 5 [2, 2, 3, 23]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_293 : Nat.Prime 293 := primeOfFastLucas' 293 2 [2, 2, 73]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_307 : Nat.Prime 307 := primeOfFastLucas' 307 5 [2, 3, 3, 17]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_311 : Nat.Prime 311 := primeOfFastLucas' 311 17 [2, 5, 31]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_313 : Nat.Prime 313 := primeOfFastLucas' 313 10 [2, 2, 2, 3, 13]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_317 : Nat.Prime 317 := primeOfFastLucas' 317 2 [2, 2, 79]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_331 : Nat.Prime 331 := primeOfFastLucas' 331 3 [2, 3, 5, 11]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_347 : Nat.Prime 347 := primeOfFastLucas' 347 2 [2, 173]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_359 : Nat.Prime 359 := primeOfFastLucas' 359 7 [2, 179]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_367 : Nat.Prime 367 := primeOfFastLucas' 367 6 [2, 3, 61]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_373 : Nat.Prime 373 := primeOfFastLucas' 373 2 [2, 2, 3, 31]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_379 : Nat.Prime 379 := primeOfFastLucas' 379 2 [2, 3, 3, 3, 7]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_401 : Nat.Prime 401 := primeOfFastLucas' 401 3 [2, 2, 2, 2, 5, 5]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_419 : Nat.Prime 419 := primeOfFastLucas' 419 2 [2, 11, 19]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_433 : Nat.Prime 433 := primeOfFastLucas' 433 5 [2, 2, 2, 2, 3, 3, 3]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_443 : Nat.Prime 443 := primeOfFastLucas' 443 2 [2, 13, 17]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_449 : Nat.Prime 449 := primeOfFastLucas' 449 3 [2, 2, 2, 2, 2, 2, 7]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_467 : Nat.Prime 467 := primeOfFastLucas' 467 2 [2, 233]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_487 : Nat.Prime 487 := primeOfFastLucas' 487 3 [2, 3, 3, 3, 3, 3]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_491 : Nat.Prime 491 := primeOfFastLucas' 491 2 [2, 5, 7, 7]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_503 : Nat.Prime 503 := primeOfFastLucas' 503 5 [2, 251]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_509 : Nat.Prime 509 := primeOfFastLucas' 509 2 [2, 2, 127]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_523 : Nat.Prime 523 := primeOfFastLucas' 523 2 [2, 3, 3, 29]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_541 : Nat.Prime 541 := primeOfFastLucas' 541 2 [2, 2, 3, 3, 3, 5]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_547 : Nat.Prime 547 := primeOfFastLucas' 547 2 [2, 3, 7, 13]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_577 : Nat.Prime 577 := primeOfFastLucas' 577 5 [2, 2, 2, 2, 2, 2, 3, 3]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_593 : Nat.Prime 593 := primeOfFastLucas' 593 3 [2, 2, 2, 2, 37]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_607 : Nat.Prime 607 := primeOfFastLucas' 607 3 [2, 3, 101]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_613 : Nat.Prime 613 := primeOfFastLucas' 613 2 [2, 2, 3, 3, 17]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_647 : Nat.Prime 647 := primeOfFastLucas' 647 5 [2, 17, 19]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_653 : Nat.Prime 653 := primeOfFastLucas' 653 2 [2, 2, 163]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_709 : Nat.Prime 709 := primeOfFastLucas' 709 2 [2, 2, 3, 59]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_719 : Nat.Prime 719 := primeOfFastLucas' 719 11 [2, 359]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_727 : Nat.Prime 727 := primeOfFastLucas' 727 5 [2, 3, 11, 11]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_773 : Nat.Prime 773 := primeOfFastLucas' 773 2 [2, 2, 193]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_809 : Nat.Prime 809 := primeOfFastLucas' 809 3 [2, 2, 2, 101]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_827 : Nat.Prime 827 := primeOfFastLucas' 827 2 [2, 7, 59]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_859 : Nat.Prime 859 := primeOfFastLucas' 859 2 [2, 3, 11, 13]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_877 : Nat.Prime 877 := primeOfFastLucas' 877 2 [2, 2, 3, 73]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_911 : Nat.Prime 911 := primeOfFastLucas' 911 17 [2, 5, 7, 13]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_929 : Nat.Prime 929 := primeOfFastLucas' 929 3 [2, 2, 2, 2, 2, 29]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_941 : Nat.Prime 941 := primeOfFastLucas' 941 2 [2, 2, 5, 47]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_967 : Nat.Prime 967 := primeOfFastLucas' 967 5 [2, 3, 7, 23]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_983 : Nat.Prime 983 := primeOfFastLucas' 983 5 [2, 491]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_991 : Nat.Prime 991 := primeOfFastLucas' 991 6 [2, 3, 3, 5, 11]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_1009 : Nat.Prime 1009 := primeOfFastLucas' 1009 11 [2, 2, 2, 2, 3, 3, 7]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_1013 : Nat.Prime 1013 := primeOfFastLucas' 1013 3 [2, 2, 11, 23]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_1019 : Nat.Prime 1019 := primeOfFastLucas' 1019 2 [2, 509]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_1031 : Nat.Prime 1031 := primeOfFastLucas' 1031 14 [2, 5, 103]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_1039 : Nat.Prime 1039 := primeOfFastLucas' 1039 3 [2, 3, 173]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_1049 : Nat.Prime 1049 := primeOfFastLucas' 1049 3 [2, 2, 2, 131]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_1061 : Nat.Prime 1061 := primeOfFastLucas' 1061 2 [2, 2, 5, 53]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_1087 : Nat.Prime 1087 := primeOfFastLucas' 1087 3 [2, 3, 181]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_1129 : Nat.Prime 1129 := primeOfFastLucas' 1129 11 [2, 2, 2, 3, 47]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_1153 : Nat.Prime 1153 := primeOfFastLucas' 1153 5 [2, 2, 2, 2, 2, 2, 2, 3, 3]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_1171 : Nat.Prime 1171 := primeOfFastLucas' 1171 2 [2, 3, 3, 5, 13]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_1279 : Nat.Prime 1279 := primeOfFastLucas' 1279 3 [2, 3, 3, 71]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_1409 : Nat.Prime 1409 := primeOfFastLucas' 1409 3 [2, 2, 2, 2, 2, 2, 2, 11]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_1429 : Nat.Prime 1429 := primeOfFastLucas' 1429 6 [2, 2, 3, 7, 17]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_1439 : Nat.Prime 1439 := primeOfFastLucas' 1439 7 [2, 719]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_1453 : Nat.Prime 1453 := primeOfFastLucas' 1453 2 [2, 2, 3, 11, 11]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_1481 : Nat.Prime 1481 := primeOfFastLucas' 1481 3 [2, 2, 2, 5, 37]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_1553 : Nat.Prime 1553 := primeOfFastLucas' 1553 3 [2, 2, 2, 2, 97]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_1621 : Nat.Prime 1621 := primeOfFastLucas' 1621 2 [2, 2, 3, 3, 3, 3, 5]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_1709 : Nat.Prime 1709 := primeOfFastLucas' 1709 3 [2, 2, 7, 61]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_1783 : Nat.Prime 1783 := primeOfFastLucas' 1783 10 [2, 3, 3, 3, 3, 11]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_1931 : Nat.Prime 1931 := primeOfFastLucas' 1931 2 [2, 5, 193]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_1949 : Nat.Prime 1949 := primeOfFastLucas' 1949 2 [2, 2, 487]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_2063 : Nat.Prime 2063 := primeOfFastLucas' 2063 5 [2, 1031]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_2081 : Nat.Prime 2081 := primeOfFastLucas' 2081 3 [2, 2, 2, 2, 2, 5, 13]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_2141 : Nat.Prime 2141 := primeOfFastLucas' 2141 2 [2, 2, 5, 107]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_2161 : Nat.Prime 2161 := primeOfFastLucas' 2161 23 [2, 2, 2, 2, 3, 3, 3, 5]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_2281 : Nat.Prime 2281 := primeOfFastLucas' 2281 7 [2, 2, 2, 3, 5, 19]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_2339 : Nat.Prime 2339 := primeOfFastLucas' 2339 2 [2, 7, 167]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_2341 : Nat.Prime 2341 := primeOfFastLucas' 2341 7 [2, 2, 3, 3, 5, 13]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_2399 : Nat.Prime 2399 := primeOfFastLucas' 2399 11 [2, 11, 109]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_2729 : Nat.Prime 2729 := primeOfFastLucas' 2729 3 [2, 2, 2, 11, 31]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_3019 : Nat.Prime 3019 := primeOfFastLucas' 3019 2 [2, 3, 503]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_3251 : Nat.Prime 3251 := primeOfFastLucas' 3251 6 [2, 5, 5, 5, 13]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_3391 : Nat.Prime 3391 := primeOfFastLucas' 3391 3 [2, 3, 5, 113]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_3463 : Nat.Prime 3463 := primeOfFastLucas' 3463 3 [2, 3, 577]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_3517 : Nat.Prime 3517 := primeOfFastLucas' 3517 2 [2, 2, 3, 293]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_3539 : Nat.Prime 3539 := primeOfFastLucas' 3539 2 [2, 29, 61]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_3709 : Nat.Prime 3709 := primeOfFastLucas' 3709 2 [2, 2, 3, 3, 103]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_3863 : Nat.Prime 3863 := primeOfFastLucas' 3863 5 [2, 1931]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_4019 : Nat.Prime 4019 := primeOfFastLucas' 4019 2 [2, 7, 7, 41]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_4283 : Nat.Prime 4283 := primeOfFastLucas' 4283 2 [2, 2141]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_4327 : Nat.Prime 4327 := primeOfFastLucas' 4327 3 [2, 3, 7, 103]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_4583 : Nat.Prime 4583 := primeOfFastLucas' 4583 5 [2, 29, 79]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_4651 : Nat.Prime 4651 := primeOfFastLucas' 4651 3 [2, 3, 5, 5, 31]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_4679 : Nat.Prime 4679 := primeOfFastLucas' 4679 11 [2, 2339]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_5107 : Nat.Prime 5107 := primeOfFastLucas' 5107 2 [2, 3, 23, 37]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_5669 : Nat.Prime 5669 := primeOfFastLucas' 5669 3 [2, 2, 13, 109]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_5717 : Nat.Prime 5717 := primeOfFastLucas' 5717 2 [2, 2, 1429]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_5813 : Nat.Prime 5813 := primeOfFastLucas' 5813 2 [2, 2, 1453]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_5839 : Nat.Prime 5839 := primeOfFastLucas' 5839 6 [2, 3, 7, 139]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_5953 : Nat.Prime 5953 := primeOfFastLucas' 5953 7 [2, 2, 2, 2, 2, 2, 3, 31]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_6079 : Nat.Prime 6079 := primeOfFastLucas' 6079 17 [2, 3, 1013]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_6373 : Nat.Prime 6373 := primeOfFastLucas' 6373 2 [2, 2, 3, 3, 3, 59]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_6397 : Nat.Prime 6397 := primeOfFastLucas' 6397 2 [2, 2, 3, 13, 41]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_7039 : Nat.Prime 7039 := primeOfFastLucas' 7039 3 [2, 3, 3, 17, 23]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_8179 : Nat.Prime 8179 := primeOfFastLucas' 8179 2 [2, 3, 29, 47]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_8443 : Nat.Prime 8443 := primeOfFastLucas' 8443 2 [2, 3, 3, 7, 67]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_8761 : Nat.Prime 8761 := primeOfFastLucas' 8761 23 [2, 2, 2, 3, 5, 73]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_9421 : Nat.Prime 9421 := primeOfFastLucas' 9421 2 [2, 2, 3, 5, 157]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_10781 : Nat.Prime 10781 := primeOfFastLucas' 10781 10 [2, 2, 5, 7, 7, 11]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_11579 : Nat.Prime 11579 := primeOfFastLucas' 11579 2 [2, 7, 827]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_12739 : Nat.Prime 12739 := primeOfFastLucas' 12739 2 [2, 3, 11, 193]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_12743 : Nat.Prime 12743 := primeOfFastLucas' 12743 5 [2, 23, 277]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_12791 : Nat.Prime 12791 := primeOfFastLucas' 12791 7 [2, 5, 1279]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_13367 : Nat.Prime 13367 := primeOfFastLucas' 13367 5 [2, 41, 163]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_14251 : Nat.Prime 14251 := primeOfFastLucas' 14251 3 [2, 3, 5, 5, 5, 19]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_16649 : Nat.Prime 16649 := primeOfFastLucas' 16649 3 [2, 2, 2, 2081]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_17497 : Nat.Prime 17497 := primeOfFastLucas' 17497 5 [2, 2, 2, 3, 3, 3, 3, 3, 3, 3]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_17659 : Nat.Prime 17659 := primeOfFastLucas' 17659 3 [2, 3, 3, 3, 3, 109]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_17791 : Nat.Prime 17791 := primeOfFastLucas' 17791 3 [2, 3, 5, 593]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_17921 : Nat.Prime 17921 := primeOfFastLucas' 17921 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 7]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_20981 : Nat.Prime 20981 := primeOfFastLucas' 20981 2 [2, 2, 5, 1049]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_22073 : Nat.Prime 22073 := primeOfFastLucas' 22073 3 [2, 2, 2, 31, 89]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_23159 : Nat.Prime 23159 := primeOfFastLucas' 23159 11 [2, 11579]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_25583 : Nat.Prime 25583 := primeOfFastLucas' 25583 5 [2, 12791]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_25889 : Nat.Prime 25889 := primeOfFastLucas' 25889 3 [2, 2, 2, 2, 2, 809]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_25903 : Nat.Prime 25903 := primeOfFastLucas' 25903 5 [2, 3, 3, 1439]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_31397 : Nat.Prime 31397 := primeOfFastLucas' 31397 2 [2, 2, 47, 167]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_33073 : Nat.Prime 33073 := primeOfFastLucas' 33073 5 [2, 2, 2, 2, 3, 13, 53]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_33773 : Nat.Prime 33773 := primeOfFastLucas' 33773 2 [2, 2, 8443]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_38069 : Nat.Prime 38069 := primeOfFastLucas' 38069 2 [2, 2, 31, 307]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_46591 : Nat.Prime 46591 := primeOfFastLucas' 46591 6 [2, 3, 5, 1553]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_49123 : Nat.Prime 49123 := primeOfFastLucas' 49123 2 [2, 3, 3, 2729]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_53639 : Nat.Prime 53639 := primeOfFastLucas' 53639 11 [2, 13, 2063]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_68449 : Nat.Prime 68449 := primeOfFastLucas' 68449 7 [2, 2, 2, 2, 2, 3, 23, 31]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_71129 : Nat.Prime 71129 := primeOfFastLucas' 71129 3 [2, 2, 2, 17, 523]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_79367 : Nat.Prime 79367 := primeOfFastLucas' 79367 5 [2, 7, 5669]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_93059 : Nat.Prime 93059 := primeOfFastLucas' 93059 2 [2, 7, 17, 17, 23]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_106019 : Nat.Prime 106019 := primeOfFastLucas' 106019 2 [2, 11, 61, 79]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_118189 : Nat.Prime 118189 := primeOfFastLucas' 118189 13 [2, 2, 3, 3, 7, 7, 67]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_130517 : Nat.Prime 130517 := primeOfFastLucas' 130517 2 [2, 2, 67, 487]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_147517 : Nat.Prime 147517 := primeOfFastLucas' 147517 2 [2, 2, 3, 19, 647]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_173741 : Nat.Prime 173741 := primeOfFastLucas' 173741 3 [2, 2, 5, 7, 17, 73]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_192743 : Nat.Prime 192743 := primeOfFastLucas' 192743 5 [2, 11, 8761]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_194867 : Nat.Prime 194867 := primeOfFastLucas' 194867 5 [2, 7, 31, 449]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_241271 : Nat.Prime 241271 := primeOfFastLucas' 241271 7 [2, 5, 23, 1049]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_273797 : Nat.Prime 273797 := primeOfFastLucas' 273797 2 [2, 2, 68449]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_302567 : Nat.Prime 302567 := primeOfFastLucas' 302567 5 [2, 11, 17, 809]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_331319 : Nat.Prime 331319 := primeOfFastLucas' 331319 7 [2, 13, 12743]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_388499 : Nat.Prime 388499 := primeOfFastLucas' 388499 2 [2, 11, 17659]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_449699 : Nat.Prime 449699 := primeOfFastLucas' 449699 2 [2, 37, 59, 103]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_458663 : Nat.Prime 458663 := primeOfFastLucas' 458663 5 [2, 53, 4327]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_502807 : Nat.Prime 502807 := primeOfFastLucas' 502807 3 [2, 3, 47, 1783]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_761381 : Nat.Prime 761381 := primeOfFastLucas' 761381 2 [2, 2, 5, 38069]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_810553 : Nat.Prime 810553 := primeOfFastLucas' 810553 10 [2, 2, 2, 3, 33773]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_862481 : Nat.Prime 862481 := primeOfFastLucas' 862481 3 [2, 2, 2, 2, 5, 10781]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_917327 : Nat.Prime 917327 := primeOfFastLucas' 917327 5 [2, 458663]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_938953 : Nat.Prime 938953 := primeOfFastLucas' 938953 10 [2, 2, 2, 3, 3, 3, 3, 3, 3, 7, 23]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_1331921 : Nat.Prime 1331921 := primeOfFastLucas' 1331921 3 [2, 2, 2, 2, 5, 16649]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_1755527 : Nat.Prime 1755527 := primeOfFastLucas' 1755527 5 [2, 151, 5813]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_1815403 : Nat.Prime 1815403 := primeOfFastLucas' 1815403 5 [2, 3, 302567]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_2062381 : Nat.Prime 2062381 := primeOfFastLucas' 2062381 2 [2, 2, 3, 5, 37, 929]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_2484863 : Nat.Prime 2484863 := primeOfFastLucas' 2484863 5 [2, 1061, 1171]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_2675557 : Nat.Prime 2675557 := primeOfFastLucas' 2675557 2 [2, 2, 3, 3, 13, 5717]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_2992711 : Nat.Prime 2992711 := primeOfFastLucas' 2992711 3 [2, 3, 5, 7, 14251]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_3147049 : Nat.Prime 3147049 := primeOfFastLucas' 3147049 19 [2, 2, 2, 3, 3, 109, 401]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_3175009 : Nat.Prime 3175009 := primeOfFastLucas' 3175009 7 [2, 2, 2, 2, 2, 3, 33073]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_3411949 : Nat.Prime 3411949 := primeOfFastLucas' 3411949 2 [2, 2, 3, 331, 859]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_4226527 : Nat.Prime 4226527 := primeOfFastLucas' 4226527 5 [2, 3, 3, 3, 23, 41, 83]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_4786213 : Nat.Prime 4786213 := primeOfFastLucas' 4786213 2 [2, 2, 3, 67, 5953]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_5088913 : Nat.Prime 5088913 := primeOfFastLucas' 5088913 13 [2, 2, 2, 2, 3, 106019]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_5782291 : Nat.Prime 5782291 := primeOfFastLucas' 5782291 2 [2, 3, 5, 192743]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_6372139 : Nat.Prime 6372139 := primeOfFastLucas' 6372139 2 [2, 3, 41, 25903]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_11123771 : Nat.Prime 11123771 := primeOfFastLucas' 11123771 2 [2, 5, 7, 367, 433]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_14909179 : Nat.Prime 14909179 := primeOfFastLucas' 14909179 2 [2, 3, 2484863]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_15748121 : Nat.Prime 15748121 := primeOfFastLucas' 15748121 3 [2, 2, 2, 5, 17, 23159]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_28949093 : Nat.Prime 28949093 := primeOfFastLucas' 28949093 2 [2, 2, 67, 109, 991]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_31219729 : Nat.Prime 31219729 := primeOfFastLucas' 31219729 11 [2, 2, 2, 2, 3, 31, 20981]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_31636373 : Nat.Prime 31636373 := primeOfFastLucas' 31636373 2 [2, 2, 967, 8179]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_36802267 : Nat.Prime 36802267 := primeOfFastLucas' 36802267 5 [2, 3, 1009, 6079]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_92745739 : Nat.Prime 92745739 := primeOfFastLucas' 92745739 2 [2, 3, 3, 31, 71, 2341]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_496501723 : Nat.Prime 496501723 := primeOfFastLucas' 496501723 2 [2, 3, 3, 71, 388499]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_745292533 : Nat.Prime 745292533 := primeOfFastLucas' 745292533 5 [2, 2, 3, 2399, 25889]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_835996339 : Nat.Prime 835996339 := primeOfFastLucas' 835996339 3 [2, 3, 3, 61, 761381]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_1034726207 : Nat.Prime 1034726207 := primeOfFastLucas' 1034726207 5 [2, 19, 29, 938953]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_1130063089 : Nat.Prime 1130063089 := primeOfFastLucas' 1130063089 17 [2, 2, 2, 2, 3, 7, 7, 11, 31, 1409]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_2084656339 : Nat.Prime 2084656339 := primeOfFastLucas' 2084656339 3 [2, 3, 3, 3, 3, 503, 25583]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_2567746039 : Nat.Prime 2567746039 := primeOfFastLucas' 2567746039 12 [2, 3, 11, 13, 2992711]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_3610337981 : Nat.Prime 3610337981 := primeOfFastLucas' 3610337981 2 [2, 2, 5, 1039, 173741]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_8000145211 : Nat.Prime 8000145211 := primeOfFastLucas' 8000145211 7 [2, 3, 5, 593, 449699]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_22815088913 : Nat.Prime 22815088913 := primeOfFastLucas' 22815088913 5 [2, 2, 2, 2, 7, 11, 199, 93059]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_43011938251 : Nat.Prime 43011938251 := primeOfFastLucas' 43011938251 2 [2, 3, 3, 3, 5, 5, 5, 6372139]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_162420596027 : Nat.Prime 162420596027 := primeOfFastLucas' 162420596027 2 [2, 13, 419, 14909179]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_472551614939 : Nat.Prime 472551614939 := primeOfFastLucas' 472551614939 2 [2, 13, 13, 1621, 862481]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_655857429041 : Nat.Prime 655857429041 := primeOfFastLucas' 655857429041 3 [2, 2, 2, 2, 5, 11, 745292533]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_1562918674957 : Nat.Prime 1562918674957 := primeOfFastLucas' 1562918674957 2 [2, 2, 3, 3539, 36802267]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_1832651281459 : Nat.Prime 1832651281459 := primeOfFastLucas' 1832651281459 2 [2, 3, 3, 3517, 28949093]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_2952795526741 : Nat.Prime 2952795526741 := primeOfFastLucas' 2952795526741 2 [2, 2, 3, 3, 5, 137, 157, 163, 4679]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_3314192745739 : Nat.Prime 3314192745739 := primeOfFastLucas' 3314192745739 3 [2, 3, 7, 313, 1709, 147517]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_8496358995643 : Nat.Prime 8496358995643 := primeOfFastLucas' 8496358995643 2 [2, 3, 7, 23, 2081, 4226527]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_54898161457127 : Nat.Prime 54898161457127 := primeOfFastLucas' 54898161457127 5 [2, 13, 13, 162420596027]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_1051653891994613 : Nat.Prime 1051653891994613 := primeOfFastLucas' 1051653891994613 2 [2, 2, 89, 9421, 17497, 17921]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_1591356884791277 : Nat.Prime 1591356884791277 := primeOfFastLucas' 1591356884791277 2 [2, 2, 223, 223, 8000145211]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_2688237874641409 : Nat.Prime 2688237874641409 := primeOfFastLucas' 2688237874641409 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 101, 983, 3019, 5839]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_8308475676071413 : Nat.Prime 8308475676071413 := primeOfFastLucas' 8308475676071413 5 [2, 2, 3, 443, 1562918674957]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_11251223678242069 : Nat.Prime 11251223678242069 := primeOfFastLucas' 11251223678242069 2 [2, 2, 3, 103, 773, 3709, 3175009]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_3318308475676071413 : Nat.Prime 3318308475676071413 := primeOfFastLucas' 3318308475676071413 2 [2, 2, 1755527, 472551614939]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_3331113965338635107 : Nat.Prime 3331113965338635107 := primeOfFastLucas' 3331113965338635107 2 [2, 487, 1331921, 2567746039]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_1540447897839221197819 : Nat.Prime 1540447897839221197819 := primeOfFastLucas' 1540447897839221197819 2 [2, 3, 3, 19, 4283, 1051653891994613]

set_option maxRecDepth 8192 in
@[simp] theorem prime_cert_6161791591356884791277 : Nat.Prime 6161791591356884791277 := primeOfFastLucas' 6161791591356884791277 2 [2, 2, 1540447897839221197819]



/- Verified factorization and splicing lemmas for all starts 2 through 48. -/


open OeisA37274

set_option maxRecDepth 8192 in
private theorem fac_cert (n : ℕ) (f : List ℕ) (hprod : f.prod = n)
    (hprime : ∀ p ∈ f, p.Prime) (hsorted : f.SortedLE) :
    n.primeFactorsList = f := by
  exact (Nat.primeFactorsList_unique hprod hprime).symm.eq_of_sortedLE
    (Nat.primeFactorsList_sorted n) hsorted

set_option maxRecDepth 8192 in
private theorem splice_cert (n r : ℕ) (f : List ℕ) (hprod : f.prod = n)
    (hprime : ∀ p ∈ f, p.Prime) (hsorted : f.SortedLE)
    (hsplice : f.foldl decimalAppend 0 = r) :
    primeFactorSplice n = r := by
  unfold primeFactorSplice
  rw [fac_cert n f hprod hprime hsorted]
  exact hsplice

/-- The same splice certificate with its side conditions as defaults. -/
private theorem splice_cert' (n r : ℕ) (f : List ℕ)
    (hprod : f.prod = n := by norm_num)
    (hprime : ∀ p ∈ f, p.Prime := by simp)
    (hsorted : f.SortedLE := by decide +kernel)
    (hsplice : f.foldl decimalAppend 0 = r := by norm_num [decimalAppend, decimalDigitCount]) :
    primeFactorSplice n = r :=
  splice_cert n r f hprod hprime hsorted hsplice

set_option maxRecDepth 8192 in
private theorem splice_4 : primeFactorSplice 4 = 22 := splice_cert' 4 22 [2, 2]

set_option maxRecDepth 8192 in
private theorem splice_6 : primeFactorSplice 6 = 23 := splice_cert' 6 23 [2, 3]

set_option maxRecDepth 8192 in
private theorem splice_8 : primeFactorSplice 8 = 222 := splice_cert' 8 222 [2, 2, 2]

set_option maxRecDepth 8192 in
private theorem splice_9 : primeFactorSplice 9 = 33 := splice_cert' 9 33 [3, 3]

set_option maxRecDepth 8192 in
private theorem splice_10 : primeFactorSplice 10 = 25 := splice_cert' 10 25 [2, 5]

set_option maxRecDepth 8192 in
private theorem splice_12 : primeFactorSplice 12 = 223 := splice_cert' 12 223 [2, 2, 3]

set_option maxRecDepth 8192 in
private theorem splice_14 : primeFactorSplice 14 = 27 := splice_cert' 14 27 [2, 7]

set_option maxRecDepth 8192 in
private theorem splice_15 : primeFactorSplice 15 = 35 := splice_cert' 15 35 [3, 5]

set_option maxRecDepth 8192 in
private theorem splice_16 : primeFactorSplice 16 = 2222 := splice_cert' 16 2222 [2, 2, 2, 2]

set_option maxRecDepth 8192 in
private theorem splice_18 : primeFactorSplice 18 = 233 := splice_cert' 18 233 [2, 3, 3]

set_option maxRecDepth 8192 in
private theorem splice_20 : primeFactorSplice 20 = 225 := splice_cert' 20 225 [2, 2, 5]

set_option maxRecDepth 8192 in
private theorem splice_21 : primeFactorSplice 21 = 37 := splice_cert' 21 37 [3, 7]

set_option maxRecDepth 8192 in
private theorem splice_22 : primeFactorSplice 22 = 211 := splice_cert' 22 211 [2, 11]

set_option maxRecDepth 8192 in
private theorem splice_24 : primeFactorSplice 24 = 2223 := splice_cert' 24 2223 [2, 2, 2, 3]

set_option maxRecDepth 8192 in
private theorem splice_25 : primeFactorSplice 25 = 55 := splice_cert' 25 55 [5, 5]

set_option maxRecDepth 8192 in
private theorem splice_26 : primeFactorSplice 26 = 213 := splice_cert' 26 213 [2, 13]

set_option maxRecDepth 8192 in
private theorem splice_27 : primeFactorSplice 27 = 333 := splice_cert' 27 333 [3, 3, 3]

set_option maxRecDepth 8192 in
private theorem splice_28 : primeFactorSplice 28 = 227 := splice_cert' 28 227 [2, 2, 7]

set_option maxRecDepth 8192 in
private theorem splice_30 : primeFactorSplice 30 = 235 := splice_cert' 30 235 [2, 3, 5]

set_option maxRecDepth 8192 in
private theorem splice_32 : primeFactorSplice 32 = 22222 := splice_cert' 32 22222 [2, 2, 2, 2, 2]

set_option maxRecDepth 8192 in
private theorem splice_33 : primeFactorSplice 33 = 311 := splice_cert' 33 311 [3, 11]

set_option maxRecDepth 8192 in
private theorem splice_34 : primeFactorSplice 34 = 217 := splice_cert' 34 217 [2, 17]

set_option maxRecDepth 8192 in
private theorem splice_35 : primeFactorSplice 35 = 57 := splice_cert' 35 57 [5, 7]

set_option maxRecDepth 8192 in
private theorem splice_36 : primeFactorSplice 36 = 2233 := splice_cert' 36 2233 [2, 2, 3, 3]

set_option maxRecDepth 8192 in
private theorem splice_38 : primeFactorSplice 38 = 219 := splice_cert' 38 219 [2, 19]

set_option maxRecDepth 8192 in
private theorem splice_39 : primeFactorSplice 39 = 313 := splice_cert' 39 313 [3, 13]

set_option maxRecDepth 8192 in
private theorem splice_40 : primeFactorSplice 40 = 2225 := splice_cert' 40 2225 [2, 2, 2, 5]

set_option maxRecDepth 8192 in
private theorem splice_42 : primeFactorSplice 42 = 237 := splice_cert' 42 237 [2, 3, 7]

set_option maxRecDepth 8192 in
private theorem splice_44 : primeFactorSplice 44 = 2211 := splice_cert' 44 2211 [2, 2, 11]

set_option maxRecDepth 8192 in
private theorem splice_45 : primeFactorSplice 45 = 335 := splice_cert' 45 335 [3, 3, 5]

set_option maxRecDepth 8192 in
private theorem splice_46 : primeFactorSplice 46 = 223 := splice_cert' 46 223 [2, 23]

set_option maxRecDepth 8192 in
private theorem splice_48 : primeFactorSplice 48 = 22223 := splice_cert' 48 22223 [2, 2, 2, 2, 3]

set_option maxRecDepth 8192 in
private theorem splice_55 : primeFactorSplice 55 = 511 := splice_cert' 55 511 [5, 11]

set_option maxRecDepth 8192 in
private theorem splice_57 : primeFactorSplice 57 = 319 := splice_cert' 57 319 [3, 19]

set_option maxRecDepth 8192 in
private theorem splice_213 : primeFactorSplice 213 = 371 := splice_cert' 213 371 [3, 71]

set_option maxRecDepth 8192 in
private theorem splice_217 : primeFactorSplice 217 = 731 := splice_cert' 217 731 [7, 31]

set_option maxRecDepth 8192 in
private theorem splice_219 : primeFactorSplice 219 = 373 := splice_cert' 219 373 [3, 73]

set_option maxRecDepth 8192 in
private theorem splice_222 : primeFactorSplice 222 = 2337 := splice_cert' 222 2337 [2, 3, 37]

set_option maxRecDepth 8192 in
private theorem splice_225 : primeFactorSplice 225 = 3355 := splice_cert' 225 3355 [3, 3, 5, 5]

set_option maxRecDepth 8192 in
private theorem splice_235 : primeFactorSplice 235 = 547 := splice_cert' 235 547 [5, 47]

set_option maxRecDepth 8192 in
private theorem splice_237 : primeFactorSplice 237 = 379 := splice_cert' 237 379 [3, 79]

set_option maxRecDepth 8192 in
private theorem splice_319 : primeFactorSplice 319 = 1129 := splice_cert' 319 1129 [11, 29]

set_option maxRecDepth 8192 in
private theorem splice_333 : primeFactorSplice 333 = 3337 := splice_cert' 333 3337 [3, 3, 37]

set_option maxRecDepth 8192 in
private theorem splice_335 : primeFactorSplice 335 = 567 := splice_cert' 335 567 [5, 67]

set_option maxRecDepth 8192 in
private theorem splice_371 : primeFactorSplice 371 = 753 := splice_cert' 371 753 [7, 53]

set_option maxRecDepth 8192 in
private theorem splice_511 : primeFactorSplice 511 = 773 := splice_cert' 511 773 [7, 73]

set_option maxRecDepth 8192 in
private theorem splice_567 : primeFactorSplice 567 = 33337 := splice_cert' 567 33337 [3, 3, 3, 3, 7]

set_option maxRecDepth 8192 in
private theorem splice_731 : primeFactorSplice 731 = 1743 := splice_cert' 731 1743 [17, 43]

set_option maxRecDepth 8192 in
private theorem splice_753 : primeFactorSplice 753 = 3251 := splice_cert' 753 3251 [3, 251]

set_option maxRecDepth 8192 in
private theorem splice_1743 : primeFactorSplice 1743 = 3783 := splice_cert' 1743 3783 [3, 7, 83]

set_option maxRecDepth 8192 in
private theorem splice_2211 : primeFactorSplice 2211 = 31167 := splice_cert' 2211 31167 [3, 11, 67]

set_option maxRecDepth 8192 in
private theorem splice_2222 : primeFactorSplice 2222 = 211101 := splice_cert' 2222 211101 [2, 11, 101]

set_option maxRecDepth 8192 in
private theorem splice_2223 : primeFactorSplice 2223 = 331319 := splice_cert' 2223 331319 [3, 3, 13, 19]

set_option maxRecDepth 8192 in
private theorem splice_2225 : primeFactorSplice 2225 = 5589 := splice_cert' 2225 5589 [5, 5, 89]

set_option maxRecDepth 8192 in
private theorem splice_2233 : primeFactorSplice 2233 = 71129 := splice_cert' 2233 71129 [7, 11, 29]

set_option maxRecDepth 8192 in
private theorem splice_2337 : primeFactorSplice 2337 = 31941 := splice_cert' 2337 31941 [3, 19, 41]

set_option maxRecDepth 8192 in
private theorem splice_3337 : primeFactorSplice 3337 = 4771 := splice_cert' 3337 4771 [47, 71]

set_option maxRecDepth 8192 in
private theorem splice_3355 : primeFactorSplice 3355 = 51161 := splice_cert' 3355 51161 [5, 11, 61]

set_option maxRecDepth 8192 in
private theorem splice_3783 : primeFactorSplice 3783 = 31397 := splice_cert' 3783 31397 [3, 13, 97]

set_option maxRecDepth 8192 in
private theorem splice_4771 : primeFactorSplice 4771 = 13367 := splice_cert' 4771 13367 [13, 367]

set_option maxRecDepth 8192 in
private theorem splice_5589 : primeFactorSplice 5589 = 3333323 := splice_cert' 5589 3333323 [3, 3, 3, 3, 3, 23]

set_option maxRecDepth 8192 in
private theorem splice_22222 : primeFactorSplice 22222 = 241271 := splice_cert' 22222 241271 [2, 41, 271]

set_option maxRecDepth 8192 in
private theorem splice_22223 : primeFactorSplice 22223 = 71313 := splice_cert' 22223 71313 [71, 313]

set_option maxRecDepth 8192 in
private theorem splice_31167 : primeFactorSplice 31167 = 333463 := splice_cert' 31167 333463 [3, 3, 3463]

set_option maxRecDepth 8192 in
private theorem splice_31941 : primeFactorSplice 31941 = 33371313 := splice_cert' 31941 33371313 [3, 3, 3, 7, 13, 13]

set_option maxRecDepth 8192 in
private theorem splice_33337 : primeFactorSplice 33337 = 173753 := splice_cert' 33337 173753 [17, 37, 53]

set_option maxRecDepth 8192 in
private theorem splice_51161 : primeFactorSplice 51161 = 114651 := splice_cert' 51161 114651 [11, 4651]

set_option maxRecDepth 8192 in
private theorem splice_71313 : primeFactorSplice 71313 = 3112161 := splice_cert' 71313 3112161 [3, 11, 2161]

set_option maxRecDepth 8192 in
private theorem splice_114651 : primeFactorSplice 114651 = 3312739 := splice_cert' 114651 3312739 [3, 3, 12739]

set_option maxRecDepth 8192 in
private theorem splice_173753 : primeFactorSplice 173753 = 239727 := splice_cert' 173753 239727 [239, 727]

set_option maxRecDepth 8192 in
private theorem splice_211101 : primeFactorSplice 211101 = 3116397 := splice_cert' 211101 3116397 [3, 11, 6397]

set_option maxRecDepth 8192 in
private theorem splice_239727 : primeFactorSplice 239727 = 3411949 := splice_cert' 239727 3411949 [3, 41, 1949]

set_option maxRecDepth 8192 in
private theorem splice_333463 : primeFactorSplice 333463 = 13113227 := splice_cert' 333463 13113227 [13, 113, 227]

set_option maxRecDepth 8192 in
private theorem splice_3112161 : primeFactorSplice 3112161 = 313199401 := splice_cert' 3112161 313199401 [3, 13, 199, 401]

set_option maxRecDepth 8192 in
private theorem splice_3116397 : primeFactorSplice 3116397 = 31636373 := splice_cert' 3116397 31636373 [3, 163, 6373]

set_option maxRecDepth 8192 in
private theorem splice_3312739 : primeFactorSplice 3312739 = 17194867 := splice_cert' 3312739 17194867 [17, 194867]

set_option maxRecDepth 8192 in
private theorem splice_3333323 : primeFactorSplice 3333323 = 77591153 := splice_cert' 3333323 77591153 [7, 7, 59, 1153]

set_option maxRecDepth 8192 in
private theorem splice_13113227 : primeFactorSplice 13113227 = 173229331 := splice_cert' 13113227 173229331 [173, 229, 331]

set_option maxRecDepth 8192 in
private theorem splice_17194867 : primeFactorSplice 17194867 = 194122073 := splice_cert' 17194867 194122073 [19, 41, 22073]

set_option maxRecDepth 8192 in
private theorem splice_33371313 : primeFactorSplice 33371313 = 311123771 := splice_cert' 33371313 311123771 [3, 11123771]

set_option maxRecDepth 8192 in
private theorem splice_77591153 : primeFactorSplice 77591153 = 292675557 := splice_cert' 77591153 292675557 [29, 2675557]

set_option maxRecDepth 8192 in
private theorem splice_173229331 : primeFactorSplice 173229331 = 1115748121 := splice_cert' 173229331 1115748121 [11, 15748121]

set_option maxRecDepth 8192 in
private theorem splice_194122073 : primeFactorSplice 194122073 = 709273797 := splice_cert' 194122073 709273797 [709, 273797]

set_option maxRecDepth 8192 in
private theorem splice_292675557 : primeFactorSplice 292675557 = 3313147049 := splice_cert' 292675557 3313147049 [3, 31, 3147049]

set_option maxRecDepth 8192 in
private theorem splice_311123771 : primeFactorSplice 311123771 = 7149317941 := splice_cert' 311123771 7149317941 [7, 149, 317, 941]

set_option maxRecDepth 8192 in
private theorem splice_313199401 : primeFactorSplice 313199401 = 19431093517 := splice_cert' 313199401 19431093517 [19, 43, 109, 3517]

set_option maxRecDepth 8192 in
private theorem splice_709273797 : primeFactorSplice 709273797 = 39713717791 := splice_cert' 709273797 39713717791 [3, 97, 137, 17791]

set_option maxRecDepth 8192 in
private theorem splice_1115748121 : primeFactorSplice 1115748121 = 5412062381 := splice_cert' 1115748121 5412062381 [541, 2062381]

set_option maxRecDepth 8192 in
private theorem splice_3313147049 : primeFactorSplice 3313147049 = 80910194019 := splice_cert' 3313147049 80910194019 [809, 1019, 4019]

set_option maxRecDepth 8192 in
private theorem splice_5412062381 : primeFactorSplice 5412062381 = 11607810553 := splice_cert' 5412062381 11607810553 [11, 607, 810553]

set_option maxRecDepth 8192 in
private theorem splice_7149317941 : primeFactorSplice 7149317941 = 22931219729 := splice_cert' 7149317941 22931219729 [229, 31219729]

set_option maxRecDepth 8192 in
private theorem splice_11607810553 : primeFactorSplice 11607810553 = 22815088913 := splice_cert' 11607810553 22815088913 [2281, 5088913]

set_option maxRecDepth 8192 in
private theorem splice_19431093517 : primeFactorSplice 19431093517 = 11171098771087 := splice_cert' 19431093517 11171098771087 [11, 17, 109, 877, 1087]

set_option maxRecDepth 8192 in
private theorem splice_22931219729 : primeFactorSplice 22931219729 = 112084656339 := splice_cert' 22931219729 112084656339 [11, 2084656339]

set_option maxRecDepth 8192 in
private theorem splice_39713717791 : primeFactorSplice 39713717791 = 113610337981 := splice_cert' 39713717791 113610337981 [11, 3610337981]

set_option maxRecDepth 8192 in
private theorem splice_80910194019 : primeFactorSplice 80910194019 = 353639502807 := splice_cert' 80910194019 353639502807 [3, 53639, 502807]

set_option maxRecDepth 8192 in
private theorem splice_112084656339 : primeFactorSplice 112084656339 = 3347911118189 := splice_cert' 112084656339 3347911118189 [3, 347, 911, 118189]

set_option maxRecDepth 8192 in
private theorem splice_113610337981 : primeFactorSplice 113610337981 = 733914786213 := splice_cert' 113610337981 733914786213 [7, 3391, 4786213]

set_option maxRecDepth 8192 in
private theorem splice_353639502807 : primeFactorSplice 353639502807 = 3314192745739 := splice_cert' 353639502807 3314192745739 [3, 31, 41, 92745739]

set_option maxRecDepth 8192 in
private theorem splice_733914786213 : primeFactorSplice 733914786213 = 3333723311815403 := splice_cert' 733914786213 3333723311815403 [3, 3, 3, 3, 7, 23, 31, 1815403]

set_option maxRecDepth 8192 in
private theorem splice_3347911118189 : primeFactorSplice 3347911118189 = 11613496501723 := splice_cert' 3347911118189 11613496501723 [11, 613, 496501723]

set_option maxRecDepth 8192 in
private theorem splice_11171098771087 : primeFactorSplice 11171098771087 = 231481703946591 := splice_cert' 11171098771087 231481703946591 [23, 1481, 7039, 46591]

set_option maxRecDepth 8192 in
private theorem splice_11613496501723 : primeFactorSplice 11613496501723 = 97130517917327 := splice_cert' 11613496501723 97130517917327 [97, 130517, 917327]

set_option maxRecDepth 8192 in
private theorem splice_97130517917327 : primeFactorSplice 97130517917327 = 531832651281459 := splice_cert' 97130517917327 531832651281459 [53, 1832651281459]

set_option maxRecDepth 8192 in
private theorem splice_231481703946591 : primeFactorSplice 231481703946591 = 33753671034726207 := splice_cert' 231481703946591 33753671034726207 [3, 3, 7, 53, 67, 1034726207]

set_option maxRecDepth 8192 in
private theorem splice_531832651281459 : primeFactorSplice 531832651281459 = 3331113965338635107 := splice_cert' 531832651281459 3331113965338635107 [3, 3, 3, 11, 139, 653, 3863, 5107]

set_option maxRecDepth 8192 in
private theorem splice_3333723311815403 : primeFactorSplice 3333723311815403 = 131723655857429041 := splice_cert' 3333723311815403 131723655857429041 [13, 17, 23, 655857429041]

set_option maxRecDepth 8192 in
private theorem splice_33753671034726207 : primeFactorSplice 33753671034726207 = 311251223678242069 := splice_cert' 33753671034726207 311251223678242069 [3, 11251223678242069]

set_option maxRecDepth 8192 in
private theorem splice_131723655857429041 : primeFactorSplice 131723655857429041 = 772688237874641409 := splice_cert' 131723655857429041 772688237874641409 [7, 7, 2688237874641409]

set_option maxRecDepth 8192 in
private theorem splice_311251223678242069 : primeFactorSplice 311251223678242069 = 2345832952795526741 := splice_cert' 311251223678242069 2345832952795526741 [23, 4583, 2952795526741]

set_option maxRecDepth 8192 in
private theorem splice_772688237874641409 : primeFactorSplice 772688237874641409 = 3318308475676071413 := splice_cert' 772688237874641409 3318308475676071413 [3, 31, 8308475676071413]

set_option maxRecDepth 8192 in
private theorem splice_2345832952795526741 : primeFactorSplice 2345832952795526741 = 35957822911130063089 := splice_cert' 2345832952795526741 35957822911130063089 [359, 5782291, 1130063089]

set_option maxRecDepth 8192 in
private theorem splice_35957822911130063089 : primeFactorSplice 35957822911130063089 = 83599633943011938251 := splice_cert' 35957822911130063089 83599633943011938251 [835996339, 43011938251]

set_option maxRecDepth 8192 in
private theorem splice_83599633943011938251 : primeFactorSplice 83599633943011938251 = 314912354898161457127 := splice_cert' 83599633943011938251 314912354898161457127 [31, 49123, 54898161457127]

set_option maxRecDepth 8192 in
private theorem splice_314912354898161457127 : primeFactorSplice 314912354898161457127 = 467793678496358995643 := splice_cert' 314912354898161457127 467793678496358995643 [467, 79367, 8496358995643]

set_option maxRecDepth 8192 in
private theorem splice_467793678496358995643 : primeFactorSplice 467793678496358995643 = 6161791591356884791277 := splice_cert' 467793678496358995643 6161791591356884791277 [61, 61, 79, 1591356884791277]

set_option maxRecDepth 8192 in
private theorem home_2 : ReachesPrime 2 := by
  exact ⟨0, prime_cert_2⟩

set_option maxRecDepth 8192 in
private theorem home_3 : ReachesPrime 3 := by
  exact ⟨0, prime_cert_3⟩

set_option maxRecDepth 8192 in
private theorem home_4 : ReachesPrime 4 := by
  refine ⟨2, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [splice_4, splice_22]
  exact prime_cert_211

set_option maxRecDepth 8192 in
private theorem home_5 : ReachesPrime 5 := by
  exact ⟨0, prime_cert_5⟩

set_option maxRecDepth 8192 in
private theorem home_6 : ReachesPrime 6 := by
  refine ⟨1, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [splice_6]
  exact prime_cert_23

set_option maxRecDepth 8192 in
private theorem home_7 : ReachesPrime 7 := by
  exact ⟨0, prime_cert_7⟩

set_option maxRecDepth 8192 in
private theorem home_8 : ReachesPrime 8 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [splice_8, splice_222, splice_2337, splice_31941, splice_33371313, splice_311123771, splice_7149317941, splice_22931219729, splice_112084656339, splice_3347911118189, splice_11613496501723, splice_97130517917327, splice_531832651281459]
  exact prime_cert_3331113965338635107

set_option maxRecDepth 8192 in
private theorem home_9 : ReachesPrime 9 := by
  refine ⟨2, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [splice_9, splice_33]
  exact prime_cert_311

set_option maxRecDepth 8192 in
private theorem home_10 : ReachesPrime 10 := by
  refine ⟨4, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [splice_10, splice_25, splice_55, splice_511]
  exact prime_cert_773

set_option maxRecDepth 8192 in
private theorem home_11 : ReachesPrime 11 := by
  exact ⟨0, prime_cert_11⟩

set_option maxRecDepth 8192 in
private theorem home_12 : ReachesPrime 12 := by
  refine ⟨1, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [splice_12]
  exact prime_cert_223

set_option maxRecDepth 8192 in
private theorem home_13 : ReachesPrime 13 := by
  exact ⟨0, prime_cert_13⟩

set_option maxRecDepth 8192 in
private theorem home_14 : ReachesPrime 14 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [splice_14, splice_27, splice_333, splice_3337, splice_4771]
  exact prime_cert_13367

set_option maxRecDepth 8192 in
private theorem home_15 : ReachesPrime 15 := by
  refine ⟨4, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [splice_15, splice_35, splice_57, splice_319]
  exact prime_cert_1129

set_option maxRecDepth 8192 in
private theorem home_16 : ReachesPrime 16 := by
  refine ⟨4, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [splice_16, splice_2222, splice_211101, splice_3116397]
  exact prime_cert_31636373

set_option maxRecDepth 8192 in
private theorem home_17 : ReachesPrime 17 := by
  exact ⟨0, prime_cert_17⟩

set_option maxRecDepth 8192 in
private theorem home_18 : ReachesPrime 18 := by
  refine ⟨1, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [splice_18]
  exact prime_cert_233

set_option maxRecDepth 8192 in
private theorem home_19 : ReachesPrime 19 := by
  exact ⟨0, prime_cert_19⟩

set_option maxRecDepth 8192 in
private theorem home_20 : ReachesPrime 20 := by
  refine ⟨15, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [splice_20, splice_225, splice_3355, splice_51161, splice_114651, splice_3312739, splice_17194867, splice_194122073, splice_709273797, splice_39713717791, splice_113610337981, splice_733914786213, splice_3333723311815403, splice_131723655857429041, splice_772688237874641409]
  exact prime_cert_3318308475676071413

set_option maxRecDepth 8192 in
private theorem home_21 : ReachesPrime 21 := by
  refine ⟨1, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [splice_21]
  exact prime_cert_37

set_option maxRecDepth 8192 in
private theorem home_22 : ReachesPrime 22 := by
  refine ⟨1, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [splice_22]
  exact prime_cert_211

set_option maxRecDepth 8192 in
private theorem home_23 : ReachesPrime 23 := by
  exact ⟨0, prime_cert_23⟩

set_option maxRecDepth 8192 in
private theorem home_24 : ReachesPrime 24 := by
  refine ⟨2, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [splice_24, splice_2223]
  exact prime_cert_331319

set_option maxRecDepth 8192 in
private theorem home_25 : ReachesPrime 25 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [splice_25, splice_55, splice_511]
  exact prime_cert_773

set_option maxRecDepth 8192 in
private theorem home_26 : ReachesPrime 26 := by
  refine ⟨4, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [splice_26, splice_213, splice_371, splice_753]
  exact prime_cert_3251

set_option maxRecDepth 8192 in
private theorem home_27 : ReachesPrime 27 := by
  refine ⟨4, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [splice_27, splice_333, splice_3337, splice_4771]
  exact prime_cert_13367

set_option maxRecDepth 8192 in
private theorem home_28 : ReachesPrime 28 := by
  refine ⟨1, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [splice_28]
  exact prime_cert_227

set_option maxRecDepth 8192 in
private theorem home_29 : ReachesPrime 29 := by
  exact ⟨0, prime_cert_29⟩

set_option maxRecDepth 8192 in
private theorem home_30 : ReachesPrime 30 := by
  refine ⟨2, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [splice_30, splice_235]
  exact prime_cert_547

set_option maxRecDepth 8192 in
private theorem home_31 : ReachesPrime 31 := by
  exact ⟨0, prime_cert_31⟩

set_option maxRecDepth 8192 in
private theorem home_32 : ReachesPrime 32 := by
  refine ⟨2, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [splice_32, splice_22222]
  exact prime_cert_241271

set_option maxRecDepth 8192 in
private theorem home_33 : ReachesPrime 33 := by
  refine ⟨1, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [splice_33]
  exact prime_cert_311

set_option maxRecDepth 8192 in
private theorem home_34 : ReachesPrime 34 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [splice_34, splice_217, splice_731, splice_1743, splice_3783]
  exact prime_cert_31397

set_option maxRecDepth 8192 in
private theorem home_35 : ReachesPrime 35 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [splice_35, splice_57, splice_319]
  exact prime_cert_1129

set_option maxRecDepth 8192 in
private theorem home_36 : ReachesPrime 36 := by
  refine ⟨2, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [splice_36, splice_2233]
  exact prime_cert_71129

set_option maxRecDepth 8192 in
private theorem home_37 : ReachesPrime 37 := by
  exact ⟨0, prime_cert_37⟩

set_option maxRecDepth 8192 in
private theorem home_38 : ReachesPrime 38 := by
  refine ⟨2, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [splice_38, splice_219]
  exact prime_cert_373

set_option maxRecDepth 8192 in
private theorem home_39 : ReachesPrime 39 := by
  refine ⟨1, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [splice_39]
  exact prime_cert_313

set_option maxRecDepth 8192 in
private theorem home_40 : ReachesPrime 40 := by
  refine ⟨9, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [splice_40, splice_2225, splice_5589, splice_3333323, splice_77591153, splice_292675557, splice_3313147049, splice_80910194019, splice_353639502807]
  exact prime_cert_3314192745739

set_option maxRecDepth 8192 in
private theorem home_41 : ReachesPrime 41 := by
  exact ⟨0, prime_cert_41⟩

set_option maxRecDepth 8192 in
private theorem home_42 : ReachesPrime 42 := by
  refine ⟨2, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [splice_42, splice_237]
  exact prime_cert_379

set_option maxRecDepth 8192 in
private theorem home_43 : ReachesPrime 43 := by
  exact ⟨0, prime_cert_43⟩

set_option maxRecDepth 8192 in
private theorem home_44 : ReachesPrime 44 := by
  refine ⟨9, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [splice_44, splice_2211, splice_31167, splice_333463, splice_13113227, splice_173229331, splice_1115748121, splice_5412062381, splice_11607810553]
  exact prime_cert_22815088913

set_option maxRecDepth 8192 in
private theorem home_45 : ReachesPrime 45 := by
  refine ⟨6, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [splice_45, splice_335, splice_567, splice_33337, splice_173753, splice_239727]
  exact prime_cert_3411949

set_option maxRecDepth 8192 in
private theorem home_46 : ReachesPrime 46 := by
  refine ⟨1, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [splice_46]
  exact prime_cert_223

set_option maxRecDepth 8192 in
private theorem home_47 : ReachesPrime 47 := by
  exact ⟨0, prime_cert_47⟩

set_option maxRecDepth 8192 in
private theorem home_48 : ReachesPrime 48 := by
  refine ⟨15, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [splice_48, splice_22223, splice_71313, splice_3112161, splice_313199401, splice_19431093517, splice_11171098771087, splice_231481703946591, splice_33753671034726207, splice_311251223678242069, splice_2345832952795526741, splice_35957822911130063089, splice_83599633943011938251, splice_314912354898161457127, splice_467793678496358995643]
  exact prime_cert_6161791591356884791277

set_option maxRecDepth 8192 in
theorem OMA.solution : OMA.R_OeisA37274_home_prime_conjecture_R1.H1 := by
  intro n hn hbound
  interval_cases n
  · exact home_2
  · exact home_3
  · exact home_4
  · exact home_5
  · exact home_6
  · exact home_7
  · exact home_8
  · exact home_9
  · exact home_10
  · exact home_11
  · exact home_12
  · exact home_13
  · exact home_14
  · exact home_15
  · exact home_16
  · exact home_17
  · exact home_18
  · exact home_19
  · exact home_20
  · exact home_21
  · exact home_22
  · exact home_23
  · exact home_24
  · exact home_25
  · exact home_26
  · exact home_27
  · exact home_28
  · exact home_29
  · exact home_30
  · exact home_31
  · exact home_32
  · exact home_33
  · exact home_34
  · exact home_35
  · exact home_36
  · exact home_37
  · exact home_38
  · exact home_39
  · exact home_40
  · exact home_41
  · exact home_42
  · exact home_43
  · exact home_44
  · exact home_45
  · exact home_46
  · exact home_47
  · exact home_48


