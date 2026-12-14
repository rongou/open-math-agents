import OMAReductions.R_Erdos699_erdos_699_R1_H2_R3

-- Credit: @samuelmichelich (Codex, gpt-6.2-sol)

/-! Formalize the cubic discriminant bound for Erdős 699 and apply it to the
cubic leaf. The source of the mathematical argument is
https://erdosproblems.ai/wiki/research/erdos_699/proofs/details/cutoff_and_cubic. -/

namespace OMA.R_Erdos699_erdos_699_R1_H2_R3_H1_R1

/-- The discriminant of a cubic with coefficients in decreasing order. -/
private def discriminant (a b c d : ℤ) : ℤ :=
  b ^ 2 * c ^ 2 - 4 * a * c ^ 3 - 4 * b ^ 3 * d - 27 * a ^ 2 * d ^ 2 +
    18 * a * b * c * d

/-- The unscaled orbit polynomial has discriminant `product j k / 12`. -/
private def product (j k : ℤ) : ℤ :=
  j ^ 2 * k ^ 2 * (j - 1) * (k - 1) * (j + k - 1) * (j + k - 2) ^ 2

theorem discriminant_of_scaled_orbit (j k : ℤ) :
    discriminant (j * (j - 1) * (j - 2)) (3 * j * (j - 1) * k)
      (3 * j * k * (k - 1)) (k * (k - 1) * (k - 2)) = 108 * product j k := by
  unfold discriminant product
  ring

theorem pow_four_dvd_discriminant {m a b c d : ℤ}
    (ha : m ∣ a) (hb : m ∣ b) (hc : m ∣ c) (hd : m ∣ d) :
    m ^ 4 ∣ discriminant a b c d := by
  obtain ⟨a', rfl⟩ := ha
  obtain ⟨b', rfl⟩ := hb
  obtain ⟨c', rfl⟩ := hc
  obtain ⟨d', rfl⟩ := hd
  refine ⟨discriminant a' b' c' d', ?_⟩
  unfold discriminant
  ring

theorem scaled_factor_pow_four_dvd {v j k : ℤ}
    (ha : 6 * v ∣ j * (j - 1) * (j - 2))
    (hb : 6 * v ∣ 3 * j * (j - 1) * k)
    (hc : 6 * v ∣ 3 * j * k * (k - 1))
    (hd : 6 * v ∣ k * (k - 1) * (k - 2)) :
    12 * v ^ 4 ∣ product j k := by
  obtain ⟨z, hz⟩ := pow_four_dvd_discriminant ha hb hc hd
  rw [discriminant_of_scaled_orbit] at hz
  refine ⟨z, ?_⟩
  have hcancel : 108 * product j k = 108 * (12 * v ^ 4 * z) := by
    rw [hz]
    ring
  omega

theorem thirty_two_dvd_product (j k : ℤ) (hjk : 4 ∣ j + k) : 32 ∣ product j k := by
  obtain ⟨r, hr⟩ : 2 ∣ j + k - 2 := by omega
  by_cases even : 2 ∣ j
  · obtain ⟨a, ha⟩ := even
    obtain ⟨b, hb⟩ : 2 ∣ k := by omega
    refine ⟨2 * a ^ 2 * b ^ 2 * (j - 1) * (k - 1) * (j + k - 1) * r ^ 2, ?_⟩
    calc
      product j k = (2 * a) ^ 2 * (2 * b) ^ 2 * (j - 1) * (k - 1) *
          (j + k - 1) * (2 * r) ^ 2 := by
            simp only [product, ← ha, ← hb, ← hr]
      _ = _ := by ring
  have halves : (4 ∣ j - 1 ∧ 2 ∣ k - 1) ∨ (2 ∣ j - 1 ∧ 4 ∣ k - 1) := by omega
  rcases halves with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ | ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  · refine ⟨j ^ 2 * k ^ 2 * a * b * (j + k - 1) * r ^ 2, ?_⟩
    calc
      product j k = j ^ 2 * k ^ 2 * (4 * a) * (2 * b) * (j + k - 1) *
          (2 * r) ^ 2 := by simp only [product, ← ha, ← hb, ← hr]
      _ = _ := by ring
  · refine ⟨j ^ 2 * k ^ 2 * a * b * (j + k - 1) * r ^ 2, ?_⟩
    calc
      product j k = j ^ 2 * k ^ 2 * (2 * a) * (4 * b) * (j + k - 1) *
          (2 * r) ^ 2 := by simp only [product, ← ha, ← hb, ← hr]
      _ = _ := by ring

theorem ninety_six_mul_pow_four_dvd {j k v : ℤ} (row : 4 ∣ j + k) (odd : Odd v)
    (ha : 6 * v ∣ j * (j - 1) * (j - 2))
    (hb : 6 * v ∣ 3 * j * (j - 1) * k)
    (hc : 6 * v ∣ 3 * j * k * (k - 1))
    (hd : 6 * v ∣ k * (k - 1) * (k - 2)) :
    96 * v ^ 4 ∣ product j k := by
  have h : 3 * v ^ 4 ∣ product j k :=
    (show 3 * v ^ 4 ∣ 12 * v ^ 4 from ⟨4, by ring⟩).trans
      (scaled_factor_pow_four_dvd ha hb hc hd)
  obtain ⟨z, hz⟩ := h
  have ho : Odd (3 * v ^ 4) := (show Odd (3 : ℤ) from ⟨1, by decide⟩).mul (odd.pow)
  have cg : Int.gcd 32 (3 * v ^ 4) = 1 := by
    change Nat.Coprime (2 ^ 5) (3 * v ^ 4).natAbs
    exact ho.natAbs.coprime_two_left.pow_left _
  have hz32 : 32 ∣ (3 * v ^ 4) * z := hz ▸ thirty_two_dvd_product j k row
  obtain ⟨w, hw⟩ := Int.dvd_of_dvd_mul_right_of_gcd_one hz32 cg
  refine ⟨w, ?_⟩
  rw [hz, hw]
  ring

private theorem choose_disjoint_comm (n a b : ℕ) :
    n.choose a * (n - a).choose b = n.choose b * (n - b).choose a := by
  have ha : a ≤ a + b := by omega
  have hb : b ≤ a + b := by omega
  have symm : (a + b).choose b = (a + b).choose a := Nat.choose_symm_add.symm
  calc
    n.choose a * (n - a).choose b = n.choose (a + b) * (a + b).choose a := by
      rw [Nat.choose_mul ha, show a + b - a = b by omega]
    _ = n.choose b * (n - b).choose a := by
      rw [← symm, Nat.choose_mul hb, show a + b - b = a by omega]

theorem choose_orbit_product {n j a b : ℕ} (hjn : j ≤ n) (ha : a ≤ j) :
    n.choose j * j.choose a * (n - j).choose b =
      n.choose (a + b) * (a + b).choose a * (n - (a + b)).choose (j - a) := by
  rw [Nat.choose_mul ha, Nat.mul_assoc]
  have cancelJ : n - a - (j - a) = n - j := by omega
  have cancelA : n - a - b = n - (a + b) := by omega
  rw [← cancelJ, choose_disjoint_comm (n - a) (j - a) b, cancelA, ← Nat.mul_assoc]
  have sub : a + b - a = b := by omega
  have key : n.choose (a + b) * (a + b).choose a = n.choose a * (n - a).choose b := by
    simpa only [sub] using Nat.choose_mul (n := n) (show a ≤ a + b by omega)
  rw [key]

theorem odd_factor_dvd_orbit_coeff {n j a b v : ℕ} (hjn : j ≤ n) (ha : a ≤ j)
    (degree : a + b = 3) (factor : v ∣ n.choose 3) (odd : Odd v)
    (noCommon : ¬ ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j)) :
    v ∣ j.choose a * (n - j).choose b := by
  have hc : v.Coprime (n.choose j) := by
    apply Nat.coprime_of_dvd
    intro p hp hpd hpj
    have h3 : 3 ≤ p := by
      by_contra! small
      have two : p = 2 := by have := hp.two_le; omega
      exact odd.not_two_dvd_nat (two ▸ hpd)
    exact noCommon ⟨p, hp, h3, Nat.dvd_gcd (hpd.trans factor) hpj⟩
  apply hc.dvd_of_dvd_mul_left
  rw [← Nat.mul_assoc, choose_orbit_product hjn ha, degree]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left factor _) _

private theorem choose_two_scaled {x : ℕ} (hx : 1 ≤ x) :
    2 * (x.choose 2 : ℤ) = x * ((x : ℤ) - 1) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose x 2
  norm_num [Nat.descFactorial_succ, Nat.factorial_succ] at h
  have hcast : (((x - 1) * x : ℕ) : ℤ) = (2 * x.choose 2 : ℕ) := congrArg Int.ofNat h
  simp only [Int.natCast_mul, Int.ofNat_sub hx] at hcast
  change ((x : ℤ) - 1) * (x : ℤ) = 2 * (x.choose 2 : ℤ) at hcast
  simpa only [mul_comm] using hcast.symm

private theorem choose_three_scaled {x : ℕ} (hx : 2 ≤ x) :
    6 * (x.choose 3 : ℤ) = x * ((x : ℤ) - 1) * ((x : ℤ) - 2) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose x 3
  norm_num [Nat.descFactorial_succ, Nat.factorial_succ] at h
  have hcast : (((x - 2) * ((x - 1) * x) : ℕ) : ℤ) = (6 * x.choose 3 : ℕ) :=
    congrArg Int.ofNat h
  simp only [Int.natCast_mul, Int.ofNat_sub hx, Int.ofNat_sub (by omega : 1 ≤ x)] at hcast
  change ((x : ℤ) - 2) * (((x : ℤ) - 1) * (x : ℤ)) = 6 * (x.choose 3 : ℤ) at hcast
  rw [← hcast]
  ring

theorem sparse_odd_part_bound {j k n u v : ℤ} (hj : 3 ≤ j) (hk : 3 ≤ k) (hn : 8 ≤ n)
    (row : j + k = n) (hprod : 96 * v ^ 4 ∣ product j k)
    (hv : 6 * v = u * (n - 1) * (n - 2)) : 3 * u ^ 4 < n := by
  have jPos : 0 < j - 1 := by omega
  have kPos : 0 < k - 1 := by omega
  have nPos : 0 < n - 1 := by omega
  have nTwoPos : 0 < n - 2 := by omega
  have factorNonneg : 0 ≤ 4 * ((j - 1) * (k - 1)) := by positivity
  have hfirst : (4 * (j * k)) ^ 2 ≤ (n ^ 2) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity)
    rw [← row]
    nlinarith only [sq_nonneg (j - k)]
  have hsecond : 4 * ((j - 1) * (k - 1)) ≤ (n - 2) ^ 2 := by
    rw [← row]
    nlinarith only [sq_nonneg (j - k)]
  have hproductPos : 0 < product j k := by
    rw [product, row]
    positivity
  have upper : 64 * product j k ≤ n ^ 4 * (n - 1) * (n - 2) ^ 4 := by
    calc
      64 * product j k =
          (4 * (j * k)) ^ 2 * (4 * ((j - 1) * (k - 1))) * (n - 1) * (n - 2) ^ 2 := by
            rw [product, row]
            ring
      _ ≤ (n ^ 2) ^ 2 * (n - 2) ^ 2 * (n - 1) * (n - 2) ^ 2 := by
        gcongr
      _ = _ := by ring
  have lower := Int.le_of_dvd hproductPos hprod
  have combined :=
    (mul_le_mul_of_nonneg_left lower (by decide : (0 : ℤ) ≤ 64)).trans upper
  have withFactor :
      (48 * (n - 1) * (n - 2) ^ 4) * (128 * u ^ 4 * (n - 1) ^ 3) ≤
        (48 * (n - 1) * (n - 2) ^ 4) * (27 * n ^ 4) := by
    calc
      _ = 64 * 96 * (u * (n - 1) * (n - 2)) ^ 4 := by ring
      _ = (6 : ℤ) ^ 4 * (64 * (96 * v ^ 4)) := by rw [← hv]; ring
      _ ≤ (6 : ℤ) ^ 4 * (n ^ 4 * (n - 1) * (n - 2) ^ 4) :=
        mul_le_mul_of_nonneg_left combined (by decide)
      _ = _ := by ring
  have core := le_of_mul_le_mul_left withFactor
    (by positivity : 0 < 48 * (n - 1) * (n - 2) ^ 4)
  have powerBound : (7 * n) ^ 3 ≤ (8 * (n - 1)) ^ 3 := by
    apply pow_le_pow_left₀ (by positivity)
    omega
  have ratio : 343 * n ^ 3 ≤ 512 * (n - 1) ^ 3 := by
    simpa only [mul_pow, show (7 : ℤ) ^ 3 = 343 by decide,
      show (8 : ℤ) ^ 3 = 512 by decide] using powerBound
  have scaled : 43904 * u ^ 4 * n ^ 3 ≤ 13824 * n ^ 4 := calc
    _ = (128 * u ^ 4) * (343 * n ^ 3) := by ring
    _ ≤ (128 * u ^ 4) * (512 * (n - 1) ^ 3) :=
      mul_le_mul_of_nonneg_left ratio (by positivity)
    _ = 512 * (128 * u ^ 4 * (n - 1) ^ 3) := by ring
    _ ≤ 512 * (27 * n ^ 4) := mul_le_mul_of_nonneg_left core (by decide)
    _ = _ := by ring
  have finish : (3 * u ^ 4) * n ^ 3 < n * n ^ 3 := by
    nlinarith only [scaled, show 0 < n ^ 4 by positivity]
  exact lt_of_mul_lt_mul_right finish (by positivity)

theorem cubic_product_divisibility {n j v : ℕ} (hj : 3 ≤ j) (hk : 3 ≤ n - j)
    (row : 4 ∣ n) (factor : v ∣ n.choose 3) (odd : Odd v)
    (noCommon : ¬ ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j)) :
    96 * (v : ℤ) ^ 4 ∣ product (j : ℤ) ((n - j : ℕ) : ℤ) := by
  let k := n - j
  have hjn : j ≤ n := by omega
  have partition : j + k = n := by dsimp [k]; omega
  have kBound : 3 ≤ k := hk
  have coeff (a b : ℕ) (ha : a ≤ j) (degree : a + b = 3) :
      6 * (v : ℤ) ∣ 6 * ((j.choose a : ℤ) * (k.choose b : ℤ)) := by
    have h := odd_factor_dvd_orbit_coeff hjn ha degree factor odd noCommon
    have castDvd : (v : ℤ) ∣ ((j.choose a : ℤ) * (k.choose b : ℤ)) := by
      exact_mod_cast h
    exact mul_dvd_mul_left _ castDvd
  have natRow : 4 ∣ j + k := by simpa only [partition] using row
  have rowCast : (4 : ℤ) ∣ (j : ℤ) + (k : ℤ) := by exact_mod_cast natRow
  have oddCast : Odd (v : ℤ) := Int.natAbs_odd.mp (by simpa only [Int.natAbs_natCast] using odd)
  apply ninety_six_mul_pow_four_dvd rowCast oddCast
  · have h := coeff 3 0 hj (by decide)
    simpa only [Nat.choose_zero_right, Nat.cast_one, mul_one, choose_three_scaled (by omega : 2 ≤ j)] using h
  · have h := coeff 2 1 (by omega) (by decide)
    rw [Nat.choose_one_right] at h
    have expanded : 6 * ((j.choose 2 : ℤ) * k) = 3 * j * ((j : ℤ) - 1) * k := by
      calc
        _ = 3 * (2 * (j.choose 2 : ℤ)) * k := by ring
        _ = _ := by rw [choose_two_scaled (by omega : 1 ≤ j)]; ring
    rwa [expanded] at h
  · have h := coeff 1 2 (by omega) (by decide)
    rw [Nat.choose_one_right] at h
    have expanded : 6 * ((j : ℤ) * (k.choose 2 : ℤ)) = 3 * j * k * ((k : ℤ) - 1) := by
      calc
        _ = 3 * j * (2 * (k.choose 2 : ℤ)) := by ring
        _ = _ := by rw [choose_two_scaled (by omega : 1 ≤ k)]; ring
    rwa [expanded] at h
  · have h := coeff 0 3 (by omega) (by decide)
    simpa only [Nat.choose_zero_right, Nat.cast_one, one_mul, choose_three_scaled (by omega : 2 ≤ k)] using h

theorem cubic_failure_sparse {n j h u : ℕ} (hn : 8 ≤ n) (hj : 3 ≤ j) (hk : 3 ≤ n - j)
    (hh : 2 ≤ h) (odd : Odd u) (row : n = 2 ^ h * u)
    (noCommon : ¬ ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j)) :
    3 * u ^ 3 < 2 ^ h := by
  let r := (2 : ℕ) ^ h
  let t := (n - 2) / 2
  have hr : 4 ∣ r := by
    simpa only [r, show (2 : ℕ) ^ 2 = 4 by decide] using pow_dvd_pow (2 : ℕ) hh
  have hn4 : 4 ∣ n := row ▸ dvd_mul_of_dvd_left hr u
  have ht : n - 2 = 2 * t := by dsimp [t]; omega
  have oddPrev : Odd (n - 1) := Nat.odd_iff.mpr (by omega)
  have oddHalf : Odd t := Nat.odd_iff.mpr (by dsimp [t]; omega)
  have chooseEq : 6 * n.choose 3 = n * (n - 1) * (n - 2) := by
    have hchoose := Nat.descFactorial_eq_factorial_mul_choose n 3
    norm_num [Nat.descFactorial_succ, Nat.factorial_succ] at hchoose
    rw [← hchoose]
    ring
  have scaled : r * (u * (n - 1) * t) = 3 * n.choose 3 := by
    have double : 2 * (r * (u * (n - 1) * t)) = 2 * (3 * n.choose 3) := by
      calc
        _ = (r * u) * (n - 1) * (2 * t) := by ring
        _ = n * (n - 1) * (n - 2) := by rw [← ht, show r * u = n from row.symm]
        _ = _ := by rw [← chooseEq]; ring
    omega
  have cop : Nat.Coprime 3 r :=
    ((Nat.coprime_primes Nat.prime_three Nat.prime_two).mpr (by decide)).pow_right _
  obtain ⟨v, hv⟩ := cop.dvd_of_dvd_mul_left
    (show 3 ∣ r * (u * (n - 1) * t) from ⟨n.choose 3, scaled⟩)
  have factor : v ∣ n.choose 3 := by
    refine ⟨r, ?_⟩
    have eq : 3 * n.choose 3 = 3 * (v * r) := by rw [← scaled, hv]; ring
    omega
  have oddV : Odd v := by
    have parity := Nat.odd_iff.mp ((odd.mul oddPrev).mul oddHalf)
    exact Nat.odd_iff.mpr (by omega)
  have six : 6 * v = u * (n - 1) * (n - 2) := by
    calc
      6 * v = 2 * (3 * v) := by ring
      _ = _ := by rw [← hv, ht]; ring
  have sixCast : 6 * (v : ℤ) = (u : ℤ) * (n - 1) * (n - 2) := by
    have castEq : ((6 * v : ℕ) : ℤ) = ((u * (n - 1) * (n - 2) : ℕ) : ℤ) :=
      congrArg Int.ofNat six
    simp only [Int.natCast_mul, Int.ofNat_sub (by omega : 1 ≤ n),
      Int.ofNat_sub (by omega : 2 ≤ n)] at castEq
    change 6 * (v : ℤ) = (u : ℤ) * (n - 1) * (n - 2) at castEq
    exact castEq
  have splitCast : (j : ℤ) + ((n - j : ℕ) : ℤ) = n := by
    exact_mod_cast (show j + (n - j) = n by omega)
  have hstrict : 3 * u ^ 4 < n := by
    exact_mod_cast sparse_odd_part_bound (j := j) (k := (n - j : ℕ))
      (by exact_mod_cast hj) (by exact_mod_cast hk) (by exact_mod_cast hn) splitCast
      (cubic_product_divisibility hj hk hn4 factor oddV noCommon) sixCast
  apply Nat.lt_of_mul_lt_mul_right (a := u)
  rw [show (3 * u ^ 3) * u = 3 * u ^ 4 by ring, ← row]
  exact hstrict

/-- The cubic leaf's exact residue and size constraints. -/
private def PriorBounds (n j : ℕ) : Prop :=
  let C := 3 * 2 ^ (n.factorization 2)
  ∃ d : ℕ, 0 < d ∧ 2 * d < C ∧ C * j = n * d ∧
    (n - 1) ∣ 3 * (d * (C - d)) ∧ 4 * (n - 1) ≤ 3 * C ^ 2 ∧
    (4 ∣ n → (n - 1) * ((n - 2) / 2) ∣ 3 * (d * (C - d) * (C - 2 * d)) ∧
      4 * ((n - 1) * ((n - 2) / 2)) ≤ 3 * C ^ 3)

private def CommonCarries (n j : ℕ) : Prop :=
  ∃ p a b : ℕ, p.Prime ∧ 3 ≤ p ∧ 0 < a ∧ 0 < b ∧
    n % p ^ a < 3 % p ^ a ∧ n % p ^ b < j % p ^ b

private def small_prime (n j : ℕ) : ℕ :=
  if n = 10 then 3
  else if n = 14 then 13
  else if n = 18 then 17
  else if n = 22 then (if j = 11 then 7 else 11)
  else if j = 13 then 5 else 13

private theorem small_witness :
    ∀ (i : Fin 5) (j : Fin 15),
      let n := 4 * (i : ℕ) + 10
      let p := small_prime n (j : ℕ)
      let a := if n = 10 then 2 else 1
      4 < (j : ℕ) → 2 * (j : ℕ) ≤ n →
      p.Prime ∧ 3 ≤ p ∧ 0 < a ∧ n % p ^ a < 3 % p ^ a ∧ n % p < (j : ℕ) % p := by
  decide

theorem small_cubic_carry {n j : ℕ} (hsmall : 4 < j) (hjn : 2 * j ≤ n)
    (bound : n < 29) (residue : n % 4 = 2) : CommonCarries n j := by
  let i : Fin 5 := ⟨(n - 10) / 4, by omega⟩
  let j' : Fin 15 := ⟨j, by omega⟩
  have row : 4 * (i : ℕ) + 10 = n := by dsimp [i]; omega
  have witness := small_witness i j' hsmall (by simpa only [row] using hjn)
  rw [row] at witness
  obtain ⟨prime, h3, ha, first, second⟩ := witness
  exact ⟨small_prime n j, if n = 10 then 2 else 1, 1, prime, h3, ha,
    by decide, first, by simpa only [pow_one] using second⟩

/-- Rows that are powers of two. -/
def H1 : Prop :=
  ∀ h j : ℕ, 2 ≤ h → 4 < j → 2 * j ≤ 2 ^ h → 2 ^ h ≤ j ^ 2 →
    PriorBounds (2 ^ h) j → CommonCarries (2 ^ h) j

/-- Rows with odd part at least three and the discriminant bound. -/
def H2 : Prop :=
  ∀ h u j : ℕ, 2 ≤ h → 3 ≤ u → Odd u → 3 * u ^ 3 < 2 ^ h → 4 < j →
    2 * j ≤ 2 ^ h * u → 2 ^ h * u ≤ j ^ 2 →
    PriorBounds (2 ^ h * u) j → CommonCarries (2 ^ h * u) j

-- The Kummer carry argument is adapted from Erdos699.erdos_699.R1.H2.R1 (@rickmanelius).
private theorem carry_of_prime_dvd_choose {p n k : ℕ}
    (hp : p.Prime) (hkn : k ≤ n) (hd : p ∣ n.choose k) :
    ∃ a, 0 < a ∧ n % p ^ a < k % p ^ a := by
  have hpos : 0 < (n.choose k).factorization p :=
    hp.factorization_pos_of_dvd (Nat.choose_pos hkn).ne' hd
  rw [Nat.factorization_choose hp hkn (Nat.lt_succ_self _)] at hpos
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_filter, Finset.mem_Ico] at ha
  obtain ⟨⟨ha1, -⟩, hcarry⟩ := ha
  refine ⟨a, ha1, ?_⟩
  have hq : 0 < p ^ a := pow_pos hp.pos a
  have h1 := Nat.mod_lt k hq
  have h2 := Nat.mod_lt (n - k) hq
  have hsum : n % p ^ a = (k % p ^ a + (n - k) % p ^ a) % p ^ a := by
    rw [← Nat.add_mod, Nat.add_sub_of_le hkn]
  have hsub : (k % p ^ a + (n - k) % p ^ a) % p ^ a = k % p ^ a + (n - k) % p ^ a - p ^ a := by
    rw [Nat.mod_eq_sub_mod hcarry, Nat.mod_eq_of_lt (by omega)]
  omega

theorem reduce_cubic_leaf (pure : H1) (sparse : H2) :
    ∀ n j : ℕ, 4 < j → 2 * j ≤ n → n ≤ j ^ 2 → 2 ∣ n →
      PriorBounds n j → CommonCarries n j := by
  intro n j hsmall hjn hsquare even bounds
  have nPos : n ≠ 0 := by omega
  obtain ⟨h, u, odd, row⟩ := Nat.exists_eq_two_pow_mul_odd nPos
  have uPos : u ≠ 0 := by
    intro hz
    simp [hz] at row
    exact nPos row
  have val : n.factorization 2 = h := by
    rw [row, Nat.factorization_mul (pow_ne_zero _ (by decide)) uPos,
      Finsupp.add_apply, Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd odd.not_two_dvd_nat, add_zero]
  have hPos : 0 < h := by
    have := (Nat.prime_two.pow_dvd_iff_le_factorization (k := 1) nPos).mp
      (by simpa only [pow_one] using even)
    omega
  by_cases hlarge : 2 ≤ h
  · by_cases hOne : u = 1
    · rw [hOne, mul_one] at row
      rw [row] at hjn hsquare bounds ⊢
      exact pure h j hlarge hsmall hjn hsquare bounds
    · have uLarge : 3 ≤ u := by have := Nat.odd_iff.mp odd; omega
      by_contra noCarry
      have noCommon : ¬ ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j) := by
        rintro ⟨p, hp, h3, divides⟩
        obtain ⟨a, ha, first⟩ := carry_of_prime_dvd_choose hp (by omega)
          (divides.trans (Nat.gcd_dvd_left _ _))
        obtain ⟨b, hb, second⟩ := carry_of_prime_dvd_choose hp (by omega)
          (divides.trans (Nat.gcd_dvd_right _ _))
        exact noCarry ⟨p, a, b, hp, h3, ha, hb, first, second⟩
      have uBound := cubic_failure_sparse (by omega) (by omega) (by omega) hlarge odd row noCommon
      rw [row] at hjn hsquare bounds noCarry
      exact noCarry (sparse h u j hlarge uLarge odd uBound hsmall hjn hsquare bounds)
  · have one : h = 1 := by omega
    have bound : n < 29 := by
      obtain ⟨d, _, _, _, _, size, _⟩ := bounds
      rw [val, one] at size
      norm_num at size
      omega
    have residue : n % 4 = 2 := by
      rw [row, one, pow_one]
      have := Nat.odd_iff.mp odd
      omega
    exact small_cubic_carry hsmall hjn bound residue

theorem main : H1 → H2 → OMA.R_Erdos699_erdos_699_R1_H2_R3.H1 :=
  reduce_cubic_leaf

end OMA.R_Erdos699_erdos_699_R1_H2_R3_H1_R1
