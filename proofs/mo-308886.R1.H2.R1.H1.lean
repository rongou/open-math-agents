import OMAReductions.R_mo_308886_R1_H2_R1

/-!
# Proof of Step `mo-308886.R1.H2.R1.H1` (Semiprime Lucas-GCD Index Compression)

Proves `OMA.R_mo_308886_R1_H2_R1.H1`: if a semiprime `N = q₁ * q₂ = 2 ^ m * t - 1` (`3 ≤ m`,
`Odd t`, `¬ 3 ∣ t`) with minus-type prime `q₁` (`2 ^ m ∣ q₁ + 1`, `¬ 2 ^ (m + 1) ∣ q₁ + 1`,
`q₁ % 3 = 1`) and plus-type prime `q₂` (`6 * 2 ^ m ∣ q₂ - 1`) divides `P (2 ^ (m - 2) * t) 4`,
then for `g = Nat.gcd ((q₁ + 1) / 2 ^ m) ((q₂ - 1) / 2 ^ (m + 1))`:
1. `Odd g`, `¬ 3 ∣ g`, and `g ∣ t`;
2. `6 * 2 ^ m * g ^ 2 - 5 * g ≤ t`;
3. `5 ≤ g` for every `m ≤ 7` (sharp since `22783 * 592897 = 2 ^ 8 * 52765517 - 1` divides
   `P 64 4` with `g = 1` at `m = 8`);
4. `((q₁ * q₂ : ℕ) : ℤ) ∣ P (2 ^ (m - 2) * g) 4`.
-/

namespace OMA.P_mo_308886_R1_H2_R1_H1

open OMA.S_mo_308886
open scoped QuadraticAlgebra

private theorem cast_trace {R : Type} [CommRing R] {x : ℤ} {a c : R}
    (hs : a + c = (x : R)) (hp : a * c = 1) :
    ∀ i : ℕ, (P i x : R) = a ^ i + c ^ i
  | 0 => by norm_num [P]
  | 1 => by simpa [P] using hs.symm
  | i + 2 => by
    have h1 : a * c ^ (i + 1) = c ^ i := by rw [pow_succ', ← mul_assoc, hp, one_mul]
    have h2 : c * a ^ (i + 1) = a ^ i := by
      rw [pow_succ', ← mul_assoc, mul_comm c a, hp, one_mul]
    rw [P, Int.cast_sub, Int.cast_mul, cast_trace hs hp (i + 1), cast_trace hs hp i, ← hs]
    rw [pow_succ' a (i + 1), pow_succ' c (i + 1)]
    linear_combination h1 + h2

private theorem P_two_mul_four (m : ℕ) : P (2 * m) 4 = (P m 4) ^ 2 - 2 := by
  let a : QuadraticAlgebra ℤ 3 0 := ⟨2, 1⟩
  let c : QuadraticAlgebra ℤ 3 0 := ⟨2, -1⟩
  have hs : a + c = ((4 : ℤ) : QuadraticAlgebra ℤ 3 0) := by ext <;> norm_num [a, c]
  have hp : a * c = 1 := by
    ext <;> norm_num [a, c, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  have halg : a ^ (2 * m) + c ^ (2 * m) = (a ^ m + c ^ m) ^ 2 - 2 := by
    have hmul : a ^ m * c ^ m = 1 := by rw [← mul_pow, hp, one_pow]
    rw [two_mul, pow_add]
    linear_combination -2 * hmul
  rw [← cast_trace hs hp (2 * m), ← cast_trace hs hp m] at halg
  have hcast : (P (2 * m) 4 : QuadraticAlgebra ℤ 3 0) =
      (((P m 4) ^ 2 - 2 : ℤ) : QuadraticAlgebra ℤ 3 0) := by
    push_cast
    exact halg
  exact congrArg QuadraticAlgebra.re hcast

private def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc, _ => acc
  | fuel + 1, a, e, acc, m =>
    if e = 0 then acc
    else
      let acc' := if e % 2 = 0 then acc else acc * a % m
      powModAux fuel (a * a % m) (e / 2) acc' m

private theorem natCast_mod_zmod (p x : ℕ) : ((x % p : ℕ) : ZMod p) = (x : ZMod p) := by
  conv_rhs => rw [← Nat.mod_add_div x p]
  push_cast
  simp

private theorem powModAux_spec (p : ℕ) :
    ∀ (fuel a e acc : ℕ), e < 2 ^ fuel →
      ((powModAux fuel a e acc p : ℕ) : ZMod p) = (acc : ZMod p) * (a : ZMod p) ^ e := by
  intro fuel
  induction fuel with
  | zero =>
    intro a e acc he
    have he0 : e = 0 := by omega
    subst he0
    unfold powModAux
    rw [pow_zero, mul_one]
  | succ fuel ih =>
    intro a e acc he
    unfold powModAux
    dsimp only
    split_ifs with he0 hev
    · subst he0
      rw [pow_zero, mul_one]
    · have hlt : e / 2 < 2 ^ fuel := by rw [pow_succ] at he; omega
      rw [ih (a * a % p) (e / 2) _ hlt, natCast_mod_zmod, Nat.cast_mul, ← sq, ← pow_mul,
        show 2 * (e / 2) = e by omega]
    · have hlt : e / 2 < 2 ^ fuel := by rw [pow_succ] at he; omega
      rw [ih (a * a % p) (e / 2) _ hlt, natCast_mod_zmod, Nat.cast_mul, natCast_mod_zmod,
        Nat.cast_mul, ← sq, ← pow_mul, mul_assoc, ← pow_succ',
        show 2 * (e / 2) + 1 = e by omega]

private theorem powModAux_lt {p : ℕ} (hp : 0 < p) :
    ∀ (fuel a e acc : ℕ), acc < p → powModAux fuel a e acc p < p := by
  intro fuel
  induction fuel with
  | zero =>
    intro a e acc hacc
    unfold powModAux
    exact hacc
  | succ fuel ih =>
    intro a e acc hacc
    unfold powModAux
    dsimp only
    split_ifs with he0 hev
    · exact hacc
    · exact ih _ _ _ hacc
    · exact ih _ _ _ (Nat.mod_lt _ hp)

private theorem zmod_pow_eq_one_of_fuel {p a e : ℕ} (he : e < 2 ^ 56)
    (h : powModAux 56 a e (1 % p) p = 1) : (a : ZMod p) ^ e = 1 := by
  have hspec := powModAux_spec p 56 a e (1 % p) he
  rw [h, Nat.cast_one, natCast_mod_zmod, Nat.cast_one, one_mul] at hspec
  exact hspec.symm

private theorem zmod_pow_ne_one_of_fuel {p a e : ℕ} (hp : 0 < p) (he : e < 2 ^ 56)
    (hne0 : powModAux 56 a e (1 % p) p ≠ 0) (hne1 : powModAux 56 a e (1 % p) p ≠ 1) :
    (a : ZMod p) ^ e ≠ 1 := by
  have hspec := powModAux_spec p 56 a e (1 % p) he
  rw [natCast_mod_zmod, Nat.cast_one, one_mul] at hspec
  rw [← hspec]
  intro heq
  let r := powModAux 56 a e (1 % p) p
  have hr_lt : r < p := powModAux_lt hp 56 a e (1 % p) (Nat.mod_lt _ hp)
  have hr_ge2 : 2 ≤ r := by dsimp [r] at hne0 hne1 ⊢; omega
  have hsub : ((r - 1 : ℕ) : ZMod p) = 0 := by
    rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    exact sub_eq_zero.mpr heq
  have hdvd : p ∣ r - 1 := (ZMod.natCast_eq_zero_iff (r - 1) p).mp hsub
  have hle : p ≤ r - 1 := Nat.le_of_dvd (by omega : 0 < r - 1) hdvd
  omega

private theorem prime_dvd_pow_mul {q b k m : ℕ} (hq : q.Prime) (hb : b.Prime)
    (hd : q ∣ b ^ k * m) : q = b ∨ q ∣ m := by
  rcases hq.dvd_mul.mp hd with h1 | h2
  · left
    rcases hb.eq_one_or_self_of_dvd q (hq.dvd_of_dvd_pow h1) with h | h
    · exact absurd h hq.ne_one
    · exact h
  · exact Or.inr h2

private theorem prime_dvd_prime_pow {q b k : ℕ} (hq : q.Prime) (hb : b.Prime)
    (hd : q ∣ b ^ k) : q = b := by
  rcases hb.eq_one_or_self_of_dvd q (hq.dvd_of_dvd_pow hd) with h | h
  · exact absurd h hq.ne_one
  · exact h

private theorem prime_708158977 : Nat.Prime 708158977 := by
  refine lucas_primality 708158977 5
    (zmod_pow_eq_one_of_fuel (by norm_num) (by decide)) ?_
  intro q hq hd
  have hfac : 708158977 - 1 = 2 ^ 9 * (3 ^ 1 * (7 ^ 2 * 97 ^ 2)) := by norm_num
  rw [hfac] at hd
  rcases prime_dvd_pow_mul hq (by decide) hd with rfl | hd
  · exact zmod_pow_ne_one_of_fuel (by decide) (by norm_num) (by decide) (by decide)
  rcases prime_dvd_pow_mul hq (by decide) hd with rfl | hd
  · exact zmod_pow_ne_one_of_fuel (by decide) (by norm_num) (by decide) (by decide)
  rcases prime_dvd_pow_mul hq (by decide) hd with rfl | hd
  · exact zmod_pow_ne_one_of_fuel (by decide) (by norm_num) (by decide) (by decide)
  have hq97 : q = 97 := prime_dvd_prime_pow hq (by norm_num) hd
  subst hq97
  exact zmod_pow_ne_one_of_fuel (by decide) (by norm_num) (by decide) (by decide)

private theorem prime_156361 : Nat.Prime 156361 := by
  refine lucas_primality 156361 17
    (zmod_pow_eq_one_of_fuel (by norm_num) (by decide)) ?_
  intro q hq hd
  have hfac : 156361 - 1 = 2 ^ 3 * (3 ^ 1 * (5 ^ 1 * 1303 ^ 1)) := by norm_num
  rw [hfac] at hd
  rcases prime_dvd_pow_mul hq (by decide) hd with rfl | hd
  · exact zmod_pow_ne_one_of_fuel (by decide) (by norm_num) (by decide) (by decide)
  rcases prime_dvd_pow_mul hq (by decide) hd with rfl | hd
  · exact zmod_pow_ne_one_of_fuel (by decide) (by norm_num) (by decide) (by decide)
  rcases prime_dvd_pow_mul hq (by decide) hd with rfl | hd
  · exact zmod_pow_ne_one_of_fuel (by decide) (by norm_num) (by decide) (by decide)
  have hq1303 : q = 1303 := prime_dvd_prime_pow hq (by norm_num) hd
  subst hq1303
  exact zmod_pow_ne_one_of_fuel (by decide) (by norm_num) (by decide) (by decide)

private theorem prime_371737 : Nat.Prime 371737 := by
  refine lucas_primality 371737 5
    (zmod_pow_eq_one_of_fuel (by norm_num) (by decide)) ?_
  intro q hq hd
  have hfac : 371737 - 1 = 2 ^ 3 * (3 ^ 3 * 1721 ^ 1) := by norm_num
  rw [hfac] at hd
  rcases prime_dvd_pow_mul hq (by decide) hd with rfl | hd
  · exact zmod_pow_ne_one_of_fuel (by decide) (by norm_num) (by decide) (by decide)
  rcases prime_dvd_pow_mul hq (by decide) hd with rfl | hd
  · exact zmod_pow_ne_one_of_fuel (by decide) (by norm_num) (by decide) (by decide)
  have hq1721 : q = 1721 := prime_dvd_prime_pow hq (by norm_num) hd
  subst hq1721
  exact zmod_pow_ne_one_of_fuel (by decide) (by norm_num) (by decide) (by decide)

private theorem prime_7897466719774591 : Nat.Prime 7897466719774591 := by
  refine lucas_primality 7897466719774591 3
    (zmod_pow_eq_one_of_fuel (by norm_num) (by decide)) ?_
  intro q hq hd
  have hfac :
      7897466719774591 - 1 =
        2 ^ 1 * (3 ^ 1 * (5 ^ 1 * (7 ^ 1 * (647 ^ 1 * (156361 ^ 1 * 371737 ^ 1))))) := by
    norm_num
  rw [hfac] at hd
  rcases prime_dvd_pow_mul hq (by decide) hd with rfl | hd
  · exact zmod_pow_ne_one_of_fuel (by decide) (by norm_num) (by decide) (by decide)
  rcases prime_dvd_pow_mul hq (by decide) hd with rfl | hd
  · exact zmod_pow_ne_one_of_fuel (by decide) (by norm_num) (by decide) (by decide)
  rcases prime_dvd_pow_mul hq (by decide) hd with rfl | hd
  · exact zmod_pow_ne_one_of_fuel (by decide) (by norm_num) (by decide) (by decide)
  rcases prime_dvd_pow_mul hq (by decide) hd with rfl | hd
  · exact zmod_pow_ne_one_of_fuel (by decide) (by norm_num) (by decide) (by decide)
  rcases prime_dvd_pow_mul hq (by norm_num) hd with rfl | hd
  · exact zmod_pow_ne_one_of_fuel (by decide) (by norm_num) (by decide) (by decide)
  rcases prime_dvd_pow_mul hq prime_156361 hd with rfl | hd
  · exact zmod_pow_ne_one_of_fuel (by decide) (by norm_num) (by decide) (by decide)
  have hqlast : q = 371737 := prime_dvd_prime_pow hq prime_371737 hd
  subst hqlast
  exact zmod_pow_ne_one_of_fuel (by decide) (by norm_num) (by decide) (by decide)

private theorem isSquare_mod_three_of_mod_eq_one {q : ℕ} (hmod : q % 3 = 1) :
    IsSquare ((q : ℕ) : ZMod 3) := by
  have hcast : ((q : ℕ) : ZMod 3) = 1 := by
    have hdiv : q = 3 * (q / 3) + 1 := by omega
    conv_lhs => rw [hdiv]
    push_cast
    have h30 : (3 : ZMod 3) = 0 := by decide
    rw [h30, zero_mul, zero_add]
  rw [hcast]
  exact ⟨1, by decide⟩

private theorem dvd_P_compressed {m t s₀ g q : ℕ} (hm : 3 ≤ m) (ht : Odd t)
    (hgt : g ∣ t) (hgcd : Nat.gcd s₀ t = g) (hq : q.Prime)
    (hdvd : (q : ℤ) ∣ P (2 ^ (m - 2) * t) 4)
    (hpow : ((⟨2, 1⟩ : QuadraticAlgebra (ZMod q) 3 0) ^ (2 ^ (m - 1))) ^ (2 * s₀) = 1) :
    (q : ℤ) ∣ P (2 ^ (m - 2) * g) 4 := by
  have : Fact q.Prime := ⟨hq⟩
  have hqzero : (q : QuadraticAlgebra (ZMod q) 3 0) = 0 := by ext <;> simp
  have : CharP (QuadraticAlgebra (ZMod q) 3 0) q :=
    (CharP.charP_iff_prime_eq_zero hq).mpr hqzero
  let a : QuadraticAlgebra (ZMod q) 3 0 := ⟨2, 1⟩
  let c : QuadraticAlgebra (ZMod q) 3 0 := ⟨2, -1⟩
  have hac : a * c = 1 := by
    ext <;> norm_num [a, c, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  have hs : a + c = ((4 : ℤ) : QuadraticAlgebra (ZMod q) 3 0) := by ext <;> norm_num [a, c]
  have hz := (CharP.intCast_eq_zero_iff (QuadraticAlgebra (ZMod q) 3 0) q _).mpr hdvd
  rw [cast_trace hs hac] at hz
  let jt := 2 ^ (m - 2) * t
  change a ^ jt + c ^ jt = 0 at hz
  have hneg : a ^ (2 * jt) = -1 := by
    have hp : a ^ jt * c ^ jt = 1 := by rw [← mul_pow, hac, one_pow]
    rw [two_mul, pow_add]
    linear_combination a ^ jt * hz - hp
  let w := a ^ (2 ^ (m - 1))
  have hwt : w ^ t = -1 := by
    change (a ^ (2 ^ (m - 1))) ^ t = -1
    have hexp : 2 ^ (m - 1) * t = 2 * jt := by
      dsimp [jt]
      rw [show m - 1 = (m - 2) + 1 by omega, pow_succ]
      ring
    rw [← pow_mul, hexp, hneg]
  have hwt2 : w ^ (2 * t) = 1 := by
    rw [mul_comm, pow_mul, hwt]
    norm_num
  have hd_s : orderOf w ∣ 2 * s₀ := orderOf_dvd_of_pow_eq_one hpow
  have hd_t : orderOf w ∣ 2 * t := orderOf_dvd_of_pow_eq_one hwt2
  have hd_g : orderOf w ∣ 2 * g := by
    have hd_both := Nat.dvd_gcd hd_s hd_t
    rwa [Nat.gcd_mul_left, hgcd] at hd_both
  have hwg2 : (w ^ g) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm]
    exact orderOf_dvd_iff_pow_eq_one.mp hd_g
  obtain ⟨r, hr⟩ := hgt
  have hr_odd : Odd r := by
    rw [Nat.odd_iff] at ht ⊢
    by_contra! hev
    have hr2 : r % 2 = 0 := by omega
    rw [hr, Nat.mul_mod, hr2, mul_zero] at ht
    omega
  obtain ⟨ur, hur⟩ := hr_odd
  have hwg : w ^ g = -1 := by
    have h1 : w ^ t = w ^ g := by
      rw [hr, hur, pow_mul, pow_add, pow_one, pow_mul, hwg2, one_pow, one_mul]
    exact h1.symm.trans hwt
  let jg := 2 ^ (m - 2) * g
  have ha2jg : a ^ (2 * jg) = -1 := by
    have hexp : 2 ^ (m - 1) * g = 2 * jg := by
      dsimp [jg]
      rw [show m - 1 = (m - 2) + 1 by omega, pow_succ]
      ring
    rw [← hexp, pow_mul]
    exact hwg
  have htrace_g : a ^ jg + c ^ jg = 0 := by
    have hp : a ^ jg * c ^ jg = 1 := by rw [← mul_pow, hac, one_pow]
    have hid : a ^ jg + c ^ jg = (a ^ (2 * jg) + 1) * c ^ jg := by
      rw [two_mul, pow_add]
      linear_combination -a ^ jg * hp
    rw [hid, ha2jg, neg_add_cancel, zero_mul]
  have hcast_g : (P jg 4 : QuadraticAlgebra (ZMod q) 3 0) = 0 := by
    rw [cast_trace hs hac, htrace_g]
  exact (CharP.intCast_eq_zero_iff (QuadraticAlgebra (ZMod q) 3 0) q _).mp hcast_g

private theorem minus_prime_pow_eq_one {m a_cof q₁ : ℕ} (hm : 3 ≤ m) (hq₁ : q₁.Prime)
    (ha : q₁ + 1 = 2 ^ m * a_cof) (ha_pos : 0 < a_cof) (hmod3 : q₁ % 3 = 1) :
    ((⟨2, 1⟩ : QuadraticAlgebra (ZMod q₁) 3 0) ^ (2 ^ (m - 1))) ^ (2 * a_cof) = 1 := by
  have h2m_ge8 : 8 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hm
  have hq₁_gt3 : 3 < q₁ := by
    have hmul : 2 ^ m * 1 ≤ 2 ^ m * a_cof := Nat.mul_le_mul_left (2 ^ m) ha_pos
    omega
  have : Fact q₁.Prime := ⟨hq₁⟩
  have : Fact (2 < q₁) := ⟨by omega⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hqzero : (q₁ : QuadraticAlgebra (ZMod q₁) 3 0) = 0 := by ext <;> simp
  have : CharP (QuadraticAlgebra (ZMod q₁) 3 0) q₁ :=
    (CharP.charP_iff_prime_eq_zero hq₁).mpr hqzero
  have h8dvd : 8 ∣ 2 ^ m := ⟨2 ^ (m - 3), by
    conv_lhs => rw [show m = 3 + (m - 3) by omega, pow_add]
    rfl⟩
  have hq₁4 : q₁ % 4 = 3 := by
    obtain ⟨y, hy⟩ := h8dvd.trans ⟨a_cof, ha⟩
    omega
  have hsq_q3 : IsSquare ((q₁ : ℕ) : ZMod 3) := isSquare_mod_three_of_mod_eq_one hmod3
  have hqr :=
    ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three (p := q₁) (q := 3) hq₁4 (by decide) (by omega)
  have hnsq3 : ¬ IsSquare ((3 : ℕ) : ZMod q₁) := fun hsq => hqr.mp hsq hsq_q3
  obtain ⟨uq, huq⟩ := hq₁.odd_of_ne_two (by omega)
  have huq_div : q₁ / 2 = uq := by omega
  have hthree : (3 : ZMod q₁) ≠ 0 := by
    intro hz3
    have hd3 := (ZMod.natCast_eq_zero_iff 3 q₁).mp (by simpa using hz3)
    have hle := Nat.le_of_dvd (by decide) hd3
    omega
  have hsign : ((3 : ZMod q₁) ^ uq) ^ 2 = 1 := by
    rw [← pow_mul, show uq * 2 = q₁ - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hthree
  have he3 : (3 : ZMod q₁) ^ uq = -1 := by
    rcases sq_eq_one_iff.mp hsign with h1 | hm1
    · exfalso
      have he3' : ((3 : ℕ) : ZMod q₁) ^ (q₁ / 2) = 1 := by simpa [huq_div] using h1
      exact hnsq3 ((ZMod.euler_criterion q₁ (by simpa using hthree)).mpr he3')
    · exact hm1
  let a_el : QuadraticAlgebra (ZMod q₁) 3 0 := ⟨2, 1⟩
  let c_el : QuadraticAlgebra (ZMod q₁) 3 0 := ⟨2, -1⟩
  let g_el : QuadraticAlgebra (ZMod q₁) 3 0 := ⟨0, 1⟩
  let C := algebraMap (ZMod q₁) (QuadraticAlgebra (ZMod q₁) 3 0)
  have hac : a_el * c_el = 1 := by
    ext <;> norm_num [a_el, c_el, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  have hg2 : g_el ^ 2 = C (3 : ZMod q₁) := by
    ext <;> norm_num [g_el, C, pow_two, QuadraticAlgebra.algebraMap_eq]
  have hgf : g_el ^ q₁ = g_el * C ((3 : ZMod q₁) ^ uq) := by
    calc
      g_el ^ q₁ = g_el ^ (2 * uq + 1) := congrArg (fun e : ℕ => g_el ^ e) huq
      _ = g_el * (g_el ^ 2) ^ uq := by rw [pow_succ', pow_mul]
      _ = g_el * C ((3 : ZMod q₁) ^ uq) := by rw [hg2, map_pow]
  have htwo : (2 : QuadraticAlgebra (ZMod q₁) 3 0) ^ q₁ = 2 := by
    simpa only [map_pow, map_ofNat] using congrArg C (ZMod.pow_card (2 : ZMod q₁))
  have ha_frob : a_el ^ q₁ = c_el := by
    have ha_eq : a_el = 2 + g_el := by ext <;> norm_num [a_el, g_el]
    rw [ha_eq, add_pow_char, htwo, hgf, he3, map_neg, map_one, mul_neg, mul_one]
    ext <;> simp [c_el, g_el]
  have ha_qp1 : a_el ^ (q₁ + 1) = 1 := by
    rw [pow_succ, ha_frob, mul_comm, hac]
  have hexp : 2 ^ (m - 1) * (2 * a_cof) = q₁ + 1 := by
    conv_rhs => rw [ha, show m = (m - 1) + 1 by omega, pow_succ]
    ring
  change (a_el ^ (2 ^ (m - 1))) ^ (2 * a_cof) = 1
  rw [← pow_mul, hexp, ha_qp1]

private theorem plus_prime_pow_eq_one {m c_cof q₂ : ℕ} (hm : 3 ≤ m) (hq₂ : q₂.Prime)
    (hc : q₂ - 1 = 2 ^ (m + 1) * c_cof) (hc_pos : 0 < c_cof) (hmod3 : q₂ % 3 = 1) :
    ((⟨2, 1⟩ : QuadraticAlgebra (ZMod q₂) 3 0) ^ (2 ^ (m - 1))) ^ (2 * c_cof) = 1 := by
  have h2m_ge8 : 8 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hm
  have hq₂_gt3 : 3 < q₂ := by
    have hmul : 2 ^ (m + 1) * 1 ≤ 2 ^ (m + 1) * c_cof := Nat.mul_le_mul_left _ hc_pos
    have h16 : 16 ≤ 2 ^ (m + 1) := by rw [pow_succ]; omega
    omega
  have : Fact q₂.Prime := ⟨hq₂⟩
  have : Fact (2 < q₂) := ⟨by omega⟩
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hqzero : (q₂ : QuadraticAlgebra (ZMod q₂) 3 0) = 0 := by ext <;> simp
  have : CharP (QuadraticAlgebra (ZMod q₂) 3 0) q₂ :=
    (CharP.charP_iff_prime_eq_zero hq₂).mpr hqzero
  have h8m1 : 8 ∣ 2 ^ (m + 1) := ⟨2 ^ (m - 2), by
    conv_lhs => rw [show m + 1 = 3 + (m - 2) by omega, pow_add]
    rfl⟩
  have hq₂8 : q₂ % 8 = 1 ∨ q₂ % 8 = 7 := by
    obtain ⟨y, hy⟩ := h8m1.trans ⟨c_cof, hc⟩
    omega
  have hq₂4 : q₂ % 4 = 1 := by
    obtain ⟨y, hy⟩ := h8m1.trans ⟨c_cof, hc⟩
    omega
  obtain ⟨r, hr⟩ := (ZMod.exists_sq_eq_two_iff (p := q₂) (by omega)).mpr hq₂8
  have htwo_nz : (2 : ZMod q₂) ≠ 0 := by
    intro hz2
    have hd2 := (ZMod.natCast_eq_zero_iff 2 q₂).mp (by simpa using hz2)
    have hle := Nat.le_of_dvd (by decide) hd2
    omega
  have hr_nz : r ≠ 0 := by
    intro hr0
    rw [hr0, mul_zero] at hr
    exact htwo_nz hr
  have hrinv_sq : r⁻¹ * r⁻¹ * 2 = 1 := by
    rw [hr]
    calc
      r⁻¹ * r⁻¹ * (r * r) = (r⁻¹ * r) * (r⁻¹ * r) := by ring
      _ = 1 * 1 := by rw [inv_mul_cancel₀ hr_nz]
      _ = 1 := by ring
  let a_el : QuadraticAlgebra (ZMod q₂) 3 0 := ⟨2, 1⟩
  let c_el : QuadraticAlgebra (ZMod q₂) 3 0 := ⟨2, -1⟩
  let g_el : QuadraticAlgebra (ZMod q₂) 3 0 := ⟨0, 1⟩
  let C := algebraMap (ZMod q₂) (QuadraticAlgebra (ZMod q₂) 3 0)
  let w_el : QuadraticAlgebra (ZMod q₂) 3 0 := 1 + g_el
  let β : QuadraticAlgebra (ZMod q₂) 3 0 := C r⁻¹ * w_el
  have hac : a_el * c_el = 1 := by
    ext <;> norm_num [a_el, c_el, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  have hw2 : w_el ^ 2 = C 2 * a_el := by
    ext <;> simp [w_el, g_el, a_el, C, pow_two, QuadraticAlgebra.algebraMap_eq] <;> ring
  have hβ2 : β ^ 2 = a_el := by
    calc
      β ^ 2 = C r⁻¹ ^ 2 * w_el ^ 2 := by simp [β, mul_pow]
      _ = C (r⁻¹ * r⁻¹) * (C 2 * a_el) := by rw [pow_two, ← map_mul, hw2]
      _ = C (r⁻¹ * r⁻¹ * 2) * a_el := by rw [← mul_assoc, ← map_mul]
      _ = a_el := by rw [hrinv_sq, map_one, one_mul]
  have hβinv : β * (β * c_el) = 1 := by rw [← mul_assoc, ← pow_two, hβ2, hac]
  obtain ⟨uq, huq⟩ := hq₂.odd_of_ne_two (by omega)
  have huq_div : q₂ / 2 = uq := by omega
  have hthree : (3 : ZMod q₂) ≠ 0 := by
    intro hz3
    have hd3 := (ZMod.natCast_eq_zero_iff 3 q₂).mp (by simpa using hz3)
    have hle := Nat.le_of_dvd (by decide) hd3
    omega
  have hsq_q3 : IsSquare ((q₂ : ℕ) : ZMod 3) := isSquare_mod_three_of_mod_eq_one hmod3
  have hsq3 : IsSquare ((3 : ℕ) : ZMod q₂) :=
    (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := q₂) (q := 3) hq₂4 (by decide)).mpr hsq_q3
  have he3' : ((3 : ℕ) : ZMod q₂) ^ (q₂ / 2) = 1 :=
    (ZMod.euler_criterion q₂ (by simpa using hthree)).mp hsq3
  have he3 : (3 : ZMod q₂) ^ uq = 1 := by simpa [huq_div] using he3'
  have hg2 : g_el ^ 2 = C (3 : ZMod q₂) := by
    ext <;> norm_num [g_el, C, pow_two, QuadraticAlgebra.algebraMap_eq]
  have hgf : g_el ^ q₂ = g_el * C ((3 : ZMod q₂) ^ uq) := by
    calc
      g_el ^ q₂ = g_el ^ (2 * uq + 1) := congrArg (fun e : ℕ => g_el ^ e) huq
      _ = g_el * (g_el ^ 2) ^ uq := by rw [pow_succ', pow_mul]
      _ = g_el * C ((3 : ZMod q₂) ^ uq) := by rw [hg2, map_pow]
  have hw_frob : w_el ^ q₂ = w_el := by
    rw [show w_el = 1 + g_el from rfl, add_pow_char, one_pow, hgf, he3, map_one, mul_one]
  have hβ_frob : β ^ q₂ = β := by
    rw [show β = C r⁻¹ * w_el from rfl, mul_pow, ← map_pow, ZMod.pow_card, hw_frob]
  have hβ_qm1 : β ^ (q₂ - 1) = 1 := by
    calc
      β ^ (q₂ - 1) = (β ^ (q₂ - 1) * β) * (β * c_el) := by rw [mul_assoc, hβinv, mul_one]
      _ = β ^ q₂ * (β * c_el) := by rw [← pow_succ, Nat.sub_add_cancel hq₂.one_lt.le]
      _ = 1 := by rw [hβ_frob, hβinv]
  have ha_uq : a_el ^ uq = 1 := by
    rw [← hβ2, ← pow_mul, show 2 * uq = q₂ - 1 by omega, hβ_qm1]
  have hexp : 2 ^ (m - 1) * (2 * c_cof) = uq := by
    have h2uq : 2 * uq = 2 * (2 ^ m * c_cof) := by
      have hqm1 : 2 * uq = q₂ - 1 := by omega
      rw [hqm1, hc, pow_succ]
      ring
    have huq_eq : uq = 2 ^ m * c_cof := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h2uq
    conv_rhs => rw [huq_eq, show m = (m - 1) + 1 by omega, pow_succ]
    ring
  change (a_el ^ (2 ^ (m - 1))) ^ (2 * c_cof) = 1
  rw [← pow_mul, hexp, ha_uq]

private theorem semiprime_cofactor_bound {m a c g t : ℕ} (hm : 3 ≤ m) (hg_pos : 0 < g)
    (ha : g ≤ a) (hc : 3 * g ≤ c) (ht_id : t + 2 * c = 2 ^ (m + 1) * a * c + a) :
    6 * 2 ^ m * g ^ 2 - 5 * g ≤ t := by
  have h2m_ge8 : 8 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hm
  have hsub_ok : 5 * g ≤ 6 * 2 ^ m * g ^ 2 := by nlinarith
  zify [hsub_ok] at ht_id ha hc h2m_ge8 hg_pos ⊢
  have hp_succ : (2 : ℤ) ^ (m + 1) = 2 * (2 : ℤ) ^ m := by rw [pow_succ']
  rw [hp_succ] at ht_id
  have hprod_ge : ((a : ℤ) - (g : ℤ)) * ((c : ℤ) - 3 * (g : ℤ)) ≥ 0 :=
    mul_nonneg (by linarith) (by linarith)
  have h2m_c : 2 * (2 : ℤ) ^ m * (g : ℤ) * ((c : ℤ) - 3 * (g : ℤ)) ≥
      2 * ((c : ℤ) - 3 * (g : ℤ)) := by
    have h1 : (1 : ℤ) ≤ (2 : ℤ) ^ m * (g : ℤ) := by nlinarith
    nlinarith
  have h2m_a : 2 * (2 : ℤ) ^ m * ((a : ℤ) - (g : ℤ)) * (c : ℤ) ≥ 0 := by
    have h1 : (0 : ℤ) ≤ 2 * (2 : ℤ) ^ m * ((a : ℤ) - (g : ℤ)) := by nlinarith
    exact mul_nonneg h1 (by linarith)
  nlinarith

private theorem no_g_eq_one_le_seven {m q₁ q₂ : ℕ} (hm3 : 3 ≤ m) (hm7 : m ≤ 7)
    (hq₁ : q₁.Prime) (hq₂ : q₂.Prime)
    (hdvd₁ : 2 ^ m ∣ q₁ + 1) (hdvd₂ : 6 * 2 ^ m ∣ q₂ - 1)
    (hdvdP : ((q₁ * q₂ : ℕ) : ℤ) ∣ P (2 ^ (m - 2)) 4) : False := by
  have hP2 : P 2 4 = 14 := by norm_num [P]
  have hP4 : P 4 4 = 194 := by
    have h := P_two_mul_four 2
    norm_num [hP2] at h
    exact h
  have hP8 : P 8 4 = 37634 := by
    have h := P_two_mul_four 4
    norm_num [hP4] at h
    exact h
  have hP16 : P 16 4 = 1416317954 := by
    have h := P_two_mul_four 8
    norm_num [hP8] at h
    exact h
  have hP32 : P 32 4 = 2005956546822746114 := by
    have h := P_two_mul_four 16
    norm_num [hP16] at h
    exact h
  have hq₁_pos : 0 < q₁ + 1 := by omega
  have hq₂_gt1 : 1 < q₂ := hq₂.one_lt
  interval_cases m
  · norm_num at hdvd₁ hdvd₂ hdvdP
    rw [hP2] at hdvdP
    have h1 : 8 ≤ q₁ + 1 := Nat.le_of_dvd hq₁_pos hdvd₁
    have h2 : 48 ≤ q₂ - 1 := Nat.le_of_dvd (by omega) hdvd₂
    have hq₁_7 : 7 ≤ q₁ := by omega
    have hq₂_49 : 49 ≤ q₂ := by omega
    have hprod_ge : 343 ≤ q₁ * q₂ := by nlinarith
    have hd_nat : q₁ * q₂ ∣ 14 := Int.natCast_dvd_natCast.mp hdvdP
    have hle14 : q₁ * q₂ ≤ 14 := Nat.le_of_dvd (by decide) hd_nat
    omega
  · norm_num at hdvd₁ hdvd₂ hdvdP
    rw [hP4] at hdvdP
    have h1 : 16 ≤ q₁ + 1 := Nat.le_of_dvd hq₁_pos hdvd₁
    have h2 : 96 ≤ q₂ - 1 := Nat.le_of_dvd (by omega) hdvd₂
    have hq₁_15 : 15 ≤ q₁ := by omega
    have hq₂_97 : 97 ≤ q₂ := by omega
    have hprod_ge : 1455 ≤ q₁ * q₂ := by nlinarith
    have hd_nat : q₁ * q₂ ∣ 194 := Int.natCast_dvd_natCast.mp hdvdP
    have hle194 : q₁ * q₂ ≤ 194 := Nat.le_of_dvd (by decide) hd_nat
    omega
  · norm_num at hdvd₂ hdvdP
    rw [hP8] at hdvdP
    have h2 : 192 ≤ q₂ - 1 := Nat.le_of_dvd (by omega) hdvd₂
    have hd_nat : q₁ * q₂ ∣ 37634 := Int.natCast_dvd_natCast.mp hdvdP
    have hq₂_dvd : q₂ ∣ 2 ^ 1 * (31 ^ 1 * 607 ^ 1) := by
      have hq₂_prod : q₂ ∣ q₁ * q₂ := dvd_mul_left q₂ q₁
      simpa using hq₂_prod.trans hd_nat
    rcases prime_dvd_pow_mul hq₂ (by decide) hq₂_dvd with rfl | hq₂_dvd
    · omega
    rcases prime_dvd_pow_mul hq₂ (by decide) hq₂_dvd with rfl | hq₂_dvd
    · omega
    have hq₂_eq : q₂ = 607 := prime_dvd_prime_pow hq₂ (by norm_num) hq₂_dvd
    subst hq₂_eq
    norm_num at hdvd₂
  · norm_num at hdvd₁ hdvdP
    rw [hP16] at hdvdP
    have h1 : 64 ≤ q₁ + 1 := Nat.le_of_dvd hq₁_pos hdvd₁
    have hd_nat : q₁ * q₂ ∣ 1416317954 := Int.natCast_dvd_natCast.mp hdvdP
    have hq₁_dvd : q₁ ∣ 2 ^ 1 * 708158977 ^ 1 := by
      have hq₁_prod : q₁ ∣ q₁ * q₂ := dvd_mul_right q₁ q₂
      simpa using hq₁_prod.trans hd_nat
    rcases prime_dvd_pow_mul hq₁ (by decide) hq₁_dvd with rfl | hq₁_dvd
    · omega
    have hq₁_eq : q₁ = 708158977 := prime_dvd_prime_pow hq₁ prime_708158977 hq₁_dvd
    subst hq₁_eq
    norm_num at hdvd₁
  · norm_num at hdvd₂ hdvdP
    rw [hP32] at hdvdP
    have h2 : 768 ≤ q₂ - 1 := Nat.le_of_dvd (by omega) hdvd₂
    have hd_nat : q₁ * q₂ ∣ 2005956546822746114 := Int.natCast_dvd_natCast.mp hdvdP
    have hq₂_dvd : q₂ ∣ 2 ^ 1 * (127 ^ 1 * 7897466719774591 ^ 1) := by
      have hq₂_prod : q₂ ∣ q₁ * q₂ := dvd_mul_left q₂ q₁
      simpa using hq₂_prod.trans hd_nat
    rcases prime_dvd_pow_mul hq₂ (by decide) hq₂_dvd with rfl | hq₂_dvd
    · omega
    rcases prime_dvd_pow_mul hq₂ (by norm_num) hq₂_dvd with rfl | hq₂_dvd
    · omega
    have hq₂_eq : q₂ = 7897466719774591 :=
      prime_dvd_prime_pow hq₂ prime_7897466719774591 hq₂_dvd
    subst hq₂_eq
    norm_num at hdvd₂

end OMA.P_mo_308886_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_308886_R1_H2_R1.H1 := by
  dsimp only [OMA.R_mo_308886_R1_H2_R1.H1]
  intro m t q₁ q₂ hm3 ht ht3 hq₁ hq₂ hdvd₁ hndvd₁ hmod3₁ hdvd₂ hprod hpass
  let a := (q₁ + 1) / 2 ^ m
  let c := (q₂ - 1) / 2 ^ (m + 1)
  let g := Nat.gcd a c
  have h2m_pos : 0 < 2 ^ m := by positivity
  have ha_eq : q₁ + 1 = 2 ^ m * a := (Nat.mul_div_cancel' hdvd₁).symm
  have ha_pos : 0 < a := by
    by_contra! hz
    have hz0 : a = 0 := Nat.eq_zero_of_le_zero hz
    rw [hz0, mul_zero] at ha_eq
    omega
  have ha_odd : Odd a := by
    rw [Nat.odd_iff]
    by_contra! hev
    obtain ⟨b, hb⟩ : 2 ∣ a := ⟨a / 2, by omega⟩
    refine hndvd₁ ⟨b, ?_⟩
    rw [ha_eq, hb, pow_succ]
    ring
  have hdvd₂_2 : 2 ^ (m + 1) ∣ q₂ - 1 := by
    have hle : 2 ^ (m + 1) ∣ 6 * 2 ^ m := ⟨3, by rw [pow_succ]; ring⟩
    exact hle.trans hdvd₂
  have hc_eq : q₂ - 1 = 2 ^ (m + 1) * c := (Nat.mul_div_cancel' hdvd₂_2).symm
  have hc_pos : 0 < c := by
    have hq₂_gt1 : 1 < q₂ := hq₂.one_lt
    by_contra! hz
    have hz0 : c = 0 := Nat.eq_zero_of_le_zero hz
    rw [hz0, mul_zero] at hc_eq
    omega
  have hc_dvd3 : 3 ∣ c := by
    obtain ⟨c₀, hc₀⟩ := hdvd₂
    have hmul : 2 ^ (m + 1) * c = 2 ^ (m + 1) * (3 * c₀) := by
      rw [← hc_eq, hc₀, pow_succ]
      ring
    exact ⟨c₀, Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ (m + 1)) hmul⟩
  have hq₂_mod3 : q₂ % 3 = 1 := by
    have h3_qm1 : 3 ∣ q₂ - 1 := (show 3 ∣ 6 * 2 ^ m from ⟨2 * 2 ^ m, by ring⟩).trans hdvd₂
    obtain ⟨y, hy⟩ := h3_qm1
    have hq₂_gt1 : 1 ≤ q₂ := hq₂.pos
    omega
  have ht_pos : 0 < t := by
    obtain ⟨rt, hrt⟩ := ht
    omega
  have ht_id : t + 2 * c = 2 ^ (m + 1) * a * c + a := by
    have hq₁Z : (q₁ : ℤ) = (2 : ℤ) ^ m * (a : ℤ) - 1 := by
      have h : (q₁ : ℤ) + 1 = (2 : ℤ) ^ m * (a : ℤ) := by exact_mod_cast ha_eq
      linarith
    have hq₂Z : (q₂ : ℤ) = 2 * (2 : ℤ) ^ m * (c : ℤ) + 1 := by
      have h1 : ((q₂ - 1 : ℕ) : ℤ) = ((2 ^ (m + 1) * c : ℕ) : ℤ) := congrArg Nat.cast hc_eq
      rw [Nat.cast_sub hq₂.pos] at h1
      have h2 : (q₂ : ℤ) - 1 = 2 * (2 : ℤ) ^ m * (c : ℤ) := by
        push_cast at h1
        rw [pow_succ'] at h1
        exact h1
      linarith
    have hprodZ : (q₁ : ℤ) * (q₂ : ℤ) = (2 : ℤ) ^ m * (t : ℤ) - 1 := by
      have h1 : 1 ≤ 2 ^ m * t := by
        have hm1 : 2 ^ m * 1 ≤ 2 ^ m * t := Nat.mul_le_mul_left (2 ^ m) ht_pos
        omega
      have h : ((q₁ * q₂ : ℕ) : ℤ) = ((2 ^ m * t - 1 : ℕ) : ℤ) := congrArg Nat.cast hprod
      rw [Nat.cast_sub h1] at h
      push_cast at h
      exact h
    have hmulZ : (2 : ℤ) ^ m * ((t : ℤ) + 2 * (c : ℤ)) =
        (2 : ℤ) ^ m * (2 * (2 : ℤ) ^ m * (a : ℤ) * (c : ℤ) + (a : ℤ)) := by
      rw [hq₁Z, hq₂Z] at hprodZ
      linear_combination -hprodZ
    have hmul : 2 ^ m * (t + 2 * c) = 2 ^ m * (2 ^ (m + 1) * a * c + a) := by
      have hmulZ' : (((2 ^ m * (t + 2 * c) : ℕ) : ℤ)) =
          (((2 ^ m * (2 ^ (m + 1) * a * c + a) : ℕ) : ℤ)) := by
        push_cast
        rw [pow_succ']
        exact hmulZ
      exact Int.ofNat.inj hmulZ'
    exact Nat.eq_of_mul_eq_mul_left h2m_pos hmul
  have hg_dvd_a : g ∣ a := Nat.gcd_dvd_left a c
  have hg_dvd_c : g ∣ c := Nat.gcd_dvd_right a c
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left c ha_pos
  have hg_odd : Odd g := by
    rw [Nat.odd_iff]
    obtain ⟨ka, hka⟩ := hg_dvd_a
    rw [Nat.odd_iff] at ha_odd
    by_contra! hev
    have hg2 : g % 2 = 0 := by omega
    rw [hka, Nat.mul_mod, hg2, zero_mul] at ha_odd
    omega
  have hgt : g ∣ t := by
    have hd_rhs : g ∣ 2 ^ (m + 1) * a * c + a := by
      apply Nat.dvd_add
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hg_dvd_a _) _
      · exact hg_dvd_a
    rw [← ht_id] at hd_rhs
    exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hg_dvd_c 2)).mpr hd_rhs
  have hg3 : ¬ 3 ∣ g := fun hd => ht3 (hd.trans hgt)
  have hgcd_at : Nat.gcd a t = g := by
    apply Nat.dvd_antisymm
    · let d := Nat.gcd a t
      have hda : d ∣ a := Nat.gcd_dvd_left a t
      have hdt : d ∣ t := Nat.gcd_dvd_right a t
      have hd_rhs : d ∣ 2 ^ (m + 1) * a * c + a :=
        Nat.dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hda _) _) hda
      rw [← ht_id] at hd_rhs
      have hd_2c : d ∣ 2 * c := (Nat.dvd_add_iff_right hdt).mpr hd_rhs
      have hd_odd : Odd d := by
        rw [Nat.odd_iff]
        obtain ⟨kd, hkd⟩ := hda
        have ha_m2 : a % 2 = 1 := Nat.odd_iff.mp ha_odd
        by_contra! hev
        have hd2 : d % 2 = 0 := by omega
        rw [hkd, Nat.mul_mod, hd2, zero_mul] at ha_m2
        omega
      have hcop2 : Nat.Coprime d 2 := Nat.coprime_two_right.mpr hd_odd
      have hdc : d ∣ c := hcop2.dvd_of_dvd_mul_left hd_2c
      exact Nat.dvd_gcd hda hdc
    · exact Nat.dvd_gcd hg_dvd_a hgt
  have hgcd_ct : Nat.gcd c t = g := by
    apply Nat.dvd_antisymm
    · let d := Nat.gcd c t
      have hdc : d ∣ c := Nat.gcd_dvd_left c t
      have hdt : d ∣ t := Nat.gcd_dvd_right c t
      have hd_lhs : d ∣ t + 2 * c := Nat.dvd_add hdt (dvd_mul_of_dvd_right hdc 2)
      rw [ht_id] at hd_lhs
      have hda : d ∣ a :=
        (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hdc (2 ^ (m + 1) * a))).mpr hd_lhs
      exact Nat.dvd_gcd hda hdc
    · exact Nat.dvd_gcd hg_dvd_c hgt
  have hg_lo : 6 * 2 ^ m * g ^ 2 - 5 * g ≤ t := by
    have hcop3g : Nat.Coprime 3 g := (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr hg3
    have h3g_c : 3 * g ∣ c := hcop3g.mul_dvd_of_dvd_of_dvd hc_dvd3 hg_dvd_c
    exact OMA.P_mo_308886_R1_H2_R1_H1.semiprime_cofactor_bound hm3 hg_pos
      (Nat.le_of_dvd ha_pos hg_dvd_a) (Nat.le_of_dvd hc_pos h3g_c) ht_id
  have hpass_q₁ : (q₁ : ℤ) ∣ OMA.S_mo_308886.P (2 ^ (m - 2) * t) 4 :=
    (Int.natCast_dvd_natCast.mpr (dvd_mul_right q₁ q₂)).trans hpass
  have hpass_q₂ : (q₂ : ℤ) ∣ OMA.S_mo_308886.P (2 ^ (m - 2) * t) 4 :=
    (Int.natCast_dvd_natCast.mpr (dvd_mul_left q₂ q₁)).trans hpass
  have hdvd_g_q₁ : (q₁ : ℤ) ∣ OMA.S_mo_308886.P (2 ^ (m - 2) * g) 4 :=
    OMA.P_mo_308886_R1_H2_R1_H1.dvd_P_compressed hm3 ht hgt hgcd_at hq₁ hpass_q₁
      (OMA.P_mo_308886_R1_H2_R1_H1.minus_prime_pow_eq_one hm3 hq₁ ha_eq ha_pos hmod3₁)
  have hdvd_g_q₂ : (q₂ : ℤ) ∣ OMA.S_mo_308886.P (2 ^ (m - 2) * g) 4 :=
    OMA.P_mo_308886_R1_H2_R1_H1.dvd_P_compressed hm3 ht hgt hgcd_ct hq₂ hpass_q₂
      (OMA.P_mo_308886_R1_H2_R1_H1.plus_prime_pow_eq_one hm3 hq₂ hc_eq hc_pos hq₂_mod3)
  have hq₁_ne_q₂ : q₁ ≠ q₂ := by
    intro heq
    subst heq
    have h8 : 8 ∣ 2 ^ m := ⟨2 ^ (m - 3), by
      conv_lhs => rw [show m = 3 + (m - 3) by omega, pow_add]
      rfl⟩
    obtain ⟨y1, hy1⟩ := h8.trans hdvd₁
    have h8_6 : 8 ∣ 6 * 2 ^ m := dvd_mul_of_dvd_right h8 6
    obtain ⟨y2, hy2⟩ := h8_6.trans hdvd₂
    omega
  have hcop_q : Nat.Coprime q₁ q₂ := (Nat.coprime_primes hq₁ hq₂).mpr hq₁_ne_q₂
  have hdvd_g_prod : ((q₁ * q₂ : ℕ) : ℤ) ∣ OMA.S_mo_308886.P (2 ^ (m - 2) * g) 4 := by
    have hcopZ : IsCoprime (q₁ : ℤ) (q₂ : ℤ) := hcop_q.isCoprime
    simpa [Nat.cast_mul] using hcopZ.mul_dvd hdvd_g_q₁ hdvd_g_q₂
  have hg_m7 : m ≤ 7 → 5 ≤ g := by
    intro hm7
    by_contra! hlt5
    have hg1 : g = 1 := by
      have hodd : g % 2 = 1 := Nat.odd_iff.mp hg_odd
      omega
    have hdvd1 : ((q₁ * q₂ : ℕ) : ℤ) ∣ OMA.S_mo_308886.P (2 ^ (m - 2)) 4 := by
      simpa [hg1] using hdvd_g_prod
    exact OMA.P_mo_308886_R1_H2_R1_H1.no_g_eq_one_le_seven hm3 hm7 hq₁ hq₂ hdvd₁ hdvd₂ hdvd1
  exact ⟨hg_odd, hg3, hgt, hg_lo, hg_m7, hdvd_g_prod⟩
