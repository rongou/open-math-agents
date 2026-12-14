import OMAStatements.S_oeis_a307865
import Mathlib.NumberTheory.ArithmeticFunction.Carmichael

/- Thomas Ordowski, OEIS A307865. Statement #22499, original project proof #22710.
   The OEIS entry also cites Adamczewski, arXiv:2608.11941, Appendix A.
   For an odd composite N coprime to 2k, if every unit has kth power ±1,
   every unit actually has kth power 1. A squared prime factor of N would
   divide the group exponent, hence 2k. On two coprime factors, a unit
   supported on just one factor has positive sign on the other. -/

open ArithmeticFunction

private theorem positiveSigns {N k : ℕ} (odd : Odd N) (large : 1 < N)
    (composite : ¬ N.Prime) (cop : N.Coprime (2*k))
    (sign : ∀ x : ZMod N, IsUnit x → x^k = 1 ∨ x^k = -1)
    (x : ZMod N) (hx : IsUnit x) : x^k = 1 := by
  have exponentDvd : carmichael N ∣ 2*k := by
    rw [carmichael_eq_exponent (by omega), Monoid.exponent_dvd_iff_forall_pow_eq_one]
    intro u
    apply Units.ext
    change (u : ZMod N) ^ (2*k) = 1
    rw [mul_comm, pow_mul]
    rcases sign u u.isUnit with h | h <;> simp [h]
  let p := N.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  obtain ⟨m, hm⟩ := Nat.minFac_dvd N
  change N = p*m at hm
  have hod := Nat.odd_mul.mp (hm ▸ odd)
  have hp2 : 2 < p := by have := hp.two_le; obtain ⟨t, ht⟩ := hod.1; omega
  have hm2 : 2 < m := by
    have hn : m ≠ 1 := by rintro rfl; simp_all
    obtain ⟨t, ht⟩ := hod.2
    omega
  have hpm : p.Coprime m := by
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    have hd : p^2 ∣ N := by rw [hm, sq]; exact Nat.mul_dvd_mul_left p h
    have primePowerDvd := (carmichael_dvd hd).trans exponentDvd
    rw [carmichael_pow_of_prime_ne_two 2 hp (by omega), Nat.totient_prime_pow_succ hp 1,
      pow_one] at primePowerDvd
    have h := Nat.dvd_gcd (Nat.minFac_dvd N) ((dvd_mul_right p _).trans primePowerDvd)
    rw [cop.gcd_eq_one] at h
    exact hp.not_dvd_one h
  let e := (ZMod.ringEquivCongr hm).trans (ZMod.chineseRemainder hpm)
  have : Fact (2 < p) := ⟨hp2⟩
  have : Fact (2 < m) := ⟨hm2⟩
  let y : ZMod p × ZMod m := ((e x).1, 1)
  have hy : IsUnit y := Prod.isUnit_iff.mpr ⟨(Prod.isUnit_iff.mp (hx.map e)).1, isUnit_one⟩
  have left : (e x).1 ^ k = 1 := by
    rcases sign (e.symm y) (hy.map e.symm) with h | h
    · simpa [y] using congrArg Prod.fst (congrArg e h)
    · have bad := congrArg Prod.snd (congrArg e h)
      exact False.elim (ZMod.neg_one_ne_one (n := m) (by simpa [y] using bad.symm))
  rcases sign x hx with h | h
  · exact h
  · have bad := congrArg Prod.fst (congrArg e h)
    exact False.elim (ZMod.neg_one_ne_one (n := p) (by simpa [left] using bad.symm))

open OMA.S_oeis_a307865 in
theorem OMA.solution : type_of% @OMA.S_oeis_a307865.main := by
  rintro n ⟨odd, large, composite, signs⟩
  have : Fact (2 < 2*n+1) := ⟨by omega⟩
  rw [show (2*n+1-1)/2 = n by omega] at signs
  have pos := positiveSigns odd large composite (k := n) (by simp [Nat.coprime_comm])
  have allSigns (x : ZMod (2*n+1)) (hx : IsUnit x) : x^n = 1 ∨ x^n = -1 := by
    have h := signs x.val ((ZMod.isUnit_iff_coprime ..).mp (by simpa using hx))
    simpa using h
  rw [a, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro b _ hb
  have hu : IsUnit ((b : ZMod (2*n+1))^n) := hb ▸ isUnit_one.neg
  exact ZMod.neg_one_ne_one (hb.symm.trans (pos allSigns _ ((isUnit_pow_iff (by omega : n ≠ 0)).mp hu)))
