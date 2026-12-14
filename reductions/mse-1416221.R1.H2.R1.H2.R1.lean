import OMAReductions.R_mse_1416221_R1_H2_R1

/-!
# Reciprocal cofactor tests for semiprime Mersenne candidates

Reix proposed the trace test in https://math.stackexchange.com/questions/1416221.
The reduction in PR #35535 proves the prime-power order criterion used here.
Quadratic reciprocity forces every passing semiprime to have factors congruent to 1 and 7
modulo 24. At each prime factor the two trace candidates become two specific powers of
three with exponents determined by the complementary factor. The local order restriction
also removes the full two-part from the Fermat exponent. A positive-branch factor bound further restricts both residual cases.
-/

namespace ReixReciprocity
/-- Prime moduli form the exponent-one case of the prime-power criterion in PR #35535. -/
theorem localPowers {q r : ℕ} (hq : q.Prime) (hq2 : 2 < q) [Fact r.Prime]
    (hd : r ∣ mersenne q)
    (h : OMA.S_mse_1416221.S q (q - 1) = OMA.S_mse_1416221.S q 0) :
    (9 : ZMod r) ^ (2^(q-1) - 1) = 1 ∨ (9 : ZMod r) ^ (2^(q-1) + 1) = 1 := by
  have o := (ReixLocal.seed_return_iff q hq hq2).mp h r 1 Fact.out (by simpa using hd)
  rw [pow_one] at o
  simpa only [orderOf_dvd_iff_pow_eq_one] using o

private theorem notSquareTwoModThree : ¬ IsSquare (2 : ZMod 3) := by decide

private theorem square_of_odd_ninth_power {r L : ℕ} [Fact r.Prime] (hr : r % 4 = 1)
    (hL : Odd L) (h : (9 : ZMod r)^L = 1) : IsSquare (3 : ZMod r) := by
  have ht : ((3 : ZMod r)^L - 1) * (3^L + 1) = 0 := by
    calc
      _ = ((3 : ZMod r)^L)^2 - 1 := by ring
      _ = (9 : ZMod r)^L - 1 := by rw [← pow_mul, Nat.mul_comm L 2, pow_mul]; norm_num
      _ = 0 := by rw [h, sub_self]
  obtain ⟨j, hj⟩ := hL
  have hs : ((3 : ZMod r)^(j+1))^2 = 3^L * 3 := by
    rw [← pow_mul, ← pow_succ, hj]
    congr 1
    omega
  rcases mul_eq_zero.mp ht with hp | hm
  · have he : (3 : ZMod r)^L = 1 := sub_eq_zero.mp hp
    exact ⟨3^(j+1), by simpa [he, pow_two] using hs.symm⟩
  · have he : (3 : ZMod r)^L = -1 := eq_neg_of_add_eq_zero_left hm
    obtain ⟨a, ha⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := r)).2 (by omega)
    refine ⟨a * 3^(j+1), ?_⟩
    calc
      (3 : ZMod r) = (-1) * ((3^L) * 3) := by rw [he]; ring
      _ = (a * a) * ((3^(j+1))^2) := by rw [← ha, hs]
      _ = _ := by ring

/-- Every prime divisor congruent to five modulo twelve prevents a return to the seed. -/
theorem primeFactorObstruction {q r : ℕ} (hq : q.Prime) (hq2 : 2 < q) [Fact r.Prime]
    (hd : r ∣ mersenne q) (hr : r % 12 = 5) :
    OMA.S_mse_1416221.S q (q - 1) ≠ OMA.S_mse_1416221.S q 0 := by
  intro h
  have hev : Even (2^(q-1) : ℕ) := by
    exact even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
  have hepos : 0 < (2 ^ (q-1) : ℕ) := by positivity
  have h3sq : IsSquare (3 : ZMod r) := by
    rcases localPowers hq hq2 hd h with h1 | h2
    · apply square_of_odd_ninth_power (by omega : r%4=1) _ h1
      obtain ⟨a, ha⟩ := hev
      exact ⟨a-1, by omega⟩
    · apply square_of_odd_ninth_power (by omega : r%4=1) _ h2
      obtain ⟨a, ha⟩ := hev
      exact ⟨a, by omega⟩
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hsq := (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := r) (q := 3)
    (by omega) (by decide)).1 h3sq
  have hr3 : (r : ZMod 3) = 2 := by
    exact (ZMod.natCast_eq_natCast_iff' r 2 3).mpr (by omega)
  rw [hr3] at hsq
  exact notSquareTwoModThree hsq


private theorem twoSquare {q r : ℕ} (hq : q.Prime) (hq2 : 2 < q) [Fact r.Prime]
    (hd : r ∣ mersenne q) : IsSquare (2 : ZMod r) := by
  have hz := (ZMod.natCast_eq_zero_iff ..).2 hd
  have eq := congrArg (fun n : ℕ => (n : ZMod r)) (succ_mersenne q)
  push_cast at eq
  have hpow : (2 : ZMod r)^q = 1 := by simpa [hz] using eq.symm
  obtain ⟨j,hj⟩ := hq.odd_of_ne_two (by omega)
  refine ⟨2^(j+1), ?_⟩
  rw [← pow_two, ← pow_mul, show (j+1)*2=q+1 by omega, pow_succ, hpow, one_mul]

private theorem mersenneMod24 {q : ℕ} (hq : q.Prime) (hq2 : 2 < q) : mersenne q % 24 = 7 := by
  have h8 : 8 ∣ 2^q := by
    change 2^3 ∣ 2^q
    exact pow_dvd_pow 2 (by omega)
  have hm := succ_mersenne q
  have h3 := mersenne_mod_three (hq.odd_of_ne_two (by omega)) hq2
  omega

/-- A passing semiprime has one prime factor in each of two specific classes modulo 24. -/
theorem semiprimeResidues {q r s : ℕ} (hq : q.Prime) (hq2 : 2 < q) (hr : r.Prime)
    (hs : s.Prime) (hm : mersenne q = r*s)
    (h : OMA.S_mse_1416221.S q (q - 1) = OMA.S_mse_1416221.S q 0) :
    (r%24=1 ∧ s%24=7) ∨ (s%24=1 ∧ r%24=7) := by
  have res (p : ℕ) (hp : p.Prime) (hd : p ∣ mersenne q) :
      (p%8=1 ∨ p%8=7) ∧ p%12≠5 := by
    haveI : Fact p.Prime := ⟨hp⟩
    have hnot2 : p ≠ 2 := by
      rintro rfl
      obtain ⟨k, hk⟩ := (mersenne_odd.mpr hq.ne_zero)
      omega
    exact ⟨(ZMod.exists_sq_eq_two_iff hnot2).1 (twoSquare hq hq2 hd),
      fun h5 => primeFactorObstruction hq hq2 hd h5 h⟩
  obtain ⟨hr8,hr12⟩ := res r hr (hm ▸ dvd_mul_right r s)
  obtain ⟨hs8,hs12⟩ := res s hs (hm ▸ dvd_mul_left s r)
  have hprod : (r%24 * (s%24))%24 = 7 := by
    rw [← Nat.mul_mod, ← hm]
    exact mersenneMod24 hq hq2
  have table : ∀ a b : Fin 24, (a.val%8=1 ∨ a.val%8=7) → a.val%12≠5 →
      (b.val%8=1 ∨ b.val%8=7) → b.val%12≠5 → (a.val*b.val)%24=7 →
      (a.val=1 ∧ b.val=7) ∨ (b.val=1 ∧ a.val=7) := by decide
  exact table ⟨r%24, Nat.mod_lt _ (by decide)⟩ ⟨s%24, Nat.mod_lt _ (by decide)⟩
    (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) hprod

/-- In a prime factor field, both original seed exponents become base-three powers of the complementary factor. -/
theorem cofactorIdentities {q p c : ℕ} (hq : q.Prime) (hq2 : 2 < q) (hp : p.Prime)
    (hc : 0 < c) (hm : mersenne q = p*c) :
    (9 : ZMod p)^(2^(q-1)-1) = (3 : ZMod p)^(c-1) ∧
    (9 : ZMod p)^(2^(q-1)+1) = (3 : ZMod p)^(c+3) := by
  haveI : Fact p.Prime := ⟨hp⟩
  let E : ℕ := 2^(q-1)
  have he : 1 < E := Nat.one_lt_pow (by omega : q-1 ≠ 0) (by decide)
  have hex : E*2 = p*c+1 := by
    calc
      E*2 = 2^q := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ q)]
      _ = p*c+1 := by rw [← succ_mersenne, hm]
  have hthree : (3 : ZMod p) ≠ 0 := by
    intro hz
    have hd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).1 (by simpa using hz)
    rcases (Nat.dvd_prime Nat.prime_three).1 hd with hp1 | rfl
    · exact hp.ne_one hp1
    · have hmod := mersenne_mod_three (hq.odd_of_ne_two (by omega)) hq2
      rw [hm, Nat.mul_mod_right] at hmod
      contradiction
  have red : (3 : ZMod p)^(p*c) = 3^c := by rw [pow_mul, ZMod.pow_card]
  have h9 : (9 : ZMod p) = 3^2 := by norm_num
  constructor
  · change (9 : ZMod p)^(E-1) = 3^(c-1)
    apply mul_right_cancel₀ hthree
    calc
      (9 : ZMod p)^(E-1) * 3 = 3^(2*(E-1)+1) := by rw [h9, ← pow_mul, pow_succ]
      _ = 3^(p*c) := by congr 1; omega
      _ = 3^c := red
      _ = 3^(c-1)*3 := by rw [← pow_succ, Nat.sub_add_cancel hc]
  · change (9 : ZMod p)^(E+1) = 3^(c+3)
    calc
      (9 : ZMod p)^(E+1) = 3^(2*(E+1)) := by rw [h9, ← pow_mul]
      _ = 3^(p*c+3) := by congr 1; omega
      _ = 3^(c+3) := by rw [pow_add, pow_add, red]

/-- Every passing candidate satisfies one of two base-three tests for each complementary factor. -/
theorem reciprocal {q p c : ℕ} (hq : q.Prime) (hq2 : 2 < q) (hp : p.Prime)
    (hc : 0 < c) (hm : mersenne q = p*c)
    (h : OMA.S_mse_1416221.S q (q-1) = OMA.S_mse_1416221.S q 0) :
    (3 : ZMod p)^(c-1) = 1 ∨ (3 : ZMod p)^(c+3) = 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨h1,h2⟩ := cofactorIdentities hq hq2 hp hc hm
  rcases localPowers (r := p) hq hq2 (hm ▸ dvd_mul_right p c) h with hm1 | hp1
  · exact Or.inl (h1.symm.trans hm1)
  · exact Or.inr (h2.symm.trans hp1)

/-- Every power of two dividing p-1 may be cancelled in the local Fermat exponent. -/
theorem strippedOrder {q p : ℕ} (hq : q.Prime) (hq2 : 2 < q) (hp : p.Prime)
    (hd : p ∣ mersenne q)
    (h : OMA.S_mse_1416221.S q (q-1) = OMA.S_mse_1416221.S q 0)
    (j : ℕ) (hj : 2^j ∣ p-1) : (9 : ZMod p)^((p-1)/2^j) = 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hlocal := localPowers hq hq2 hd h
  have hgt : 1 < (2 : ℕ)^(q-1) := Nat.one_lt_pow (by omega : q-1 ≠ 0) (by decide)
  have hev : Even (2^(q-1) : ℕ) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
  obtain ⟨k,hk⟩ := hev
  have hnine : (9 : ZMod p) ≠ 0 := by
    intro hz
    rcases hlocal with h1 | h2
    · simpa [hz, zero_pow (by omega : 2^(q-1)-1 ≠ 0)] using h1
    · simpa [hz] using h2
  have hodd : ¬ 2 ∣ orderOf (9 : ZMod p) := by
    intro h2
    rcases hlocal with hminus | hplus
    · have := h2.trans (orderOf_dvd_of_pow_eq_one hminus)
      omega
    · have := h2.trans (orderOf_dvd_of_pow_eq_one hplus)
      omega
  have hco : (orderOf (9 : ZMod p)).Coprime (2^j) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hodd).symm.pow_right j
  apply orderOf_dvd_iff_pow_eq_one.mp
  apply hco.dvd_mul_left.mp
  rw [Nat.mul_div_cancel' hj]
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hnine)

end ReixReciprocity

namespace OMA.R_mse_1416221_R1_H2_R1_H2_R1

/-- A passing non-Fermat candidate contains a large prime factor whose group order
    has a second prime factor on the positive-exponent branch. -/
def H1 : Prop := ∀ q : ℕ, q.Prime → 2 < q → ¬ (mersenne q ∣ 3^(mersenne q-1)-1) →
    OMA.S_mse_1416221.S q (q-1) = OMA.S_mse_1416221.S q 0 →
    ∃ p l : ℕ, p.Prime ∧ p ∣ mersenne q ∧ l.Prime ∧ l ∣ 2^(q-1)+1 ∧ l ≠ q ∧
      2*(q*l) ∣ p-1 ∧ ∀ a : ℕ, 2^a ∣ q-1 →
        2^(a+1) ∣ l-1 ∧ 2*(q*(2^(a+1)+1)) < p

/-- For semiprimes surviving the residue and two-adic tests, at least one of the two
    reciprocal prime-field tests must fail in the non-Fermat branch. -/
def H2 : Prop := ∀ q p r : ℕ, q.Prime → 2 < q → p.Prime → r.Prime → mersenne q = p*r →
    p%24=1 → r%24=7 → ¬ (mersenne q ∣ 3^(mersenne q-1)-1) →
    (∃ t l : ℕ, t.Prime ∧ t ∣ mersenne q ∧ l.Prime ∧ l ∣ 2^(q-1)+1 ∧ l ≠ q ∧
      2*(q*l) ∣ t-1 ∧ ∀ a : ℕ, 2^a ∣ q-1 →
        2^(a+1) ∣ l-1 ∧ 2*(q*(2^(a+1)+1)) < t) →
    (∀ j : ℕ, 2^j ∣ p-1 → (9 : ZMod p)^((p-1)/2^j)=1) →
    ((3 : ZMod p)^(r-1) ≠ 1 ∧ (3 : ZMod p)^(r+3) ≠ 1) ∨
    ((3 : ZMod r)^(p-1) ≠ 1 ∧ (3 : ZMod r)^(p+3) ≠ 1)

/-- The remaining branch contains no semiprimes. Every prime divisor passes the two-adic
    and complementary-factor tests. Prime powers still retain the parent's lifting condition. -/
def H3 : Prop := ∀ q : ℕ, q.Prime → 2 < q →
    (¬ ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ mersenne q=p*r) →
    ¬ (mersenne q ∣ 3^(mersenne q-1)-1) →
    (∃ p l : ℕ, p.Prime ∧ p ∣ mersenne q ∧ l.Prime ∧ l ∣ 2^(q-1)+1 ∧ l ≠ q ∧
      2*(q*l) ∣ p-1 ∧ ∀ a : ℕ, 2^a ∣ q-1 →
        2^(a+1) ∣ l-1 ∧ 2*(q*(2^(a+1)+1)) < p) →
    (∀ p e : ℕ, p.Prime → 3 < p → p^(e+1) ∣ mersenne q → p^(e+1) ∣ 9^(p-1)-1) →
    (∀ p c : ℕ, p.Prime → 0<c → mersenne q=p*c → p%12 ≠ 5 ∧
      ((3 : ZMod p)^(c-1)=1 ∨ (3 : ZMod p)^(c+3)=1) ∧
      ∀ j : ℕ, 2^j ∣ p-1 → (9 : ZMod p)^((p-1)/2^j)=1) →
    ∃ p e : ℕ, p.Prime ∧ p^e ∣ mersenne q ∧
      ¬ (orderOf (9 : ZMod (p^e)) ∣ 2^(q-1)-1) ∧
      ¬ (orderOf (9 : ZMod (p^e)) ∣ 2^(q-1)+1)

theorem main : H1 → H2 → H3 → OMA.R_mse_1416221_R1_H2_R1.H2 := by
  intro bound semiprime other q hq hq2 hf hlift
  by_contra noWitness
  have ret : OMA.S_mse_1416221.S q (q-1) = OMA.S_mse_1416221.S q 0 := by
    apply (ReixLocal.seed_return_iff q hq hq2).2
    intro p e hp hd
    by_contra! h
    exact noWitness ⟨p,e,hp,hd,h.1,h.2⟩
  have localCheck (p c : ℕ) (hp : p.Prime) (hc : 0<c) (hm : mersenne q=p*c) :
      p%12 ≠ 5 ∧ ((3 : ZMod p)^(c-1)=1 ∨ (3 : ZMod p)^(c+3)=1) ∧
      ∀ j : ℕ, 2^j ∣ p-1 → (9 : ZMod p)^((p-1)/2^j)=1 := by
    haveI : Fact p.Prime := ⟨hp⟩
    have hd : p ∣ mersenne q := hm ▸ dvd_mul_right p c
    exact ⟨fun h5 => ReixReciprocity.primeFactorObstruction hq hq2 hd h5 ret,
      ReixReciprocity.reciprocal hq hq2 hp hc hm ret,
      ReixReciprocity.strippedOrder hq hq2 hp hd ret⟩
  by_cases hsemi : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ mersenne q=p*r
  · obtain ⟨u,v,hu,hv,hprod⟩ := hsemi
    obtain ⟨p,r,hp,hr,hm,hp24,hr24⟩ :
        ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ mersenne q=p*r ∧ p%24=1 ∧ r%24=7 := by
      rcases ReixReciprocity.semiprimeResidues hq hq2 hu hv hprod ret with a | a
      · exact ⟨u,v,hu,hv,hprod,a.1,a.2⟩
      · exact ⟨v,u,hv,hu,hprod.trans (Nat.mul_comm _ _),a.1,a.2⟩
    have hcp := localCheck p r hp hr.pos hm
    have hcr := localCheck r p hr hp.pos (hm.trans (Nat.mul_comm _ _))
    rcases semiprime q p r hq hq2 hp hr hm hp24 hr24 hf (bound q hq hq2 hf ret) hcp.2.2 with bad | bad
    · exact hcp.2.1.elim bad.1 bad.2
    · exact hcr.2.1.elim bad.1 bad.2
  · exact noWitness (other q hq hq2 hsemi hf (bound q hq hq2 hf ret) hlift localCheck)

end OMA.R_mse_1416221_R1_H2_R1_H2_R1
