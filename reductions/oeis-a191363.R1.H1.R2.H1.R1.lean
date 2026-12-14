import OMAReductions.R_oeis_a191363_R1_H1_R2
import Mathlib.NumberTheory.SumTwoSquares

-- Credit: @k-karthik-pai
namespace OMA.R_oeis_a191363_R1_H1_R2_H1_R1

open ArithmeticFunction

private theorem geom {q : ℕ} (hq : 1 ≤ q) (e : ℕ) :
    (q-1)*(∑ i ∈ Finset.range (e+1), q^i)+1 = q*q^e := by
  have pred : q-1+1 = q := by omega
  induction e with
  | zero => simpa using pred
  | succ e ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, add_assoc, add_comm ((q-1)*q^(e+1)),
      ← add_assoc, ih, pow_succ]
    nlinarith only [congrArg (fun v : ℕ => v*(q*q^e)) pred]

private theorem primePowerExcluded {m p : ℕ} (hm : 1 < m) (ho : Odd m)
    (hp : p.Prime) (hpo : Odd p) (cop : p.Coprime m)
    (eq : (p+1)*sigma 1 m+2 = 2*(p*m)) :
    ¬ ∃ q e : ℕ, q.Prime ∧ 0 < e ∧ m = q^e := by
  rintro ⟨q,e,hq,he,rep⟩
  have qd : q ∣ m := rep ▸ dvd_pow_self q he.ne'
  have po := Nat.odd_iff.mp hpo
  have qo := Nat.odd_iff.mp (hq.odd_of_ne_two fun h => ho.not_two_dvd_nat (h ▸ qd))
  have p3 : 3 ≤ p := by have := hp.two_le; omega
  have q3 : 3 ≤ q := by have := hq.two_le; omega
  have ne : p ≠ q := fun same => (hp.coprime_iff_not_dvd.mp cop) (same ▸ qd)
  have g : (q-1)*sigma 1 m+1 = q*m := by
    rw [rep, sigma_one_apply_prime_pow hq]
    exact geom hq.pos e
  have bridge : (p+1)*(q*m)+2*(q-1) = (2*(p*m))*(q-1)+(p+1) := by
    nlinarith only [congrArg (fun x : ℕ => x*(q-1)) eq,
      congrArg (fun x : ℕ => (p+1)*x) g]
  clear eq g rep cop qd po qo
  obtain ⟨P,rfl⟩ := Nat.exists_eq_add_of_le p3
  obtain ⟨Q,rfl⟩ := Nat.exists_eq_add_of_le q3
  obtain ⟨M,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ m by omega)
  rw [show 3+Q-1 = Q+2 by omega] at bridge
  have zeros : (P*(Q+1))*(M+2)+2*Q*(M+1)+P = 0 := by nlinarith only [bridge]
  have pz : P = 0 := by omega
  have qz : Q = 0 := by
    have le := Nat.mul_le_mul_left (2*Q) (show 1 ≤ M+1 by omega)
    rw [mul_one] at le
    omega
  exact ne (by omega)

private theorem geomParity {q : ℕ} (odd : Odd q) (e : ℕ) :
    (∑ i ∈ Finset.range e, q^i) % 2 = e % 2 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.odd_iff.mp (show Odd (q^e) from odd.pow)]
    omega

private theorem squareOfOddSigma {m : ℕ} (hm : m ≠ 0) (odd : Odd m)
    (hs : Odd (sigma 1 m)) : IsSquare m := by
  have evenPower (q : ℕ) (hq : q ∈ m.primeFactors) : m.factorization q % 2 = 0 := by
    obtain ⟨prim,dvd,_⟩ := Nat.mem_primeFactors.mp hq
    have qo : Odd q := prim.odd_of_ne_two fun e => odd.not_two_dvd_nat (e ▸ dvd)
    have dvdSigma : (∑ i ∈ Finset.range (m.factorization q+1), q^i) ∣ sigma 1 m := by
      rw [sigma_one_apply, Nat.sum_divisors hm]
      exact Finset.dvd_prod_of_mem (fun s => ∑ i ∈ Finset.range (m.factorization s+1), s^i) hq
    obtain ⟨u,hu⟩ := dvdSigma
    rw [hu] at hs
    have f := Nat.odd_iff.mp (Nat.odd_mul.mp hs).1
    rw [geomParity qo] at f
    omega
  refine ⟨∏ q ∈ m.primeFactors, q^(m.factorization q/2), ?_⟩
  rw [← sq, ← Finset.prod_pow]
  calc
    m = ∏ q ∈ m.primeFactors, q^m.factorization q :=
      Nat.prod_primeFactors_pow_factorization hm
    _ = _ := by
      refine Finset.prod_congr rfl fun q hq => ?_
      rw [← pow_mul, show m.factorization q/2*2 = m.factorization q by
        have := evenPower q hq
        omega]

private theorem oddDivisorSquareAddOne (x : ℕ) :
    ∀ t : ℕ, Odd t → t ∣ x^2+1 → t % 4 = 1 := by
  have hsq : IsSquare (-1 : ZMod (x^2+1)) := by
    refine ⟨(x : ZMod (x^2+1)), ?_⟩
    have hz := ZMod.natCast_self (x^2+1)
    push_cast at hz
    simpa [pow_two] using (eq_neg_of_add_eq_zero_left hz).symm
  refine Nat.recOnMul ?_ ?_ ?_ ?_
  · simp
  · simp
  · intro t ht odd dvd
    have tmem : t ∈ (x^2+1).primeFactors := Nat.mem_primeFactors.mpr ⟨ht,dvd,by positivity⟩
    have t3 := Nat.mod_four_ne_three_of_mem_primeFactors_of_isSquare_neg_one tmem hsq
    have rem := Nat.odd_iff.mp odd
    omega
  · intro a b iha ihb ho hd
    obtain ⟨oa,ob⟩ := Nat.odd_mul.mp ho
    have aa := iha oa ((dvd_mul_right a b).trans hd)
    have bb := ihb ob ((dvd_mul_left b a).trans hd)
    rw [Nat.mul_mod, aa, bb]

private theorem equationMod (p m s : ℕ) (eq : (p+1)*s+2 = 2*(p*m)) :
    ((p%8+1)*(s%8)+2)%8 = (2*(p%8*(m%8)))%8 := by
  have l := (((Nat.mod_modEq p 8).add (Nat.ModEq.refl 1)).mul
    (Nat.mod_modEq s 8)).add (Nat.ModEq.refl 2)
  have r := (Nat.ModEq.refl 2).mul ((Nat.mod_modEq p 8).mul (Nat.mod_modEq m 8))
  rw [eq] at l
  exact l.trans r.symm

private theorem squareResidues {p m d : ℕ} (ho : Odd m) (hp : Odd p)
    (hs : Odd (sigma 1 m)) (hd : d + sigma 1 m = 2*m)
    (eq : (p+1)*sigma 1 m+2 = 2*(p*m)) :
    IsSquare m ∧ p%16 = 3 ∧ d%4 = 1 := by
  obtain ⟨x,hx⟩ := squareOfOddSigma ho.pos.ne' ho hs
  have square : m = x^2 := by simpa [pow_two] using hx
  have hxodd : Odd x := (Nat.odd_mul.mp (hx ▸ ho)).1
  have m8 : m%8 = 1 := by
    rw [square, Nat.pow_mod]
    have h := Nat.odd_iff.mp hxodd
    have hx8 := Nat.mod_lt x (by decide : 0 < 8)
    interval_cases hres : (x%8) <;> norm_num at * <;> omega
  have rem := equationMod p m (sigma 1 m) eq
  rw [m8] at rem
  have finite : ∀ u v : Fin 8, u.val%2 = 1 → v.val%2 = 1 →
      ((u.val+1)*v.val+2)%8 = (2*(u.val*1))%8 → u.val = 3 := by decide
  have p8 : p%8 = 3 := finite ⟨p%8,Nat.mod_lt _ (by decide)⟩
    ⟨sigma 1 m%8,Nat.mod_lt _ (by decide)⟩
    (by change p%8%2 = 1; have := Nat.odd_iff.mp hp; omega) (by change (sigma 1 m)%8%2 = 1; have := Nat.odd_iff.mp hs; omega) rem
  let u := (p+1)/4
  have hu : p+1 = 4*u := by dsimp [u]; omega
  have uodd : Odd u := by rw [Nat.odd_iff]; dsimp [u]; omega
  have dodd : Odd d := by rw [Nat.odd_iff]; have := Nat.odd_iff.mp hs; omega
  have prod : 2*(d*u) = m+1 := by
    nlinarith only [eq, congrArg (fun a : ℕ => a*(p+1)) hd,
      congrArg (fun a : ℕ => a*d) hu]
  have divU : u ∣ x^2+1 := by
    rw [← square, ← prod]
    exact dvd_mul_of_dvd_right (dvd_mul_left u d) 2
  have divD : d ∣ x^2+1 := by
    rw [← square, ← prod]
    exact dvd_mul_of_dvd_right (dvd_mul_right d u) 2
  have modU := oddDivisorSquareAddOne x u uodd divU
  have modD := oddDivisorSquareAddOne x d dodd divD
  exact ⟨⟨x,hx⟩,by omega,modD⟩

private theorem evenSigmaResidues {p m : ℕ} (hp : Odd p) (hm : Odd m)
    (hs : (sigma 1 m)%2 = 0) (eq : (p+1)*sigma 1 m+2 = 2*(p*m)) :
    (p%4 = 3 → m%4 = 3) ∧
    (p%4 = 1 → (m%4 = 1 ↔ (sigma 1 m)%4 = 0)) := by
  have finite : ∀ u v w : Fin 8, u.val%2 = 1 → v.val%2 = 1 → w.val%2 = 0 →
      ((u.val+1)*w.val+2)%8 = (2*(u.val*v.val))%8 →
      (u.val%4 = 3 → v.val%4 = 3) ∧
      (u.val%4 = 1 → (v.val%4 = 1 ↔ w.val%4 = 0)) := by decide +kernel
  have h := finite ⟨p%8,Nat.mod_lt _ (by decide)⟩ ⟨m%8,Nat.mod_lt _ (by decide)⟩
    ⟨sigma 1 m%8,Nat.mod_lt _ (by decide)⟩
    (by change p%8%2 = 1; have := Nat.odd_iff.mp hp; omega) (by change m%8%2 = 1; have := Nat.odd_iff.mp hm; omega)
    (by change (sigma 1 m)%8%2 = 0; omega) (equationMod p m (sigma 1 m) eq)
  simpa [Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 8)] using h

def H1 : Prop :=
  ∀ m p : ℕ, 1 < m → Odd m → p.Prime → p%16 = 3 → p.Coprime m →
    IsSquare m → (2*m-sigma 1 m)%4 = 1 →
    (¬ ∃ q e : ℕ, q.Prime ∧ 0 < e ∧ m = q^e) →
    (p+1)*sigma 1 m+2 ≠ 2*(p*m)

def H2 : Prop :=
  ∀ m p : ℕ, 1 < m → Odd m → p.Prime → Odd p → p.Coprime m →
    (sigma 1 m)%2 = 0 →
    (p%4 = 3 → m%4 = 3) →
    (p%4 = 1 → (m%4 = 1 ↔ (sigma 1 m)%4 = 0)) →
    (¬ ∃ q e : ℕ, q.Prime ∧ 0 < e ∧ m = q^e) →
    (p+1)*sigma 1 m+2 ≠ 2*(p*m)

theorem main : H1 → H2 → OMA.R_oeis_a191363_R1_H1_R2.H1 := by
  intro h1 h2 m hm ho
  let d := 2*m - sigma 1 m
  let p := (sigma 1 m+2)/d
  change 0 < d → p.Prime → Odd p → p.Coprime m → ¬ d ∣ sigma 1 m+2
  intro hpos hp hpo cop div
  have dsum : d + sigma 1 m = 2*m := by dsimp [d] at hpos ⊢; omega
  have pd : d*p = sigma 1 m+2 := by
    dsimp [p]
    exact Nat.mul_div_cancel' div
  have eq : (p+1)*sigma 1 m+2 = 2*(p*m) := by
    nlinarith only [pd, congrArg (fun x : ℕ => x*p) dsum]
  have noPow := primePowerExcluded hm ho hp hpo cop eq
  by_cases odd : Odd (sigma 1 m)
  · obtain ⟨hs,hp16,hd4⟩ := squareResidues ho hpo odd dsum eq
    exact h1 m p hm ho hp hp16 cop hs hd4 noPow eq
  · have ev : (sigma 1 m)%2 = 0 := by rw [Nat.odd_iff] at odd; omega
    obtain ⟨r,s⟩ := evenSigmaResidues hpo ho ev eq
    exact h2 m p hm ho hp hpo cop ev r s noPow eq

end OMA.R_oeis_a191363_R1_H1_R2_H1_R1

