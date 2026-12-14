import OMAReductions.R_oeis_a191363_R1_H1_R2

-- Credit: @k-karthik-pai
namespace OMA.R_oeis_a191363_R1_H1_R2_H2_R1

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

private theorem geomExact {q : ℕ} (hq : 1 ≤ q) (e : ℕ) :
    (q-1)*(∑ i ∈ Finset.range e, q^i)+1 = q^e := by
  cases e with
  | zero => simp
  | succ e => simpa [pow_succ, mul_comm q (q^e)] using geom hq e

private theorem scaleBound {p q : ℕ} (hp : 3 ≤ p) (hq : 5 ≤ q) :
    8*(p*q) ≤ 15*((p-1)*(q-1)) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hp
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hq
  rw [show 3+a-1 = a+2 by omega, show 5+b-1 = b+4 by omega]
  nlinarith only [Nat.zero_le a, Nat.zero_le b, Nat.zero_le (a*b)]

private theorem noTwoPrimePowers {p q e f : ℕ} (hp : p.Prime) (hq : q.Prime)
    (po : Odd p) (qo : Odd q) (ne : p ≠ q) (he : 3 ≤ e) :
    sigma 1 (p^e*q^f)+2 ≠ 2*(p^e*q^f) := by
  intro eq
  have pp := Nat.odd_iff.mp po
  have qq := Nat.odd_iff.mp qo
  have p2 := hp.two_le
  have q2 := hq.two_le
  have p3 : 3 ≤ p := by omega
  have q3 : 3 ≤ q := by omega
  have scale : 8*(p*q) ≤ 15*((p-1)*(q-1)) := by
    by_cases h : 5 ≤ q
    · exact scaleBound p3 h
    · have h' : 5 ≤ p := by omega
      simpa [mul_comm] using scaleBound q3 h'
  have cop := (hp.coprime_iff_not_dvd.mpr fun div =>
    ne ((Nat.dvd_prime hq).mp div |>.resolve_left hp.ne_one))
  have fac : sigma 1 (p^e*q^f) = sigma 1 (p^e)*sigma 1 (q^f) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (cop.pow e f)]
  have gP : (p-1)*sigma 1 (p^e)+1 = p*p^e := by
    rw [sigma_one_apply_prime_pow hp]
    exact geom hp.pos e
  have gQ : (q-1)*sigma 1 (q^f)+1 = q*q^f := by
    rw [sigma_one_apply_prime_pow hq]
    exact geom hq.pos f
  let n := p^e*q^f
  have bound : (p-1)*(q-1)*sigma 1 n < (p*q)*n := by
    change (p-1)*(q-1)*sigma 1 (p^e*q^f) < (p*q)*(p^e*q^f)
    rw [fac]
    calc
      _ = ((p-1)*sigma 1 (p^e))*((q-1)*sigma 1 (q^f)) := by ring
      _ < (p*p^e)*(q*q^f) :=
        Nat.mul_lt_mul_of_lt_of_le (by omega) (by omega) (by positivity)
      _ = _ := by ring
  have bound' : (p*q)*(8*sigma 1 n) < (p*q)*(15*n) := by
    calc
      _ = (8*(p*q))*sigma 1 n := by ring
      _ ≤ (15*((p-1)*(q-1)))*sigma 1 n := Nat.mul_le_mul_right _ scale
      _ = 15*((p-1)*(q-1)*sigma 1 n) := by ring
      _ < 15*((p*q)*n) := Nat.mul_lt_mul_of_pos_left bound (by decide)
      _ = _ := by ring
  have sm : 8*sigma 1 n < 15*n := by
    by_contra! h
    exact (not_le_of_gt bound') (Nat.mul_le_mul_left (p*q) h)
  have nbig : 27 ≤ n := by
    have h' : (3:ℕ)^3 ≤ p^e :=
      (Nat.pow_le_pow_left p3 3).trans (Nat.pow_le_pow_right hp.pos he)
    exact h'.trans (Nat.le_mul_of_pos_right _ (pow_pos hq.pos f))
  change sigma 1 n+2 = 2*n at eq
  omega

private theorem paired (p t : ℕ) :
    (∑ i ∈ Finset.range (2*t), p^i) =
      (p+1)*∑ i ∈ Finset.range t, (p^2)^i := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show 2*(t+1) = (2*t+1)+1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ, pow_succ, pow_mul]
    ring

private theorem oddSquareModEight {x : ℕ} (hx : Odd x) : x^2%8 = 1 := by
  rw [Nat.pow_mod]
  have xodd := Nat.odd_iff.mp hx
  have x8 := Nat.mod_lt x (by decide : 0 < 8)
  interval_cases h : (x%8) <;> norm_num at * <;> omega

private theorem halfSumModEight {p : ℕ} (h : Odd p) (t : ℕ) :
    (∑ i ∈ Finset.range t, (p^2)^i)%8 = t%8 := by
  have square := oddSquareModEight h
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, square, one_pow]
    omega

private theorem squareCongruences {m p e k : ℕ} (hm : Odd m) (hp : Odd p)
    (he : Odd e) (hko : Odd k) (square : IsSquare m)
    (eq : 2*m = 2*p+k*(∑ i ∈ Finset.range (e+1), p^i)) :
    p%8 ≠ 7 ∧ (p%8 = 1 → e%16 = 15) ∧
    (p%8 = 5 → e%16 = 7) ∧ (p%8 = 3 → e%4 = 1) := by
  obtain ⟨x,hx⟩ := square
  have m8 : m%8=1 := by
    have xo := (Nat.odd_mul.mp (hx ▸ hm)).1
    rw [hx, ← sq]
    exact oddSquareModEight xo
  let t := (e+1)/2
  let u := (p+1)/2
  have ep : e+1 = 2*t := by dsimp [t]; have := Nat.odd_iff.mp he; omega
  have pp : p+1 = 2*u := by dsimp [u]; have := Nat.odd_iff.mp hp; omega
  let B := ∑ i ∈ Finset.range t, (p^2)^i
  have B8 : B ≡ t [MOD 8] := halfSumModEight hp t
  have hm' : m = p+k*(u*B) := by
    rw [ep, paired, pp] at eq
    change _ = _+k*(2*u*B) at eq
    nlinarith only [eq]
  have M : m ≡ 1 [MOD 8] := by simpa [Nat.ModEq] using m8
  have L : m ≡ p+k*(u*t) [MOD 8] := by
    rw [hm']
    exact (Nat.ModEq.refl p).add ((Nat.ModEq.refl k).mul ((Nat.ModEq.refl u).mul B8))
  let pr := p%16
  let kr := k%8
  let tr := t%8
  have P : pr ≡ p [MOD 8] := by
    dsimp [pr,Nat.ModEq]
    rw [Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 16)]
  have U : (pr+1)/2 ≡ u [MOD 8] := by
    dsimp [pr,u,Nat.ModEq]
    omega
  have R := P.add ((Nat.mod_modEq k 8).mul (U.mul (Nat.mod_modEq t 8)))
  have mod : (pr+kr*((pr+1)/2*tr))%8 = 1 := R.trans (L.symm.trans M)
  have finite : ∀ a : Fin 16, ∀ b c : Fin 8, a.val%2 = 1 → b.val%2 = 1 →
      (a.val+b.val*((a.val+1)/2*c.val))%8 = 1 →
      a.val%8 ≠ 7 ∧ (a.val%8 = 1 → c.val = 0) ∧
      (a.val%8 = 5 → c.val = 4) ∧ (a.val%8 = 3 → c.val%2 = 1) := by decide +kernel
  have r := finite ⟨pr,Nat.mod_lt _ (by decide)⟩ ⟨kr,Nat.mod_lt _ (by decide)⟩
    ⟨tr,Nat.mod_lt _ (by decide)⟩
    (by change pr%2=1; dsimp [pr]; have := Nat.odd_iff.mp hp; omega)
    (by change kr%2=1; dsimp [kr]; have := Nat.odd_iff.mp hko; omega) mod
  change pr%8 ≠ 7 ∧ (pr%8=1 → tr=0) ∧ (pr%8=5 → tr=4) ∧ (pr%8=3 → tr%2=1) at r
  have rem : pr%8=p%8 := P
  rw [rem] at r
  refine ⟨r.1, ?_, ?_, ?_⟩
  · intro h
    have := r.2.1 h
    dsimp [tr,t] at this
    omega
  · intro h
    have := r.2.2.1 h
    dsimp [tr,t] at this
    omega
  · intro h
    have := r.2.2.2 h
    dsimp [tr,t] at this
    omega

private theorem coprimeSeries {m p k s : ℕ} (hm : Odd m) (cop : p.Coprime m)
    (eq : 2*m = 2*p+k*s) : m.Coprime s := by
  let g := m.gcd s
  have gm : g ∣ m := Nat.gcd_dvd_left _ _
  have gs : g ∣ s := Nat.gcd_dvd_right _ _
  have g2m : g ∣ 2*m := dvd_mul_of_dvd_right gm _
  have gks : g ∣ k*s := dvd_mul_of_dvd_right gs _
  have g2p : g ∣ 2*p := by
    rw [eq] at g2m
    exact (Nat.dvd_add_iff_left gks).mpr g2m
  have og : Odd g := by
    obtain ⟨j,hj⟩ := gm
    exact (Nat.odd_mul.mp (hj ▸ hm)).1
  have cg : g.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr og.not_two_dvd_nat).symm
  have gp : g ∣ p := cg.dvd_of_dvd_mul_left g2p
  have d1 : g ∣ 1 := by
    have z := Nat.dvd_gcd gp gm
    rwa [cop.gcd_eq_one] at z
  exact Nat.dvd_one.mp d1

def H1 : Prop :=
  ∀ m p e k : ℕ, 1 < m → Odd m → p.Prime → Odd p → p.Coprime m →
    (∀ q : ℕ, q.Prime → q ∣ m → q^2 ∣ m) →
    3 ≤ e → Odd e → 0 < k → Odd k → IsSquare m →
    p < m → m.Coprime (∑ i ∈ Finset.range (e+1), p^i) →
    (¬ ∃ q f : ℕ, q.Prime ∧ 0 < f ∧ m = q^f) →
    p%8 ≠ 7 → (p%8=1 → e%16=15) → (p%8=5 → e%16=7) → (p%8=3 → e%4=1) →
    let d := 2*m-sigma 1 m
    d = 2+k*(∑ i ∈ Finset.range e, p^i) → 2*m ≠ d*p+k

def H2 : Prop :=
  ∀ m p e k : ℕ, 1 < m → Odd m → p.Prime → Odd p → p.Coprime m →
    (∀ q : ℕ, q.Prime → q ∣ m → q^2 ∣ m) →
    3 ≤ e → Odd e → 0 < k → k%2=0 → (sigma 1 m)%2=0 →
    p < m → m.Coprime (∑ i ∈ Finset.range (e+1), p^i) →
    (¬ ∃ q f : ℕ, q.Prime ∧ 0 < f ∧ m = q^f) →
    let d := 2*m-sigma 1 m
    d = 2+k*(∑ i ∈ Finset.range e, p^i) → 2*m ≠ d*p+k

theorem main : H1 → H2 → OMA.R_oeis_a191363_R1_H1_R2.H2 := by
  intro h1 h2 m p e k hm ho hp hpo cop powerful he heo hk
  let d := 2*m-sigma 1 m
  let S := ∑ i ∈ Finset.range e, p^i
  change d = 2+k*S → 2*m ≠ d*p+k
  intro hd eq
  have dsum : d+sigma 1 m = 2*m := by dsimp [d] at hd ⊢; omega
  have pred : p-1+1 = p := by have := hp.pos; omega
  have se : (p-1)*S+1 = p^e := geomExact hp.pos e
  have sStep : (∑ i ∈ Finset.range (e+1), p^i) = p*S+1 := by
    rw [Finset.sum_range_succ, ← se]
    change S + ((p-1)*S+1) = p*S+1
    nlinarith only [congrArg (fun x : ℕ => x*S) pred]
  have eq' : 2*m = 2*p+k*(∑ i ∈ Finset.range (e+1), p^i) := by
    rw [sStep]
    nlinarith only [eq, congrArg (fun x : ℕ => x*p) hd]
  have lt : p < m := by
    have sp : 0 < ∑ i ∈ Finset.range (e+1), p^i := by rw [sStep]; omega
    have pos := Nat.mul_pos hk sp
    omega
  have c := coprimeSeries ho cop eq'
  have sform : sigma 1 m = d*(p-1)+k := by
    nlinarith only [dsum, eq, congrArg (fun x : ℕ => x*d) pred]
  have bs : S*sigma 1 m+2 = d*p^e := by
    nlinarith only [congrArg (fun x : ℕ => S*x) sform,
      congrArg (fun x : ℕ => d*x) se, hd]
  have finalEq : sigma 1 (p^e*m)+2 = 2*(p^e*m) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (cop.pow_left e),
      sigma_one_apply_prime_pow hp, Finset.sum_range_succ]
    change (S+p^e)*sigma 1 m+2 = 2*(p^e*m)
    nlinarith only [bs, congrArg (fun x : ℕ => p^e*x) dsum]
  have noPow : ¬ ∃ q f : ℕ, q.Prime ∧ 0 < f ∧ m=q^f := by
    rintro ⟨q,f,hq,hf,rep⟩
    have qd : q ∣ m := rep ▸ dvd_pow_self q hf.ne'
    have qo : Odd q := hq.odd_of_ne_two fun h => ho.not_two_dvd_nat (h ▸ qd)
    have ne : p ≠ q := fun same => (hp.coprime_iff_not_dvd.mp cop) (same ▸ qd)
    rw [rep] at finalEq
    exact noTwoPrimePowers hp hq hpo qo ne he finalEq
  have Sodd : S%2=1 := (geomParity hpo e).trans (Nat.odd_iff.mp heo)
  have parity : (sigma 1 m)%2 = k%2 := by
    have a := congrArg (· % 2) hd
    rw [Nat.add_mod, Nat.mul_mod k S 2, Sodd] at a
    norm_num at a
    omega
  by_cases odd : Odd (sigma 1 m)
  · have mSq := squareOfOddSigma (by omega) ho odd
    have ko : Odd k := Nat.odd_iff.mpr (parity.symm.trans (Nat.odd_iff.mp odd))
    obtain ⟨r1,r2,r3,r4⟩ := squareCongruences ho hpo heo ko mSq eq'
    exact h1 m p e k hm ho hp hpo cop powerful he heo hk ko mSq lt c noPow r1 r2 r3 r4 hd eq
  · have ev : (sigma 1 m)%2=0 := by rw [Nat.odd_iff] at odd; omega
    exact h2 m p e k hm ho hp hpo cop powerful he heo hk (parity.symm.trans ev) ev lt c noPow hd eq

end OMA.R_oeis_a191363_R1_H1_R2_H2_R1


