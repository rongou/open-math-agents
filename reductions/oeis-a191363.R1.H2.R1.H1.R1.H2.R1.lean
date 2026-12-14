import OMAReductions.R_oeis_a191363_R1_H2_R1_H1_R1
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

-- Credit: @k-karthik-pai
namespace OMA.R_oeis_a191363_R1_H2_R1_H1_R1_H2_R1

open ArithmeticFunction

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

private theorem oddOfDvd {a b : ℕ} (odd : Odd b) (dvd : a ∣ b) : Odd a := by
  obtain ⟨k,hk⟩ := dvd
  exact (Nat.odd_mul.mp (hk ▸ odd)).1

private theorem coprimeOfOddDvdTwo {a b g : ℕ} (odd : Odd a)
    (ha : Nat.gcd a b ∣ g) (hg : g ∣ 2) : a.Coprime b := by
  have hodd := oddOfDvd odd (Nat.gcd_dvd_left a b)
  have htwo := (ha.trans hg)
  rcases (Nat.dvd_prime Nat.prime_two).mp htwo with h | h
  · exact h
  · rw [h] at hodd
    exact (hodd.not_two_dvd_nat (dvd_refl 2)).elim

private theorem oddDivisorTwiceSquareAddOne (x : ℕ) :
    ∀ t : ℕ, Odd t → t ∣ 2*x^2+1 → t%8=1 ∨ t%8=3 := by
  refine Nat.recOnMul ?_ ?_ ?_ ?_
  · simp
  · simp
  · intro t prime odd dvd
    let : Fact t.Prime := ⟨prime⟩
    have ne : t ≠ 2 := by
      intro e
      rw [e] at odd
      exact odd.not_two_dvd_nat (dvd_refl 2)
    have castZero := (ZMod.natCast_eq_zero_iff (2*x^2+1) t).mpr dvd
    push_cast at castZero
    apply (ZMod.exists_sq_eq_neg_two_iff ne).mp
    refine ⟨2*(x : ZMod t), ?_⟩
    calc
      _ = -2 + 2*(2*(x : ZMod t)^2+1) := by rw [castZero]; ring
      _ = _ := by ring
  · intro a b iha ihb ho hd
    have aa := iha (Nat.odd_mul.mp ho).1 ((dvd_mul_right a b).trans hd)
    have bb := ihb (Nat.odd_mul.mp ho).2 ((dvd_mul_left b a).trans hd)
    rw [Nat.mul_mod]
    rcases aa with h | h <;> rcases bb with k | k <;> rw [h,k] <;> decide

private theorem cofactorDivisibility {a u b p w : ℕ}
    (rel : u = (2^(a+1)-1)*b+2)
    (hp : p.Prime) (hp4 : p%4=1) (cop : p.Coprime w)
    (form : u=p*w^2) (eq : sigma 1 u = u+b) :
    ((p+1)/2 ∣ 2^a*w^2+1) := by
  let s := 2^(a+1)
  let c := s-1
  let t := (p+1)/2
  have hs : c+1=s := by
    apply Nat.sub_add_cancel
    exact Nat.succ_le_of_lt (pow_pos (by decide : 0 < (2 : ℕ)) (a+1))
  have bal : c*sigma 1 u+2=s*u := by
    rw [eq]
    change u = c*b+2 at rel
    nlinarith only [rel,congrArg (fun r : ℕ => r*u) hs]
  rw [form, isMultiplicative_sigma.map_mul_of_coprime (cop.pow_right 2)] at bal
  have sigp : sigma 1 p = p+1 := by
    nth_rewrite 1 [← pow_one p]
    rw [sigma_one_apply_prime_pow hp]
    simp [Finset.sum_range_succ, Nat.add_comm]
  rw [sigp] at bal
  have p2 : p+1 = 2*t := by dsimp [t]; omega
  rw [p2] at bal
  change c*(2*t*sigma 1 (w^2))+2=2^(a+1)*(p*w^2) at bal
  rw [show (2:ℕ)^(a+1) = 2^a*2 by rw [pow_succ]] at bal
  have halfBalance : t*(c*sigma 1 (w^2))+1 = 2^a*(p*w^2) := by nlinarith only [bal]
  have add : t*(c*sigma 1 (w^2))+(2^a*w^2+1) = t*(2*(2^a*w^2)) := by
    nlinarith only [halfBalance, congrArg (fun r : ℕ => r*(2^a*w^2)) p2]
  have rhs : t ∣ t*(c*sigma 1 (w^2))+(2^a*w^2+1) := add.symm ▸ dvd_mul_right t _
  exact (Nat.dvd_add_iff_right (dvd_mul_right t (c*sigma 1 (w^2)))).mpr rhs

private theorem squareKernel {a w : ℕ} (ae : a%2=0) :
    2^a*w^2 = (2^(a/2)*w)^2 := by
  rw [mul_pow, ← pow_mul, show a/2*2=a by omega]

private theorem twiceSquareKernel {a w : ℕ} (ao : a%2=1) :
    2^a*w^2 = 2*(2^(a/2)*w)^2 := by
  rw [mul_pow, ← pow_mul]
  conv_lhs => rw [show a=a/2*2+1 by omega]
  rw [pow_succ]
  ring

def H1 : Prop :=
  ∀ a u b p w : ℕ, 0 < a → 1 < u → Odd u → 0 < b →
    (¬ ∃ q f : ℕ, q.Prime ∧ 0 < f ∧ u = q^f) →
    (∀ q : ℕ, q.Prime → q ∣ u → 2^(a+1) < q) →
    u = (2^(a+1)-1)*b+2 →
    p.Prime → p%4=1 → p.Coprime w → u=p*w^2 →
    sigma 1 (w^2)%p=b%p → a%2=0 →
    1 < w → u.Coprime b → ((p+1)/2).Coprime w →
    (p+1)/2 ∣ 2^a*w^2+1 → p%8=1 →
    (∀ q : ℕ, q.Prime → q ∣ (p+1)/2 → q%4=1) →
    sigma 1 u ≠ u+b

def H2 : Prop :=
  ∀ a u b p w : ℕ, 0 < a → 1 < u → Odd u → 0 < b →
    (¬ ∃ q f : ℕ, q.Prime ∧ 0 < f ∧ u = q^f) →
    (∀ q : ℕ, q.Prime → q ∣ u → 2^(a+1) < q) →
    u = (2^(a+1)-1)*b+2 →
    p.Prime → p%4=1 → p.Coprime w → u=p*w^2 →
    sigma 1 (w^2)%p=b%p → a%2=1 →
    1 < w → u.Coprime b → ((p+1)/2).Coprime w →
    (p+1)/2 ∣ 2^a*w^2+1 → (p%16=1 ∨ p%16=5) →
    (∀ q : ℕ, q.Prime → q ∣ (p+1)/2 → q%8=1 ∨ q%8=3) →
    sigma 1 u ≠ u+b

theorem main : H1 → H2 → OMA.R_oeis_a191363_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 a u b p w ha hu ho hb noPow large rel hp hp4 cop form modP eq
  have divT := cofactorDivisibility rel hp hp4 cop form eq
  let t := (p+1)/2
  change t ∣ 2^a*w^2+1 at divT
  have tOdd : Odd t := by
    rw [Nat.odd_iff]
    dsimp [t]
    omega
  have w1 : 1 < w := by
    by_contra! le
    have pos : 0 < w := by
      by_contra! h
      have z : w=0 := by omega
      simp [z] at form
      omega
    have one : w=1 := by omega
    exact noPow ⟨p,1,hp,by decide,by simpa [one] using form⟩
  have uc : u.Coprime b := by
    have hd := dvd_mul_of_dvd_right (Nat.gcd_dvd_right u b) (2^(a+1)-1)
    have hu' : Nat.gcd u b ∣ (2^(a+1)-1)*b+2 :=
      (Nat.gcd_dvd_left u b).trans (by rw [← rel])
    have gd : Nat.gcd u b ∣ 2 := (Nat.dvd_add_iff_right hd).mpr hu'
    exact coprimeOfOddDvdTwo ho (dvd_refl _) gd
  have tw : t.Coprime w := by
    have gg := (Nat.gcd_dvd_left t w).trans divT
    have gw := (Nat.gcd_dvd_right t w).trans (dvd_pow_self w (by decide : 2 ≠ 0))
    have term := dvd_mul_of_dvd_right gw (2^a)
    exact Nat.dvd_one.mp ((Nat.dvd_add_iff_right term).mpr gg)
  let x := 2^(a/2)*w
  by_cases ae : a%2=0
  · have td : t ∣ x^2+1 := by
      rw [squareKernel ae] at divT
      exact divT
    have t4 := oddDivisorSquareAddOne x t tOdd td
    have p8 : p%8=1 := by dsimp [t] at t4; omega
    have allQ (q : ℕ) (_ : q.Prime) (hq : q ∣ t) : q%4=1 :=
      oddDivisorSquareAddOne x q (oddOfDvd tOdd hq) (hq.trans td)
    exact h1 a u b p w ha hu ho hb noPow large rel hp hp4 cop form modP ae
      w1 uc tw divT p8 allQ eq
  · have ao : a%2=1 := by omega
    have td : t ∣ 2*x^2+1 := by
      rw [twiceSquareKernel ao] at divT
      exact divT
    have t8 := oddDivisorTwiceSquareAddOne x t tOdd td
    have p16 : p%16=1 ∨ p%16=5 := by dsimp [t] at t8; omega
    have allQ (q : ℕ) (_ : q.Prime) (hq : q ∣ t) : q%8=1 ∨ q%8=3 :=
      oddDivisorTwiceSquareAddOne x q (oddOfDvd tOdd hq) (hq.trans td)
    exact h2 a u b p w ha hu ho hb noPow large rel hp hp4 cop form modP ao
      w1 uc tw divT p16 allQ eq

end OMA.R_oeis_a191363_R1_H2_R1_H1_R1_H2_R1

