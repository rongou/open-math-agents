import OMAStatements.S_arxiv_2506_01830
import Mathlib

/-! For a trajectory of odd integers, bound its accumulated two-adic
valuation in terms of the least prime factor and the number of distinct
primes at each step. Separate a periodic trajectory from an injective
trajectory tending to infinity. The halving bridge follows merged R1. -/

namespace OMA.R_arxiv_2506_01830_R2


private lemma geom_identity (p e : ℕ) :
    (∑ i ∈ Finset.range (e+1), p^i) * p + 1 = (∑ i ∈ Finset.range (e+1), p^i) + p^(e+1) := by
  induction e with
  | zero => simp [ Nat.add_comm]
  | succ e ih =>
    have step : (∑ i ∈ Finset.range ((e+1)+1), p^i) = (∑ i ∈ Finset.range (e+1), p^i) + p^(e+1) := Finset.sum_range_succ _ _
    rw [step, pow_succ p (e+1)]
    nlinarith only [ih]

private lemma one_factor (p e c : ℕ) (hp : 2*c+3 ≤ p) :
    (2*c+1) * (∑ i ∈ Finset.range (e+1), p^i) ^ 2 ≤ (2*c+3) * (p^e)^2 := by
  let G := (∑ i ∈ Finset.range (e+1), p^i)
  let X := p^e
  have hGX : X ≤ G := Finset.single_le_sum (f := fun i : ℕ => p^i)
    (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self e))
  have id := geom_identity p e
  rw [pow_succ] at id
  change G*p+1 = G+X*p at id
  have linear : (2*c+2)*G ≤ (2*c+3)*X := by
    obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hGX
    rw [hv] at id ⊢
    nlinarith only [id, Nat.mul_le_mul_right v hp]
  have sq := Nat.pow_le_pow_left linear 2
  have coeff : (2*c+1)*(2*c+3) ≤ (2*c+2)^2 := by nlinarith
  have h := Nat.mul_le_mul_right (G^2) coeff
  have combined : (2*c+1)*G^2*(2*c+3) ≤ (2*c+3)*X^2*(2*c+3) := by
    nlinarith only [sq,h]
  exact Nat.le_of_mul_le_mul_right combined (by omega)

private lemma product_bound (s : Finset ℕ) (e : ℕ → ℕ) (t : ℕ)
    (ho : ∀ p ∈ s, Odd p ∧ 2*t+3 ≤ p) :
    (2*t+1)*(∏ p ∈ s, (∑ i ∈ Finset.range ((e p)+1), p^i))^2 ≤
      (2*(s.card+t)+1)*(∏ p ∈ s, p^(e p))^2 := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert p s hmax ih =>
    have pn : p ∉ s := fun h => (hmax p h).false
    have hS := fun q (h : q ∈ s) => ho q (Finset.mem_insert_of_mem h)
    have hP := ho p (Finset.mem_insert_self _ _)
    have card : s.card ≤ p/2-1-t := by
      have m : s.card ≤ (Finset.range (p/2-1-t)).card := by
        apply Finset.card_le_card_of_injOn (fun q : ℕ => q/2-1-t)
        · intro q hq
          have lt := hmax q hq
          obtain ⟨⟨i, hi⟩,lo⟩ := hS q hq
          obtain ⟨j,hj⟩ := hP.1
          apply Finset.mem_range.mpr
          change q/2-1-t < p/2-1-t
          omega
        · intro q hq r hr eq
          obtain ⟨⟨i, hi⟩,lo⟩ := hS q hq
          obtain ⟨⟨j, hj⟩,lo'⟩ := hS r hr
          change q/2-1-t = r/2-1-t at eq
          omega
      simpa using m
    obtain ⟨j,hj⟩ := hP.1
    have primeBound := one_factor p (e p) (s.card+t) (by omega)
    have old := ih hS
    simp only [Finset.prod_insert pn, Finset.card_insert_of_notMem pn, mul_pow]
    calc
      _ = (∑ i ∈ Finset.range ((e p)+1), p^i)^2*((2*t+1)*(∏ q ∈ s, (∑ i ∈ Finset.range ((e q)+1), q^i))^2) := by ring
      _ ≤ (∑ i ∈ Finset.range ((e p)+1), p^i)^2*((2*(s.card+t)+1)*(∏ q ∈ s, q^(e q))^2) :=
        Nat.mul_le_mul_left _ old
      _ = ((2*(s.card+t)+1)*(∑ i ∈ Finset.range ((e p)+1), p^i)^2)*(∏ q ∈ s, q^(e q))^2 := by ring
      _ ≤ ((2*(s.card+t)+3)*(p^e p)^2)*(∏ q ∈ s, q^(e q))^2 :=
        Nat.mul_le_mul_right _ primeBound
      _ = _ := by ring

theorem divisor_sum_bound (n t : ℕ) (ho : Odd n)
    (least : ∀ p ∈ n.primeFactors, 2*t+3 ≤ p) :
    (2*t+1)*(∑ d ∈ n.divisors, d)^2 ≤ (2*(n.primeFactors.card+t)+1)*n^2 := by
  have hn : n ≠ 0 := by obtain ⟨j,hj⟩ := ho; omega
  have h := product_bound n.primeFactors n.factorization t (by
    intro p hp
    obtain ⟨prime,dvd,_⟩ := Nat.mem_primeFactors.mp hp
    have ne : p ≠ 2 := by rintro rfl; exact ho.not_two_dvd_nat dvd
    exact ⟨prime.odd_of_ne_two ne, least p hp⟩)
  rw [Nat.sum_divisors hn]
  conv_rhs => rhs; rw [Nat.prod_primeFactors_pow_factorization hn]
  exact h


private lemma step_bound {n : ℕ} (ho : Odd n) (hn : 1 < n) :
    ((n.minFac-2) * (ordProj[2] (ArithmeticFunction.sigma 1 n))^2) *
        (ordCompl[2] (ArithmeticFunction.sigma 1 n))^2 ≤
      (2*n.primeFactors.card+(n.minFac-2))*n^2 := by
  have prime := Nat.minFac_prime hn.ne'
  have ne : n.minFac ≠ 2 := fun he => ho.not_two_dvd_nat (he ▸ Nat.minFac_dvd n)
  obtain ⟨b,hb⟩ := prime.odd_of_ne_two ne
  have pos := prime.two_le
  let t := (n.minFac-3)/2
  have eq : 2*t+3 = n.minFac := by dsimp [t]; omega
  have least : ∀ p ∈ n.primeFactors, 2*t+3 ≤ p := by
    intro p hp
    obtain ⟨qp,dvd,_⟩ := Nat.mem_primeFactors.mp hp
    rw [eq]
    exact Nat.minFac_le_of_dvd qp.two_le dvd
  have ub := divisor_sum_bound n t ho least
  have a : 2*t+1 = n.minFac-2 := by omega
  have b : 2*(n.primeFactors.card+t)+1 = 2*n.primeFactors.card+(n.minFac-2) := by omega
  rw [a,b, ← ArithmeticFunction.sigma_one_apply] at ub
  have prod := Nat.ordProj_mul_ordCompl_eq_self (ArithmeticFunction.sigma 1 n) 2
  rw [Nat.mul_assoc, ← mul_pow, prod]
  exact ub

theorem orbit_product (u : ℕ → ℕ) (odd : ∀ j, Odd (u j)) (positive : ∀ j, 1 < u j)
    (step : ∀ j, u (j+1) = ordCompl[2] (ArithmeticFunction.sigma 1 (u j))) (k : ℕ) :
    (∏ j ∈ Finset.range k, ((u j).minFac-2)*(ordProj[2] (ArithmeticFunction.sigma 1 (u j)))^2) *
        (u k)^2 ≤
      (∏ j ∈ Finset.range k, (2*(u j).primeFactors.card+((u j).minFac-2)))*(u 0)^2 := by
  let A j := ((u j).minFac-2)*(ordProj[2] (ArithmeticFunction.sigma 1 (u j)))^2
  let B j := 2*(u j).primeFactors.card+((u j).minFac-2)
  change (∏ j ∈ Finset.range k, A j)*(u k)^2 ≤ (∏ j ∈ Finset.range k, B j)*(u 0)^2
  induction k with
  | zero => simp
  | succ k ih =>
    have one : A k*(u (k+1))^2 ≤ B k*(u k)^2 := by
      rw [step]; exact step_bound (odd k) (positive k)
    have both := Nat.mul_le_mul ih one
    rw [Finset.prod_range_succ,Finset.prod_range_succ]
    refine Nat.le_of_mul_le_mul_right ?_ (show 0 < (u k)^2 by have := positive k; positivity)
    · calc
        _ = ((∏ j ∈ Finset.range k, A j)*(u k)^2)*(A k*(u (k+1))^2) := by ring
        _ ≤ _ := both
        _ = _ := by ring


private lemma measured (u : ℕ → ℕ) (odd : ∀ j, Odd (u j)) (positive : ∀ j, 1 < u j)
    (step : ∀ j, u (j+1) = ordCompl[2] (ArithmeticFunction.sigma 1 (u j)))
    (k : ℕ) (ge : u 0 ≤ u k) :
    (∏ j ∈ Finset.range k, ((u j).minFac-2)*(ordProj[2] (ArithmeticFunction.sigma 1 (u j)))^2) ≤
    (∏ j ∈ Finset.range k, (2*(u j).primeFactors.card+((u j).minFac-2))) := by
  have h := orbit_product u odd positive step k
  have z := Nat.mul_le_mul_left
    (∏ j ∈ Finset.range k, ((u j).minFac-2)*(ordProj[2] (ArithmeticFunction.sigma 1 (u j)))^2)
    (Nat.pow_le_pow_left ge 2)
  have := positive 0
  exact Nat.le_of_mul_le_mul_right (z.trans h) (by positivity)


open OMA.S_arxiv_2506_01830 Filter

lemma R_of_odd {n : ℕ} (h : n % 2 = 1) : R n = ArithmeticFunction.sigma 1 n := by
  simp [R, h]

lemma R_of_even {n : ℕ} (h : n % 2 = 0) : R n = n / 2 := by
  simp [R, h]

lemma ordCompl_odd {n : ℕ} (hn : n ≠ 0) : ordCompl[2] n % 2 = 1 := by
  have := Nat.not_dvd_ordCompl Nat.prime_two hn
  omega

/-- From any `n > 0`, halving reaches the odd part of `n`. -/
lemma reach_ordCompl : ∀ n : ℕ, 0 < n → ∃ j : ℕ, R^[j] n = ordCompl[2] n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
      have hm : 0 < m := by omega
      obtain ⟨j, hj⟩ := ih m (by omega) hm
      refine ⟨j + 1, ?_⟩
      rw [Function.iterate_succ_apply, R_of_even h, Nat.mul_div_cancel_left _ (by norm_num), hj]
      have := Nat.ordCompl_self_pow_mul m 1 Nat.prime_two
      rw [pow_one] at this
      exact this.symm
    · refine ⟨0, ?_⟩
      have hnd : ¬ 2 ∣ n := by omega
      simp [(Nat.ordCompl_eq_self_iff_zero_or_not_dvd n Nat.prime_two).mpr (Or.inr hnd)]

/-- Exclude a closed trajectory of nonunit odd terms obeying the whole-period bound. -/
def H1 : Prop := ∀ u : ℕ → ℕ, (∀ j, Odd (u j)) → (∀ j, 1 < u j) →
    (∀ j, u (j+1) = ordCompl[2] (ArithmeticFunction.sigma 1 (u j))) →
    ∀ k : ℕ, 0 < k → (∏ j ∈ Finset.range k, ((u j).minFac-2)*(ordProj[2] (ArithmeticFunction.sigma 1 (u j)))^2) ≤
      (∏ j ∈ Finset.range k, (2*(u j).primeFactors.card+((u j).minFac-2))) → u k ≠ u 0

/-- Exclude escape to infinity from a start obeying the bound on every prefix. -/
def H2 : Prop := ∀ u : ℕ → ℕ, (∀ j, Odd (u j)) → (∀ j, 1 < u j) →
    (∀ j, u (j+1) = ordCompl[2] (ArithmeticFunction.sigma 1 (u j))) →
    (∀ k : ℕ, (∏ j ∈ Finset.range k, ((u j).minFac-2)*(ordProj[2] (ArithmeticFunction.sigma 1 (u j)))^2) ≤
      (∏ j ∈ Finset.range k, (2*(u j).primeFactors.card+((u j).minFac-2)))) → ¬ Tendsto u atTop atTop

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2506_01830.main := by
  intro hcycle hescape
  classical
  by_contra! failure
  let bad := fun b : ℕ => 0 < b ∧ ¬ ∃ j : ℕ, R^[j] b = 1
  have someBad : ∃ b, bad b := by
    obtain ⟨b,hb,h⟩ := failure
    exact ⟨b,hb,fun ⟨j,hj⟩ => h j hj⟩
  let b := Nat.find someBad
  have hb : bad b := Nat.find_spec someBad
  have least : ∀ x, bad x → b ≤ x := fun x hx => Nat.find_min' someBad hx
  have transfer {x z : ℕ} (hx : bad x) (hz : 0 < z) (j : ℕ) (eq : R^[j] x = z) : bad z := by
    refine ⟨hz, fun ⟨l,hl⟩ => hx.2 ⟨l+j,?_⟩⟩
    rw [Function.iterate_add_apply,eq,hl]
  have odd : Odd b := by
    apply Nat.odd_iff.mpr
    rcases Nat.mod_two_eq_zero_or_one b with he | he
    · have p := hb.1
      have hsmall := least (b/2) (transfer hb (by omega) 1 (by simpa using R_of_even he))
      omega
    · exact he
  let T := fun x : ℕ => ordCompl[2] (ArithmeticFunction.sigma 1 x)
  let u := fun j : ℕ => T^[j] b
  have step : ∀ j, u (j+1) = T (u j) := fun j => Function.iterate_succ_apply' T j b
  have state : ∀ j, Odd (u j) ∧ bad (u j) := by
    intro j
    induction j with
    | zero => exact ⟨odd,hb⟩
    | succ j ih =>
      have hp := (ArithmeticFunction.sigma_pos_iff (k:=1) (n:=u j)).mpr ih.2.1
      have nextOdd : Odd (T (u j)) := Nat.odd_iff.mpr (ordCompl_odd hp.ne')
      obtain ⟨r,hr⟩ := reach_ordCompl _ hp
      rw [step]
      refine ⟨nextOdd,transfer ih.2 (by obtain ⟨v,hv⟩ := nextOdd; omega) (r+1) ?_⟩
      rw [Function.iterate_succ_apply, R_of_odd (Nat.odd_iff.mp ih.1)]
      exact hr
  have oddAt := fun j => (state j).1
  have gt (j : ℕ) : 1 < u j := by
    have h := (state j).2
    have ne : u j ≠ 1 := fun he => h.2 ⟨0,he⟩
    have pos := h.1
    omega
  have noRepeat (a c : ℕ) (hac : a < c) : u a ≠ u c := by
    intro eq
    let v := fun i : ℕ => u (a+i)
    have ov := fun i => oddAt (a+i)
    have gv := fun i => gt (a+i)
    have sv : ∀ i, v (i+1) = ordCompl[2] (ArithmeticFunction.sigma 1 (v i)) :=
      fun i => step (a+i)
    have vO : ∀ i, Odd (v i) := ov
    have vG : ∀ i, 1 < v i := gv
    have ret : v (c-a) = v 0 := by dsimp [v]; simpa [Nat.add_sub_cancel' hac.le] using eq.symm
    exact hcycle v vO vG sv (c-a) (by omega) (measured v vO vG sv _ ret.ge) ret
  have inj : Function.Injective u := by
    intro a c eq
    rcases lt_trichotomy a c with h | h | h
    · exact (noRepeat _ _ h eq).elim
    · exact h
    · exact (noRepeat _ _ h eq.symm).elim
  exact hescape u oddAt gt step (fun k => measured u oddAt gt step k (least _ (state k).2))
    inj.nat_tendsto_atTop

end OMA.R_arxiv_2506_01830_R2
