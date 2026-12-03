import OMAReductions.R_Erdos1052_erdos_1052_R2
import Mathlib
/-!
A fixed odd core only allows finitely many binary exponents when its
large simple prime factors form two disjoint chains with the same
sequence of power-of-two increments. Their initial primes may vary.

The two endpoint primes are related by a power-of-two shift and their
product is a fixed rational multiple of the binary factor. The odd part
of a large exponent forces a divisibility in the difference of the
starting primes. For an exponent that is itself a power of two, the
order of two modulo each endpoint forces stronger congruences.

To remove the bounds on the initial primes, first bound the smaller
one from the normalized product. If the larger start grows without
bound, this forces bounded integral errors along the smaller chain.
The bounded affine-chain lemma from my single-chain reduction applies
to a long prefix. A short prefix instead gives a positive integral
error smaller than one.
-/


namespace UnitaryPrimeChain

private theorem two_le_pow {t : ℕ} (ht : 0 < t) : (2 : ℤ) ≤ 2 ^ t := by
  simpa using pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) (show 1 ≤ t by omega)

theorem good_prefix {D B L : ℕ} (positive : 0 < D) (t : ℕ → ℕ) (e : ℕ → ℤ)
    (bounded : ∀ i ≤ L, -(B : ℤ) ≤ e i ∧ e i ≤ B)
    (step : ∀ i < L, 0 < t i ∧ e (i+1) + D = (2 : ℤ) ^ t i * e i)
    {i : ℕ} (room : i + (2*B+1) ≤ L) : 0 < e i ∧ e i ≤ D := by
  have iLe : i ≤ L := by omega
  constructor
  · by_contra! nonpositive
    have descent : ∀ k, i+k ≤ L → e (i+k) + k ≤ e i ∧ e (i+k) ≤ 0 := by
      intro k
      induction k with
      | zero => intro _; simpa using And.intro (le_refl (e i)) nonpositive
      | succ k ih =>
        intro enough
        have fewer : i+k ≤ L := by omega
        obtain ⟨rate, nonpos⟩ := ih fewer
        obtain ⟨exp, eq⟩ := step (i+k) (by omega)
        have signed := mul_le_mul_of_nonpos_right (two_le_pow exp) nonpos
        have same : i + (k+1) = i+k+1 := by omega
        rw [same]
        push_cast
        constructor <;> omega
    obtain ⟨lower,_⟩ := bounded (i + (2*B+1)) room
    obtain ⟨dec,_⟩ := descent (2*B+1) room
    have upper := (bounded i iLe).2
    push_cast at dec
    omega
  · by_contra! large
    have ascent : ∀ k, i+k ≤ L → e i + k ≤ e (i+k) ∧ D < e (i+k) := by
      intro k
      induction k with
      | zero => intro _; simpa using And.intro (le_refl (e i)) large
      | succ k ih =>
        intro enough
        have fewer : i+k ≤ L := by omega
        obtain ⟨rate, above⟩ := ih fewer
        obtain ⟨exp, eq⟩ := step (i+k) (by omega)
        have signed := mul_le_mul_of_nonneg_right (two_le_pow exp)
          (show 0 ≤ e (i+k) by omega)
        have same : i + (k+1) = i+k+1 := by omega
        rw [same]
        push_cast
        constructor <;> omega
    obtain ⟨_,upper⟩ := bounded (i + (2*B+1)) room
    obtain ⟨inc,_⟩ := ascent (2*B+1) room
    have lower := (bounded i iLe).1
    push_cast at inc
    omega

theorem exponent_unique {D x : ℤ} {s t : ℕ} (hx : 0 < x)
    (slo : D < (2 : ℤ)^s*x) (shi : (2 : ℤ)^s*x ≤ 2*D)
    (tlo : D < (2 : ℤ)^t*x) (thi : (2 : ℤ)^t*x ≤ 2*D) : s=t := by
  have impossible {a b : ℕ} (ab : a < b)
      (al : D < (2 : ℤ)^a*x) (bh : (2 : ℤ)^b*x ≤ 2*D) : False := by
    have powers := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2)
      (show a+1 ≤ b by omega)
    have prod := mul_le_mul_of_nonneg_right powers hx.le
    rw [pow_succ, mul_right_comm] at prod
    linarith
  rcases lt_trichotomy s t with earlier | eq | later
  · exact (impossible earlier slo thi).elim
  · exact eq
  · exact (impossible later tlo shi).elim

theorem good_deterministic {D : ℕ} {x y z : ℤ} {s t : ℕ}
    (hx : 0 < x) (hy : 0 < y ∧ y ≤ D) (hz : 0 < z ∧ z ≤ D)
    (hs : y + D = (2 : ℤ)^s*x) (ht : z + D = (2 : ℤ)^t*x) :
    s=t ∧ y=z := by
  have eq : s=t := exponent_unique (D := (D : ℤ)) (s := s) (t := t) hx (by rw [← hs]; omega) (by rw [← hs]; omega)
    (by rw [← ht]; omega) (by rw [← ht]; omega)
  exact ⟨eq, by rw [eq] at hs; omega⟩

theorem finite_collision {D : ℕ} (e : ℕ → ℤ)
    (inBounds : ∀ i ≤ D, 0 < e i ∧ e i ≤ D) :
    ∃ i j : ℕ, i < j ∧ j ≤ D ∧ e i = e j := by
  classical
  let f : Fin (D+1) → Fin D := fun i =>
    ⟨(e i).toNat-1, by
      obtain ⟨low,high⟩ := inBounds i (by have := i.isLt; omega)
      omega⟩
  have ne : ¬ Function.Injective f := by
    intro injective
    have size := Fintype.card_le_of_injective f injective
    simp only [Fintype.card_fin] at size
    omega
  rw [Function.not_injective_iff] at ne
  obtain ⟨i,j,same,different⟩ := ne
  have eq : e i=e j := by
    have hv := congrArg Fin.val same
    change (e i).toNat-1 = (e j).toNat-1 at hv
    obtain ⟨li,hi⟩ := inBounds i (by have := i.isLt; omega)
    obtain ⟨lj,hj⟩ := inBounds j (by have := j.isLt; omega)
    omega
  rcases lt_or_gt_of_ne different with ij | ji
  · exact ⟨i,j,ij,by have := j.isLt; omega,eq⟩
  · exact ⟨j,i,ji,by have := i.isLt; omega,eq.symm⟩

theorem bounded_multiplier {D : ℕ} {x y : ℤ} {t : ℕ}
    (hx : 0 < x) (hy : y ≤ D) (eq : y+D = (2 : ℤ)^t*x) :
    (2 : ℕ)^t ≤ 2*D := by
  have one : 1 ≤ x := by omega
  have up : (2 : ℤ)^t * 1 ≤ (2 : ℤ)^t*x :=
    mul_le_mul_of_nonneg_left one (by positivity)
  have hi : (2 : ℤ)^t ≤ 2*(D : ℤ) := by omega
  exact_mod_cast hi


open Function

theorem finite_return {X : Type*} [Fintype X] (f : X → X) (hf : Injective f) (x : X) :
    ∃ k, 0 < k ∧ k ≤ Fintype.card X ∧ f^[k] x=x := by
  let g : Fin (Fintype.card X+1) → X := fun i => f^[i.val] x
  have notInjective : ¬ Injective g := by
    intro hi
    have size := Fintype.card_le_of_injective g hi
    simp only [Fintype.card_fin] at size
    omega
  obtain ⟨i,j,heq,hne⟩ := Function.not_injective_iff.mp notInjective
  have repeatValue (a b : Fin (Fintype.card X+1)) (ab : a < b) (same : g a=g b) :
      ∃ k, 0 < k ∧ k ≤ Fintype.card X ∧ f^[k] x=x := by
    have av : a.val < b.val := ab
    have bv := b.isLt
    let k := b.val-a.val
    have eq : a.val+k=b.val := by dsimp [k]; omega
    change f^[a.val] x=f^[b.val] x at same
    rw [← eq,Function.iterate_add_apply] at same
    exact ⟨k,by dsimp [k]; omega,by dsimp [k]; omega,((hf.iterate a.val) same).symm⟩
  rcases lt_or_gt_of_ne hne with ij | ji
  · exact repeatValue i j ij heq
  · exact repeatValue j i ji heq.symm

theorem same_good_path {N D : ℕ} (t : ℕ → ℕ) (e : ℕ → ℤ)
    (good : ∀ i ≤ N, 0 < e i ∧ e i ≤ D)
    (step : ∀ i < N, e (i+1)+D=(2 : ℤ)^t i*e i)
    {i h : ℕ} (equal : e i=e (i+h)) :
    ∀ s, i+h+s ≤ N → e (i+s)=e (i+h+s) := by
  intro s
  induction s with
  | zero => intro _; simpa using equal
  | succ s ih =>
    intro enough
    have same := ih (by omega)
    have a : i+s < N := by omega
    have b : i+h+s < N := by omega
    have eq := step (i+h+s) b
    rw [← same] at eq
    have paired := good_deterministic (good _ a.le).1 (good _ (by omega)) (good _ (by omega))
      (step (i+s) a) eq
    simpa only [Nat.succ_eq_add_one,Nat.add_assoc] using paired.2

theorem same_good_exponents {N D : ℕ} (t : ℕ → ℕ) (e : ℕ → ℤ)
    (good : ∀ i ≤ N, 0 < e i ∧ e i ≤ D)
    (step : ∀ i < N, e (i+1)+D=(2 : ℤ)^t i*e i)
    {i h : ℕ} (equal : e i=e (i+h)) {s : ℕ} (enough : i+h+s < N) :
    t (i+s)=t (i+h+s) := by
  have a : i+s < N := by omega
  have same := same_good_path t e good step equal s enough.le
  have eq := step (i+h+s) enough
  rw [← same] at eq
  exact (good_deterministic (good _ a.le).1 (good _ (by omega)) (good _ (by omega))
    (step (i+s) a) eq).1

theorem same_blocks {N D : ℕ} (t : ℕ → ℕ) (e : ℕ → ℤ)
    (good : ∀ i ≤ N, 0 < e i ∧ e i ≤ D)
    (step : ∀ i < N, e (i+1)+D=(2 : ℤ)^t i*e i)
    {i h : ℕ} (equal : e i=e (i+h)) (k j : ℕ)
    (hj : j < h) (room : i+h*(k+1) ≤ N) :
    t (i+h*k+j)=t (i+j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    change i+h*(k+1+1) ≤ N at room
    rw [Nat.mul_succ] at room ⊢
    have room' : i+h*(k+1) ≤ N := by omega
    have blocksEq : h*(k+1)=h*k+h := Nat.mul_succ h k
    have enough : i+h+(h*k+j) < N := by omega
    have current := same_good_exponents t e good step equal enough
    have eq : i+h+(h*k+j)=i+(h*k+h)+j := by omega
    have eq' : i+(h*k+j)=i+h*k+j := by omega
    rw [eq,eq'] at current
    exact current.symm.trans (ih room')

private def run {R : Type*} [Ring R] (t : ℕ → ℕ) (a : ℕ) : ℕ → R → R
  | 0,x => x
  | k+1,x => (2 : R)^t (a+k) * run t a k x - 1

theorem run_same {R : Type*} [Ring R] (t : ℕ → ℕ) {a b l : ℕ}
    (same : ∀ j < l, t (a+j)=t (b+j)) (x : R) :
    run t a l x=run t b l x := by
  induction l with
  | zero => rfl
  | succ l ih =>
    simp only [run,same l (by omega),ih (fun j hj => same j (by omega))]

theorem run_injective {r : ℕ} [Fact r.Prime] (oddPrime : r ≠ 2) (t : ℕ → ℕ) (a l : ℕ) :
    Injective (run (R := ZMod r) t a l) := by
  have prime : r.Prime := Fact.out
  have two : (2 : ZMod r) ≠ 0 := by
    rw [← Nat.cast_two,ne_eq,ZMod.natCast_eq_zero_iff]
    exact fun divides => oddPrime ((Nat.dvd_prime Nat.prime_two).mp divides |>.resolve_left
      prime.ne_one)
  induction l with
  | zero => exact injective_id
  | succ l ih =>
    intro x y eq
    simp only [run] at eq
    have product := sub_left_inj.mp eq
    exact ih (mul_left_cancel₀ (pow_ne_zero _ two) product)

theorem run_value (p t : ℕ → ℕ) {N : ℕ}
    (relation : ∀ i < N, p (i+1)+1=(2 : ℕ)^t i*p i)
    (r a l : ℕ) (bound : a+l ≤ N) :
    run t a l (p a : ZMod r)=(p (a+l) : ZMod r) := by
  induction l with
  | zero => simp [run]
  | succ l ih =>
    have eq := congrArg (fun z : ℕ => (z : ZMod r)) (relation (a+l) (by omega))
    push_cast at eq
    have adjusted : a+(l+1)=a+l+1 := by omega
    simp only [run,ih (by omega),adjusted]
    exact (eq_sub_iff_add_eq.mpr eq).symm

theorem run_by_period {N D : ℕ} (p t : ℕ → ℕ) (e : ℕ → ℤ)
    (good : ∀ i ≤ N, 0 < e i ∧ e i ≤ D)
    (step : ∀ i < N, e (i+1)+D=(2 : ℤ)^t i*e i)
    (relation : ∀ i < N, p (i+1)+1=(2 : ℕ)^t i*p i)
    {i h : ℕ} (equal : e i=e (i+h)) (r k : ℕ) (bound : i+h*k ≤ N) :
    (run (R := ZMod r) t i h)^[k] (p i : ZMod r)=(p (i+h*k) : ZMod r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have short : i+h*k ≤ N := by
      rw [Nat.mul_succ] at bound
      omega
    have pair : i+h*k+h ≤ N := by
      rw [Nat.mul_succ] at bound
      omega
    rw [Function.iterate_succ_apply',ih short]
    have exponents : ∀ j < h, t (i+j)=t ((i+h*k)+j) :=
      fun j hj => (same_blocks t e good step equal k j hj bound).symm
    rw [run_same t exponents,run_value p t relation r (i+h*k) h pair,Nat.mul_succ]
    rw [Nat.add_assoc]

/-- A finite prime chain with bounded integral affine errors has uniformly
    bounded length, once its first prime, the error denominator, and the
    error bound are fixed. -/
theorem bounded_prime_chain (start D B : ℕ) (Dpos : 0 < D) :
    ∃ limit : ℕ, ∀ (L : ℕ) (p t : ℕ → ℕ) (e : ℕ → ℤ),
      p 0=start →
      (∀ i ≤ L, (p i).Prime ∧ p i≠2) →
      (∀ i ≤ L, -(B : ℤ) ≤ e i ∧ e i ≤ B) →
      (∀ i < L, 0 < t i ∧ p (i+1)+1=(2 : ℕ)^t i*p i ∧
        e (i+1)+D=(2 : ℤ)^t i*e i) →
      L ≤ limit := by
  let M := (2*D)^D*start
  let N := D+D*M
  refine ⟨N+(2*B+1),?_⟩
  intro L p t e initial primes bounded step
  by_contra! long
  have nLe : N ≤ L := by omega
  have dLe : D ≤ N := by dsimp [N]; omega
  have good (i : ℕ) (hi : i ≤ N) : 0 < e i ∧ e i ≤ D :=
    good_prefix Dpos t e bounded (fun j hj => ⟨(step j hj).1,(step j hj).2.2⟩)
      (by omega)
  have es (i : ℕ) (hi : i < N) : e (i+1)+D=(2 : ℤ)^t i*e i :=
    (step i (hi.trans_le nLe)).2.2
  have ps (i : ℕ) (hi : i < N) : p (i+1)+1=(2 : ℕ)^t i*p i :=
    (step i (hi.trans_le nLe)).2.1
  have small (j : ℕ) (hj : j ≤ D) : p j ≤ (2*D)^j*start := by
    induction j with
    | zero => simp [initial]
    | succ j ih =>
      have jn : j < N := by omega
      have coeff := bounded_multiplier (good j jn.le).1 (good (j+1) (by omega)).2
        (es j jn)
      have mulBound := Nat.mul_le_mul_right (p j) coeff
      have next : p (j+1) ≤ (2*D)*p j := by have rel := ps j jn; omega
      refine next.trans ((Nat.mul_le_mul_left (2*D) (ih (by omega))).trans_eq ?_)
      rw [pow_succ']
      ring
  obtain ⟨i,j,ij,jd,repeatState⟩ := finite_collision e
    (fun x hx => good x (hx.trans dLe))
  let h := j-i
  have hPos : 0 < h := by dsimp [h]; omega
  have hLe : h ≤ D := by dsimp [h]; omega
  have addH : i+h=j := by dsimp [h]; omega
  have states : e i=e (i+h) := by rwa [addH]
  let r := p i
  have rp : r.Prime ∧ r≠2 := primes i (by omega)
  let : Fact r.Prime := ⟨rp.1⟩
  have rLe : r ≤ M := by
    apply (small i (by omega)).trans
    apply Nat.mul_le_mul_right start
    exact pow_le_pow_right₀ (by omega) (by omega)
  let f := run (R := ZMod r) t i h
  obtain ⟨cycles,cp,cr,returnZero⟩ :=
    finite_return f (run_injective rp.2 t i h) (0 : ZMod r)
  have productLe : h*cycles ≤ D*M := Nat.mul_le_mul hLe (cr.trans (by simpa using rLe))
  have inRange : i+h*cycles ≤ N := by dsimp [N]; omega
  have primeRange : i+h*cycles ≤ L := inRange.trans nLe
  have z := run_by_period p t e good es ps states r cycles inRange
  have z0 : (p i : ZMod r)=0 := ZMod.natCast_self r
  rw [z0] at z
  change f^[cycles] 0 = (p (i+h*cycles) : ZMod r) at z
  rw [returnZero] at z
  have divides : r ∣ p (i+h*cycles) := (ZMod.natCast_eq_zero_iff _ _).mp z.symm
  have eq := ((Nat.dvd_prime (primes _ primeRange).1).mp divides).resolve_left rp.1.ne_one
  have rise (a : ℕ) (ha : a < L) : p a < p (a+1) := by
    obtain ⟨tp,eqp,_⟩ := step a ha
    have twoPow : 2 ≤ (2 : ℕ)^t a := by
      simpa using pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) (show 1 ≤ t a by omega)
    have cc := Nat.mul_le_mul_right (p a) twoPow
    have positive := (primes a ha.le).1.two_le
    omega
  have riseAll (a k : ℕ) (ak : a+k ≤ L) : p a ≤ p (a+k) := by
    induction k with
    | zero => simp
    | succ k ih => exact (ih (by omega)).trans (rise (a+k) (by omega)).le
  have positiveProduct : 0 < h*cycles := Nat.mul_pos hPos cp
  have ii := rise i (by omega)
  have jj := riseAll (i+1) (h*cycles-1) (by omega)
  have same : i+1+(h*cycles-1)=i+h*cycles := by omega
  rw [same] at jj
  have impossible := ii.trans_le jj
  change p i=p (i+h*cycles) at eq
  omega

end UnitaryPrimeChain


namespace UnitaryTwinChains

/-- If a prime divisor of 2^a+1 is larger than 2^W+1, and a ≤ 3W,
then its predecessor is divisible by the odd part of a. -/
theorem odd_part_dvd_predecessor {p a s b W : ℕ} (prime : p.Prime)
    (big : 2^W+1 < p) (shape : a=2^s*b) (odd : Odd b) (exponentBound : a ≤ 3*W)
    (divisor : p ∣ 2^a+1) : b ∣ p-1 := by
  let : Fact p.Prime := ⟨prime⟩
  let u : ZMod p := (2 : ZMod p)^(2^s : ℕ)
  obtain ⟨bHalf,bEq⟩ := odd
  have bOdd : Odd b := ⟨bHalf,bEq⟩
  have eval : u^b = -1 := by
    have z := (ZMod.natCast_eq_zero_iff (2^a+1) p).mpr divisor
    push_cast at z
    dsimp [u]
    rw [← pow_mul,← shape]
    exact eq_neg_of_add_eq_zero_left z
  have sign : (-u)^b=1 := by rw [bOdd.neg_pow,eval,neg_neg]
  let t := orderOf (-u)
  have tdvd : t ∣ b := orderOf_dvd_of_pow_eq_one sign
  have positive : 0 < t := Nat.pos_of_dvd_of_pos tdvd (by omega)
  have power : (-u)^t=1 := pow_orderOf_eq_one (-u)
  have oddT : Odd t := bOdd.of_dvd_nat tdvd
  have nonzero : -u ≠ 0 := by
    intro zero
    rw [zero,zero_pow (by omega : b≠0)] at sign
    exact zero_ne_one sign
  have ordBound : t∣p-1 := ZMod.orderOf_dvd_card_sub_one nonzero
  have exactOrder : t=b := by
    obtain ⟨v,identity⟩ := tdvd
    by_contra notEqual
    have vDvd : v∣b := ⟨t,by rw [identity,Nat.mul_comm]⟩
    have vOdd := Nat.odd_iff.mp (bOdd.of_dvd_nat vDvd)
    have vt : 3 ≤ v := by
      have neOne : v≠1 := by
        intro h
        apply notEqual
        simpa [h] using identity.symm
      omega
    have scale : 3*(2^s*t) ≤ a := calc
      3*(2^s*t) = 2^s*t*3 := by ac_rfl
      _ ≤ 2^s*t*v := Nat.mul_le_mul_left _ vt
      _ = a := by rw [shape,identity,Nat.mul_assoc]
    have shortExp : 2^s*t ≤ W := by omega
    rw [oddT.neg_pow] at power
    have z : ((2^(2^s*t)+1 : ℕ) : ZMod p)=0 := by
      push_cast
      rw [pow_mul]
      change u^t+1=0
      have e : u^t = -1 := by simpa using congrArg Neg.neg power
      simp [e]
    have smallDvd := (ZMod.natCast_eq_zero_iff _ p).mp z
    have small := Nat.le_of_dvd (Nat.succ_pos _) smallDvd
    have cap : 2^(2^s*t)+1 ≤ 2^W+1 := Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) shortExp) 1
    omega
  simpa [exactOrder] using ordBound

/-- Two large prime divisors of the same binary factor have a common
congruence. When their difference is a shift by a power of two, the odd
part of the exponent already divides the unshifted difference. -/
theorem odd_part_dvd_start_gap {p q a s b W gap : ℕ}
    (pPrime : p.Prime) (qPrime : q.Prime) (pBig : 2^W+1 < p) (qBig : 2^W+1 < q)
    (shape : a=2^s*b) (odd : Odd b) (bound : a≤3*W)
    (dp : p∣2^a+1) (dq : q∣2^a+1) (difference : p+2^W*gap=q) :
    b∣gap := by
  have bp := odd_part_dvd_predecessor pPrime pBig shape odd bound dp
  have bq := odd_part_dvd_predecessor qPrime qBig shape odd bound dq
  have bd := Nat.dvd_sub bq bp
  have pPos := pPrime.pos
  have equals : q-1-(p-1)=2^W*gap := by omega
  rw [equals] at bd
  exact (odd.coprime_two_right.pow_right W).dvd_of_dvd_mul_left bd


/-- An odd prime divisor of a Fermat number is one modulo twice its
exponent. -/
theorem fermat_predecessor {p s : ℕ} (prime : p.Prime) (pOdd : p≠2)
    (divisor : p∣2^(2^s)+1) : 2^(s+1)∣p-1 := by
  let : Fact p.Prime := ⟨prime⟩
  let x : ZMod p := 2
  have hx : x≠0 := by
    intro z
    have divides := (ZMod.natCast_eq_zero_iff 2 p).mp z
    have le := Nat.le_of_dvd (by decide : 0 < 2) divides
    exact pOdd (le_antisymm le prime.two_le)
  have hxneg : x^(2^s : ℕ) = -1 := by
    have z := (ZMod.natCast_eq_zero_iff _ p).mpr divisor
    push_cast at z
    exact eq_neg_of_add_eq_zero_left z
  have other : (-1 : ZMod p)≠1 := by
    intro h
    have sum : (2 : ZMod p)=0 := by
      calc
        (2 : ZMod p)=1+1 := by norm_num
        _=0 := (congrArg (fun y : ZMod p => y+1) h).symm.trans (neg_add_cancel 1)
    exact hx sum
  have total : x^(2^(s+1) : ℕ)=1 := by
    rw [pow_succ,pow_mul,hxneg]
    norm_num
  have hd := orderOf_dvd_of_pow_eq_one total
  obtain ⟨j,leJ,eqJ⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  have jEq : j=s+1 := by
    by_contra ne
    have jsmall : j ≤ s := by omega
    have div : orderOf x ∣ (2^s : ℕ) := by
      rw [eqJ]
      exact pow_dvd_pow 2 jsmall
    exact other (hxneg.symm.trans (orderOf_dvd_iff_pow_eq_one.mp div))
  have e : orderOf x=2^(s+1) := eqJ.trans (congrArg ((2 : ℕ)^·) jEq)
  rw [← e]
  exact ZMod.orderOf_dvd_card_sub_one hx

private theorem factor_forces_core_divisibility {D K p q a s b W : ℕ}
    (Dpos : 0 < D) (pPrime : p.Prime) (qPrime : q.Prime)
    (pBig : 2^W+1 < p) (qBig : 2^W+1 < q) (shape : a=2^s*b)
    (odd : Odd b) (nontrivial : 1 < b) (bound : a ≤ 3*W)
    (identity : D*(p*q)=K*(2^a+1)) : 2^s ≤ D := by
  have oddMod := Nat.odd_iff.mp odd
  have three : 3 ≤ b := by omega
  have leExp : 2^s ≤ W := by
    have cap : 2^s*3 ≤ a := by rw [shape]; exact Nat.mul_le_mul_left _ three
    omega
  let F := 2^(2^s)+1
  have divF : F∣2^a+1 := by
    rw [shape,pow_mul,← one_pow b]
    exact Odd.nat_add_dvd_pow_add_pow (2^(2^s)) 1 odd
  have Fpos : 0 < F := by dsimp [F]; positivity
  have small : F ≤ 2^W+1 := by dsimp [F]; exact Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) leExp) 1
  have co (r : ℕ) (pr : r.Prime) (big : 2^W+1 < r) : F.Coprime r := by
    apply Nat.Coprime.symm
    apply (pr.coprime_iff_not_dvd).mpr
    intro div
    exact (small.trans_lt big).not_ge (Nat.le_of_dvd Fpos div)
  have divAll : F∣D*(p*q) := by rw [identity]; exact dvd_mul_of_dvd_right divF K
  have divCore : F∣D := ((co p pPrime pBig).mul_right (co q qPrime qBig)).dvd_of_dvd_mul_right divAll
  exact (Nat.lt_two_pow_self (n:=2^s)).le.trans
    ((Nat.le_succ _).trans (Nat.le_of_dvd Dpos divCore))

private theorem fermat_core_agrees {D K p q s : ℕ} (pPrime : p.Prime) (qPrime : q.Prime)
    (pOdd : p≠2) (qOdd : q≠2)
    (dp : p∣2^(2^s)+1) (dq : q∣2^(2^s)+1)
    (large : D+K < 2^s) (identity : D*(p*q)=K*(2^(2^s)+1)) : D=K := by
  let m := (2 : ℕ)^(s+1)
  have pMod : 1 ≡ p [MOD m] := (Nat.modEq_iff_dvd' pPrime.one_le).mpr
    (fermat_predecessor pPrime pOdd dp)
  have qMod : 1 ≡ q [MOD m] := (Nat.modEq_iff_dvd' qPrime.one_le).mpr
    (fermat_predecessor qPrime qOdd dq)
  have binary : 1 ≡ 2^(2^s)+1 [MOD m] := by
    apply (Nat.modEq_iff_dvd' (Nat.succ_le_succ (Nat.zero_le (2^(2^s))))).mpr
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
    exact pow_dvd_pow 2 (Nat.lt_two_pow_self (n:=s))
  have agreement : D ≡ K [MOD m] := calc
    D ≡ D*(p*q) [MOD m] := by simpa using (pMod.mul qMod).mul_left D
    _ ≡ K*(2^(2^s)+1) [MOD m] := identity ▸ Nat.ModEq.refl _
    _ ≡ K [MOD m] := by simpa using binary.symm.mul_left K
  have size : (2 : ℕ)^s ≤ m := Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
  exact agreement.eq_of_lt_of_lt (by omega) (by omega)

private theorem square_predecessor {p W : ℕ} (pPos : 0 < p) (wPos : 0 < W)
    (modFour : 4∣p-1) (square : 1 ≡ p*p [MOD 2^W]) :
    2^(W-1)∣p-1 := by
  obtain ⟨v,hv⟩ := modFour
  have pEq : p=4*v+1 := by omega
  have mEq : 2^W=2*2^(W-1) := by
    calc
      2^W = 2^((W-1)+1) := by congr 1; omega
      _ = 2*2^(W-1) := by rw [pow_succ,Nat.mul_comm]
  have squareDvd := (Nat.modEq_iff_dvd' (Nat.mul_pos pPos pPos)).mp square
  have difference : p*p-1 = (p-1)*(p+1) := by
    have h : p*p=(p-1)*(p+1)+1 := by
      rw [pEq]
      simp only [Nat.add_sub_cancel]
      ring
    omega
  have pPlus : p+1=2*(2*v+1) := by omega
  have ordered : (p-1)*(2*(2*v+1))=2*((p-1)*(2*v+1)) := by ring
  rw [mEq,difference,pPlus,ordered] at squareDvd
  have clearTwo := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) squareDvd
  have odd : Odd (2*v+1) := ⟨v,rfl⟩
  exact (odd.coprime_two_left.pow_left (W-1)).dvd_of_dvd_mul_right clearTwo

private theorem fermat_pair_weight_bound {a W p q gap bound : ℕ}
    (wPos : 0 < W) (aBound : 2*W ≤ a) (pPrime : p.Prime) (qPrime : q.Prime)
    (difference : p+2^W*gap=q) (pMod4 : 4∣p-1)
    (pBound : p ≤ 2^W*bound) (qBound : q ≤ 2^W*bound)
    (identity : p*q=2^a+1) : W ≤ 4*bound+1 := by
  have pPos := pPrime.pos
  have qPos := qPrime.pos
  have qMod : p ≡ q [MOD 2^W] := by
    apply (Nat.modEq_iff_dvd' (by omega : p ≤ q)).mpr
    refine ⟨gap,?_⟩
    omega
  have pqMod : 1 ≡ p*q [MOD 2^W] := by
    rw [identity]
    apply (Nat.modEq_iff_dvd' (Nat.succ_le_succ (Nat.zero_le (2^a)))).mpr
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
    exact pow_dvd_pow 2 (show W ≤ a by omega)
  have sq : 1 ≡ p*p [MOD 2^W] := pqMod.trans ((Nat.ModEq.refl p).mul qMod.symm)
  let B := (2 : ℕ)^(W-1)
  have Bpos : 0 < B := by dsimp [B]; positivity
  have twoB : (2 : ℕ)^W=2*B := by
    dsimp [B]
    rw [← pow_succ']
    congr 1
    omega
  have pDvd : B∣p-1 := square_predecessor pPos wPos pMod4 sq
  have more : B∣q-p := by
    refine ⟨2*gap,?_⟩
    rw [twoB] at difference
    calc
      q-p = 2*B*gap := by omega
      _ = B*(2*gap) := by ring
  have qDvd : B∣q-1 := by
    have h := Nat.dvd_add pDvd more
    have e : p-1+(q-p)=q-1 := by omega
    rwa [e] at h
  obtain ⟨c,hc⟩ := pDvd
  obtain ⟨d,hd⟩ := qDvd
  have pEq : p=1+B*c := by omega
  have qEq : q=1+B*d := by omega
  rw [twoB] at pBound qBound
  have cUp : c ≤ 2*bound := by
    have inequality : B*c ≤ B*(2*bound) := by
      rw [show B*(2*bound)=2*B*bound by ring]
      omega
    exact Nat.le_of_mul_le_mul_left inequality Bpos
  have dUp : d ≤ 2*bound := by
    have inequality : B*d ≤ B*(2*bound) := by
      rw [show B*(2*bound)=2*B*bound by ring]
      omega
    exact Nat.le_of_mul_le_mul_left inequality Bpos
  have cPos : 0 < c := by
    by_contra! he
    have eq : c=0 := by omega
    have h := pPrime.two_le
    simp [eq] at pEq
    omega
  have bSq : B*B ∣ (2 : ℕ)^a := by
    dsimp [B]
    rw [← pow_add]
    exact pow_dvd_pow _ (by omega)
  have expansion : p*q=1+B*(c+d)+(B*B)*(c*d) := by rw [pEq,qEq]; ring
  have equality : (2 : ℕ)^a=B*(c+d)+(B*B)*(c*d) := by omega
  rw [equality] at bSq
  have subtract : B*B ∣ B*(c+d) := by
    have dvdRest : B*B∣(B*B)*(c*d) := dvd_mul_right _ _
    exact (Nat.dvd_add_iff_left dvdRest).mpr bSq
  have small := Nat.dvd_of_mul_dvd_mul_left Bpos subtract
  have bLe : B ≤ c+d := Nat.le_of_dvd (by omega) small
  have wLe : W-1 ≤ B := (Nat.lt_two_pow_self (n:=W-1)).le
  omega

/-- An explicit bound for the binary exponent in the balanced two-chain
endpoint equation, with fixed core and starting-prime parameters. -/
theorem bound_twin_endpoint {D K H W a p q gap cap : ℕ}
    (Dpos : 0 < D) (Kpos : 0 < K) (gapPos : 0 < gap)
    (pPrime : p.Prime) (qPrime : q.Prime) (pBig : 2^W+1 < p) (qBig : 2^W+1 < q)
    (pCap : p ≤ 2^W*cap) (qCap : q ≤ 2^W*cap) (shape : a=H+2*W)
    (difference : p+2^W*gap=q) (identity : D*(p*q)=K*(2^a+1)) :
    a ≤ H+2*(H+K+4*cap+1)+D*gap+D+K := by
  by_cases smallW : W ≤ H+K
  · omega
  have wPos : 0 < W := by omega
  have wBig : K < 2^W+1 := by have h := Nat.lt_two_pow_self (n:=W); omega
  have pNeTwo : p≠2 := by
    have h : 0 < (2 : ℕ)^W := by positivity
    omega
  have qNeTwo : q≠2 := by
    have h : 0 < (2 : ℕ)^W := by positivity
    omega
  have perPrime {r : ℕ} (pr : r.Prime) (big : 2^W+1<r)
      (factor : r∣p*q) : r∣2^a+1 := by
    have hd : r∣K*(2^a+1) := by rw [← identity]; exact dvd_mul_of_dvd_right factor D
    refine (pr.dvd_mul.mp hd).resolve_left ?_
    intro divides
    exact (wBig.trans big).not_ge (Nat.le_of_dvd Kpos divides)
  have dp := perPrime pPrime pBig (dvd_mul_right _ _)
  have dq := perPrime qPrime qBig (dvd_mul_left _ _)
  have threeW : a ≤ 3*W := by omega
  obtain ⟨s,b,odd,bin⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : a≠0)
  by_cases one : b=1
  · have pure : a=2^s := by simpa [one] using bin
    by_cases smallA : a ≤ D+K
    · omega
    have eq : D=K := by
      apply fermat_core_agrees (s:=s) pPrime qPrime pNeTwo qNeTwo
      · simpa only [← pure] using dp
      · simpa only [← pure] using dq
      · omega
      · simpa only [← pure] using identity
    have product : p*q=2^a+1 := by
      rw [← eq] at identity
      exact Nat.eq_of_mul_eq_mul_left Dpos identity
    have divisor : 2^(s+1) ∣ p-1 :=
      fermat_predecessor pPrime pNeTwo (by simpa only [← pure] using dp)
    have sPos : 0 < s := by
      by_contra! e
      have e0 : s=0 := by omega
      simp [e0] at pure
      omega
    have modFour : 4 ∣ p-1 :=
      (pow_dvd_pow 2 (show 2 ≤ s+1 by omega)).trans divisor
    have bound := fermat_pair_weight_bound wPos (by omega : 2*W ≤ a)
      pPrime qPrime difference modFour pCap qCap product
    omega
  · have oddMod := Nat.odd_iff.mp odd
    have bLarge : 1 < b := by omega
    have bDvd := odd_part_dvd_start_gap pPrime qPrime pBig qBig bin odd threeW dp dq difference
    have bCap := Nat.le_of_dvd gapPos bDvd
    have sCap := factor_forces_core_divisibility Dpos pPrime qPrime pBig qBig bin odd bLarge threeW identity
    have size : 2^s*b ≤ D*gap := Nat.mul_le_mul sCap bCap
    omega

open scoped BigOperators

private def twinWeight (t : ℕ → ℕ) (i : ℕ) : ℕ :=
  ∑ j ∈ Finset.range i, t j

private theorem weight_succ (t : ℕ → ℕ) (i : ℕ) :
    twinWeight t (i+1)=twinWeight t i+t i := by
  simp [twinWeight, Finset.sum_range_succ]

private theorem chain_bounds {p t : ℕ → ℕ} {L : ℕ} (start : 3 ≤ p 0)
    (steps : ∀ i<L, 0<t i ∧ p (i+1)+1=2^t i*p i) (i : ℕ) (hi : i ≤ L) :
    2^(twinWeight t i)*(p 0-1)+1 ≤ p i ∧ p i ≤ 2^(twinWeight t i)*p 0 := by
  induction i with
  | zero => simp [twinWeight]; omega
  | succ i ih =>
    have prior := ih (by omega)
    obtain ⟨exp,eq⟩ := steps i (by omega)
    have growth : 2 ≤ (2 : ℕ)^t i :=
      by simpa using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 1 ≤ t i by omega)
    rw [weight_succ,pow_add]
    constructor
    · have lo := Nat.mul_le_mul_left ((2 : ℕ)^t i) prior.1
      rw [mul_add,mul_one] at lo
      have lhs : (2 : ℕ)^t i*(2^twinWeight t i*(p 0-1)) =
          2^twinWeight t i*2^t i*(p 0-1) := by ring
      rw [lhs] at lo
      omega
    · have up := Nat.mul_le_mul_left ((2 : ℕ)^t i) prior.2
      have rhs : (2 : ℕ)^t i*(2^twinWeight t i*p 0)=
          2^twinWeight t i*2^t i*p 0 := by ring
      rw [rhs] at up
      omega

private theorem chain_gap {p q t : ℕ → ℕ} {L : ℕ}
    (first : p 0 ≤ q 0) (pSteps : ∀ i<L,0<t i ∧ p (i+1)+1=2^t i*p i)
    (qSteps : ∀ i<L,0<t i ∧ q (i+1)+1=2^t i*q i) (i : ℕ) (hi : i ≤ L) :
    p i+2^twinWeight t i*(q 0-p 0)=q i := by
  induction i with
  | zero => simp [twinWeight]; omega
  | succ i ih =>
    have eq := ih (by omega)
    have lhs := (pSteps i (by omega)).2
    have rhs := (qSteps i (by omega)).2
    rw [weight_succ,pow_add]
    have shifted := congrArg ((2 : ℕ)^t i * ·) eq
    rw [mul_add] at shifted
    have matched : (2 : ℕ)^t i*(2^twinWeight t i*(q 0-p 0))=
        2^twinWeight t i*2^t i*(q 0-p 0) := by ring
    rw [matched] at shifted
    omega

private theorem twin_chain_product (p t : ℕ → ℕ) (L : ℕ)
    (steps : ∀ i<L,0<t i ∧ p (i+1)+1=2^t i*p i) :
    (∏ i ∈ Finset.range (L+1), (p i+1)) =
      (p 0+1)*2^twinWeight t L*(∏ i ∈ Finset.range L,p i) := by
  induction L with
  | zero => simp [twinWeight]
  | succ L ih =>
    have before := ih (fun i hi => steps i (by omega))
    rw [Finset.prod_range_succ,before,(steps L (by omega)).2,weight_succ,pow_add,
      Finset.prod_range_succ]
    ring

private theorem factorization_of_two_power_odd (e z : ℕ) (odd : Odd z) :
    (2^e*z).factorization 2=e := by
  have zNonzero : z≠0 := by obtain ⟨k,eq⟩ := odd; omega
  have divisible : ¬2∣z := by
    have h := Nat.odd_iff.mp odd
    omega
  rw [Nat.factorization_mul (by positivity) zNonzero,Finsupp.add_apply,
    Nat.factorization_pow_self Nat.prime_two,Nat.factorization_eq_zero_of_not_dvd divisible,
    add_zero]

private theorem odd_binary_succ {a : ℕ} (pos : 0<a) : Odd (2^a+1) := by
  obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [pow_succ']
  exact ⟨2^e,rfl⟩

private theorem twin_endpoint_identity {U D K H a L : ℕ} {p q t : ℕ → ℕ}
    (Dodd : Odd D) (Kodd : Odd K) (aPos : 0<a) (pOdd : Odd (p L)) (qOdd : Odd (q L))
    (pSteps : ∀ i<L, 0<t i ∧ p (i+1)+1=2^t i*p i)
    (qSteps : ∀ i<L, 0<t i ∧ q (i+1)+1=2^t i*q i)
    (pPos : ∀ i ≤ L,0<p i) (qPos : ∀ i ≤ L,0<q i)
    (fixed : U*(p 0+1)*(q 0+1)=2^(H+1)*K)
    (prod :
      (2^a+1)*U*(∏ i∈Finset.range (L+1),(p i+1))*(∏ i∈Finset.range (L+1),(q i+1)) =
      2^(a+1)*D*(∏ i∈Finset.range (L+1),p i)*(∏ i∈Finset.range (L+1),q i)) :
    a=H+2*twinWeight t L ∧ D*(p L*q L)=K*(2^a+1) := by
  let W := twinWeight t L
  let P := ∏ i∈Finset.range L,p i
  let Q := ∏ i∈Finset.range L,q i
  have posP : 0<P := Finset.prod_pos fun i hi => pPos i (Nat.le_of_lt (Finset.mem_range.mp hi))
  have posQ : 0<Q := Finset.prod_pos fun i hi => qPos i (Nat.le_of_lt (Finset.mem_range.mp hi))
  have expand := prod
  rw [twin_chain_product p t L pSteps,twin_chain_product q t L qSteps,
    Finset.prod_range_succ,Finset.prod_range_succ] at expand
  change (2^a+1)*U*((p 0+1)*2^W*P)*((q 0+1)*2^W*Q) =
    2^(a+1)*D*(P*p L)*(Q*q L) at expand
  have rearrange : (2^a+1)*(U*(p 0+1)*(q 0+1))*(2^W*2^W)*(P*Q) =
      (2^(a+1)*(D*(p L*q L)))*(P*Q) := by linear_combination expand
  have uniformExp : H+2*W+1=(H+1)+(W+W) := by omega
  rw [fixed,← pow_add] at rearrange
  have cancellation : (2 : ℕ)^(H+2*W+1)*(K*(2^a+1)) =
      2^(a+1)*(D*(p L*q L)) := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos posP posQ)
    rw [uniformExp,pow_add]
    linear_combination rearrange
  have factor := congrArg (fun n : ℕ => n.factorization 2) cancellation
  rw [factorization_of_two_power_odd _ _ (Kodd.mul (odd_binary_succ aPos)),
    factorization_of_two_power_odd _ _ (Dodd.mul (pOdd.mul qOdd))] at factor
  have index : a=H+2*W := by omega
  rw [show H+2*W+1=a+1 by omega] at cancellation
  exact ⟨index,(Nat.eq_of_mul_eq_mul_left (by positivity) cancellation).symm⟩

/-- With a fixed positive odd core and fixed distinct starting primes, two
prime chains sharing every power of two cannot give arbitrarily large
binary exponents in the unitary-perfect equation. -/
theorem twin_chain_exponents_bounded (U D first second : ℕ)
    (UPos : 0<U) (Dodd : Odd D) (three : 3 ≤ first) (ordered : first<second)
    (firstOdd : Odd first) :
    ∃ B : ℕ, ∀ (a L : ℕ) (p q t : ℕ → ℕ), 0<a → p 0=first → q 0=second →
      (∀ i ≤ L,(p i).Prime ∧ (q i).Prime) →
      (∀ i<L,0<t i ∧ p (i+1)+1=2^t i*p i ∧ q (i+1)+1=2^t i*q i) →
      ((2^a+1)*U*(∏ i∈Finset.range (L+1),(p i+1))*(∏ i∈Finset.range (L+1),(q i+1)) =
        2^(a+1)*D*(∏ i∈Finset.range (L+1),p i)*(∏ i∈Finset.range (L+1),q i)) →
      a ≤ B := by
  have startPos : 0<U*(first+1)*(second+1) := by positivity
  obtain ⟨v,K,Kodd,balance⟩ := Nat.exists_eq_two_pow_mul_odd startPos.ne'
  have two : 2∣U*(first+1)*(second+1) := by
    have odd := Nat.odd_iff.mp firstOdd
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by omega : 2∣first+1) U) _
  have vPos : 0<v := by
    by_contra! small
    have zero : v=0 := by omega
    have odd := Nat.odd_iff.mp Kodd
    rw [balance,zero,pow_zero,one_mul] at two
    omega
  obtain ⟨H,rfl⟩ := Nat.exists_eq_succ_of_ne_zero vPos.ne'
  refine ⟨H+2*(H+K+4*second+1)+D*(second-first)+D+K,?_⟩
  intro a L p q t aPos p0 q0 primes steps product
  have pSteps (i : ℕ) (hi : i<L) : 0<t i ∧ p (i+1)+1=2^t i*p i := ⟨(steps i hi).1,(steps i hi).2.1⟩
  have qSteps (i : ℕ) (hi : i<L) : 0<t i ∧ q (i+1)+1=2^t i*q i := ⟨(steps i hi).1,(steps i hi).2.2⟩
  have pBound := chain_bounds (p:=p) (t:=t) (by omega : 3 ≤ p 0) pSteps L le_rfl
  have qBound := chain_bounds (p:=q) (t:=t) (by omega : 3 ≤ q 0) qSteps L le_rfl
  let W := twinWeight t L
  have posPow : 0<(2 : ℕ)^W := by positivity
  have largeP : 2^W+1<p L := by
    have t : (2 : ℕ)^W*2 ≤ 2^W*(p 0-1) := Nat.mul_le_mul_left _ (by omega)
    have h := pBound.1
    change 2^W*(p 0-1)+1 ≤ p L at h
    rw [Nat.mul_comm _ 2] at t
    omega
  have largeQ : 2^W+1<q L := by
    have t : (2 : ℕ)^W*2 ≤ 2^W*(q 0-1) := Nat.mul_le_mul_left _ (by omega)
    have h := qBound.1
    change 2^W*(q 0-1)+1 ≤ q L at h
    rw [Nat.mul_comm _ 2] at t
    omega
  have pPrime := (primes L le_rfl).1
  have qPrime := (primes L le_rfl).2
  have pOdd := pPrime.odd_of_ne_two (by omega)
  have qOdd := qPrime.odd_of_ne_two (by omega)
  have fixed : U*(p 0+1)*(q 0+1)=2^(H+1)*K := by simpa [p0,q0] using balance
  obtain ⟨shape,endpoint⟩ := twin_endpoint_identity Dodd Kodd aPos pOdd qOdd
    pSteps qSteps (fun i hi => (primes i hi).1.pos) (fun i hi => (primes i hi).2.pos) fixed product
  have gap := chain_gap (p:=p) (q:=q) (t:=t) (by omega : p 0 ≤ q 0) pSteps qSteps L le_rfl
  rw [p0,q0] at gap
  have pCap : p L ≤ 2^W*second := by
    refine pBound.2.trans (Nat.mul_le_mul_left _ ?_)
    omega
  have qCap : q L ≤ 2^W*second := by simpa [q0] using qBound.2
  have Dpos : 0<D := by obtain ⟨k,eq⟩ := Dodd; omega
  have Kpos : 0<K := by obtain ⟨k,eq⟩ := Kodd; omega
  exact bound_twin_endpoint Dpos Kpos (by omega : 0<second-first)
    pPrime qPrime largeP largeQ pCap qCap shape gap endpoint


private theorem normalized_identity {U D K H a W P Q first second : ℕ}
    (shape : a=H+2*W)
    (fixed : U*(first+1)*(second+1)=2^(H+1)*K)
    (endpoint : D*(P*Q)=K*(2^a+1)) :
    (2*(D:ℚ))*((P:ℚ)/2^W)*((Q:ℚ)/2^W) =
      (U:ℚ)*(first+1)*(second+1)*(1+1/(2:ℚ)^a) := by
  have initial : (U:ℚ)*(first+1)*(second+1)=2^(H+1)*(K:ℚ) := by exact_mod_cast fixed
  have final : (D:ℚ)*((P:ℚ)*(Q:ℚ))=(K:ℚ)*(2^a+1) := by exact_mod_cast endpoint
  have powA : (2:ℚ)^a=2^H*2^W*2^W := by
    rw [shape,show 2*W=W+W by omega,pow_add,pow_add]
    ring
  rw [initial]
  calc
    (2*(D:ℚ))*((P:ℚ)/2^W)*((Q:ℚ)/2^W) =
        2*((D:ℚ)*((P:ℚ)*(Q:ℚ)))/(2^W*2^W) := by ring
    _ = 2*((K:ℚ)*(2^a+1))/(2^W*2^W) := by rw [final]
    _ = 2^(H+1)*(K:ℚ)*(1+1/(2:ℚ)^a) := by
      rw [powA,pow_succ]
      have nZ (i : ℕ) : (2:ℚ)^i≠0 := by positivity
      field_simp [nZ]

private theorem start_small_of_normalized {U C A f s : ℕ} {x y : ℚ}
    (uPos : 0<U) (cPos : 0<C) (aPos : 0<A) (smallPower : 2*U ≤ A)
    (fMin : 3 ≤ f) (ord : f ≤ s)
    (fxLow : (f:ℚ)-1 ≤ x) (fxHigh : x ≤ f)
    (syLow : (s:ℚ)-1 ≤ y) (syHigh : y ≤ s)
    (identity : (C:ℚ)*x*y=U*(f+1)*(s+1)*(1+1/(A:ℚ))) :
    f < 8*C := by
  have cp : (0:ℚ)<C := by exact_mod_cast cPos
  have up : (0:ℚ)<U := by exact_mod_cast uPos
  have ap : (0:ℚ)<A := by exact_mod_cast aPos
  have f3 : (3:ℚ) ≤ f := by exact_mod_cast fMin
  have fs : (f:ℚ) ≤ s := by exact_mod_cast ord
  have fPos : 0<(f:ℚ)+1 := by linarith
  have sPos : 0<(s:ℚ)+1 := by linarith
  let X := x/((f:ℚ)+1)
  let Y := y/((s:ℚ)+1)
  have xp : 0<X := div_pos (by linarith) fPos
  have yp : 0<Y := div_pos (by linarith) sPos
  have xl : X<1 := (div_lt_iff₀ fPos).mpr (by linarith)
  have yl : Y<1 := (div_lt_iff₀ sPos).mpr (by linarith)
  have balance : (C:ℚ)*X*Y=U*(1+1/(A:ℚ)) := by
    dsimp [X,Y]
    calc
      (C:ℚ)*(x/((f:ℚ)+1))*(y/((s:ℚ)+1)) =
          ((C:ℚ)*x*y)/(((f:ℚ)+1)*(s+1)) := by field_simp
      _ = U*(1+1/(A:ℚ)) := by
        rw [identity]
        field_simp
  have ltProd : X*Y<1 := by
    have h := mul_lt_mul_of_pos_left yl xp
    linarith
  have aboveU : (U:ℚ)<C := by
    have positive : (0:ℚ)<U*(1/(A:ℚ)) := by positivity
    have b := mul_lt_mul_of_pos_left ltProd cp
    linarith [show (C:ℚ)*X*Y = C*(X*Y) by ring]
  have intU : U+1 ≤ C := by
    have h : U<C := by exact_mod_cast aboveU
    omega
  have ratU : (U:ℚ)+1 ≤ C := by exact_mod_cast intU
  have uDivide : (U:ℚ)/(A:ℚ) ≤ 1/2 := by
    apply (div_le_iff₀ ap).mpr
    have h : (2:ℚ)*U ≤ A := by exact_mod_cast smallPower
    linarith
  have upper : (C:ℚ)*X*Y ≤ C-1/2 := by
    rw [balance]
    have h : (U:ℚ)*(1+1/(A:ℚ))=U+U/(A:ℚ) := by ring
    linarith
  by_contra! fLarge
  have fBig : (8:ℚ)*C ≤ f := by exact_mod_cast fLarge
  let t := (2:ℚ)/((f:ℚ)+1)
  have tPos : 0<t := by dsimp [t]; positivity
  have tLt : t<1 := (div_lt_iff₀ fPos).mpr (by linarith)
  have xLo : 1-t ≤ X := by
    dsimp [t,X]
    apply (le_div_iff₀ fPos).mpr
    have h : (1-2/((f:ℚ)+1))*((f:ℚ)+1)=f-1 := by field_simp; ring
    linarith
  have tail : (2:ℚ)/((s:ℚ)+1) ≤ t :=
    div_le_div_of_nonneg_left (by norm_num) fPos (by linarith)
  have yLo : 1-t ≤ Y := by
    apply (le_trans _ (div_le_div_of_nonneg_right syLow sPos.le))
    have h : ((s:ℚ)-1)/((s:ℚ)+1)=1-2/((s:ℚ)+1) := by field_simp; ring
    linarith
  have loss : (C:ℚ)*(2*t)<1/2 := by
    have rewrite : (C:ℚ)*(2*t)=4*C/((f:ℚ)+1) := by dsimp [t]; ring
    rw [rewrite]
    apply (div_lt_iff₀ fPos).mpr
    linarith
  have prodLo := mul_le_mul xLo yLo (by linarith) xp.le
  have mainLo := mul_le_mul_of_nonneg_left prodLo cp.le
  have square : (0:ℚ) ≤ C*(t*t) := by positivity
  have expanded : (C:ℚ)*((1-t)*(1-t)) = C-C*(2*t)+C*(t*t) := by ring
  have prodEq : (C:ℚ)*(X*Y)=C*X*Y := by ring
  linarith

private theorem upper_normalized_error {U C A f s : ℕ} {x y : ℚ}
    (uPos : 0<U) (ap : 0<A) (sMin : 3 ≤ s)
    (ylow : (s:ℚ)-1 ≤ y) (yhigh : y ≤ s)
    (identity : (C:ℚ)*x*y=U*(f+1)*(s+1)*(1+1/(A:ℚ))) :
    let K := (U:ℚ)*(f+1)
    0 < C*x-K ∧ C*x-K ≤ 4*K/(s:ℚ)+2*K/(A:ℚ) := by
  let K := (U:ℚ)*(f+1)
  let e := (C:ℚ)*x-K
  have cap : (3:ℚ) ≤ s := by exact_mod_cast sMin
  have ypos : 0<y := by linarith
  have spos : (0:ℚ)<s := by linarith
  have apos : (0:ℚ)<A := by exact_mod_cast ap
  have u : (0:ℚ)<U := by exact_mod_cast uPos
  have kpos : 0<K := by dsimp [K]; positivity
  have balance : e*y=K*((s+1-y)+(s+1)/(A:ℚ)) := by
    dsimp [e,K]
    linear_combination identity
  constructor
  · have positive : (0:ℚ)<s+1-y := by linarith
    have term : (0:ℚ)<(s+1-y)+(s+1)/(A:ℚ) :=
      add_pos_of_pos_of_nonneg positive (div_nonneg (by linarith) apos.le)
    have mul := mul_pos kpos term
    rw [← balance] at mul
    exact pos_of_mul_pos_left mul ypos.le
  · have down : (s:ℚ)+1-y ≤ 2 := by linarith
    have right : ((s:ℚ)+1)/(A:ℚ) ≤ (2*y)/(A:ℚ) :=
      div_le_div_of_nonneg_right (by linarith) apos.le
    have numerator := mul_le_mul_of_nonneg_left (add_le_add down right) kpos.le
    have eBound : e ≤ 2*K/y+2*K/(A:ℚ) := by
      have expr : (2*K/y+2*K/(A:ℚ))*y = K*(2+(2*y)/(A:ℚ)) := by field_simp
      refine le_of_mul_le_mul_right ?_ ypos
      rw [expr,balance]
      exact numerator
    have twoBound : 2*K/y ≤ 4*K/(s:ℚ) := by
      calc
        2*K/y = 4*K/(2*y) := by field_simp; ring
        _ ≤ 4*K/(s:ℚ) := div_le_div_of_nonneg_left (by positivity) spos (by linarith)
    linarith

/-- A fixed initial prime cannot maintain a chain with positive integral
errors when both denominator terms in the final error bound are large. -/
private theorem two_large_denominators_impossible (first C K : ℕ)
    (cPos : 0<C) :
    ∃ bound : ℕ, ∀ (A s L : ℕ) (p t : ℕ → ℕ) (e : ℕ → ℤ),
      0<A → 0<s → bound ≤ A → bound ≤ s → p 0=first →
      (∀ i ≤ L,(p i).Prime ∧ p i≠2) →
      (∀ i<L, 0<t i ∧ p (i+1)+1=2^t i*p i ∧
        e (i+1)+C=(2:ℤ)^t i*e i) →
      (0<e L ∧ (e L:ℚ) ≤ (4*(K:ℚ)/s+2*(K:ℚ)/A)*(2:ℚ)^twinWeight t L) →
      False := by
  obtain ⟨J,limit⟩ := UnitaryPrimeChain.bounded_prime_chain first C C cPos
  let T := 4*C
  let B := 16*K*2^(T*(J+1))
  refine ⟨B,?_⟩
  intro A s L p t e aPos sPos aLarge sLarge p0 prime step terminal
  let V : ℚ := 4*(K:ℚ)/s+2*(K:ℚ)/A
  have aRat : (0:ℚ)<A := by exact_mod_cast aPos
  have sRat : (0:ℚ)<s := by exact_mod_cast sPos
  have cRat : (0:ℚ)<C := by exact_mod_cast cPos
  have coeff (i : ℕ) (hi : i<L) : (2:ℚ) ≤ (2:ℚ)^t i := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2)
      (show 1 ≤ t i from (step i hi).1)
  have ratstep (i : ℕ) (hi : i<L) : (e (i+1):ℚ)+C=(2:ℚ)^t i*(e i:ℚ) := by
    exact_mod_cast (step i hi).2.2
  have envelope (i : ℕ) (hi : i ≤ L) :
      (0:ℚ)<e i ∧ (e i:ℚ) ≤ C+V*(2:ℚ)^twinWeight t i := by
    have back (k : ℕ) (hk : k ≤ L) :
        (0:ℚ)<e (L-k) ∧ (e (L-k):ℚ) ≤ C+V*(2:ℚ)^twinWeight t (L-k) := by
      induction k with
      | zero =>
        rw [Nat.sub_zero]
        have pos : (0:ℚ)<e L := by exact_mod_cast terminal.1
        exact ⟨pos,(terminal.2).trans (by linarith)⟩
      | succ k ih =>
        let r := L-(k+1)
        have hr : r<L := by dsimp [r]; omega
        have next : r+1=L-k := by dsimp [r]; omega
        have old := ih (by omega)
        rw [← next] at old
        change (0:ℚ)<e r ∧ (e r:ℚ) ≤ C+V*(2:ℚ)^twinWeight t r
        have shift := ratstep r hr
        have factor : (0:ℚ)<(2:ℚ)^t r := by positivity
        constructor
        · have en : (0:ℚ)<(2:ℚ)^t r*(e r:ℚ) := by linarith [old.1]
          exact pos_of_mul_pos_right en factor.le
        · have double := mul_le_mul_of_nonneg_right (coeff r hr) cRat.le
          have following := old.2
          rw [weight_succ,pow_add] at following
          refine le_of_mul_le_mul_left ?_ factor
          rw [← shift]
          linarith only [following,double,
            show (2:ℚ)^t r*(C+V*(2:ℚ)^twinWeight t r) =
              (2:ℚ)^t r*C+V*((2:ℚ)^twinWeight t r*(2:ℚ)^t r) by ring]
    have h := back (L-i) (by omega)
    rwa [show L-(L-i)=i by omega] at h
  have small_error (i : ℕ) (wi : twinWeight t i ≤ T*(J+1)) :
      V*(2:ℚ)^twinWeight t i ≤ 1/2 := by
    have factor : (2:ℕ)^twinWeight t i ≤ 2^(T*(J+1)) :=
      Nat.pow_le_pow_right (by decide) wi
    have total : 16*K*(2:ℕ)^twinWeight t i ≤ B :=
      Nat.mul_le_mul_left _ factor
    have sa : (16:ℚ)*K*(2:ℚ)^twinWeight t i ≤ s := by exact_mod_cast total.trans sLarge
    have aa : (16:ℚ)*K*(2:ℚ)^twinWeight t i ≤ A := by exact_mod_cast total.trans aLarge
    have first : 4*(K:ℚ)*(2:ℚ)^twinWeight t i/(s:ℚ) ≤ 1/4 := by
      apply (div_le_iff₀ sRat).mpr
      linarith
    have second : 2*(K:ℚ)*(2:ℚ)^twinWeight t i/(A:ℚ) ≤ 1/4 := by
      apply (div_le_iff₀ aRat).mpr
      have nonneg : (0:ℚ) ≤ (K:ℚ)*(2:ℚ)^twinWeight t i := by positivity
      linarith
    have rewrite : V*(2:ℚ)^twinWeight t i =
        4*(K:ℚ)*(2:ℚ)^twinWeight t i/(s:ℚ)+2*(K:ℚ)*(2:ℚ)^twinWeight t i/(A:ℚ) := by
      dsimp [V]
      ring
    linarith
  have track (i : ℕ) (hi : i ≤ L) (hj : i ≤ J+1) :
      twinWeight t i ≤ T*i := by
    induction i with
    | zero => simp [twinWeight]
    | succ i ih =>
      have old := ih (by omega) (by omega)
      have lim := old.trans (Nat.mul_le_mul_left T (show i ≤ J+1 by omega))
      have low := (envelope i (by omega)).1
      have lowZ : 0<e i := by exact_mod_cast low
      have atLeast : (1:ℚ) ≤ e i := by exact_mod_cast (show (1:ℤ) ≤ e i by omega)
      have factor : (0:ℚ) ≤ (2:ℚ)^t i := by positivity
      have lhs := mul_le_mul_of_nonneg_left atLeast factor
      have next := (envelope (i+1) hi).2
      rw [weight_succ,pow_add] at next
      have stepEq := ratstep i (by omega)
      have compress := mul_le_mul_of_nonneg_right (small_error i lim) factor
      have cap : (2:ℚ)^t i ≤ T := by
        simp only [T,Nat.cast_mul,Nat.cast_ofNat]
        linarith only [lhs,next,stepEq,compress,
          show V*((2:ℚ)^twinWeight t i*(2:ℚ)^t i) =
            (V*(2:ℚ)^twinWeight t i)*(2:ℚ)^t i by ring]
      have capN : (2:ℕ)^t i ≤ T := by exact_mod_cast cap
      have tLe := (Nat.lt_two_pow_self (n:=t i)).le.trans capN
      rw [weight_succ, Nat.mul_succ]
      omega
  have length : L ≤ J := by
    by_contra! long
    have short : J+1 ≤ L := by omega
    have bounded (i : ℕ) (hi : i ≤ J+1) : -(C:ℤ) ≤ e i ∧ e i ≤ C := by
      have tBound := (track i (hi.trans short) hi).trans (Nat.mul_le_mul_left T hi)
      obtain ⟨pos,upper⟩ := envelope i (hi.trans short)
      have small := small_error i tBound
      have lowZ : (0:ℤ)<e i := by exact_mod_cast pos
      have upperR : (e i:ℚ)<(C:ℚ)+1 := by linarith
      have upperZ : e i<(C:ℤ)+1 := by exact_mod_cast upperR
      omega
    have bound := limit (J+1) p t e p0 (fun i hi => prime i (hi.trans short)) bounded
      (fun i hi => step i (lt_of_lt_of_le hi short))
    omega
  have size := (track L le_rfl (by omega)).trans (Nat.mul_le_mul_left T (show L ≤ J+1 by omega))
  have contradiction : (e L:ℚ) ≤ 1/2 := terminal.2.trans (small_error L size)
  have one : (1:ℚ) ≤ e L := by exact_mod_cast (show (1:ℤ) ≤ e L by omega)
  linarith

private theorem chain_ne_two {p t : ℕ → ℕ} {L : ℕ} (small : 3 ≤ p 0)
    (steps : ∀ i<L,0<t i ∧ p (i+1)+1=2^t i*p i) {i : ℕ} (hi : i ≤ L) :
    p i≠2 := by
  have one : 1 ≤ (2:ℕ)^twinWeight t i := by
    have h : 0<(2:ℕ)^twinWeight t i := by positivity
    omega
  have lower := Nat.mul_le_mul_right (p 0-1) one
  have bound := (chain_bounds small steps i hi).1
  omega

private theorem chain_normalized_bounds {p t : ℕ → ℕ} {L : ℕ} (small : 3 ≤ p 0)
    (steps : ∀ i<L,0<t i ∧ p (i+1)+1=2^t i*p i) :
    (p 0:ℚ)-1 ≤ (p L:ℚ)/(2:ℚ)^twinWeight t L ∧
      (p L:ℚ)/(2:ℚ)^twinWeight t L ≤ (p 0:ℚ) := by
  have h := chain_bounds small steps L le_rfl
  have pos : (0:ℚ)<(2:ℚ)^twinWeight t L := by positivity
  have low : ((2^twinWeight t L*(p 0-1)+1:ℕ):ℚ) ≤ (p L:ℚ) := by exact_mod_cast h.1
  push_cast [Nat.cast_sub (show 1 ≤ p 0 by omega)] at low
  have high : (p L:ℚ) ≤ (2:ℚ)^twinWeight t L*(p 0:ℚ) := by exact_mod_cast h.2
  constructor
  · apply (le_div_iff₀ pos).mpr
    linarith [show ((p 0:ℚ)-1)*(2:ℚ)^twinWeight t L = (2:ℚ)^twinWeight t L*((p 0:ℚ)-1) by ring]
  · apply (div_le_iff₀ pos).mpr
    linarith [show (p 0:ℚ)*(2:ℚ)^twinWeight t L = (2:ℚ)^twinWeight t L*(p 0:ℚ) by ring]

private theorem chains_normalized_identity {U D a L : ℕ} {p q t : ℕ → ℕ}
    (uPos : 0<U) (oddD : Odd D) (aPos : 0<a) (lower : 3 ≤ p 0) (ordered : p 0<q 0)
    (primes : ∀ i ≤ L,(p i).Prime ∧ (q i).Prime)
    (pSteps : ∀ i<L,0<t i ∧ p (i+1)+1=2^t i*p i)
    (qSteps : ∀ i<L,0<t i ∧ q (i+1)+1=2^t i*q i)
    (product :
      (2^a+1)*U*(∏ i∈Finset.range (L+1),(p i+1))*(∏ i∈Finset.range (L+1),(q i+1)) =
      2^(a+1)*D*(∏ i∈Finset.range (L+1),p i)*(∏ i∈Finset.range (L+1),q i)) :
    (2*(D:ℚ))*((p L:ℚ)/2^twinWeight t L)*((q L:ℚ)/2^twinWeight t L) =
      (U:ℚ)*(p 0+1)*(q 0+1)*(1+1/(2:ℚ)^a) := by
  have startPos : 0<U*(p 0+1)*(q 0+1) := by positivity
  obtain ⟨v,K,oddK,balance⟩ := Nat.exists_eq_two_pow_mul_odd startPos.ne'
  have firstOdd := (primes 0 (Nat.zero_le L)).1.odd_of_ne_two (by omega)
  have two : 2∣U*(p 0+1)*(q 0+1) := by
    have odd := Nat.odd_iff.mp firstOdd
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by omega : 2∣p 0+1) U) _
  have vPos : 0<v := by
    by_contra! h
    have zero : v=0 := by omega
    have odd := Nat.odd_iff.mp oddK
    rw [balance,zero,pow_zero,one_mul] at two
    omega
  obtain ⟨H,rfl⟩ := Nat.exists_eq_succ_of_ne_zero vPos.ne'
  have podd := (primes L le_rfl).1.odd_of_ne_two (chain_ne_two lower pSteps le_rfl)
  have qodd := (primes L le_rfl).2.odd_of_ne_two (chain_ne_two (by omega) qSteps le_rfl)
  obtain ⟨shape,endpoint⟩ := twin_endpoint_identity oddD oddK aPos podd qodd
    pSteps qSteps (fun i hi => (primes i hi).1.pos) (fun i hi => (primes i hi).2.pos) balance product
  exact normalized_identity shape balance endpoint

/-- Finiteness holds for a fixed core even with no a priori bound on the
two initial primes. The normalization first bounds the smaller start.
If the larger start and exponent are both large, the smaller chain has
positive integral errors in too narrow an envelope. -/
theorem fixed_core_twin_exponents (U D : ℕ) (uPos : 0<U) (oddD : Odd D) :
    ∃ bound : ℕ, ∀ (a L : ℕ) (p q t : ℕ → ℕ), 0<a → 3 ≤ p 0 → p 0<q 0 →
      (∀ i ≤ L,(p i).Prime ∧ (q i).Prime) →
      (∀ i<L,0<t i ∧ p (i+1)+1=2^t i*p i ∧ q (i+1)+1=2^t i*q i) →
      ((2^a+1)*U*(∏ i∈Finset.range (L+1),(p i+1))*(∏ i∈Finset.range (L+1),(q i+1)) =
        2^(a+1)*D*(∏ i∈Finset.range (L+1),p i)*(∏ i∈Finset.range (L+1),q i)) →
      a ≤ bound := by
  classical
  let C := 2*D
  have cPos : 0<C := by obtain ⟨r,eq⟩ := oddD; dsimp [C]; omega
  let B (f : ℕ) := (two_large_denominators_impossible f C (U*(f+1)) cPos).choose
  let X := Finset.range (8*C+1)
  let M := 2*U+8*C+X.sup B+1
  let P := Finset.range (M+1) ×ˢ Finset.range (M+1)
  let lim (x : ℕ × ℕ) : ℕ :=
    if h : 3 ≤ x.1 ∧ x.1<x.2 ∧ Odd x.1 then
      (twin_chain_exponents_bounded U D x.1 x.2 uPos oddD h.1 h.2.1 h.2.2).choose
    else 0
  refine ⟨M+P.sup lim,?_⟩
  intro a L p q t aPos lower ordered primes steps product
  by_cases small : a ≤ M
  · omega
  have pSteps (i : ℕ) (hi : i<L) : 0<t i ∧ p (i+1)+1=2^t i*p i :=
    ⟨(steps i hi).1,(steps i hi).2.1⟩
  have qSteps (i : ℕ) (hi : i<L) : 0<t i ∧ q (i+1)+1=2^t i*q i :=
    ⟨(steps i hi).1,(steps i hi).2.2⟩
  let A := (2:ℕ)^a
  have aPosN : 0<A := by dsimp [A]; positivity
  have aLe : a ≤ A := (Nat.lt_two_pow_self (n:=a)).le
  have mLe : M ≤ A := by omega
  have raw := chains_normalized_identity uPos oddD aPos lower ordered primes pSteps qSteps product
  have productFormula : (C:ℚ)*((p L:ℚ)/2^twinWeight t L)*((q L:ℚ)/2^twinWeight t L) =
      (U:ℚ)*(p 0+1)*(q 0+1)*(1+1/(A:ℚ)) := by
    simpa only [C,A,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using raw
  have pBox := chain_normalized_bounds lower pSteps
  have qBox := chain_normalized_bounds (by omega) qSteps
  have limitFirst := start_small_of_normalized uPos cPos aPosN
    (show 2*U ≤ A by dsimp [M] at mLe; omega) lower ordered.le
    pBox.1 pBox.2 qBox.1 qBox.2 productFormula
  have fm : p 0∈X := Finset.mem_range.mpr (by omega)
  have bm : B (p 0) ≤ X.sup B := Finset.le_sup fm
  have threshold : B (p 0) ≤ M := by dsimp [M]; omega
  have upper := upper_normalized_error uPos aPosN (show 3 ≤ q 0 by omega)
    qBox.1 qBox.2 productFormula
  let K := U*(p 0+1)
  let e (i : ℕ) : ℤ := (C:ℤ)*p i-(K:ℤ)*2^twinWeight t i
  have step (i : ℕ) (hi : i<L) : e (i+1)+C=(2:ℤ)^t i*e i := by
    have eq : (p (i+1):ℤ)+1=(2:ℤ)^t i*(p i:ℤ) := by exact_mod_cast (pSteps i hi).2
    dsimp [e]
    rw [weight_succ,pow_add]
    linear_combination (C:ℤ)*eq
  have endError :
      0<e L ∧ (e L:ℚ) ≤ (4*(K:ℚ)/(q 0:ℚ)+2*(K:ℚ)/(A:ℚ))*(2:ℚ)^twinWeight t L := by
    have cod : (K:ℚ)=(U:ℚ)*(p 0+1) := by simp [K]
    have eq : (e L:ℚ)=(C:ℚ)*(p L:ℚ)-(K:ℚ)*(2:ℚ)^twinWeight t L := by
      dsimp [e]
      push_cast
      rfl
    let S := (2:ℚ)^twinWeight t L
    have posS : 0<S := by dsimp [S]; positivity
    have mulEq : (e L:ℚ)=((C:ℚ)*((p L:ℚ)/S)-(K:ℚ))*S := by
      rw [eq]
      change (C:ℚ)*(p L:ℚ)-(K:ℚ)*S = _ 
      field_simp
    have lower : (0:ℚ)<(e L:ℚ) := by
      rw [mulEq,cod]
      exact mul_pos upper.1 posS
    refine ⟨by exact_mod_cast lower,?_⟩
    rw [mulEq,cod]
    exact mul_le_mul_of_nonneg_right upper.2 posS.le
  have limitSecond : q 0<M := by
    by_contra! tooLarge
    have contradict := (two_large_denominators_impossible (p 0) C K cPos).choose_spec
    exact contradict A (q 0) L p t e aPosN (by omega) (threshold.trans mLe)
      (threshold.trans tooLarge) rfl
      (fun i hi => ⟨(primes i hi).1,chain_ne_two lower pSteps hi⟩)
      (fun i hi => ⟨(pSteps i hi).1,(pSteps i hi).2,step i hi⟩) endError
  have primeStart := (primes 0 (Nat.zero_le L)).1.odd_of_ne_two (by omega)
  have choice : 3 ≤ p 0 ∧ p 0<q 0 ∧ Odd (p 0) := ⟨lower,ordered,primeStart⟩
  have localBound := (twin_chain_exponents_bounded U D (p 0) (q 0)
    uPos oddD lower ordered primeStart).choose_spec
  have bounded : a ≤ lim (p 0,q 0) := by
    simpa [lim,choice] using localBound a L p q t aPos rfl rfl primes steps product
  have pair : (p 0,q 0)∈P := Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩
  exact bounded.trans ((Finset.le_sup pair).trans (by omega))

end UnitaryTwinChains

namespace UnitaryTwinSupports

open scoped BigOperators

private def coreProduct (c : ℕ) : ℕ :=
  ∏ p ∈ c.primeFactors,(1+p^c.factorization p)

private theorem coreProduct_pos (c : ℕ) : 0 < coreProduct c :=
  Finset.prod_pos fun _ _ => by positivity

theorem core_expansion {c a : ℕ} (oddC : Odd c) (positive : 0 < a) :
    (∏ p ∈ (2^a*c).primeFactors,(1+p^(2^a*c).factorization p)) =
      (2^a+1)*coreProduct c := by
  have nc : c≠0 := by obtain ⟨t,eq⟩ := oddC; omega
  have noTwo : ¬ 2 ∣ c := by
    intro h
    have zero := Nat.dvd_iff_mod_eq_zero.mp h
    have one := Nat.odd_iff.mp oddC
    omega
  have twoOutside : 2 ∉ c.primeFactors :=
    fun h => noTwo (Nat.dvd_of_mem_primeFactors h)
  have twoPow : (2 : ℕ)^a≠0 := by positivity
  have expanded := Nat.factorization_mul twoPow nc
  have cTwo := Nat.factorization_eq_zero_of_not_dvd noTwo
  have exponentOfTwo : (2^a*c).factorization 2=a := by
    rw [expanded,Finsupp.add_apply,Nat.factorization_pow_self Nat.prime_two,cTwo,add_zero]
  have otherExponents (p : ℕ) (hp : p∈c.primeFactors) :
      (2^a*c).factorization p=c.factorization p := by
    have notTwo : p≠2 := fun eq => twoOutside (eq ▸ hp)
    have ev := Nat.Prime.factorization_pow (k := a) Nat.prime_two
    rw [expanded,Finsupp.add_apply,ev,Finsupp.single_eq_of_ne notTwo,zero_add]
  rw [Nat.primeFactors_mul twoPow nc,Nat.primeFactors_prime_pow positive.ne' Nat.prime_two,
    Finset.singleton_union,Finset.prod_insert twoOutside,exponentOfTwo]
  unfold coreProduct
  rw [Nat.add_comm 1]
  congr 1
  apply Finset.prod_congr rfl
  exact fun p hp => by rw [otherExponents p hp]

private theorem odd_product {F : Finset ℕ} (every : ∀ p ∈ F, Odd p) :
    Odd (∏ p ∈ F,p) := by
  induction F using Finset.induction_on with
  | empty => simp
  | insert z rest hz ih =>
    rw [Finset.prod_insert hz]
    exact (every z (Finset.mem_insert_self _ _)).mul
      (ih (fun q hq => every q (Finset.mem_insert_of_mem hq)))

end UnitaryTwinSupports

namespace UnitaryTwinSupports

open scoped BigOperators
open UnitaryTwinChains

private def AdmissibleSupport (c a : ℕ) (S : Finset ℕ) : Prop :=
  let b := 2^a*c
  let u := ∏ q ∈ b.primeFactors,(1+q^b.factorization q)
  4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
    (∀ p ∈ S,p.Prime ∧ ¬ p ∣ b) ∧
    u*(∏ p ∈ S,(1+p))=(2*b)*(∏ p ∈ S,p)

private def HasTwoSynchronizedChains (c : ℕ) (S : Finset ℕ) : Prop :=
  ∃ F : Finset ℕ, F⊆S ∧ F⊆Finset.Icc 3 c ∧ ∃ (L : ℕ) (p q t : ℕ → ℕ),
    let P := (Finset.range (L+1)).image p
    let Q := (Finset.range (L+1)).image q
    S\F=P∪Q ∧ Disjoint P Q ∧ p 0<q 0 ∧
      Set.InjOn p ↑(Finset.range (L+1)) ∧ Set.InjOn q ↑(Finset.range (L+1)) ∧
      ∀ i<L,0<t i ∧ p (i+1)+1=2^t i*p i ∧ q (i+1)+1=2^t i*q i

private def SupportsTwinEquation (U D a : ℕ) : Prop :=
  ∃ (L : ℕ) (p q t : ℕ → ℕ), 0<a ∧ 3 ≤ p 0 ∧ p 0<q 0 ∧
    (∀ i ≤ L,(p i).Prime ∧ (q i).Prime) ∧
    (∀ i<L,0<t i ∧ p (i+1)+1=2^t i*p i ∧ q (i+1)+1=2^t i*q i) ∧
    (2^a+1)*U*(∏ i∈Finset.range (L+1),(p i+1))*(∏ i∈Finset.range (L+1),(q i+1)) =
      2^(a+1)*D*(∏ i∈Finset.range (L+1),p i)*(∏ i∈Finset.range (L+1),q i)

private theorem twin_equation_finite (U D : ℕ) (uPos : 0<U) (oddD : Odd D) :
    {a : ℕ | SupportsTwinEquation U D a}.Finite := by
  obtain ⟨B,bound⟩ := fixed_core_twin_exponents U D uPos oddD
  refine (Set.finite_Iic B).subset ?_
  rintro a ⟨L,p,q,t,pos,lower,ord,primes,steps,product⟩
  exact bound a L p q t pos lower ord primes steps product

theorem finite_two_synchronized_chains (c : ℕ) (oddC : Odd c) :
    {a : ℕ | 0<a ∧ ∃ S, AdmissibleSupport c a S ∧ HasTwoSynchronizedChains c S}.Finite := by
  classical
  let Subsets := {F : Finset ℕ // F∈(Finset.Icc 3 c).powerset}
  let : Fintype Subsets := by dsimp [Subsets]; infer_instance
  let U (F : Subsets) := coreProduct c*(∏ p∈F.val,(p+1))
  let D (F : Subsets) := c*(∏ p∈F.val,p)
  let exponents (F : Subsets) : Set ℕ := {a : ℕ | SupportsTwinEquation (U F) (D F) a}
  have uPos (F : Subsets) : 0<U F :=
    Nat.mul_pos (coreProduct_pos c) (Finset.prod_pos fun _ _ => by positivity)
  have all : (⋃ F : Subsets, if Odd (D F) then exponents F else ∅).Finite := by
    apply Set.finite_iUnion
    intro F
    split_ifs with odd
    · exact twin_equation_finite _ _ (uPos F) odd
    · exact Set.finite_empty
  refine all.subset ?_
  rintro a ⟨aPos,S,given,⟨F,subset,bounded,L,p,q,t,split,disjoint,order,injP,injQ,steps⟩⟩
  obtain ⟨_,inRange,primeData,product⟩ := given
  have fod (r : ℕ) (hr : r∈F) : Odd r :=
    (primeData r (subset hr)).1.odd_of_ne_two (by have z := (Finset.mem_Icc.mp (bounded hr)).1; omega)
  let block : Subsets := ⟨F,Finset.mem_powerset.mpr bounded⟩
  have oddD : Odd (D block) := oddC.mul (odd_product fod)
  have pIn (i : ℕ) (hi : i ≤ L) : p i∈S := by
    have mem : p i∈S\F := by
      rw [split]
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))
    exact (Finset.mem_sdiff.mp mem).1
  have qIn (i : ℕ) (hi : i ≤ L) : q i∈S := by
    have mem : q i∈S\F := by
      rw [split]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))
    exact (Finset.mem_sdiff.mp mem).1
  have pLower := (Finset.mem_Icc.mp (inRange (pIn 0 (Nat.zero_le L)))).1
  apply Set.mem_iUnion.mpr
  refine ⟨block,?_⟩
  rw [if_pos oddD]
  refine ⟨L,p,q,t,aPos,pLower,order,fun i hi => ⟨(primeData _ (pIn i hi)).1,
    (primeData _ (qIn i hi)).1⟩,steps,?_⟩
  change (∏ r∈(2^a*c).primeFactors,(1+r^(2^a*c).factorization r))*(∏ r∈S,(1+r))=
    (2*(2^a*c))*(∏ r∈S,r) at product
  rw [core_expansion oddC aPos,← Finset.prod_sdiff (f:=fun r => 1+r) subset,
    ← Finset.prod_sdiff (f:=fun r : ℕ => r) subset,split,
    Finset.prod_union disjoint,Finset.prod_union disjoint,
    Finset.prod_image injP,Finset.prod_image injQ,Finset.prod_image injP,Finset.prod_image injQ] at product
  change (2^a+1)*(coreProduct c*(∏ r∈F,(r+1)))*
      (∏ i∈Finset.range (L+1),(p i+1))*(∏ i∈Finset.range (L+1),(q i+1)) =
    2^(a+1)*(c*(∏ r∈F,r))*(∏ i∈Finset.range (L+1),p i)*(∏ i∈Finset.range (L+1),q i)
  simp only [Nat.add_comm 1] at product
  rw [pow_succ']
  linear_combination product

end UnitaryTwinSupports

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R21

open UnitaryTwinSupports

/-- Remaining even binary exponents after excluding two synchronized
large-prime chains. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    {a : ℕ | 5 ≤ a ∧ Even a ∧ ∃ S, AdmissibleSupport c a S ∧
      ¬ HasTwoSynchronizedChains c S}.Finite

/-- Remaining odd binary exponents after the same exclusion. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    {a : ℕ | 5 ≤ a ∧ Odd a ∧ ∃ S, AdmissibleSupport c a S ∧
      ¬ HasTwoSynchronizedChains c S}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2.H2 := by
  intro evenPart oddPart c oddC powerful
  refine ((evenPart c oddC powerful).union (oddPart c oddC powerful)).union
      (finite_two_synchronized_chains c oddC) |>.subset ?_
  intro a ha
  change 5 ≤ a ∧ ∃ S, AdmissibleSupport c a S at ha
  obtain ⟨lower,S,support⟩ := ha
  by_cases coupled : HasTwoSynchronizedChains c S
  · exact Or.inr ⟨by omega,S,support,coupled⟩
  · rcases Nat.even_or_odd a with parity | parity
    · exact Or.inl (Or.inl ⟨lower,parity,S,support,coupled⟩)
    · exact Or.inl (Or.inr ⟨lower,parity,S,support,coupled⟩)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R21
