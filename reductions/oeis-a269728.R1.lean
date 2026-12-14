import OMAStatements.S_oeis_a269728

/-!
# Least avoiding primes and reflected Pascal rows

Castro and Medina's Conjecture 5.3 asks whether each eligible degree k
has a least prime p congruent to 1 modulo 2^r which divides none of the
positive-index exponential sums. They established modular periodicity
and checked degrees below 2048. This file gives a characteristic-p proof
of the positive period p-1 using the Pascal shift and the binary sign mask.

At an upper edge k=2^r-1-h, when p=2^r+1 is prime, the test compresses
to an explicit odd integer B_h independent of both p and r. Its factors are
  W(h,j) = 1 - 2^(j+1) * sum_{0≤t≤h, binom(h,t) odd}
                        (-1)^(t+1-j) binom(t+1,j),   0≤j≤h+1.
The exponent uses natural subtraction; the binomial factor vanishes if
j>t+1. The identity reflects Pascal rows in characteristics two and p.
The prime p qualifies precisely when it does not divide B_h. In this case
it is automatically least. Each factor has absolute value ≤1+3^(h+2).
In particular p>1+3^(h+2) suffices without an individual residue check.

The least qualifying prime is 65537 for each of the thirty consecutive
degrees 65506 through 65535. It fails at 65505 and, more generally, at
every degree 1+32b, by evaluating the original exponential sum at n=k.
The general existence conjecture remains open. The outstanding hypotheses
seek primes later in the residue class in two cases: its first admissible
position is composite, or that position is prime and divides a displayed
obstruction. Only a finite period needs to be checked for either witness.

Source: F. N. Castro and L. A. Medina, Modular periodicity of exponential
sums of symmetric Boolean functions and some of its consequences,
Discrete Applied Mathematics 217 (2017), 455–473, arXiv:1603.00534.
Registered Lean statement: jh005479-sudo, #115218.
-/

namespace AvoidingPrime
open Finset OMA.S_oeis_a269728

/-- The parity mask has period any multiple of 2^r, provided k < 2^r. -/
theorem mask_period (r m j k : ℕ) (hk : k < 2^r) :
    (j+2^r*m).choose k ≡ j.choose k [MOD 2] := by
  induction r generalizing j k with
  | zero =>
    have k0 : k=0 := by simpa using hk
    simp [k0, Nat.ModEq]
  | succ r ih =>
    have hd : k/2 < 2^r := by rw [Nat.div_lt_iff_lt_mul (by decide)]; simpa [pow_succ] using hk
    have h : j+2^(r+1)*m=j+(2^r*m)*2 := by ring
    rw [h]
    apply Choose.choose_modEq_choose_mod_mul_choose_div_nat.trans
    apply Nat.ModEq.trans _ Choose.choose_modEq_choose_mod_mul_choose_div_nat.symm
    rw [Nat.add_mul_mod_self_right,Nat.add_mul_div_right _ _ (by decide : 0<2)]
    exact (ih (j/2) (k/2) hd).mul_left _

theorem shift_period {p r k m : ℕ} [Fact p.Prime] (hk : k < 2^r)
    (hpm : p=2^r*m+1) (n : ℕ) :
    (exponentialSum (n+p) k : ZMod p)=(exponentialSum (n+1) k : ZMod p) := by
  classical
  let S : Module.End (ZMod p) (ℕ → ZMod p) :=
    { toFun := fun g j => g (j+1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let w : (ℕ → ZMod p) := fun j => (-1 : ZMod p)^(j.choose k)
  have sshift (a : ℕ) (g : (ℕ → ZMod p)) (j : ℕ) : (S^a) g j=g (j+a) := by
    induction a generalizing j with
    | zero => simp
    | succ a ih =>
      rw [pow_succ',Module.End.mul_apply]
      change (S^a) g (j+1)=_
      rw [ih]
      congr 1
      omega
  have ws : (S^p) w=S w := by
    funext j
    rw [sshift]
    change (-1:ZMod p)^((j+p).choose k)=(-1:ZMod p)^((j+1).choose k)
    have eq := mask_period r m (j+1) k hk
    have hj : j+p=j+1+2^r*m := by omega
    rw [hj,neg_one_pow_eq_pow_mod_two,neg_one_pow_eq_pow_mod_two (R:=ZMod p) ((j+1).choose k)]
    rw [show (j+1+2^r*m).choose k%2=(j+1).choose k%2 from eq]
  let : CharP (Module.End (ZMod p) (ℕ → ZMod p)) p :=
    charP_of_injective_ringHom (algebraMap (ZMod p) (Module.End (ZMod p) (ℕ → ZMod p))).injective p
  let T : Module.End (ZMod p) (ℕ → ZMod p) := S+1
  have teq : (T^p) w=T w := by
    dsimp only [T]
    rw [add_pow_char_of_commute p (Commute.one_right S),one_pow,LinearMap.add_apply,ws]
    rfl
  have val (i : ℕ) : (T^i) w 0=(exponentialSum i k : ZMod p) := by
    dsimp only [T,exponentialSum]
    rw [(Commute.one_right S).add_pow]
    simp only [one_pow,mul_one,LinearMap.sum_apply,Finset.sum_apply,Module.End.mul_apply,
      Module.End.natCast_apply, map_nsmul,Pi.smul_apply,sshift,zero_add,Int.cast_sum,
      Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast]
    apply Finset.sum_congr rfl
    intro j hj
    change (i.choose j) • (-1:ZMod p)^(j.choose k) = _
    rw [nsmul_eq_mul,mul_comm]
  rw [←val,←val,pow_add,pow_add,Module.End.mul_apply,Module.End.mul_apply,teq,pow_one]

end AvoidingPrime

namespace AvoidingPrime

/-- Reverse Pascal's rule below a row whose interior entries vanish.
This works in characteristic two without dividing by a factorial. -/
theorem reflect_row {R : Type*} [CommRing R] {D : ℕ}
    (zeroRow : ∀ i : ℕ, 0 < i → i < D → (D.choose i : R)=0)
    (t a j : ℕ) (row : a+t+1=D) (bound : j<D) :
    (a.choose j : R)=(-1:R)^j*((t+j).choose j:R) := by
  induction t generalizing a j with
  | zero =>
    simp only [Nat.add_zero] at row
    simp only [Nat.zero_add,Nat.choose_self,Nat.cast_one,mul_one]
    induction j with
    | zero => simp
    | succ j ih =>
      have z:=zeroRow (j+1) (by omega) bound
      rw [←row,Nat.choose_succ_succ',Nat.cast_add,ih (by omega)] at z
      rw [pow_succ]
      linear_combination z
  | succ t outer =>
    induction j with
    | zero => simp
    | succ j inner =>
      have step := outer (a+1) (j+1) (by omega) bound
      have prev := inner (by omega)
      rw [Nat.choose_succ_succ',Nat.cast_add,prev] at step
      have shift : t+1+(j+1)=(t+1+j)+1 := by omega
      rw [shift,Nat.choose_succ_succ',Nat.cast_add,pow_succ]
      rw [pow_succ,show t+(j+1)=t+1+j by omega] at step
      linear_combination step

theorem reflect_prime_power (p r a t j : ℕ) (prime : p.Prime)
    (row : a+t+1=p^r) (hj : j<p^r) :
    (a.choose j:ZMod p)=(-1:ZMod p)^j*((t+j).choose j:ZMod p) := by
  exact reflect_row (fun i hi hb => (ZMod.natCast_eq_zero_iff ..).mpr
    (prime.dvd_choose_pow (Nat.ne_of_gt hi) (Nat.ne_of_lt hb))) t a j row hj

/-- Reflection exchanges a large upper-edge degree with a small binomial parity test. -/
theorem reflect_mask (r a k t h : ℕ) (row : a+t+1=2^r)
    (degree : k+h+1=2^r) (ht : t≤h) :
    a.choose k%2=h.choose t%2 := by
  have rel : k+(h-t)=a := by omega
  have flip : a.choose k=a.choose (h-t) :=
    Nat.choose_symm_of_eq_add (by omega)
  have eq:=reflect_prime_power 2 r a t (h-t) Nat.prime_two row (by omega)
  have neg : (-1:ZMod 2)=1 := by decide
  rw [neg,one_pow,one_mul,show t+(h-t)=h by omega] at eq
  have flip' : h.choose (h-t)=h.choose t := Nat.choose_symm ht
  rw [flip'] at eq
  rw [flip]
  exact (ZMod.natCast_eq_natCast_iff ..).mp eq

end AvoidingPrime

namespace AvoidingPrime
open Finset OMA.S_oeis_a269728

theorem row_minus_twice (n k D : ℕ) (h : n≤D) :
    exponentialSum n k=(2:ℤ)^n-2*∑ l ∈ range (D+1),
      if l.choose k%2=1 then (n.choose l:ℤ) else 0 := by
  let f (l : ℕ) : ℤ := if l.choose k%2=1 then (n.choose l:ℤ) else 0
  have term (l : ℕ) : (-1:ℤ)^(l.choose k)*(n.choose l:ℤ)=(n.choose l:ℤ)-2*f l := by
    rw [neg_one_pow_eq_pow_mod_two]
    dsimp [f]
    rcases Nat.mod_two_eq_zero_or_one (l.choose k) with z|z <;> simp [z] <;> ring
  have widen : ∑ l ∈ range (n+1), f l=∑ l ∈ range (D+1), f l := by
    apply sum_subset (range_mono (by omega))
    intro i hi no
    simp only [mem_range] at no
    simp [f,Nat.choose_eq_zero_of_lt (show n < i by omega)]
  have tot : ∑ l ∈ range (n+1), (n.choose l:ℤ)=(2:ℤ)^n := by exact_mod_cast n.sum_range_choose
  simp only [exponentialSum,term,sum_sub_distrib,←Finset.mul_sum,tot,widen,f]

theorem edge_sum (r k h n : ℕ) (row : k+h+1=2^r) (kp : 0<k) (hn : n≤2^r) :
    exponentialSum n k=(2:ℤ)^n-2*∑ t ∈ range (h+1),
      if h.choose t%2=1 then (n.choose (2^r-1-t):ℤ) else 0 := by
  let D:=2^r
  let g (l : ℕ) : ℤ := if l.choose k%2=1 then (n.choose l:ℤ) else 0
  have last : g D=0 := by
    have de : 2 ∣ D.choose k := Nat.prime_two.dvd_choose_pow (by omega) (by dsimp [D];omega)
    simp [g,Nat.mod_eq_zero_of_dvd de]
  rw [row_minus_twice n k D hn]
  change (2:ℤ)^n-2*(∑ l ∈ range (D+1),g l)=_
  rw [sum_range_succ,last,add_zero,←sum_range_reflect g D]
  have shrink : ∑ t ∈ range (h+1), g (D-1-t)=∑ t ∈ range D, g (D-1-t) := by
    apply sum_subset (range_mono (by dsimp [D];omega))
    intro t ht no
    simp only [mem_range] at ht no
    have z : D-1-t<k := by dsimp [D] at *;omega
    simp [g,Nat.choose_eq_zero_of_lt z]
  rw [←shrink]
  congr 2
  apply sum_congr rfl
  intro t th
  have le : t≤h := by simpa only [mem_range,Nat.lt_succ_iff] using th
  have reflected:=reflect_mask r (D-1-t) k t h (by dsimp [D];omega) row le
  simp only [g,reflected,D]

theorem reflected_weight {p D n j t : ℕ} (prime : p.Prime)
    (hD : D+1=p) (level : n+j=D) (ht : t<D) :
    (n.choose (D-1-t):ZMod p)=(-1:ZMod p)^(t+1-j)*((t+1).choose j:ZMod p) := by
  by_cases ok : j≤t+1
  · have flip : n.choose (D-1-t)=n.choose (t+1-j) :=
      Nat.choose_symm_of_eq_add (by omega)
    rw [flip]
    have e:=reflect_prime_power p 1 n j (t+1-j) prime (by simp;omega) (by simp;omega)
    rw [show j+(t+1-j)=t+1 by omega,Nat.choose_symm ok] at e
    exact e
  · rw [Nat.choose_eq_zero_of_lt (show n<D-1-t by omega),Nat.choose_eq_zero_of_lt (show t+1<j by omega)]
    simp

theorem edge_certificate (p r k h n j : ℕ) (prime : p.Prime) (oddp : 2<p)
    (fermat : 2^r+1=p) (row : k+h+1=2^r) (kp : 0<k) (level : n+j=2^r) :
    (2:ZMod p)^j*(exponentialSum n k:ZMod p)=
      ((1-2^(j+1)*∑ t ∈ range (h+1),
        if h.choose t%2=1 then (-1:ℤ)^(t+1-j)*((t+1).choose j:ℤ) else 0 : ℤ):ZMod p) := by
  have : Fact p.Prime := ⟨prime⟩
  have nz : (2:ZMod p)≠0 := by
    intro z
    have hp : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using z)
    exact (not_le_of_gt oddp) (Nat.le_of_dvd (by decide) hp)
  have unit : (2:ZMod p)^j*(2:ZMod p)^n=1 := by
    rw [←pow_add,show j+n=p-1 by omega]
    exact ZMod.pow_card_sub_one_eq_one nz
  rw [edge_sum r k h n row kp (by omega)]
  push_cast
  have e : (∑ t ∈ range (h+1), (if h.choose t%2=1 then (n.choose (2^r-1-t):ZMod p) else 0))=
      ∑ t ∈ range (h+1), if h.choose t%2=1 then (-1:ZMod p)^(t+1-j)*((t+1).choose j:ZMod p) else 0 := by
    apply sum_congr rfl
    intro t th
    have ht : t<2^r := by simp only [mem_range] at th;omega
    rw [reflected_weight prime fermat level ht]
  rw [e,mul_sub,unit,pow_succ]
  ring

end AvoidingPrime

namespace AvoidingPrime
open OMA.S_oeis_a269728

theorem finite_avoidance (p r k m : ℕ) (prime : p.Prime) (hk : k<2^r)
    (form : p=2^r*m+1) :
    (∀ n : ℕ, 0<n → ¬(p:ℤ) ∣ exponentialSum n k) ↔
    ∀ n : ℕ, 0<n → n<p → (exponentialSum n k:ZMod p)≠0 := by
  have : Fact p.Prime:=⟨prime⟩
  constructor
  · exact fun all n pos _ z => all n pos ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp z)
  · intro finiteCheck n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro pos div
      have z := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr div
      by_cases small : n<p
      · exact finiteCheck n pos small z
      · have pr := prime.two_le
        have dec : n-p+1<n := by omega
        have prev := shift_period (r:=r) (m:=m) hk form (n-p)
        rw [show n-p+p=n by omega] at prev
        exact ih _ dec (by omega) ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (prev ▸ z))

theorem least_when_first (p r k : ℕ) (_good : qualifyingPrime k r p) (first : p=2^r+1) :
    ∀ q : ℕ, qualifyingPrime k r q → p≤q := by
  intro q h
  obtain ⟨m,mp,eq⟩:=h.2.1
  rw [eq,first]
  have le : 2^r*1≤2^r*m := Nat.mul_le_mul_left _ mp
  omega

end AvoidingPrime

namespace AvoidingPrime
open Finset OMA.S_oeis_a269728

theorem edge_iff (p r k h : ℕ) (prime : p.Prime) (oddp : 2<p)
    (form : 2^r+1=p) (row : k+h+1=2^r) (kp : 0<k)
    (w : ℕ → ℤ) (hw : ∀ j, w j = 1-2^(j+1)*∑ t ∈ range (h+1),
        if h.choose t%2=1 then (-1:ℤ)^(t+1-j)*((t+1).choose j:ℤ) else 0) :
    qualifyingPrime k r p ↔ ∀ j : ℕ, j≤h+1 → ¬(p:ℤ) ∣ w j := by
  have : Fact p.Prime := ⟨prime⟩
  have nz : (2:ZMod p)≠0 := by
    intro z
    have hp : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using z)
    exact (not_le_of_gt oddp) (Nat.le_of_dvd (by decide) hp)
  have eq (n j : ℕ) (lev : n+j=2^r) :
      (2:ZMod p)^j*(exponentialSum n k:ZMod p)=(w j:ZMod p) := by
    rw [hw]
    exact edge_certificate p r k h n j prime oddp form row kp lev
  constructor
  · intro valid j small div
    let n := 2^r-j
    have nj : n+j=2^r := by dsimp [n];omega
    have pos : 0<n := by dsimp [n];omega
    have v := eq n j nj
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr div] at v
    have ez:= (mul_eq_zero.mp v).resolve_left (pow_ne_zero j nz)
    exact valid.2.2 n pos ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp ez)
  · intro cert
    refine ⟨prime,⟨1,by decide,by simpa using form.symm⟩,?_⟩
    apply (finite_avoidance p r k 1 prime (by omega) (by simpa using form.symm)).mpr
    intro n pos small ez
    let j := 2^r-n
    have nj : n+j=2^r := by dsimp [j];omega
    have v:=eq n j nj
    rw [ez,mul_zero] at v
    by_cases short : j≤h+1
    · exact cert j short ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp v.symm)
    · have ww : w j=1 := by
        rw [hw]
        have emptyS : (∑ t ∈ range (h+1),
          if h.choose t%2=1 then (-1:ℤ)^(t+1-j)*((t+1).choose j:ℤ) else 0)=0 := by
          apply sum_eq_zero
          intro t ht
          simp only [mem_range] at ht
          simp [Nat.choose_eq_zero_of_lt (show t+1 < j by omega)]
        rw [emptyS,mul_zero,sub_zero]
      rw [ww] at v
      exact (zero_ne_one : (0:ZMod p)≠1) (by simpa using v)

/-- Every upper-edge offset has a single, fixed odd obstruction integer.
Only its prime divisors can be exceptions in the Fermat-prime family. -/
theorem fixed_offset (h : ℕ) : ∃ B : ℤ, Odd B ∧
    ∀ p r k : ℕ, p.Prime → 2<p → 2^r+1=p → k+h+1=2^r → 0<k →
      (qualifyingPrime k r p ↔ ¬(p:ℤ) ∣ B) := by
  let w (j : ℕ) : ℤ := 1-2^(j+1)*∑ t ∈ range (h+1),
        if h.choose t%2=1 then (-1:ℤ)^(t+1-j)*((t+1).choose j:ℤ) else 0
  have wo (j : ℕ) : Odd (w j) := by
    dsimp [w]
    apply Odd.sub_even odd_one
    exact ((even_two (α:=ℤ)).pow_of_ne_zero (by omega : j+1≠0)).mul_right _
  refine ⟨∏ j ∈ range (h+2), w j,?_,?_⟩
  · apply Finset.prod_induction _ (fun a : ℤ => Odd a) (fun _ _ => Odd.mul) odd_one
    exact fun j _ => wo j
  · intro p r k hp gt form row kp
    have pr : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
    rw [edge_iff p r k h hp gt form row kp w (fun _ => rfl),pr.dvd_finsetProd_iff]
    simp only [mem_range]
    constructor
    · rintro all ⟨j,hj,d⟩
      exact all j (by omega) d
    · intro no j hj d
      exact no ⟨j,by omega,d⟩

end AvoidingPrime

namespace AvoidingPrime
open Finset OMA.S_oeis_a269728

theorem column_sum (m j : ℕ) :
    ∑ s ∈ range m, s.choose j=m.choose (j+1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ,ih,Nat.choose_succ_succ',add_comm]

theorem scaled_choose_le (m i : ℕ) (hi : i ≤ m) : 2^i*m.choose i ≤ 3^m := by
  have term := single_le_sum (f:=fun t => (2:ℕ)^t*1^(m-t)*m.choose t)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le hi))
  simpa only [one_pow,mul_one] using
    (term.trans_eq (add_pow (2:ℕ) 1 m).symm)

theorem obstruction_abs (h j : ℕ) (hj : j≤h+1) (w : ℤ) (val : w =
    1-2^(j+1)*∑ t ∈ range (h+1),
      if h.choose t%2=1 then (-1:ℤ)^(t+1-j)*((t+1).choose j:ℤ) else 0) :
    |w|≤1+(3:ℤ)^(h+2) := by
  let f (t : ℕ) : ℤ := if h.choose t%2=1 then (-1:ℤ)^(t+1-j)*((t+1).choose j:ℤ) else 0
  have each (t : ℕ) : |f t|≤((t+1).choose j:ℤ) := by
    dsimp [f]
    split_ifs <;> simp [abs_mul,abs_pow]
  have sumBound : |∑ t ∈ range (h+1), f t| ≤ ((h+2).choose (j+1):ℤ) := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum (fun i _ => each i)).trans
    have calcSum:=column_sum (h+2) j
    rw [sum_range_succ'] at calcSum
    exact_mod_cast (show ∑ t ∈ range (h+1), (t+1).choose j≤(h+2).choose (j+1) by omega)
  change w=1-2^(j+1)*∑ t ∈ range (h+1),f t at val
  rw [val]
  apply (abs_sub _ _).trans
  rw [abs_one,abs_mul,abs_of_nonneg (show 0≤(2:ℤ)^(j+1) by positivity)]
  apply add_le_add_right
  apply (mul_le_mul_of_nonneg_left sumBound (by positivity)).trans
  exact_mod_cast scaled_choose_le (h+2) (j+1) (by omega)

theorem safe_edge (p r k h : ℕ) (prime : p.Prime) (oddp : 2<p)
    (form : 2^r+1=p) (row : k+h+1=2^r) (kp : 0<k) (big : 1+3^(h+2)<p) :
    qualifyingPrime k r p ∧ ∀ q : ℕ, qualifyingPrime k r q → p≤q := by
  let w (j : ℕ) : ℤ := 1-2^(j+1)*∑ t ∈ range (h+1),
    if h.choose t%2=1 then (-1:ℤ)^(t+1-j)*((t+1).choose j:ℤ) else 0
  have good : qualifyingPrime k r p := by
    apply (edge_iff p r k h prime oddp form row kp w (fun _ => rfl)).mpr
    intro j hj div
    have odd : Odd (w j) := by
      dsimp [w]
      exact odd_one.sub_even (((even_two (α:=ℤ)).pow_of_ne_zero (by omega : j+1≠0)).mul_right _)
    have nz : w j≠0 := by intro z; rw [z] at odd; simpa using odd
    have pos : 0<(w j).natAbs := Int.natAbs_pos.mpr nz
    have dvd : p ∣ (w j).natAbs := by simpa using (Int.natAbs_dvd_natAbs.mpr div)
    have lower:=Nat.le_of_dvd pos dvd
    have upper:=obstruction_abs h j hj (w j) rfl
    rw [← Int.natCast_natAbs] at upper
    have lim : (w j).natAbs ≤ 1+3^(h+2) := by exact_mod_cast upper
    omega
  exact ⟨good,least_when_first p r k good form.symm⟩

end AvoidingPrime

namespace AvoidingPrime
open Finset OMA.S_oeis_a269728

/-- The obstruction residues for the first thirty offsets at the prime 65537. -/
theorem first_thirty : ∀ h : Fin 30, ∀ j : Fin 31,
    (1-2^(j.val+1)*∑ t ∈ range (h.val+1),
      if h.val.choose t%2=1 then (-1:ℤ)^(t+1-j.val)*((t+1).choose j.val:ℤ) else 0)%65537 ≠ 0 := by
  simp only [Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

theorem consecutive_large_degrees (k : ℕ) (lo : 65506 ≤ k) (hi : k ≤ 65535) :
    qualifyingPrime k 16 65537 ∧ ∀ q : ℕ, qualifyingPrime k 16 q → 65537 ≤ q := by
  have hp : Nat.Prime 65537 := by norm_num1
  let h := 65535-k
  have hh : h<30 := by dsimp [h];omega
  have row : k+h+1=2^16 := by dsimp [h];omega
  let w (j : ℕ) : ℤ := 1-2^(j+1)*∑ t ∈ range (h+1),
    if h.choose t%2=1 then (-1:ℤ)^(t+1-j)*((t+1).choose j:ℤ) else 0
  have good : qualifyingPrime k 16 65537 := by
    apply (edge_iff 65537 16 k h hp (by decide) (by decide) row (by omega) w (fun _ => rfl)).mpr
    intro j hj div
    have cert:=first_thirty ⟨h,hh⟩ ⟨j,by omega⟩
    exact cert (Int.emod_eq_zero_of_dvd div)
  exact ⟨good,least_when_first 65537 16 k good (by decide)⟩

end AvoidingPrime

namespace AvoidingPrime
open Finset OMA.S_oeis_a269728

theorem diagonal_value (k : ℕ) : exponentialSum k k=(2:ℤ)^k-2 := by
  rw [row_minus_twice k k k le_rfl]
  have diag : (∑ l ∈ range (k+1), if l.choose k%2=1 then (k.choose l:ℤ) else 0)=1 := by
    rw [sum_eq_single k]
    · simp
    · intro i hi ne
      simp only [mem_range] at hi
      simp [Nat.choose_eq_zero_of_lt (show i < k by omega)]
    · simp
  rw [diag,mul_one]

/-- At the diagonal of Pascal's triangle, all weights except the last have
positive sign. This excludes an explicit progression of degrees. -/
theorem forbidden_progression (r b p : ℕ) (form : 2^r+1=p) :
    ¬qualifyingPrime (1+2*r*b) r p := by
  intro good
  have : Fact p.Prime := ⟨good.1⟩
  have e : (2:ZMod p)^r+1=0 := by
    have eq : ((2^r+1:ℕ):ZMod p)=0 := by rw [form]; exact ZMod.natCast_self p
    push_cast at eq
    exact eq
  have neg : (2:ZMod p)^r= -1 := eq_neg_of_add_eq_zero_left e
  have evenPow : (2:ZMod p)^(1+2*r*b)=2 := by
    rw [pow_add,pow_one,show 2*r*b=r*2*b by ring,pow_mul,pow_mul,neg]
    simp
  apply good.2.2 (1+2*r*b) (by omega)
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
  rw [diagonal_value]
  push_cast
  rw [evenPow,sub_self]

theorem rejected_large_degrees (b : ℕ) :
    ¬qualifyingPrime (1+32*b) 16 65537 := forbidden_progression 16 b 65537 (by decide)

end AvoidingPrime

namespace OMA.R_oeis_a269728_R1
open Finset AvoidingPrime OMA.S_oeis_a269728

/-- There is no prime at the first admissible position of the progression.
Find a later prime whose finite positive period avoids zero. -/
def H1 : Prop := ∀ k r : ℕ, 2^(r-1)<k → k<2^r → ¬(2^r+1).Prime →
  ∃ p m : ℕ, p.Prime ∧ 1 < m ∧ p=2^r*m+1 ∧
    ∀ n : ℕ, 0<n → n<p → (exponentialSum n k:ZMod p)≠0

/-- The first admissible position is prime, but one of the explicit
upper-edge obstruction integers is divisible by it. Find an alternative. -/
def H2 : Prop := ∀ k r h : ℕ, 2^(r-1)<k → k+h+1=2^r → (2^r+1).Prime →
  (∃ j : ℕ, j≤h+1 ∧ ((2^r+1:ℕ):ℤ) ∣
    (1-2^(j+1)*∑ t ∈ range (h+1),
      if h.choose t%2=1 then (-1:ℤ)^(t+1-j)*((t+1).choose j:ℤ) else 0)) →
  ∃ p m : ℕ, p.Prime ∧ 1 < m ∧ p=2^r*m+1 ∧
    ∀ n : ℕ, 0<n → n<p → (exponentialSum n k:ZMod p)≠0

theorem later_of_solution (k r : ℕ) (hk : k<2^r)
    (h : ∃ p : ℕ, qualifyingPrime k r p) (first : ¬qualifyingPrime k r (2^r+1)) :
    ∃ p m : ℕ, p.Prime ∧ 1 < m ∧ p=2^r*m+1 ∧
      ∀ n : ℕ, 0<n → n<p → (exponentialSum n k:ZMod p)≠0 := by
  obtain ⟨p,good⟩:=h
  obtain ⟨m,mp,eq⟩:=good.2.1
  have m1 : m≠1 := by
    rintro rfl
    rw [mul_one] at eq
    exact first (eq ▸ good)
  exact ⟨p,m,good.1,by omega,eq,(finite_avoidance p r k m good.1 hk eq).mp good.2.2⟩

theorem necessary (full : type_of% @OMA.S_oeis_a269728.main) : H1 ∧ H2 := by
  constructor
  · intro k r low hk comp
    obtain ⟨p,gp,_⟩:=full k r low hk
    exact later_of_solution k r hk ⟨p,gp⟩ (fun g => comp g.1)
  · intro k r h low row prime bad
    have pos := Nat.two_pow_pos (r-1)
    obtain ⟨p,gp,_⟩:=full k r low (by omega)
    apply later_of_solution k r (by omega) ⟨p,gp⟩
    intro first
    obtain ⟨j,hj,d⟩:=bad
    exact (edge_iff (2^r+1) r k h prime (by omega) rfl row (by omega) _ (fun _ => rfl)).mp first j hj d

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a269728.main := by
  intro composite obstructed k r low hk
  have pos := Nat.two_pow_pos (r-1)
  have lift {p m : ℕ} (pr : p.Prime) (mp : 1 < m) (eq : p=2^r*m+1)
      (test : ∀ n : ℕ, 0<n → n<p → (exponentialSum n k:ZMod p)≠0) :
      qualifyingPrime k r p :=
    ⟨pr,⟨m,by omega,eq⟩,(finite_avoidance p r k m pr hk eq).mpr test⟩
  have ex : ∃ p : ℕ, qualifyingPrime k r p := by
    by_cases pr : (2^r+1).Prime
    · let h:=2^r-1-k
      have row : k+h+1=2^r := by dsimp [h];omega
      let w (j : ℕ) : ℤ := 1-2^(j+1)*∑ t ∈ range (h+1),
        if h.choose t%2=1 then (-1:ℤ)^(t+1-j)*((t+1).choose j:ℤ) else 0
      by_cases bad : ∃ j : ℕ, j≤h+1 ∧ ((2^r+1:ℕ):ℤ) ∣ w j
      · obtain ⟨p,m,prime,mp,eq,test⟩:=obstructed k r h low row pr bad
        exact ⟨p,lift prime mp eq test⟩
      · refine ⟨2^r+1,(edge_iff _ r k h pr (by omega) rfl row (by omega) w (fun _ => rfl)).mpr ?_⟩
        exact fun j hj d => bad ⟨j,hj,d⟩
    · obtain ⟨p,m,prime,mp,eq,test⟩:=composite k r low hk pr
      exact ⟨p,lift prime mp eq test⟩
  classical
  exact ⟨Nat.find ex,Nat.find_spec ex,fun q good => Nat.find_min' ex good⟩

end OMA.R_oeis_a269728_R1
