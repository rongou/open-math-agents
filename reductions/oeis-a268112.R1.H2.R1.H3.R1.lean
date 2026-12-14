import OMAReductions.R_oeis_a268112_R1_H2_R1
import Mathlib

/-!
OEIS A268112. Single-digit indices. Credit: @Deldor14.
Parent by @samuelmichelich, statement by @JeremyDevs.
Inspired by Lehmer's 1938 congruence for the midpoint harmonic number
and the exact product identity in the LTS proof linked below.
Here the fourth-order calculation is done in ZMod (p^5). The weighted
pairing 32*x+8*x^4, x=p/i, removes the second and fourth moments at
once. A fourth-power hit at the midpoint is equivalent to a cubic
moment test, and forces a Wieferich congruence modulo p^3.
Outside the midpoint we only need first-half roots modulo p.
The finite range includes the base-two Wieferich primes 1093 and 3511.
-/
namespace OMA.R_oeis_a268112_R1_H2_R1_H3_R1
open Finset OMA.S_oeis_a268112

/-- All short prefixes through the second classical Wieferich prime. -/
def H1 : Prop :=
  ∀ p k : ℕ, p.Prime → 11 ≤ p → p ≤ 3511 → 1 ≤ k → k+1 < p →
    ¬ (p:ℤ)^4 ∣ (H k).num

/-- At the midpoint only a base-two Wieferich congruence modulo the cube
needs to be considered. The reciprocal cubes only need precision p^2. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 3511 < p → 2^(p-1) ≡ 1 [MOD p^3] →
    48*((2:ZMod (p^5))^(p-1)-1) ≠
      7*(p:ZMod (p^5))^3*(∑ i ∈ Icc 1 ((p-1)/2), ((i:ZMod (p^5))⁻¹)^3)

/-- Test both members of a complementary pair only at a first-half root. -/
def H3 : Prop :=
  ∀ p k : ℕ, p.Prime → 3511 < p → 1 ≤ k → 2*k+1 < p → (p:ℤ) ∣ (H k).num →
    (¬ (p:ℤ)^4 ∣ (H k).num) ∧ (¬ (p:ℤ)^4 ∣ (H (p-1-k)).num)

theorem unit_at {p i : ℕ} (e : ℕ) (hp : p.Prime) (lo : 0 < i) (hi : i < p) :
    IsUnit (i:ZMod (p^e)) :=
  (ZMod.isUnit_iff_coprime _ _).mpr
    ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt lo hi)).symm.pow_right e)

theorem harm_mod {p k : ℕ} (e : ℕ) (hp : p.Prime) (hk : k<p) :
    p.Coprime (H k).den ∧
    ((H k).num : ZMod (p^e)) = (H k).den * ∑ i ∈ Icc 1 k, (i:ZMod (p^e))⁻¹ := by
  induction k with
  | zero => simp [H]
  | succ k ih =>
    obtain ⟨old,eq⟩ := ih (by omega)
    have add : H (k+1)=H k+1/((k+1:ℕ):ℚ) := by
      rw [H,sum_Icc_succ_top (by omega : 1≤k+1)];rfl
    have cop : p.Coprime (k+1) :=
      hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hk)
    constructor
    · rw [add]
      apply Nat.Coprime.of_dvd_right (Rat.add_den_dvd _ _)
      have d : ((1:ℚ)/((k+1:ℕ):ℚ)).den ∣ k+1 := by
        have r := Rat.den_dvd 1 (k+1:ℕ)
        rw [Rat.divInt_eq_div,Int.cast_one,Int.cast_natCast] at r
        exact_mod_cast r
      exact old.mul_right (cop.of_dvd_right d)
    have id : (H (k+1)).num * ((H k).den:ℤ) * (k+1:ℕ) =
        ((H k).num * (k+1:ℕ) + (H k).den) * (H (k+1)).den := by
      have t := add
      rw [← Rat.num_div_den (H (k+1)), ← Rat.num_div_den (H k)] at t
      have d1 : ((H k).den:ℚ)≠0 := by exact_mod_cast (H k).den_ne_zero
      have d2 : ((H (k+1)).den:ℚ)≠0 := by exact_mod_cast (H (k+1)).den_ne_zero
      have d3 : ((k+1:ℕ):ℚ)≠0 := by positivity
      field_simp at t
      rw [mul_comm _ ((H (k+1)).den:ℤ)]
      exact_mod_cast t
    have a := congrArg (Int.cast : ℤ → ZMod (p^e)) id
    simp only [Int.cast_mul,Int.cast_add,Int.cast_natCast,eq] at a
    have u := unit_at e hp (by omega : 0 < k+1) hk
    have v := (ZMod.isUnit_iff_coprime _ _).mpr (old.symm.pow_right e)
    rw [sum_Icc_succ_top (by omega : 1≤k+1)]
    apply v.mul_right_cancel
    apply u.mul_right_cancel
    linear_combination a - ((H (k+1)).den:ZMod (p^e))*(H k).den * ZMod.mul_inv_of_unit _ u

theorem harm_iff {p k : ℕ} (e : ℕ) (hp : p.Prime) (hk : k<p) :
    (p:ℤ)^e ∣ (H k).num ↔ ∑ i ∈ Icc 1 k, (i:ZMod (p^e))⁻¹ = 0 := by
  obtain ⟨c,h⟩ := harm_mod e hp hk
  rw [← Nat.cast_pow,← ZMod.intCast_zmod_eq_zero_iff_dvd,h]
  exact ((ZMod.isUnit_iff_coprime _ _).mpr (c.symm.pow_right e)).mul_right_eq_zero

theorem log_mul {R : Type*} [CommRing R] (P : R) (nil : P^5=0)
    (L : R → R) (hL : ∀ t, L (1+t)=12*t-6*t^2+4*t^3-3*t^4)
    {a b : R} (ha : ∃ x, a=1+P*x) (hb : ∃ y, b=1+P*y) :
    L (a*b)=L a + L b := by
  obtain ⟨x,rfl⟩ := ha
  obtain ⟨y,rfl⟩ := hb
  rw [show (1+P*x)*(1+P*y)=1+(P*x+P*y+P^2*x*y) by ring,hL,hL,hL]
  have z (n : ℕ) (hn : 5 ≤ n) : P^n=0 := pow_eq_zero_of_le hn nil
  ring_nf
  simp only [nil,z 6 (by decide),z 7 (by decide),z 8 (by decide),zero_mul]
  ring

theorem pair_formula {p j : ℕ} (hp : p.Prime) (a : 0 < j) (b : j < p) :
    let x := (p:ZMod (p^5))*(j:ZMod (p^5))⁻¹
    let y := (p:ZMod (p^5))*((p-j:ℕ):ZMod (p^5))⁻¹
    x+y= -(x^2+x^3+x^4) ∧ x^4+y^4=2*x^4 := by
  intro x y
  have P5 : (p:ZMod (p^5))^5=0 := by rw [← Nat.cast_pow,ZMod.natCast_self]
  have u := ZMod.mul_inv_of_unit _ (unit_at 5 hp a b)
  have v := ZMod.mul_inv_of_unit _ (unit_at 5 hp (by omega : 0<p-j) (by omega))
  have h : x+y=x*y := by
    dsimp [x,y]
    rw [Nat.cast_sub b.le] at v ⊢
    linear_combination -(p:ZMod (p^5))*((p:ZMod (p^5))-j)⁻¹*u - (p:ZMod (p^5))*(j:ZMod (p^5))⁻¹*v
  constructor
  · have x5 : x^5=0 := by dsimp [x];rw [mul_pow,P5,zero_mul]
    linear_combination (1+x+x^2+x^3+x^4)*h - (1-y)*x5
  · have z : x*y*(y-x)*(y^2+x^2)=0 := by
      dsimp [x,y]
      rw [mul_pow,mul_pow,← mul_sub,← mul_add]
      linear_combination (j:ZMod (p^5))⁻¹*((p-j:ℕ):ZMod (p^5))⁻¹*
        (((p-j:ℕ):ZMod (p^5))⁻¹-(j:ZMod (p^5))⁻¹)*
        ((((p-j:ℕ):ZMod (p^5))⁻¹)^2+((j:ZMod (p^5))⁻¹)^2)*P5
    linear_combination (y-x)*(y^2+x^2)*h + z

theorem pair_sums {R : Type*} [CommRing R] (f : ℕ → R) {p m : ℕ} (e : p=2*m+1) :
    ∑ i ∈ range m, (f (i+1) + f (p-(i+1))) =
    ∑ i ∈ range m, (f (2*(i+1)) + f (p-2*(i+1))) := by
  have step (n : ℕ) : ∑ i ∈ range (2*n), f (i+1) =
      ∑ i ∈ range n, (f (2*(i+1)) + f (2*i+1)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2*(n+1)=2*n+1+1 by omega,sum_range_succ,sum_range_succ,ih,sum_range_succ]
      rw [show 2*n+1+1=2*(n+1) by omega]
      ring
  have r := step m
  rw [two_mul m,sum_range_add,sum_add_distrib] at r
  rw [sum_add_distrib,sum_add_distrib,← sum_range_reflect (fun i => f (p-(i+1))),
    ← sum_range_reflect (fun i => f (p-2*(i+1)))]
  convert r using 2
  · exact sum_congr rfl fun i hi => congrArg f (by have := mem_range.mp hi;omega)
  · exact sum_congr rfl fun i hi => congrArg f (by have := mem_range.mp hi;omega)

theorem log_values {R : Type*} [CommRing R] (P : R) (nil : P^5=0)
    (L : R → R) (hL : ∀ t, L (1+t)=12*t-6*t^2+4*t^3-3*t^4)
    (u : ℕ → R) (m : ℕ) :
    (∃ x, (∏ i ∈ range m, (1-P*u i))=1+P*x) ∧
    L (∏ i ∈ range m, (1-P*u i)) =
      ∑ i ∈ range m, L (1-P*u i) := by
  induction m with
  | zero =>
    have := hL 0
    simp at this
    exact ⟨⟨0,by simp⟩,by simp [this]⟩
  | succ m ih =>
    obtain ⟨h,hh⟩ := ih
    rw [prod_range_succ]
    constructor
    · obtain ⟨y,hy⟩ := h
      exact ⟨y-u m-P*y*u m,by rw [hy];ring⟩
    · rw [log_mul P nil L hL h ⟨-u m,by ring⟩,hh,sum_range_succ]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4ddae9a7d9f578bacbcf0740d5028b0dbf0acdda/proofs/OeisA2326.conjecture2.R3.H1.lean (via LTS Wiki)
-- Reuse odd_prod, desc_prod, half_identity, sum_Icc_one and adapt the exact product part of lehmer.
lemma odd_prod (m : ℕ) : (∏ i ∈ range m, (2 * i + 1)) * 2 ^ m * m.factorial = (2 * m).factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ, show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Nat.factorial_succ,
      Nat.factorial_succ, Nat.factorial_succ, ← ih]
    ring

lemma desc_prod (m : ℕ) : (∏ i ∈ range m, (2 * m - i)) * m.factorial = (2 * m).factorial := by
  rw [← Nat.descFactorial_eq_prod_range]
  have := Nat.factorial_mul_descFactorial (show m ≤ 2 * m by omega)
  rw [show 2 * m - m = m by omega] at this
  rw [mul_comm]; exact this

lemma half_identity (m : ℕ) :
    ∏ i ∈ range m, (2 * m - i) = 2 ^ m * ∏ i ∈ range m, (2 * i + 1) := by
  have h1 := desc_prod m
  have h2 := odd_prod m
  have hf : 0 < m.factorial := Nat.factorial_pos m
  have : (∏ i ∈ range m, (2 * m - i)) * m.factorial =
      (2 ^ m * ∏ i ∈ range m, (2 * i + 1)) * m.factorial := by
    rw [h1, ← h2]; ring
  exact Nat.eq_of_mul_eq_mul_right hf this

lemma sum_Icc_one {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) :
    ∑ j ∈ Icc 1 m, f j = ∑ i ∈ range m, f (i + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]


lemma product_key {p m : ℕ} (hpm : p=2*m+1) (u : ℕ → ZMod (p^5))
    (hu : ∀ i ∈ range m, ((i + 1 : ℕ) : ZMod (p ^ 5)) * u i = 1)
    (w : ZMod (p^5)) (hw : 2*w=1) :
    (∏ i ∈ range m, (1 - (p:ZMod (p^5))*u i)) =
      2^(p-1) * ∏ i ∈ range m, (1 - (p:ZMod (p^5))*(w*u i)) := by
  set P : ZMod (p ^ 5) := (p : ZMod (p ^ 5)) with hP_def
  have hid := congrArg (Nat.cast : ℕ → ZMod (p ^ 5)) (half_identity m)
  rw [Nat.cast_prod, Nat.cast_mul, Nat.cast_prod, Nat.cast_pow] at hid
  have L : ∏ i ∈ range m, (((2 * m - i : ℕ)) : ZMod (p ^ 5)) =
      ∏ i ∈ range m, (P - ((i + 1 : ℕ) : ZMod (p ^ 5))) := by
    refine prod_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    have : (2 * m - i) + (i + 1) = p := by omega
    rw [eq_sub_iff_add_eq, ← Nat.cast_add, this]
  have Rt : ∏ i ∈ range m, ((2 * i + 1 : ℕ) : ZMod (p ^ 5)) =
      ∏ i ∈ range m, (P - 2 * ((i + 1 : ℕ) : ZMod (p ^ 5))) := by
    rw [← prod_range_reflect]
    refine prod_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    have : (2 * (m - 1 - i) + 1) + 2 * (i + 1) = p := by omega
    rw [eq_sub_iff_add_eq, hP_def, ← this]
    push_cast
    ring
  rw [L, Rt] at hid
  have F1 : ∀ i ∈ range m, P - ((i + 1 : ℕ) : ZMod (p ^ 5)) =
      (-((i + 1 : ℕ) : ZMod (p ^ 5))) * (1 - P * u i) := by
    intro i hi
    linear_combination (-P) * hu i hi
  have F2 : ∀ i ∈ range m, P - 2 * ((i + 1 : ℕ) : ZMod (p ^ 5)) =
      2 * ((-((i + 1 : ℕ) : ZMod (p ^ 5))) * (1 - P * (w * u i))) := by
    intro i hi
    linear_combination (-P) * hw + (-2 * P * w) * hu i hi
  rw [prod_congr rfl F1, prod_congr rfl F2, prod_mul_distrib, prod_mul_distrib, prod_mul_distrib,
    prod_const, card_range] at hid
  have hC : (∏ i ∈ range m, (-((i + 1 : ℕ) : ZMod (p ^ 5)))) * ∏ i ∈ range m, (-u i) = 1 := by
    rw [← prod_mul_distrib]
    apply prod_eq_one
    intro i hi
    linear_combination hu i hi

  rw [show p-1=m+m by omega,pow_add]
  set X := ∏ i ∈ range m, (1 - P*u i)
  set Y := ∏ i ∈ range m, (1 - P*(w*u i))
  linear_combination (∏ i ∈ range m, (-u i)) * hid - (X - 2 ^ m * 2 ^ m * Y) * hC

/-- A fourth-order half-harmonic congruence. Multiplying the truncated
logarithm by 16 allows the entire quadratic and quartic contribution
to be eliminated by summing f(j)=32(p/j)+8(p/j)^4 in two ways. -/
theorem midpoint {p m : ℕ} (hp : p.Prime) (big : 11 ≤ p) (e : p=2*m+1) :
    let P := (p:ZMod (p^5))
    let t := (2:ZMod (p^5))^(p-1)-1
    16*(12*t-6*t^2+4*t^3-3*t^4) =
      -96*P*(∑ i ∈ Icc 1 m, (i:ZMod (p^5))⁻¹) +
      28*P^3*(∑ i ∈ Icc 1 m, ((i:ZMod (p^5))⁻¹)^3) := by
  intro P t
  let L := fun z : ZMod (p^5) => 12*(z-1)-6*(z-1)^2+4*(z-1)^3-3*(z-1)^4
  have law (z) : L (1+z) = 12*z-6*z^2+4*z^3-3*z^4 := by dsimp [L];ring
  have nil : P^5=0 := by dsimp [P];rw [← Nat.cast_pow,ZMod.natCast_self]
  let u := fun i : ℕ => ((i+1:ℕ):ZMod (p^5))⁻¹
  let w := (2:ZMod (p^5))⁻¹
  have hw : 2*w=1 := by
    simpa [w] using ZMod.mul_inv_of_unit _ (unit_at 5 hp (by decide : 0 < 2) (by omega))
  have hu (i) (hi : i ∈ range m) : ((i+1:ℕ):ZMod (p^5))*u i=1 :=
    ZMod.mul_inv_of_unit _ (unit_at 5 hp (by omega) (by have := mem_range.mp hi;omega))
  have hq : ∃ a : ZMod (p^5), (2:ZMod (p^5))^(p-1)=1+P*a := by
    have h := (Nat.ModEq.pow_card_sub_one_eq_one hp
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega))).symm)
    obtain ⟨a,ha⟩ := Nat.modEq_iff_dvd.mp h.symm
    have k := congrArg (Int.cast : ℤ → ZMod (p^5)) ha
    push_cast at k
    exact ⟨a,by dsimp [P];linear_combination k⟩
  have hx := (log_values P nil L law u m).2
  obtain ⟨hy,ly⟩ := log_values P nil L law (fun i => w*u i) m
  rw [product_key e u hu w hw,log_mul P nil L law hq hy,ly] at hx
  let X := fun j : ℕ => P*(j:ZMod (p^5))⁻¹
  let f := fun j => 32*X j + 8*(X j)^4
  have row (j : ℕ) (lo : 0 < j) (hi : j < p) :
      16*L (1-X j) = 3*(f j+f (p-j))-192*X j+32*(X j)^3 := by
    obtain ⟨h,g⟩ := pair_formula hp lo hi
    change X j+X (p-j) = -((X j)^2+(X j)^3+(X j)^4) at h
    change (X j)^4+(X (p-j))^4 = 2*(X j)^4 at g
    dsimp only [L,f]
    linear_combination -96*h -24*g
  have rows (i : ℕ) (hi : i ∈ range m) :
      16*L (1-P*u i) - 16*L (1-P*(w*u i)) =
        3*(f (i+1)+f (p-(i+1))) - 3*(f (2*(i+1))+f (p-2*(i+1))) -
        96*P*u i + 28*P^3*(u i)^3 := by
    have := mem_range.mp hi
    have a := row (i+1) (by omega) (by omega)
    have b := row (2*(i+1)) (by omega) (by omega)
    have y : X (2*(i+1))=P*(w*u i) := by
      dsimp only [X,u,w]
      have unit := unit_at 5 hp (by omega : 0 < 2*(i+1)) (by omega)
      have lhs := ZMod.mul_inv_of_unit _ unit
      apply unit.mul_left_cancel
      rw [← mul_assoc, mul_comm _ P,mul_assoc,lhs,mul_one]
      rw [Nat.cast_mul,Nat.cast_ofNat]
      change P=2*((i+1:ℕ):ZMod (p^5))*(P*(w*u i))
      linear_combination -P*hw - 2*P*w*hu i hi
    rw [y] at b
    change 16*L (1-P*u i) = _-192*(P*u i)+32*(P*u i)^3 at a
    have scale : 2*(P*(w*u i))=P*u i := by linear_combination P*u i*hw
    linear_combination a - b +
      (96-4*((2*(P*(w*u i)))^2+2*(P*(w*u i))*(P*u i)+(P*u i)^2))*scale
  have r := sum_congr (s₁:=range m) rfl rows
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum] at r
  have q := pair_sums f e
  simp only [sum_add_distrib] at q
  rw [sum_Icc_one,sum_Icc_one]
  change 16*L (2^(p-1)) = -96*P*(∑ i ∈ range m,u i)+28*P^3*(∑ i ∈ range m,(u i)^3)
  linear_combination 16*hx + r + 3*q

theorem unit_coeff {p : ℕ} (e : ℕ) (hp : p.Prime) (big : 11 ≤ p) :
    IsUnit (48:ZMod (p^e)) ∧ IsUnit (96:ZMod (p^e)) ∧ IsUnit (192:ZMod (p^e)) := by
  have a : IsUnit (2:ZMod (p^e)) := by simpa using unit_at e hp (by decide : 0 < 2) (by omega)
  have b : IsUnit (3:ZMod (p^e)) := by simpa using unit_at e hp (by decide : 0 < 3) (by omega)
  exact ⟨by rw [show (48:ZMod (p^e))=2^4*3 by ring];exact (a.pow 4).mul b,by rw [show (96:ZMod (p^e))=2^5*3 by ring];exact (a.pow 5).mul b,by rw [show (192:ZMod (p^e))=2^6*3 by ring];exact (a.pow 6).mul b⟩

theorem midpoint_test {p m : ℕ} (hp : p.Prime) (big : 11 ≤ p) (e : p=2*m+1) :
    let P := (p:ZMod (p^5))
    let t := (2:ZMod (p^5))^(p-1)-1
    let C := ∑ i ∈ Icc 1 m, ((i:ZMod (p^5))⁻¹)^3
    (p:ℤ)^4 ∣ (H m).num ↔ 48*t = 7*P^3*C := by
  intro P t C
  let S := ∑ i ∈ Icc 1 m, (i:ZMod (p^5))⁻¹
  have nil : P^5=0 := by dsimp [P];rw [← Nat.cast_pow,ZMod.natCast_self]
  have z : (P^3*C)^2=0 := by rw [mul_pow,← pow_mul,pow_eq_zero_of_le (by decide : 5 ≤ 3*2) nil,zero_mul]
  have nt : t^5=0 := by
    have h := (Nat.ModEq.pow_card_sub_one_eq_one hp
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega))).symm)
    obtain ⟨a,ha⟩ := Nat.modEq_iff_dvd.mp h.symm
    have k := congrArg (Int.cast : ℤ → ZMod (p^5)) ha
    push_cast at k
    dsimp [t]
    rw [k,mul_pow,← Nat.cast_pow,ZMod.natCast_self,zero_mul]
  have eq : 16*(12*t-6*t^2+4*t^3-3*t^4) = -96*P*S + 28*P^3*C := midpoint hp big e
  have bridge : (p:ℤ)^4 ∣ (H m).num ↔ P*S=0 := by
    obtain ⟨c,h⟩ := harm_mod 5 hp (by omega : m < p)
    have u := (ZMod.isUnit_iff_coprime _ _).mpr (c.symm.pow_right 5)
    rw [← u.mul_right_eq_zero,← mul_assoc,mul_comm _ P,mul_assoc]
    change _ ↔ P*((H m).den*∑ i ∈ Icc 1 m,(i:ZMod (p^5))⁻¹)=0
    rw [← h]
    dsimp [P]
    rw [show (p:ZMod (p^5))=((p:ℤ):ZMod (p^5)) by simp,← Int.cast_mul,ZMod.intCast_zmod_eq_zero_iff_dvd,
      Nat.cast_pow,show (p:ℤ)^5=(p:ℤ)*(p:ℤ)^4 by ring,
      mul_dvd_mul_iff_left (by exact_mod_cast hp.ne_zero : (p:ℤ)≠0)]
  obtain ⟨a,b,c⟩ := unit_coeff 5 hp big
  rw [bridge]
  constructor
  · intro hit
    let V := t*(-96+64*t-48*t^2)
    have nv : IsNilpotent V := ⟨5,by dsimp [V];rw [mul_pow,nt,zero_mul]⟩
    have uv := nv.isUnit_add_left_of_commute c (Commute.all _ _)
    have l : (192+V)*t = 28*(P^3*C) := by
      dsimp [V]
      linear_combination eq - 96*hit
    have t2 : t^2=0 := by
      apply (uv.pow 2).mul_right_eq_zero.mp
      rw [← mul_pow,l,mul_pow,z,mul_zero]
    have t3 := pow_eq_zero_of_le (by decide : 2 ≤ 3) t2
    have t4 := pow_eq_zero_of_le (by decide : 2 ≤ 4) t2
    have four : IsUnit (4:ZMod (p^5)) := by simpa using unit_at 5 hp (by decide : 0 < 4) (by omega)
    apply four.mul_left_cancel
    linear_combination eq - 96*hit + 96*t2 - 64*t3 + 48*t4
  · intro h
    have t2 : t^2=0 := by
      apply (a.pow 2).mul_right_eq_zero.mp
      rw [← mul_pow,h,mul_assoc,mul_pow,z,mul_zero]
    have t3 := pow_eq_zero_of_le (by decide : 2 ≤ 3) t2
    have t4 := pow_eq_zero_of_le (by decide : 2 ≤ 4) t2
    apply b.mul_right_eq_zero.mp
    linear_combination eq - 4*h + 96*t2 - 64*t3 + 48*t4

theorem cube_filter {p : ℕ} (hp : p.Prime) (big : 11 ≤ p) (C : ZMod (p^5))
    (h : 48*((2:ZMod (p^5))^(p-1)-1)=7*(p:ZMod (p^5))^3*C) :
    2^(p-1) ≡ 1 [MOD p^3] := by
  let φ := ZMod.castHom (show p^3 ∣ p^5 from pow_dvd_pow _ (by decide)) (ZMod (p^3))
  have a := congrArg φ h
  simp only [map_mul,map_ofNat,map_pow,map_natCast,map_sub,map_one,
    show (p:ZMod (p^3))^3=0 by rw [← Nat.cast_pow,ZMod.natCast_self],mul_zero,zero_mul] at a
  have b := sub_eq_zero.mp ((unit_coeff 3 hp big).1.mul_right_eq_zero.mp a)
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by push_cast;exact b)

theorem fold {p k : ℕ} (hp : p.Prime) (big : 11 ≤ p) (hk : k < p) :
    (p:ℤ) ∣ (H k).num ↔ (p:ℤ) ∣ (H (p-1-k)).num := by
  let : Fact p.Prime := ⟨hp⟩
  have bridge (j) (hj : j < p) :
      (p:ℤ) ∣ (H j).num ↔ ∑ i ∈ Icc 1 j, (i:ZMod p)⁻¹ = 0 := by
    have h := harm_iff 1 hp hj
    rw [pow_one,pow_one] at h
    exact h
  have f (i) (hi : i < p-1) :
      ∑ j ∈ Icc 1 (i+1), (j:ZMod p)⁻¹ - ∑ j ∈ Icc 1 (p-1-(i+1)), (j:ZMod p)⁻¹ =
      ∑ j ∈ Icc 1 i, (j:ZMod p)⁻¹ - ∑ j ∈ Icc 1 (p-1-i), (j:ZMod p)⁻¹ := by
    have d : ((p-1-i:ℕ):ZMod p) = -((i+1:ℕ):ZMod p) := by
      rw [eq_neg_iff_add_eq_zero,← Nat.cast_add,show p-1-i+(i+1)=p by omega,ZMod.natCast_self]
    have r := sum_Icc_succ_top (show 1 ≤ (p-1-(i+1))+1 by omega) (fun j => (j:ZMod p)⁻¹)
    rw [show p-1-(i+1)+1=p-1-i by omega,d,inv_neg] at r
    rw [sum_Icc_succ_top (by omega : 1 ≤ i+1),r]
    ring
  have const (j) (hj : j < p) :
      ∑ i ∈ Icc 1 j, (i:ZMod p)⁻¹ - ∑ i ∈ Icc 1 (p-1-j), (i:ZMod p)⁻¹ =
       -(∑ i ∈ Icc 1 (p-1), (i:ZMod p)⁻¹) := by
    induction j with
    | zero => simp
    | succ j ih => rw [f j (by omega),ih (by omega)]
  have odd := hp.eq_two_or_odd.resolve_left (by omega)
  let m := (p-1)/2
  have hm : p=2*m+1 := by dsimp [m];omega
  have mid := const m (by omega)
  rw [show p-1-m=m by omega,sub_self] at mid
  have r := const k hk
  rw [← mid,sub_eq_zero] at r
  rw [bridge _ hk,bridge _ (by omega),r]

theorem main : H1 → H2 → H3 → OMA.R_oeis_a268112_R1_H2_R1.H3 := by
  intro small center paired p k hp big hk lt
  by_cases b : p ≤ 3511
  · exact small p k hp big b hk lt
  intro hit
  have root := (dvd_pow_self _ (by decide : 4≠0)).trans hit
  rcases lt_trichotomy (2*k+1) p with h|h|h
  · exact (paired p k hp (by omega) hk h root).1 hit
  · have key := (midpoint_test hp big h.symm).mp hit
    have cube := cube_filter hp big _ key
    apply center p hp (by omega) cube
    rw [show (p-1)/2=k by omega]
    exact key
  · have other := (fold hp big (by omega : k < p)).mp root
    have back := (paired p (p-1-k) hp (by omega) (by omega) (by omega) other).2
    rw [show p-1-(p-1-k)=k by omega] at back
    exact back hit

end OMA.R_oeis_a268112_R1_H2_R1_H3_R1
