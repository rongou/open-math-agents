import OMAReductions.R_oeis_a273488_R1
import Mathlib

-- Credit: @AlbertYe2.
-- The cube interval lemma follows the parent reduction by @mythintios.

namespace OMA.A273488

private def cubic (x y z : ℤ) : ℤ := x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3

private theorem expand_mod (p m x y z u v w : ℤ) (hm : p ∣ m) :
    cubic (x + m*u) (y + m*v) (z + m*w) ≡
      cubic x y z + m * (3*x^2*u + 15*y^2*v + 72*z^2*w) [ZMOD m*p] := by
  rw [Int.modEq_iff_dvd]
  obtain ⟨k,hk⟩ := hm
  refine ⟨-(k*(3*x*u^2 + m*u^3 + 15*y*v^2 + 5*m*v^3 + 72*z*w^2 + 24*m*w^3)),?_⟩
  simp only [cubic]
  linear_combination -(m*(3*x*u^2 + m*u^3 + 15*y*v^2 + 5*m*v^3 + 72*z*w^2 + 24*m*w^3))*hk

/-- A solution of the linear equations for the next digits lifts both cubic
congruences. The sum is also exact if the digits have the indicated integer sum. -/
theorem lift_digits (p m x y z u v w C R L Q : ℤ) (hm : p ∣ m)
    (hC : C = x + y + z + m*L) (hR : R = cubic x y z + m*Q)
    (hL : u+v+w ≡ L [ZMOD p]) (hQ : 3*x^2*u + 15*y^2*v + 72*z^2*w ≡ Q [ZMOD p]) :
    (x+m*u)+(y+m*v)+(z+m*w) ≡ C [ZMOD m*p] ∧
      cubic (x+m*u) (y+m*v) (z+m*w) ≡ R [ZMOD m*p] := by
  constructor
  · rw [hC, show (x+m*u)+(y+m*v)+(z+m*w) = (x+y+z)+m*(u+v+w) by ring]
    exact (Int.ModEq.refl (x+y+z)).add hL.mul_left'
  · rw [hR]
    exact (expand_mod p m x y z u v w hm).trans ((Int.ModEq.refl _).add hQ.mul_left')

private theorem expand_mod_three (m x y z u v w : ℤ) (hm : (3 : ℤ) ∣ m) :
    cubic (x + m*u) (y + m*v) (z + m*w) ≡
      cubic x y z + (3*m) * (x^2*u + 5*y^2*v + 24*z^2*w) [ZMOD (3*m)*3] := by
  rw [Int.modEq_iff_dvd]
  obtain ⟨k, rfl⟩ := hm
  refine ⟨-(k*(x*u^2 + 5*y*v^2 + 24*z*w^2) + k^2*(u^3 + 5*v^3 + 24*w^3)), ?_⟩
  simp only [cubic]
  ring

/-- At 3 the cubic congruence can be maintained one digit ahead of the sum. -/
theorem lift_digits_three (m x y z u v w C R L Q : ℤ) (hm : (3 : ℤ) ∣ m)
    (hC : C = x+y+z + m*L) (hR : R = cubic x y z + (3*m)*Q)
    (hL : u+v+w ≡ L [ZMOD 3]) (hQ : x^2*u + 5*y^2*v + 24*z^2*w ≡ Q [ZMOD 3]) :
    (x+m*u)+(y+m*v)+(z+m*w) ≡ C [ZMOD m*3] ∧
      cubic (x+m*u) (y+m*v) (z+m*w) ≡ R [ZMOD (3*m)*3] := by
  constructor
  · rw [hC, show (x+m*u)+(y+m*v)+(z+m*w) = (x+y+z)+m*(u+v+w) by ring]
    exact (Int.ModEq.refl (x+y+z)).add hL.mul_left'
  · rw [hR]
    exact (expand_mod_three m x y z u v w hm).trans ((Int.ModEq.refl _).add hQ.mul_left')

/-- Distinct coefficients make a direction of the solution line invertible in
each coordinate, and the line addresses any pair of target values. -/
theorem linear_line {K : Type} [Field K] (a b c L Q : K)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    ∃ x y z u v w : K, x+y+z = L ∧ a*x+b*y+c*z = Q ∧
      u+v+w = 0 ∧ a*u+b*v+c*w = 0 ∧ u ≠ 0 ∧ v ≠ 0 ∧ w ≠ 0 := by
  let x := (Q - b*L)/(a-b)
  have hne : a-b ≠ 0 := sub_ne_zero.mpr hab
  have hx : x*(a-b) = Q-b*L := div_mul_cancel₀ _ hne
  refine ⟨x,L-x,0,b-c,c-a,a-b,?_,?_,?_,?_,sub_ne_zero.mpr hbc,sub_ne_zero.mpr hca,hne⟩
  · ring
  · linear_combination hx
  · ring
  · ring

end OMA.A273488

namespace OMA.CubicCarry

open Finset

private theorem sum_residues (p : ℕ) [NeZero p] :
    (∑ t : ZMod p, t.val) * 2 = p * (p-1) := by
  cases p with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    change (∑ t : Fin (n+1), t.val) * 2 = (n+1)*((n+1)-1)
    rw [Fin.sum_univ_eq_sum_range fun i => i]
    exact Finset.sum_range_id_mul_two _

private theorem sum_affine {p : ℕ} [Fact p.Prime] (a b : ZMod p) (hb : b ≠ 0) :
    (∑ t : ZMod p, (a+b*t).val) = ∑ t : ZMod p, t.val := by
  let f : ZMod p → ZMod p := fun t => a+b*t
  have hbij : Function.Bijective f := by
    constructor
    · intro t u h
      exact mul_left_cancel₀ hb (add_left_cancel h)
    · intro u
      refine ⟨(u-a)/b, ?_⟩
      dsimp [f]
      field_simp
      ring
  exact Fintype.sum_bijective f hbij _ _ (fun _ => rfl)

/-- The canonical representatives on a nondegenerate affine line with first slope one
attain the ordinary sum L in the interval [p-2, 2p-1]. -/
theorem exact_digit_sum {p L : ℕ} [Fact p.Prime] (hp : 2 ≤ p)
    (hlo : p ≤ L+2) (hhi : L < 2*p)
    (a b c u v : ZMod p) (hu : u ≠ 0) (hv : v ≠ 0)
    (hdir : 1+u+v=0) (hbase : a+b+c=L) :
    ∃ t : ZMod p, (a+t).val + (b+u*t).val + (c+v*t).val = L := by
  classical
  let S (t : ZMod p) := (a+t).val + (b+u*t).val + (c+v*t).val
  change ∃ t, S t = L
  have hp0 : 0 < p := by omega
  have hp1 : p ≠ 1 := by omega
  have hm : ∀ t, S t ≡ L [MOD p] := by
    intro t
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simp only [S, Nat.cast_add, ZMod.natCast_zmod_val]
    calc
      _ = a+b+c + (1+u+v)*t := by ring
      _ = _ := by rw [hdir, hbase]; ring
  have hmstep : 1+u.val+v.val ≡ 0 [MOD p] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, ZMod.natCast_zmod_val] using hdir
  have hslope : 1+u.val+v.val ≤ p :=
    Nat.ModEq.le_of_lt_add (hmstep.trans (by exact (Nat.modEq_zero_iff_dvd.mpr dvd_rfl).symm))
      (by have := u.val_lt; have := v.val_lt; omega)
  have hstep (t : ZMod p) : S (t+1) ≤ S t+p := by
    have h1 := ZMod.val_add_le (a+t) (1 : ZMod p)
    have h2 := ZMod.val_add_le (b+u*t) u
    have h3 := ZMod.val_add_le (c+v*t) v
    rw [ZMod.val_one'' hp1] at h1
    simp only [S, mul_add, mul_one, ← add_assoc]
    omega
  have hsum : (∑ t, S t)*2 = 3*(p*(p-1)) := by
    simp only [S, Finset.sum_add_distrib]
    rw [show (∑ t : ZMod p, (a+t).val) = ∑ t : ZMod p, t.val by
      simpa using (sum_affine a (1 : ZMod p) one_ne_zero),
      sum_affine b u hu, sum_affine c v hv]
    have h := sum_residues p
    omega
  by_contra! hne
  have low : ∃ x, S x < L := by
    by_contra! hf
    have hi (t : ZMod p) : L+p ≤ S t := (hm t).symm.add_le_of_lt (by
      specialize hne t
      specialize hf t
      omega)
    have hh := Finset.sum_le_sum (s := (Finset.univ : Finset (ZMod p))) (fun t _ => hi t)
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul] at hh
    have hcmp : 3*(p-1)<2*(L+p) := by omega
    nlinarith [Nat.mul_lt_mul_of_pos_left hcmp hp0]
  obtain ⟨x,hx⟩ := low
  have all_low : ∀ t, S t < L := by
    have hi : ∀ i : ℕ, S (x+(i:ZMod p)) < L := by
      intro i
      induction i with
      | zero => simpa using hx
      | succ i ih =>
        rw [Nat.cast_succ, ← add_assoc]
        let w := x+(i:ZMod p)
        have h1 : S w < L := ih
        have h2 := hstep w
        have h3 := (hm (w+1)).le_of_lt_add (by omega)
        have h4 := hne (w+1)
        change S (w+1) < L
        omega
    intro t
    simpa using hi (t-x).val
  have lo (t : ZMod p) : S t + p ≤ L := (hm t).add_le_of_lt (all_low t)
  have hh := Finset.sum_le_sum (s := (Finset.univ : Finset (ZMod p))) (fun t _ => lo t)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
    smul_eq_mul] at hh
  have hcmp : 2*L < 3*(p-1)+2*p := by omega
  nlinarith [Nat.mul_lt_mul_of_pos_left hcmp hp0]

/-- Under pairwise distinct linear coefficients, one can choose the last digits
with both a prescribed ordinary sum and a prescribed weighted sum modulo p. -/
theorem linear_digits {p L : ℕ} [Fact p.Prime]
    (hlo : p ≤ L+2) (hhi : L < 2*p)
    (d₁ d₂ d₃ w : ZMod p) (h₁₂ : d₁ ≠ d₂) (h₁₃ : d₁ ≠ d₃) (h₂₃ : d₂ ≠ d₃) :
    ∃ x y z : ℕ, x < p ∧ y < p ∧ z < p ∧ x+y+z=L ∧
      d₁*(x:ZMod p)+d₂*(y:ZMod p)+d₃*(z:ZMod p)=w := by
  have hd : d₂-d₃ ≠ 0 := sub_ne_zero.mpr h₂₃
  let u := (d₃-d₁)/(d₂-d₃)
  let v := (d₁-d₂)/(d₂-d₃)
  let b := (w-d₃*(L:ZMod p))/(d₂-d₃)
  have hu : u ≠ 0 := div_ne_zero (sub_ne_zero.mpr h₁₃.symm) hd
  have hv : v ≠ 0 := div_ne_zero (sub_ne_zero.mpr h₁₂) hd
  have hdir : 1+u+v=0 := by dsimp [u,v]; field_simp; ring
  have hwdir : d₁+d₂*u+d₃*v=0 := by dsimp [u,v]; field_simp; ring
  have hbase : (0:ZMod p)+b+((L:ZMod p)-b)=L := by ring
  have hwbase : d₂*b+d₃*((L:ZMod p)-b)=w := by dsimp [b]; field_simp; ring
  obtain ⟨t,ht⟩ := exact_digit_sum (Fact.out : p.Prime).two_le hlo hhi
    0 b ((L:ZMod p)-b) u v hu hv hdir hbase
  simp only [zero_add] at ht
  refine ⟨t.val, (b+u*t).val, ((L:ZMod p)-b+v*t).val,
    t.val_lt, (b+u*t).val_lt, ((L:ZMod p)-b+v*t).val_lt, ht, ?_⟩
  simp only [ZMod.natCast_zmod_val]
  calc
    _ = d₂*b+d₃*((L:ZMod p)-b) + (d₁+d₂*u+d₃*v)*t := by ring
    _ = w := by rw [hwdir, hwbase]; ring

/-- Converting fixed lower digits and an ordinary target to its last-digit interval. -/
theorem last_digit_window {s p C x y z L : ℕ} (hx : x < s) (hy : y < s) (hz : z < s)
    (hlo : p*s ≤ C) (hhi : C < 2*p*s) (heq : C=x+y+z+s*L) :
    p ≤ L+2 ∧ L < 2*p := by
  constructor
  · by_contra! h
    have hsl := Nat.mul_le_mul_left s (show L+3 ≤ p by omega)
    nlinarith
  · by_contra! h
    have hsl := Nat.mul_le_mul_left s h
    nlinarith

/-- Completing a lower-digit lift below s to an exact coordinate sum C in [ps,2ps),
while satisfying an arbitrary consistent weighted derivative constraint. -/
theorem complete_lift {p s C x y z : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (hx : x < s) (hy : y < s) (hz : z < s) (hlo : p*s ≤ C) (hhi : C < 2*p*s)
    (hprev : x+y+z ≡ C [MOD s])
    (d₁ d₂ d₃ w : ZMod p) (h₁₂ : d₁ ≠ d₂) (h₁₃ : d₁ ≠ d₃) (h₂₃ : d₂ ≠ d₃) :
    ∃ i j k : ℕ, i<p ∧ j<p ∧ k<p ∧
      x+s*i < p*s ∧ y+s*j < p*s ∧ z+s*k < p*s ∧
      (x+s*i)+(y+s*j)+(z+s*k)=C ∧
      d₁*(i:ZMod p)+d₂*(j:ZMod p)+d₃*(k:ZMod p)=w := by
  have hle : x+y+z ≤ C := by nlinarith [Nat.mul_le_mul_right s hp]
  obtain ⟨L, hL⟩ := (Nat.modEq_iff_dvd' hle).mp hprev
  have hC : C=x+y+z+s*L := by omega
  obtain ⟨hLlo,hLhi⟩ := last_digit_window hx hy hz hlo hhi hC
  obtain ⟨i,j,k,hi,hj,hk,hS,hw⟩ := linear_digits hLlo hLhi d₁ d₂ d₃ w h₁₂ h₁₃ h₂₃
  have bounded (a l : ℕ) (ha : a < s) (hl : l < p) : a+s*l < p*s := by
    nlinarith [Nat.mul_le_mul_left s (show l+1 ≤ p by omega)]
  refine ⟨i,j,k,hi,hj,hk,bounded _ _ hx hi,bounded _ _ hy hj,bounded _ _ hz hk,?_,hw⟩
  rw [hC, ← hS]
  ring

end OMA.CubicCarry

namespace OMA.A273488

private theorem three_cubes (a : ℕ) (ha : 6 ≤ a) :
    ∃ t : ℕ, 3^a ≤ t^3 ∧ (t+2)^3 < 2*3^a := by
  by_cases h6 : a = 6
  · subst a
    exact ⟨9, by decide, by decide⟩
  have h2187 : 2187 ≤ 3^a := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 7 ≤ a)
  let n := (3 : ℕ)^a
  have hex : ∃ t : ℕ, n ≤ t^3 := ⟨n, le_self_pow₀ (by omega) (by decide)⟩
  let t := Nat.find hex
  have ht : n ≤ t^3 := Nat.find_spec hex
  have ht13 : 13 ≤ t := by
    by_contra hh
    have h12 : t ≤ 12 := by omega
    have hpow : t ^ 3 ≤ (12 : ℕ)^3 := Nat.pow_le_pow_left h12 _
    change 3^a ≤ t^3 at ht
    omega
  have hprev : (t-1)^3 < n := Nat.lt_of_not_ge (Nat.find_min hex (by omega : t-1 < t))
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le ht13
  refine ⟨t,ht,?_⟩
  change (t+2)^3 < 2*n
  rw [hk] at hprev ⊢
  rw [show 13+k-1=12+k by omega] at hprev
  have hpoly : (13+k+2)^3 ≤ 2*(12+k)^3 := by
    nlinarith [Nat.zero_le (k^2), Nat.zero_le (k^3)]
  omega

private theorem cube_mod_three (t : ℕ) : t^3 % 3 = t % 3 := by
  rw [Nat.pow_mod]
  have hm : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
  rcases hm with h | h | h <;> rw [h]

private theorem base_three : ∀ t : Fin 3, ∀ r : Fin 9,
    ∃ k x y z : Fin 3, 0 < x.val ∧
      (x.val+y.val+z.val)%3=(t.val+k.val)%3 ∧
      (x.val^3+5*y.val^3+24*z.val^3)%9=r.val := by
  decide +kernel

private theorem red_three (u : ℤ) : u % 3 ≡ u [ZMOD 3] := by
  show u % 3 % 3 = u % 3
  simp

private theorem unchanged_three (x m u : ℤ) (hm : (3 : ℤ) ∣ m) : x+m*u ≡ x [ZMOD 3] := by
  rw [Int.modEq_iff_dvd]
  rw [show x-(x+m*u) = -(m*u) by ring]
  exact dvd_neg.mpr (dvd_mul_of_dvd_left hm u)

private theorem three_lift_step (m x y z C R : ℤ) (hm : (3 : ℤ) ∣ m)
    (hm0 : 0 < m) (hx : 0 ≤ x ∧ x < m) (hy : 0 ≤ y ∧ y < m) (hz : 0 ≤ z ∧ z < m)
    (hsq : x^2 ≡ 1 [ZMOD 3]) (hc : x+y+z ≡ C [ZMOD m])
    (hr : cubic x y z ≡ R [ZMOD 3*m]) :
    ∃ x' y' z' : ℤ, (0 ≤ x' ∧ x' < m*3) ∧ (0 ≤ y' ∧ y' < m*3) ∧ (0 ≤ z' ∧ z' < m*3) ∧
      (x'^2 ≡ 1 [ZMOD 3]) ∧ (x'+y'+z' ≡ C [ZMOD m*3]) ∧ (cubic x' y' z' ≡ R [ZMOD (3*m)*3]) := by
  obtain ⟨L,hL⟩ := Int.modEq_iff_add_fac.mp hc
  obtain ⟨Q,hQ⟩ := Int.modEq_iff_add_fac.mp hr
  let u := Q % 3
  let w := (L-u) % 3
  have hu : 0 ≤ u ∧ u < 3 := ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
  have hw : 0 ≤ w ∧ w < 3 := ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
  have hsum : u+0+w ≡ L [ZMOD 3] := by
    simpa [w] using (Int.ModEq.refl u).add (red_three (L-u))
  have h24 : 24*z^2*w ≡ 0 [ZMOD 3] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨-8*z^2*w, by ring⟩
  have hlinear : x^2*u + 5*y^2*0 + 24*z^2*w ≡ Q [ZMOD 3] := by
    have hx' : x^2*u ≡ u [ZMOD 3] := by simpa using hsq.mul_right u
    have h1 : x^2*u + 24*z^2*w ≡ u [ZMOD 3] := by simpa using hx'.add h24
    simpa using h1.trans (show u ≡ Q [ZMOD 3] from red_three Q)
  obtain ⟨ha,hb⟩ := lift_digits_three m x y z u 0 w C R L Q hm hL hQ hsum hlinear
  have hbound (d v : ℤ) (hd : 0 ≤ d ∧ d < m) (hv : 0 ≤ v ∧ v < 3) :
      0 ≤ d+m*v ∧ d+m*v < m*3 := by
    constructor
    · exact add_nonneg hd.1 (mul_nonneg hm0.le hv.1)
    · have hh : m*v ≤ m*2 := mul_le_mul_of_nonneg_left (by omega) hm0.le
      omega
  exact ⟨x+m*u,y+m*0,z+m*w,hbound x u hx hu,hbound y 0 hy (by decide),hbound z w hz hw,
    ((unchanged_three x m u hm).pow 2).trans hsq,ha,hb⟩

private theorem bounded_three (C R : ℤ)
    (seed : ∃ x y z : ℤ, (0 ≤ x ∧ x < 3) ∧ (0 ≤ y ∧ y < 3) ∧ (0 ≤ z ∧ z < 3) ∧
      (x^2 ≡ 1 [ZMOD 3]) ∧ (x+y+z ≡ C [ZMOD 3]) ∧ (cubic x y z ≡ R [ZMOD 9])) :
    ∀ b : ℕ, ∃ x y z : ℤ,
      (0 ≤ x ∧ x < 3^(b+1)) ∧ (0 ≤ y ∧ y < 3^(b+1)) ∧ (0 ≤ z ∧ z < 3^(b+1)) ∧
      (x^2 ≡ 1 [ZMOD 3]) ∧ (x+y+z ≡ C [ZMOD 3^(b+1)]) ∧
      (cubic x y z ≡ R [ZMOD 3^(b+2)]) := by
  intro b
  induction b with
  | zero => simpa using seed
  | succ b ih =>
    obtain ⟨x,y,z,hx,hy,hz,hsq,hc,hr⟩ := ih
    have h3 : (3 : ℤ) ∣ 3^(b+1) := dvd_pow_self 3 (by omega)
    have hpos : 0 < (3 : ℤ)^(b+1) := by positivity
    rw [pow_succ, mul_comm] at hr
    obtain ⟨x',y',z',hx',hy',hz',hsq',hc',hr'⟩ :=
      three_lift_step (3^(b+1)) x y z C R h3 hpos hx hy hz hsq hc hr
    refine ⟨x',y',z',?_,?_,?_,hsq',?_,?_⟩
    · simpa [pow_succ] using hx'
    · simpa [pow_succ] using hy'
    · simpa [pow_succ] using hz'
    · simpa [pow_succ] using hc'
    · rw [show (3 : ℤ)^(b.succ+2) = (3*3^(b+1))*3 by
        rw [show b.succ+2=b+1+1+1 by omega, pow_succ, pow_succ, mul_comm (3^(b+1)) 3]]
      exact hr'

private theorem bounded_finish_three (m x y z C R : ℤ) (hm : (3 : ℤ) ∣ m)
    (hm0 : 0 < m) (hC : 3*m ≤ C ∧ C < 2*(3*m))
    (hx : 0 ≤ x ∧ x < m) (hy : 0 ≤ y ∧ y < m) (hz : 0 ≤ z ∧ z < m)
    (hc : x+y+z ≡ C [ZMOD m]) (hr : cubic x y z ≡ R [ZMOD 3*m]) :
    ∃ x' y' z' : ℤ, (0 ≤ x' ∧ x' < 3*m) ∧ (0 ≤ y' ∧ y' < 3*m) ∧ (0 ≤ z' ∧ z' < 3*m) ∧
      x'+y'+z'=C ∧ (cubic x' y' z' ≡ R [ZMOD 3*m]) := by
  obtain ⟨L,hL⟩ := Int.modEq_iff_add_fac.mp hc
  have hL0 : 0 ≤ L := by
    by_contra h
    have hn : m*L ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hm0.le (by omega)
    omega
  have hL6 : L ≤ 6 := by
    by_contra h
    have h7 : m*7 ≤ m*L := mul_le_mul_of_nonneg_left (by omega) hm0.le
    omega
  let u := min L 2
  let v := min (L-u) 2
  let w := L-u-v
  have hu : 0 ≤ u ∧ u ≤ 2 := by dsimp [u]; omega
  have hv : 0 ≤ v ∧ v ≤ 2 := by dsimp [v,u]; omega
  have hw : 0 ≤ w ∧ w ≤ 2 := by dsimp [w,v,u]; omega
  have hd (d t : ℤ) (h : 0 ≤ d ∧ d < m) (ht : 0 ≤ t ∧ t ≤ 2) :
      0 ≤ d+m*t ∧ d+m*t < 3*m := by
    constructor
    · exact add_nonneg h.1 (mul_nonneg hm0.le ht.1)
    · have h2 : m*t ≤ m*2 := mul_le_mul_of_nonneg_left ht.2 hm0.le
      omega
  have hsum : (x+m*u)+(y+m*v)+(z+m*w)=C := by
    dsimp [w]
    linear_combination -hL
  have hTaylor := (expand_mod_three m x y z u v w hm).of_dvd (dvd_mul_right (3*m) 3)
  have hmultip : cubic x y z + (3*m)*(x^2*u + 5*y^2*v + 24*z^2*w) ≡ cubic x y z [ZMOD 3*m] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨-(x^2*u + 5*y^2*v + 24*z^2*w), by ring⟩
  exact ⟨x+m*u,y+m*v,z+m*w,hd x u hx hu,hd y v hy hv,hd z w hz hw,hsum,hTaylor.trans (hmultip.trans hr)⟩

/-- All residues at powers of three beyond the finite range. -/
theorem powers_three (a r : ℕ) (ha : 6 ≤ a) (hr : r < 3^a) :
    ∃ x y z : ℕ, x < 3^a ∧ y < 3^a ∧ z < 3^a ∧ (∃ s : ℕ, x+y+z=s^3) ∧
      (x^3+5*y^3+24*z^3)%3^a=r := by
  obtain ⟨t,htlo,hthi⟩ := three_cubes a ha
  obtain ⟨k,x,y,z,hx,hS,hR⟩ := base_three ⟨t%3, Nat.mod_lt _ (by decide)⟩ ⟨r%9, Nat.mod_lt _ (by decide)⟩
  let s := t+k.val
  have hS' : x.val+y.val+z.val ≡ s^3 [MOD 3] := by
    change (x.val+y.val+z.val)%3 = s^3%3
    rw [cube_mod_three, hS]
    dsimp [s]
    omega
  have hslo : 3^a ≤ s^3 := htlo.trans (Nat.pow_le_pow_left (by dsimp [s]; omega) _)
  have hshi : s^3 < 2*3^a := (Nat.pow_le_pow_left (by have := k.isLt; dsimp [s]; omega) _).trans_lt hthi
  have hx2 : x.val^2 ≡ 1 [MOD 3] := by
    have hb := x.isLt
    interval_cases h : x.val <;> simp_all [Nat.ModEq]
  let C : ℤ := (s^3 : ℕ)
  let R : ℤ := r
  have seed : ∃ x y z : ℤ, (0 ≤ x ∧ x < 3) ∧ (0 ≤ y ∧ y < 3) ∧ (0 ≤ z ∧ z < 3) ∧
      (x^2 ≡ 1 [ZMOD 3]) ∧ (x+y+z ≡ C [ZMOD 3]) ∧ (cubic x y z ≡ R [ZMOD 9]) := by
    refine ⟨x.val,y.val,z.val,⟨by positivity,by exact_mod_cast x.isLt⟩,
      ⟨by positivity,by exact_mod_cast y.isLt⟩,⟨by positivity,by exact_mod_cast z.isLt⟩,?_,?_,?_⟩
    · exact_mod_cast hx2
    · dsimp [C]; exact_mod_cast hS'
    · dsimp [R,cubic]
      exact_mod_cast (show x.val^3+5*y.val^3+24*z.val^3 ≡ r [MOD 9] from hR)
  let b := a-2
  have hb : b+1+1=a := by dsimp [b]; omega
  let m : ℤ := 3^(b+1)
  have hm : (3 : ℤ) ∣ m := dvd_pow_self 3 (by omega)
  have hmpos : 0 < m := by dsimp [m]; positivity
  have hm_eq : 3*m = ↑(3^a : ℕ) := by
    push_cast
    rw [← hb, pow_succ, mul_comm]
  have hC : 3*m ≤ C ∧ C < 2*(3*m) := by
    rw [hm_eq]
    dsimp only [C]
    exact ⟨by exact_mod_cast hslo, by exact_mod_cast hshi⟩
  obtain ⟨u,v,w,hu,hv,hw,_,hc,hres⟩ := bounded_three C R seed b
  have hrm : cubic u v w ≡ R [ZMOD 3*m] := by
    simpa [m, pow_succ', Nat.add_assoc] using hres
  obtain ⟨u',v',w',hu',hv',hw',hsum,hcubic⟩ := bounded_finish_three m u v w C R hm hmpos hC hu hv hw hc hrm
  have huN := Int.toNat_of_nonneg hu'.1
  have hvN := Int.toNat_of_nonneg hv'.1
  have hwN := Int.toNat_of_nonneg hw'.1
  refine ⟨u'.toNat,v'.toNat,w'.toNat,?_,?_,?_,⟨s,?_⟩,?_⟩
  · rw [hm_eq] at hu'
    have h' : (u'.toNat : ℤ) < (3^a : ℕ) := by simpa only [huN] using hu'.2
    exact_mod_cast h'
  · rw [hm_eq] at hv'
    have h' : (v'.toNat : ℤ) < (3^a : ℕ) := by simpa only [hvN] using hv'.2
    exact_mod_cast h'
  · rw [hm_eq] at hw'
    have h' : (w'.toNat : ℤ) < (3^a : ℕ) := by simpa only [hwN] using hw'.2
    exact_mod_cast h'
  · rw [← huN,← hvN,← hwN] at hsum
    dsimp only [C] at hsum
    exact_mod_cast hsum
  · rw [hm_eq,← huN,← hvN,← hwN] at hcubic
    dsimp [R,cubic] at hcubic
    have hh : u'.toNat^3+5*v'.toNat^3+24*w'.toNat^3 ≡ r [MOD 3^a] := by exact_mod_cast hcubic
    exact Eq.trans hh (Nat.mod_eq_of_lt hr)

end OMA.A273488

namespace OMA.A273488

private abbrev cubeSum (x y z : ℕ) : ℕ := x^3+5*y^3+24*z^3

private def distinctDerivatives {p : ℕ} (x y z : ZMod p) : Prop :=
  3*x^2 ≠ 15*y^2 ∧ 3*x^2 ≠ 72*z^2 ∧ 15*y^2 ≠ 72*z^2

private theorem natural_lift {p m x y z i j k C R : ℕ} {L Q : ℤ} (hm : p ∣ m)
    (hC : (C:ℤ) = x+y+z+(m:ℤ)*L)
    (hR : (R:ℤ) = cubic x y z+(m:ℤ)*Q)
    (hl : (i:ZMod p)+j+k = (L:ZMod p))
    (hq : 3*(x:ZMod p)^2*i+15*(y:ZMod p)^2*j+72*(z:ZMod p)^2*k = (Q:ZMod p)) :
    (x+m*i)+(y+m*j)+(z+m*k) ≡ C [MOD m*p] ∧
      cubeSum (x+m*i) (y+m*j) (z+m*k) ≡ R [MOD m*p] := by
  have hm' : (p:ℤ) ∣ (m:ℤ) := by exact_mod_cast hm
  have hl' : (i:ℤ)+j+k ≡ L [ZMOD (p:ℤ)] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ p).mp
    push_cast
    exact hl
  have hq' : 3*(x:ℤ)^2*i+15*(y:ℤ)^2*j+72*(z:ℤ)^2*k ≡ Q [ZMOD (p:ℤ)] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ p).mp
    push_cast
    exact hq
  obtain ⟨h1,h2⟩ := lift_digits p m x y z i j k C R L Q hm' hC hR hl' hq'
  refine ⟨by exact_mod_cast h1,?_⟩
  unfold cubic at h2
  exact_mod_cast h2

private theorem next_digit {p m x y z C R : ℕ} [Fact p.Prime] (hm : p ∣ m)
    (hx : x < m) (hy : y < m) (hz : z < m)
    (hc : x+y+z ≡ C [MOD m]) (hr : cubeSum x y z ≡ R [MOD m])
    (hd : distinctDerivatives (p:=p) x y z) :
    ∃ x' y' z' : ℕ, x' < m*p ∧ y' < m*p ∧ z' < m*p ∧
      (x'+y'+z' ≡ C [MOD m*p]) ∧ (cubeSum x' y' z' ≡ R [MOD m*p]) ∧
      distinctDerivatives (p:=p) x' y' z' := by
  have hc' : (x:ℤ)+y+z ≡ (C:ℤ) [ZMOD (m:ℤ)] := by exact_mod_cast hc
  have hr' : cubic x y z ≡ (R:ℤ) [ZMOD (m:ℤ)] := by
    unfold cubic
    exact_mod_cast hr
  obtain ⟨L,hC⟩ := Int.modEq_iff_add_fac.mp hc'
  obtain ⟨Q,hR⟩ := Int.modEq_iff_add_fac.mp hr'
  let l := p+(L:ZMod p).val
  have hl : l < 2*p := by dsimp [l]; have := ZMod.val_lt (L:ZMod p); omega
  obtain ⟨i,j,k,hi,hj,hk,hs,hw⟩ := OMA.CubicCarry.linear_digits (by dsimp [l]; omega) hl
    (3*(x:ZMod p)^2) (15*(y:ZMod p)^2) (72*(z:ZMod p)^2) (Q:ZMod p) hd.1 hd.2.1 hd.2.2
  have hdigit : (i:ZMod p)+j+k = (L:ZMod p) := by
    rw [← Nat.cast_add, ← Nat.cast_add, hs]
    simp [l]
  obtain ⟨hS,hW⟩ := natural_lift hm hC hR hdigit hw
  have hbd (a b : ℕ) (ha : a < m) (hb : b < p) : a+m*b < m*p := by
    nlinarith [Nat.mul_le_mul_left m (show b+1≤p by omega)]
  have hzero : (m:ZMod p) = 0 := (ZMod.natCast_eq_zero_iff m p).mpr hm
  have hder : distinctDerivatives (p:=p) (↑(x+m*i)) (↑(y+m*j)) (↑(z+m*k)) := by
    push_cast
    simpa [hzero] using hd
  exact ⟨x+m*i,y+m*j,z+m*k,hbd x i hx hi,hbd y j hy hj,hbd z k hz hk,hS,hW,hder⟩

private theorem bounded_modular {p C R : ℕ} [Fact p.Prime]
    (seed : ∃ x y z : ZMod p, x+y+z=C ∧ x^3+5*y^3+24*z^3=R ∧ distinctDerivatives x y z) :
    ∀ b : ℕ, ∃ x y z : ℕ, x<p^(b+1) ∧ y<p^(b+1) ∧ z<p^(b+1) ∧
      (x+y+z ≡ C [MOD p^(b+1)]) ∧ (cubeSum x y z ≡ R [MOD p^(b+1)]) ∧
      distinctDerivatives (p:=p) x y z := by
  intro b
  induction b with
  | zero =>
    obtain ⟨x,y,z,hx,hy,hder⟩ := seed
    simp only [Nat.zero_add,pow_one]
    refine ⟨x.val,y.val,z.val,ZMod.val_lt _,ZMod.val_lt _,ZMod.val_lt _,?_,?_,?_⟩
    · apply (ZMod.natCast_eq_natCast_iff _ _ p).mp
      push_cast
      simpa only [ZMod.natCast_zmod_val] using hx
    · apply (ZMod.natCast_eq_natCast_iff _ _ p).mp
      push_cast
      simpa only [ZMod.natCast_zmod_val] using hy
    · simpa only [ZMod.natCast_zmod_val] using hder
  | succ b ih =>
    obtain ⟨x,y,z,hx,hy,hz,hc,hr,hd⟩ := ih
    have hm : p ∣ p^(b+1) := dvd_pow_self p (by omega)
    rw [show b.succ+1=b+1+1 by omega, pow_succ]
    exact next_digit hm hx hy hz hc hr hd

/-- A nondegenerate solution modulo p lifts with the ordinary sum fixed. -/
theorem powers_of_seed {p b C R : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (hC : p^(b+2) ≤ C ∧ C < 2*p^(b+2))
    (seed : ∃ x y z : ZMod p, x+y+z=C ∧ x^3+5*y^3+24*z^3=R ∧ distinctDerivatives x y z) :
    ∃ x y z : ℕ, x<p^(b+2) ∧ y<p^(b+2) ∧ z<p^(b+2) ∧
      x+y+z=C ∧ cubeSum x y z ≡ R [MOD p^(b+2)] := by
  obtain ⟨x,y,z,hx,hy,hz,hc,hr,hd⟩ := bounded_modular seed b
  let m := p^(b+1)
  have hm : p ∣ m := dvd_pow_self p (by omega)
  have hmp : p^(b+2) = p*m := by dsimp [m]; rw [show b+2=b+1+1 by omega, pow_succ']
  have hr' : cubic x y z ≡ (R:ℤ) [ZMOD (m:ℤ)] := by
    unfold cubic
    exact_mod_cast hr
  obtain ⟨Q,hQ⟩ := Int.modEq_iff_add_fac.mp hr'
  rw [hmp] at hC ⊢
  have hc_hi : C < 2*p*m := by simpa only [Nat.mul_assoc] using hC.2
  obtain ⟨i,j,k,_,_,_,hi,hj,hk,hs,hw⟩ := OMA.CubicCarry.complete_lift hp hx hy hz hC.1 hc_hi hc
    (3*(x:ZMod p)^2) (15*(y:ZMod p)^2) (72*(z:ZMod p)^2) (Q:ZMod p) hd.1 hd.2.1 hd.2.2
  have hsum : (C:ℤ) = x+y+z+(m:ℤ)*((i:ℤ)+j+k) := by
    have hs' := congrArg (fun n : ℕ => (n:ℤ)) hs
    push_cast at hs'
    dsimp [m]
    linear_combination -hs'
  have hdigit : (i:ZMod p)+j+k = (↑((i:ℤ)+j+k):ZMod p) := by push_cast; rfl
  obtain ⟨_,hres⟩ := natural_lift hm hsum hQ hdigit hw
  exact ⟨x+m*i,y+m*j,z+m*k,hi,hj,hk,hs,by simpa [Nat.mul_comm m p] using hres⟩

end OMA.A273488

namespace OMA.A273488

private instance {p : ℕ} (x y z : ZMod p) : Decidable (distinctDerivatives x y z) := by
  unfold distinctDerivatives
  infer_instance

private theorem small_primes : ∀ p : Fin 37, p.val.Prime → p.val%3=1 →
    p.val=7 ∨ p.val=13 ∨ p.val=19 ∨ p.val=31 := by decide +kernel

private theorem norm7 : ∀ r : Fin 7, ∃ x y : Fin 7,
    let u : ZMod 7 := x.val
    let v : ZMod 7 := y.val
    let w := 1-u-v
    u^3+5*v^3+24*w^3=(r.val:ZMod 7) ∧ distinctDerivatives u v w := by
  decide +kernel

private theorem norm13 : ∀ r : Fin 13, ∃ x y : Fin 13,
    let u : ZMod 13 := x.val
    let v : ZMod 13 := y.val
    let w := 1-u-v
    u^3+5*v^3+24*w^3=(r.val:ZMod 13) ∧ distinctDerivatives u v w := by
  decide +kernel

private theorem norm19 : ∀ r : Fin 19, ∃ x y : Fin 19,
    let u : ZMod 19 := x.val
    let v : ZMod 19 := y.val
    let w := 1-u-v
    u^3+5*v^3+24*w^3=(r.val:ZMod 19) ∧ distinctDerivatives u v w := by
  decide +kernel

private theorem norm31 : ∀ r : Fin 31, ∃ x y : Fin 31,
    let u : ZMod 31 := x.val
    let v : ZMod 31 := y.val
    let w := 1-u-v
    u^3+5*v^3+24*w^3=(r.val:ZMod 31) ∧ distinctDerivatives u v w := by
  decide +kernel

private theorem normalized_seed {p : ℕ} [Fact p.Prime] (hp : p < 37) (hpmod : p%3=1) (r : ZMod p) :
    ∃ x y z : ZMod p, x+y+z=1 ∧ x^3+5*y^3+24*z^3=r ∧ distinctDerivatives x y z := by
  have hh := small_primes ⟨p,hp⟩ (Fact.out : p.Prime) hpmod
  change p=7 ∨ p=13 ∨ p=19 ∨ p=31 at hh
  rcases hh with rfl | rfl | rfl | rfl
  · obtain ⟨x,y,hF,hD⟩ := norm7 ⟨r.val,ZMod.val_lt r⟩
    exact ⟨x.val,y.val,1-(x.val:ZMod 7)-y.val,by ring,
      by simpa only [ZMod.natCast_zmod_val] using hF,hD⟩
  · obtain ⟨x,y,hF,hD⟩ := norm13 ⟨r.val,ZMod.val_lt r⟩
    exact ⟨x.val,y.val,1-(x.val:ZMod 13)-y.val,by ring,
      by simpa only [ZMod.natCast_zmod_val] using hF,hD⟩
  · obtain ⟨x,y,hF,hD⟩ := norm19 ⟨r.val,ZMod.val_lt r⟩
    exact ⟨x.val,y.val,1-(x.val:ZMod 19)-y.val,by ring,
      by simpa only [ZMod.natCast_zmod_val] using hF,hD⟩
  · obtain ⟨x,y,hF,hD⟩ := norm31 ⟨r.val,ZMod.val_lt r⟩
    exact ⟨x.val,y.val,1-(x.val:ZMod 31)-y.val,by ring,
      by simpa only [ZMod.natCast_zmod_val] using hF,hD⟩

private theorem scale_seed {p : ℕ} [Fact p.Prime] (S R : ZMod p) (hS : S ≠ 0)
    (seed : ∃ x y z : ZMod p, x+y+z=1 ∧ x^3+5*y^3+24*z^3=R/S^3 ∧ distinctDerivatives x y z) :
    ∃ x y z : ZMod p, x+y+z=S ∧ x^3+5*y^3+24*z^3=R ∧ distinctDerivatives x y z := by
  obtain ⟨x,y,z,hs,hr,hd⟩ := seed
  have hR : R/S^3*S^3 = R := div_mul_cancel₀ _ (pow_ne_zero 3 hS)
  refine ⟨S*x,S*y,S*z,?_,?_,?_⟩
  · linear_combination S*hs
  · linear_combination S^3*hr+hR
  · unfold distinctDerivatives at hd ⊢
    obtain ⟨h1,h2,h3⟩ := hd
    refine ⟨?_,?_,?_⟩
    all_goals
      intro h
      first
      | exact h1 (mul_left_cancel₀ (pow_ne_zero 2 hS) (by linear_combination h))
      | exact h2 (mul_left_cancel₀ (pow_ne_zero 2 hS) (by linear_combination h))
      | exact h3 (mul_left_cancel₀ (pow_ne_zero 2 hS) (by linear_combination h))

end OMA.A273488

namespace OMA.A273488.Finite

private def Hit (n r : ℕ) : Prop :=
  ∃ x y z : ℕ, x < n ∧ y < n ∧ z < n ∧
    (∃ t : ℕ, x+y+z=t^3) ∧ (x^3+5*y^3+24*z^3)%n=r

/-- A packed sample stores its cube root, x and y. -/
private def datum (c : ℕ) : ℕ × ℕ :=
  let t := c % 16
  let x := c / 16 % 512
  let y := c / 8192
  let z := t^3-(x+y)
  let lo := if x+y ≤ t^3 then max x (max y z) else 512
  (lo, x^3+5*y^3+24*z^3)

private theorem datum_hit {c n : ℕ} (hn : n ≤ 512) (h : (datum c).1 < n) :
    Hit n ((datum c).2 % n) := by
  let t := c % 16
  let x := c / 16 % 512
  let y := c / 8192
  let z := t^3-(x+y)
  change (if x+y ≤ t^3 then max x (max y z) else 512) < n at h
  by_cases hsum : x+y ≤ t^3
  · rw [if_pos hsum] at h
    have hb := max_lt_iff.mp h
    have hc := max_lt_iff.mp hb.2
    exact ⟨x,y,z,hb.1,hc.1,hc.2,⟨t,Nat.add_sub_of_le hsum⟩,rfl⟩
  · simp [hsum] at h
    omega

private def support (n : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | d :: ds => (if d.1 < n then 1 <<< (d.2 % n) else 0) ||| support n ds

private theorem support_sound {n r : ℕ} (ds : List (ℕ × ℕ))
    (h : (support n ds).testBit r = true) : ∃ d ∈ ds, d.1 < n ∧ d.2 % n = r := by
  induction ds with
  | nil => simp [support] at h
  | cons d ds ih =>
    simp only [support, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with new | old
    · by_cases hsize : d.1 < n
      · refine ⟨d,List.mem_cons_self, hsize, ?_⟩
        simpa [hsize,Nat.shiftLeft_eq,Nat.testBit_two_pow] using new
      · simp [hsize] at new
    · obtain ⟨e,he,hs,hr⟩ := ih old
      exact ⟨e,List.mem_cons_of_mem _ he,hs,hr⟩


private def group0 : List ℕ := [0,17,8193,50,40978,16386,24642,106579,8210,90147,90179,73987,106563,227,123059,41107,32770,131476,24867,238004,164148,139508,131,49363,90436,41043,57539,205012,82179,196916,73747,16467,262548,115300,245876,49235,8194,164116,57491,106772,57362,139620,180292,221364,344116,319748,32867,205076]

private def group1 : List ℕ := [172436,8563,237764,188708,254436,98323,57395,434180,156004,164308,475156,114980,107140,155812,172564,90708,24612,41267,278836,287092,131412,122900,311604,147491,16708,163956,73876,418485,57748,73923,147732,319860,557061,32915,335892,663893,270404,450692,16739,179,401620,41300,254036,401604,114740,352484,483381,385092]

private def group2 : List ℕ := [484,270804,303172,385141,147508,156244,403,761941,32916,58164,237620,115012,163892,409780,98644,90196,401557,254468,49411,155651,33476,229460,254100,404,49267,565285,90740,8404,41010,614837,147924,311652,229620,57908,499749,32789,270708,303316,57445,18,303173,90468,278980,49284,74276,466965,155731,287044]

private def group3 : List ℕ := [41235,57412,131075,16403,90292,131123,57524,106644,65908,401445,647189,24771,262420,188517,25460,270724,156068,352468,1024005,417972,164340,172036,139604,98820,139748,172276,762085,740,237637,114,385204,211,66196,303253,24820,41077,24803,180277,163972,238037,213092,466948,385029,74005,106852,278740,442452,24787]

private def group4 : List ℕ := [704709,932,90228,58869,90307,8307,180436,663589,680005,794645,90756,229764,16948,123572,8532,114932,598485,66356,295348,557077,81972,131076,8611,131140,155860,131155,499733,679957,16980,8258,16388,33011,596,24740,74484,802965,582069,8308,254132,115348,712757,246196,304277,352324,860197,41604,245844,311397]

private def group5 : List ℕ := [860245,278868,122979,811221,630933,106533,344260,360644,16755,335908,65780,860181,254404,57460,205332,647605,270580,74052,196692,155876,188437,82132,286900,287076,57812,189044,180275,106932,426100,532501,188467,426132,442420,16723,188980,65605,114756,393236,49220,107028,33044,82164,106773,33588,57365,107204,320117,57540]

private def group6 : List ℕ := [106964,115156,172516,507941,254052,436,82420,106708,131844,41668,336212,581653,868373,16916,262308,385077,303284,565397,24899,360500,74452,229908,303268,565333,82051,65540,385125,24835,344308,663573,204819,98435,123141,188565,286932,712741,115252,335877,98468,270548,409828,57347,344340,73797,172692,450660,8467,90500]

private def group7 : List ℕ := [172131,491557,1,32851,532565,860309,262324,287028,524357,532549,73749,8260,32885,197044,229668,24884,98,98596,65715,238052,660,9044,41524,286980,802869,155700,213396,270341,139283,827413,139379,164244,254228,327732,41476,24676,188516,221204,8515,49940,328036,352452,139652,467029,82100,245892,204821,155747]

private def group8 : List ℕ := [246244,876677,9076,148052,352308,41012,90580,278772,327797,237908,270820,368725,98868,155764,221652,843909,16437,172099,16564,16787,24851,40980,32996,41780,663621,65538,139299,368692,467060,548997,680053,98676,213508,532,25412,90548,204803,393428,778261,17076,24739,122996,385188,417877,8355,8403,205300,450581]

private def group9 : List ℕ := [33300,811125,82019,123444,32883,98403,115092,245940,25316,40981,73827,17156,24660,41140,123140,156276,286852,114867,352501,24629,131220,155763,254212,221188,532725,131300,254068,368805,24677,122995,188660,229700,278708,8196,188436,262228,426004,614453,139413,147539,229572,352293,131093,24980,139301,188692,294932,41044]

private def group10 : List ℕ := [90243,172051,917573,98516,98581,172244,237653,483396,114852,237604,303108,614437,355,8276,180228,254020,925717,8325,25396,205013,753701,139860,368772,745589,8435,8452,82628,139892,630837,65843,344212,393348,409636,589941,98308,155683,344276,275,33123,155956,286884,360740,17140,73955,229588,262165,270356,295028]

private def group11 : List ℕ := [32948,925781,82228,90181,336004,336244,352356,376932,516165,115172,450612,974885,98547,172117,172372,180307,36,16532,65556,90452,156116,204835,360468,90165,98372,237780,270660,385076,483493,98389,98804,106723,417988,147,24756,57972,82564,106500,139315,254452,581637,778389,692,319541,82131,221556,254484,688149]

private def group12 : List ℕ := [24675,74260,82036,98580,598261,852037,139268,172532,197204,205156,516133,581749,33204,57924,156084,188661,237956,352564,483701,114803,270436,270756,335924,647333,950341,139412,156196,204948,294916,630789,942197,41348,172308,180243,221237,303156,745781,8387,98484,155685,221187,303252,442516,8852,74548,164276,245796,409812]

private def group13 : List ℕ := [532773,16660,41652,57380,98900,164260,303412,335972,458805,729301,35,65651,74212,253956,516533,130,41299,188804,229684,680405,106548,131203,147636,335925,8469,8531,24883,57555,106547,115060,115220,245829,270788,278533,82003,148148,319605,319876,385140,483412,16389,155972,336068,8211,8244,65716,90420,213428]

private def group14 : List ℕ := [278964,376853,483397,925813,51,419,41060,49492,106675,122931,156212,254292,278788,434356,467028,729237,25332,33492,172213,360628,434325,24708,24915,41139,41876,57988,139332,287012,573461,811253,16500,32818,41109,49189,73829,90148,147475,614517,950277,32819,106724,196820,319700,401508,434213,3,8275,24964]

private def group15 : List ℕ := [33076,123396,155669,172196,197156,286868,327860,434341,73811,74388,82500,114884,163957,164292,188468,336100,958549,41187,73764,164084,172388,188852,368788,524292,74324,106595,205044,221444,221620,385220,426421,434181,663637,827445,24852,106756,106884,123027,147908,270357,335893,417908,49331,49347,57397,73765,98467,123011]

private def group16 : List ℕ := [221604,254276,270420,311572,33284,57477,123124,164180,213141,221732,278532,385045,385300,819269,16404,57572,57796,172116,188948,213492,352373,409732,475188,356,8356,25140,41796,82163,205140,213236,221301,393269,467157,339,8708,57492,74612,90195,98452,114741,114805,221412,311668,336116,745685,794709,893077,33236]

private def group17 : List ℕ := [57364,98339,123316,131636,147988,163860,196627,237700,246260,360724,385205,8259,24836,82644,164020,172628,196693,238132,401428,417876,458772,631445,8291,24931,32802,41219,49155,49204,57780,221316,229796,286964,295332,377076,417828,581877,794837,98499,131508,131828,172180,204820,319508,450580,466964,827605,851989,1028]

private def group18 : List ℕ := [66212,122948,155940,188452,188900,213172,246100,278581,352436,516116,16468,42325,49476,98387,98483,106531,107220,147892,188500,262452,303109,352341,434276,606261,762005,802885,884773,901141,24963,41172,49444,57940,58036,66068,106532,196980,237652,245797,303380,368884,778485,778677,991301,16772,24947,49764,57604,65699]

private def group19 : List ℕ := [66420,90404,115316,139541,163923,164004,164420,213237,229556,671765,729093,16434,40964,49251,49427,49556,57461,57508,57587,98532,155765,180227,204964,221636,303444,901221,8548,24626,82035,90339,98628,106499,123252,139347,147796,213253,221189,254196,270612,393412,467093,811093,811349,16435,17044,40994,41556,82004]

private def group20 : List ℕ := [90134,123380,131251,155732,163893,164164,172083,205092,262181,311716,376901,385028,385333,458788,516405,729173,876549,876565,16452,16563,33108,40995,41171,49236,49700,74036,147587,147860,164068,205060,205428,254021,876581,8227,8274,8499,8547,24643,33059,41059,49237,65668,65972,73971,74019,90532,155780,180372]

private def group21 : List ℕ := [213189,221221,434228,467012,507925,720981,761893,66,8371,24755,32884,33316,49459,49588,74500,82020,90227,98356,106659,139988,147571,213332,254388,295188,311380,311396,2,8213,8323,8580,16466,16596,24948,25060,25124,73779,73859,106611,155844,213013,262356,286772,287108,360484,377060,385284,548981,82]

private def group22 : List ℕ := [163,452,8564,8628,24580,41908,73813,73924,90132,90229,106836,139285,188421,188676,213348,221572,270452,303460,311476,319509,458773,483413,8242,24628,25076,32837,32852,33107,33460,49540,57588,66260,74244,82084,106645,123300,147459,147524,172660,196643,237588,237940,254180,254324,278932,286773,303508,401444]

private def group23 : List ℕ := [417797,426036,548917,598293,843813,893141,24611,24659,24707,41045,49652,65541,66004,74356,74436,90596,90932,114691,131380,163861,172053,188548,196996,221524,221764,229493,237621,270484,278596,286820,295252,368900,434261,491540,491541,778357,8292,8820,16420,24693,25380,41748,49364,49684,57363,57828,65604,65700]

private def group24 : List ℕ := [90213,98324,106627,114755,115124,139540,139588,163988,164196,188451,189028,197108,213188,229780,254084,286788,303124,311428,311492,401524,508005,516469,893109,917589,8261,8339,8468,24613,57493,57651,57892,66036,73891,73988,90133,90484,90836,106980,114725,114916,122963,188644,188788,213140,213380,237844,254437,278900]

private def group25 : List ℕ := [294949,295156,319492,335988,336020,401492,761877,827541,34,196,243,8724,16499,16771,25013,32931,33075,57619,65732,82067,107108,131092,131156,139428,139716,155715,180900,188740,189076,196740,205124,213604,221236,254356,286901,286916,336196,368948,377028,385236,401652,418004,590005,606229,655461,737317,19,20]

private def group26 : List ℕ := [148,8437,9172,24596,24610,24996,41028,41428,41620,42261,49188,49348,49443,49620,57635,58228,65653,73939,74116,82756,90275,90323,90788,98916,106517,114804,139363,139364,139636,139764,147828,172484,204836,213284,229589,237812,270468,295012,303125,319525,352340,368868,450613,475365,483380,524309,892949,933941]

private def group27 : List ℕ := [67,83,8212,8419,8932,16627,25044,33364,49172,49380,57571,65587,73748,73828,73877,106565,106692,106948,106996,107092,131588,139477,156213,180564,180772,196964,213011,221684,237589,237605,245956,254004,262677,286789,286805,294980,303540,311317,311348,311412,311524,327685,352500,368821,393332,426005,434212,483637]

private def group28 : List ℕ := [532533,557125,696405,950373,212,420,8405,8660,16387,16450,16483,16501,16644,16740,25268,32834,41252,41364,41508,57427,57860,90324,90372,90772,98548,98996,107316,114868,123188,123348,147476,147604,147876,148116,155749,155828,156148,163843,180660,180740,221220,221540,229428,229940,237573,253972,254148,270772]

private def group29 : List ℕ := [294964,295092,311365,319716,336148,360676,434581,532629,549109,565653,598069,630901,696341,696357,778293,802853,974869,974917,308,468,916,8197,8436,8772,9108,16611,16691,16868,32980,33332,33428,33556,40996,41315,49828,49972,57603,57667,58004,65636,65684,65956,73796,73843,74132,82708,90117,90163]

private def group30 : List ℕ := [90212,90308,90852,107156,114723,123108,123492,131171,139286,139700,147685,148036,155779,156260,164052,172037,180340,180692,188469,188596,196628,196644,196756,197076,204949,213460,221588,229492,229748,245924,246164,262292,270676,286725,295284,311460,319844,385252,393380,417861,491588,516229,827429,876645,909349,84,180,8195]

private def group31 : List ℕ := [8290,8324,8341,8596,8788,16419,16628,16659,16804,24723,25028,25156,25236,32771,32786,32804,33012,33043,33092,33572,41091,41283,41284,41636,49170,49379,49395,49508,49572,57476,57636,57844,58132,65557,65571,65747,65860,73780,73844,73845,73875,82068,82292,82404,90211,90340,90371,90612]

private def group32 : List ℕ := [98564,98980,99012,106515,106677,114739,122917,123268,131124,139269,139284,139331,139348,139476,139796,155684,155699,155701,156020,164500,172324,172356,180291,180341,180452,180484,188435,196724,205380,212996,229636,229956,237796,246004,262213,278820,287124,294996,295268,311556,319524,327716,327748,336084,352548,376980,385060,385156]

private def group33 : List ℕ := [385172,393316,409764,417844,450628,450644,458836,467477,475140,475204,565301,589909,622597,663765,713013,729125,753717,276,291,371,500,948,8228,8483,8484,9109,16405,16548,16692,16724,17012,17092,17124,17172,24644,24804,24819,25012,25092,25524,25556,32821,32995,33268,33716,40963,40965,41108]

private def group34 : List ℕ := [41301,41492,41684,41764,41812,49154,49396,49892,57379,57444,57507,57716,57876,57956,58100,58116,65811,65892,66132,66276,74069,74372,74564,74580,81940,82099,82356,82452,82548,90291,90356,98660,98836,99060,106516,106676,106691,106916,114899,114900,115492,122916,123043,123044,123060,123076,123204,131107]

private def group35 : List ℕ := [131108,131188,131364,131764,139381,139427,139460,139924,147716,147812,148100,155653,155988,156180,172068,172100,172115,172148,172212,172340,172420,172596,180324,180756,188916,196708,196805,213077,221428,221445,229876,237716,246148,254069,262372,262404,262500,270836,287188,295108,295204,311332,311540,319652,319796,327988,360660,360692]

private def group36 : List ℕ := [368836,376949,401413,401556,409684,417829,417940,425989,434292,434308,434340,450676,450708,565557,573445,581685,598357,606325,671941,696373,737285,737381,745525,745541,762325,811013,811061,835605,860261,950293,999429,37,115,228,260,372,388,435,516,676,852,8277,8372,8388,8420,8451,8579,8595]

private def group37 : List ℕ := [8692,8916,9188,9204,16707,16788,16820,16884,24579,24595,24627,24658,24691,24692,24772,24788,24900,24916,24932,25428,32835,32900,32947,33091,33396,33604,41123,41188,41204,41828,49156,49171,49186,49221,49460,49475,49491,49812,50068,57348,57475,57556,57732,65603,65619,65683,65763,65764]

private def group38 : List ℕ := [65827,65844,65924,66100,73733,73763,73892,73940,74003,74004,74068,74084,74164,74196,74420,81971,81988,82052,82308,82324,82516,90115,90164,90244,90260,90355,90516,90676,90692,90804,90820,90964,98341,98371,98404,98405,98419,98421,98436,98515,98708,98740,98772,98852,98948,99028,106581,106596]

private def group39 : List ℕ := [106660,106707,106740,106837,106868,106900,107124,107172,107284,114707,114708,114709,114724,114771,114788,114996,115332,122883,122899,122932,122997,123012,123028,123284,123604,131460,131572,131780,139267,139380,139556,139572,139684,139732,147460,147461,147509,147844,148020,155748,156100,163891,164100,164132,172052,172067,172084,172500]

private def group40 : List ℕ := [180244,180596,180724,180788,180804,180836,188420,188533,188628,196612,196788,196836,196852,197172,204884,204900,204932,205108,205204,205205,205284,205348,205396,212997,213044,213268,213412,221252,221284,221300,221460,221508,221716,229397,229445,229844,238036,245972,245988,246020,246036,246052,246084,254260,262260,262340,262388,262484]

private def group41 : List ℕ := [262628,270596,270644,287156,287172,294948,294965,295236,295300,303188,311508,311636,311700,327701,327717,327796,335956,336085,344164,352757,360452,360453,360469,360516,360517,360756,368644,368660,368661,368693,368789,376884,376948,385429,393220,393268,393284,393333,401429,409637,409716,417924,426020,426068,434196,434197,434245,434869]

private def group42 : List ℕ := [442484,458820,458868,483332,483348,499717,507908,507924,516117,540693,581654,598085,630805,647349,663797,671749,688293,704661,721093,794629,802837,811045,827397,843877,843957,901157,917541,925797,925845,933957,942133,958485]

private def raw : List ℕ := [group0,group1,group2,group3,group4,group5,group6,group7,group8,group9,group10,group11,group12,group13,group14,group15,group16,group17,group18,group19,group20,group21,group22,group23,group24,group25,group26,group27,group28,group29,group30,group31,group32,group33,group34,group35,group36,group37,group38,group39,group40,group41,group42].flatten

private def records := raw.map datum

private def Band (lo : ℕ) : Prop := ∀ j : Fin 16, support (lo + j.val) records = 2^(lo+j.val)-1

private instance (lo : ℕ) : Decidable (Band lo) := inferInstanceAs (Decidable (∀ _j : Fin 16, _))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block0 : Band 0 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block1 : Band 16 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block2 : Band 32 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block3 : Band 48 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block4 : Band 64 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block5 : Band 80 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block6 : Band 96 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block7 : Band 112 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block8 : Band 128 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block9 : Band 144 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block10 : Band 160 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block11 : Band 176 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block12 : Band 192 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block13 : Band 208 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block14 : Band 224 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block15 : Band 240 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block16 : Band 256 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block17 : Band 272 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block18 : Band 288 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block19 : Band 304 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block20 : Band 320 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block21 : Band 336 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block22 : Band 352 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block23 : Band 368 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block24 : Band 384 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block25 : Band 400 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block26 : Band 416 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block27 : Band 432 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block28 : Band 448 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block29 : Band 464 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block30 : Band 480 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block31 : Band 496 := by decide +kernel

private theorem by_block (i : Fin 32) : Band (16*i.val) := by
  fin_cases i

  · exact block0

  · exact block1

  · exact block2

  · exact block3

  · exact block4

  · exact block5

  · exact block6

  · exact block7

  · exact block8

  · exact block9

  · exact block10

  · exact block11

  · exact block12

  · exact block13

  · exact block14

  · exact block15

  · exact block16

  · exact block17

  · exact block18

  · exact block19

  · exact block20

  · exact block21

  · exact block22

  · exact block23

  · exact block24

  · exact block25

  · exact block26

  · exact block27

  · exact block28

  · exact block29

  · exact block30

  · exact block31

/-- Every residue is attained for every positive modulus below 512. -/
theorem finite_all {n r : ℕ} (hn : n < 512) (hr : r < n) :
    ∃ x y z : ℕ, x < n ∧ y < n ∧ z < n ∧
      (∃ t : ℕ, x+y+z=t^3) ∧ (x^3+5*y^3+24*z^3)%n=r := by
  let i : Fin 32 := ⟨n/16, by omega⟩
  let j : Fin 16 := ⟨n%16, Nat.mod_lt _ (by decide)⟩
  have cover := by_block i j
  have key : 16*i.val+j.val=n := by dsimp [i,j]; omega
  rw [key] at cover
  have hh : (support n records).testBit r = true := by
    rw [cover,Nat.testBit_two_pow_sub_one]; simp [hr]
  obtain ⟨d,hd,hs,he⟩ := support_sound records hh
  obtain ⟨c,_,hc⟩ := List.mem_map.mp hd
  subst d
  rw [← he]
  exact datum_hit (by omega) hs

end OMA.A273488.Finite

namespace OMA.A273488

private theorem two_cubes (n : ℕ) (hn : 512 ≤ n) :
    ∃ t : ℕ, n ≤ t^3 ∧ (t+1)^3 < 2*n := by
  by_cases h512 : n=512
  · subst n
    exact ⟨8,by decide,by decide⟩
  have hex : ∃ t : ℕ, n ≤ t^3 := ⟨n,le_self_pow₀ (by omega) (by decide)⟩
  let t := Nat.find hex
  have ht : n ≤ t^3 := Nat.find_spec hex
  have ht9 : 9 ≤ t := by
    by_contra hh
    have hp : t^3 ≤ (8:ℕ)^3 := Nat.pow_le_pow_left (by omega) _
    omega
  have ht' : (t-1)^3 < n := Nat.lt_of_not_ge (Nat.find_min hex (by omega : t-1<t))
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le ht9
  refine ⟨t,ht,?_⟩
  rw [hk] at ht' ⊢
  rw [show 9+k-1=8+k by omega] at ht'
  have hpoly : (9+k+1)^3 ≤ 2*(8+k)^3 := by
    nlinarith [Nat.zero_le (k^2),Nat.zero_le (k^3)]
  omega

private theorem nonzero_cube {p n : ℕ} [Fact p.Prime] (hn : 512 ≤ n) :
    ∃ t : ℕ, n ≤ t^3 ∧ t^3 < 2*n ∧ ((t^3 : ℕ):ZMod p) ≠ 0 := by
  obtain ⟨t,ht,ht'⟩ := two_cubes n hn
  have hmono : t^3 ≤ (t+1)^3 := Nat.pow_le_pow_left (by omega) _
  by_cases h : (t:ZMod p)=0
  · refine ⟨t+1,ht.trans hmono,ht',?_⟩
    push_cast
    rw [h,zero_add,one_pow]
    exact one_ne_zero
  · refine ⟨t,ht,hmono.trans_lt ht',?_⟩
    push_cast
    exact pow_ne_zero _ h

end OMA.A273488

namespace OMA.R_oeis_a273488_R1_H1_R1

open OMA.A273488

/-- For a prime modulus, representatives must satisfy the cube sum over the integers. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 512 ≤ p → p%3=1 → ∀ r : ℕ, r<p →
  ∃ x y z : ℕ, x<p ∧ y<p ∧ z<p ∧ (∃ t : ℕ, x+y+z=t^3) ∧
    (x^3+5*y^3+24*z^3)%p=r

/-- A finite-field point with three pairwise distinct derivatives suffices for higher powers. -/
def H2 : Prop := ∀ (p : ℕ) [Fact p.Prime], 37 ≤ p → p%3=1 → ∀ S R : ZMod p, S≠0 →
  ∃ x y z : ZMod p, x+y+z=S ∧ x^3+5*y^3+24*z^3=R ∧
    3*x^2≠15*y^2 ∧ 3*x^2≠72*z^2 ∧ 15*y^2≠72*z^2

theorem main : H1 → H2 → OMA.R_oeis_a273488_R1.H1 := by
  intro prime_case field_case p a hp ha hclass r hr
  by_cases hshort : p^a < 512
  · exact OMA.A273488.Finite.finite_all hshort hr
  by_cases h3 : p=3
  · subst p
    have ha6 : 6≤a := by
      by_contra hh
      have hpow : (3:ℕ)^a ≤ 3^5 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    exact powers_three a r ha6 hr
  have hmod2 : p%3≠2 := by
    rcases hclass with h | h
    · exact h
    · exact False.elim (hshort h)
  have hmod0 : p%3≠0 := by
    intro h0
    have hdiv : 3∣p := Nat.dvd_of_mod_eq_zero h0
    rcases (Nat.dvd_prime hp).mp hdiv with h | h <;> omega
  have hmod : p%3=1 := by omega
  have hge : 3≤p := by have := hp.two_le; omega
  by_cases ha1 : a=1
  · subst a
    simp only [pow_one] at hshort hr ⊢
    exact prime_case p hp (by omega) hmod r hr
  let b := a-2
  have hb : a=b+2 := by dsimp [b]; omega
  rw [hb] at hshort hr ⊢
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨t,ht,ht',ht0⟩ := nonzero_cube (p:=p) (n:=p^(b+2)) (by omega)
  have seed : ∃ x y z : ZMod p, x+y+z=↑(t^3 : ℕ) ∧ x^3+5*y^3+24*z^3=↑r ∧
      distinctDerivatives x y z := by
    by_cases hp37 : p < 37
    · exact scale_seed _ _ ht0 (normalized_seed hp37 hmod _)
    · exact field_case p (by omega) hmod _ _ ht0
  obtain ⟨x,y,z,hx,hy,hz,hs,hm⟩ := powers_of_seed hge ⟨ht,ht'⟩ seed
  exact ⟨x,y,z,hx,hy,hz,⟨t,hs⟩,Eq.trans hm (Nat.mod_eq_of_lt hr)⟩

end OMA.R_oeis_a273488_R1_H1_R1

