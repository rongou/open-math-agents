import OMAReductions.R_oeis_a263979_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
import Mathlib
/- GaussianFixedBall -/
section


namespace A263979Fixed

def S : ℤ := 2^220

structure Ball where
  x : ℤ
  y : ℤ
  r : ℤ
  deriving DecidableEq, Repr

def center (a : Ball) : ℂ := ⟨(a.x:ℝ),(a.y:ℝ)⟩

def L1 (z : ℂ) : ℝ := |z.re|+|z.im|

def Valid (a : Ball) (z : ℂ) : Prop := L1 ((S:ℂ)*z-center a) ≤ (a.r:ℝ)

def ceilDiv (a d : ℤ) : ℤ := -((-a)/d)

def add (a b : Ball) : Ball := ⟨a.x+b.x,a.y+b.y,a.r+b.r⟩
def neg (a : Ball) : Ball := ⟨-a.x,-a.y,a.r⟩
def scale (a : Ball) (n : ℤ) : Ball := ⟨a.x*n,a.y*n,a.r*|n|⟩
def divide (a : Ball) (n : ℤ) : Ball := ⟨a.x/n,a.y/n,ceilDiv a.r n+2⟩
def mul (a b : Ball) : Ball :=
  let e := (|a.x|+|a.y|)*b.r+(|b.x|+|b.y|)*a.r+a.r*b.r
  ⟨(a.x*b.x-a.y*b.y)/S,(a.x*b.y+a.y*b.x)/S,ceilDiv e S+2⟩

theorem S_pos : 0<S := by decide
theorem L1_nonneg (z : ℂ) : 0≤L1 z := add_nonneg (abs_nonneg _) (abs_nonneg _)
theorem L1_add (z w : ℂ) : L1 (z+w) ≤ L1 z + L1 w := by
  simp only [L1,Complex.add_re,Complex.add_im]
  linarith only [abs_add_le z.re w.re,abs_add_le z.im w.im]
@[simp] theorem L1_neg (z : ℂ) : L1 (-z)=L1 z := by simp [L1]
@[simp] theorem L1_zero : L1 0 = 0 := by simp [L1]
theorem L1_real_mul (t : ℝ) (z : ℂ) : L1 ((t:ℂ)*z) = |t| * L1 z := by
  simp [L1,Complex.mul_re,Complex.mul_im,abs_mul,mul_add]
theorem L1_mul (z w : ℂ) : L1 (z*w) ≤ L1 z*L1 w := by
  simp only [L1,Complex.mul_re,Complex.mul_im]
  have h₀ : |z.re*w.re-z.im*w.im| ≤ |z.re*w.re|+|z.im*w.im| := by
    simpa [sub_eq_add_neg] using abs_add_le (z.re*w.re) (-(z.im*w.im))
  have h := add_le_add h₀
    (abs_add_le (z.re*w.im) (z.im*w.re))
  simp only [abs_mul] at h
  nlinarith only [h]
theorem L1_center (a : Ball) : L1 (center a) = ((|a.x|+|a.y|:ℤ):ℝ) := by
  simp [L1,center]

theorem add_valid {a b : Ball} {z w : ℂ} (ha : Valid a z) (hb : Valid b w) :
    Valid (add a b) (z+w) := by
  have he : center (add a b) = center a + center b := by apply Complex.ext <;> simp [add,center]
  unfold Valid
  rw [he,show (S:ℂ)*(z+w)-(center a+center b) =
    ((S:ℂ)*z-center a)+((S:ℂ)*w-center b) by ring]
  simpa [add] using (L1_add _ _).trans (add_le_add ha hb)

theorem neg_valid {a : Ball} {z : ℂ} (ha : Valid a z) : Valid (neg a) (-z) := by
  have he : center (neg a) = -center a := by apply Complex.ext <;> simp [neg,center]
  unfold Valid
  rw [he,show (S:ℂ)*(-z)-(-center a) = -((S:ℂ)*z-center a) by ring,L1_neg]
  exact ha

theorem scale_valid {a : Ball} {z : ℂ} (ha : Valid a z) (n : ℤ) :
    Valid (scale a n) ((n:ℂ)*z) := by
  have he : center (scale a n) = ((n:ℝ):ℂ)*center a := by
    apply Complex.ext <;> simp [scale,center,Complex.mul_re,Complex.mul_im,mul_comm]
  unfold Valid
  rw [he,show (S:ℂ)*((n:ℂ)*z)-((n:ℝ):ℂ)*center a =
      ((n:ℝ):ℂ)*((S:ℂ)*z-center a) by push_cast; ring,L1_real_mul]
  simpa [scale,mul_comm] using mul_le_mul_of_nonneg_left ha (abs_nonneg (n:ℝ))

private theorem floor_bounds (a d : ℤ) (hd : 0<d) :
    0 ≤ (a:ℝ)/d-((a/d:ℤ):ℝ) ∧ (a:ℝ)/d-((a/d:ℤ):ℝ) ≤ 1 := by
  have h0 := Int.emod_nonneg a hd.ne'
  have h1 := Int.emod_lt_of_pos a hd
  have he := Int.emod_add_mul_ediv a d
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  have he' : (a%d:ℤ) + (d:ℝ)*(a/d:ℤ) = (a:ℝ) := by exact_mod_cast he
  have h0' : (0:ℝ) ≤ (a%d:ℤ) := by exact_mod_cast h0
  have h1' : ((a%d:ℤ):ℝ) < d := by exact_mod_cast h1
  constructor
  · apply sub_nonneg.mpr
    apply (le_div_iff₀ hd').mpr
    linarith only [he',h0']
  · apply sub_le_iff_le_add.mpr
    apply (div_le_iff₀ hd').mpr
    linarith only [he',h1']

theorem ceilDiv_ge (a d : ℤ) (hd : 0<d) : (a:ℝ)/d ≤ (ceilDiv a d:ℝ) := by
  have h := (floor_bounds (-a) d hd).1
  simp only [Int.cast_neg,neg_div,ceilDiv] at h ⊢
  linarith

private theorem rounded_center (a b d : ℤ) (hd : 0<d) :
    L1 ((⟨(a:ℝ),(b:ℝ)⟩:ℂ)/(d:ℂ) - (⟨((a/d:ℤ):ℝ),((b/d:ℤ):ℝ)⟩:ℂ)) ≤ 2 := by
  have ha := floor_bounds a d hd
  have hb := floor_bounds b d hd
  have he : (d:ℂ) = ((d:ℝ):ℂ) := by simp
  rw [he]
  simp only [L1,Complex.sub_re,Complex.sub_im,Complex.div_ofReal_re,Complex.div_ofReal_im,
    abs_of_nonneg ha.1,abs_of_nonneg hb.1]
  linarith only [ha.2,hb.2]

theorem L1_int_div (z : ℂ) (d : ℤ) (hd : 0<d) : L1 (z/(d:ℂ)) = L1 z / (d:ℝ) := by
  have he : (d:ℂ) = ((d:ℝ):ℂ) := by simp
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  rw [he]
  simp [L1,abs_div,abs_of_pos hd',add_div]

theorem divide_valid {a : Ball} {z : ℂ} (ha : Valid a z) (d : ℤ) (hd : 0<d) :
    Valid (divide a d) (z/(d:ℂ)) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have herr := (div_le_div_iff_of_pos_right hd').2 ha
  have hrnd := rounded_center a.x a.y d hd
  change L1 (center a/(d:ℂ)-center (divide a d)) ≤ 2 at hrnd
  unfold Valid
  rw [show (S:ℂ)*(z/(d:ℂ))-center (divide a d) =
    ((S:ℂ)*z-center a)/(d:ℂ) + (center a/(d:ℂ)-center (divide a d)) by ring]
  refine (L1_add _ _).trans ?_
  rw [L1_int_div _ d hd]
  simpa [divide] using add_le_add (herr.trans (ceilDiv_ge a.r d hd)) hrnd

theorem mul_valid {a b : Ball} {z w : ℂ} (ha : Valid a z) (hb : Valid b w) :
    Valid (mul a b) (z*w) := by
  let u : ℂ := (S:ℂ)*z-center a
  let v : ℂ := (S:ℂ)*w-center b
  let e : ℤ := (|a.x|+|a.y|)*b.r+(|b.x|+|b.y|)*a.r+a.r*b.r
  have hrnd := rounded_center (a.x*b.x-a.y*b.y) (a.x*b.y+a.y*b.x) S S_pos
  have he : center a * center b = (⟨(a.x*b.x-a.y*b.y:ℤ),(a.x*b.y+a.y*b.x:ℤ)⟩:ℂ) := by
    apply Complex.ext <;> simp [center,Complex.mul_re,Complex.mul_im]
  rw [←he] at hrnd
  change L1 (center a*center b/(S:ℂ)-center (mul a b)) ≤ 2 at hrnd
  have hub : L1 (center a*v+center b*u+u*v) ≤ (e:ℝ) := by
    have h1 := (L1_mul (center a) v).trans (mul_le_mul_of_nonneg_left hb (L1_nonneg _))
    have h2 := (L1_mul (center b) u).trans (mul_le_mul_of_nonneg_left ha (L1_nonneg _))
    have h3 := (L1_mul u v).trans (mul_le_mul ha hb (L1_nonneg v) ((L1_nonneg _).trans ha))
    have h4 := (L1_add _ _).trans (add_le_add ((L1_add _ _).trans (add_le_add h1 h2)) h3)
    simpa [e,L1_center] using h4
  have hS : (0:ℝ)<S := by exact_mod_cast S_pos
  have hS' : (S:ℂ) ≠ 0 := by exact_mod_cast S_pos.ne'
  unfold Valid
  rw [show (S:ℂ)*(z*w)-center (mul a b) = (center a*v+center b*u+u*v)/(S:ℂ)
      +(center a*center b/(S:ℂ)-center (mul a b)) by dsimp [u,v]; field_simp; ring]
  refine (L1_add _ _).trans ?_
  rw [L1_int_div _ S S_pos]
  have h := (div_le_div_iff_of_pos_right hS).2 hub
  simpa [mul,e] using add_le_add (h.trans (ceilDiv_ge e S S_pos)) hrnd

def one : Ball := ⟨S,0,0⟩

theorem one_valid : Valid one 1 := by
  have he : center one = (S:ℂ) := by apply Complex.ext <;> simp [center,one]
  unfold Valid
  rw [he,mul_one,sub_self,L1_zero]
  simp [one]

def rat (q : ℚ) : Ball :=
  let w := (S:ℚ)*q
  let a := ⌊w⌋
  ⟨a,0,if w=(a:ℚ) then 0 else 1⟩

theorem rat_valid (q : ℚ) : Valid (rat q) (q:ℂ) := by
  let w : ℚ := (S:ℚ)*q
  have hlo := Int.floor_le w
  have hhi := Int.lt_floor_add_one w
  have hl : (⌊w⌋:ℝ) ≤ (S:ℝ)*(q:ℝ) := by exact_mod_cast hlo
  have hu : (S:ℝ)*(q:ℝ) < (⌊w⌋:ℝ)+1 := by exact_mod_cast hhi
  simp only [Valid,L1,rat,center,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.intCast_re,Complex.intCast_im,Complex.ratCast_re,Complex.ratCast_im,
    mul_zero,zero_mul,sub_zero,add_zero,Int.cast_zero,abs_zero]
  change |(S:ℝ)*q - (⌊w⌋:ℝ)| ≤ ((if w=(⌊w⌋:ℚ) then 0 else 1 : ℤ):ℝ)
  rw [abs_of_nonneg (sub_nonneg.mpr hl)]
  split_ifs with he
  · have hr : (S:ℝ)*(q:ℝ) = (⌊w⌋:ℝ) := by exact_mod_cast he
    simp [hr]
  · simp only [Int.cast_one]
    linarith

def inflate (a : Ball) (r : ℤ) : Ball := ⟨a.x,a.y,a.r+r⟩

theorem inflate_valid {a : Ball} {z w : ℂ} (ha : Valid a z) (r : ℤ)
    (h : (S:ℝ)*L1 (w-z) ≤ (r:ℝ)) : Valid (inflate a r) w := by
  change L1 ((S:ℂ)*w-center a) ≤ ((a.r+r:ℤ):ℝ)
  have he : (S:ℂ)*w-center a = ((S:ℂ)*z-center a)+((S:ℝ):ℂ)*(w-z) := by push_cast; ring
  rw [he,Int.cast_add]
  refine (L1_add _ _).trans (add_le_add ha ?_)
  rw [L1_real_mul,abs_of_nonneg (by exact_mod_cast S_pos.le)]
  exact h

def withError (q e : ℚ) : Ball := inflate (rat q) ⌈(S:ℚ)*e⌉

theorem withError_valid (q e : ℚ) (z : ℂ) (hz : L1 (z-(q:ℂ)) ≤ (e:ℝ)) :
    Valid (withError q e) z := by
  apply inflate_valid (rat_valid q)
  refine (mul_le_mul_of_nonneg_left hz (by exact_mod_cast S_pos.le)).trans ?_
  exact_mod_cast Int.le_ceil ((S:ℚ)*e)

def powLoop (acc a : Ball) (n : ℕ) : Ball :=
  if hn : n=0 then acc else
    powLoop (if n%2=1 then mul acc a else acc) (mul a a) (n/2)
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

theorem powLoop_valid (n : ℕ) {acc a : Ball} {u z : ℂ} (hu : Valid acc u) (ha : Valid a z) :
    Valid (powLoop acc a n) (u * z^n) := by
  induction n using Nat.strong_induction_on generalizing acc a u z with
  | h n ih =>
    rw [powLoop]
    split_ifs with hn hp
    · subst n
      simpa using hu
    · have h := ih (n/2) (Nat.div_lt_self (by omega) (by decide))
        (mul_valid hu ha) (mul_valid ha ha)
      have he : u*z^n = (u*z)*(z*z)^(n/2) := by
        rw [← pow_two,← pow_mul]
        calc u*z^n = u*z^(2*(n/2)+1) := by congr 2; omega
             _ = _ := by rw [pow_succ]; ring
      rw [he]
      exact h
    · have h := ih (n/2) (Nat.div_lt_self (by omega) (by decide)) hu (mul_valid ha ha)
      have he : u*z^n = u*(z*z)^(n/2) := by
        rw [← pow_two,← pow_mul,show 2*(n/2)=n by omega]
      rw [he]
      exact h

def powNat (a : Ball) (n : ℕ) : Ball := powLoop one a n

theorem powNat_valid {a : Ball} {z : ℂ} (ha : Valid a z) (n : ℕ) :
    Valid (powNat a n) (z^n) := by simpa [powNat] using powLoop_valid n one_valid ha
end A263979Fixed
end

/- GaussianIntervalArithmetic -/
section


namespace A263979IntervalArithmetic

open Finset

/-- A rational enclosure of log x on the dyadic unit interval. -/
def logSeries (n : ℕ) (x : ℚ) : ℚ :=
  2 * ∑ k ∈ range n, ((x-1)/(x+1))^(2*k+1) / (2*k+1)

def logError (n : ℕ) : ℚ := 2*(1/3)^(2*n+1)/(1-(1/3)^2)

theorem logSeries_enclosure (n : ℕ) (x : ℚ) (hx : 1 ≤ x) (hx' : x ≤ 2) :
    0 ≤ Real.log (x:ℝ) - (logSeries n x:ℝ) ∧
    Real.log (x:ℝ) - (logSeries n x:ℝ) ≤ (logError n:ℝ) := by
  have hxR : (1:ℝ) ≤ x := by exact_mod_cast hx
  have hxR' : (x:ℝ) ≤ 2 := by exact_mod_cast hx'
  let u : ℝ := ((x:ℝ)-1)/((x:ℝ)+1)
  have hu₀ : 0 ≤ u := by dsimp [u]; positivity
  have hu : u ≤ 1/3 := by
    dsimp [u]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have h₁ : u < 1 := by linarith
  have hs : (1+u)/(1-u) = (x:ℝ) := by
    dsimp [u]
    field_simp
    ring
  have hlow := Real.sum_range_le_log_div hu₀ h₁ n
  have hhigh := Real.log_div_le_sum_range_add hu₀ h₁ n
  rw [hs] at hlow hhigh
  have he : u^(2*n+1)/(1-u^2) ≤ (logError n:ℝ)/2 := by
    have hsq : u^2 ≤ (1/3:ℝ)^2 := pow_le_pow_left₀ hu₀ hu 2
    have hpos : 0 < 1-u^2 := by nlinarith only [hsq]
    simp only [logError]
    push_cast
    have hh : u^(2*n+1)/(1-u^2) ≤ (1/3:ℝ)^(2*n+1)/(1-(1/3:ℝ)^2) :=
      div_le_div₀ (by positivity) (pow_le_pow_left₀ hu₀ hu _) (by norm_num) (by linarith)
    exact hh.trans_eq (by ring)
  have hcast : (logSeries n x:ℝ) = 2 * ∑ k ∈ range n, u^(2*k+1)/(2*k+1) := by
    unfold logSeries u
    push_cast
    rfl
  rw [hcast]
  constructor <;> linarith only [hlow,hhigh,he]
end A263979IntervalArithmetic
end

/- GaussianQuadratureConstants -/
section


namespace A263979Quadrature

open Finset A263979Fixed A263979IntervalArithmetic

def atanSum (N : ℕ) (q : ℚ) : ℚ :=
  ∑ k ∈ range N, (-1)^k*q^(2*k+1)/(2*k+1)

def atanError (N : ℕ) (q : ℚ) : ℚ := q^(2*N+1)/(2*N+1)

/-- The next term bounds the absolute error for any truncation of arctan. -/
theorem atan_enclosure (N : ℕ) (q : ℚ) (h₀ : 0≤q) (h₁ : q<1) :
    |Real.arctan (q:ℝ) - (atanSum N q:ℝ)| ≤ (atanError N q:ℝ) := by
  have hx : 0≤(q:ℝ) := by exact_mod_cast h₀
  have hx' : (q:ℝ)<1 := by exact_mod_cast h₁
  let F (k : ℕ) : ℝ := (q:ℝ)^(2*k+1)/(2*(k:ℝ)+1)
  have anti : Antitone F := antitone_nat_of_succ_le (fun k => by
    apply div_le_div₀ (by positivity) (pow_le_pow_of_le_one hx hx'.le (by omega))
      (by positivity)
    push_cast
    linarith)
  have hg := summable_geometric_of_lt_one hx hx'
  have hs : Summable F := Summable.of_nonneg_of_le (fun _ => by dsimp [F]; positivity)
    (fun k => (div_le_self (by positivity) (by linarith only [Nat.cast_nonneg (α:=ℝ) k] : 1 ≤ 2*(k:ℝ)+1)).trans
      (pow_le_pow_of_le_one hx hx'.le (by omega))) hg
  have hsum : HasSum (fun k : ℕ => (-1:ℝ)^k*F k) (Real.arctan (q:ℝ)) := by
    simpa [F,mul_div_assoc] using Real.hasSum_arctan
      (x:=(q:ℝ)) (by rw [Real.norm_eq_abs,abs_of_nonneg hx]; exact hx')
  have H := alternating_series_error_bound F anti hs N
  rw [hsum.tsum_eq] at H
  simpa [atanSum,atanError,F,mul_div_assoc] using H

def atanBall (n : ℕ) : Ball := withError (atanSum 90 (n:ℚ)⁻¹) (atanError 90 (n:ℚ)⁻¹)

private theorem l1_real_sub (x : ℝ) (q : ℚ) : L1 ((x:ℂ)-(q:ℂ)) = |x-(q:ℝ)| := by
  simp [L1,Complex.sub_re,Complex.sub_im]

theorem atanBall_valid (n : ℕ) (hn : 1<n) : Valid (atanBall n) (Real.arctan (n:ℝ)⁻¹ : ℂ) := by
  apply withError_valid
  rw [l1_real_sub]
  have H := atan_enclosure 90 (n:ℚ)⁻¹ (by positivity)
    (by apply (inv_lt_one₀ (by positivity)).2; exact_mod_cast hn)
  simpa only [Rat.cast_inv,Rat.cast_natCast] using H

def piBall : Ball := add (scale (atanBall 5) 16) (scale (atanBall 239) (-4))

theorem piBall_valid : Valid piBall (Real.pi:ℂ) := by
  have H := add_valid (scale_valid (atanBall_valid 5 (by decide)) 16)
    (scale_valid (atanBall_valid 239 (by decide)) (-4))
  have hπ : 16*Real.arctan (5:ℝ)⁻¹ - 4*Real.arctan (239:ℝ)⁻¹ = Real.pi := by
    linarith only [Real.four_mul_arctan_inv_5_sub_arctan_inv_239]
  have he : Real.pi = 16*Real.arctan (5:ℝ)⁻¹ + -4*Real.arctan (239:ℝ)⁻¹ := by
    linarith only [hπ]
  have hc := congrArg Complex.ofReal he
  simp only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_ofNat] at hc
  rw [hc]
  simpa only [piBall,Nat.cast_ofNat,Int.cast_ofNat,Int.cast_neg] using H

def logBall (q : ℚ) : Ball := withError (logSeries 90 q) (logError 90)

theorem logBall_valid (q : ℚ) (h₀ : 1≤q) (h₁ : q≤2) : Valid (logBall q) (Real.log (q:ℝ):ℂ) := by
  apply withError_valid
  rw [l1_real_sub]
  have H := logSeries_enclosure 90 q h₀ h₁
  rw [abs_of_nonneg H.1]
  exact H.2

/-- Form the logarithm of an entire dyadic panel midpoint from its mantissa. -/
def logMidBall (b : ℕ) (q : ℚ) : Ball := add (scale (logBall 2) b) (logBall q)

theorem logMidBall_valid (b : ℕ) (q : ℚ) (h₀ : 1≤q) (h₁ : q≤2) :
    Valid (logMidBall b q) (Real.log ((2:ℝ)^b * (q:ℝ)):ℂ) := by
  have h := add_valid (scale_valid (logBall_valid 2 (by norm_num) (by norm_num)) b)
    (logBall_valid q h₀ h₁)
  have hq : 0 < (q:ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : (0:ℚ)<1) h₀)
  rw [Real.log_mul (by positivity) hq.ne',Real.log_pow]
  simpa [logMidBall] using h
end A263979Quadrature
end

/- GaussianQuadratureConstantTable -/
section


namespace A263979Quadrature

open A263979Fixed

def piLiteral : Ball := ⟨5293573149418317542298390512263429447970605940330896264040670228392,0,40⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem piLiteral_eq : piLiteral = piBall := by decide +kernel

theorem piLiteral_valid : Valid piLiteral (Real.pi:ℂ) := piLiteral_eq ▸ piBall_valid

def mantissa : Fin 9 → ℚ := ![2,17/16,19/16,21/16,23/16,25/16,27/16,29/16,31/16]

def logLiteral : Fin 9 → Ball := ![
  ⟨1167950688773872517954935089893261764285717328480531383045641523573,0,2⟩,
  ⟨102152285680453781289742197265004788081675664797197437885304295920,0,2⟩,
  ⟨289567110092429215761854265849342156048675887516962258531885174765,0,2⟩,
  ⟨458207404152443623006211256187349915550123679181971576719354400195,0,2⟩,
  ⟨611494547192584160660058210699448679788589530555606464928395372420,0,2⟩,
  ⟨751992280318710884182706556639528595491493545872788882629047756414,0,2⟩,
  ⟨881671378098611266924996631881649878330863039695390508369387796213,0,2⟩,
  ⟨1002079494214140419221133441572599248672408461139063827327298576521,0,2⟩,
  ⟨1114454237941838747637655617308929838116880763897668631350931393379,0,2⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem logLiteral_eq : ∀ i : Fin 9, logLiteral i = logBall (mantissa i) := by decide +kernel
end A263979Quadrature
end

/- GaussianElementaryBalls -/
section


namespace A263979Fixed

open Complex Finset

def oneBall : Ball := ⟨S,0,0⟩

theorem oneBall_valid : Valid oneBall 1 := by
  simp [Valid, L1, oneBall, center,Complex.sub_re,Complex.sub_im]

def expPartial (a : Ball) : ℕ → Ball × Ball
  | 0 => (oneBall,oneBall)
  | n+1 =>
    let old := expPartial a n
    let term := divide (mul old.1 a) ((n:ℤ)+1)
    (term,add old.2 term)

private theorem expPartial_valid {a : Ball} {z : ℂ} (ha : Valid a z) (n : ℕ) :
    Valid (expPartial a n).1 (z^n/n.factorial) ∧
    Valid (expPartial a n).2 (∑ k ∈ range (n+1), z^k/k.factorial) := by
  induction n with
  | zero => simpa [expPartial] using And.intro oneBall_valid oneBall_valid
  | succ n ih =>
    dsimp only [expPartial]
    have ht := divide_valid (mul_valid ih.1 ha) ((n:ℤ)+1) (by positivity)
    have he : (z^n/n.factorial)*z/((n:ℂ)+1) = z^(n+1)/(n+1).factorial := by
      push_cast
      rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
      field_simp
    push_cast at ht
    rw [he] at ht
    exact ⟨ht, by rw [sum_range_succ]; exact add_valid ih.2 ht⟩

/-- The checked remainder fits in one final radius unit at precision 2^-220. -/
theorem exp_tail_unit {z : ℂ} (hz : L1 z ≤ 1) :
    L1 (Complex.exp z - ∑ k ∈ range 66,z^k/k.factorial) ≤ (S:ℝ)⁻¹ := by
  have hzn : ‖z‖ ≤ 1 := (Complex.norm_le_abs_re_add_abs_im z).trans hz
  have he := Complex.exp_bound hzn (n:=66) (by decide)
  let w := Complex.exp z - ∑ k ∈ range 66,z^k/k.factorial
  have hw : L1 w ≤ 2*‖w‖ := by
    have hr := Complex.abs_re_le_norm w
    have hi := Complex.abs_im_le_norm w
    unfold L1
    linarith only [hr,hi]
  have hp : ‖z‖^(66:ℕ) ≤ 1 := pow_le_one₀ (norm_nonneg _) hzn
  refine hw.trans ?_
  change ‖w‖ ≤ _ at he
  let K : ℝ := 67*((Nat.factorial 66:ℝ)*66)⁻¹
  change ‖w‖ ≤ ‖z‖^(66:ℕ)*K at he
  have hK : 0≤K := by dsimp [K]; positivity
  calc
    _ ≤ 2*(‖z‖^(66:ℕ)*K) := mul_le_mul_of_nonneg_left he (by norm_num)
    _ ≤ 2*K := mul_le_mul_of_nonneg_left
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hp hK) (by norm_num)
    _ ≤ _ := by norm_num [K, S, Nat.factorial]

def expSmallBall (a : Ball) : Ball := inflate (expPartial a 65).2 1

private theorem L1_le_one_of_test {a : Ball} {z : ℂ} (ha : Valid a z)
    (ht : |a.x|+|a.y|+a.r≤S) : L1 z≤1 := by
  have hS : 0<(S:ℝ) := by exact_mod_cast S_pos
  have hh := (L1_add ((S:ℂ)*z-center a) (center a)).trans (add_le_add ha le_rfl)
  rw [sub_add_cancel,L1_center] at hh
  have hc : L1 ((S:ℂ)*z) = (S:ℝ)*L1 z := by
    rw [show (S:ℂ) = ((S:ℝ):ℂ) by simp,L1_real_mul,abs_of_pos hS]
  rw [hc] at hh
  have ht' : (((|a.x|+|a.y|+a.r:ℤ):ℝ)) ≤ (S:ℝ) := by exact_mod_cast ht
  push_cast at ht' hh
  exact (le_of_mul_le_mul_left (show (S:ℝ)*L1 z ≤ (S:ℝ)*1 by linarith only [hh,ht']) hS)

theorem expSmallBall_valid {a : Ball} {z : ℂ} (ha : Valid a z)
    (ht : |a.x|+|a.y|+a.r≤S) : Valid (expSmallBall a) (Complex.exp z) := by
  have hp := (expPartial_valid ha 65).2
  have htail := exp_tail_unit (L1_le_one_of_test ha ht)
  have hS : 0<(S:ℝ) := by exact_mod_cast S_pos
  have hh := (mul_le_mul_of_nonneg_left htail hS.le).trans_eq (mul_inv_cancel₀ hS.ne')
  exact inflate_valid hp 1 (by rw [Int.cast_one]; exact hh)

/-- The integer square root of the scaled downward rational quotient. -/
def invSqrtBall (q : ℚ) : Ball := ⟨(⌊(S:ℚ)^2/q⌋.toNat.sqrt:ℕ),0,1⟩

theorem invSqrtBall_valid (q : ℚ) (hq : 0<q) :
    Valid (invSqrtBall q) ((Real.sqrt (q:ℝ))⁻¹:ℝ) := by
  let v : ℚ := (S:ℚ)^2/q
  let k := (⌊v⌋:ℤ).toNat
  let m := k.sqrt
  let x : ℝ := (S:ℝ)/(Real.sqrt (q:ℝ))
  have hqR : (0:ℝ)<q := by exact_mod_cast hq
  have hS : (0:ℝ)<S := by exact_mod_cast S_pos
  have hv : 0≤v := by dsimp [v]; positivity
  have hk : (k:ℤ)=⌊v⌋ := Int.toNat_of_nonneg (Int.floor_nonneg.mpr hv)
  have hl : (k:ℝ) ≤ (S:ℝ)^2/(q:ℝ) := by
    have hh : (k:ℚ)≤v := by rw [←Int.cast_natCast,hk]; exact Int.floor_le _
    exact_mod_cast hh
  have hu : (S:ℝ)^2/(q:ℝ) < (k:ℝ)+1 := by
    have hh : v<(k:ℚ)+1 := by rw [←Int.cast_natCast,hk]; exact Int.lt_floor_add_one _
    exact_mod_cast hh
  have hm : (m:ℝ)^2≤k := by exact_mod_cast Nat.sqrt_le' k
  have hm' : (k:ℝ)+1≤((m:ℝ)+1)^2 := by
    exact_mod_cast (Nat.succ_le_of_lt (Nat.lt_succ_sqrt' k))
  have hx : 0≤x := by dsimp [x]; positivity
  have he : x^2=(S:ℝ)^2/q := by dsimp [x]; rw [div_pow,Real.sq_sqrt hqR.le]
  have h₁ : (m:ℝ)≤x := (sq_le_sq₀ (by positivity) hx).mp (he ▸ hm.trans hl)
  have h₂ : x≤(m:ℝ)+1 := (sq_le_sq₀ hx (by positivity)).mp (he ▸ hu.le.trans hm')
  change Valid ⟨(m:ℤ),0,1⟩ ((Real.sqrt (q:ℝ))⁻¹:ℝ)
  simp only [Valid,L1,center,Complex.mul_re,Complex.mul_im,Complex.intCast_re,
    Complex.intCast_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,sub_zero,
    add_zero,Complex.sub_re,Complex.sub_im,Int.cast_natCast,Int.cast_zero,Int.cast_one,abs_zero]
  change |x-(m:ℝ)| ≤ 1
  rw [abs_of_nonneg (sub_nonneg.mpr h₁)]
  linarith only [h₂]
end A263979Fixed
end

/- GaussianQuadratureCenter -/
section


namespace A263979Fixed

open A263979Quadrature Complex

/-- Rotate a real ball by i; projecting away its imaginary center preserves validity. -/
def imaginaryAxis (a : Ball) : Ball := ⟨0,a.x,a.r⟩

theorem imaginaryAxis_valid {a : Ball} {x : ℝ} (ha : Valid a (x:ℂ)) :
    Valid (imaginaryAxis a) (I*x) := by
  unfold Valid L1 at *
  simp only [imaginaryAxis,center,Complex.sub_re,Complex.sub_im,Complex.mul_re,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.intCast_re,Complex.intCast_im,
    Complex.I_re,Complex.I_im,zero_mul,mul_zero,one_mul,add_zero,zero_add,
    sub_zero,zero_sub,Int.cast_zero,abs_zero,abs_neg] at *
  exact (le_add_of_nonneg_right (abs_nonneg _)).trans ha

def phaseArgument (t : ℚ) (logC : Ball) : Ball := imaginaryAxis (divide (mul (rat t) logC) 128)

def squareLoop (a : Ball) : ℕ → Ball
  | 0 => a
  | k+1 => let x := squareLoop a k; mul x x

theorem squareLoop_valid {a : Ball} {z : ℂ} (ha : Valid a z) (k : ℕ) :
    Valid (squareLoop a k) (z^(2^k:ℕ)) := by
  induction k with
  | zero => simpa [squareLoop] using ha
  | succ k ih =>
    simpa only [squareLoop,pow_succ 2 k,pow_mul,pow_two] using mul_valid ih ih

def phaseBall (t : ℚ) (logC : Ball) : Ball := squareLoop (expSmallBall (phaseArgument t logC)) 7

def phaseTest (t : ℚ) (logC : Ball) : Prop :=
  let a := phaseArgument t logC
  |a.x|+|a.y|+a.r≤S

instance (t : ℚ) (logC : Ball) : Decidable (phaseTest t logC) := by
  unfold phaseTest
  infer_instance

theorem phaseBall_valid (t : ℚ) (logC : Ball) (x : ℝ) (hlog : Valid logC (x:ℂ))
    (ht : phaseTest t logC) : Valid (phaseBall t logC) (exp (I*(t:ℂ)*x)) := by
  have H := divide_valid (mul_valid (rat_valid t) hlog) 128 (by decide)
  have H' : Valid (divide (mul (rat t) logC) 128) ((((t:ℝ)*x/128:ℝ):ℂ)) := by
    simpa only [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_ratCast,
      Int.cast_ofNat] using H
  have hh := squareLoop_valid (expSmallBall_valid (imaginaryAxis_valid H') ht) 7
  change Valid (phaseBall t logC) ((exp _)^128) at hh
  rw [← Complex.exp_nat_mul] at hh
  convert! hh using 1
  push_cast
  congr 1
  ring

def decayUnit : Ball := expSmallBall (divide (neg piLiteral) 16)

theorem decayUnit_valid : Valid decayUnit (exp (-(Real.pi:ℂ)/16)) := by
  apply expSmallBall_valid
  · simpa only [Int.cast_ofNat] using divide_valid (neg_valid piLiteral_valid) 16 (by decide)
  · decide +kernel

/-- Cached decay base obtained by 65 exponential Taylor terms. -/
def decayUnitLiteral : Ball :=
  ⟨1384603815228745406453186750006690584349389574154019456037190054098,0,205⟩

set_option maxRecDepth 6000 in
theorem decayUnitLiteral_eq : decayUnitLiteral = decayUnit := by decide +kernel

theorem decayUnitLiteral_valid : Valid decayUnitLiteral (exp (-(Real.pi:ℂ)/16)) :=
  decayUnitLiteral_eq ▸ decayUnit_valid

private theorem positive_cpow (c t : ℝ) (hc : 0<c) (j : ℕ) :
    (c:ℂ)^(⟨(2*j:ℕ)-1/2,t⟩:ℂ) =
      exp (I*(t:ℂ)*Real.log c) * ((c:ℂ)^(2*j) * ((Real.sqrt c:ℂ)⁻¹)) := by
  have hn : (c:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have he : (⟨(2*j:ℕ)-1/2,t⟩:ℂ) =
      ((((2*j:ℕ):ℝ)-1/2:ℝ):ℂ)+(t:ℂ)*I := by apply Complex.ext <;> simp
  rw [he,Complex.cpow_add _ _ hn,←Complex.ofReal_cpow hc.le,Real.rpow_sub hc,
    Real.rpow_natCast,←Real.sqrt_eq_rpow,Complex.ofReal_div,Complex.ofReal_pow,
    Complex.cpow_def_of_ne_zero hn,←Complex.ofReal_log hc.le]
  have H : (Real.log c:ℂ)*((t:ℂ)*I) = I*t*Real.log c := by ring
  rw [H]
  ring

/-- m is the integer 16 times the panel midpoint, so m*n is the exponent used for decay. -/
def v0Ball (j n : ℕ) (c t : ℚ) (m : ℕ) (logC : Ball) : Ball :=
  let center := mul (phaseBall t logC) (mul (rat (c^(2*j))) (invSqrtBall c))
  mul center (powNat decayUnitLiteral (m*n))

theorem v0Ball_valid (j n : ℕ) (c t : ℚ) (m : ℕ) (logC : Ball) (hc : 0<c)
    (hm : (m:ℚ) = 16*c) (hlog : Valid logC (Real.log (c:ℝ):ℂ))
    (ht : phaseTest t logC) :
    Valid (v0Ball j n c t m logC)
      ((c:ℂ)^(⟨(2*j:ℕ)-1/2,(t:ℝ)⟩:ℂ) * exp (-(Real.pi:ℂ)*n*c)) := by
  have phase := phaseBall_valid t logC _ hlog ht
  have size := mul_valid (rat_valid (c^(2*j))) (invSqrtBall_valid c hc)
  have full := mul_valid (mul_valid phase size) (powNat_valid decayUnitLiteral_valid (m*n))
  have hm' : (m:ℂ)=16*(c:ℂ) := by exact_mod_cast hm
  have he : (exp (-(Real.pi:ℂ)/16))^(m*n) = exp (-(Real.pi:ℂ)*n*c) := by
    rw [← Complex.exp_nat_mul]
    push_cast
    rw [hm']
    congr 1
    ring
  rw [he] at full
  have hcp := positive_cpow (c:ℝ) (t:ℝ) (by exact_mod_cast hc) j
  simp only [Complex.ofReal_ratCast] at hcp
  rw [hcp]
  simpa only [v0Ball,Rat.cast_pow,Complex.ofReal_inv] using full
end A263979Fixed
end

/- GaussianQuadraturePanels -/
section


namespace A263979Quadrature

open Finset MeasureTheory
open scoped Interval

/-- Eight equal panels on each octave [2^b, 2^(b+1)]. -/
def panelLower (k : ℕ) : ℚ := (2:ℚ)^(k/8) * (8+(k%8:ℕ))/8

def panelHalf (k : ℕ) : ℚ := (2:ℚ)^(k/8)/16

def panelCenter (k : ℕ) : ℚ := panelLower k + panelHalf k

@[simp] theorem panelLower_zero : panelLower 0 = 1 := by norm_num [panelLower]
@[simp] theorem panelLower_48 : panelLower 48 = 64 := by norm_num [panelLower]

theorem panelHalf_pos (k : ℕ) : 0 < panelHalf k := by
  unfold panelHalf; positivity

theorem panelLower_succ (k : ℕ) :
    panelLower (k+1) = panelLower k + 2*panelHalf k := by
  unfold panelLower panelHalf
  by_cases h : k%8=7
  · rw [show (k+1)/8=k/8+1 by omega,show (k+1)%8=0 by omega,h,pow_succ]
    push_cast
    ring
  · rw [show (k+1)/8=k/8 by omega,show (k+1)%8=k%8+1 by omega]
    push_cast
    ring

theorem panelLower_strictMono : StrictMono panelLower := strictMono_nat_of_lt_succ fun k => by
  rw [panelLower_succ]; linarith [panelHalf_pos k]

theorem panel_edges (k : ℕ) :
    panelCenter k - panelHalf k = panelLower k ∧
      panelCenter k + panelHalf k = panelLower (k+1) := by
  rw [panelCenter,panelLower_succ]
  constructor <;> ring

theorem panel_bounds (k : ℕ) (hk : k<48) :
    1 ≤ panelCenter k ∧ panelCenter k ≤ 64 ∧ 0 < panelHalf k ∧
      17*panelHalf k ≤ panelCenter k := by
  have hlo : 1 ≤ panelLower k := panelLower_zero ▸ panelLower_strictMono.monotone k.zero_le
  have hhi : panelLower (k+1) ≤ 64 := panelLower_48 ▸ panelLower_strictMono.monotone (by omega)
  have hh := panelHalf_pos k
  refine ⟨by dsimp [panelCenter]; linarith, by linarith [(panel_edges k).2], hh, ?_⟩
  unfold panelCenter panelLower panelHalf
  have hpow : (0:ℚ) ≤ 2^(k/8) := by positivity
  nlinarith only [mul_nonneg hpow (Nat.cast_nonneg (α:=ℚ) (k%8))]

theorem panelCenter_dyadic (k : ℕ) :
    panelCenter k = (2:ℚ)^(k/8)*(17+2*(k%8:ℕ))/16 := by
  unfold panelCenter panelLower panelHalf
  ring

/-- Exact natural argument of the exponential table in the numerical quadrature. -/
def panelPowerIndex (n k : ℕ) : ℕ := n*2^(k/8)*(17+2*(k%8))

theorem panelPowerIndex_cast (n k : ℕ) :
    (panelPowerIndex n k : ℚ) = 16*(n:ℚ)*panelCenter k := by
  rw [panelCenter_dyadic]
  unfold panelPowerIndex
  push_cast; ring

/-- The script retains a panel precisely when its lower endpoint is below 64/n. -/
def activePanels (n : ℕ) : Finset ℕ := (range 48).filter (fun k => (n:ℚ)*panelLower k < 64)

def panelStop (n : ℕ) : ℕ := (activePanels n).card

theorem panelStop_le (n : ℕ) : panelStop n ≤ 48 := by
  simpa [panelStop,activePanels] using (Finset.card_filter_le (s := range 48)
    (p := fun k => (n:ℚ)*panelLower k<64))

theorem activePanels_eq_range (n : ℕ) : activePanels n = range (panelStop n) := by
  have down {k i : ℕ} (hk : k ∈ activePanels n) (hi : i ≤ k) : i ∈ activePanels n := by
    rcases mem_filter.mp hk with ⟨hk₁,hk₂⟩
    exact mem_filter.mpr ⟨mem_range.mpr (hi.trans_lt (mem_range.mp hk₁)),
      (mul_le_mul_of_nonneg_left (panelLower_strictMono.monotone hi) (Nat.cast_nonneg n)).trans_lt hk₂⟩
  ext k
  rw [mem_range]
  constructor
  · intro hk
    have hsub : range (k+1) ⊆ activePanels n := fun i hi =>
      down hk (by simpa only [mem_range,Nat.lt_succ_iff] using hi)
    simpa [panelStop] using (Finset.card_le_card hsub)
  · intro hk
    by_contra hn
    have hsub : activePanels n ⊆ range k := fun i hi =>
      mem_range.mpr (lt_of_not_ge fun hki => hn (down hi hki))
    have hcard := Finset.card_le_card hsub
    simp only [card_range] at hcard
    exact hk.not_ge hcard

theorem panelStop_threshold (n : ℕ) (hn : 1≤n) :
    64 ≤ (n:ℚ)*panelLower (panelStop n) := by
  have hs := panelStop_le n
  rcases lt_or_eq_of_le hs with h | h
  · by_contra! hf
    have hm : panelStop n ∈ activePanels n := mem_filter.mpr ⟨mem_range.mpr h,hf⟩
    simp [activePanels_eq_range] at hm
  · rw [h,panelLower_48]
    have hn' : (1:ℚ) ≤ (n:ℚ) := by exact_mod_cast hn
    linarith only [hn']

theorem sum_active_widths (n : ℕ) :
    ∑ k ∈ activePanels n, 2*panelHalf k = panelLower (panelStop n)-1 := by
  have h (i : ℕ) : ∑ k ∈ range i, 2*panelHalf k = panelLower i-1 := by
    induction i with
    | zero => simp
    | succ i ih => rw [sum_range_succ,ih,panelLower_succ]; ring
  rw [activePanels_eq_range]
  exact h _

theorem sum_active_widths_le (n : ℕ) : ∑ k ∈ activePanels n, 2*panelHalf k ≤ 63 := by
  have h := panelLower_strictMono.monotone (panelStop_le n)
  rw [panelLower_48] at h
  rw [sum_active_widths]
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem integral_activePanels (n : ℕ) (f : ℝ → E)
    (hf : ∀ k < 48, IntervalIntegrable f volume (panelLower k:ℝ) (panelLower (k+1):ℝ)) :
    ∑ k ∈ activePanels n, (∫ x in (panelLower k:ℝ)..(panelLower (k+1):ℝ), f x) =
      ∫ x in (1:ℝ)..(panelLower (panelStop n):ℝ), f x := by
  rw [activePanels_eq_range]
  simpa only [panelLower_zero,Rat.cast_one] using
    (intervalIntegral.sum_integral_adjacent_intervals (a := fun k => (panelLower k:ℝ))
      (fun k hk => hf k (hk.trans_le (panelStop_le n))))

theorem integral_activePanels_of_continuousOn (n : ℕ) (f : ℝ → E)
    (hf : ContinuousOn f (Set.Icc 1 64)) :
    ∑ k ∈ activePanels n, (∫ x in (panelLower k:ℝ)..(panelLower (k+1):ℝ), f x) =
      ∫ x in (1:ℝ)..(panelLower (panelStop n):ℝ), f x := by
  apply integral_activePanels
  intro k hk
  have hlo : (1:ℚ) ≤ panelLower k := panelLower_zero ▸ panelLower_strictMono.monotone k.zero_le
  have hhi : panelLower (k+1) ≤ (64:ℚ) := panelLower_48 ▸ panelLower_strictMono.monotone (by omega)
  have hab : panelLower k ≤ panelLower (k+1) := panelLower_strictMono.monotone k.le_succ
  apply ContinuousOn.intervalIntegrable_of_Icc (by exact_mod_cast hab)
  exact hf.mono (Set.Icc_subset_Icc (by exact_mod_cast hlo) (by exact_mod_cast hhi))
end A263979Quadrature
end

/- GaussianQuadratureBound -/
section


namespace A263979Quadrature

open Complex Metric Set MeasureTheory Finset
open scoped Interval

noncomputable def coeff (f : ℂ → ℂ) (k : ℕ) : ℂ :=
  iteratedDeriv k f 0 / (k.factorial:ℂ)

noncomputable def poly (f : ℂ → ℂ) (d : ℕ) (v : ℂ) : ℂ :=
  ∑ k ∈ range (d+1), coeff f k * v^k

theorem error_point (f : ℂ → ℂ) (hf : DiffContOnCl ℂ f (ball 0 8))
    (M : ℝ) (hM : 0 ≤ M) (hb : ∀ z ∈ sphere (0:ℂ) 8, ‖f z‖ ≤ M)
    (d : ℕ) (v : ℂ) (hv : ‖v‖ ≤ 1) :
    ‖f v - poly f d v‖ ≤ M/(7*8^d) := by
  let a (k : ℕ) := coeff f k * v^k
  have hsum : HasSum a (f v) := by
    have hs := Complex.hasSum_taylorSeries_on_ball hf.differentiableOn
      (show v ∈ ball (0:ℂ) 8 by simpa using (by linarith : ‖v‖ < 8))
    simpa [a,coeff,smul_eq_mul,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using hs
  have hcoef (k : ℕ) : ‖coeff f k‖ ≤ M/8^k := by
    have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k
      (by norm_num : 0<(8:ℝ)) hf hb
    rw [coeff,norm_div,Complex.norm_natCast]
    apply (div_le_iff₀ (by positivity : (0:ℝ)<k.factorial)).mpr
    calc _ ≤ _ := h
         _ = _ := by ring
  have hbound (k : ℕ) : ‖a k‖ ≤ M*(1/8:ℝ)^k := by
    dsimp only [a]
    rw [norm_mul,norm_pow,one_div,inv_pow,← div_eq_mul_inv]
    simpa using mul_le_mul (hcoef k) (pow_le_pow_left₀ (norm_nonneg _) hv k)
      (by positivity) (by positivity : 0 ≤ M/8^k)
  let C := M * (1/8:ℝ)^(d+1)
  have hg := (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/8)
    (by norm_num : (1/8:ℝ)<1)).mul_left C
  have hdom (k : ℕ) : ‖a (k+(d+1))‖ ≤ C*(1/8:ℝ)^k := by
    simpa [C,pow_add,mul_comm,mul_left_comm,mul_assoc] using hbound (k+(d+1))
  have hs := Summable.of_nonneg_of_le (fun k => norm_nonneg _) hdom hg
  have hsplit := hsum.summable.sum_add_tsum_nat_add (d+1)
  rw [hsum.tsum_eq] at hsplit
  have he : f v - poly f d v = ∑' k : ℕ, a (k+(d+1)) := by
    change f v - ∑ k ∈ range (d+1), a k = _
    rw [← hsplit]
    abel
  rw [he]
  calc
    _ ≤ ∑' k : ℕ, ‖a (k+(d+1))‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' k : ℕ, C*(1/8:ℝ)^k := hs.tsum_le_tsum hdom hg
    _ = M/(7*8^d) := by
      rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      dsimp [C]
      rw [pow_succ,one_div,inv_pow]
      ring

noncomputable def panel (a : ℕ → ℂ) (d : ℕ) : ℂ :=
  ∑ k ∈ range (d+1), if Even k then 2 * a k / (k+1:ℕ) else 0

private theorem integral_power (k : ℕ) :
    (∫ x in (-1:ℝ)..1, (x:ℂ)^k) = if Even k then (2:ℂ)/(k+1:ℕ) else 0 := by
  simp_rw [← Complex.ofReal_pow]
  rw [intervalIntegral.integral_ofReal,integral_pow]
  by_cases he : Even k
  · simp [he,pow_succ,he.neg_one_pow]; ring
  · have ho := Nat.not_even_iff_odd.mp he
    simp [he,pow_succ,ho.neg_one_pow]

theorem integral_poly (f : ℂ → ℂ) (d : ℕ) :
    (∫ x in (-1:ℝ)..1, poly f d x) = panel (coeff f) d := by
  unfold poly panel
  rw [intervalIntegral.integral_finsetSum]
  · apply sum_congr rfl
    intro k _
    rw [intervalIntegral.integral_const_mul,integral_power]
    split_ifs <;> ring
  · intro k _
    apply Continuous.intervalIntegrable
    fun_prop

theorem error_panel (f : ℂ → ℂ) (hf : DiffContOnCl ℂ f (ball 0 8))
    (M : ℝ) (hM : 0 ≤ M) (hb : ∀ z ∈ sphere (0:ℂ) 8, ‖f z‖ ≤ M)
    (d : ℕ) (h : ℝ) (hh : 0 ≤ h) :
    ‖(h:ℂ)*(∫ x in (-1:ℝ)..1, f x) - (h:ℂ)*panel (coeff f) d‖ ≤
      2*h*M/(7*8^d) := by
  have hfi : IntervalIntegrable (fun x : ℝ => f x) volume (-1) 1 := by
    apply ContinuousOn.intervalIntegrable
    apply hf.continuousOn_ball.comp continuous_ofReal.continuousOn
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (-1:ℝ)≤1)] at hx
    simpa [abs_le] using (show |x| ≤ 8 from
      abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩)
  have hpi : IntervalIntegrable (fun x : ℝ => poly f d x) volume (-1) 1 := by
    apply Continuous.intervalIntegrable
    unfold poly
    fun_prop
  rw [← mul_sub, ← integral_poly, ← intervalIntegral.integral_sub hfi hpi,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hh]
  have hb' := intervalIntegral.norm_integral_le_of_norm_le_const
    (f:=fun x:ℝ => f x - poly f d x) (a:= -1) (b:=1)
    (C:=M/(7*8^d)) (by
      intro x hx
      rw [Set.uIoc_of_le (by norm_num : (-1:ℝ)≤1)] at hx
      apply error_point f hf M hM hb d
      rw [Complex.norm_real,Real.norm_eq_abs,abs_le]
      exact ⟨hx.1.le,hx.2⟩)
  calc _ ≤ h*(M/(7*8^d)*|1-(-1)|) := mul_le_mul_of_nonneg_left hb' hh
       _ = _ := by norm_num; ring

noncomputable def row (c h : ℝ) (s : ℂ) (n : ℕ) (v : ℂ) : ℂ :=
  ((c:ℂ)+(h:ℂ)*v)^s * Complex.exp (-(Real.pi:ℂ)*(n:ℂ)*((c:ℂ)+(h:ℂ)*v))

private theorem rectangle (c h : ℝ) (hc : 1 ≤ c) (hh : 0 ≤ h) (hr : 17*h ≤ c)
    (z : ℂ) (hz : ‖z‖ ≤ 8) :
    let w := (c:ℂ)+(h:ℂ)*z
    0 < w.re ∧ |w.im| ≤ w.re := by
  simp only [Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.mul_re,Complex.mul_im,zero_mul,sub_zero,add_zero,zero_add]
  have hre := (abs_le.mp ((Complex.abs_re_le_norm z).trans hz)).1
  have him := (Complex.abs_im_le_norm z).trans hz
  rw [abs_mul,abs_of_nonneg hh]
  have x := mul_le_mul_of_nonneg_left hre hh
  have y := mul_le_mul_of_nonneg_left him hh
  constructor <;> linarith

private theorem arg_quarter (w : ℂ) (hw : 0 < w.re) (hi : |w.im| ≤ w.re) :
    |w.arg| ≤ Real.pi/4 := by
  have ha := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw))
  have he := Real.arctan_tan ha.1 ha.2
  rw [Complex.tan_arg] at he
  rw [← he, abs_le, ← Real.arctan_one, ← Real.arctan_neg]
  exact ⟨Real.arctan_le_arctan_iff.mpr ((le_div_iff₀ hw).mpr (by linarith [(abs_le.mp hi).1])),
    Real.arctan_le_arctan_iff.mpr ((div_le_iff₀ hw).mpr (by linarith [(abs_le.mp hi).2]))⟩

theorem row_holomorphic (c h : ℝ) (hc : 1 ≤ c) (hh : 0 ≤ h) (hr : 17*h ≤ c)
    (s : ℂ) (n : ℕ) : DiffContOnCl ℂ (row c h s n) (ball 0 8) := by
  apply DifferentiableOn.diffContOnCl
  intro z hz
  have hc' : z ∈ closedBall (0:ℂ) 8 := closure_ball_subset_closedBall hz
  have hp := (rectangle c h hc hh hr z (by simpa using hc')).1
  apply DifferentiableAt.differentiableWithinAt
  unfold row
  apply DifferentiableAt.mul
  · exact DifferentiableAt.cpow_const (by fun_prop) (Complex.mem_slitPlane_iff.mpr (Or.inl hp))
  · fun_prop

theorem row_bound (c h : ℝ) (hc : 1 ≤ c) (hc' : c ≤ 64) (hh : 0 ≤ h) (hr : 17*h ≤ c)
    (s : ℂ) (hs₀ : 0 ≤ s.re) (hs₆ : s.re ≤ 6) (hs₂₆ : |s.im| ≤ 26)
    (n : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 8) : ‖row c h s n z‖ ≤ 96^6 * 3^21 := by
  let w : ℂ := (c:ℂ)+(h:ℂ)*z
  obtain ⟨hwr,hwi⟩ := rectangle c h hc hh hr z hz
  change 0 < w.re at hwr
  change |w.im| ≤ w.re at hwi
  have harg := arg_quarter w hwr hwi
  have hnorm : ‖w‖ ≤ 96 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (by linarith : 0 ≤ c),abs_of_nonneg hh]
    linarith [mul_le_mul_of_nonneg_left hz hh]
  have hpow : ‖w‖^s.re ≤ (96:ℝ)^6 := by
    calc _ ≤ (96:ℝ)^s.re := Real.rpow_le_rpow (norm_nonneg _) hnorm hs₀
         _ ≤ (96:ℝ)^(6:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hs₆
         _ = _ := by norm_num
  have hphase : Real.exp (-(w.arg*s.im)) ≤ (3:ℝ)^21 := by
    have h := mul_le_mul harg hs₂₆ (abs_nonneg _) (by positivity)
    rw [← abs_mul] at h
    calc
      _ ≤ Real.exp (21:ℝ) := Real.exp_le_exp.mpr (by linarith [Real.pi_lt_d2,(abs_le.mp h).1])
      _ = (Real.exp 1)^21 := by rw [Real.exp_one_pow]; norm_num
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  have hcp : ‖w^s‖ ≤ (96:ℝ)^6*3^21 := by
    refine (Complex.norm_cpow_le w s).trans ?_
    rw [div_eq_mul_inv,← Real.exp_neg]
    exact mul_le_mul hpow hphase (Real.exp_pos _).le (by positivity)
  have hexp : ‖Complex.exp (-(Real.pi:ℂ)*(n:ℂ)*w)‖ ≤ 1 := by
    rw [Complex.norm_exp,Real.exp_le_one_iff]
    simp only [Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.natCast_re,Complex.natCast_im,
      zero_mul,mul_zero,neg_zero,sub_zero,zero_add]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr Real.pi_pos.le) (Nat.cast_nonneg n)) hwr.le
  change ‖w^s * Complex.exp (-(Real.pi:ℂ)*(n:ℂ)*w)‖ ≤ _
  rw [norm_mul]
  simpa using mul_le_mul hcp hexp (norm_nonneg _) (by positivity : (0:ℝ) ≤ 96^6*3^21)

theorem row_panel (c h : ℝ) (hc : 1 ≤ c) (hc' : c ≤ 64) (hh : 0 ≤ h) (hr : 17*h ≤ c)
    (s : ℂ) (hs₀ : 0 ≤ s.re) (hs₆ : s.re ≤ 6) (hs₂₆ : |s.im| ≤ 26)
    (n d : ℕ) :
    ‖(h:ℂ)*(∫ x in (-1:ℝ)..1, row c h s n x) -
      (h:ℂ)*panel (coeff (row c h s n)) d‖ ≤ 2*h*(96^6*3^21)/(7*8^d) := by
  apply error_panel _ (row_holomorphic c h hc hh hr s n) _ (by positivity) _ d h hh
  intro z hz
  apply row_bound c h hc hc' hh hr s hs₀ hs₆ hs₂₆ n
  simpa using (mem_sphere_iff_norm.mp hz).le

/-- The same error on the original integration interval in the radial variable. -/
theorem physical_panel (c h : ℝ) (hc : 1 ≤ c) (hc' : c ≤ 64) (hh : 0 ≤ h)
    (hr : 17*h ≤ c) (s : ℂ) (hs₀ : 0 ≤ s.re) (hs₆ : s.re ≤ 6) (hs₂₆ : |s.im| ≤ 26)
    (n d : ℕ) :
    ‖(∫ x in c-h..c+h, (x:ℂ)^s * Complex.exp (-(Real.pi:ℂ)*n*x)) -
      (h:ℂ)*panel (coeff (row c h s n)) d‖ ≤ 2*h*(96^6*3^21)/(7*8^d) := by
  have he := intervalIntegral.smul_integral_comp_add_mul
    (fun x : ℝ => (x:ℂ)^s * Complex.exp (-(Real.pi:ℂ)*n*x)) (a:= -1) (b:= 1) h c
  simp only [Complex.real_smul,Complex.ofReal_add,Complex.ofReal_mul,mul_one,mul_neg_one,
    ← sub_eq_add_neg] at he
  rw [← he]
  exact row_panel c h hc hc' hh hr s hs₀ hs₆ hs₂₆ n d
end A263979Quadrature
end

/- GaussianQuadratureODE -/
section


namespace A263979Quadrature

open Complex Set Filter
open scoped Topology
noncomputable section

private theorem analytic_deriv {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) (k : ℕ) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k+1) f z) z := by
  rw [iteratedDeriv_succ,iteratedDeriv_eq_iterate]
  exact ((hf.iterated_deriv k).differentiableAt).hasDerivAt

private theorem deriv_recurrence {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (δ a b : ℂ)
    (he : ∀ z ∈ U, (1+δ*z)*deriv f z = (a-b*z)*f z) :
    ∀ (k : ℕ) (z : ℂ), z ∈ U →
      (1+δ*z)*iteratedDeriv (k+2) f z =
        (a-b*z-(k+1:ℕ)*δ)*iteratedDeriv (k+1) f z -
          (k+1:ℕ)*b*iteratedDeriv k f z := by
  have dA (z : ℂ) : HasDerivAt (fun z : ℂ => 1+δ*z) δ z := by
    simpa using ((hasDerivAt_id z).const_mul δ).const_add 1
  have dB (z : ℂ) : HasDerivAt (fun z : ℂ => a-b*z) (-b) z := by
    simpa using ((hasDerivAt_id z).const_mul b).const_sub a
  intro k
  induction k with
  | zero =>
    intro z hz
    have eqn : (fun w => (1+δ*w)*iteratedDeriv 1 f w) =ᶠ[𝓝 z] (fun w => (a-b*w)*iteratedDeriv 0 f w) := by
      filter_upwards [hU.mem_nhds hz] with w hw
      simpa only [iteratedDeriv_one,iteratedDeriv_zero] using he w hw
    have dd := ((dA z).mul (analytic_deriv (hf z hz) 1)).unique
      (((dB z).mul (analytic_deriv (hf z hz) 0)).congr_of_eventuallyEq eqn)
    norm_num only [Nat.cast_one,Nat.reduceAdd] at dd ⊢
    linear_combination dd
  | succ k ih =>
    intro z hz
    have eqn : (fun w => (1+δ*w)*iteratedDeriv (k+2) f w) =ᶠ[𝓝 z]
        (fun w => (a-b*w-(k+1:ℕ)*δ)*iteratedDeriv (k+1) f w -
          (k+1:ℕ)*b*iteratedDeriv k f w) := by
      filter_upwards [hU.mem_nhds hz] with w hw using ih w hw
    have dC := (dB z).sub_const ((k+1:ℕ)*δ)
    have dd := ((dA z).mul (analytic_deriv (hf z hz) (k+2))).unique
      (((dC.mul (analytic_deriv (hf z hz) (k+1))).sub
        ((analytic_deriv (hf z hz) k).const_mul ((k+1:ℕ)*b))).congr_of_eventuallyEq eqn)
    push_cast at dd ⊢
    linear_combination dd

/-- For a linear differential equation with affine coefficients, the second and later
Taylor coefficients have a two-term recursion. -/
theorem coeff_ode {U : Set ℂ} (hU : IsOpen U) (h₀ : (0:ℂ) ∈ U) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (δ a b : ℂ)
    (he : ∀ z ∈ U, (1+δ*z)*deriv f z = (a-b*z)*f z) :
    coeff f 1 = a * coeff f 0 ∧
      ∀ k : ℕ, (k+2:ℕ)*coeff f (k+2) =
        (a-(k+1:ℕ)*δ)*coeff f (k+1) - b*coeff f k := by
  constructor
  · simpa [coeff] using he 0 h₀
  · intro k
    have hh := deriv_recurrence hU hf δ a b he k 0 h₀
    simp only [mul_zero,add_zero,sub_zero,one_mul] at hh
    simp only [coeff,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at *
    have hfac : (k.factorial:ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    have hs : (k:ℂ)+1 ≠ 0 := by exact_mod_cast k.succ_ne_zero
    have ht : (k:ℂ)+2 ≠ 0 := by exact_mod_cast k.succ.succ_ne_zero
    rw [hh]
    field_simp [show (k:ℂ)+1+1=(k:ℂ)+2 by ring,hfac,hs,ht]
    ring

/-- The actual midpoint panel for a Mellin atom satisfies the recurrence used
in integer quadrature. The variable is scaled to the interval [-1,1]. -/
theorem mellin_row_coeff (c h : ℝ) (hc : 0<c) (s lam : ℂ) :
    let f := fun z : ℂ => ((c:ℂ)+(h:ℂ)*z)^s * exp (-lam*((c:ℂ)+(h:ℂ)*z))
    let δ := (h:ℂ)/(c:ℂ)
    let ξ := lam*(h:ℂ)
    coeff f 0 = (c:ℂ)^s * exp (-lam*c) ∧
    coeff f 1 = (s*δ-ξ)*coeff f 0 ∧
      ∀ k : ℕ, (k+2:ℕ)*coeff f (k+2) =
        (s*δ-ξ-(k+1:ℕ)*δ)*coeff f (k+1) - (ξ*δ)*coeff f k := by
  dsimp only
  let g := fun z : ℂ => (c:ℂ)+(h:ℂ)*z
  let U := g ⁻¹' Complex.slitPlane
  have hg (z : ℂ) : AnalyticAt ℂ g z := by dsimp [g]; fun_prop
  have gd (z : ℂ) : HasDerivAt g (h:ℂ) z := by
    simpa [g] using ((hasDerivAt_id z).const_mul (h:ℂ)).const_add (c:ℂ)
  have Uopen : IsOpen U := Complex.isOpen_slitPlane.preimage (by dsimp [g]; fun_prop)
  have Uzero : (0:ℂ) ∈ U := by simpa [U,g] using hc
  let f := fun z : ℂ => (g z)^s * exp (-lam*g z)
  have hf : AnalyticOnNhd ℂ f U := by
    intro z hz
    exact ((hg z).cpow analyticAt_const hz).mul ((analyticAt_const.mul (hg z)).cexp)
  have ode (z : ℂ) (hz : z ∈ U) :
      (1+(h:ℂ)/(c:ℂ)*z)*deriv f z =
      (s*((h:ℂ)/(c:ℂ))-lam*h - lam*h*((h:ℂ)/(c:ℂ))*z)*f z := by
    have H := ((gd z).cpow_const (c:=s) hz).mul (((gd z).const_mul (-lam)).cexp)
    have H' := H.deriv
    change deriv f z = _ at H'
    rw [H',Complex.cpow_sub _ _ (Complex.slitPlane_ne_zero hz),Complex.cpow_one]
    have G : g z ≠ 0 := Complex.slitPlane_ne_zero hz
    have C : (c:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
    change _ = _ * ((g z)^s * exp (-lam*g z))
    field_simp [G,C]
    dsimp only [g]
    ring
  exact ⟨by simp [coeff], coeff_ode Uopen Uzero hf _ _ _ ode⟩

theorem row_coeff (c h : ℝ) (hc : 0<c) (s : ℂ) (n : ℕ) :
    let δ := (h:ℂ)/(c:ℂ)
    let ξ := (Real.pi:ℂ)*n*h
    coeff (row c h s n) 0 = (c:ℂ)^s * exp (-(Real.pi:ℂ)*n*c) ∧
    coeff (row c h s n) 1 = (s*δ-ξ)*coeff (row c h s n) 0 ∧
      ∀ k : ℕ, (k+2:ℕ)*coeff (row c h s n) (k+2) =
        (s*δ-ξ-(k+1:ℕ)*δ)*coeff (row c h s n) (k+1) - (ξ*δ)*coeff (row c h s n) k := by
  unfold row
  simpa only [neg_mul] using mellin_row_coeff c h hc s ((Real.pi:ℂ)*n)
end
end A263979Quadrature
end

/- GaussianFixedRow -/
section


namespace A263979Fixed

open Finset A263979Quadrature

structure RowState where
  prev : Ball
  cur : Ball
  total : Ball
  linear : Ball
  deriving DecidableEq, Repr

def rowStep (delta prevmul : Ball) (k : ℕ) (st : RowState) : RowState :=
  let nxt := divide (add (mul st.linear st.cur) (mul prevmul st.prev)) (k+1)
  let total := if (k+1)%2=0 then add st.total (divide nxt (k+2)) else st.total
  ⟨st.cur,nxt,total,add st.linear (neg delta)⟩

def rowRun (v0 linear delta prevmul : Ball) : ℕ → RowState
  | 0 => ⟨rat 0,v0,v0,linear⟩
  | k+1 => rowStep delta prevmul k (rowRun v0 linear delta prevmul k)

def previous (A : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | k+1 => A k

noncomputable def evenSum (A : ℕ → ℂ) (k : ℕ) : ℂ :=
  ∑ i ∈ range (k+1), if Even i then A i/(i+1:ℕ) else 0

theorem evenSum_succ (A : ℕ → ℂ) (k : ℕ) :
    evenSum A (k+1) = evenSum A k +
      if (k+1)%2=0 then A (k+1)/(k+2:ℕ) else 0 := by
  simp only [evenSum,sum_range_succ (n:=k+1),Nat.even_iff]

theorem panel_eq (A : ℕ → ℂ) (k : ℕ) : panel A k = 2*evenSum A k := by
  unfold panel evenSum
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  split_ifs <;> ring

structure RowValid (A : ℕ → ℂ) (l δ : ℂ) (st : RowState) (k : ℕ) : Prop where
  prev : Valid st.prev (previous A k)
  cur : Valid st.cur (A k)
  total : Valid st.total (evenSum A k)
  linear : Valid st.linear (l-(k:ℂ)*δ)

theorem rowRun_valid (A : ℕ → ℂ) (l δ b : ℂ) (v0 linear delta prevmul : Ball)
    (hv0 : Valid v0 (A 0)) (hl : Valid linear l) (hδ : Valid delta δ) (hb : Valid prevmul b)
    (hrec : ∀ k : ℕ, (k+1:ℕ)*A (k+1) = (l-(k:ℂ)*δ)*A k + b*previous A k)
    (k : ℕ) : RowValid A l δ (rowRun v0 linear delta prevmul k) k := by
  induction k with
  | zero =>
    refine ⟨?_,hv0,?_,?_⟩
    · simpa [rowRun,previous] using rat_valid 0
    · simpa [rowRun,evenSum] using hv0
    · simpa [rowRun] using hl
  | succ k ih =>
    let st := rowRun v0 linear delta prevmul k
    let nxt := divide (add (mul st.linear st.cur) (mul prevmul st.prev)) (k+1)
    have hn : Valid nxt (A (k+1)) := by
      have h := divide_valid (add_valid (mul_valid ih.linear ih.cur) (mul_valid hb ih.prev))
        (k+1) (by positivity)
      rw [← hrec k] at h
      simpa [nxt,st,Nat.cast_succ,show (k:ℂ)+1 ≠ 0 by exact_mod_cast k.succ_ne_zero] using h
    refine ⟨ih.cur,hn,?_,?_⟩
    · change Valid (if (k+1)%2=0 then add st.total (divide nxt (k+2)) else st.total) _
      rw [evenSum_succ]
      by_cases hk : (k+1)%2=0
      · simp only [if_pos hk]
        have h := add_valid ih.total (divide_valid hn (k+2) (by positivity))
        simpa only [Nat.cast_add,Nat.cast_ofNat,Int.cast_add,Int.cast_ofNat,Int.cast_natCast]
          using h
      · simpa [hk] using ih.total
    · have h := add_valid ih.linear (neg_valid hδ)
      change Valid (add st.linear (neg delta)) (l - ((k+1:ℕ):ℂ)*δ)
      rw [Nat.cast_add_one,show l-((k:ℂ)+1)*δ = (l-(k:ℂ)*δ) + -δ by ring]
      exact h

/-- The exact fixed-point loop for one Taylor panel, with its midpoint, two ODE
coefficients and panel-width ratio as input balls. -/
theorem rowSum_valid (c h : ℝ) (hc : 0<c) (s : ℂ) (n d : ℕ)
    (v0 linear delta prevmul : Ball)
    (hv0 : Valid v0 ((c:ℂ)^s * Complex.exp (-(Real.pi:ℂ)*n*c)))
    (hδ : Valid delta ((h:ℂ)/(c:ℂ)))
    (hl : Valid linear (s*((h:ℂ)/(c:ℂ))-(Real.pi:ℂ)*n*h))
    (hb : Valid prevmul (-(((Real.pi:ℂ)*n*h)*((h:ℂ)/(c:ℂ))))) :
    Valid (rowRun v0 linear delta prevmul d).total
      (evenSum (coeff (row c h s n)) d) := by
  let A := coeff (row c h s n)
  let δ := (h:ℂ)/(c:ℂ)
  let ξ := (Real.pi:ℂ)*n*h
  obtain ⟨hzero,hone,hrec⟩ := row_coeff c h hc s n
  have hv : Valid v0 (A 0) := by simpa [A,hzero] using hv0
  have hr (k : ℕ) : (k+1:ℕ)*A (k+1) = (s*δ-ξ-(k:ℂ)*δ)*A k + (-(ξ*δ))*previous A k := by
    cases k with
    | zero => simpa [A,δ,ξ,previous] using hone
    | succ k =>
      simpa only [A,δ,ξ,previous,Nat.succ_eq_add_one,neg_mul,sub_eq_add_neg] using hrec k
  exact (rowRun_valid A (s*δ-ξ) δ (-(ξ*δ)) v0 linear delta prevmul hv hl hδ hb hr d).total

/-- Multiplying the computed even sum by the physical panel width encloses
the actual integrated Taylor polynomial in the source normalization. -/
theorem physicalRow_valid (c h : ℝ) (hc : 0<c) (s : ℂ) (n d : ℕ)
    (v0 linear delta prevmul width : Ball)
    (hv0 : Valid v0 ((c:ℂ)^s * Complex.exp (-(Real.pi:ℂ)*n*c)))
    (hδ : Valid delta ((h:ℂ)/(c:ℂ)))
    (hl : Valid linear (s*((h:ℂ)/(c:ℂ))-(Real.pi:ℂ)*n*h))
    (hb : Valid prevmul (-(((Real.pi:ℂ)*n*h)*((h:ℂ)/(c:ℂ)))))
    (hw : Valid width (2*(h:ℂ))) :
    Valid (mul width (rowRun v0 linear delta prevmul d).total)
      ((h:ℂ)*panel (coeff (row c h s n)) d) := by
  rw [panel_eq]
  simpa only [mul_assoc,mul_left_comm] using
    mul_valid hw (rowSum_valid c h hc s n d v0 linear delta prevmul hv0 hδ hl hb)
end A263979Fixed
end

/- GaussianPanelParameters -/
section


namespace A263979Quadrature

open A263979Fixed

def iBall : Ball := ⟨0,S,0⟩

theorem iBall_valid : Valid iBall Complex.I := by
  have he : (S:ℂ)*Complex.I = center iBall := by
    apply Complex.ext <;> simp [center,iBall,Complex.mul_re,Complex.mul_im]
  unfold Valid
  rw [he,sub_self,L1_zero]
  simp [iBall]

def ratioBall (c h : ℚ) : Ball := rat (h/c)
def linearBall (c h α t : ℚ) (n : ℕ) : Ball :=
  add (add (rat (α*h/c)) (mul iBall (rat (t*h/c)))) (neg (mul piLiteral (rat (n*h))))
def previousBall (c h : ℚ) (n : ℕ) : Ball :=
  neg (mul (mul piLiteral (rat (n*h))) (ratioBall c h))

def exponent (α t : ℚ) : ℂ := (α:ℂ)+Complex.I*(t:ℂ)

def panelBall (v0 : Ball) (c h α t : ℚ) (n d : ℕ) : Ball :=
  mul (rat (2*h)) (rowRun v0 (linearBall c h α t n) (ratioBall c h) (previousBall c h n) d).total

theorem panelBall_valid (v0 : Ball) (c h α t : ℚ) (hc : 0<c) (n d : ℕ)
    (hv : Valid v0 ((c:ℂ)^(exponent α t) * Complex.exp (-(Real.pi:ℂ)*n*c))) :
    Valid (panelBall v0 c h α t n d)
      ((h:ℂ)*panel (coeff (row (c:ℝ) (h:ℝ) (exponent α t) n)) d) := by
  have hd : Valid (ratioBall c h) ((h:ℂ)/(c:ℂ)) := by
    simpa [ratioBall] using rat_valid (h/c)
  have hx : Valid (mul piLiteral (rat (n*h))) ((Real.pi:ℂ)*n*(h:ℂ)) := by
    simpa only [Rat.cast_mul,Rat.cast_natCast,mul_assoc] using
      mul_valid piLiteral_valid (rat_valid ((n:ℚ)*h))
  have hl : Valid (linearBall c h α t n)
      (exponent α t*((h:ℂ)/(c:ℂ))-(Real.pi:ℂ)*n*h) := by
    have hy := add_valid (add_valid (rat_valid (α*h/c)) (mul_valid iBall_valid (rat_valid (t*h/c))))
      (neg_valid hx)
    change Valid (linearBall c h α t n) _ at hy
    rw [show exponent α t * ((h:ℂ)/c)-(Real.pi:ℂ)*n*h =
      ((α*h/c:ℚ):ℂ)+Complex.I*((t*h/c:ℚ):ℂ) + -((Real.pi:ℂ)*n*h) by
        simp only [exponent,Rat.cast_div,Rat.cast_mul]; ring]
    exact hy
  have hb := neg_valid (mul_valid hx hd)
  have hw := rat_valid (2*h)
  have hc' : 0<(c:ℝ) := by exact_mod_cast hc
  unfold panelBall
  simpa only [Complex.ofReal_ratCast] using
    (physicalRow_valid (c:ℝ) (h:ℝ) hc' (exponent α t) n d v0 (linearBall c h α t n)
      (ratioBall c h) (previousBall c h n) (rat (2*h))
      (by simpa using hv) (by simpa using hd) (by simpa using hl)
      (by simpa [previousBall] using hb) (by simpa using hw))
end A263979Quadrature
end

/- GaussianThetaGenerator -/
section


namespace A263979Hecke

open Complex
open scoped Real
noncomputable section

/-- The one-coordinate Gaussian generating function with linear parameter b. -/
def thetaLine (t b : ℂ) : ℂ := jacobiTheta₂ (-I*b) (I*t)

/-- Coupling the two coordinates through b and ib generates harmonic powers of x+iy. -/
def thetaGenerator (t b : ℂ) : ℂ := thetaLine t b * thetaLine t (I*b)

def thetaGeneratorTerm (t b : ℂ) (v : ℤ×ℤ) : ℂ :=
  Complex.exp (-(Real.pi:ℂ)*t*((v.1:ℂ)^2+(v.2:ℂ)^2) +
    2*(Real.pi:ℂ)*b*((v.1:ℂ)+I*(v.2:ℂ)))

private def lineTerm (t b : ℂ) (n : ℤ) : ℂ := jacobiTheta₂_term n (-I*b) (I*t)

private theorem term_factors (t b : ℂ) (v : ℤ×ℤ) :
    thetaGeneratorTerm t b v = lineTerm t b v.1 * lineTerm t (I*b) v.2 := by
  unfold thetaGeneratorTerm lineTerm jacobiTheta₂_term
  rw [← Complex.exp_add]
  congr 1
  ring_nf
  simp [Complex.I_sq]
  ring

private theorem im_I_mul (t : ℂ) : (I*t).im = t.re := by simp [Complex.mul_im]

private theorem line_abs (t b : ℂ) (ht : 0 < t.re) :
    Summable fun n => ‖lineTerm t b n‖ :=
  ((summable_jacobiTheta₂_term_iff _ _).mpr (by rwa [im_I_mul])).norm

theorem thetaGenerator_tsum (t b : ℂ) (ht : 0 < t.re) :
    thetaGenerator t b = ∑' v : ℤ×ℤ, thetaGeneratorTerm t b v := by
  simpa only [thetaGenerator,thetaLine,jacobiTheta₂,lineTerm,term_factors] using
    tsum_mul_tsum_of_summable_norm (line_abs t b ht) (line_abs t (I*b) ht)

private theorem theta_uniform_on_ball (t : ℂ) (ht : 0<t.re) :
    HasSumUniformlyOn (fun v b => thetaGeneratorTerm t b v) (thetaGenerator t)
      (Metric.ball 0 1) := by
  let u (n : ℤ) := Real.exp (-Real.pi * (t.re * (n:ℝ)^2 - 2*1*|(n:ℝ)|))
  have hu : Summable u := by
    simpa [u] using summable_pow_mul_jacobiTheta₂_term_bound 1 ht 0
  have hsum := hu.mul_of_nonneg hu (fun n => (Real.exp_pos _).le) (fun n => (Real.exp_pos _).le)
  have hline (b : ℂ) (hb : ‖b‖ ≤ 1) (n : ℤ) : ‖lineTerm t b n‖ ≤ u n := by
    have hh : |(-I*b).im| ≤ 1 := (Complex.abs_im_le_norm _).trans (by simpa using hb)
    simpa only [lineTerm,u,Int.cast_abs] using norm_jacobiTheta₂_term_le ht hh
      (show t.re ≤ (I*t).im by rw [im_I_mul]) n
  apply HasSumUniformlyOn.congr_right (g := fun b => ∑' v, thetaGeneratorTerm t b v)
  · apply HasSumUniformlyOn.of_norm_le_summable hsum
    intro v b hb
    have hb' : ‖b‖ ≤ 1 := by simpa [Metric.mem_ball] using (le_of_lt hb : dist b 0 ≤ 1)
    rw [term_factors,norm_mul]
    exact mul_le_mul (hline b hb' v.1) (hline (I*b) (by simpa using hb') v.2) (norm_nonneg _)
      (Real.exp_pos _).le
  · exact fun b _ => (thetaGenerator_tsum t b ht).symm

/-- Locally uniform convergence of holomorphic sums can be differentiated any
finite number of times. This needs only a bound on the original summands. -/
private theorem locally_sum_derivatives {ι : Type*} {f : ι → ℂ → ℂ} {g : ℂ → ℂ}
    {U : Set ℂ} (hU : IsOpen U) (h : HasSumLocallyUniformlyOn f g U)
    (hf : ∀ i, Differentiable ℂ (f i)) (k : ℕ) :
    HasSumLocallyUniformlyOn (fun i => iteratedDeriv k (f i)) (iteratedDeriv k g) U := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have hd (i : ι) : Differentiable ℂ (iteratedDeriv k (f i)) :=
      ContDiff.differentiable_iteratedDeriv k ((hf i).contDiff (n := ⊤)) (by simp)
    have hs := (hasSumLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp ih).deriv
      (Filter.Eventually.of_forall fun S => (Differentiable.fun_sum (fun i _ => hd i)).differentiableOn) hU
    apply hasSumLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mpr
    simp only [iteratedDeriv_succ]
    convert! hs using 1
    funext S w
    exact (deriv_fun_sum (fun i _ => hd i w)).symm

private def frequency (v : ℤ×ℤ) : ℂ := 2*(Real.pi:ℂ)*((v.1:ℂ)+I*(v.2:ℂ))

private theorem theta_term_exp (t : ℂ) (v : ℤ×ℤ) :
    (fun b => thetaGeneratorTerm t b v) =
      fun b => thetaGeneratorTerm t 0 v * Complex.exp (frequency v*b) := by
  funext b
  unfold thetaGeneratorTerm frequency
  rw [← Complex.exp_add]
  congr 1
  ring

theorem thetaGenerator_coefficient (t : ℂ) (ht : 0<t.re) (k : ℕ) :
    HasSum (fun v : ℤ×ℤ => ((2*(Real.pi:ℂ))*((v.1:ℂ)+I*(v.2:ℂ)))^k *
      thetaGeneratorTerm t 0 v) (iteratedDeriv k (thetaGenerator t) 0) := by
  have hhol (v : ℤ×ℤ) : Differentiable ℂ (fun b => thetaGeneratorTerm t b v) := by
    rw [theta_term_exp]
    fun_prop
  have h := (locally_sum_derivatives Metric.isOpen_ball
    (theta_uniform_on_ball t ht).hasSumLocallyUniformlyOn hhol k).hasSum
    (x := (0:ℂ)) (Metric.mem_ball_self (by norm_num))
  convert! h using 1
  funext v
  rw [theta_term_exp,iteratedDeriv_const_mul_field,iteratedDeriv_cexp_const_mul]
  simp [frequency,mul_comm]

/-- The harmonic polynomial of degree k in the Gaussian theta series. -/
def harmonicTheta (k : ℕ) (t : ℂ) : ℂ :=
  ∑' v : ℤ×ℤ, ((v.1:ℂ)+I*(v.2:ℂ))^k * thetaGeneratorTerm t 0 v

theorem derivative_eq_harmonicTheta (t : ℂ) (ht : 0<t.re) (k : ℕ) :
    iteratedDeriv k (thetaGenerator t) 0 = (2*(Real.pi:ℂ))^k * harmonicTheta k t := by
  rw [←(thetaGenerator_coefficient t ht k).tsum_eq,harmonicTheta,←tsum_mul_left]
  exact tsum_congr fun v => by rw [mul_pow,mul_assoc]

theorem harmonicTheta_hasSum (t : ℂ) (ht : 0 < t.re) (k : ℕ) :
    HasSum (fun v : ℤ×ℤ => ((v.1:ℂ)+I*(v.2:ℂ))^k * thetaGeneratorTerm t 0 v)
      (harmonicTheta k t) := by
  have hp : ((2*(Real.pi:ℂ))^k) ≠ 0 := pow_ne_zero _ (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  have h := (thetaGenerator_coefficient t ht k).mul_left ((2*(Real.pi:ℂ))^k)⁻¹
  have hprod (w : ℂ) : (2*(Real.pi:ℂ)*w)^k = (2*(Real.pi:ℂ))^k*w^k := mul_pow _ _ _
  simpa only [derivative_eq_harmonicTheta t ht,hprod,←mul_assoc,inv_mul_cancel₀ hp,one_mul]
    using h

theorem harmonicTheta_abs (t : ℂ) (ht : 0 < t.re) (k : ℕ) :
    Summable fun v : ℤ×ℤ => ‖((v.1:ℂ)+I*(v.2:ℂ))^k * thetaGeneratorTerm t 0 v‖ :=
  (harmonicTheta_hasSum t ht k).summable.norm
end
end A263979Hecke
end

/- GaussianThetaDecay -/
section


namespace A263979Hecke

open Complex MeasureTheory Filter Asymptotics
open scoped Topology

noncomputable section

private def weightedTerm (k : ℕ) (v : ℤ×ℤ) (t : ℝ) : ℂ :=
  ((v.1:ℂ) + I*(v.2:ℂ))^k * thetaGeneratorTerm (t:ℂ) 0 v

private def radiusSq (v : ℤ×ℤ) : ℝ := (v.1:ℝ)^2+(v.2:ℝ)^2

private theorem norm_weightedTerm (k : ℕ) (v : ℤ×ℤ) (t : ℝ) :
    ‖weightedTerm k v t‖ = ‖((v.1:ℂ)+I*(v.2:ℂ))^k‖*Real.exp (-Real.pi*t*radiusSq v) := by
  have e : thetaGeneratorTerm (t:ℂ) 0 v = (Real.exp (-Real.pi*t*radiusSq v):ℂ) := by
    simp [thetaGeneratorTerm, radiusSq, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_add,
      Complex.ofReal_neg, Complex.ofReal_pow]
  rw [weightedTerm, norm_mul, e, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

private theorem sum_weighted (k : ℕ) (t : ℝ) (ht : 0 < t) :
    Summable fun v => ‖weightedTerm k v t‖ := harmonicTheta_abs (t:ℂ) ht k

/-- The sum of the absolute values of the degree-k harmonic Gaussian at time one. -/
def harmonicThetaMass (k : ℕ) : ℝ := ∑' v : ℤ×ℤ, ‖weightedTerm k v 1‖

/-- Absolute exponential decay for every positive harmonic degree. The origin term
vanishes, and every remaining Gaussian lattice vector has squared norm at least one. -/
theorem harmonicTheta_decay (k : ℕ) (hk : 0 < k) (t : ℝ) (ht : 1 ≤ t) :
    ‖harmonicTheta k (t:ℂ)‖ ≤ harmonicThetaMass k*Real.exp (-Real.pi*(t-1)) := by
  have hsum := sum_weighted k t (by linarith)
  have hbase := sum_weighted k 1 (by norm_num)
  have hmajor (v : ℤ×ℤ) :
      ‖weightedTerm k v t‖ ≤ ‖weightedTerm k v 1‖ * Real.exp (-Real.pi*(t-1)) := by
    by_cases hv : v.1 = 0 ∧ v.2 = 0
    · simp [weightedTerm,hv.1,hv.2,zero_pow hk.ne']
    have hp : (0:ℤ) < v.1^2+v.2^2 := by
      by_contra! H
      have h1 := sq_nonneg v.1
      have h2 := sq_nonneg v.2
      exact hv ⟨by nlinarith,by nlinarith⟩
    have hr : 1 ≤ radiusSq v := by
      dsimp [radiusSq]
      exact_mod_cast (show (1:ℤ)≤v.1^2+v.2^2 by omega)
    rw [norm_weightedTerm,norm_weightedTerm,mul_one,mul_assoc (‖_‖:ℝ) (Real.exp _) (Real.exp _),←Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr ht)) (sub_nonneg.mpr hr)]
  calc
    ‖harmonicTheta k (t:ℂ)‖ ≤ ∑' v, ‖weightedTerm k v t‖ := norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' v, ‖weightedTerm k v 1‖ * Real.exp (-Real.pi*(t-1)) :=
      hsum.tsum_le_tsum hmajor (hbase.mul_right _)
    _ = _ := tsum_mul_right

private theorem harmonicTheta_continuousOn_Ici (k : ℕ) (a : ℝ) (ha : 0 < a) :
    ContinuousOn (fun t : ℝ => harmonicTheta k (t:ℂ)) (Set.Ici a) := by
  change ContinuousOn (fun t : ℝ => ∑' v, weightedTerm k v t) _
  apply continuousOn_tsum (u := fun v => ‖weightedTerm k v a‖)
  · intro v
    unfold weightedTerm thetaGeneratorTerm
    fun_prop
  · exact sum_weighted k a ha
  · intro v t ht
    rw [norm_weightedTerm,norm_weightedTerm]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    have hR : 0 ≤ radiusSq v := by unfold radiusSq; positivity
    have hta : 0 ≤ t-a := sub_nonneg.mpr ht
    nlinarith only [mul_nonneg (mul_nonneg Real.pi_pos.le hta) hR]

theorem harmonicTheta_continuousOn (k : ℕ) :
    ContinuousOn (fun t : ℝ => harmonicTheta k (t:ℂ)) (Set.Ioi 0) := by
  intro t ht
  have hp : 0<t := ht
  have hnear : t/2 < t := by linarith
  exact (((harmonicTheta_continuousOn_Ici k (t/2) (by linarith)) t hnear.le).continuousAt
    (Ici_mem_nhds hnear)).continuousWithinAt
end
end A263979Hecke
end

/- GaussianCompletedGrowth -/
section


namespace A263979Hecke

open Complex MeasureTheory Real Set Filter
open scoped Topology

noncomputable section

/-- The theta series on the upper half of the Mellin integral. -/
def thetaUpper (j : ℕ) : ℝ → ℂ :=
  (Ioi (1:ℝ)).indicator (fun t => harmonicTheta (4*j) (t:ℂ))

/-- One gamma majorant gives both convergence and a uniform bound in Im w. -/
theorem mellin_thetaUpper_bound (j : ℕ) (hj : 0<j) (w : ℂ) (B : ℝ) (hB : 0 < B)
    (hw : w.re ≤ B) : MellinConvergent (thetaUpper j) w ∧
    ‖mellin (thetaUpper j) w‖ ≤ (harmonicThetaMass (4*j)*Real.exp 1)*Real.Gamma B := by
  let C := harmonicThetaMass (4*j)*Real.exp 1
  have hM : 0 ≤ harmonicThetaMass (4*j) := by unfold harmonicThetaMass; exact tsum_nonneg fun _ => norm_nonneg _
  have hC : 0 ≤ C := mul_nonneg hM (Real.exp_pos _).le
  let F (t : ℝ) := (t:ℂ)^(w-1) • thetaUpper j t
  let G (t : ℝ) := C*(Real.exp (-t)*t^(B-1))
  have hg : IntegrableOn G (Ioi 0) := (Real.GammaIntegral_convergent hB).const_mul C
  have hm : AEStronglyMeasurable F (volume.restrict (Ioi 0)) := by
    change AEStronglyMeasurable ((fun t : ℝ => (t:ℂ)^(w-1)) • thetaUpper j) _
    apply AEStronglyMeasurable.smul
    · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
      apply continuousOn_of_forall_continuousAt
      intro t ht
      exact continuousAt_ofReal_cpow_const _ _ (Or.inr (ne_of_gt ht))
    · exact ((harmonicTheta_continuousOn (4*j)).aestronglyMeasurable measurableSet_Ioi).indicator measurableSet_Ioi
  have hb : ∀ᵐ t ∂volume.restrict (Ioi 0), ‖F t‖ ≤ G t := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t (ht : 0<t)
    by_cases h1 : 1<t
    · have ha := harmonicTheta_decay (4*j) (by omega) t h1.le
      have he : Real.exp (-Real.pi*(t-1)) ≤ Real.exp 1 * Real.exp (-t) := by
        rw [←Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith only [mul_nonneg (show 0 ≤ Real.pi-1 by linarith [Real.pi_gt_three]) (sub_nonneg.mpr h1.le)]
      have hpow := Real.rpow_le_rpow_of_exponent_le h1.le (show w.re-1 ≤ B-1 by linarith)
      simp only [F,thetaUpper,Set.indicator_of_mem (Set.mem_Ioi.mpr h1),norm_smul,
        Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re,Complex.one_re,G]
      have bound := mul_le_mul hpow (ha.trans (mul_le_mul_of_nonneg_left he hM))
        (norm_nonneg _) (Real.rpow_nonneg ht.le _)
      dsimp only [C]
      linarith only [bound]
    · simp only [F,thetaUpper,Set.indicator_of_notMem (Set.notMem_Ioi.mpr (le_of_not_gt h1)),smul_zero,norm_zero,G]
      exact mul_nonneg hC (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht.le _))
  constructor
  · exact hg.mono' hm hb
  · calc ‖mellin (thetaUpper j) w‖ ≤ ∫ t in Ioi (0:ℝ), G t := norm_integral_le_of_norm_le hg hb
         _ = _ := by rw [Real.Gamma_eq_integral hB,←integral_const_mul]
end
end A263979Hecke
end

/- GaussianKnownBrackets -/
section


namespace A263979Known

open Complex Set A263979Hecke
open scoped ComplexConjugate
noncomputable section

/-- Right endpoints in thousandths, one row for each of the three angular modes. -/
def upperMillis : Fin 3 → Fin 10 → ℕ := ![
  ![7536,9949,12103,15195,16763,18555,19806,21524,23796,25106],
  ![4118,7400,11249,12785,15075,16129,19092,20439,22219,23550],
  ![1727,6448,9100,10654,13324,15752,17514,18515,20568,21742]]

def left (m : Fin 3) (i : Fin 10) : ℝ := ((upperMillis m i:ℝ)-1)/1000
def right (m : Fin 3) (i : Fin 10) : ℝ := (upperMillis m i:ℝ)/1000

/-- These are the thirty endpoint sign tests needed from a numerical certificate. -/
def SignChecks (m : Fin 3) : Prop :=
  ∀ i : Fin 10,
    (mellin (thetaUpper (m.val+1)) ((1/2:ℂ)+(left m i:ℂ)*I+(2*(m.val+1):ℕ))).re *
    (mellin (thetaUpper (m.val+1)) ((1/2:ℂ)+(right m i:ℂ)*I+(2*(m.val+1):ℕ))).re < 0
end
end A263979Known
end

/- GaussianEndpointCenter -/
section


namespace A263979Quadrature

open A263979Fixed

def heightQ (m : Fin 3) (i : Fin 10) (upper : Bool) : ℚ :=
  ((A263979Known.upperMillis m i:ℚ) - (if upper then 0 else 1))/1000

theorem heightQ_left (m : Fin 3) (i : Fin 10) :
    (heightQ m i false:ℝ) = A263979Known.left m i := by simp [heightQ,A263979Known.left]

theorem heightQ_right (m : Fin 3) (i : Fin 10) :
    (heightQ m i true:ℝ) = A263979Known.right m i := by simp [heightQ,A263979Known.right]

def logIndex (k : ℕ) : Fin 9 := ⟨k%8+1,by omega⟩

def panelLogBall (k : ℕ) : Ball :=
  add (scale (logLiteral 0) (k/8:ℕ)) (logLiteral (logIndex k))

theorem panelLogBall_valid (k : ℕ) :
    Valid (panelLogBall k) (Real.log (panelCenter k:ℝ):ℂ) := by
  have tab : ∀ i : Fin 8, mantissa i.succ = (17+2*(i.val:ℚ))/16 := by decide +kernel
  have hr : ∀ i : Fin 9, 1 ≤ mantissa i ∧ mantissa i ≤ 2 := by decide +kernel
  have hindex : mantissa (logIndex k) = (17+2*((k%8:ℕ):ℚ))/16 := tab ⟨k%8,by omega⟩
  have hcenter : panelCenter k = (2:ℚ)^(k/8)*mantissa (logIndex k) := by
    rw [panelCenter_dyadic,hindex]
    ring
  have hb : panelLogBall k = logMidBall (k/8) (mantissa (logIndex k)) := by
    unfold panelLogBall logMidBall
    rw [logLiteral_eq,logLiteral_eq,show mantissa 0=2 by decide]
  rw [hb,hcenter,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat]
  exact logMidBall_valid _ _ (hr _).1 (hr _).2

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
theorem endpoint_phaseTests : ∀ (m : Fin 3) (i : Fin 10) (upper : Bool) (k : Fin 48),
    phaseTest (heightQ m i upper) (panelLogBall k) := by decide +kernel

def endpointV0 (m : Fin 3) (i : Fin 10) (upper : Bool) (n k : ℕ) : Ball :=
  v0Ball (m.val+1) n (panelCenter k) (heightQ m i upper) (panelPowerIndex 1 k) (panelLogBall k)

theorem endpointV0_valid (m : Fin 3) (i : Fin 10) (upper : Bool) (n k : ℕ) (hk : k<48) :
    Valid (endpointV0 m i upper n k)
      ((panelCenter k:ℂ)^(exponent (((2*(m.val+1):ℕ):ℚ)-1/2) (heightQ m i upper)) *
        Complex.exp (-(Real.pi:ℂ)*n*(panelCenter k:ℂ))) := by
  have hc : 0<panelCenter k := lt_of_lt_of_le (by norm_num) (panel_bounds k hk).1
  have hm : (panelPowerIndex 1 k:ℚ) = 16*panelCenter k := by simpa using panelPowerIndex_cast 1 k
  have h := v0Ball_valid (m.val+1) n (panelCenter k) (heightQ m i upper) (panelPowerIndex 1 k)
    (panelLogBall k) hc hm (panelLogBall_valid k) (endpoint_phaseTests m i upper ⟨k,hk⟩)
  have hs : exponent (((2*(m.val+1):ℕ):ℚ)-1/2) (heightQ m i upper) =
      (⟨((2*(m.val+1):ℕ):ℝ)-1/2,(heightQ m i upper:ℝ)⟩:ℂ) := by
    apply Complex.ext <;> simp [exponent,Complex.mul_re,Complex.mul_im]
  rw [hs]
  exact h
end A263979Quadrature
end

/- GaussianEndpointArithmetic -/
section


namespace A263979Quadrature

open A263979Fixed Finset

def zeroBall : Ball := ⟨0,0,0⟩

theorem zeroBall_valid : Valid zeroBall 0 := by simp [Valid,zeroBall,L1,center]

def sumBallRange (f : ℕ → Ball) : ℕ → Ball
  | 0 => zeroBall
  | k+1 => add (sumBallRange f k) (f k)

theorem sumBallRange_valid (f : ℕ → Ball) (g : ℕ → ℂ) (N : ℕ)
    (hv : ∀ k<N, Valid (f k) (g k)) :
    Valid (sumBallRange f N) (∑ k ∈ range N, g k) := by
  induction N with
  | zero => simpa [sumBallRange] using zeroBall_valid
  | succ k ih =>
    rw [sum_range_succ]
    exact add_valid (ih (fun i hi => hv i (by omega))) (hv k (by omega))

def finiteWeight (m : Fin 3) : Fin 61 → ℤ :=
  (![![0,4,-16,0,64,-56,0,0,-256,324,224,0,0,-952,0,0,1024,1288,-1296,0,-896,0,0,0,0,-1716,3808,0,0,328,0,0,-4096,0,-5152,0,5184,8648,0,0,3584,-12152,0,0,0,-4536,0,0,0,9604,6864,0,-15232,9928,0,0,0,0,-1312,0,0],
    ![0,4,64,0,1024,-4216,0,0,16384,26244,-67456,0,0,-1912,0,0,262144,-253432,419904,0,-1079296,0,0,0,0,2881164,-30592,0,0,-5631352,0,0,4194304,0,-4054912,0,6718464,3703688,0,0,-17268736,14311688,0,0,0,-27661176,0,0,0,23059204,46098624,0,-489472,-38482552,0,0,0,0,-90101632,0,0],
    ![0,4,-256,0,16384,94024,0,0,-1048576,2125764,-6017536,0,0,27645128,0,0,67108864,-189180152,-136048896,0,385122304,0,0,0,0,1233565644,-1769288192,0,0,-693759032,0,0,-4294967296,0,12107529728,0,8707129344,-8200370872,0,0,-24647827456,-9140260472,0,0,0,49968208584,0,0,0,55365148804,-78948201216,0,113234444288,-173850389432,0,0,0,0,44400578048,0,0]] : Fin 3 → Fin 61 → ℤ) m

def weightTable (m : Fin 3) (n : ℕ) : ℤ := if hn : n<61 then finiteWeight m ⟨n,hn⟩ else 0

def sampleBall (m : Fin 3) (milli n k : ℕ) : Ball :=
  let t := (milli:ℚ)/1000
  let α := ((2*(m.val+1):ℕ):ℚ)-1/2
  let v0 := v0Ball (m.val+1) n (panelCenter k) t (panelPowerIndex 1 k) (panelLogBall k)
  panelBall v0 (panelCenter k) (panelHalf k) α t n 72

def endpointSum (m : Fin 3) (milli : ℕ) : Ball :=
  sumBallRange (fun n =>
    let w := weightTable m n
    if w=0 then zeroBall else scale (sumBallRange (fun k =>
      if (n:ℚ)*panelLower k<64 then sampleBall m milli n k else zeroBall) 48) w) 61

def endpointMilli (m : Fin 3) (i : Fin 10) (upper : Bool) : ℕ :=
  A263979Known.upperMillis m i - (if upper then 0 else 1)

theorem endpointMilli_cast (m : Fin 3) (i : Fin 10) (upper : Bool) :
    ((endpointMilli m i upper:ℕ):ℚ)/1000 = heightQ m i upper := by
  have h : ∀ m : Fin 3, ∀ i : Fin 10, 1 ≤ A263979Known.upperMillis m i := by decide +kernel
  cases upper <;> simp [endpointMilli,heightQ,Nat.cast_sub (h m i)]

def guardUnits : ℤ := ceilDiv S (10^29)

def positiveEndpoint (i : Fin 10) (upper : Bool) : Bool := (i.val%2==0) != upper

def endpointGuard (m : Fin 3) (i : Fin 10) (upper : Bool) : Prop :=
  let a := endpointSum m (endpointMilli m i upper)
  if positiveEndpoint i upper then a.r+guardUnits < a.x else a.r+guardUnits < -a.x
end A263979Quadrature
end

/- GaussianThetaTail -/
section


namespace A263979Hecke

open Complex Finset MeasureTheory Set
open scoped Real

def squareNorm (v : ℤ×ℤ) : ℝ := (v.1:ℝ)^2+(v.2:ℝ)^2

noncomputable def finiteTheta (j : ℕ) (cells : Finset (ℤ×ℤ)) (x : ℝ) : ℂ :=
  ∑ v ∈ cells, ((v.1:ℂ)+Complex.I*(v.2:ℂ))^(4*j) *
    (Real.exp (-Real.pi*x*squareNorm v):ℂ)

private theorem series_term_eq (x : ℝ) (v : ℤ×ℤ) :
    thetaGeneratorTerm (x:ℂ) 0 v = (Real.exp (-Real.pi*x*squareNorm v):ℂ) := by
  simp [thetaGeneratorTerm,squareNorm,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_add,
    Complex.ofReal_neg,Complex.ofReal_pow]

private theorem norm_lattice_power (j : ℕ) (v : ℤ×ℤ) :
    ‖((v.1:ℂ)+Complex.I*(v.2:ℂ))^(4*j)‖ = squareNorm v ^ (2*j) := by
  rw [norm_pow,show 4*j=2*(2*j) by ring,pow_mul,Complex.sq_norm,Complex.normSq_apply]
  simp [squareNorm,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,pow_two]

private noncomputable def geomOnInt (z : ℤ) : ℝ := (1/2)^z.natAbs

private theorem geomOnInt_summable : Summable geomOnInt := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa [geomOnInt] using
    (summable_geometric_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num : (1/2:ℝ)<1))

private theorem geomOnInt_sum : (∑' z : ℤ, geomOnInt z) = 3 := by
  have he : Function.Even geomOnInt := by intro z; simp [geomOnInt]
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat he geomOnInt_summable]
  simp only [nsmul_eq_mul, Nat.cast_ofNat, geomOnInt, Int.natAbs_natCast]
  rw [tsum_pnat_eq_tsum_succ]
  simp_rw [pow_succ,tsum_mul_right]
  rw [tsum_geometric_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num : (1/2:ℝ)<1)]
  norm_num [geomOnInt]

private theorem geom_dom (z : ℤ) : Real.exp (-(z:ℝ)^2) ≤ geomOnInt z := by
  have hz : (z.natAbs:ℝ) ≤ (z:ℝ)^2 := by
    have hz' : z.natAbs ≤ z.natAbs^2 := by
      cases Nat.eq_zero_or_pos z.natAbs with
      | inl hz => simp [hz]
      | inr hz =>
        simpa [pow_two] using Nat.mul_le_mul_right z.natAbs (show 1≤z.natAbs by omega)
    have he : (z.natAbs:ℝ)^2 = (z:ℝ)^2 := by rw [Nat.cast_natAbs,Int.cast_abs,sq_abs]
    exact (show (z.natAbs:ℝ) ≤ (z.natAbs:ℝ)^2 by exact_mod_cast hz').trans_eq he
  calc
    _ ≤ Real.exp (-(z.natAbs:ℝ)) := Real.exp_le_exp.mpr (by linarith)
    _ = (Real.exp (-1))^z.natAbs := by rw [←Real.exp_nat_mul]; congr 1; ring
    _ ≤ _ := by
      apply pow_le_pow_left₀ (Real.exp_pos _).le
      rw [Real.exp_neg]
      exact inv_le_iff_one_le_mul₀ (Real.exp_pos _) |>.mpr (by nlinarith [Real.exp_one_gt_d9])

private theorem exp_square_sum : Summable (fun v : ℤ×ℤ => Real.exp (-squareNorm v)) ∧
    (∑' v : ℤ×ℤ, Real.exp (-squareNorm v)) ≤ 9 := by
  have hg := geomOnInt_summable
  have hp : Summable (fun v : ℤ×ℤ => geomOnInt v.1 * geomOnInt v.2) :=
    hg.mul_of_nonneg hg (fun z => by unfold geomOnInt; positivity)
      (fun z => by unfold geomOnInt; positivity)
  have hb (v : ℤ×ℤ) : Real.exp (-squareNorm v) ≤ geomOnInt v.1 * geomOnInt v.2 := by
    rw [squareNorm,neg_add,Real.exp_add]
    exact mul_le_mul (geom_dom _) (geom_dom _) (Real.exp_pos _).le
      (by unfold geomOnInt; positivity)
  have he := Summable.of_nonneg_of_le (fun v : ℤ×ℤ => (Real.exp_pos _).le) hb hp
  refine ⟨he,(he.tsum_le_tsum hb hp).trans_eq ?_⟩
  rw [hp.tsum_prod' (fun z => hg.mul_left (geomOnInt z))]
  simp_rw [tsum_mul_left,geomOnInt_sum,tsum_mul_right,geomOnInt_sum]
  norm_num

private theorem polynomial_majorant (j : ℕ) (hj : j≤3)
    {q : ℝ} (hq : 1≤q) : q^(2*j) * Real.exp (-Real.pi*q/2) ≤
      46080*Real.exp (-q) := by
  have hq0 : 0≤q := by linarith
  have hc : q^(2*j) ≤ q^6 := pow_le_pow_right₀ hq (by omega)
  have hpow := Real.pow_div_factorial_le_exp (q/2) (by positivity) 6
  have hpow' : q^6 ≤ (46080:ℝ)*Real.exp (q/2) := by
    norm_num [div_pow] at hpow ⊢
    nlinarith only [hpow]
  calc
    _ ≤ q^6 * Real.exp (-Real.pi*q/2) := mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le
    _ ≤ (46080*Real.exp (q/2))*Real.exp (-Real.pi*q/2) :=
      mul_le_mul_of_nonneg_right hpow' (Real.exp_pos _).le
    _ ≤ _ := by
      rw [mul_assoc,←Real.exp_add]
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
      nlinarith only [mul_nonneg (show 0≤Real.pi-3 by linarith [Real.pi_gt_three]) hq0]

/-- All omitted cells can be bounded uniformly in the upper Mellin ray.
The bound is independent of the imaginary part of the evaluation point. -/
theorem theta_finite_tail (j : ℕ) (hj : j≤3) (cells : Finset (ℤ×ℤ))
    (B : ℝ) (hB : 3≤B) (hcover : ∀ v, squareNorm v≤B → v∈cells)
    (x : ℝ) (hx : 1≤x) :
    ‖harmonicTheta (4*j) (x:ℂ)-finiteTheta j cells x‖ ≤
      414720*Real.exp (-Real.pi*B/2)*Real.exp (-9*(x-1)) := by
  let F (v : ℤ×ℤ) := ((v.1:ℂ)+Complex.I*(v.2:ℂ))^(4*j) * thetaGeneratorTerm (x:ℂ) 0 v
  let C : ℝ := 46080*Real.exp (-Real.pi*B/2)*Real.exp (-9*(x-1))
  have hs := harmonicTheta_hasSum (x:ℂ) (by simp; linarith) (4*j)
  change HasSum F (harmonicTheta (4*j) (x:ℂ)) at hs
  have hf : (∑ v ∈ cells, F v) = finiteTheta j cells x := by
    unfold finiteTheta
    apply sum_congr rfl
    intro v _
    dsimp only [F]
    rw [series_term_eq]
  have ht := hs.summable.sum_add_tsum_subtype_compl cells
  rw [hs.tsum_eq,hf] at ht
  have hsplit : harmonicTheta (4*j) (x:ℂ)-finiteTheta j cells x =
      ∑' v : {v // v∉cells}, F v.1 := by rw [←ht,add_sub_cancel_left]
  have hb (v : {v // v∉cells}) : ‖F v.1‖ ≤ C*Real.exp (-squareNorm v.1) := by
    let q := squareNorm v.1
    have hq : B < q := lt_of_not_ge (fun h => v.2 (hcover v.1 h))
    have hq3 : 3 ≤ q := hB.trans hq.le
    have hq1 : 1 ≤ q := by linarith
    have hpartition : -Real.pi*x*q ≤ -Real.pi*q/2 + (-Real.pi*B/2) + -9*(x-1) := by
      have h₁ : 0 ≤ Real.pi*(q-B) := mul_nonneg Real.pi_pos.le (by linarith)
      have h₂ : 0 ≤ Real.pi*q-9 := by
        nlinarith only [mul_nonneg (show 0≤Real.pi-3 by linarith [Real.pi_gt_three])
          (show 0≤q-3 by linarith),Real.pi_gt_three,hq3]
      nlinarith only [h₁,mul_nonneg h₂ (show 0≤x-1 by linarith)]
    have hnorm : ‖F v.1‖ = q^(2*j)*Real.exp (-Real.pi*x*q) := by
      dsimp only [F]
      rw [series_term_eq,norm_mul,norm_lattice_power,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
    rw [hnorm]
    calc
      _ ≤ q^(2*j)*Real.exp (-Real.pi*q/2+(-Real.pi*B/2)+ -9*(x-1)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hpartition) (by positivity)
      _ = (q^(2*j)*Real.exp (-Real.pi*q/2)) *
          (Real.exp (-Real.pi*B/2)*Real.exp (-9*(x-1))) := by
        rw [Real.exp_add,Real.exp_add]
        ring
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_right (polynomial_majorant j hj hq1)
          (show 0≤Real.exp (-Real.pi*B/2)*Real.exp (-9*(x-1)) by positivity)
        apply hh.trans_eq
        dsimp only [C]
        ring
  have hst : Summable fun v : {v // v∉cells} => ‖F v.1‖ := hs.summable.norm.subtype _
  have hexp : Summable fun v : {v // v∉cells} => Real.exp (-squareNorm v.1) :=
    exp_square_sum.1.subtype _
  rw [hsplit]
  calc
    _ ≤ ∑' v : {v // v∉cells}, ‖F v.1‖ := norm_tsum_le_tsum_norm hst
    _ ≤ ∑' v : {v // v∉cells}, C*Real.exp (-squareNorm v.1) :=
      hst.tsum_le_tsum hb (hexp.mul_left C)
    _ = C * (∑' v : {v // v∉cells}, Real.exp (-squareNorm v.1)) := tsum_mul_left
    _ ≤ C*9 := mul_le_mul_of_nonneg_left
      ((exp_square_sum.1.tsum_subtype_le (fun v : ℤ×ℤ => Real.exp (-squareNorm v))
        {v | v∉cells} (fun v => (Real.exp_pos _).le)).trans exp_square_sum.2)
      (by dsimp [C]; positivity)
    _ = _ := by dsimp [C]; ring

/-- Explicit error from discarding the indicated lattice cells in the upper
Mellin integral. It applies simultaneously to all three modes and ordinates. -/
theorem upper_mellin_finite_error (j : ℕ) (hj : 0<j) (hj' : j≤3)
    (cells : Finset (ℤ×ℤ)) (B : ℝ) (hB : 3≤B)
    (hcover : ∀ v, squareNorm v≤B → v∈cells) (w : ℂ) (hw : w.re≤7) :
    let finite := (Ioi (1:ℝ)).indicator (finiteTheta j cells)
    ‖mellin (thetaUpper j) w - mellin finite w‖ ≤ 138240*Real.exp (3-Real.pi*B/2) := by
  let finite := (Ioi (1:ℝ)).indicator (finiteTheta j cells)
  let E (t : ℝ) := thetaUpper j t - finite t
  let F (t : ℝ) := (t:ℂ)^(w-1) • E t
  let D : ℝ := 414720*Real.exp (3-Real.pi*B/2)
  let G (t : ℝ) := D*Real.exp (-3*t)
  have hh : IntegrableOn G (Ioi (0:ℝ)) :=
    (integrableOn_exp_mul_Ioi (by norm_num : (-3:ℝ)<0) 0).const_mul D
  have hfinite : Continuous (finiteTheta j cells) := by
    unfold finiteTheta
    unfold squareNorm
    fun_prop
  have hE : AEStronglyMeasurable E (volume.restrict (Ioi (0:ℝ))) := by
    apply AEStronglyMeasurable.sub
    · exact ((harmonicTheta_continuousOn (4*j)).aestronglyMeasurable
        measurableSet_Ioi).indicator measurableSet_Ioi
    · exact hfinite.aestronglyMeasurable.indicator measurableSet_Ioi
  have hF : AEStronglyMeasurable F (volume.restrict (Ioi (0:ℝ))) := by
    change AEStronglyMeasurable ((fun t : ℝ => (t:ℂ)^(w-1)) • E) _
    apply AEStronglyMeasurable.smul _ hE
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    apply continuousOn_of_forall_continuousAt
    intro t ht
    exact continuousAt_ofReal_cpow_const _ _ (Or.inr (ne_of_gt ht))
  have hb : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ‖F t‖ ≤ G t := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t (ht : 0<t)
    by_cases ht' : 1<t
    · have htail := theta_finite_tail j hj' cells B hB hcover t ht'.le
      have hweight : t^(w.re-1) ≤ Real.exp (6*(t-1)) := by
        refine (Real.rpow_le_rpow_of_exponent_le ht'.le (show w.re-1 ≤ 6 by linarith)).trans ?_
        rw [Real.rpow_def_of_pos ht]
        exact Real.exp_le_exp.mpr (by linarith only [Real.log_le_sub_one_of_pos ht])
      simp only [F,E,finite,thetaUpper,Set.indicator_of_mem (Set.mem_Ioi.mpr ht'),norm_smul,
        Complex.norm_cpow_eq_rpow_re_of_pos ht,Complex.sub_re,Complex.one_re]
      calc
        _ ≤ Real.exp (6*(t-1))*(414720*Real.exp (-Real.pi*B/2)*Real.exp (-9*(t-1))) :=
          mul_le_mul hweight htail (norm_nonneg _) (Real.exp_pos _).le
        _ = G t := by
          dsimp only [G,D]
          calc
            _ = 414720*Real.exp (6*(t-1)+(-Real.pi*B/2 + -9*(t-1))) := by
              rw [Real.exp_add,Real.exp_add]
              ring
            _ = _ := by
              rw [mul_assoc,←Real.exp_add]
              congr 2
              ring
    · simp only [F,E,finite,thetaUpper,Set.indicator_of_notMem (notMem_Ioi.mpr (le_of_not_gt ht')),
        sub_self,smul_zero,norm_zero]
      dsimp [G,D]
      positivity
  have hEc : MellinConvergent E w := hh.mono' hF hb
  have hend : ‖mellin E w‖ ≤ 138240*Real.exp (3-Real.pi*B/2) := by
    calc
      _ ≤ ∫ t in Ioi (0:ℝ), G t := norm_integral_le_of_norm_le hh hb
      _ = _ := by
        simp only [G,integral_const_mul,integral_exp_mul_Ioi (by norm_num : (-3:ℝ)<0),
          mul_zero,Real.exp_zero]
        dsimp [D]
        ring
  have full := (mellin_thetaUpper_bound j hj w 7 (by norm_num) hw).1
  have hsub := hasMellin_sub full hEc
  have heq : (fun x => thetaUpper j x - E x) = finite := by funext x; simp [E]
  rw [heq] at hsub
  change ‖mellin (thetaUpper j) w - mellin finite w‖ ≤ _
  rwa [hsub.2,sub_sub_cancel]

/-- Exactly the lattice points of squared norm at most B. The bounding
rectangle is only a finite enumeration device. -/
noncomputable def thetaCells (B : ℕ) : Finset (ℤ×ℤ) :=
  let side := Finset.Icc (-(B.sqrt:ℤ)) (B.sqrt:ℤ)
  (side.product side).filter fun v => v.1^2+v.2^2 ≤ (B:ℤ)

theorem thetaCells_mem (B : ℕ) (v : ℤ×ℤ) :
    v∈thetaCells B ↔ squareNorm v≤B := by
  have hc : (v.1^2+v.2^2 ≤ (B:ℤ)) ↔ squareNorm v≤B := by
    dsimp [squareNorm]
    exact_mod_cast Iff.rfl
  constructor
  · intro h
    exact hc.mp (Finset.mem_filter.mp h).2
  · intro h
    have main : v.1^2+v.2^2 ≤ (B:ℤ) := hc.mpr h
    have coord (z : ℤ) (hz : z^2 ≤ (B:ℤ)) :
        z ∈ Finset.Icc (-(B.sqrt:ℤ)) (B.sqrt:ℤ) := by
      apply Finset.mem_Icc.mpr
      have hpow : (z.natAbs:ℤ)^2=z^2 := by rw [Int.natCast_natAbs,sq_abs]
      have hs : z.natAbs≤B.sqrt := Nat.le_sqrt'.mpr (by exact_mod_cast (hpow.symm ▸ hz))
      apply abs_le.mp
      rw [Int.abs_eq_natAbs]
      exact_mod_cast hs
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_product.mpr
      ⟨coord v.1 (by nlinarith only [main,sq_nonneg v.2]),
       coord v.2 (by nlinarith only [main,sq_nonneg v.1])⟩,main⟩

private theorem exp_neg_one_bound : Real.exp (-1) ≤ 10/27 := by
  rw [Real.exp_neg]
  apply (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr
  nlinarith only [Real.exp_one_gt_d9]

private theorem exp_neg_nat_bound (n : ℕ) : Real.exp (-(n:ℝ)) ≤ (10/27:ℝ)^n := by
  rw [show -(n:ℝ) = (n:ℝ)*(-1) by ring,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_one_bound _

theorem upper_mellin_error_60 (j : ℕ) (hj : 0<j) (hj' : j≤3) (w : ℂ) (hw : w.re≤7) :
    ‖mellin (thetaUpper j) w -
      mellin ((Ioi (1:ℝ)).indicator (finiteTheta j (thetaCells 60))) w‖ ≤ 1/10^31 := by
  have h := upper_mellin_finite_error j hj hj' (thetaCells 60) 60 (by norm_num)
    (fun v hv => (thetaCells_mem 60 v).mpr hv) w hw
  refine h.trans ?_
  have hex : 3-Real.pi*60/2 ≤ -(87:ℝ) := by linarith only [Real.pi_gt_three]
  calc
    _ ≤ 138240*Real.exp (-(87:ℝ)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hex) (by norm_num)
    _ ≤ 138240*(10/27:ℝ)^(87:ℕ) :=
      mul_le_mul_of_nonneg_left (exp_neg_nat_bound 87) (by norm_num)
    _ ≤ _ := by norm_num

/-- A single Gaussian Mellin integrand has a uniformly negligible radial tail
once the product of its lattice norm and the lower radial endpoint reaches 64. -/
theorem atom_mellin_radial_tail (n : ℕ) (hn : 0<n) (L : ℝ) (hL : 1≤L)
    (hcut : 64≤(n:ℝ)*L) (w : ℂ) (hw : w.re≤7) :
    let atom := fun x : ℝ => (x:ℂ)^(w-1) * (Real.exp (-Real.pi*(n:ℝ)*x):ℂ)
    IntegrableOn atom (Ioi L) ∧ ‖∫ x in Ioi L, atom x‖ ≤ (64:ℝ)^6*Real.exp (-192)/2 := by
  let atom := fun x : ℝ => (x:ℂ)^(w-1) * (Real.exp (-Real.pi*(n:ℝ)*x):ℂ)
  let C : ℝ := 64^6*Real.exp (-192)
  let major := fun x : ℝ => C*Real.exp (2*L)*Real.exp (-2*x)
  have hm : IntegrableOn major (Ioi L) :=
    (integrableOn_exp_mul_Ioi (by norm_num : (-2:ℝ)<0) L).const_mul _
  have hmeas : AEStronglyMeasurable atom (volume.restrict (Ioi L)) := by
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    apply continuousOn_of_forall_continuousAt
    intro x hx
    have hx0 : 0<x := by linarith only [show L<x from hx,hL]
    exact (continuousAt_ofReal_cpow_const _ _ (Or.inr hx0.ne')).mul (by fun_prop)
  have hnon : (1:ℝ)≤n := by exact_mod_cast hn
  have hbound : ∀ᵐ x ∂volume.restrict (Ioi L), ‖atom x‖ ≤ major x := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x (hx : L<x)
    let y : ℝ := (n:ℝ)*x
    have hx1 : 1≤x := hL.trans hx.le
    have hx0 : 0<x := zero_lt_one.trans_le hx1
    have hyx : x≤y := le_mul_of_one_le_left hx0.le hnon
    have hy64 : 64≤y := by
      exact hcut.trans (mul_le_mul_of_nonneg_left hx.le (by positivity))
    have hy0 : 0<y := by linarith
    have hxexp : x^(w.re-1)≤(y/64)^((6:ℕ):ℝ)*64^6 := by
      refine (Real.rpow_le_rpow_of_exponent_le hx1 (show w.re-1≤6 by linarith)).trans ?_
      rw [Real.rpow_natCast]
      have he : x ^ (6:ℝ) = x^(6:ℕ) := Real.rpow_natCast x 6
      rw [he]
      exact (pow_le_pow_left₀ hx0.le hyx 6).trans_eq (by ring)
    have hyexp : (y/64)^((6:ℕ):ℝ) ≤ Real.exp (6*(y/64-1)) := by
      have hp : 0<y/64 := by positivity
      have hlog := Real.log_le_sub_one_of_pos hp
      rw [Real.rpow_def_of_pos hp]
      apply Real.exp_le_exp.mpr
      norm_num only [Nat.cast_ofNat]
      linarith only [hlog]
    have hdec : 6*(y/64-1)-Real.pi*y ≤ -192 + 2*L + -2*x := by
      have hπ : 0≤(Real.pi-3)*y := mul_nonneg (by linarith [Real.pi_gt_three]) hy0.le
      have hdist : x-L≤y-64 := by
        have hd := mul_nonneg (show 0≤(n:ℝ)-1 by linarith) (sub_nonneg.mpr hx.le)
        dsimp [y]
        nlinarith only [hd,hcut]
      linarith only [hπ,hdist,hy64]
    dsimp [atom,major,C]
    rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hx0,Complex.sub_re,Complex.one_re,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    rw [show -Real.pi*(n:ℝ)*x = -Real.pi*y by dsimp [y]; ring]
    calc
      _ ≤ ((y/64)^((6:ℕ):ℝ)*64^6)*Real.exp (-Real.pi*y) :=
        mul_le_mul_of_nonneg_right hxexp (Real.exp_pos _).le
      _ ≤ (Real.exp (6*(y/64-1))*64^6)*Real.exp (-Real.pi*y) := by
        gcongr
      _ = 64^6*Real.exp (6*(y/64-1)-Real.pi*y) := by
        rw [show 6*(y/64-1)-Real.pi*y = 6*(y/64-1)+(-Real.pi*y) by ring,Real.exp_add]
        ring
      _ ≤ 64^6*Real.exp (-192 + 2*L + -2*x) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hdec) (by norm_num)
      _ = _ := by simp_rw [Real.exp_add]; ring
  refine ⟨hm.mono' hmeas hbound, (norm_integral_le_of_norm_le hm hbound).trans_eq ?_⟩
  change (∫ x in Ioi L, (C*Real.exp (2*L))*Real.exp (-2*x)) = _
  rw [integral_const_mul,integral_exp_mul_Ioi (by norm_num : (-2:ℝ)<0)]
  have he : Real.exp (2*L)*Real.exp (-2*L)=1 := by rw [←Real.exp_add,show 2*L + -2*L=0 by ring,Real.exp_zero]
  dsimp [C] at *
  rw [show -Real.exp (-2*L)/(-2) = Real.exp (-2*L)/2 by ring]
  calc
    _ = (64:ℝ)^6*Real.exp (-192)*(Real.exp (2*L)*Real.exp (-2*L))/2 := by ring
    _ = _ := by rw [he,mul_one]
end A263979Hecke
end

/- GaussianQuadratureShells -/
section


namespace A263979Quadrature

open A263979Hecke A263979Known Finset MeasureTheory Complex Set

private def ordinateWindow : Finset ℤ :=
  (Finset.range 15).image fun i : ℕ => (i:ℤ)-7

def shellIndex (v : ℤ×ℤ) : ℕ := v.1.natAbs^2+v.2.natAbs^2

def certificateCells : Finset (ℤ×ℤ) :=
  (ordinateWindow.product ordinateWindow).filter fun v => shellIndex v ≤ 60

private theorem shellIndex_real (v : ℤ×ℤ) : (shellIndex v:ℝ) = squareNorm v := by
  unfold shellIndex squareNorm
  push_cast
  simp only [Nat.cast_natAbs,Int.cast_abs,sq_abs]

private theorem ordinateWindow_eq : ordinateWindow = Finset.Icc (-7:ℤ) 7 := by
  ext z
  simp only [ordinateWindow,Finset.mem_image,Finset.mem_range,Finset.mem_Icc]
  constructor
  · rintro ⟨a,ha,rfl⟩
    omega
  · rintro ⟨h₁,h₂⟩
    exact ⟨(z+7).toNat,by omega,by omega⟩

theorem certificateCells_eq : certificateCells = thetaCells 60 := by
  have h₁ : 7≤Nat.sqrt 60 := Nat.le_sqrt'.2 (by decide)
  have h₂ : Nat.sqrt 60<8 := Nat.sqrt_lt'.2 (by decide)
  have hs : Nat.sqrt 60=7 := by omega
  rw [certificateCells,ordinateWindow_eq,thetaCells,hs]
  congr 1
  funext v
  apply propext
  have ht : (shellIndex v:ℤ)=v.1^2+v.2^2 := by
    unfold shellIndex
    push_cast
    simp only [sq_abs]
  rw [←ht]
  exact_mod_cast Iff.rfl

private def gaussianPoint (v : ℤ×ℤ) : GaussianInt := ⟨v.1,v.2⟩

def shell (j n : ℕ) : GaussianInt :=
  ∑ v ∈ certificateCells.filter (fun v => shellIndex v = n), (gaussianPoint v)^(4*j)

def shellWeight (j n : ℕ) : ℤ := (shell j n).re

private theorem certificateIndex_mem (v : ℤ×ℤ) (h : v∈certificateCells) :
    shellIndex v∈Finset.range 61 := Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (Finset.mem_filter.mp h).2)

private theorem shellIndex_z (v : ℤ×ℤ) :
    ((shellIndex v:ℕ):ℂ) = ((squareNorm v:ℝ):ℂ) := by
  rw [← shellIndex_real]; simp

theorem finiteTheta_shells (j : ℕ) (x : ℝ) :
    finiteTheta j (thetaCells 60) x =
      ∑ n ∈ Finset.range 61, ((shell j n : GaussianInt):ℂ) * Complex.exp (-(Real.pi:ℂ)*n*x) := by
  rw [←certificateCells_eq]
  let F (v : ℤ×ℤ) : ℂ :=
    ((v.1:ℂ)+Complex.I*(v.2:ℂ))^(4*j) * (Real.exp (-Real.pi*x*squareNorm v):ℂ)
  change ∑ v ∈ certificateCells, F v = _
  rw [← Finset.sum_fiberwise_of_maps_to (g:=shellIndex) certificateIndex_mem F]
  apply Finset.sum_congr rfl
  intro n _
  rw [shell]
  change (∑ v ∈ certificateCells.filter (fun v => shellIndex v=n), F v) =
    GaussianInt.toComplex (∑ v ∈ certificateCells.filter (fun v => shellIndex v=n),
      gaussianPoint v^(4*j)) * _
  rw [map_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro v hv
  have hnv := (Finset.mem_filter.mp hv).2
  have hcast : (gaussianPoint v:ℂ) = (v.1:ℂ)+Complex.I*(v.2:ℂ) := by
    rw [gaussianPoint,GaussianInt.toComplex_def']
    ring
  rw [map_pow]
  change F v = (gaussianPoint v:ℂ)^(4*j)*_
  dsimp only [F]
  rw [hcast,Complex.ofReal_exp,←hnv,shellIndex_z]
  congr 2
  push_cast
  ring

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem imag_certificate : ∀ m : Fin 3, ∀ n : Fin 61, (shell (m.val+1) n.val).im=0 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem zero_certificate : ∀ m : Fin 3, shell (m.val+1) 0 = 0 := by
  decide +kernel

@[simp] theorem zeroWeight (m : Fin 3) : shellWeight (m.val+1) 0 = 0 := by
  simp [shellWeight,zero_certificate m]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem weightSum_bound : ∀ m : Fin 3,
    ∑ n ∈ Finset.range 61, |shellWeight (m.val+1) n| ≤ 600000000000 := by
  decide +kernel

theorem finiteTheta_shellWeights (m : Fin 3) (x : ℝ) :
    finiteTheta (m.val+1) (thetaCells 60) x =
      ∑ n ∈ (Finset.range 61).erase 0, (shellWeight (m.val+1) n:ℂ) *
        Complex.exp (-(Real.pi:ℂ)*n*x) := by
  rw [finiteTheta_shells]
  have hz := Finset.sum_erase_add (Finset.range 61)
    (fun n => (shell (m.val+1) n:ℂ) * Complex.exp (-(Real.pi:ℂ)*n*x))
    (a:=0) (by decide)
  have h0 : ((0:GaussianInt):ℂ)=0 := GaussianInt.toComplex.map_zero
  rw [zero_certificate m,h0,zero_mul,add_zero] at hz
  rw [←hz]
  apply Finset.sum_congr rfl
  intro n hn
  have hi := imag_certificate m ⟨n,Finset.mem_range.mp (Finset.mem_erase.mp hn).2⟩
  rw [GaussianInt.toComplex_def,hi]
  simp [shellWeight]

/-- Finite extraction of the exact integer shell weights before quadrature. -/
theorem finiteMellin_shellWeights (m : Fin 3) (w : ℂ)
    (hAtom : ∀ n ∈ (Finset.range 61).erase 0,
      IntegrableOn (fun x : ℝ => (x:ℂ)^(w-1)* Complex.exp (-(Real.pi:ℂ)*n*x))
        (Ioi (1:ℝ))) :
    mellin ((Ioi (1:ℝ)).indicator (finiteTheta (m.val+1) (thetaCells 60))) w =
      ∑ n ∈ (Finset.range 61).erase 0, (shellWeight (m.val+1) n:ℂ) *
        (∫ x in Ioi (1:ℝ), (x:ℂ)^(w-1)*Complex.exp (-(Real.pi:ℂ)*n*x)) := by
  let a (n : ℕ) (x : ℝ) := (x:ℂ)^(w-1) * Complex.exp (-(Real.pi:ℂ)*n*x)
  let I := (Finset.range 61).erase 0
  let f (x : ℝ) := (x:ℂ)^(w-1) * finiteTheta (m.val+1) (thetaCells 60) x
  have hi : (fun x : ℝ => (x:ℂ)^(w-1) •
        ((Ioi (1:ℝ)).indicator (finiteTheta (m.val+1) (thetaCells 60)) x)) =
      (Ioi (1:ℝ)).indicator f := by
    funext x
    by_cases hx : x∈Ioi (1:ℝ)
    · simp [Set.indicator_of_mem hx, f, smul_eq_mul]
    · simp [Set.indicator_of_notMem hx]
  unfold mellin
  rw [hi,integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi]
  rw [Set.Ioi_inter_Ioi, max_eq_left (by norm_num : (0:ℝ)≤1)]
  have hf : f = fun x => ∑ n ∈ I, (shellWeight (m.val+1) n:ℂ)*a n x := by
    funext x
    dsimp only [f, I]
    rw [finiteTheta_shellWeights,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    dsimp [a]
    ring
  rw [hf,integral_finset_sum _ (fun n hn => (hAtom n hn).const_mul _)]
  simp_rw [integral_const_mul]
end A263979Quadrature
end

/- GaussianEndpointWeights -/
section


namespace A263979Quadrature

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem weight_table_check : ∀ (m : Fin 3) (n : Fin 61),
    finiteWeight m n = shellWeight (m.val+1) n.val := by decide +kernel

theorem weightTable_eq (m : Fin 3) (n : ℕ) (hn : n<61) :
    weightTable m n = shellWeight (m.val+1) n := by
  simpa [weightTable,hn] using weight_table_check m ⟨n,hn⟩
end A263979Quadrature
end

/- GaussianEndpointMargin -/
section


namespace A263979Quadrature

open A263979Fixed

/-- A signed integer clearance survives the full analytic quadrature budget. -/
theorem positive_of_guard {a : Ball} {z w : ℂ} (ha : Valid a z)
    (hg : a.r+guardUnits < a.x) (he : |w.re-z.re| ≤ 1/(10:ℝ)^29) : 0<w.re := by
  have hs : (0:ℝ)<S := by exact_mod_cast S_pos
  have hx : |(S:ℝ)*z.re-(a.x:ℝ)| ≤ (a.r:ℝ) := by
    have hh := (le_add_of_nonneg_right (abs_nonneg (((S:ℂ)*z-center a).im))).trans ha
    simpa [center,Complex.mul_re] using hh
  have hu : (S:ℝ)/(10:ℝ)^29 ≤ (guardUnits:ℝ) := by
    have h := ceilDiv_ge S (10^29) (by decide)
    change (S:ℝ) / ((10^29:ℤ):ℝ) ≤ (guardUnits:ℝ) at h
    norm_num only [Int.cast_pow,Int.cast_ofNat,Int.reduceNeg] at h
    exact_mod_cast h
  have hg' : (a.r:ℝ)+(guardUnits:ℝ)<(a.x:ℝ) := by exact_mod_cast hg
  have hw := mul_le_mul_of_nonneg_left (abs_le.mp he).1 hs.le
  apply pos_of_mul_pos_right (a:=(S:ℝ)) _ hs.le
  linarith only [(abs_le.mp hx).1,hu,hg',hw]

theorem negative_of_guard {a : Ball} {z w : ℂ} (ha : Valid a z)
    (hg : a.r+guardUnits < -a.x) (he : |w.re-z.re| ≤ 1/(10:ℝ)^29) : w.re<0 := by
  have h := positive_of_guard (a:=neg a) (w:= -w) (neg_valid ha) hg
  simp only [Complex.neg_re] at h
  apply neg_pos.mp (h _)
  rwa [show -w.re - -z.re = -(w.re-z.re) by ring,abs_neg]
end A263979Quadrature
end

/- GaussianQuadratureAtom -/
section


namespace A263979Quadrature

open Finset Complex MeasureTheory Set
open scoped Interval

/-- On the critical line the Mellin integrand has exponent 2j−1/2+it. -/
noncomputable def atomExponent (j : ℕ) (t : ℝ) : ℂ := ⟨2*(j:ℝ)-1/2,t⟩

noncomputable def atomFunction (j : ℕ) (t : ℝ) (n : ℕ) (x : ℝ) : ℂ :=
  (x:ℂ)^atomExponent j t * (Real.exp (-Real.pi*(n:ℝ)*x):ℂ)

noncomputable def atomIntegral (j : ℕ) (t : ℝ) (n : ℕ) : ℂ :=
  ∫ x in Ioi (1:ℝ), atomFunction j t n x

noncomputable def atomPanel (j : ℕ) (t : ℝ) (n k : ℕ) : ℂ :=
  ((panelHalf k:ℝ):ℂ) * panel (coeff (row (panelCenter k:ℝ) (panelHalf k:ℝ) (atomExponent j t) n)) 72

noncomputable def atomApprox (j : ℕ) (t : ℝ) (n : ℕ) : ℂ :=
  ∑ k ∈ activePanels n, atomPanel j t n k

private theorem atom_continuous (j : ℕ) (t : ℝ) (n : ℕ) : ContinuousOn (atomFunction j t n) (Ioi 0) := by
  apply continuousOn_of_forall_continuousAt
  intro x hx
  exact (continuousAt_ofReal_cpow_const _ _ (Or.inr hx.ne')).mul (by fun_prop)

private theorem cutoff_lower (n : ℕ) : (1:ℝ) ≤ (panelLower (panelStop n):ℝ) := by
  have h : (1:ℚ) ≤ panelLower (panelStop n) :=
    panelLower_zero ▸ panelLower_strictMono.monotone (Nat.zero_le _)
  exact_mod_cast h

private theorem atom_tail (j : ℕ) (t : ℝ) (n : ℕ) (hj : j≤3) (hn : 1≤n) :
    IntegrableOn (atomFunction j t n) (Ioi (panelLower (panelStop n):ℝ)) ∧
    ‖∫ x in Ioi (panelLower (panelStop n):ℝ), atomFunction j t n x‖ ≤
      (64:ℝ)^6*Real.exp (-192)/2 := by
  have ht := A263979Hecke.atom_mellin_radial_tail n (by omega) _ (cutoff_lower n)
    (by exact_mod_cast panelStop_threshold n hn) (atomExponent j t + 1) (by
      simp [atomExponent]
      have hj' : (j:ℝ) ≤ 3 := by exact_mod_cast hj
      linarith)
  unfold atomFunction
  simpa only [add_sub_cancel_right] using ht

theorem atom_integrable (j : ℕ) (t : ℝ) (n : ℕ) (hj : j≤3) (hn : 1≤n) :
    IntegrableOn (atomFunction j t n) (Ioi (1:ℝ)) := by
  let L : ℝ := panelLower (panelStop n)
  have hL : 1 ≤ L := cutoff_lower n
  have hc : ContinuousOn (atomFunction j t n) (Icc 1 L) :=
    (atom_continuous j t n).mono (fun x hx => lt_of_lt_of_le (by norm_num) hx.1)
  rw [← Ioc_union_Ioi_eq_Ioi hL]
  exact (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).union (atom_tail j t n hj hn).1

theorem atom_approx_error_sharp (j : ℕ) (t : ℝ) (n : ℕ)
    (hj₁ : 1≤j) (hj₃ : j≤3) (ht : |t|≤26) (hn : 1≤n) :
    ‖atomIntegral j t n - atomApprox j t n‖ ≤
      63 * ((96:ℝ)^6*3^21)/(7*8^72) + 64^6*Real.exp (-192)/2 := by
  let f := atomFunction j t n
  let L : ℝ := panelLower (panelStop n)
  let I : ℕ → ℂ := fun k => ∫ x in (panelLower k:ℝ)..(panelLower (k+1):ℝ), f x
  let B : ℝ := (96^6*3^21)/(7*8^72)
  have he (k : ℕ) (hk : k ∈ activePanels n) : ‖I k - atomPanel j t n k‖ ≤ 2*(panelHalf k:ℝ)*B := by
    have ⟨hcl,hcu,hh,hr⟩ := panel_bounds k (mem_range.mp (mem_filter.mp hk).1)
    have hp := physical_panel (panelCenter k:ℝ) (panelHalf k:ℝ) (by exact_mod_cast hcl)
      (by exact_mod_cast hcu) (by exact_mod_cast hh.le) (by exact_mod_cast hr) (atomExponent j t)
      (by
        change (0:ℝ)≤2*j-1/2
        have h : 1≤(j:ℝ) := by exact_mod_cast hj₁
        linarith)
      (by
        change 2*(j:ℝ)-1/2≤6
        have h : (j:ℝ)≤3 := by exact_mod_cast hj₃
        linarith)
      ht n 72
    have hl : (panelCenter k:ℝ)-(panelHalf k:ℝ)=(panelLower k:ℝ) := by exact_mod_cast (panel_edges k).1
    have hu : (panelCenter k:ℝ)+(panelHalf k:ℝ)=(panelLower (k+1):ℝ) := by exact_mod_cast (panel_edges k).2
    rw [hl,hu] at hp
    dsimp only [I,f,atomFunction,atomPanel,B]
    simp only [Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_natCast]
    exact hp.trans_eq (by ring)
  have hc : ContinuousOn f (Icc 1 64) :=
    (atom_continuous j t n).mono (fun x hx => lt_of_lt_of_le (by norm_num) hx.1)
  have hsum : ∑ k ∈ activePanels n, I k = ∫ x in (1:ℝ)..L, f x :=
    integral_activePanels_of_continuousOn n f hc
  have htail := atom_tail j t n hj₃ hn
  have hsplit : ∑ k ∈ activePanels n, I k + (∫ x in Ioi L, f x) = atomIntegral j t n := by
    rw [hsum]
    exact intervalIntegral.integral_interval_add_Ioi (atom_integrable j t n hj₃ hn) htail.1
  have hw : (∑ k ∈ activePanels n, 2*(panelHalf k:ℝ)) ≤ 63 := by exact_mod_cast sum_active_widths_le n
  have hhead : ‖∑ k ∈ activePanels n, (I k-atomPanel j t n k)‖ ≤ 63 * B := by
    calc
      _ ≤ ∑ k ∈ activePanels n, ‖I k-atomPanel j t n k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ activePanels n, (2*(panelHalf k:ℝ))*B := sum_le_sum he
      _ = (∑ k ∈ activePanels n, 2*(panelHalf k:ℝ))*B := (sum_mul ..).symm
      _ ≤ 63*B := mul_le_mul_of_nonneg_right hw (by dsimp [B]; positivity)
  rw [←hsplit,atomApprox]
  rw [show (∑ k ∈ activePanels n, I k) + (∫ x in Ioi L, f x) -
      (∑ k ∈ activePanels n, atomPanel j t n k) =
      (∑ k ∈ activePanels n, (I k-atomPanel j t n k)) + ∫ x in Ioi L, f x by rw [sum_sub_distrib]; abel]
  calc
    _ ≤ _ := norm_add_le _ _
    _ ≤ 63*B+64^6*Real.exp (-192)/2 := add_le_add hhead htail.2
    _ = _ := by dsimp [B]; ring
end A263979Quadrature
end

/- GaussianEndpointSemantic -/
section


namespace A263979Quadrature

open A263979Fixed A263979Hecke A263979Known Complex MeasureTheory Finset Set

private noncomputable def targetW (m : Fin 3) (i : Fin 10) (upper : Bool) : ℂ :=
  atomExponent (m.val+1) (heightQ m i upper:ℝ) + 1

noncomputable def endpointValue (m : Fin 3) (i : Fin 10) (upper : Bool) : ℂ :=
  mellin (thetaUpper (m.val+1)) (targetW m i upper)

noncomputable def endpointApprox (m : Fin 3) (i : Fin 10) (upper : Bool) : ℂ :=
  ∑ n ∈ Finset.range 61, (shellWeight (m.val+1) n:ℂ) *
    atomApprox (m.val+1) (heightQ m i upper:ℝ) n

private theorem sample_valid (m : Fin 3) (i : Fin 10) (upper : Bool) (n k : ℕ)
    (hk : k<48) :
    Valid (sampleBall m (endpointMilli m i upper) n k)
      (atomPanel (m.val+1) (heightQ m i upper:ℝ) n k) := by
  have hc : 0<panelCenter k := lt_of_lt_of_le (by norm_num) (panel_bounds k hk).1
  let a : ℚ := ((2*(m.val+1):ℕ):ℚ)-1/2
  have hp := panelBall_valid (endpointV0 m i upper n k)
    (panelCenter k) (panelHalf k) a (heightQ m i upper) hc n 72
    (endpointV0_valid m i upper n k hk)
  have he : exponent a (heightQ m i upper) = atomExponent (m.val+1) (heightQ m i upper:ℝ) := by
    apply Complex.ext <;> simp [a,exponent,atomExponent,Complex.mul_re,Complex.mul_im]
  rw [he] at hp
  simpa only [sampleBall,endpointMilli_cast,endpointV0,atomPanel,
    Complex.ofReal_ratCast] using hp

/-- Every arithmetic endpoint output encloses the exact finite panel sum. -/
theorem endpointSum_valid (m : Fin 3) (i : Fin 10) (upper : Bool) :
    Valid (endpointSum m (endpointMilli m i upper)) (endpointApprox m i upper) := by
  unfold endpointSum endpointApprox
  refine sumBallRange_valid _ _ 61 ?_
  intro n hn
  have hw := weightTable_eq m n hn
  by_cases he : weightTable m n=0
  · have hz : shellWeight (m.val+1) n=0 := hw ▸ he
    simpa only [he,if_true,hz,Int.cast_zero,zero_mul] using zeroBall_valid
  · rw [if_neg he,←hw]
    apply scale_valid
    unfold atomApprox activePanels
    rw [Finset.sum_filter]
    apply sumBallRange_valid
    intro k hk
    by_cases h : (n:ℚ)*panelLower k<64
    · simpa only [h,if_true] using sample_valid m i upper n k hk
    · simpa only [h,if_false] using zeroBall_valid

private theorem weight_norm (z : ℤ) : ‖(z:ℂ)‖ = (|z|:ℤ) := by
  rw [show (z:ℂ) = ((z:ℝ):ℂ) by simp,Complex.norm_real,Real.norm_eq_abs,Int.cast_abs]

private theorem coeff_sum_bound (m : Fin 3) :
    (∑ n ∈ (Finset.range 61).erase 0, ‖(shellWeight (m.val+1) n:ℂ)‖) ≤ 600000000000 := by
  have h := weightSum_bound m
  have hr : (∑ n ∈ Finset.range 61, ((|shellWeight (m.val+1) n|:ℤ):ℝ)) ≤
      600000000000 := by exact_mod_cast h
  simp_rw [weight_norm]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset 0 _)
    (fun n _ _ => by positivity)).trans hr

private theorem targetW_le (m : Fin 3) (i : Fin 10) (upper : Bool) :
    (targetW m i upper).re≤7 := by
  unfold targetW atomExponent
  simp only [Complex.add_re, Complex.one_re]
  have hh : m.val≤2 := by omega
  have h : (m.val:ℝ)≤2 := by exact_mod_cast hh
  push_cast
  linarith only [h]

private theorem height_abs_le (m : Fin 3) (i : Fin 10) (upper : Bool) :
    |(heightQ m i upper:ℝ)|≤26 := by
  have h : ∀ (m : Fin 3) (i : Fin 10) (b : Bool), |heightQ m i b|≤26 := by decide +kernel
  exact_mod_cast h m i upper

private theorem finite_split (m : Fin 3) (i : Fin 10) (upper : Bool) :
    mellin ((Ioi (1:ℝ)).indicator (finiteTheta (m.val+1) (thetaCells 60))) (targetW m i upper) =
      ∑ n ∈ (Finset.range 61).erase 0, (shellWeight (m.val+1) n:ℂ) *
        atomIntegral (m.val+1) (heightQ m i upper:ℝ) n := by
  have he : (targetW m i upper)-1 = atomExponent (m.val+1) (heightQ m i upper:ℝ) := by
    simp [targetW]
  have hsame (n : ℕ) (x : ℝ) :
      (x:ℂ)^(targetW m i upper-1)*Complex.exp (-(Real.pi:ℂ)*n*x) =
        atomFunction (m.val+1) (heightQ m i upper:ℝ) n x := by
    rw [he,atomFunction,Complex.ofReal_exp]
    push_cast
    ring
  rw [finiteMellin_shellWeights m _ (fun n hn => by
    simp_rw [hsame]
    exact atom_integrable _ _ _ (by omega) (by
      have := (Finset.mem_erase.mp hn).1
      omega))]
  simp_rw [hsame,atomIntegral]

private theorem approx_split (m : Fin 3) (i : Fin 10) (upper : Bool) :
    endpointApprox m i upper =
      ∑ n ∈ (Finset.range 61).erase 0, (shellWeight (m.val+1) n:ℂ) *
        atomApprox (m.val+1) (heightQ m i upper:ℝ) n := by
  unfold endpointApprox
  have h := Finset.sum_erase_add (Finset.range 61) (fun n =>
    (shellWeight (m.val+1) n:ℂ) * atomApprox (m.val+1) (heightQ m i upper:ℝ) n)
    (a:=0) (by decide)
  simpa only [zeroWeight,Int.cast_zero,zero_mul,add_zero] using h.symm

private theorem exp192_bound : Real.exp (-(192:ℝ)) ≤ (1/2:ℝ)^(192:ℕ) := by
  have hv : Real.exp (-1) ≤ 1/2 := by
    rw [Real.exp_neg]
    apply (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr
    linarith only [Real.exp_one_gt_two]
  rw [show -(192:ℝ) = ((192:ℕ):ℝ)*(-1) by norm_num, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le hv _

/-- A single rational clearance covers lattice truncation, the quadrature
errors of all retained panels, and the radial cutoffs. -/
theorem endpoint_error (m : Fin 3) (i : Fin 10) (upper : Bool) :
    |(endpointValue m i upper).re-(endpointApprox m i upper).re|≤1/(10:ℝ)^29 := by
  let M := mellin ((Ioi (1:ℝ)).indicator (finiteTheta (m.val+1) (thetaCells 60))) (targetW m i upper)
  let B : ℝ := 63*(96^6*3^21)/(7*8^72)+64^6*(1/2:ℝ)^192/2
  have h₁ : ‖endpointValue m i upper-M‖ ≤ 1/(10:ℝ)^31 := by
    exact upper_mellin_error_60 _ (by omega) (by omega) _ (targetW_le m i upper)
  have h₂ : ‖M-endpointApprox m i upper‖ ≤ 600000000000*B := by
    dsimp only [M]
    rw [finite_split,approx_split,←Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ n ∈ (Finset.range 61).erase 0,
          ‖(shellWeight (m.val+1) n:ℂ)*atomIntegral (m.val+1) (heightQ m i upper:ℝ) n -
            (shellWeight (m.val+1) n:ℂ)*atomApprox (m.val+1) (heightQ m i upper:ℝ) n‖ :=
        norm_sum_le _ _
      _ ≤ ∑ n ∈ (Finset.range 61).erase 0, ‖(shellWeight (m.val+1) n:ℂ)‖*B := by
        apply Finset.sum_le_sum
        intro n hn
        rw [←mul_sub,norm_mul]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        apply (atom_approx_error_sharp _ _ _ (by omega) (by omega) (height_abs_le m i upper)
          (Nat.pos_of_ne_zero (Finset.mem_erase.mp hn).1)).trans
        dsimp [B]
        gcongr
        exact exp192_bound
      _ ≤ _ := by
        rw [←Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (coeff_sum_bound m) (by dsimp [B]; positivity)
  rw [←Complex.sub_re]
  calc
    _ ≤ ‖endpointValue m i upper-endpointApprox m i upper‖ := Complex.abs_re_le_norm _
    _ ≤ ‖endpointValue m i upper-M‖+‖M-endpointApprox m i upper‖ := by
      rw [show endpointValue m i upper-endpointApprox m i upper =
        (endpointValue m i upper-M)+(M-endpointApprox m i upper) by ring]
      exact norm_add_le _ _
    _ ≤ 1/(10:ℝ)^31+600000000000*B := add_le_add h₁ h₂
    _ ≤ _ := by norm_num [B]

private theorem targetW_describe (m : Fin 3) (i : Fin 10) (upper : Bool) :
    targetW m i upper = (1/2:ℂ)+((heightQ m i upper:ℝ):ℂ)*I+(2*(m.val+1):ℕ) := by
  apply Complex.ext <;> simp [targetW,atomExponent,Complex.mul_re,Complex.mul_im] <;> ring

/-- Opposite certified integer signs imply a genuine critical-line sign change. -/
theorem sign_at (m : Fin 3) (i : Fin 10) (h : ∀ b : Bool, endpointGuard m i b) :
    (mellin (thetaUpper (m.val+1)) ((1/2:ℂ)+((left m i:ℝ):ℂ)*I+(2*(m.val+1):ℕ))).re *
    (mellin (thetaUpper (m.val+1)) ((1/2:ℂ)+((right m i:ℝ):ℂ)*I+(2*(m.val+1):ℕ))).re < 0 := by
  have hv₀ := endpointSum_valid m i false
  have hv₁ := endpointSum_valid m i true
  have he₀ := endpoint_error m i false
  have he₁ := endpoint_error m i true
  have h₀ := h false
  have h₁ := h true
  unfold endpointGuard at h₀ h₁
  have heq : positiveEndpoint i true = !positiveEndpoint i false := by
    unfold positiveEndpoint
    cases (i.val%2==0) <;> decide
  rw [heq] at h₁
  have hs : (endpointValue m i false).re * (endpointValue m i true).re < 0 := by
    cases hp : positiveEndpoint i false
    · simp only [hp,Bool.not_false,Bool.false_eq_true,if_false,if_true] at h₀ h₁
      exact mul_neg_of_neg_of_pos (negative_of_guard hv₀ h₀ he₀) (positive_of_guard hv₁ h₁ he₁)
    · simp only [hp,Bool.not_true,Bool.false_eq_true,if_false,if_true] at h₀ h₁
      exact mul_neg_of_pos_of_neg (positive_of_guard hv₀ h₀ he₀) (negative_of_guard hv₁ h₁ he₁)
  simpa only [endpointValue,targetW_describe,heightQ_left,heightQ_right] using hs
end A263979Quadrature
end

/-! The finite endpoint evaluator. The independent analytic development verifies this
integer program via GaussianEndpointRuntimeBridge. No transcendental functions appear. -/

namespace A263979EndpointRuntime

def S : ℤ := 2^220

structure Ball where
  x : ℤ
  y : ℤ
  r : ℤ
  deriving DecidableEq, Repr

def ceilDiv (a d : ℤ) : ℤ := -((-a)/d)

def add (a b : Ball) : Ball := ⟨a.x+b.x,a.y+b.y,a.r+b.r⟩

def neg (a : Ball) : Ball := ⟨-a.x,-a.y,a.r⟩

def scale (a : Ball) (n : ℤ) : Ball := ⟨a.x*n,a.y*n,a.r*|n|⟩

def divide (a : Ball) (n : ℤ) : Ball := ⟨a.x/n,a.y/n,ceilDiv a.r n+2⟩

def mul (a b : Ball) : Ball :=
  let e := (|a.x|+|a.y|)*b.r+(|b.x|+|b.y|)*a.r+a.r*b.r
  ⟨(a.x*b.x-a.y*b.y)/S,(a.x*b.y+a.y*b.x)/S,ceilDiv e S+2⟩

def one : Ball := ⟨S,0,0⟩

def rat (q : ℚ) : Ball :=
  let w := (S:ℚ)*q
  let a := ⌊w⌋
  ⟨a,0,if w=(a:ℚ) then 0 else 1⟩

def inflate (a : Ball) (r : ℤ) : Ball := ⟨a.x,a.y,a.r+r⟩

def powLoop (acc a : Ball) (n : ℕ) : Ball :=
  if hn : n=0 then acc else
    powLoop (if n%2=1 then mul acc a else acc) (mul a a) (n/2)
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

def powNat (a : Ball) (n : ℕ) : Ball := powLoop one a n

structure RowState where
  prev : Ball
  cur : Ball
  total : Ball
  linear : Ball
  deriving DecidableEq, Repr

def rowStep (delta prevmul : Ball) (k : ℕ) (st : RowState) : RowState :=
  let nxt := divide (add (mul st.linear st.cur) (mul prevmul st.prev)) (k+1)
  let total := if (k+1)%2=0 then add st.total (divide nxt (k+2)) else st.total
  ⟨st.cur,nxt,total,add st.linear (neg delta)⟩

def rowRun (v0 linear delta prevmul : Ball) : ℕ → RowState
  | 0 => ⟨rat 0,v0,v0,linear⟩
  | k+1 => rowStep delta prevmul k (rowRun v0 linear delta prevmul k)

def oneBall : Ball := ⟨S,0,0⟩

def expPartial (a : Ball) : ℕ → Ball × Ball
  | 0 => (oneBall,oneBall)
  | n+1 =>
    let old := expPartial a n
    let term := divide (mul old.1 a) ((n:ℤ)+1)
    (term,add old.2 term)

def expSmallBall (a : Ball) : Ball := inflate (expPartial a 65).2 1

def invSqrtBall (q : ℚ) : Ball := ⟨(⌊(S:ℚ)^2/q⌋.toNat.sqrt:ℕ),0,1⟩

def piLiteral : Ball := ⟨5293573149418317542298390512263429447970605940330896264040670228392,0,40⟩

def logLiteral : Fin 9 → Ball := ![
  ⟨1167950688773872517954935089893261764285717328480531383045641523573,0,2⟩,
  ⟨102152285680453781289742197265004788081675664797197437885304295920,0,2⟩,
  ⟨289567110092429215761854265849342156048675887516962258531885174765,0,2⟩,
  ⟨458207404152443623006211256187349915550123679181971576719354400195,0,2⟩,
  ⟨611494547192584160660058210699448679788589530555606464928395372420,0,2⟩,
  ⟨751992280318710884182706556639528595491493545872788882629047756414,0,2⟩,
  ⟨881671378098611266924996631881649878330863039695390508369387796213,0,2⟩,
  ⟨1002079494214140419221133441572599248672408461139063827327298576521,0,2⟩,
  ⟨1114454237941838747637655617308929838116880763897668631350931393379,0,2⟩]

def imaginaryAxis (a : Ball) : Ball := ⟨0,a.x,a.r⟩

def phaseArgument (t : ℚ) (logC : Ball) : Ball := imaginaryAxis (divide (mul (rat t) logC) 128)

def squareLoop (a : Ball) : ℕ → Ball
  | 0 => a
  | k+1 => let x := squareLoop a k; mul x x

def phaseBall (t : ℚ) (logC : Ball) : Ball := squareLoop (expSmallBall (phaseArgument t logC)) 7

def decayUnitLiteral : Ball :=
  ⟨1384603815228745406453186750006690584349389574154019456037190054098,0,205⟩

def v0Ball (j n : ℕ) (c t : ℚ) (m : ℕ) (logC : Ball) : Ball :=
  let center := mul (phaseBall t logC) (mul (rat (c^(2*j))) (invSqrtBall c))
  mul center (powNat decayUnitLiteral (m*n))

def panelLower (k : ℕ) : ℚ := (2:ℚ)^(k/8) * (8+(k%8:ℕ))/8

def panelHalf (k : ℕ) : ℚ := (2:ℚ)^(k/8)/16

def panelCenter (k : ℕ) : ℚ := panelLower k + panelHalf k

def panelPowerIndex (n k : ℕ) : ℕ := n*2^(k/8)*(17+2*(k%8))

def iBall : Ball := ⟨0,S,0⟩

def ratioBall (c h : ℚ) : Ball := rat (h/c)

def linearBall (c h α t : ℚ) (n : ℕ) : Ball :=
  add (add (rat (α*h/c)) (mul iBall (rat (t*h/c)))) (neg (mul piLiteral (rat (n*h))))

def previousBall (c h : ℚ) (n : ℕ) : Ball :=
  neg (mul (mul piLiteral (rat (n*h))) (ratioBall c h))

def panelBall (v0 : Ball) (c h α t : ℚ) (n d : ℕ) : Ball :=
  mul (rat (2*h)) (rowRun v0 (linearBall c h α t n) (ratioBall c h) (previousBall c h n) d).total

def logIndex (k : ℕ) : Fin 9 := ⟨k%8+1,by omega⟩

def panelLogBall (k : ℕ) : Ball :=
  add (scale (logLiteral 0) (k/8:ℕ)) (logLiteral (logIndex k))

def upperMillis : Fin 3 → Fin 10 → ℕ := ![
  ![7536,9949,12103,15195,16763,18555,19806,21524,23796,25106],
  ![4118,7400,11249,12785,15075,16129,19092,20439,22219,23550],
  ![1727,6448,9100,10654,13324,15752,17514,18515,20568,21742]]

def zeroBall : Ball := ⟨0,0,0⟩

def sumBallRange (f : ℕ → Ball) : ℕ → Ball
  | 0 => zeroBall
  | k+1 => add (sumBallRange f k) (f k)

def finiteWeight (m : Fin 3) : Fin 61 → ℤ :=
  (![![0,4,-16,0,64,-56,0,0,-256,324,224,0,0,-952,0,0,1024,1288,-1296,0,-896,0,0,0,0,-1716,3808,0,0,328,0,0,-4096,0,-5152,0,5184,8648,0,0,3584,-12152,0,0,0,-4536,0,0,0,9604,6864,0,-15232,9928,0,0,0,0,-1312,0,0],
    ![0,4,64,0,1024,-4216,0,0,16384,26244,-67456,0,0,-1912,0,0,262144,-253432,419904,0,-1079296,0,0,0,0,2881164,-30592,0,0,-5631352,0,0,4194304,0,-4054912,0,6718464,3703688,0,0,-17268736,14311688,0,0,0,-27661176,0,0,0,23059204,46098624,0,-489472,-38482552,0,0,0,0,-90101632,0,0],
    ![0,4,-256,0,16384,94024,0,0,-1048576,2125764,-6017536,0,0,27645128,0,0,67108864,-189180152,-136048896,0,385122304,0,0,0,0,1233565644,-1769288192,0,0,-693759032,0,0,-4294967296,0,12107529728,0,8707129344,-8200370872,0,0,-24647827456,-9140260472,0,0,0,49968208584,0,0,0,55365148804,-78948201216,0,113234444288,-173850389432,0,0,0,0,44400578048,0,0]] : Fin 3 → Fin 61 → ℤ) m

def weightTable (m : Fin 3) (n : ℕ) : ℤ := if hn : n<61 then finiteWeight m ⟨n,hn⟩ else 0

def sampleBall (m : Fin 3) (milli n k : ℕ) : Ball :=
  let t := (milli:ℚ)/1000
  let α := ((2*(m.val+1):ℕ):ℚ)-1/2
  let v0 := v0Ball (m.val+1) n (panelCenter k) t (panelPowerIndex 1 k) (panelLogBall k)
  panelBall v0 (panelCenter k) (panelHalf k) α t n 72

def endpointSum (m : Fin 3) (milli : ℕ) : Ball :=
  sumBallRange (fun n =>
    let w := weightTable m n
    if w=0 then zeroBall else scale (sumBallRange (fun k =>
      if (n:ℚ)*panelLower k<64 then sampleBall m milli n k else zeroBall) 48) w) 61

def endpointMilli (m : Fin 3) (i : Fin 10) (upper : Bool) : ℕ :=
  upperMillis m i - (if upper then 0 else 1)

def guardUnits : ℤ := ceilDiv S (10^29)

def positiveEndpoint (i : Fin 10) (upper : Bool) : Bool := (i.val%2==0) != upper

def endpointGuard (m : Fin 3) (i : Fin 10) (upper : Bool) : Prop :=
  let a := endpointSum m (endpointMilli m i upper)
  if positiveEndpoint i upper then a.r+guardUnits < a.x else a.r+guardUnits < -a.x

def weightedShellBall (m : Fin 3) (milli n : ℕ) : Ball :=
  let w := weightTable m n
  if w=0 then zeroBall else scale (sumBallRange (fun k =>
    if (n:ℚ)*panelLower k<64 then sampleBall m milli n k else zeroBall) 48) w

def valueAt (table : Fin 61 → Ball) (n : ℕ) : Ball :=
  if h : n<61 then table ⟨n,h⟩ else zeroBall

instance (m : Fin 3) (i : Fin 10) (b : Bool) : Decidable (endpointGuard m i b) := by
  unfold endpointGuard; infer_instance

theorem sumBallRange_congr (N : ℕ) (f g : ℕ → Ball) (he : ∀ n<N, f n=g n) :
    sumBallRange f N = sumBallRange g N := by
  induction N with
  | zero => rfl
  | succ k ih => rw [sumBallRange,sumBallRange,ih (fun n hn => he n (by omega)),he k (by omega)]

theorem endpointSum_eq_table (m : Fin 3) (milli : ℕ) (table : Fin 61 → Ball)
    (ht : ∀ n : Fin 61, weightedShellBall m milli n.val = table n) :
    endpointSum m milli = sumBallRange (valueAt table) 61 := by
  apply sumBallRange_congr
  intro n hn
  exact (ht ⟨n,hn⟩).trans (by simp [valueAt,hn])

end A263979EndpointRuntime
namespace A263979EndpointRuntime

def realBall (a : Ball) : A263979Fixed.Ball := ⟨a.x,a.y,a.r⟩
def realState (s : RowState) : A263979Fixed.RowState :=
  ⟨realBall s.prev,realBall s.cur,realBall s.total,realBall s.linear⟩

@[simp] theorem ball_add (a b : Ball) :
    realBall (add a b) = A263979Fixed.add (realBall a) (realBall b) := rfl
@[simp] theorem ball_neg (a : Ball) : realBall (neg a) = A263979Fixed.neg (realBall a) := rfl
@[simp] theorem ball_scale (a : Ball) (n : ℤ) :
    realBall (scale a n)=A263979Fixed.scale (realBall a) n := rfl
@[simp] theorem ball_mul (a b : Ball) :
    realBall (mul a b)=A263979Fixed.mul (realBall a) (realBall b) := rfl
@[simp] theorem ball_div (a : Ball) (n : ℤ) :
    realBall (divide a n)=A263979Fixed.divide (realBall a) n := rfl
@[simp] theorem ball_rat (q : ℚ) : realBall (rat q)=A263979Fixed.rat q := rfl
@[simp] theorem ball_inflate (a : Ball) (n : ℤ) :
    realBall (inflate a n)=A263979Fixed.inflate (realBall a) n := rfl
@[simp] theorem ball_pi : realBall piLiteral = A263979Quadrature.piLiteral := rfl
@[simp] theorem ball_log (i : Fin 9) : realBall (logLiteral i) = A263979Quadrature.logLiteral i := by
  fin_cases i <;> rfl

@[simp] theorem ball_powLoop (acc a : Ball) (n : ℕ) :
    realBall (powLoop acc a n) = A263979Fixed.powLoop (realBall acc) (realBall a) n := by
  induction n using Nat.strong_induction_on generalizing acc a with
  | h n ih =>
    rw [powLoop,A263979Fixed.powLoop]
    split_ifs with hn hp
    · rfl
    · simpa only [ball_mul] using ih (n/2) (Nat.div_lt_self (by omega) (by decide)) (mul acc a) (mul a a)
    · simpa only [ball_mul] using ih (n/2) (Nat.div_lt_self (by omega) (by decide)) acc (mul a a)
@[simp] theorem ball_pow (a : Ball) (n : ℕ) :
    realBall (powNat a n) = A263979Fixed.powNat (realBall a) n := ball_powLoop one a n

private theorem partial_compat (a : Ball) (k : ℕ) :
    realBall (expPartial a k).1 = (A263979Fixed.expPartial (realBall a) k).1 ∧
    realBall (expPartial a k).2 = (A263979Fixed.expPartial (realBall a) k).2 := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih => simp only [expPartial,A263979Fixed.expPartial,ball_add,ball_div,ball_mul,ih.1,ih.2,and_self]

@[simp] theorem ball_expSmall (a : Ball) :
    realBall (expSmallBall a) = A263979Fixed.expSmallBall (realBall a) := by
  simp only [expSmallBall,A263979Fixed.expSmallBall,ball_inflate,(partial_compat a 65).2]

@[simp] theorem ball_squareLoop (a : Ball) (n : ℕ) :
    realBall (squareLoop a n) = A263979Fixed.squareLoop (realBall a) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [squareLoop,A263979Fixed.squareLoop,ball_mul,ih]

@[simp] theorem ball_phase (t : ℚ) (b : Ball) :
    realBall (phaseBall t b) = A263979Fixed.phaseBall t (realBall b) := by
  simp only [phaseBall,A263979Fixed.phaseBall,ball_squareLoop,ball_expSmall]
  rfl

@[simp] theorem ball_logPanel (k : ℕ) :
    realBall (panelLogBall k) = A263979Quadrature.panelLogBall k := by
  simp only [panelLogBall,A263979Quadrature.panelLogBall,ball_add,ball_scale,ball_log]
  rfl

@[simp] theorem ball_v0 (j n : ℕ) (c t : ℚ) (m : ℕ) (logC : Ball) :
    realBall (v0Ball j n c t m logC) = A263979Fixed.v0Ball j n c t m (realBall logC) := by
  simp only [v0Ball,A263979Fixed.v0Ball,ball_mul,ball_phase,ball_rat,ball_pow]
  rfl

private theorem step_compat (de p : Ball) (k : ℕ) (st : RowState) :
    realState (rowStep de p k st) = A263979Fixed.rowStep (realBall de) (realBall p) k (realState st) := by
  by_cases hk : (k+1)%2=0 <;> simp [realState,rowStep,A263979Fixed.rowStep,hk]

private theorem run_compat (v l de p : Ball) (k : ℕ) :
    realState (rowRun v l de p k) =
      A263979Fixed.rowRun (realBall v) (realBall l) (realBall de) (realBall p) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [rowRun,A263979Fixed.rowRun,step_compat,ih]

@[simp] theorem ball_panel (v : Ball) (c h α t : ℚ) (n d : ℕ) :
    realBall (panelBall v c h α t n d) = A263979Quadrature.panelBall (realBall v) c h α t n d := by
  simp only [panelBall,A263979Quadrature.panelBall,ball_mul,ball_rat]
  congr 1
  exact congrArg A263979Fixed.RowState.total
    (run_compat v (linearBall c h α t n) (ratioBall c h) (previousBall c h n) d)

@[simp] theorem ball_sample (m : Fin 3) (t n k : ℕ) :
    realBall (sampleBall m t n k) = A263979Quadrature.sampleBall m t n k := by
  simp only [sampleBall,A263979Quadrature.sampleBall,ball_panel,ball_v0,ball_logPanel]
  rfl

theorem ball_sum (f : ℕ → Ball) (N : ℕ) :
    realBall (sumBallRange f N) = A263979Quadrature.sumBallRange (fun i => realBall (f i)) N := by
  induction N with
  | zero => rfl
  | succ k ih => rw [sumBallRange,A263979Quadrature.sumBallRange,ball_add,ih]

theorem endpointSum_agrees (m : Fin 3) (milli : ℕ) :
    realBall (endpointSum m milli) = A263979Quadrature.endpointSum m milli := by
  unfold endpointSum A263979Quadrature.endpointSum
  rw [ball_sum]
  congr 1
  funext n
  dsimp only
  change realBall (if weightTable m n=0 then _ else _) = (if weightTable m n=0 then _ else _)
  split_ifs with hw
  · rfl
  · rw [ball_scale,ball_sum]
    congr 2
    funext k
    change realBall (if (n:ℚ)*panelLower k<64 then _ else _) = (if (n:ℚ)*panelLower k<64 then _ else _)
    split_ifs with hk
    · apply ball_sample
    · rfl

theorem endpointGuard_agrees (m : Fin 3) (i : Fin 10) (b : Bool) :
    endpointGuard m i b ↔ A263979Quadrature.endpointGuard m i b := by
  unfold endpointGuard A263979Quadrature.endpointGuard
  rw [← endpointSum_agrees]
  rfl

end A263979EndpointRuntime
namespace A263979EndpointRuntime

private theorem add_assocB (a b c : Ball) : add (add a b) c = add a (add b c) := by
  simp [add,add_assoc]

private theorem add_zeroB (a : Ball) : add a zeroBall = a := by cases a; simp [add,zeroBall]
private theorem add_zeroL (a : Ball) : add zeroBall a = a := by cases a; simp [add,zeroBall]

private theorem sum_add (f : ℕ → Ball) (a b : ℕ) :
    sumBallRange f (a+b) = add (sumBallRange f a) (sumBallRange (fun k => f (a+k)) b) := by
  induction b with
  | zero => simp [sumBallRange,add_zeroB]
  | succ k ih =>
    rw [Nat.add_succ,sumBallRange,ih,sumBallRange,add_assocB]
  
private theorem sum_blocks (f : ℕ → Ball) (N : ℕ) :
    sumBallRange f (4*N) = sumBallRange (fun b => sumBallRange (fun k => f (4*b+k)) 4) N := by
  induction N with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ,sum_add,ih]; rfl

def numericalCell (m : Fin 3) (milli n k : ℕ) : Ball :=
  if (n:ℚ)*panelLower k<64 then sampleBall m milli n k else zeroBall

def fourCells (m : Fin 3) (milli n block : ℕ) : Ball :=
  sumBallRange (fun k => numericalCell m milli n (4*block+k)) 4

def blockAt (v : Fin 12 → Ball) (k : ℕ) : Ball := if hk : k<12 then v ⟨k,hk⟩ else zeroBall

theorem shell_from_blocks (m : Fin 3) (milli n : ℕ) (v : Fin 12 → Ball) (w : Ball)
    (ht : ∀ b : Fin 12, fourCells m milli n b.val = v b)
    (hw : scale (sumBallRange (blockAt v) 12) (weightTable m n) = w)
    (hn : weightTable m n ≠ 0) :
    weightedShellBall m milli n = w := by
  unfold weightedShellBall
  simp only [hn,if_false]
  change scale (sumBallRange (numericalCell m milli n) (4*12)) _ = _
  rw [sum_blocks]
  refine Eq.trans (congrArg (fun s => scale s (weightTable m n)) ?_) hw
  apply sumBallRange_congr
  intro k hk
  exact (ht ⟨k,hk⟩).trans (by simp [blockAt,hk])

end A263979EndpointRuntime
namespace A263979EndpointRuntime

def fast20Shells : Fin 61 → Ball := ![⟨0,0,0⟩,⟨-31883271554138950550097207758160844321943369614463613534211034548,136116562317292468348356836164331835305453162190545598297110444192,23254631236⟩,⟨31420373949950732185668846640360385764628367822705662414433613120,33906553220552018696393536856114296587263206397864818449072384128,15443477440⟩,⟨0,0,0⟩,⟨561001289021701566931026657291887297747639665013385753575335936,224221368915420442131559829864554828881168480362703060759030784,10980802560⟩,⟨-79115400573706853245411135499522970403441177237072345157209808,-24245282029663117263218449682391888520557387179673882695381016,76665746600⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨14949906397009840176601218131535236085765693528975221768192,2698139696365800267013030672829461602353777615141940002816,8020344832⟩,⟨911122457585354727912055975685415648215402176482747384144,144609489191628099412993667784423504921103788093050891796,18630904284⟩,⟨-90337211506228669616519506462225485982425106055212795008,-12794342411108910958534064043998373581254863604774377856,53218129536⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-156013803765628776079604412163775578639044164222664,-16698330811510698364096383857934680904254453652584,2995383176⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1384821055486317133260001319803433775422137958400,119098923143270769453460518390882530298019971072,6030098432⟩,⟨-54268794255782670774883760459875876600420173752,-4380306392517233140169667693314967445729419624,8201312952⟩,⟨3658670688199984977245293570844107546432100352,278201070860181467138598191619599036321414400,14027732928⟩,⟨0,0,0⟩,⟨-15722772002137916169204601383973035647150080,-1071377359695595199542683869514608677066752,36297803776⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨5011313841382946405004927074467918152,271074428866384039173544436887698552,277919960604⟩,⟨-2207599622906070161783756402234880,-114684499150803656788013740073728,2256190592⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-29284950364602085724677078656264,-1359752091704262929674898782320,479819347160⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1589976032257286236207579136,66735889680478402164817920,5536481280⟩,⟨0,0,0⟩,⟨-2696598163048256506642944,-106373402356336558585856,7331280896⟩,⟨0,0,0⟩,⟨7866846818319727927296,292711321936719839232,12980072448⟩,⟨182202295905474972088,6592324175501055280,6288862224⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-63282317762854912,-2114559986991104,35159146496⟩,⟨2209720734420864,72001486925416,40172908216⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-11341082160,304272936,96675810120⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,126733385184⟩,⟨0,0,279864746304⟩,⟨0,0,0⟩,⟨0,0,2542317568⟩,⟨0,0,241401048696⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,621971565696⟩,⟨0,0,0⟩,⟨0,0,0⟩]

end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell0 : weightedShellBall 1 4117 0 = fast20Shells 0 := by decide +kernel

private def fast20Blocks1 : Fin 12 → Ball := ![⟨20320437602386999861418544192714792639260168419000071099496546546,24157211569898972142364467202294902630251248264758587311438944862,1266⟩,⟨-14235839587230385921637438610802343591660293874314355798351219848,18212016843546088865970862919323030312586201670048639683887905013,1302⟩,⟨-14940052810283788251135641446853564565501334246799077006322160533,-5790686829204784230624457298162788772425492004203835398012231398,1241⟩,⟨588320770504126945196337306323948485303697997363237519290579385,-2490696962175000435158707222391383405212072599211851373454487662,623⟩,⟨295810978660428762445483404730065599213932207033282518872405678,-60826680512643176771727171316854154389717187190424814757583647,3005⟩,⟨513475119542432153966411460209141696059703273230015997007103,2115840283082314014696271596151971547348075255376166946921837,8072⟩,⟨-8317601745169083526378775814391373902961068240196670968151,6797605873891832411246258128848581138956756320971709082929,80198⟩,⟨-89916969300003276647355537313094141647520430889564637,-118471068081196622555732084716239890017013516354385086,231396⟩,⟨672417976400901583091467260263908513923406693860,-1216457140321087178110181892855858311587765935322,4602704⟩,⟨57408268048809548324523482080813311744,37124681588105900766016782776410185150,13841450⟩,⟨-387884094888527109195389784,2216867351282129354229194372,1380006032⟩,⟨0,0,4414880520⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell1Block0 : fourCells 1 4117 1 0 = fast20Blocks1 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell1Block1 : fourCells 1 4117 1 1 = fast20Blocks1 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell1Block2 : fourCells 1 4117 1 2 = fast20Blocks1 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell1Block3 : fourCells 1 4117 1 3 = fast20Blocks1 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell1Block4 : fourCells 1 4117 1 4 = fast20Blocks1 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell1Block5 : fourCells 1 4117 1 5 = fast20Blocks1 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell1Block6 : fourCells 1 4117 1 6 = fast20Blocks1 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell1Block7 : fourCells 1 4117 1 7 = fast20Blocks1 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell1Block8 : fourCells 1 4117 1 8 = fast20Blocks1 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell1Block9 : fourCells 1 4117 1 9 = fast20Blocks1 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell1Block10 : fourCells 1 4117 1 10 = fast20Blocks1 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell1Block11 : fourCells 1 4117 1 11 = fast20Blocks1 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell1 : weightedShellBall 1 4117 1 = fast20Shells 1 := by
  apply shell_from_blocks 1 4117 1 fast20Blocks1 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast20Shell1Block0
  · exact fast20Shell1Block1
  · exact fast20Shell1Block2
  · exact fast20Shell1Block3
  · exact fast20Shell1Block4
  · exact fast20Shell1Block5
  · exact fast20Shell1Block6
  · exact fast20Shell1Block7
  · exact fast20Shell1Block8
  · exact fast20Shell1Block9
  · exact fast20Shell1Block10
  · exact fast20Shell1Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast20Blocks2 : Fin 12 → Ball := ![⟨560421661003829963416369119582374614183474626600043592321214074,432859640053299624159961594059036941738402952307068468523969036,98⟩,⟨-56185211757925695442490732514343731575279862002094116555396905,98161043738496401353618810141454997409526821442212841798658424,86⟩,⟨-13298336499338900461345643225499213095942801732514329999166994,-1134503513387896737262476667314611827605658907592025283341914,243⟩,⟨4792458159404911531811163410017864660196333244293654133609,-96102538850475096855313464884650630231146179473739063109998,486⟩,⟨437760931873258733819513814602184071324482382319534183906,-183674580977738394589209390049178224250431241472909012560,3828⟩,⟨2323588477064048124089267415379477581071335084662124,6148573080477174417228362386065372023386900243409742,10810⟩,⟨-43758786691921396059454664977298075771468029798,43109603816394218952609295190623779840305877115,213634⟩,⟨-1966818469993635203548239187041621493,-2293564058242168992934206547028859341,606952⟩,⟨44255466813957839695546682,-89072687977296478320834502,61902562⟩,⟨0,0,178565636⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell2Block0 : fourCells 1 4117 2 0 = fast20Blocks2 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell2Block1 : fourCells 1 4117 2 1 = fast20Blocks2 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell2Block2 : fourCells 1 4117 2 2 = fast20Blocks2 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell2Block3 : fourCells 1 4117 2 3 = fast20Blocks2 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell2Block4 : fourCells 1 4117 2 4 = fast20Blocks2 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell2Block5 : fourCells 1 4117 2 5 = fast20Blocks2 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell2Block6 : fourCells 1 4117 2 6 = fast20Blocks2 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell2Block7 : fourCells 1 4117 2 7 = fast20Blocks2 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell2Block8 : fourCells 1 4117 2 8 = fast20Blocks2 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell2Block9 : fourCells 1 4117 2 9 = fast20Blocks2 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell2Block10 : fourCells 1 4117 2 10 = fast20Blocks2 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell2Block11 : fourCells 1 4117 2 11 = fast20Blocks2 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell2 : weightedShellBall 1 4117 2 = fast20Shells 2 := by
  apply shell_from_blocks 1 4117 2 fast20Blocks2 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast20Shell2Block0
  · exact fast20Shell2Block1
  · exact fast20Shell2Block2
  · exact fast20Shell2Block3
  · exact fast20Shell2Block4
  · exact fast20Shell2Block5
  · exact fast20Shell2Block6
  · exact fast20Shell2Block7
  · exact fast20Shell2Block8
  · exact fast20Shell2Block9
  · exact fast20Shell2Block10
  · exact fast20Shell2Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell3 : weightedShellBall 1 4117 3 = fast20Shells 3 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast20Blocks4 : Fin 12 → Ball := ![⟨549282719953939746942688255550029122337772995405665468912418,214951668687639624627890433565790222641384578865988717649659,72⟩,⟨-1409043550543668332543501517266360502743612870277329318008,4012222274346056287322605547864978711373899929434697948717,82⟩,⟨-20855071837204990059230619167209075362796248514524866357,2289909185725531339863850529661987671199109263409692930,281⟩,⟨-21305832419687906789064626970760112329796585627509,-289704853266729931701549575643607261111747164365401,614⟩,⟨2395255683048824067560077625071466271876431178,-1277660721696781720624116214181103422177129347,9848⟩,⟨54563010206333227544454240234796820,121871189658279536327185722078265931,28012⟩,⟨-2993079729512954615352628,3219121531228962645710002,2864731⟩,⟨0,0,7819800⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell4Block0 : fourCells 1 4117 4 0 = fast20Blocks4 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell4Block1 : fourCells 1 4117 4 1 = fast20Blocks4 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell4Block2 : fourCells 1 4117 4 2 = fast20Blocks4 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell4Block3 : fourCells 1 4117 4 3 = fast20Blocks4 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell4Block4 : fourCells 1 4117 4 4 = fast20Blocks4 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell4Block5 : fourCells 1 4117 4 5 = fast20Blocks4 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell4Block6 : fourCells 1 4117 4 6 = fast20Blocks4 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell4Block7 : fourCells 1 4117 4 7 = fast20Blocks4 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell4Block8 : fourCells 1 4117 4 8 = fast20Blocks4 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell4Block9 : fourCells 1 4117 4 9 = fast20Blocks4 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell4Block10 : fourCells 1 4117 4 10 = fast20Blocks4 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell4Block11 : fourCells 1 4117 4 11 = fast20Blocks4 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell4 : weightedShellBall 1 4117 4 = fast20Shells 4 := by
  apply shell_from_blocks 1 4117 4 fast20Blocks4 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast20Shell4Block0
  · exact fast20Shell4Block1
  · exact fast20Shell4Block2
  · exact fast20Shell4Block3
  · exact fast20Shell4Block4
  · exact fast20Shell4Block5
  · exact fast20Shell4Block6
  · exact fast20Shell4Block7
  · exact fast20Shell4Block8
  · exact fast20Shell4Block9
  · exact fast20Shell4Block10
  · exact fast20Shell4Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast20Blocks5 : Fin 12 → Ball := ![⟨18774010039788727924361752027537604959505199257996870812693,5722291077690773593080732709677926176777091085576250832871,71⟩,⟨-8467295686687838492532018112194835369216180413867313458,28482903140127345392162232934231995758772701720970989338,84⟩,⟨-30274055922618990456958725956069705032174479501734471,4489221397606780331288623991321255299998763671875774,318⟩,⟨-1797443664958798630436895433372162669453268575,-18352321689706239868627744137143057328760392371,727⟩,⟨6532670012523428754078100899831418726569,-3635045209017130578183259534650360451754,17743⟩,⟨289002351544590734004153450,626029799966283973304683349,50298⟩,⟨-28657833530570,31355236195094,11904416⟩,⟨0,0,6210818⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell5Block0 : fourCells 1 4117 5 0 = fast20Blocks5 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell5Block1 : fourCells 1 4117 5 1 = fast20Blocks5 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell5Block2 : fourCells 1 4117 5 2 = fast20Blocks5 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell5Block3 : fourCells 1 4117 5 3 = fast20Blocks5 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell5Block4 : fourCells 1 4117 5 4 = fast20Blocks5 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell5Block5 : fourCells 1 4117 5 5 = fast20Blocks5 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell5Block6 : fourCells 1 4117 5 6 = fast20Blocks5 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell5Block7 : fourCells 1 4117 5 7 = fast20Blocks5 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell5Block8 : fourCells 1 4117 5 8 = fast20Blocks5 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell5Block9 : fourCells 1 4117 5 9 = fast20Blocks5 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell5Block10 : fourCells 1 4117 5 10 = fast20Blocks5 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell5Block11 : fourCells 1 4117 5 11 = fast20Blocks5 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell5 : weightedShellBall 1 4117 5 = fast20Shells 5 := by
  apply shell_from_blocks 1 4117 5 fast20Blocks5 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast20Shell5Block0
  · exact fast20Shell5Block1
  · exact fast20Shell5Block2
  · exact fast20Shell5Block3
  · exact fast20Shell5Block4
  · exact fast20Shell5Block5
  · exact fast20Shell5Block6
  · exact fast20Shell5Block7
  · exact fast20Shell5Block8
  · exact fast20Shell5Block9
  · exact fast20Shell5Block10
  · exact fast20Shell5Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell6 : weightedShellBall 1 4117 6 = fast20Shells 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell7 : weightedShellBall 1 4117 7 = fast20Shells 7 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast20Blocks8 : Fin 12 → Ball := ![⟨912472605564108564775923804594183166782308217169234852,164668834274960062863805119828083773805147728253819639,74⟩,⟨-2732582206083919935475704292732659925845559461693,12543652970378183000681932642386969576459213011471,90⟩,⟨-117532352888822594957897379418534329028834582,24083735412475253580775552550411868948436242,554⟩,⟨-782791333574095894129465112390430,-5849007439214043272039696680361191,1422⟩,⟨167228065628927962068416,-98851550058175216965487,129367⟩,⟨0,0,358016⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell8Block0 : fourCells 1 4117 8 0 = fast20Blocks8 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell8Block1 : fourCells 1 4117 8 1 = fast20Blocks8 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell8Block2 : fourCells 1 4117 8 2 = fast20Blocks8 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell8Block3 : fourCells 1 4117 8 3 = fast20Blocks8 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell8Block4 : fourCells 1 4117 8 4 = fast20Blocks8 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell8Block5 : fourCells 1 4117 8 5 = fast20Blocks8 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell8Block6 : fourCells 1 4117 8 6 = fast20Blocks8 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell8Block7 : fourCells 1 4117 8 7 = fast20Blocks8 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell8Block8 : fourCells 1 4117 8 8 = fast20Blocks8 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell8Block9 : fourCells 1 4117 8 9 = fast20Blocks8 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell8Block10 : fourCells 1 4117 8 10 = fast20Blocks8 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell8Block11 : fourCells 1 4117 8 11 = fast20Blocks8 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell8 : weightedShellBall 1 4117 8 = fast20Shells 8 := by
  apply shell_from_blocks 1 4117 8 fast20Blocks8 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast20Shell8Block0
  · exact fast20Shell8Block1
  · exact fast20Shell8Block2
  · exact fast20Shell8Block3
  · exact fast20Shell8Block4
  · exact fast20Shell8Block5
  · exact fast20Shell8Block6
  · exact fast20Shell8Block7
  · exact fast20Shell8Block8
  · exact fast20Shell8Block9
  · exact fast20Shell8Block10
  · exact fast20Shell8Block11

private def fast20Blocks9 : Fin 12 → Ball := ![⟨34717382627919957248481980315326601366971154937042927,5510092876976560483217598816826777937673040448738143,74⟩,⟨-20274984900882363615197339380074825853602902833,99517114895512516014407384679776530667093927997,95⟩,⟨-193297186417956928375531239204722159812748,41606777205139067528092705956369289891238,702⟩,⟨-58559775703362650106652491037,-417137631048934208203293319443,1856⟩,⟨514990817543807167,-307735756023118026,261765⟩,⟨0,0,445419⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell9Block0 : fourCells 1 4117 9 0 = fast20Blocks9 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell9Block1 : fourCells 1 4117 9 1 = fast20Blocks9 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell9Block2 : fourCells 1 4117 9 2 = fast20Blocks9 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell9Block3 : fourCells 1 4117 9 3 = fast20Blocks9 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell9Block4 : fourCells 1 4117 9 4 = fast20Blocks9 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell9Block5 : fourCells 1 4117 9 5 = fast20Blocks9 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell9Block6 : fourCells 1 4117 9 6 = fast20Blocks9 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell9Block7 : fourCells 1 4117 9 7 = fast20Blocks9 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell9Block8 : fourCells 1 4117 9 8 = fast20Blocks9 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell9Block9 : fourCells 1 4117 9 9 = fast20Blocks9 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell9Block10 : fourCells 1 4117 9 10 = fast20Blocks9 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell9Block11 : fourCells 1 4117 9 11 = fast20Blocks9 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell9 : weightedShellBall 1 4117 9 = fast20Shells 9 := by
  apply shell_from_blocks 1 4117 9 fast20Blocks9 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast20Shell9Block0
  · exact fast20Shell9Block1
  · exact fast20Shell9Block2
  · exact fast20Shell9Block3
  · exact fast20Shell9Block4
  · exact fast20Shell9Block5
  · exact fast20Shell9Block6
  · exact fast20Shell9Block7
  · exact fast20Shell9Block8
  · exact fast20Shell9Block9
  · exact fast20Shell9Block10
  · exact fast20Shell9Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast20Blocks10 : Fin 12 → Ball := ![⟨1339202174799908328440312801364409909165437404249404,189668649641643065095118599544776219303056429064881,77⟩,⟨-154130873401946526494614062587778061397354630,800238338702854895687600331509188121595090313,95⟩,⟨-322438108475781987510545217543642066797,72059115540534933216587201449193570958,911⟩,⟨-4390661047067652469033874,-30154724138075806877961172,2466⟩,⟨1607848145840,-969064789079,536639⟩,⟨0,0,248743⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell10Block0 : fourCells 1 4117 10 0 = fast20Blocks10 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell10Block1 : fourCells 1 4117 10 1 = fast20Blocks10 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell10Block2 : fourCells 1 4117 10 2 = fast20Blocks10 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell10Block3 : fourCells 1 4117 10 3 = fast20Blocks10 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell10Block4 : fourCells 1 4117 10 4 = fast20Blocks10 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell10Block5 : fourCells 1 4117 10 5 = fast20Blocks10 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell10Block6 : fourCells 1 4117 10 6 = fast20Blocks10 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell10Block7 : fourCells 1 4117 10 7 = fast20Blocks10 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell10Block8 : fourCells 1 4117 10 8 = fast20Blocks10 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell10Block9 : fourCells 1 4117 10 9 = fast20Blocks10 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell10Block10 : fourCells 1 4117 10 10 = fast20Blocks10 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell10Block11 : fourCells 1 4117 10 11 = fast20Blocks10 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell10 : weightedShellBall 1 4117 10 = fast20Shells 10 := by
  apply shell_from_blocks 1 4117 10 fast20Blocks10 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast20Shell10Block0
  · exact fast20Shell10Block1
  · exact fast20Shell10Block2
  · exact fast20Shell10Block3
  · exact fast20Shell10Block4
  · exact fast20Shell10Block5
  · exact fast20Shell10Block6
  · exact fast20Shell10Block7
  · exact fast20Shell10Block8
  · exact fast20Shell10Block9
  · exact fast20Shell10Block10
  · exact fast20Shell10Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell11 : weightedShellBall 1 4117 11 = fast20Shells 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell12 : weightedShellBall 1 4117 12 = fast20Shells 12 := by decide +kernel

private def fast20Blocks13 : Fin 12 → Ball := ![⟨81597177776630956583242232720392898438767311793,8733436175949655215640330307451823299039780877,82⟩,⟨-74942264575306017474902417429463932689,440949245220096451815615857332573367697,109⟩,⟨-1589733070808369360586565292028,382305259643634570405852870091,2204⟩,⟨-1887673147629,-12070805739558,6216⟩,⟨0,0,1558012⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell13Block0 : fourCells 1 4117 13 0 = fast20Blocks13 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell13Block1 : fourCells 1 4117 13 1 = fast20Blocks13 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell13Block2 : fourCells 1 4117 13 2 = fast20Blocks13 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell13Block3 : fourCells 1 4117 13 3 = fast20Blocks13 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell13Block4 : fourCells 1 4117 13 4 = fast20Blocks13 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell13Block5 : fourCells 1 4117 13 5 = fast20Blocks13 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell13Block6 : fourCells 1 4117 13 6 = fast20Blocks13 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell13Block7 : fourCells 1 4117 13 7 = fast20Blocks13 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell13Block8 : fourCells 1 4117 13 8 = fast20Blocks13 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell13Block9 : fourCells 1 4117 13 9 = fast20Blocks13 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell13Block10 : fourCells 1 4117 13 10 = fast20Blocks13 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell13Block11 : fourCells 1 4117 13 11 = fast20Blocks13 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell13 : weightedShellBall 1 4117 13 = fast20Shells 13 := by
  apply shell_from_blocks 1 4117 13 fast20Blocks13 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast20Shell13Block0
  · exact fast20Shell13Block1
  · exact fast20Shell13Block2
  · exact fast20Shell13Block3
  · exact fast20Shell13Block4
  · exact fast20Shell13Block5
  · exact fast20Shell13Block6
  · exact fast20Shell13Block7
  · exact fast20Shell13Block8
  · exact fast20Shell13Block9
  · exact fast20Shell13Block10
  · exact fast20Shell13Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell14 : weightedShellBall 1 4117 14 = fast20Shells 14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell15 : weightedShellBall 1 4117 15 = fast20Shells 15 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast20Blocks16 : Fin 12 → Ball := ![⟨5282673093783806920620436963737010420545285,454326336195841333441513877379775571387753,91⟩,⟨-40226547763594410352520596395418,257675700909501382099177802090562,131⟩,⟨-8326776546439838561267,2090355720641239780123,5926⟩,⟨0,0,16855⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell16Block0 : fourCells 1 4117 16 0 = fast20Blocks16 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell16Block1 : fourCells 1 4117 16 1 = fast20Blocks16 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell16Block2 : fourCells 1 4117 16 2 = fast20Blocks16 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell16Block3 : fourCells 1 4117 16 3 = fast20Blocks16 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell16Block4 : fourCells 1 4117 16 4 = fast20Blocks16 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell16Block5 : fourCells 1 4117 16 5 = fast20Blocks16 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell16Block6 : fourCells 1 4117 16 6 = fast20Blocks16 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell16Block7 : fourCells 1 4117 16 7 = fast20Blocks16 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell16Block8 : fourCells 1 4117 16 8 = fast20Blocks16 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell16Block9 : fourCells 1 4117 16 9 = fast20Blocks16 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell16Block10 : fourCells 1 4117 16 10 = fast20Blocks16 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell16Block11 : fourCells 1 4117 16 11 = fast20Blocks16 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell16 : weightedShellBall 1 4117 16 = fast20Shells 16 := by
  apply shell_from_blocks 1 4117 16 fast20Blocks16 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast20Shell16Block0
  · exact fast20Shell16Block1
  · exact fast20Shell16Block2
  · exact fast20Shell16Block3
  · exact fast20Shell16Block4
  · exact fast20Shell16Block5
  · exact fast20Shell16Block6
  · exact fast20Shell16Block7
  · exact fast20Shell16Block8
  · exact fast20Shell16Block9
  · exact fast20Shell16Block10
  · exact fast20Shell16Block11

private def fast20Blocks17 : Fin 12 → Ball := ![⟨214135524542546968497686013552921485919349,17283951481921179601865255892959967737686,95⟩,⟨-331815025009083343655124244354,2174093055765702684610367446165,143⟩,⟨-14596881683907208234,3703553948050204456,8363⟩,⟨0,0,23760⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell17Block0 : fourCells 1 4117 17 0 = fast20Blocks17 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell17Block1 : fourCells 1 4117 17 1 = fast20Blocks17 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell17Block2 : fourCells 1 4117 17 2 = fast20Blocks17 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell17Block3 : fourCells 1 4117 17 3 = fast20Blocks17 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell17Block4 : fourCells 1 4117 17 4 = fast20Blocks17 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell17Block5 : fourCells 1 4117 17 5 = fast20Blocks17 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell17Block6 : fourCells 1 4117 17 6 = fast20Blocks17 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell17Block7 : fourCells 1 4117 17 7 = fast20Blocks17 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell17Block8 : fourCells 1 4117 17 8 = fast20Blocks17 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell17Block9 : fourCells 1 4117 17 9 = fast20Blocks17 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell17Block10 : fourCells 1 4117 17 10 = fast20Blocks17 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell17Block11 : fourCells 1 4117 17 11 = fast20Blocks17 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell17 : weightedShellBall 1 4117 17 = fast20Shells 17 := by
  apply shell_from_blocks 1 4117 17 fast20Blocks17 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast20Shell17Block0
  · exact fast20Shell17Block1
  · exact fast20Shell17Block2
  · exact fast20Shell17Block3
  · exact fast20Shell17Block4
  · exact fast20Shell17Block5
  · exact fast20Shell17Block6
  · exact fast20Shell17Block7
  · exact fast20Shell17Block8
  · exact fast20Shell17Block9
  · exact fast20Shell17Block10
  · exact fast20Shell17Block11

private def fast20Blocks18 : Fin 12 → Ball := ![⟨8713112254708554804374617931857740744069,662534938587035515603383243793507888943,99⟩,⟨-2753056248131030394793798277,18411127292601146777417430897,154⟩,⟨-25684508339353504,6577887577186260,11863⟩,⟨0,0,21291⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell18Block0 : fourCells 1 4117 18 0 = fast20Blocks18 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell18Block1 : fourCells 1 4117 18 1 = fast20Blocks18 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell18Block2 : fourCells 1 4117 18 2 = fast20Blocks18 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell18Block3 : fourCells 1 4117 18 3 = fast20Blocks18 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell18Block4 : fourCells 1 4117 18 4 = fast20Blocks18 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell18Block5 : fourCells 1 4117 18 5 = fast20Blocks18 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell18Block6 : fourCells 1 4117 18 6 = fast20Blocks18 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell18Block7 : fourCells 1 4117 18 7 = fast20Blocks18 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell18Block8 : fourCells 1 4117 18 8 = fast20Blocks18 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell18Block9 : fourCells 1 4117 18 9 = fast20Blocks18 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell18Block10 : fourCells 1 4117 18 10 = fast20Blocks18 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell18Block11 : fourCells 1 4117 18 11 = fast20Blocks18 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell18 : weightedShellBall 1 4117 18 = fast20Shells 18 := by
  apply shell_from_blocks 1 4117 18 fast20Blocks18 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast20Shell18Block0
  · exact fast20Shell18Block1
  · exact fast20Shell18Block2
  · exact fast20Shell18Block3
  · exact fast20Shell18Block4
  · exact fast20Shell18Block5
  · exact fast20Shell18Block6
  · exact fast20Shell18Block7
  · exact fast20Shell18Block8
  · exact fast20Shell18Block9
  · exact fast20Shell18Block10
  · exact fast20Shell18Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell19 : weightedShellBall 1 4117 19 = fast20Shells 19 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast20Blocks20 : Fin 12 → Ball := ![⟨14567618153072117166477008894609962799,992663143098979887400366833396653151,113⟩,⟨-192347701991225098241747,1332908665479650765624204,185⟩,⟨-80293345697,20887874482,24186⟩,⟨0,0,9147⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell20Block0 : fourCells 1 4117 20 0 = fast20Blocks20 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell20Block1 : fourCells 1 4117 20 1 = fast20Blocks20 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell20Block2 : fourCells 1 4117 20 2 = fast20Blocks20 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell20Block3 : fourCells 1 4117 20 3 = fast20Blocks20 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell20Block4 : fourCells 1 4117 20 4 = fast20Blocks20 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell20Block5 : fourCells 1 4117 20 5 = fast20Blocks20 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell20Block6 : fourCells 1 4117 20 6 = fast20Blocks20 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell20Block7 : fourCells 1 4117 20 7 = fast20Blocks20 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell20Block8 : fourCells 1 4117 20 8 = fast20Blocks20 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell20Block9 : fourCells 1 4117 20 9 = fast20Blocks20 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell20Block10 : fourCells 1 4117 20 10 = fast20Blocks20 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell20Block11 : fourCells 1 4117 20 11 = fast20Blocks20 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell20 : weightedShellBall 1 4117 20 = fast20Shells 20 := by
  apply shell_from_blocks 1 4117 20 fast20Blocks20 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast20Shell20Block0
  · exact fast20Shell20Block1
  · exact fast20Shell20Block2
  · exact fast20Shell20Block3
  · exact fast20Shell20Block4
  · exact fast20Shell20Block5
  · exact fast20Shell20Block6
  · exact fast20Shell20Block7
  · exact fast20Shell20Block8
  · exact fast20Shell20Block9
  · exact fast20Shell20Block10
  · exact fast20Shell20Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell21 : weightedShellBall 1 4117 21 = fast20Shells 21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell22 : weightedShellBall 1 4117 22 = fast20Shells 22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell23 : weightedShellBall 1 4117 23 = fast20Shells 23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell24 : weightedShellBall 1 4117 24 = fast20Shells 24 := by decide +kernel

private def fast20Blocks25 : Fin 12 → Ball := ![⟨1739336546403795975905759065943,94085039541790700041467623348,171⟩,⟨-8371482268625,62016348050070,329⟩,⟨0,0,95961⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell25Block0 : fourCells 1 4117 25 0 = fast20Blocks25 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell25Block1 : fourCells 1 4117 25 1 = fast20Blocks25 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell25Block2 : fourCells 1 4117 25 2 = fast20Blocks25 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell25Block3 : fourCells 1 4117 25 3 = fast20Blocks25 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell25Block4 : fourCells 1 4117 25 4 = fast20Blocks25 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell25Block5 : fourCells 1 4117 25 5 = fast20Blocks25 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell25Block6 : fourCells 1 4117 25 6 = fast20Blocks25 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell25Block7 : fourCells 1 4117 25 7 = fast20Blocks25 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell25Block8 : fourCells 1 4117 25 8 = fast20Blocks25 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell25Block9 : fourCells 1 4117 25 9 = fast20Blocks25 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell25Block10 : fourCells 1 4117 25 10 = fast20Blocks25 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell25Block11 : fourCells 1 4117 25 11 = fast20Blocks25 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell25 : weightedShellBall 1 4117 25 = fast20Shells 25 := by
  apply shell_from_blocks 1 4117 25 fast20Blocks25 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast20Shell25Block0
  · exact fast20Shell25Block1
  · exact fast20Shell25Block2
  · exact fast20Shell25Block3
  · exact fast20Shell25Block4
  · exact fast20Shell25Block5
  · exact fast20Shell25Block6
  · exact fast20Shell25Block7
  · exact fast20Shell25Block8
  · exact fast20Shell25Block9
  · exact fast20Shell25Block10
  · exact fast20Shell25Block11

private def fast20Blocks26 : Fin 12 → Ball := ![⟨72162644577212021573305080036,3748839538140809375505759808,189⟩,⟨-71482498896,535190296026,377⟩,⟨0,0,73185⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell26Block0 : fourCells 1 4117 26 0 = fast20Blocks26 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell26Block1 : fourCells 1 4117 26 1 = fast20Blocks26 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell26Block2 : fourCells 1 4117 26 2 = fast20Blocks26 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell26Block3 : fourCells 1 4117 26 3 = fast20Blocks26 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell26Block4 : fourCells 1 4117 26 4 = fast20Blocks26 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell26Block5 : fourCells 1 4117 26 5 = fast20Blocks26 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell26Block6 : fourCells 1 4117 26 6 = fast20Blocks26 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell26Block7 : fourCells 1 4117 26 7 = fast20Blocks26 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell26Block8 : fourCells 1 4117 26 8 = fast20Blocks26 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell26Block9 : fourCells 1 4117 26 9 = fast20Blocks26 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell26Block10 : fourCells 1 4117 26 10 = fast20Blocks26 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell26Block11 : fourCells 1 4117 26 11 = fast20Blocks26 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell26 : weightedShellBall 1 4117 26 = fast20Shells 26 := by
  apply shell_from_blocks 1 4117 26 fast20Blocks26 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast20Shell26Block0
  · exact fast20Shell26Block1
  · exact fast20Shell26Block2
  · exact fast20Shell26Block3
  · exact fast20Shell26Block4
  · exact fast20Shell26Block5
  · exact fast20Shell26Block6
  · exact fast20Shell26Block7
  · exact fast20Shell26Block8
  · exact fast20Shell26Block9
  · exact fast20Shell26Block10
  · exact fast20Shell26Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell27 : weightedShellBall 1 4117 27 = fast20Shells 27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell28 : weightedShellBall 1 4117 28 = fast20Shells 28 := by decide +kernel

private def fast20Blocks29 : Fin 12 → Ball := ![⟨5200340942033473617868482,241461036657673490792406,270⟩,⟨-45075,347004,576⟩,⟨0,0,84359⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell29Block0 : fourCells 1 4117 29 0 = fast20Blocks29 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell29Block1 : fourCells 1 4117 29 1 = fast20Blocks29 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell29Block2 : fourCells 1 4117 29 2 = fast20Blocks29 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell29Block3 : fourCells 1 4117 29 3 = fast20Blocks29 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell29Block4 : fourCells 1 4117 29 4 = fast20Blocks29 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell29Block5 : fourCells 1 4117 29 5 = fast20Blocks29 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell29Block6 : fourCells 1 4117 29 6 = fast20Blocks29 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell29Block7 : fourCells 1 4117 29 7 = fast20Blocks29 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell29Block8 : fourCells 1 4117 29 8 = fast20Blocks29 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell29Block9 : fourCells 1 4117 29 9 = fast20Blocks29 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell29Block10 : fourCells 1 4117 29 10 = fast20Blocks29 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell29Block11 : fourCells 1 4117 29 11 = fast20Blocks29 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell29 : weightedShellBall 1 4117 29 = fast20Shells 29 := by
  apply shell_from_blocks 1 4117 29 fast20Blocks29 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast20Shell29Block0
  · exact fast20Shell29Block1
  · exact fast20Shell29Block2
  · exact fast20Shell29Block3
  · exact fast20Shell29Block4
  · exact fast20Shell29Block5
  · exact fast20Shell29Block6
  · exact fast20Shell29Block7
  · exact fast20Shell29Block8
  · exact fast20Shell29Block9
  · exact fast20Shell29Block10
  · exact fast20Shell29Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell30 : weightedShellBall 1 4117 30 = fast20Shells 30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell31 : weightedShellBall 1 4117 31 = fast20Shells 31 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast20Blocks32 : Fin 12 → Ball := ![⟨379079826416322287609,15911075992698288480,407⟩,⟨0,0,913⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell32Block0 : fourCells 1 4117 32 0 = fast20Blocks32 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell32Block1 : fourCells 1 4117 32 1 = fast20Blocks32 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell32Block2 : fourCells 1 4117 32 2 = fast20Blocks32 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell32Block3 : fourCells 1 4117 32 3 = fast20Blocks32 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell32Block4 : fourCells 1 4117 32 4 = fast20Blocks32 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell32Block5 : fourCells 1 4117 32 5 = fast20Blocks32 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell32Block6 : fourCells 1 4117 32 6 = fast20Blocks32 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell32Block7 : fourCells 1 4117 32 7 = fast20Blocks32 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell32Block8 : fourCells 1 4117 32 8 = fast20Blocks32 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell32Block9 : fourCells 1 4117 32 9 = fast20Blocks32 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell32Block10 : fourCells 1 4117 32 10 = fast20Blocks32 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell32Block11 : fourCells 1 4117 32 11 = fast20Blocks32 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell32 : weightedShellBall 1 4117 32 = fast20Shells 32 := by
  apply shell_from_blocks 1 4117 32 fast20Blocks32 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast20Shell32Block0
  · exact fast20Shell32Block1
  · exact fast20Shell32Block2
  · exact fast20Shell32Block3
  · exact fast20Shell32Block4
  · exact fast20Shell32Block5
  · exact fast20Shell32Block6
  · exact fast20Shell32Block7
  · exact fast20Shell32Block8
  · exact fast20Shell32Block9
  · exact fast20Shell32Block10
  · exact fast20Shell32Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell33 : weightedShellBall 1 4117 33 = fast20Shells 33 := by decide +kernel

private def fast20Blocks34 : Fin 12 → Ball := ![⟨665020144222182012,26233220932127888,547⟩,⟨0,0,1261⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell34Block0 : fourCells 1 4117 34 0 = fast20Blocks34 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell34Block1 : fourCells 1 4117 34 1 = fast20Blocks34 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell34Block2 : fourCells 1 4117 34 2 = fast20Blocks34 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell34Block3 : fourCells 1 4117 34 3 = fast20Blocks34 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell34Block4 : fourCells 1 4117 34 4 = fast20Blocks34 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell34Block5 : fourCells 1 4117 34 5 = fast20Blocks34 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell34Block6 : fourCells 1 4117 34 6 = fast20Blocks34 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell34Block7 : fourCells 1 4117 34 7 = fast20Blocks34 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell34Block8 : fourCells 1 4117 34 8 = fast20Blocks34 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell34Block9 : fourCells 1 4117 34 9 = fast20Blocks34 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell34Block10 : fourCells 1 4117 34 10 = fast20Blocks34 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell34Block11 : fourCells 1 4117 34 11 = fast20Blocks34 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell34 : weightedShellBall 1 4117 34 = fast20Shells 34 := by
  apply shell_from_blocks 1 4117 34 fast20Blocks34 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast20Shell34Block0
  · exact fast20Shell34Block1
  · exact fast20Shell34Block2
  · exact fast20Shell34Block3
  · exact fast20Shell34Block4
  · exact fast20Shell34Block5
  · exact fast20Shell34Block6
  · exact fast20Shell34Block7
  · exact fast20Shell34Block8
  · exact fast20Shell34Block9
  · exact fast20Shell34Block10
  · exact fast20Shell34Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell35 : weightedShellBall 1 4117 35 = fast20Shells 35 := by decide +kernel

private def fast20Blocks36 : Fin 12 → Ball := ![⟨1170929369915464,43568190874688,750⟩,⟨0,0,1182⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell36Block0 : fourCells 1 4117 36 0 = fast20Blocks36 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell36Block1 : fourCells 1 4117 36 1 = fast20Blocks36 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell36Block2 : fourCells 1 4117 36 2 = fast20Blocks36 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell36Block3 : fourCells 1 4117 36 3 = fast20Blocks36 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell36Block4 : fourCells 1 4117 36 4 = fast20Blocks36 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell36Block5 : fourCells 1 4117 36 5 = fast20Blocks36 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell36Block6 : fourCells 1 4117 36 6 = fast20Blocks36 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell36Block7 : fourCells 1 4117 36 7 = fast20Blocks36 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell36Block8 : fourCells 1 4117 36 8 = fast20Blocks36 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell36Block9 : fourCells 1 4117 36 9 = fast20Blocks36 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell36Block10 : fourCells 1 4117 36 10 = fast20Blocks36 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell36Block11 : fourCells 1 4117 36 11 = fast20Blocks36 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell36 : weightedShellBall 1 4117 36 = fast20Shells 36 := by
  apply shell_from_blocks 1 4117 36 fast20Blocks36 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast20Shell36Block0
  · exact fast20Shell36Block1
  · exact fast20Shell36Block2
  · exact fast20Shell36Block3
  · exact fast20Shell36Block4
  · exact fast20Shell36Block5
  · exact fast20Shell36Block6
  · exact fast20Shell36Block7
  · exact fast20Shell36Block8
  · exact fast20Shell36Block9
  · exact fast20Shell36Block10
  · exact fast20Shell36Block11

private def fast20Blocks37 : Fin 12 → Ball := ![⟨49194828480551,1779935074310,880⟩,⟨0,0,818⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell37Block0 : fourCells 1 4117 37 0 = fast20Blocks37 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell37Block1 : fourCells 1 4117 37 1 = fast20Blocks37 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell37Block2 : fourCells 1 4117 37 2 = fast20Blocks37 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell37Block3 : fourCells 1 4117 37 3 = fast20Blocks37 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell37Block4 : fourCells 1 4117 37 4 = fast20Blocks37 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell37Block5 : fourCells 1 4117 37 5 = fast20Blocks37 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell37Block6 : fourCells 1 4117 37 6 = fast20Blocks37 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell37Block7 : fourCells 1 4117 37 7 = fast20Blocks37 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell37Block8 : fourCells 1 4117 37 8 = fast20Blocks37 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell37Block9 : fourCells 1 4117 37 9 = fast20Blocks37 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell37Block10 : fourCells 1 4117 37 10 = fast20Blocks37 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell37Block11 : fourCells 1 4117 37 11 = fast20Blocks37 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell37 : weightedShellBall 1 4117 37 = fast20Shells 37 := by
  apply shell_from_blocks 1 4117 37 fast20Blocks37 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast20Shell37Block0
  · exact fast20Shell37Block1
  · exact fast20Shell37Block2
  · exact fast20Shell37Block3
  · exact fast20Shell37Block4
  · exact fast20Shell37Block5
  · exact fast20Shell37Block6
  · exact fast20Shell37Block7
  · exact fast20Shell37Block8
  · exact fast20Shell37Block9
  · exact fast20Shell37Block10
  · exact fast20Shell37Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell38 : weightedShellBall 1 4117 38 = fast20Shells 38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell39 : weightedShellBall 1 4117 39 = fast20Shells 39 := by decide +kernel

private def fast20Blocks40 : Fin 12 → Ball := ![⟨3664559917,122450189,1453⟩,⟨0,0,583⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell40Block0 : fourCells 1 4117 40 0 = fast20Blocks40 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell40Block1 : fourCells 1 4117 40 1 = fast20Blocks40 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell40Block2 : fourCells 1 4117 40 2 = fast20Blocks40 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell40Block3 : fourCells 1 4117 40 3 = fast20Blocks40 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell40Block4 : fourCells 1 4117 40 4 = fast20Blocks40 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell40Block5 : fourCells 1 4117 40 5 = fast20Blocks40 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell40Block6 : fourCells 1 4117 40 6 = fast20Blocks40 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell40Block7 : fourCells 1 4117 40 7 = fast20Blocks40 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell40Block8 : fourCells 1 4117 40 8 = fast20Blocks40 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell40Block9 : fourCells 1 4117 40 9 = fast20Blocks40 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell40Block10 : fourCells 1 4117 40 10 = fast20Blocks40 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell40Block11 : fourCells 1 4117 40 11 = fast20Blocks40 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell40 : weightedShellBall 1 4117 40 = fast20Shells 40 := by
  apply shell_from_blocks 1 4117 40 fast20Blocks40 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast20Shell40Block0
  · exact fast20Shell40Block1
  · exact fast20Shell40Block2
  · exact fast20Shell40Block3
  · exact fast20Shell40Block4
  · exact fast20Shell40Block5
  · exact fast20Shell40Block6
  · exact fast20Shell40Block7
  · exact fast20Shell40Block8
  · exact fast20Shell40Block9
  · exact fast20Shell40Block10
  · exact fast20Shell40Block11

private def fast20Blocks41 : Fin 12 → Ball := ![⟨154399728,5030957,1725⟩,⟨0,0,1082⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell41Block0 : fourCells 1 4117 41 0 = fast20Blocks41 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell41Block1 : fourCells 1 4117 41 1 = fast20Blocks41 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell41Block2 : fourCells 1 4117 41 2 = fast20Blocks41 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell41Block3 : fourCells 1 4117 41 3 = fast20Blocks41 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell41Block4 : fourCells 1 4117 41 4 = fast20Blocks41 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell41Block5 : fourCells 1 4117 41 5 = fast20Blocks41 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell41Block6 : fourCells 1 4117 41 6 = fast20Blocks41 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell41Block7 : fourCells 1 4117 41 7 = fast20Blocks41 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell41Block8 : fourCells 1 4117 41 8 = fast20Blocks41 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell41Block9 : fourCells 1 4117 41 9 = fast20Blocks41 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell41Block10 : fourCells 1 4117 41 10 = fast20Blocks41 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell41Block11 : fourCells 1 4117 41 11 = fast20Blocks41 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell41 : weightedShellBall 1 4117 41 = fast20Shells 41 := by
  apply shell_from_blocks 1 4117 41 fast20Blocks41 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast20Shell41Block0
  · exact fast20Shell41Block1
  · exact fast20Shell41Block2
  · exact fast20Shell41Block3
  · exact fast20Shell41Block4
  · exact fast20Shell41Block5
  · exact fast20Shell41Block6
  · exact fast20Shell41Block7
  · exact fast20Shell41Block8
  · exact fast20Shell41Block9
  · exact fast20Shell41Block10
  · exact fast20Shell41Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell42 : weightedShellBall 1 4117 42 = fast20Shells 42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell43 : weightedShellBall 1 4117 43 = fast20Shells 43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell44 : weightedShellBall 1 4117 44 = fast20Shells 44 := by decide +kernel

private def fast20Blocks45 : Fin 12 → Ball := ![⟨410,-11,3495⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell45Block0 : fourCells 1 4117 45 0 = fast20Blocks45 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell45Block1 : fourCells 1 4117 45 1 = fast20Blocks45 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell45Block2 : fourCells 1 4117 45 2 = fast20Blocks45 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell45Block3 : fourCells 1 4117 45 3 = fast20Blocks45 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell45Block4 : fourCells 1 4117 45 4 = fast20Blocks45 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell45Block5 : fourCells 1 4117 45 5 = fast20Blocks45 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell45Block6 : fourCells 1 4117 45 6 = fast20Blocks45 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell45Block7 : fourCells 1 4117 45 7 = fast20Blocks45 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell45Block8 : fourCells 1 4117 45 8 = fast20Blocks45 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell45Block9 : fourCells 1 4117 45 9 = fast20Blocks45 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell45Block10 : fourCells 1 4117 45 10 = fast20Blocks45 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell45Block11 : fourCells 1 4117 45 11 = fast20Blocks45 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell45 : weightedShellBall 1 4117 45 = fast20Shells 45 := by
  apply shell_from_blocks 1 4117 45 fast20Blocks45 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast20Shell45Block0
  · exact fast20Shell45Block1
  · exact fast20Shell45Block2
  · exact fast20Shell45Block3
  · exact fast20Shell45Block4
  · exact fast20Shell45Block5
  · exact fast20Shell45Block6
  · exact fast20Shell45Block7
  · exact fast20Shell45Block8
  · exact fast20Shell45Block9
  · exact fast20Shell45Block10
  · exact fast20Shell45Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell46 : weightedShellBall 1 4117 46 = fast20Shells 46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell47 : weightedShellBall 1 4117 47 = fast20Shells 47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell48 : weightedShellBall 1 4117 48 = fast20Shells 48 := by decide +kernel

private def fast20Blocks49 : Fin 12 → Ball := ![⟨0,0,5496⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell49Block0 : fourCells 1 4117 49 0 = fast20Blocks49 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell49Block1 : fourCells 1 4117 49 1 = fast20Blocks49 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell49Block2 : fourCells 1 4117 49 2 = fast20Blocks49 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell49Block3 : fourCells 1 4117 49 3 = fast20Blocks49 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell49Block4 : fourCells 1 4117 49 4 = fast20Blocks49 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell49Block5 : fourCells 1 4117 49 5 = fast20Blocks49 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell49Block6 : fourCells 1 4117 49 6 = fast20Blocks49 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell49Block7 : fourCells 1 4117 49 7 = fast20Blocks49 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell49Block8 : fourCells 1 4117 49 8 = fast20Blocks49 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell49Block9 : fourCells 1 4117 49 9 = fast20Blocks49 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell49Block10 : fourCells 1 4117 49 10 = fast20Blocks49 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell49Block11 : fourCells 1 4117 49 11 = fast20Blocks49 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell49 : weightedShellBall 1 4117 49 = fast20Shells 49 := by
  apply shell_from_blocks 1 4117 49 fast20Blocks49 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast20Shell49Block0
  · exact fast20Shell49Block1
  · exact fast20Shell49Block2
  · exact fast20Shell49Block3
  · exact fast20Shell49Block4
  · exact fast20Shell49Block5
  · exact fast20Shell49Block6
  · exact fast20Shell49Block7
  · exact fast20Shell49Block8
  · exact fast20Shell49Block9
  · exact fast20Shell49Block10
  · exact fast20Shell49Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast20Blocks50 : Fin 12 → Ball := ![⟨0,0,6071⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell50Block0 : fourCells 1 4117 50 0 = fast20Blocks50 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell50Block1 : fourCells 1 4117 50 1 = fast20Blocks50 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell50Block2 : fourCells 1 4117 50 2 = fast20Blocks50 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell50Block3 : fourCells 1 4117 50 3 = fast20Blocks50 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell50Block4 : fourCells 1 4117 50 4 = fast20Blocks50 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell50Block5 : fourCells 1 4117 50 5 = fast20Blocks50 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell50Block6 : fourCells 1 4117 50 6 = fast20Blocks50 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell50Block7 : fourCells 1 4117 50 7 = fast20Blocks50 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell50Block8 : fourCells 1 4117 50 8 = fast20Blocks50 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell50Block9 : fourCells 1 4117 50 9 = fast20Blocks50 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell50Block10 : fourCells 1 4117 50 10 = fast20Blocks50 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell50Block11 : fourCells 1 4117 50 11 = fast20Blocks50 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell50 : weightedShellBall 1 4117 50 = fast20Shells 50 := by
  apply shell_from_blocks 1 4117 50 fast20Blocks50 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast20Shell50Block0
  · exact fast20Shell50Block1
  · exact fast20Shell50Block2
  · exact fast20Shell50Block3
  · exact fast20Shell50Block4
  · exact fast20Shell50Block5
  · exact fast20Shell50Block6
  · exact fast20Shell50Block7
  · exact fast20Shell50Block8
  · exact fast20Shell50Block9
  · exact fast20Shell50Block10
  · exact fast20Shell50Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell51 : weightedShellBall 1 4117 51 = fast20Shells 51 := by decide +kernel

private def fast20Blocks52 : Fin 12 → Ball := ![⟨0,0,5194⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell52Block0 : fourCells 1 4117 52 0 = fast20Blocks52 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell52Block1 : fourCells 1 4117 52 1 = fast20Blocks52 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell52Block2 : fourCells 1 4117 52 2 = fast20Blocks52 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell52Block3 : fourCells 1 4117 52 3 = fast20Blocks52 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell52Block4 : fourCells 1 4117 52 4 = fast20Blocks52 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell52Block5 : fourCells 1 4117 52 5 = fast20Blocks52 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell52Block6 : fourCells 1 4117 52 6 = fast20Blocks52 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell52Block7 : fourCells 1 4117 52 7 = fast20Blocks52 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell52Block8 : fourCells 1 4117 52 8 = fast20Blocks52 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell52Block9 : fourCells 1 4117 52 9 = fast20Blocks52 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell52Block10 : fourCells 1 4117 52 10 = fast20Blocks52 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell52Block11 : fourCells 1 4117 52 11 = fast20Blocks52 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell52 : weightedShellBall 1 4117 52 = fast20Shells 52 := by
  apply shell_from_blocks 1 4117 52 fast20Blocks52 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast20Shell52Block0
  · exact fast20Shell52Block1
  · exact fast20Shell52Block2
  · exact fast20Shell52Block3
  · exact fast20Shell52Block4
  · exact fast20Shell52Block5
  · exact fast20Shell52Block6
  · exact fast20Shell52Block7
  · exact fast20Shell52Block8
  · exact fast20Shell52Block9
  · exact fast20Shell52Block10
  · exact fast20Shell52Block11

private def fast20Blocks53 : Fin 12 → Ball := ![⟨0,0,6273⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell53Block0 : fourCells 1 4117 53 0 = fast20Blocks53 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell53Block1 : fourCells 1 4117 53 1 = fast20Blocks53 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell53Block2 : fourCells 1 4117 53 2 = fast20Blocks53 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell53Block3 : fourCells 1 4117 53 3 = fast20Blocks53 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell53Block4 : fourCells 1 4117 53 4 = fast20Blocks53 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell53Block5 : fourCells 1 4117 53 5 = fast20Blocks53 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell53Block6 : fourCells 1 4117 53 6 = fast20Blocks53 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell53Block7 : fourCells 1 4117 53 7 = fast20Blocks53 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell53Block8 : fourCells 1 4117 53 8 = fast20Blocks53 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell53Block9 : fourCells 1 4117 53 9 = fast20Blocks53 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell53Block10 : fourCells 1 4117 53 10 = fast20Blocks53 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell53Block11 : fourCells 1 4117 53 11 = fast20Blocks53 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell53 : weightedShellBall 1 4117 53 = fast20Shells 53 := by
  apply shell_from_blocks 1 4117 53 fast20Blocks53 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast20Shell53Block0
  · exact fast20Shell53Block1
  · exact fast20Shell53Block2
  · exact fast20Shell53Block3
  · exact fast20Shell53Block4
  · exact fast20Shell53Block5
  · exact fast20Shell53Block6
  · exact fast20Shell53Block7
  · exact fast20Shell53Block8
  · exact fast20Shell53Block9
  · exact fast20Shell53Block10
  · exact fast20Shell53Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell54 : weightedShellBall 1 4117 54 = fast20Shells 54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell55 : weightedShellBall 1 4117 55 = fast20Shells 55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell56 : weightedShellBall 1 4117 56 = fast20Shells 56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell57 : weightedShellBall 1 4117 57 = fast20Shells 57 := by decide +kernel

private def fast20Blocks58 : Fin 12 → Ball := ![⟨0,0,6903⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell58Block0 : fourCells 1 4117 58 0 = fast20Blocks58 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell58Block1 : fourCells 1 4117 58 1 = fast20Blocks58 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell58Block2 : fourCells 1 4117 58 2 = fast20Blocks58 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell58Block3 : fourCells 1 4117 58 3 = fast20Blocks58 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell58Block4 : fourCells 1 4117 58 4 = fast20Blocks58 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell58Block5 : fourCells 1 4117 58 5 = fast20Blocks58 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell58Block6 : fourCells 1 4117 58 6 = fast20Blocks58 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell58Block7 : fourCells 1 4117 58 7 = fast20Blocks58 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell58Block8 : fourCells 1 4117 58 8 = fast20Blocks58 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell58Block9 : fourCells 1 4117 58 9 = fast20Blocks58 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell58Block10 : fourCells 1 4117 58 10 = fast20Blocks58 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell58Block11 : fourCells 1 4117 58 11 = fast20Blocks58 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell58 : weightedShellBall 1 4117 58 = fast20Shells 58 := by
  apply shell_from_blocks 1 4117 58 fast20Blocks58 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast20Shell58Block0
  · exact fast20Shell58Block1
  · exact fast20Shell58Block2
  · exact fast20Shell58Block3
  · exact fast20Shell58Block4
  · exact fast20Shell58Block5
  · exact fast20Shell58Block6
  · exact fast20Shell58Block7
  · exact fast20Shell58Block8
  · exact fast20Shell58Block9
  · exact fast20Shell58Block10
  · exact fast20Shell58Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell59 : weightedShellBall 1 4117 59 = fast20Shells 59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shell60 : weightedShellBall 1 4117 60 = fast20Shells 60 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast20Shells_correct : ∀ n : Fin 61, weightedShellBall 1 4117 n.val = fast20Shells n := by
  intro n
  fin_cases n
  · exact fast20Shell0
  · exact fast20Shell1
  · exact fast20Shell2
  · exact fast20Shell3
  · exact fast20Shell4
  · exact fast20Shell5
  · exact fast20Shell6
  · exact fast20Shell7
  · exact fast20Shell8
  · exact fast20Shell9
  · exact fast20Shell10
  · exact fast20Shell11
  · exact fast20Shell12
  · exact fast20Shell13
  · exact fast20Shell14
  · exact fast20Shell15
  · exact fast20Shell16
  · exact fast20Shell17
  · exact fast20Shell18
  · exact fast20Shell19
  · exact fast20Shell20
  · exact fast20Shell21
  · exact fast20Shell22
  · exact fast20Shell23
  · exact fast20Shell24
  · exact fast20Shell25
  · exact fast20Shell26
  · exact fast20Shell27
  · exact fast20Shell28
  · exact fast20Shell29
  · exact fast20Shell30
  · exact fast20Shell31
  · exact fast20Shell32
  · exact fast20Shell33
  · exact fast20Shell34
  · exact fast20Shell35
  · exact fast20Shell36
  · exact fast20Shell37
  · exact fast20Shell38
  · exact fast20Shell39
  · exact fast20Shell40
  · exact fast20Shell41
  · exact fast20Shell42
  · exact fast20Shell43
  · exact fast20Shell44
  · exact fast20Shell45
  · exact fast20Shell46
  · exact fast20Shell47
  · exact fast20Shell48
  · exact fast20Shell49
  · exact fast20Shell50
  · exact fast20Shell51
  · exact fast20Shell52
  · exact fast20Shell53
  · exact fast20Shell54
  · exact fast20Shell55
  · exact fast20Shell56
  · exact fast20Shell57
  · exact fast20Shell58
  · exact fast20Shell59
  · exact fast20Shell60

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private def endpointCert20 : endpointGuard 1 0 false := by
  have h := endpointSum_eq_table 1 4117 fast20Shells fast20Shells_correct
  unfold endpointGuard
  rw [show endpointMilli 1 0 false = 4117 by decide, h]
  decide +kernel

end A263979EndpointRuntime
namespace A263979EndpointRuntime

def fast21Shells : Fin 61 → Ball := ![⟨0,0,0⟩,⟨-31911389855784839992717294189932268637700564274583002983285518284,136050566791849851277145936909301221923934275428032228680321021560,23247892912⟩,⟨31411186046029636487017757582588445988362839096408518445936805376,33908089721724583952610707545895991143298688888521111791048720640,15446604032⟩,⟨0,0,0⟩,⟨560965663922202944117716249994379682712188791130927921161277440,224263848199081570068486805056379299604876627785776467016914944,10987243520⟩,⟨-79112268304048248444817764060282398614835651063683915992641864,-24250333752716391694223718726506927728857792401523742361641664,76664030688⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨14949686028689101260866188010308959624386342690969663012864,2698758495224617695531591929292544013372226326459926134784,8024342528⟩,⟨911111957460467785447862158137790562969929572255374395848,144643067107513096383160278462558090747033670224772607844,18640981980⟩,⟨-90336375717087505217584284273006925026265741752877748608,-12797339365455249929880288230719414437300535898245091584,53213677440⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-156012966555052021521320571349798479885509811235504,-16702301595053985945100356309033764061534292477912,2997530352⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1384816215717937548189351579151222872555704025088,119127452220038003982531381398973638837490679808,6026690560⟩,⟨-54268626853587796516845112448016633745826307968,-4381357347659690045260007809593501563366782328,8197004608⟩,⟨3658660654131709484063766233897953221632556480,278267908854943321099717319036496180851382720,14016815424⟩,⟨0,0,0⟩,⟨-15722737270655290814318927926801622377865216,-1071635301492863384124580843735366446084096,36238442496⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨5011306830522317716940778121879448748,271139902036490083047987276331291272,277937247588⟩,⟨-2207596772185249359888781191633664,-114712211022010221726546104506112,2256251776⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-29284920099074550779057963750616,-1360080994722442216647242129984,479841872568⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1589974687519924716776194048,66752044194949739363434496,5536481280⟩,⟨0,0,0⟩,⟨-2696596146946725409339392,-106399161913816622067584,7331280896⟩,⟨0,0,0⟩,⟨7866841581712282180608,292782228734978620416,12980072448⟩,⟨182202181186520641776,6593921340588305856,6288862224⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-63282283501682688,-2115072384925696,35159146496⟩,⟨2209719746914392,72018961496464,40172908216⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-11341082160,304272936,96675810120⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,126733385184⟩,⟨0,0,279864746304⟩,⟨0,0,0⟩,⟨0,0,2542317568⟩,⟨0,0,241401048696⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,621971565696⟩,⟨0,0,0⟩,⟨0,0,0⟩]

end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell0 : weightedShellBall 1 4118 0 = fast21Shells 0 := by decide +kernel

private def fast21Blocks1 : Fin 12 → Ball := ![⟨20314131778888999074673481642663944536360321745458641704334596478,24160137397833423377377699063153499354660049377389192193736752813,1266⟩,⟨-14245309086333636830769023532488110370223066272717199437643886069,18203773795768580302867670845110094012528658433091741164682448414,1302⟩,⟨-14934357549960332986570222927389686414636469226290371286636510538,-5803073769605071456244310804010372096593610601216405705389554118,1241⟩,⟨591293574158341961014214299989381116958314917246715604620821468,-2489930030229001168759858236511892406601646214780764941689011156,623⟩,⟨295892594481219498096050245931115458668920043142601747864036942,-60389237274001186012306697842751595973511077846010352347810351,3006⟩,⟨509556858439541448532541257265979542542729815304291658488200,2116761695160277664945681570424260769489881663191679544295043,8076⟩,⟨-8331949622223790214928587841058420353796772314517937048857,6779892070165514483732026314246449915359266195726760377944,80213⟩,⟨-89618708094308688045441715316034914022883124535060939,-118696278549809774411844913158079897782843727048138375,231565⟩,⟨675812167741896863886575489930380713799682360360,-1214572029619065860515519264321796629812140848624,4601666⟩,⟨57289441421460780985323443373189022552,37307695132206063135943964352284498152,13846318⟩,⟨-395587210210402900418199168,2215504783076426591687245648,1381094148⟩,⟨0,0,4412103804⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell1Block0 : fourCells 1 4118 1 0 = fast21Blocks1 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell1Block1 : fourCells 1 4118 1 1 = fast21Blocks1 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell1Block2 : fourCells 1 4118 1 2 = fast21Blocks1 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell1Block3 : fourCells 1 4118 1 3 = fast21Blocks1 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell1Block4 : fourCells 1 4118 1 4 = fast21Blocks1 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell1Block5 : fourCells 1 4118 1 5 = fast21Blocks1 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell1Block6 : fourCells 1 4118 1 6 = fast21Blocks1 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell1Block7 : fourCells 1 4118 1 7 = fast21Blocks1 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell1Block8 : fourCells 1 4118 1 8 = fast21Blocks1 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell1Block9 : fourCells 1 4118 1 9 = fast21Blocks1 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell1Block10 : fourCells 1 4118 1 10 = fast21Blocks1 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell1Block11 : fourCells 1 4118 1 11 = fast21Blocks1 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell1 : weightedShellBall 1 4118 1 = fast21Shells 1 := by
  apply shell_from_blocks 1 4118 1 fast21Blocks1 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast21Shell1Block0
  · exact fast21Shell1Block1
  · exact fast21Shell1Block2
  · exact fast21Shell1Block3
  · exact fast21Shell1Block4
  · exact fast21Shell1Block5
  · exact fast21Shell1Block6
  · exact fast21Shell1Block7
  · exact fast21Shell1Block8
  · exact fast21Shell1Block9
  · exact fast21Shell1Block10
  · exact fast21Shell1Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast21Blocks2 : Fin 12 → Ball := ![⟨560325098506631489643234210255592202576464589094370033722357353,432924786889963674140784711968131361308295092583270953315647483,98⟩,⟨-56233555629722909407317612483726188963708629024762316108321740,98130241734512712442760604972482500994676280923324551324867450,86⟩,⟨-13297102380166486497742869601281836892836149525727166197870966,-1144847844476138718848870218558835879210467033031894673194109,243⟩,⟨4903450291980150008131011506827689530326763838466991398885,-96095836641983228856975049801245945124118480220905994521350,486⟩,⟨438019866651230449970953726312267183230167736844161982881,-183047564455666955795193907213986752311583153653907659111,3828⟩,⟨2312388840174118501933947654203670341302001411045691,6152772273125155263812405761614889530101540205769960,10817⟩,⟨-43849153484448726558584507791751898716166538266,43017533475960935292561723511241339220088818036,213675⟩,⟨-1961080237222663030193792417854834168,-2298469403112231709900167728653482777,607395⟩,⟨44503145010316370758542914,-88949153398319709971109322,61888572⟩,⟨0,0,178627988⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell2Block0 : fourCells 1 4118 2 0 = fast21Blocks2 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell2Block1 : fourCells 1 4118 2 1 = fast21Blocks2 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell2Block2 : fourCells 1 4118 2 2 = fast21Blocks2 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell2Block3 : fourCells 1 4118 2 3 = fast21Blocks2 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell2Block4 : fourCells 1 4118 2 4 = fast21Blocks2 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell2Block5 : fourCells 1 4118 2 5 = fast21Blocks2 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell2Block6 : fourCells 1 4118 2 6 = fast21Blocks2 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell2Block7 : fourCells 1 4118 2 7 = fast21Blocks2 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell2Block8 : fourCells 1 4118 2 8 = fast21Blocks2 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell2Block9 : fourCells 1 4118 2 9 = fast21Blocks2 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell2Block10 : fourCells 1 4118 2 10 = fast21Blocks2 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell2Block11 : fourCells 1 4118 2 11 = fast21Blocks2 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell2 : weightedShellBall 1 4118 2 = fast21Shells 2 := by
  apply shell_from_blocks 1 4118 2 fast21Blocks2 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast21Shell2Block0
  · exact fast21Shell2Block1
  · exact fast21Shell2Block2
  · exact fast21Shell2Block3
  · exact fast21Shell2Block4
  · exact fast21Shell2Block5
  · exact fast21Shell2Block6
  · exact fast21Shell2Block7
  · exact fast21Shell2Block8
  · exact fast21Shell2Block9
  · exact fast21Shell2Block10
  · exact fast21Shell2Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell3 : weightedShellBall 1 4118 3 = fast21Shells 3 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast21Blocks4 : Fin 12 → Ball := ![⟨549249770318751195191046470913357747054519279805088261850125,214993865626913092942836522070422757319265189426825944991915,72⟩,⟨-1410882519335813462317585611770076801811527767868419448354,4011524372531611728481882661156971448499076948841260726382,82⟩,⟨-20856604412085664513672452373624240334432504335217589190,2274547199947028298755683580506899018415927283342976853,281⟩,⟨-20979380496193200141471773168808583914632002431201,-289727781642559089691950415154298623592899170802388,614⟩,⟨2397046935208334542442988362344625561000383284,-1274287051547129748218482790065487377279882557,9852⟩,⟨54342851696066493459203160835662269,121969408804527834572899859757143664,28028⟩,⟨-2999798673108177660417873,3212858765699513475917337,2865293⟩,⟨0,0,7825508⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell4Block0 : fourCells 1 4118 4 0 = fast21Blocks4 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell4Block1 : fourCells 1 4118 4 1 = fast21Blocks4 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell4Block2 : fourCells 1 4118 4 2 = fast21Blocks4 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell4Block3 : fourCells 1 4118 4 3 = fast21Blocks4 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell4Block4 : fourCells 1 4118 4 4 = fast21Blocks4 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell4Block5 : fourCells 1 4118 4 5 = fast21Blocks4 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell4Block6 : fourCells 1 4118 4 6 = fast21Blocks4 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell4Block7 : fourCells 1 4118 4 7 = fast21Blocks4 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell4Block8 : fourCells 1 4118 4 8 = fast21Blocks4 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell4Block9 : fourCells 1 4118 4 9 = fast21Blocks4 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell4Block10 : fourCells 1 4118 4 10 = fast21Blocks4 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell4Block11 : fourCells 1 4118 4 11 = fast21Blocks4 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell4 : weightedShellBall 1 4118 4 = fast21Shells 4 := by
  apply shell_from_blocks 1 4118 4 fast21Blocks4 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast21Shell4Block0
  · exact fast21Shell4Block1
  · exact fast21Shell4Block2
  · exact fast21Shell4Block3
  · exact fast21Shell4Block4
  · exact fast21Shell4Block5
  · exact fast21Shell4Block6
  · exact fast21Shell4Block7
  · exact fast21Shell4Block8
  · exact fast21Shell4Block9
  · exact fast21Shell4Block10
  · exact fast21Shell4Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast21Blocks5 : Fin 12 → Ball := ![⟨18773279872915347445240679693216577984737059934738591537689,5723493369085278555379789261424746543418759070760981390060,71⟩,⟨-8480073904237753794548116547460973536613528424801846469,28478860305276744698629283814015844644142827751092730919,84⟩,⟨-30277176256821249971705290101572854503223744370326156,4467192408028104894593020857105869156281703918552639,318⟩,⟨-1776869898582470963343548937464733595641956649,-18354288925627457582786196016875889740984145445,727⟩,⟨6537755630960320743712068226628091488365,-3625873838526860291182784622899189465814,17748⟩,⟨287873244645730655485752571,626549448293098454211829900,50327⟩,⟨-28723218977472,31295334943045,11906765⟩,⟨0,0,6208028⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell5Block0 : fourCells 1 4118 5 0 = fast21Blocks5 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell5Block1 : fourCells 1 4118 5 1 = fast21Blocks5 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell5Block2 : fourCells 1 4118 5 2 = fast21Blocks5 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell5Block3 : fourCells 1 4118 5 3 = fast21Blocks5 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell5Block4 : fourCells 1 4118 5 4 = fast21Blocks5 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell5Block5 : fourCells 1 4118 5 5 = fast21Blocks5 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell5Block6 : fourCells 1 4118 5 6 = fast21Blocks5 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell5Block7 : fourCells 1 4118 5 7 = fast21Blocks5 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell5Block8 : fourCells 1 4118 5 8 = fast21Blocks5 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell5Block9 : fourCells 1 4118 5 9 = fast21Blocks5 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell5Block10 : fourCells 1 4118 5 10 = fast21Blocks5 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell5Block11 : fourCells 1 4118 5 11 = fast21Blocks5 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell5 : weightedShellBall 1 4118 5 = fast21Shells 5 := by
  apply shell_from_blocks 1 4118 5 fast21Blocks5 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast21Shell5Block0
  · exact fast21Shell5Block1
  · exact fast21Shell5Block2
  · exact fast21Shell5Block3
  · exact fast21Shell5Block4
  · exact fast21Shell5Block5
  · exact fast21Shell5Block6
  · exact fast21Shell5Block7
  · exact fast21Shell5Block8
  · exact fast21Shell5Block9
  · exact fast21Shell5Block10
  · exact fast21Shell5Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell6 : weightedShellBall 1 4118 6 = fast21Shells 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell7 : weightedShellBall 1 4118 7 = fast21Shells 7 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast21Blocks8 : Fin 12 → Ball := ![⟨912459160777323038077279381048130521332197877723458876,164706603984177036597038365102713108674162778684388284,74⟩,⟨-2738010292444774111515030510161334158271614518189,12542428872600893510653886110739530364545277097230,90⟩,⟨-117549315173351785903277687172860630244150474,23999782408586491340993607557360137317069676,553⟩,⟨-776284563426077251734874319492981,-5849870114109462062575424341105100,1422⟩,⟨167365875917634964081614,-98617883136113691604989,129398⟩,⟨0,0,358230⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell8Block0 : fourCells 1 4118 8 0 = fast21Blocks8 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell8Block1 : fourCells 1 4118 8 1 = fast21Blocks8 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell8Block2 : fourCells 1 4118 8 2 = fast21Blocks8 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell8Block3 : fourCells 1 4118 8 3 = fast21Blocks8 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell8Block4 : fourCells 1 4118 8 4 = fast21Blocks8 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell8Block5 : fourCells 1 4118 8 5 = fast21Blocks8 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell8Block6 : fourCells 1 4118 8 6 = fast21Blocks8 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell8Block7 : fourCells 1 4118 8 7 = fast21Blocks8 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell8Block8 : fourCells 1 4118 8 8 = fast21Blocks8 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell8Block9 : fourCells 1 4118 8 9 = fast21Blocks8 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell8Block10 : fourCells 1 4118 8 10 = fast21Blocks8 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell8Block11 : fourCells 1 4118 8 11 = fast21Blocks8 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell8 : weightedShellBall 1 4118 8 = fast21Shells 8 := by
  apply shell_from_blocks 1 4118 8 fast21Blocks8 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast21Shell8Block0
  · exact fast21Shell8Block1
  · exact fast21Shell8Block2
  · exact fast21Shell8Block3
  · exact fast21Shell8Block4
  · exact fast21Shell8Block5
  · exact fast21Shell8Block6
  · exact fast21Shell8Block7
  · exact fast21Shell8Block8
  · exact fast21Shell8Block9
  · exact fast21Shell8Block10
  · exact fast21Shell8Block11

private def fast21Blocks9 : Fin 12 → Ball := ![⟨34716982574473820925914277973286160646731178381295149,5511372337095303050537115098628092269818169179184998,74⟩,⟨-20317746894938107294420797054360204984667741426,99508142647693087012462546417285669204180824735,95⟩,⟨-193326481334506688473133882590733500149052,41469176478418831004004835012102033875330,701⟩,⟨-58096381825572535548976387248,-417202170966044043828243951706,1856⟩,⟨515419535960642019,-307016778447571956,261827⟩,⟨0,0,445742⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell9Block0 : fourCells 1 4118 9 0 = fast21Blocks9 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell9Block1 : fourCells 1 4118 9 1 = fast21Blocks9 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell9Block2 : fourCells 1 4118 9 2 = fast21Blocks9 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell9Block3 : fourCells 1 4118 9 3 = fast21Blocks9 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell9Block4 : fourCells 1 4118 9 4 = fast21Blocks9 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell9Block5 : fourCells 1 4118 9 5 = fast21Blocks9 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell9Block6 : fourCells 1 4118 9 6 = fast21Blocks9 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell9Block7 : fourCells 1 4118 9 7 = fast21Blocks9 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell9Block8 : fourCells 1 4118 9 8 = fast21Blocks9 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell9Block9 : fourCells 1 4118 9 9 = fast21Blocks9 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell9Block10 : fourCells 1 4118 9 10 = fast21Blocks9 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell9Block11 : fourCells 1 4118 9 11 = fast21Blocks9 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell9 : weightedShellBall 1 4118 9 = fast21Shells 9 := by
  apply shell_from_blocks 1 4118 9 fast21Blocks9 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast21Shell9Block0
  · exact fast21Shell9Block1
  · exact fast21Shell9Block2
  · exact fast21Shell9Block3
  · exact fast21Shell9Block4
  · exact fast21Shell9Block5
  · exact fast21Shell9Block6
  · exact fast21Shell9Block7
  · exact fast21Shell9Block8
  · exact fast21Shell9Block9
  · exact fast21Shell9Block10
  · exact fast21Shell9Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast21Blocks10 : Fin 12 → Ball := ![⟨1339189785003927603050387837741185412918893563462226,189713077993499727407988874394733051404217177287712,77⟩,⟨-154472777534518332367006632503823719692069001,800170791137026949676015711664050924687818556,95⟩,⟨-322488812174591836808974639983361135429,71830208685297211158500023885073519256,909⟩,⟨-4357200098085450357687640,-30159562560276142779820715,2466⟩,⟨1609197419137,-966821603595,536786⟩,⟨0,0,248532⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell10Block0 : fourCells 1 4118 10 0 = fast21Blocks10 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell10Block1 : fourCells 1 4118 10 1 = fast21Blocks10 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell10Block2 : fourCells 1 4118 10 2 = fast21Blocks10 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell10Block3 : fourCells 1 4118 10 3 = fast21Blocks10 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell10Block4 : fourCells 1 4118 10 4 = fast21Blocks10 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell10Block5 : fourCells 1 4118 10 5 = fast21Blocks10 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell10Block6 : fourCells 1 4118 10 6 = fast21Blocks10 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell10Block7 : fourCells 1 4118 10 7 = fast21Blocks10 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell10Block8 : fourCells 1 4118 10 8 = fast21Blocks10 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell10Block9 : fourCells 1 4118 10 9 = fast21Blocks10 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell10Block10 : fourCells 1 4118 10 10 = fast21Blocks10 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell10Block11 : fourCells 1 4118 10 11 = fast21Blocks10 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell10 : weightedShellBall 1 4118 10 = fast21Shells 10 := by
  apply shell_from_blocks 1 4118 10 fast21Blocks10 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast21Shell10Block0
  · exact fast21Shell10Block1
  · exact fast21Shell10Block2
  · exact fast21Shell10Block3
  · exact fast21Shell10Block4
  · exact fast21Shell10Block5
  · exact fast21Shell10Block6
  · exact fast21Shell10Block7
  · exact fast21Shell10Block8
  · exact fast21Shell10Block9
  · exact fast21Shell10Block10
  · exact fast21Shell10Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell11 : weightedShellBall 1 4118 11 = fast21Shells 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell12 : weightedShellBall 1 4118 12 = fast21Shells 12 := by decide +kernel

private def fast21Blocks13 : Fin 12 → Ball := ![⟨81596739905176550243751344384791210645517217043,8735512945617463432687708404880328639911912154,82⟩,⟨-75128420243017361025354915871689804154,440917047663692245373090716716230608787,109⟩,⟨-1590001466963098175804585588916,381182994082402274280305921449,2200⟩,⟨-1874309914331,-12072884481889,6216⟩,⟨0,0,1559139⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell13Block0 : fourCells 1 4118 13 0 = fast21Blocks13 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell13Block1 : fourCells 1 4118 13 1 = fast21Blocks13 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell13Block2 : fourCells 1 4118 13 2 = fast21Blocks13 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell13Block3 : fourCells 1 4118 13 3 = fast21Blocks13 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell13Block4 : fourCells 1 4118 13 4 = fast21Blocks13 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell13Block5 : fourCells 1 4118 13 5 = fast21Blocks13 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell13Block6 : fourCells 1 4118 13 6 = fast21Blocks13 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell13Block7 : fourCells 1 4118 13 7 = fast21Blocks13 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell13Block8 : fourCells 1 4118 13 8 = fast21Blocks13 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell13Block9 : fourCells 1 4118 13 9 = fast21Blocks13 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell13Block10 : fourCells 1 4118 13 10 = fast21Blocks13 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell13Block11 : fourCells 1 4118 13 11 = fast21Blocks13 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell13 : weightedShellBall 1 4118 13 = fast21Shells 13 := by
  apply shell_from_blocks 1 4118 13 fast21Blocks13 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast21Shell13Block0
  · exact fast21Shell13Block1
  · exact fast21Shell13Block2
  · exact fast21Shell13Block3
  · exact fast21Shell13Block4
  · exact fast21Shell13Block5
  · exact fast21Shell13Block6
  · exact fast21Shell13Block7
  · exact fast21Shell13Block8
  · exact fast21Shell13Block9
  · exact fast21Shell13Block10
  · exact fast21Shell13Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell14 : weightedShellBall 1 4118 14 = fast21Shells 14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell15 : weightedShellBall 1 4118 15 = fast21Shells 15 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast21Blocks16 : Fin 12 → Ball := ![⟨5282654631532711024411240692781005880476314,454435165986993184603808481311331619903527,91⟩,⟨-40334513060476312850342204853921,257658625019852341675309078754966,131⟩,⟨-8328241200718025309191,2084497901778028596339,5912⟩,⟨0,0,16856⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell16Block0 : fourCells 1 4118 16 0 = fast21Blocks16 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell16Block1 : fourCells 1 4118 16 1 = fast21Blocks16 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell16Block2 : fourCells 1 4118 16 2 = fast21Blocks16 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell16Block3 : fourCells 1 4118 16 3 = fast21Blocks16 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell16Block4 : fourCells 1 4118 16 4 = fast21Blocks16 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell16Block5 : fourCells 1 4118 16 5 = fast21Blocks16 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell16Block6 : fourCells 1 4118 16 6 = fast21Blocks16 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell16Block7 : fourCells 1 4118 16 7 = fast21Blocks16 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell16Block8 : fourCells 1 4118 16 8 = fast21Blocks16 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell16Block9 : fourCells 1 4118 16 9 = fast21Blocks16 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell16Block10 : fourCells 1 4118 16 10 = fast21Blocks16 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell16Block11 : fourCells 1 4118 16 11 = fast21Blocks16 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell16 : weightedShellBall 1 4118 16 = fast21Shells 16 := by
  apply shell_from_blocks 1 4118 16 fast21Blocks16 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast21Shell16Block0
  · exact fast21Shell16Block1
  · exact fast21Shell16Block2
  · exact fast21Shell16Block3
  · exact fast21Shell16Block4
  · exact fast21Shell16Block5
  · exact fast21Shell16Block6
  · exact fast21Shell16Block7
  · exact fast21Shell16Block8
  · exact fast21Shell16Block9
  · exact fast21Shell16Block10
  · exact fast21Shell16Block11

private def fast21Blocks17 : Fin 12 → Ball := ![⟨214134864001673504049290853677955457880385,17288098373957278022106185305783491095268,95⟩,⟨-332724207562846077417707060393,2173952624611955302547942269671,143⟩,⟨-14599475215637804168,3693294228233777990,8345⟩,⟨0,0,23761⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell17Block0 : fourCells 1 4118 17 0 = fast21Blocks17 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell17Block1 : fourCells 1 4118 17 1 = fast21Blocks17 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell17Block2 : fourCells 1 4118 17 2 = fast21Blocks17 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell17Block3 : fourCells 1 4118 17 3 = fast21Blocks17 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell17Block4 : fourCells 1 4118 17 4 = fast21Blocks17 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell17Block5 : fourCells 1 4118 17 5 = fast21Blocks17 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell17Block6 : fourCells 1 4118 17 6 = fast21Blocks17 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell17Block7 : fourCells 1 4118 17 7 = fast21Blocks17 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell17Block8 : fourCells 1 4118 17 8 = fast21Blocks17 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell17Block9 : fourCells 1 4118 17 9 = fast21Blocks17 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell17Block10 : fourCells 1 4118 17 10 = fast21Blocks17 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell17Block11 : fourCells 1 4118 17 11 = fast21Blocks17 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell17 : weightedShellBall 1 4118 17 = fast21Shells 17 := by
  apply shell_from_blocks 1 4118 17 fast21Blocks17 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast21Shell17Block0
  · exact fast21Shell17Block1
  · exact fast21Shell17Block2
  · exact fast21Shell17Block3
  · exact fast21Shell17Block4
  · exact fast21Shell17Block5
  · exact fast21Shell17Block6
  · exact fast21Shell17Block7
  · exact fast21Shell17Block8
  · exact fast21Shell17Block9
  · exact fast21Shell17Block10
  · exact fast21Shell17Block11

private def fast21Blocks18 : Fin 12 → Ball := ![⟨8713088358607845438084851393132531830171,662694113052537968361497127849375732317,99⟩,⟨-2760742383507703005776503488,18409965213116508909819465010,154⟩,⟨-25689112349125188,6559848829924728,11837⟩,⟨0,0,21291⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell18Block0 : fourCells 1 4118 18 0 = fast21Blocks18 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell18Block1 : fourCells 1 4118 18 1 = fast21Blocks18 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell18Block2 : fourCells 1 4118 18 2 = fast21Blocks18 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell18Block3 : fourCells 1 4118 18 3 = fast21Blocks18 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell18Block4 : fourCells 1 4118 18 4 = fast21Blocks18 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell18Block5 : fourCells 1 4118 18 5 = fast21Blocks18 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell18Block6 : fourCells 1 4118 18 6 = fast21Blocks18 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell18Block7 : fourCells 1 4118 18 7 = fast21Blocks18 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell18Block8 : fourCells 1 4118 18 8 = fast21Blocks18 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell18Block9 : fourCells 1 4118 18 9 = fast21Blocks18 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell18Block10 : fourCells 1 4118 18 10 = fast21Blocks18 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell18Block11 : fourCells 1 4118 18 11 = fast21Blocks18 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell18 : weightedShellBall 1 4118 18 = fast21Shells 18 := by
  apply shell_from_blocks 1 4118 18 fast21Blocks18 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast21Shell18Block0
  · exact fast21Shell18Block1
  · exact fast21Shell18Block2
  · exact fast21Shell18Block3
  · exact fast21Shell18Block4
  · exact fast21Shell18Block5
  · exact fast21Shell18Block6
  · exact fast21Shell18Block7
  · exact fast21Shell18Block8
  · exact fast21Shell18Block9
  · exact fast21Shell18Block10
  · exact fast21Shell18Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell19 : weightedShellBall 1 4118 19 = fast21Shells 19 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast21Blocks20 : Fin 12 → Ball := ![⟨14567585973315475099740918185708948446,992902133883035671748835279403087318,113⟩,⟨-192902531878206428311750,1332827832911360306454407,185⟩,⟨-80307952300,20831557701,24131⟩,⟨0,0,9147⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell20Block0 : fourCells 1 4118 20 0 = fast21Blocks20 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell20Block1 : fourCells 1 4118 20 1 = fast21Blocks20 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell20Block2 : fourCells 1 4118 20 2 = fast21Blocks20 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell20Block3 : fourCells 1 4118 20 3 = fast21Blocks20 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell20Block4 : fourCells 1 4118 20 4 = fast21Blocks20 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell20Block5 : fourCells 1 4118 20 5 = fast21Blocks20 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell20Block6 : fourCells 1 4118 20 6 = fast21Blocks20 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell20Block7 : fourCells 1 4118 20 7 = fast21Blocks20 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell20Block8 : fourCells 1 4118 20 8 = fast21Blocks20 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell20Block9 : fourCells 1 4118 20 9 = fast21Blocks20 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell20Block10 : fourCells 1 4118 20 10 = fast21Blocks20 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell20Block11 : fourCells 1 4118 20 11 = fast21Blocks20 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell20 : weightedShellBall 1 4118 20 = fast21Shells 20 := by
  apply shell_from_blocks 1 4118 20 fast21Blocks20 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast21Shell20Block0
  · exact fast21Shell20Block1
  · exact fast21Shell20Block2
  · exact fast21Shell20Block3
  · exact fast21Shell20Block4
  · exact fast21Shell20Block5
  · exact fast21Shell20Block6
  · exact fast21Shell20Block7
  · exact fast21Shell20Block8
  · exact fast21Shell20Block9
  · exact fast21Shell20Block10
  · exact fast21Shell20Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell21 : weightedShellBall 1 4118 21 = fast21Shells 21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell22 : weightedShellBall 1 4118 22 = fast21Shells 22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell23 : weightedShellBall 1 4118 23 = fast21Shells 23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell24 : weightedShellBall 1 4118 24 = fast21Shells 24 := by decide +kernel

private def fast21Blocks25 : Fin 12 → Ball := ![⟨1739334113060664974688833144815,94107764096903162880966140422,171⟩,⟨-8397161403158,62012857076976,329⟩,⟨0,0,95967⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell25Block0 : fourCells 1 4118 25 0 = fast21Blocks25 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell25Block1 : fourCells 1 4118 25 1 = fast21Blocks25 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell25Block2 : fourCells 1 4118 25 2 = fast21Blocks25 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell25Block3 : fourCells 1 4118 25 3 = fast21Blocks25 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell25Block4 : fourCells 1 4118 25 4 = fast21Blocks25 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell25Block5 : fourCells 1 4118 25 5 = fast21Blocks25 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell25Block6 : fourCells 1 4118 25 6 = fast21Blocks25 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell25Block7 : fourCells 1 4118 25 7 = fast21Blocks25 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell25Block8 : fourCells 1 4118 25 8 = fast21Blocks25 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell25Block9 : fourCells 1 4118 25 9 = fast21Blocks25 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell25Block10 : fourCells 1 4118 25 10 = fast21Blocks25 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell25Block11 : fourCells 1 4118 25 11 = fast21Blocks25 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell25 : weightedShellBall 1 4118 25 = fast21Shells 25 := by
  apply shell_from_blocks 1 4118 25 fast21Blocks25 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast21Shell25Block0
  · exact fast21Shell25Block1
  · exact fast21Shell25Block2
  · exact fast21Shell25Block3
  · exact fast21Shell25Block4
  · exact fast21Shell25Block5
  · exact fast21Shell25Block6
  · exact fast21Shell25Block7
  · exact fast21Shell25Block8
  · exact fast21Shell25Block9
  · exact fast21Shell25Block10
  · exact fast21Shell25Block11

private def fast21Blocks26 : Fin 12 → Ball := ![⟨72162551392038747453005612388,3749745391671358700147601431,189⟩,⟨-71703925946,535160521755,377⟩,⟨0,0,73187⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell26Block0 : fourCells 1 4118 26 0 = fast21Blocks26 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell26Block1 : fourCells 1 4118 26 1 = fast21Blocks26 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell26Block2 : fourCells 1 4118 26 2 = fast21Blocks26 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell26Block3 : fourCells 1 4118 26 3 = fast21Blocks26 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell26Block4 : fourCells 1 4118 26 4 = fast21Blocks26 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell26Block5 : fourCells 1 4118 26 5 = fast21Blocks26 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell26Block6 : fourCells 1 4118 26 6 = fast21Blocks26 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell26Block7 : fourCells 1 4118 26 7 = fast21Blocks26 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell26Block8 : fourCells 1 4118 26 8 = fast21Blocks26 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell26Block9 : fourCells 1 4118 26 9 = fast21Blocks26 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell26Block10 : fourCells 1 4118 26 10 = fast21Blocks26 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell26Block11 : fourCells 1 4118 26 11 = fast21Blocks26 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell26 : weightedShellBall 1 4118 26 = fast21Shells 26 := by
  apply shell_from_blocks 1 4118 26 fast21Blocks26 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast21Shell26Block0
  · exact fast21Shell26Block1
  · exact fast21Shell26Block2
  · exact fast21Shell26Block3
  · exact fast21Shell26Block4
  · exact fast21Shell26Block5
  · exact fast21Shell26Block6
  · exact fast21Shell26Block7
  · exact fast21Shell26Block8
  · exact fast21Shell26Block9
  · exact fast21Shell26Block10
  · exact fast21Shell26Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell27 : weightedShellBall 1 4118 27 = fast21Shells 27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell28 : weightedShellBall 1 4118 28 = fast21Shells 28 := by decide +kernel

private def fast21Blocks29 : Fin 12 → Ball := ![⟨5200335567564334600165751,241519442351045044723406,270⟩,⟨-45218,346986,576⟩,⟨0,0,84363⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell29Block0 : fourCells 1 4118 29 0 = fast21Blocks29 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell29Block1 : fourCells 1 4118 29 1 = fast21Blocks29 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell29Block2 : fourCells 1 4118 29 2 = fast21Blocks29 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell29Block3 : fourCells 1 4118 29 3 = fast21Blocks29 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell29Block4 : fourCells 1 4118 29 4 = fast21Blocks29 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell29Block5 : fourCells 1 4118 29 5 = fast21Blocks29 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell29Block6 : fourCells 1 4118 29 6 = fast21Blocks29 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell29Block7 : fourCells 1 4118 29 7 = fast21Blocks29 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell29Block8 : fourCells 1 4118 29 8 = fast21Blocks29 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell29Block9 : fourCells 1 4118 29 9 = fast21Blocks29 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell29Block10 : fourCells 1 4118 29 10 = fast21Blocks29 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell29Block11 : fourCells 1 4118 29 11 = fast21Blocks29 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell29 : weightedShellBall 1 4118 29 = fast21Shells 29 := by
  apply shell_from_blocks 1 4118 29 fast21Blocks29 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast21Shell29Block0
  · exact fast21Shell29Block1
  · exact fast21Shell29Block2
  · exact fast21Shell29Block3
  · exact fast21Shell29Block4
  · exact fast21Shell29Block5
  · exact fast21Shell29Block6
  · exact fast21Shell29Block7
  · exact fast21Shell29Block8
  · exact fast21Shell29Block9
  · exact fast21Shell29Block10
  · exact fast21Shell29Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell30 : weightedShellBall 1 4118 30 = fast21Shells 30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell31 : weightedShellBall 1 4118 31 = fast21Shells 31 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast21Blocks32 : Fin 12 → Ball := ![⟨379079505805951289362,15914927529084620324,407⟩,⟨0,0,913⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell32Block0 : fourCells 1 4118 32 0 = fast21Blocks32 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell32Block1 : fourCells 1 4118 32 1 = fast21Blocks32 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell32Block2 : fourCells 1 4118 32 2 = fast21Blocks32 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell32Block3 : fourCells 1 4118 32 3 = fast21Blocks32 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell32Block4 : fourCells 1 4118 32 4 = fast21Blocks32 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell32Block5 : fourCells 1 4118 32 5 = fast21Blocks32 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell32Block6 : fourCells 1 4118 32 6 = fast21Blocks32 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell32Block7 : fourCells 1 4118 32 7 = fast21Blocks32 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell32Block8 : fourCells 1 4118 32 8 = fast21Blocks32 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell32Block9 : fourCells 1 4118 32 9 = fast21Blocks32 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell32Block10 : fourCells 1 4118 32 10 = fast21Blocks32 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell32Block11 : fourCells 1 4118 32 11 = fast21Blocks32 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell32 : weightedShellBall 1 4118 32 = fast21Shells 32 := by
  apply shell_from_blocks 1 4118 32 fast21Blocks32 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast21Shell32Block0
  · exact fast21Shell32Block1
  · exact fast21Shell32Block2
  · exact fast21Shell32Block3
  · exact fast21Shell32Block4
  · exact fast21Shell32Block5
  · exact fast21Shell32Block6
  · exact fast21Shell32Block7
  · exact fast21Shell32Block8
  · exact fast21Shell32Block9
  · exact fast21Shell32Block10
  · exact fast21Shell32Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell33 : weightedShellBall 1 4118 33 = fast21Shells 33 := by decide +kernel

private def fast21Blocks34 : Fin 12 → Ball := ![⟨665019647022358416,26239573611909857,547⟩,⟨0,0,1261⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell34Block0 : fourCells 1 4118 34 0 = fast21Blocks34 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell34Block1 : fourCells 1 4118 34 1 = fast21Blocks34 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell34Block2 : fourCells 1 4118 34 2 = fast21Blocks34 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell34Block3 : fourCells 1 4118 34 3 = fast21Blocks34 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell34Block4 : fourCells 1 4118 34 4 = fast21Blocks34 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell34Block5 : fourCells 1 4118 34 5 = fast21Blocks34 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell34Block6 : fourCells 1 4118 34 6 = fast21Blocks34 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell34Block7 : fourCells 1 4118 34 7 = fast21Blocks34 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell34Block8 : fourCells 1 4118 34 8 = fast21Blocks34 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell34Block9 : fourCells 1 4118 34 9 = fast21Blocks34 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell34Block10 : fourCells 1 4118 34 10 = fast21Blocks34 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell34Block11 : fourCells 1 4118 34 11 = fast21Blocks34 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell34 : weightedShellBall 1 4118 34 = fast21Shells 34 := by
  apply shell_from_blocks 1 4118 34 fast21Blocks34 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast21Shell34Block0
  · exact fast21Shell34Block1
  · exact fast21Shell34Block2
  · exact fast21Shell34Block3
  · exact fast21Shell34Block4
  · exact fast21Shell34Block5
  · exact fast21Shell34Block6
  · exact fast21Shell34Block7
  · exact fast21Shell34Block8
  · exact fast21Shell34Block9
  · exact fast21Shell34Block10
  · exact fast21Shell34Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell35 : weightedShellBall 1 4118 35 = fast21Shells 35 := by decide +kernel

private def fast21Blocks36 : Fin 12 → Ball := ![⟨1170928590480247,43578744893919,750⟩,⟨0,0,1182⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell36Block0 : fourCells 1 4118 36 0 = fast21Blocks36 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell36Block1 : fourCells 1 4118 36 1 = fast21Blocks36 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell36Block2 : fourCells 1 4118 36 2 = fast21Blocks36 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell36Block3 : fourCells 1 4118 36 3 = fast21Blocks36 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell36Block4 : fourCells 1 4118 36 4 = fast21Blocks36 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell36Block5 : fourCells 1 4118 36 5 = fast21Blocks36 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell36Block6 : fourCells 1 4118 36 6 = fast21Blocks36 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell36Block7 : fourCells 1 4118 36 7 = fast21Blocks36 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell36Block8 : fourCells 1 4118 36 8 = fast21Blocks36 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell36Block9 : fourCells 1 4118 36 9 = fast21Blocks36 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell36Block10 : fourCells 1 4118 36 10 = fast21Blocks36 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell36Block11 : fourCells 1 4118 36 11 = fast21Blocks36 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell36 : weightedShellBall 1 4118 36 = fast21Shells 36 := by
  apply shell_from_blocks 1 4118 36 fast21Blocks36 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast21Shell36Block0
  · exact fast21Shell36Block1
  · exact fast21Shell36Block2
  · exact fast21Shell36Block3
  · exact fast21Shell36Block4
  · exact fast21Shell36Block5
  · exact fast21Shell36Block6
  · exact fast21Shell36Block7
  · exact fast21Shell36Block8
  · exact fast21Shell36Block9
  · exact fast21Shell36Block10
  · exact fast21Shell36Block11

private def fast21Blocks37 : Fin 12 → Ball := ![⟨49194797506302,1780366310712,880⟩,⟨0,0,818⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell37Block0 : fourCells 1 4118 37 0 = fast21Blocks37 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell37Block1 : fourCells 1 4118 37 1 = fast21Blocks37 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell37Block2 : fourCells 1 4118 37 2 = fast21Blocks37 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell37Block3 : fourCells 1 4118 37 3 = fast21Blocks37 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell37Block4 : fourCells 1 4118 37 4 = fast21Blocks37 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell37Block5 : fourCells 1 4118 37 5 = fast21Blocks37 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell37Block6 : fourCells 1 4118 37 6 = fast21Blocks37 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell37Block7 : fourCells 1 4118 37 7 = fast21Blocks37 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell37Block8 : fourCells 1 4118 37 8 = fast21Blocks37 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell37Block9 : fourCells 1 4118 37 9 = fast21Blocks37 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell37Block10 : fourCells 1 4118 37 10 = fast21Blocks37 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell37Block11 : fourCells 1 4118 37 11 = fast21Blocks37 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell37 : weightedShellBall 1 4118 37 = fast21Shells 37 := by
  apply shell_from_blocks 1 4118 37 fast21Blocks37 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast21Shell37Block0
  · exact fast21Shell37Block1
  · exact fast21Shell37Block2
  · exact fast21Shell37Block3
  · exact fast21Shell37Block4
  · exact fast21Shell37Block5
  · exact fast21Shell37Block6
  · exact fast21Shell37Block7
  · exact fast21Shell37Block8
  · exact fast21Shell37Block9
  · exact fast21Shell37Block10
  · exact fast21Shell37Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell38 : weightedShellBall 1 4118 38 = fast21Shells 38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell39 : weightedShellBall 1 4118 39 = fast21Shells 39 := by decide +kernel

private def fast21Blocks40 : Fin 12 → Ball := ![⟨3664557933,122479861,1453⟩,⟨0,0,583⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell40Block0 : fourCells 1 4118 40 0 = fast21Blocks40 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell40Block1 : fourCells 1 4118 40 1 = fast21Blocks40 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell40Block2 : fourCells 1 4118 40 2 = fast21Blocks40 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell40Block3 : fourCells 1 4118 40 3 = fast21Blocks40 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell40Block4 : fourCells 1 4118 40 4 = fast21Blocks40 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell40Block5 : fourCells 1 4118 40 5 = fast21Blocks40 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell40Block6 : fourCells 1 4118 40 6 = fast21Blocks40 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell40Block7 : fourCells 1 4118 40 7 = fast21Blocks40 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell40Block8 : fourCells 1 4118 40 8 = fast21Blocks40 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell40Block9 : fourCells 1 4118 40 9 = fast21Blocks40 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell40Block10 : fourCells 1 4118 40 10 = fast21Blocks40 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell40Block11 : fourCells 1 4118 40 11 = fast21Blocks40 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell40 : weightedShellBall 1 4118 40 = fast21Shells 40 := by
  apply shell_from_blocks 1 4118 40 fast21Blocks40 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast21Shell40Block0
  · exact fast21Shell40Block1
  · exact fast21Shell40Block2
  · exact fast21Shell40Block3
  · exact fast21Shell40Block4
  · exact fast21Shell40Block5
  · exact fast21Shell40Block6
  · exact fast21Shell40Block7
  · exact fast21Shell40Block8
  · exact fast21Shell40Block9
  · exact fast21Shell40Block10
  · exact fast21Shell40Block11

private def fast21Blocks41 : Fin 12 → Ball := ![⟨154399659,5032178,1725⟩,⟨0,0,1082⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell41Block0 : fourCells 1 4118 41 0 = fast21Blocks41 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell41Block1 : fourCells 1 4118 41 1 = fast21Blocks41 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell41Block2 : fourCells 1 4118 41 2 = fast21Blocks41 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell41Block3 : fourCells 1 4118 41 3 = fast21Blocks41 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell41Block4 : fourCells 1 4118 41 4 = fast21Blocks41 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell41Block5 : fourCells 1 4118 41 5 = fast21Blocks41 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell41Block6 : fourCells 1 4118 41 6 = fast21Blocks41 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell41Block7 : fourCells 1 4118 41 7 = fast21Blocks41 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell41Block8 : fourCells 1 4118 41 8 = fast21Blocks41 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell41Block9 : fourCells 1 4118 41 9 = fast21Blocks41 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell41Block10 : fourCells 1 4118 41 10 = fast21Blocks41 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell41Block11 : fourCells 1 4118 41 11 = fast21Blocks41 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell41 : weightedShellBall 1 4118 41 = fast21Shells 41 := by
  apply shell_from_blocks 1 4118 41 fast21Blocks41 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast21Shell41Block0
  · exact fast21Shell41Block1
  · exact fast21Shell41Block2
  · exact fast21Shell41Block3
  · exact fast21Shell41Block4
  · exact fast21Shell41Block5
  · exact fast21Shell41Block6
  · exact fast21Shell41Block7
  · exact fast21Shell41Block8
  · exact fast21Shell41Block9
  · exact fast21Shell41Block10
  · exact fast21Shell41Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell42 : weightedShellBall 1 4118 42 = fast21Shells 42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell43 : weightedShellBall 1 4118 43 = fast21Shells 43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell44 : weightedShellBall 1 4118 44 = fast21Shells 44 := by decide +kernel

private def fast21Blocks45 : Fin 12 → Ball := ![⟨410,-11,3495⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell45Block0 : fourCells 1 4118 45 0 = fast21Blocks45 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell45Block1 : fourCells 1 4118 45 1 = fast21Blocks45 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell45Block2 : fourCells 1 4118 45 2 = fast21Blocks45 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell45Block3 : fourCells 1 4118 45 3 = fast21Blocks45 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell45Block4 : fourCells 1 4118 45 4 = fast21Blocks45 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell45Block5 : fourCells 1 4118 45 5 = fast21Blocks45 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell45Block6 : fourCells 1 4118 45 6 = fast21Blocks45 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell45Block7 : fourCells 1 4118 45 7 = fast21Blocks45 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell45Block8 : fourCells 1 4118 45 8 = fast21Blocks45 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell45Block9 : fourCells 1 4118 45 9 = fast21Blocks45 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell45Block10 : fourCells 1 4118 45 10 = fast21Blocks45 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell45Block11 : fourCells 1 4118 45 11 = fast21Blocks45 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell45 : weightedShellBall 1 4118 45 = fast21Shells 45 := by
  apply shell_from_blocks 1 4118 45 fast21Blocks45 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast21Shell45Block0
  · exact fast21Shell45Block1
  · exact fast21Shell45Block2
  · exact fast21Shell45Block3
  · exact fast21Shell45Block4
  · exact fast21Shell45Block5
  · exact fast21Shell45Block6
  · exact fast21Shell45Block7
  · exact fast21Shell45Block8
  · exact fast21Shell45Block9
  · exact fast21Shell45Block10
  · exact fast21Shell45Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell46 : weightedShellBall 1 4118 46 = fast21Shells 46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell47 : weightedShellBall 1 4118 47 = fast21Shells 47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell48 : weightedShellBall 1 4118 48 = fast21Shells 48 := by decide +kernel

private def fast21Blocks49 : Fin 12 → Ball := ![⟨0,0,5496⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell49Block0 : fourCells 1 4118 49 0 = fast21Blocks49 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell49Block1 : fourCells 1 4118 49 1 = fast21Blocks49 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell49Block2 : fourCells 1 4118 49 2 = fast21Blocks49 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell49Block3 : fourCells 1 4118 49 3 = fast21Blocks49 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell49Block4 : fourCells 1 4118 49 4 = fast21Blocks49 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell49Block5 : fourCells 1 4118 49 5 = fast21Blocks49 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell49Block6 : fourCells 1 4118 49 6 = fast21Blocks49 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell49Block7 : fourCells 1 4118 49 7 = fast21Blocks49 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell49Block8 : fourCells 1 4118 49 8 = fast21Blocks49 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell49Block9 : fourCells 1 4118 49 9 = fast21Blocks49 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell49Block10 : fourCells 1 4118 49 10 = fast21Blocks49 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell49Block11 : fourCells 1 4118 49 11 = fast21Blocks49 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell49 : weightedShellBall 1 4118 49 = fast21Shells 49 := by
  apply shell_from_blocks 1 4118 49 fast21Blocks49 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast21Shell49Block0
  · exact fast21Shell49Block1
  · exact fast21Shell49Block2
  · exact fast21Shell49Block3
  · exact fast21Shell49Block4
  · exact fast21Shell49Block5
  · exact fast21Shell49Block6
  · exact fast21Shell49Block7
  · exact fast21Shell49Block8
  · exact fast21Shell49Block9
  · exact fast21Shell49Block10
  · exact fast21Shell49Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast21Blocks50 : Fin 12 → Ball := ![⟨0,0,6071⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell50Block0 : fourCells 1 4118 50 0 = fast21Blocks50 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell50Block1 : fourCells 1 4118 50 1 = fast21Blocks50 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell50Block2 : fourCells 1 4118 50 2 = fast21Blocks50 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell50Block3 : fourCells 1 4118 50 3 = fast21Blocks50 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell50Block4 : fourCells 1 4118 50 4 = fast21Blocks50 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell50Block5 : fourCells 1 4118 50 5 = fast21Blocks50 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell50Block6 : fourCells 1 4118 50 6 = fast21Blocks50 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell50Block7 : fourCells 1 4118 50 7 = fast21Blocks50 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell50Block8 : fourCells 1 4118 50 8 = fast21Blocks50 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell50Block9 : fourCells 1 4118 50 9 = fast21Blocks50 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell50Block10 : fourCells 1 4118 50 10 = fast21Blocks50 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell50Block11 : fourCells 1 4118 50 11 = fast21Blocks50 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell50 : weightedShellBall 1 4118 50 = fast21Shells 50 := by
  apply shell_from_blocks 1 4118 50 fast21Blocks50 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast21Shell50Block0
  · exact fast21Shell50Block1
  · exact fast21Shell50Block2
  · exact fast21Shell50Block3
  · exact fast21Shell50Block4
  · exact fast21Shell50Block5
  · exact fast21Shell50Block6
  · exact fast21Shell50Block7
  · exact fast21Shell50Block8
  · exact fast21Shell50Block9
  · exact fast21Shell50Block10
  · exact fast21Shell50Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell51 : weightedShellBall 1 4118 51 = fast21Shells 51 := by decide +kernel

private def fast21Blocks52 : Fin 12 → Ball := ![⟨0,0,5194⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell52Block0 : fourCells 1 4118 52 0 = fast21Blocks52 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell52Block1 : fourCells 1 4118 52 1 = fast21Blocks52 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell52Block2 : fourCells 1 4118 52 2 = fast21Blocks52 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell52Block3 : fourCells 1 4118 52 3 = fast21Blocks52 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell52Block4 : fourCells 1 4118 52 4 = fast21Blocks52 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell52Block5 : fourCells 1 4118 52 5 = fast21Blocks52 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell52Block6 : fourCells 1 4118 52 6 = fast21Blocks52 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell52Block7 : fourCells 1 4118 52 7 = fast21Blocks52 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell52Block8 : fourCells 1 4118 52 8 = fast21Blocks52 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell52Block9 : fourCells 1 4118 52 9 = fast21Blocks52 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell52Block10 : fourCells 1 4118 52 10 = fast21Blocks52 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell52Block11 : fourCells 1 4118 52 11 = fast21Blocks52 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell52 : weightedShellBall 1 4118 52 = fast21Shells 52 := by
  apply shell_from_blocks 1 4118 52 fast21Blocks52 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast21Shell52Block0
  · exact fast21Shell52Block1
  · exact fast21Shell52Block2
  · exact fast21Shell52Block3
  · exact fast21Shell52Block4
  · exact fast21Shell52Block5
  · exact fast21Shell52Block6
  · exact fast21Shell52Block7
  · exact fast21Shell52Block8
  · exact fast21Shell52Block9
  · exact fast21Shell52Block10
  · exact fast21Shell52Block11

private def fast21Blocks53 : Fin 12 → Ball := ![⟨0,0,6273⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell53Block0 : fourCells 1 4118 53 0 = fast21Blocks53 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell53Block1 : fourCells 1 4118 53 1 = fast21Blocks53 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell53Block2 : fourCells 1 4118 53 2 = fast21Blocks53 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell53Block3 : fourCells 1 4118 53 3 = fast21Blocks53 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell53Block4 : fourCells 1 4118 53 4 = fast21Blocks53 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell53Block5 : fourCells 1 4118 53 5 = fast21Blocks53 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell53Block6 : fourCells 1 4118 53 6 = fast21Blocks53 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell53Block7 : fourCells 1 4118 53 7 = fast21Blocks53 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell53Block8 : fourCells 1 4118 53 8 = fast21Blocks53 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell53Block9 : fourCells 1 4118 53 9 = fast21Blocks53 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell53Block10 : fourCells 1 4118 53 10 = fast21Blocks53 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell53Block11 : fourCells 1 4118 53 11 = fast21Blocks53 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell53 : weightedShellBall 1 4118 53 = fast21Shells 53 := by
  apply shell_from_blocks 1 4118 53 fast21Blocks53 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast21Shell53Block0
  · exact fast21Shell53Block1
  · exact fast21Shell53Block2
  · exact fast21Shell53Block3
  · exact fast21Shell53Block4
  · exact fast21Shell53Block5
  · exact fast21Shell53Block6
  · exact fast21Shell53Block7
  · exact fast21Shell53Block8
  · exact fast21Shell53Block9
  · exact fast21Shell53Block10
  · exact fast21Shell53Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell54 : weightedShellBall 1 4118 54 = fast21Shells 54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell55 : weightedShellBall 1 4118 55 = fast21Shells 55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell56 : weightedShellBall 1 4118 56 = fast21Shells 56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell57 : weightedShellBall 1 4118 57 = fast21Shells 57 := by decide +kernel

private def fast21Blocks58 : Fin 12 → Ball := ![⟨0,0,6903⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell58Block0 : fourCells 1 4118 58 0 = fast21Blocks58 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell58Block1 : fourCells 1 4118 58 1 = fast21Blocks58 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell58Block2 : fourCells 1 4118 58 2 = fast21Blocks58 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell58Block3 : fourCells 1 4118 58 3 = fast21Blocks58 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell58Block4 : fourCells 1 4118 58 4 = fast21Blocks58 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell58Block5 : fourCells 1 4118 58 5 = fast21Blocks58 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell58Block6 : fourCells 1 4118 58 6 = fast21Blocks58 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell58Block7 : fourCells 1 4118 58 7 = fast21Blocks58 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell58Block8 : fourCells 1 4118 58 8 = fast21Blocks58 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell58Block9 : fourCells 1 4118 58 9 = fast21Blocks58 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell58Block10 : fourCells 1 4118 58 10 = fast21Blocks58 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell58Block11 : fourCells 1 4118 58 11 = fast21Blocks58 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell58 : weightedShellBall 1 4118 58 = fast21Shells 58 := by
  apply shell_from_blocks 1 4118 58 fast21Blocks58 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast21Shell58Block0
  · exact fast21Shell58Block1
  · exact fast21Shell58Block2
  · exact fast21Shell58Block3
  · exact fast21Shell58Block4
  · exact fast21Shell58Block5
  · exact fast21Shell58Block6
  · exact fast21Shell58Block7
  · exact fast21Shell58Block8
  · exact fast21Shell58Block9
  · exact fast21Shell58Block10
  · exact fast21Shell58Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell59 : weightedShellBall 1 4118 59 = fast21Shells 59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shell60 : weightedShellBall 1 4118 60 = fast21Shells 60 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast21Shells_correct : ∀ n : Fin 61, weightedShellBall 1 4118 n.val = fast21Shells n := by
  intro n
  fin_cases n
  · exact fast21Shell0
  · exact fast21Shell1
  · exact fast21Shell2
  · exact fast21Shell3
  · exact fast21Shell4
  · exact fast21Shell5
  · exact fast21Shell6
  · exact fast21Shell7
  · exact fast21Shell8
  · exact fast21Shell9
  · exact fast21Shell10
  · exact fast21Shell11
  · exact fast21Shell12
  · exact fast21Shell13
  · exact fast21Shell14
  · exact fast21Shell15
  · exact fast21Shell16
  · exact fast21Shell17
  · exact fast21Shell18
  · exact fast21Shell19
  · exact fast21Shell20
  · exact fast21Shell21
  · exact fast21Shell22
  · exact fast21Shell23
  · exact fast21Shell24
  · exact fast21Shell25
  · exact fast21Shell26
  · exact fast21Shell27
  · exact fast21Shell28
  · exact fast21Shell29
  · exact fast21Shell30
  · exact fast21Shell31
  · exact fast21Shell32
  · exact fast21Shell33
  · exact fast21Shell34
  · exact fast21Shell35
  · exact fast21Shell36
  · exact fast21Shell37
  · exact fast21Shell38
  · exact fast21Shell39
  · exact fast21Shell40
  · exact fast21Shell41
  · exact fast21Shell42
  · exact fast21Shell43
  · exact fast21Shell44
  · exact fast21Shell45
  · exact fast21Shell46
  · exact fast21Shell47
  · exact fast21Shell48
  · exact fast21Shell49
  · exact fast21Shell50
  · exact fast21Shell51
  · exact fast21Shell52
  · exact fast21Shell53
  · exact fast21Shell54
  · exact fast21Shell55
  · exact fast21Shell56
  · exact fast21Shell57
  · exact fast21Shell58
  · exact fast21Shell59
  · exact fast21Shell60

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private def endpointCert21 : endpointGuard 1 0 true := by
  have h := endpointSum_eq_table 1 4118 fast21Shells fast21Shells_correct
  unfold endpointGuard
  rw [show endpointMilli 1 0 true = 4118 by decide, h]
  decide +kernel

end A263979EndpointRuntime
namespace A263979EndpointRuntime

def fast22Shells : Fin 61 → Ball := ![⟨0,0,0⟩,⟨-10211213418179518175079896865569808784444842359879316832156899052,37001231446583184892946409987317777021157380946542123432167242472,25783745888⟩,⟨9849802137729447891493678503536783976666232762957892287905939008,28283400107273709385817844223562906344061612714136900639578032128,17941351872⟩,⟨0,0,0⟩,⟨427563961767469783898067013825579677619083870709310803310263296,320308400342647357870529517659155540010345532784726002931521536,12547017728⟩,⟨-66566718457967272777937825043121710259717516682956803520721224,-37461775253493122881485718222740677342987213255333476872138096,82062715656⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨13994061890279915802145875303379265133557259988141422706688,4562955377276087267934689309656363537059504269337343164416,9164013568⟩,⟨865056107766095641002981700917670656476069020666256946804,247660198654606606098082160075356889480140880756761084152,21715597800⟩,⟨-86639910086896965186974780589643358042217036873705928576,-22111788012931130295245278291815655721908929417312353408,62024105600⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-152255316960980375099636747519871605350869409132248,-29322327462383992790319012289079198122403003054120,3943085096⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1362932573847618633385931427483954840855975297024,210794418996299948269664798303902285308729753600,6575620096⟩,⟨-53510441547528605016300866199800930070208156592,-7766341571930227457825525947988424237547669640,8958567768⟩,⟨3613151806463318464148935359657800256693361344,493978841933004228581689423752899685456209280,15410476800⟩,⟨0,0,0⟩,⟨-15564869258377025716595022921340867034275840,-1906742806739539826894269886448058441091072,43565783040⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨4979331723226728853706754136206911808,484140868826268562753583059864655112,330250542336⟩,⟨-2194589287015181190063764382210304,-204924250413177810501973369529088,2752331648⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-29146670546371288004403890277312,-2432438908548973345754442289416,771039084488⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1583827126567247456558383104,119482037229152247136387072,5951717376⟩,⟨0,0,0⟩,⟨-2687375494782311442099200,-190530914186500769605120,7903023488⟩,⟨0,0,0⟩,⟨7842883420537041162240,524481762331730110464,14458134528⟩,⟨181677244645831381808,11814059764674208440,7214784224⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-63126582896492544,-3791048060633088,40650604544⟩,⟨2204547860663392,129102016409120,45768778224⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-12087933912,193628232,115845005088⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,143497426492⟩,⟨0,0,318080505600⟩,⟨0,0,0⟩,⟨0,0,2852153344⟩,⟨0,0,269916619728⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,750907001088⟩,⟨0,0,0⟩,⟨0,0,0⟩]

end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell0 : weightedShellBall 1 7399 0 = fast22Shells 0 := by decide +kernel

private def fast22Blocks1 : Fin 12 → Ball := ![⟨-92143791525446769383469150474087585722904738495108379789022051,23850676057268866861674750698536029859482607077802098098621926040,1544⟩,⟨-13014594461274686949276137856054524722705969437067440921645909590,-15458053240356052649265686903479460876844151905587125580233585158,1569⟩,⟨12529249430103999874359916159761529098349751276514820725138679211,-78295382384641419547804321020855710601411491437562970826781464,1411⟩,⟨-1949862882750391707420888147190466527887986803240584827108602502,1201883260388095109845000971498100978209182384038349641905525075,665⟩,⟨-26358472208545268866785739145966478062894937671335514265459643,-267756017317839986981261349145868176291064137355504736360741141,3088⟩,⟨917230890206686931733253180467504785017553910990132804101547,1853111382845818437803829226415437970899322875943506388152290,8656⟩,⟨-10407921867110434763280842339253925662313572895678583395534,72701801751228140830640513023107285210871663799154925956,85966⟩,⟨141852038153705856111147573195887011593711845026490409,-37280599273692428332777737037955773113682761677863756,253503⟩,⟨-337833285315384574886801328508755187289971852370,1337119351236941865068962604428720552409895065920,5437362⟩,⟨3646363080792831351680370852119386428,-68034517612910020637740157618367192680,15591136⟩,⟨1872048955132829848236359332,1241370757560957069542379536,1593857796⟩,⟨0,0,4830693776⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell1Block0 : fourCells 1 7399 1 0 = fast22Blocks1 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell1Block1 : fourCells 1 7399 1 1 = fast22Blocks1 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell1Block2 : fourCells 1 7399 1 2 = fast22Blocks1 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell1Block3 : fourCells 1 7399 1 3 = fast22Blocks1 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell1Block4 : fourCells 1 7399 1 4 = fast22Blocks1 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell1Block5 : fourCells 1 7399 1 5 = fast22Blocks1 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell1Block6 : fourCells 1 7399 1 6 = fast22Blocks1 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell1Block7 : fourCells 1 7399 1 7 = fast22Blocks1 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell1Block8 : fourCells 1 7399 1 8 = fast22Blocks1 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell1Block9 : fourCells 1 7399 1 9 = fast22Blocks1 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell1Block10 : fourCells 1 7399 1 10 = fast22Blocks1 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell1Block11 : fourCells 1 7399 1 11 = fast22Blocks1 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell1 : weightedShellBall 1 7399 1 = fast22Shells 1 := by
  apply shell_from_blocks 1 7399 1 fast22Blocks1 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast22Shell1Block0
  · exact fast22Shell1Block1
  · exact fast22Shell1Block2
  · exact fast22Shell1Block3
  · exact fast22Shell1Block4
  · exact fast22Shell1Block5
  · exact fast22Shell1Block6
  · exact fast22Shell1Block7
  · exact fast22Shell1Block8
  · exact fast22Shell1Block9
  · exact fast22Shell1Block10
  · exact fast22Shell1Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast22Blocks2 : Fin 12 → Ball := ![⟨227030507869424364019122122188874282396269909862046576492647445,505049273352089315714811322422179528869856907379805105659488742,105⟩,⟨-83420724479915828852989791172402281945368336744445133437622898,-57341353653586091552406370801188611004633348157641157307276815,87⟩,⟨10352080456367362041441435804670481428219977784777470402119979,-5849559635907449325754790822473605551163767865056778611860767,242⟩,⟨-58516546195731829894755072038154269945679317732756152352345,70186010943957399149710090021615685035016686950861458979227,494⟩,⟨-188901698945142594808641587597715855517415110007139439337,-419402455764123357955493562103344452912923571849078317273,4039⟩,⟨4041463153789437654254304084163690549225750907952170,5067730805703294740535749112752791559559539348582805,11864⟩,⟨-60084284916959201797441773749557379163265291677,10235258606925870384984173598137668661314975840,237394⟩,⟨2815193013116428641288316019632113682,-1068212547223456315169255267003274235,682660⟩,⟨-16729049528481690441596722,97850729009929956712109228,74872324⟩,⟨0,0,204524414⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell2Block0 : fourCells 1 7399 2 0 = fast22Blocks2 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell2Block1 : fourCells 1 7399 2 1 = fast22Blocks2 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell2Block2 : fourCells 1 7399 2 2 = fast22Blocks2 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell2Block3 : fourCells 1 7399 2 3 = fast22Blocks2 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell2Block4 : fourCells 1 7399 2 4 = fast22Blocks2 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell2Block5 : fourCells 1 7399 2 5 = fast22Blocks2 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell2Block6 : fourCells 1 7399 2 6 = fast22Blocks2 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell2Block7 : fourCells 1 7399 2 7 = fast22Blocks2 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell2Block8 : fourCells 1 7399 2 8 = fast22Blocks2 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell2Block9 : fourCells 1 7399 2 9 = fast22Blocks2 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell2Block10 : fourCells 1 7399 2 10 = fast22Blocks2 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell2Block11 : fourCells 1 7399 2 11 = fast22Blocks2 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell2 : weightedShellBall 1 7399 2 = fast22Shells 2 := by
  apply shell_from_blocks 1 7399 2 fast22Blocks2 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast22Shell2Block0
  · exact fast22Shell2Block1
  · exact fast22Shell2Block2
  · exact fast22Shell2Block3
  · exact fast22Shell2Block4
  · exact fast22Shell2Block5
  · exact fast22Shell2Block6
  · exact fast22Shell2Block7
  · exact fast22Shell2Block8
  · exact fast22Shell2Block9
  · exact fast22Shell2Block10
  · exact fast22Shell2Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell3 : weightedShellBall 1 7399 3 = fast22Shells 3 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast22Blocks4 : Fin 12 → Ball := ![⟨421411903195477984715132785458342306626931431318224368714080,313927569665091188679703533515915561807031115404362371828612,73⟩,⟨-3882549239244444976241181871216120776704472646678578852390,-1111268410791864404805231938402648445390041091583005828456,82⟩,⟨13577589946157375277695258881960756569483671026576139328,-15129298589018705192584997399154230246256543887668063669,283⟩,⟨-132633499001212696442607999337150279333237973922414,253908500656070461190705512739504872001008837847453,638⟩,⟨-1487275000627693182419487581002554623159422373,-2245805337290389253775744328137663338265620540,10793⟩,⟨93478824930396977882380475484280346,94707453584842648203241900446623354,31595⟩,⟨-4254156450345625385578898,1072133304011621270451060,3260189⟩,⟨0,0,8949294⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell4Block0 : fourCells 1 7399 4 0 = fast22Blocks4 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell4Block1 : fourCells 1 7399 4 1 = fast22Blocks4 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell4Block2 : fourCells 1 7399 4 2 = fast22Blocks4 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell4Block3 : fourCells 1 7399 4 3 = fast22Blocks4 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell4Block4 : fourCells 1 7399 4 4 = fast22Blocks4 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell4Block5 : fourCells 1 7399 4 5 = fast22Blocks4 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell4Block6 : fourCells 1 7399 4 6 = fast22Blocks4 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell4Block7 : fourCells 1 7399 4 7 = fast22Blocks4 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell4Block8 : fourCells 1 7399 4 8 = fast22Blocks4 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell4Block9 : fourCells 1 7399 4 9 = fast22Blocks4 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell4Block10 : fourCells 1 7399 4 10 = fast22Blocks4 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell4Block11 : fourCells 1 7399 4 11 = fast22Blocks4 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell4 : weightedShellBall 1 7399 4 = fast22Shells 4 := by
  apply shell_from_blocks 1 7399 4 fast22Blocks4 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast22Shell4Block0
  · exact fast22Shell4Block1
  · exact fast22Shell4Block2
  · exact fast22Shell4Block3
  · exact fast22Shell4Block4
  · exact fast22Shell4Block5
  · exact fast22Shell4Block6
  · exact fast22Shell4Block7
  · exact fast22Shell4Block8
  · exact fast22Shell4Block9
  · exact fast22Shell4Block10
  · exact fast22Shell4Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast22Blocks5 : Fin 12 → Ball := ![⟨15817202015620559552021620148747561813195829466858118046018,8891191873563204290526186399910942632915802168640211249216,72⟩,⟨-28150706392512238755660241847962597106133842311326930891,-5547974618955722618854539562145250336394541182755727354,83⟩,⟨18533751080420883054400011017417885264482282757405507,-23582667359680271649474778080087618303974698124714016,324⟩,⟨-7763218951974288696378581815074799063367001414,16546337002554210553425613073114755886824485500,762⟩,⟨-4300971459599524950829004441773185297527,-6069517852590306234697152247647977210093,19648⟩,⟨493317008188596937350365965,479584487225397106758247699,57147⟩,⟨-40976645562819,10996931997354,13612469⟩,⟨0,0,5774086⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell5Block0 : fourCells 1 7399 5 0 = fast22Blocks5 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell5Block1 : fourCells 1 7399 5 1 = fast22Blocks5 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell5Block2 : fourCells 1 7399 5 2 = fast22Blocks5 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell5Block3 : fourCells 1 7399 5 3 = fast22Blocks5 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell5Block4 : fourCells 1 7399 5 4 = fast22Blocks5 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell5Block5 : fourCells 1 7399 5 5 = fast22Blocks5 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell5Block6 : fourCells 1 7399 5 6 = fast22Blocks5 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell5Block7 : fourCells 1 7399 5 7 = fast22Blocks5 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell5Block8 : fourCells 1 7399 5 8 = fast22Blocks5 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell5Block9 : fourCells 1 7399 5 9 = fast22Blocks5 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell5Block10 : fourCells 1 7399 5 10 = fast22Blocks5 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell5Block11 : fourCells 1 7399 5 11 = fast22Blocks5 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell5 : weightedShellBall 1 7399 5 = fast22Shells 5 := by
  apply shell_from_blocks 1 7399 5 fast22Blocks5 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast22Shell5Block0
  · exact fast22Shell5Block1
  · exact fast22Shell5Block2
  · exact fast22Shell5Block3
  · exact fast22Shell5Block4
  · exact fast22Shell5Block5
  · exact fast22Shell5Block6
  · exact fast22Shell5Block7
  · exact fast22Shell5Block8
  · exact fast22Shell5Block9
  · exact fast22Shell5Block10
  · exact fast22Shell5Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell6 : weightedShellBall 1 7399 6 = fast22Shells 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell7 : weightedShellBall 1 7399 7 = fast22Shells 7 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast22Blocks8 : Fin 12 → Ball := ![⟨854142387108134598587166745805410646759447327957721142,278501519032088699953877499375412349808175953313168862,75⟩,⟨-12633126934083781043998425635534493941686838941424,-824518020655914325639411962136873121017824413611,89⟩,⟨64204502416852804878915312976274868992784496,-100244358257993196730892101738016293458802623,575⟩,⟨-2157967823801476894076297945003297,5470713577675473227826844398255397,1521⟩,⟨-119347910859730468476035,-152802133635977801661201,145655⟩,⟨0,0,411412⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell8Block0 : fourCells 1 7399 8 0 = fast22Blocks8 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell8Block1 : fourCells 1 7399 8 1 = fast22Blocks8 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell8Block2 : fourCells 1 7399 8 2 = fast22Blocks8 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell8Block3 : fourCells 1 7399 8 3 = fast22Blocks8 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell8Block4 : fourCells 1 7399 8 4 = fast22Blocks8 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell8Block5 : fourCells 1 7399 8 5 = fast22Blocks8 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell8Block6 : fourCells 1 7399 8 6 = fast22Blocks8 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell8Block7 : fourCells 1 7399 8 7 = fast22Blocks8 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell8Block8 : fourCells 1 7399 8 8 = fast22Blocks8 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell8Block9 : fourCells 1 7399 8 9 = fast22Blocks8 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell8Block10 : fourCells 1 7399 8 10 = fast22Blocks8 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell8Block11 : fourCells 1 7399 8 11 = fast22Blocks8 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell8 : weightedShellBall 1 7399 8 = fast22Shells 8 := by
  apply shell_from_blocks 1 7399 8 fast22Blocks8 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast22Shell8Block0
  · exact fast22Shell8Block1
  · exact fast22Shell8Block2
  · exact fast22Shell8Block3
  · exact fast22Shell8Block4
  · exact fast22Shell8Block5
  · exact fast22Shell8Block6
  · exact fast22Shell8Block7
  · exact fast22Shell8Block8
  · exact fast22Shell8Block9
  · exact fast22Shell8Block10
  · exact fast22Shell8Block11

private def fast22Blocks9 : Fin 12 → Ball := ![⟨32962152939068674825086632640098750184117934588575531,9436835381774225342012736159134460177644147427584293,77⟩,⟨-100364636772704322568892238742263961887908812162,-4157151541610762769797254963331848904809859227,95⟩,⟨103063623900835973356142030160982155171889,-167318463071645280795874175546674531936721,736⟩,⟨-149648145327428663700046331349,392532517844399814326474436597,1998⟩,⟨-372740471729228168,-468929649599214384,295656⟩,⟨0,0,528888⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell9Block0 : fourCells 1 7399 9 0 = fast22Blocks9 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell9Block1 : fourCells 1 7399 9 1 = fast22Blocks9 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell9Block2 : fourCells 1 7399 9 2 = fast22Blocks9 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell9Block3 : fourCells 1 7399 9 3 = fast22Blocks9 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell9Block4 : fourCells 1 7399 9 4 = fast22Blocks9 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell9Block5 : fourCells 1 7399 9 5 = fast22Blocks9 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell9Block6 : fourCells 1 7399 9 6 = fast22Blocks9 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell9Block7 : fourCells 1 7399 9 7 = fast22Blocks9 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell9Block8 : fourCells 1 7399 9 8 = fast22Blocks9 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell9Block9 : fourCells 1 7399 9 9 = fast22Blocks9 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell9Block10 : fourCells 1 7399 9 10 = fast22Blocks9 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell9Block11 : fourCells 1 7399 9 11 = fast22Blocks9 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell9 : weightedShellBall 1 7399 9 = fast22Shells 9 := by
  apply shell_from_blocks 1 7399 9 fast22Blocks9 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast22Shell9Block0
  · exact fast22Shell9Block1
  · exact fast22Shell9Block2
  · exact fast22Shell9Block3
  · exact fast22Shell9Block4
  · exact fast22Shell9Block5
  · exact fast22Shell9Block6
  · exact fast22Shell9Block7
  · exact fast22Shell9Block8
  · exact fast22Shell9Block9
  · exact fast22Shell9Block10
  · exact fast22Shell9Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast22Blocks10 : Fin 12 → Ball := ![⟨1284392263991725755898143141925190214915157818660641,327795737041063521691064004975325319284389596424015,79⟩,⟨-807532914093358275568159082798142291365857699,-18158381877986639615115216092609838162706094,96⟩,⟨168490255655156646716593247704264816334,-282297534398352610909051103253764792069,959⟩,⟨-10571099655740797094517705,28509452215943280788981171,2663⟩,⟨-1176658062050,-1459841070680,607668⟩,⟨0,0,308010⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell10Block0 : fourCells 1 7399 10 0 = fast22Blocks10 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell10Block1 : fourCells 1 7399 10 1 = fast22Blocks10 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell10Block2 : fourCells 1 7399 10 2 = fast22Blocks10 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell10Block3 : fourCells 1 7399 10 3 = fast22Blocks10 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell10Block4 : fourCells 1 7399 10 4 = fast22Blocks10 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell10Block5 : fourCells 1 7399 10 5 = fast22Blocks10 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell10Block6 : fourCells 1 7399 10 6 = fast22Blocks10 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell10Block7 : fourCells 1 7399 10 7 = fast22Blocks10 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell10Block8 : fourCells 1 7399 10 8 = fast22Blocks10 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell10Block9 : fourCells 1 7399 10 9 = fast22Blocks10 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell10Block10 : fourCells 1 7399 10 10 = fast22Blocks10 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell10Block11 : fourCells 1 7399 10 11 = fast22Blocks10 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell10 : weightedShellBall 1 7399 10 = fast22Shells 10 := by
  apply shell_from_blocks 1 7399 10 fast22Blocks10 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast22Shell10Block0
  · exact fast22Shell10Block1
  · exact fast22Shell10Block2
  · exact fast22Shell10Block3
  · exact fast22Shell10Block4
  · exact fast22Shell10Block5
  · exact fast22Shell10Block6
  · exact fast22Shell10Block7
  · exact fast22Shell10Block8
  · exact fast22Shell10Block9
  · exact fast22Shell10Block10
  · exact fast22Shell10Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell11 : weightedShellBall 1 7399 11 = fast22Shells 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell12 : weightedShellBall 1 7399 12 = fast22Shells 12 := by decide +kernel

private def fast22Blocks13 : Fin 12 → Ball := ![⟨79631442370081038710904910612243593343911004567,15335945318199551665018975474726308913118256110,85⟩,⟨-444882098554107588628761183704266814184,7315090339066188621184779564912466884,110⟩,⟨794895537598040400531596478850,-1423374383609991017296731323225,2353⟩,⟨-4025388467804,11518702170866,6772⟩,⟨0,0,2052963⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell13Block0 : fourCells 1 7399 13 0 = fast22Blocks13 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell13Block1 : fourCells 1 7399 13 1 = fast22Blocks13 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell13Block2 : fourCells 1 7399 13 2 = fast22Blocks13 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell13Block3 : fourCells 1 7399 13 3 = fast22Blocks13 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell13Block4 : fourCells 1 7399 13 4 = fast22Blocks13 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell13Block5 : fourCells 1 7399 13 5 = fast22Blocks13 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell13Block6 : fourCells 1 7399 13 6 = fast22Blocks13 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell13Block7 : fourCells 1 7399 13 7 = fast22Blocks13 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell13Block8 : fourCells 1 7399 13 8 = fast22Blocks13 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell13Block9 : fourCells 1 7399 13 9 = fast22Blocks13 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell13Block10 : fourCells 1 7399 13 10 = fast22Blocks13 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell13Block11 : fourCells 1 7399 13 11 = fast22Blocks13 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell13 : weightedShellBall 1 7399 13 = fast22Shells 13 := by
  apply shell_from_blocks 1 7399 13 fast22Blocks13 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast22Shell13Block0
  · exact fast22Shell13Block1
  · exact fast22Shell13Block2
  · exact fast22Shell13Block3
  · exact fast22Shell13Block4
  · exact fast22Shell13Block5
  · exact fast22Shell13Block6
  · exact fast22Shell13Block7
  · exact fast22Shell13Block8
  · exact fast22Shell13Block9
  · exact fast22Shell13Block10
  · exact fast22Shell13Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell14 : weightedShellBall 1 7399 14 = fast22Shells 14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell15 : weightedShellBall 1 7399 15 = fast22Shells 15 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast22Blocks16 : Fin 12 → Ball := ![⟨5199175162947444770568865333501616715631530,804116893743676087547575998843626392550650,96⟩,⟨-259690584377797395942476264543160,10519882116597636001628485648386,134⟩,⟨4044014207655053885901,-7554378620041692664636,6378⟩,⟨0,0,18476⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell16Block0 : fourCells 1 7399 16 0 = fast22Blocks16 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell16Block1 : fourCells 1 7399 16 1 = fast22Blocks16 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell16Block2 : fourCells 1 7399 16 2 = fast22Blocks16 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell16Block3 : fourCells 1 7399 16 3 = fast22Blocks16 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell16Block4 : fourCells 1 7399 16 4 = fast22Blocks16 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell16Block5 : fourCells 1 7399 16 5 = fast22Blocks16 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell16Block6 : fourCells 1 7399 16 6 = fast22Blocks16 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell16Block7 : fourCells 1 7399 16 7 = fast22Blocks16 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell16Block8 : fourCells 1 7399 16 8 = fast22Blocks16 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell16Block9 : fourCells 1 7399 16 9 = fast22Blocks16 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell16Block10 : fourCells 1 7399 16 10 = fast22Blocks16 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell16Block11 : fourCells 1 7399 16 11 = fast22Blocks16 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell16 : weightedShellBall 1 7399 16 = fast22Shells 16 := by
  apply shell_from_blocks 1 7399 16 fast22Blocks16 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast22Shell16Block0
  · exact fast22Shell16Block1
  · exact fast22Shell16Block2
  · exact fast22Shell16Block3
  · exact fast22Shell16Block4
  · exact fast22Shell16Block5
  · exact fast22Shell16Block6
  · exact fast22Shell16Block7
  · exact fast22Shell16Block8
  · exact fast22Shell16Block9
  · exact fast22Shell16Block10
  · exact fast22Shell16Block11

private def fast22Blocks17 : Fin 12 → Ball := ![⟨211143192446430121432973710750972533900342,30644676173112923208628193234125357939906,100⟩,⟨-2190226643447986996991768774722,102090908882196451418732221911,143⟩,⟨7035328538135684886,-13286131184639746922,9030⟩,⟨0,0,26076⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell17Block0 : fourCells 1 7399 17 0 = fast22Blocks17 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell17Block1 : fourCells 1 7399 17 1 = fast22Blocks17 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell17Block2 : fourCells 1 7399 17 2 = fast22Blocks17 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell17Block3 : fourCells 1 7399 17 3 = fast22Blocks17 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell17Block4 : fourCells 1 7399 17 4 = fast22Blocks17 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell17Block5 : fourCells 1 7399 17 5 = fast22Blocks17 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell17Block6 : fourCells 1 7399 17 6 = fast22Blocks17 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell17Block7 : fourCells 1 7399 17 7 = fast22Blocks17 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell17Block8 : fourCells 1 7399 17 8 = fast22Blocks17 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell17Block9 : fourCells 1 7399 17 9 = fast22Blocks17 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell17Block10 : fourCells 1 7399 17 10 = fast22Blocks17 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell17Block11 : fourCells 1 7399 17 11 = fast22Blocks17 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell17 : weightedShellBall 1 7399 17 = fast22Shells 17 := by
  apply shell_from_blocks 1 7399 17 fast22Blocks17 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast22Shell17Block0
  · exact fast22Shell17Block1
  · exact fast22Shell17Block2
  · exact fast22Shell17Block3
  · exact fast22Shell17Block4
  · exact fast22Shell17Block5
  · exact fast22Shell17Block6
  · exact fast22Shell17Block7
  · exact fast22Shell17Block8
  · exact fast22Shell17Block9
  · exact fast22Shell17Block10
  · exact fast22Shell17Block11

private def fast22Blocks18 : Fin 12 → Ball := ![⟨8604709187031092087583510021762138749334,1176408993323710169923780241165732546039,107⟩,⟨-18540494483824862733297299451,964585691072840716579446894,157⟩,⟨12294812513375728,-23445220361438863,12830⟩,⟨0,0,23606⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell18Block0 : fourCells 1 7399 18 0 = fast22Blocks18 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell18Block1 : fourCells 1 7399 18 1 = fast22Blocks18 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell18Block2 : fourCells 1 7399 18 2 = fast22Blocks18 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell18Block3 : fourCells 1 7399 18 3 = fast22Blocks18 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell18Block4 : fourCells 1 7399 18 4 = fast22Blocks18 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell18Block5 : fourCells 1 7399 18 5 = fast22Blocks18 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell18Block6 : fourCells 1 7399 18 6 = fast22Blocks18 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell18Block7 : fourCells 1 7399 18 7 = fast22Blocks18 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell18Block8 : fourCells 1 7399 18 8 = fast22Blocks18 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell18Block9 : fourCells 1 7399 18 9 = fast22Blocks18 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell18Block10 : fourCells 1 7399 18 10 = fast22Blocks18 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell18Block11 : fourCells 1 7399 18 11 = fast22Blocks18 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell18 : weightedShellBall 1 7399 18 = fast22Shells 18 := by
  apply shell_from_blocks 1 7399 18 fast22Blocks18 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast22Shell18Block0
  · exact fast22Shell18Block1
  · exact fast22Shell18Block2
  · exact fast22Shell18Block3
  · exact fast22Shell18Block4
  · exact fast22Shell18Block5
  · exact fast22Shell18Block6
  · exact fast22Shell18Block7
  · exact fast22Shell18Block8
  · exact fast22Shell18Block9
  · exact fast22Shell18Block10
  · exact fast22Shell18Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell19 : weightedShellBall 1 7399 19 = fast22Shells 19 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast22Blocks20 : Fin 12 → Ball := ![⟨14421316541874030238802724916324294381,1766654195641836181492517968544950447,122⟩,⟨-1341266921959231707590915,82093840912310019516334,189⟩,⟨37984758074,-73645650774,26246⟩,⟨0,0,13808⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell20Block0 : fourCells 1 7399 20 0 = fast22Blocks20 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell20Block1 : fourCells 1 7399 20 1 = fast22Blocks20 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell20Block2 : fourCells 1 7399 20 2 = fast22Blocks20 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell20Block3 : fourCells 1 7399 20 3 = fast22Blocks20 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell20Block4 : fourCells 1 7399 20 4 = fast22Blocks20 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell20Block5 : fourCells 1 7399 20 5 = fast22Blocks20 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell20Block6 : fourCells 1 7399 20 6 = fast22Blocks20 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell20Block7 : fourCells 1 7399 20 7 = fast22Blocks20 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell20Block8 : fourCells 1 7399 20 8 = fast22Blocks20 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell20Block9 : fourCells 1 7399 20 9 = fast22Blocks20 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell20Block10 : fourCells 1 7399 20 10 = fast22Blocks20 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell20Block11 : fourCells 1 7399 20 11 = fast22Blocks20 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell20 : weightedShellBall 1 7399 20 = fast22Shells 20 := by
  apply shell_from_blocks 1 7399 20 fast22Blocks20 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast22Shell20Block0
  · exact fast22Shell20Block1
  · exact fast22Shell20Block2
  · exact fast22Shell20Block3
  · exact fast22Shell20Block4
  · exact fast22Shell20Block5
  · exact fast22Shell20Block6
  · exact fast22Shell20Block7
  · exact fast22Shell20Block8
  · exact fast22Shell20Block9
  · exact fast22Shell20Block10
  · exact fast22Shell20Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell21 : weightedShellBall 1 7399 21 = fast22Shells 21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell22 : weightedShellBall 1 7399 22 = fast22Shells 22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell23 : weightedShellBall 1 7399 23 = fast22Shells 23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell24 : weightedShellBall 1 7399 24 = fast22Shells 24 := by decide +kernel

private def fast22Blocks25 : Fin 12 → Ball := ![⟨1728236130684240478228716811361,168036553568720332759072843908,190⟩,⟨-62304196674289,4838364532050,338⟩,⟨0,0,114096⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell25Block0 : fourCells 1 7399 25 0 = fast22Blocks25 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell25Block1 : fourCells 1 7399 25 1 = fast22Blocks25 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell25Block2 : fourCells 1 7399 25 2 = fast22Blocks25 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell25Block3 : fourCells 1 7399 25 3 = fast22Blocks25 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell25Block4 : fourCells 1 7399 25 4 = fast22Blocks25 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell25Block5 : fourCells 1 7399 25 5 = fast22Blocks25 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell25Block6 : fourCells 1 7399 25 6 = fast22Blocks25 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell25Block7 : fourCells 1 7399 25 7 = fast22Blocks25 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell25Block8 : fourCells 1 7399 25 8 = fast22Blocks25 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell25Block9 : fourCells 1 7399 25 9 = fast22Blocks25 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell25Block10 : fourCells 1 7399 25 10 = fast22Blocks25 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell25Block11 : fourCells 1 7399 25 11 = fast22Blocks25 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell25 : weightedShellBall 1 7399 25 = fast22Shells 25 := by
  apply shell_from_blocks 1 7399 25 fast22Blocks25 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast22Shell25Block0
  · exact fast22Shell25Block1
  · exact fast22Shell25Block2
  · exact fast22Shell25Block3
  · exact fast22Shell25Block4
  · exact fast22Shell25Block5
  · exact fast22Shell25Block6
  · exact fast22Shell25Block7
  · exact fast22Shell25Block8
  · exact fast22Shell25Block9
  · exact fast22Shell25Block10
  · exact fast22Shell25Block11

private def fast22Blocks26 : Fin 12 → Ball := ![⟨71737359015925117890549794099,6698622202313605164209747659,213⟩,⟨-537524023237,43098482255,386⟩,⟨0,0,89370⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell26Block0 : fourCells 1 7399 26 0 = fast22Blocks26 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell26Block1 : fourCells 1 7399 26 1 = fast22Blocks26 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell26Block2 : fourCells 1 7399 26 2 = fast22Blocks26 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell26Block3 : fourCells 1 7399 26 3 = fast22Blocks26 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell26Block4 : fourCells 1 7399 26 4 = fast22Blocks26 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell26Block5 : fourCells 1 7399 26 5 = fast22Blocks26 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell26Block6 : fourCells 1 7399 26 6 = fast22Blocks26 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell26Block7 : fourCells 1 7399 26 7 = fast22Blocks26 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell26Block8 : fourCells 1 7399 26 8 = fast22Blocks26 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell26Block9 : fourCells 1 7399 26 9 = fast22Blocks26 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell26Block10 : fourCells 1 7399 26 10 = fast22Blocks26 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell26Block11 : fourCells 1 7399 26 11 = fast22Blocks26 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell26 : weightedShellBall 1 7399 26 = fast22Shells 26 := by
  apply shell_from_blocks 1 7399 26 fast22Blocks26 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast22Shell26Block0
  · exact fast22Shell26Block1
  · exact fast22Shell26Block2
  · exact fast22Shell26Block3
  · exact fast22Shell26Block4
  · exact fast22Shell26Block5
  · exact fast22Shell26Block6
  · exact fast22Shell26Block7
  · exact fast22Shell26Block8
  · exact fast22Shell26Block9
  · exact fast22Shell26Block10
  · exact fast22Shell26Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell27 : weightedShellBall 1 7399 27 = fast22Shells 27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell28 : weightedShellBall 1 7399 28 = fast22Shells 28 := by decide +kernel

private def fast22Blocks29 : Fin 12 → Ball := ![⟨5175785592229235183019114,431945811334289411420991,308⟩,⟨-348258,30192,595⟩,⟨0,0,136016⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell29Block0 : fourCells 1 7399 29 0 = fast22Blocks29 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell29Block1 : fourCells 1 7399 29 1 = fast22Blocks29 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell29Block2 : fourCells 1 7399 29 2 = fast22Blocks29 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell29Block3 : fourCells 1 7399 29 3 = fast22Blocks29 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell29Block4 : fourCells 1 7399 29 4 = fast22Blocks29 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell29Block5 : fourCells 1 7399 29 5 = fast22Blocks29 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell29Block6 : fourCells 1 7399 29 6 = fast22Blocks29 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell29Block7 : fourCells 1 7399 29 7 = fast22Blocks29 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell29Block8 : fourCells 1 7399 29 8 = fast22Blocks29 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell29Block9 : fourCells 1 7399 29 9 = fast22Blocks29 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell29Block10 : fourCells 1 7399 29 10 = fast22Blocks29 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell29Block11 : fourCells 1 7399 29 11 = fast22Blocks29 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell29 : weightedShellBall 1 7399 29 = fast22Shells 29 := by
  apply shell_from_blocks 1 7399 29 fast22Blocks29 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast22Shell29Block0
  · exact fast22Shell29Block1
  · exact fast22Shell29Block2
  · exact fast22Shell29Block3
  · exact fast22Shell29Block4
  · exact fast22Shell29Block5
  · exact fast22Shell29Block6
  · exact fast22Shell29Block7
  · exact fast22Shell29Block8
  · exact fast22Shell29Block9
  · exact fast22Shell29Block10
  · exact fast22Shell29Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell30 : weightedShellBall 1 7399 30 = fast22Shells 30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell31 : weightedShellBall 1 7399 31 = fast22Shells 31 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast22Blocks32 : Fin 12 → Ball := ![⟨377613813058673729076,28486737544334470543,473⟩,⟨0,0,946⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell32Block0 : fourCells 1 7399 32 0 = fast22Blocks32 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell32Block1 : fourCells 1 7399 32 1 = fast22Blocks32 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell32Block2 : fourCells 1 7399 32 2 = fast22Blocks32 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell32Block3 : fourCells 1 7399 32 3 = fast22Blocks32 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell32Block4 : fourCells 1 7399 32 4 = fast22Blocks32 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell32Block5 : fourCells 1 7399 32 5 = fast22Blocks32 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell32Block6 : fourCells 1 7399 32 6 = fast22Blocks32 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell32Block7 : fourCells 1 7399 32 7 = fast22Blocks32 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell32Block8 : fourCells 1 7399 32 8 = fast22Blocks32 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell32Block9 : fourCells 1 7399 32 9 = fast22Blocks32 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell32Block10 : fourCells 1 7399 32 10 = fast22Blocks32 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell32Block11 : fourCells 1 7399 32 11 = fast22Blocks32 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell32 : weightedShellBall 1 7399 32 = fast22Shells 32 := by
  apply shell_from_blocks 1 7399 32 fast22Blocks32 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast22Shell32Block0
  · exact fast22Shell32Block1
  · exact fast22Shell32Block2
  · exact fast22Shell32Block3
  · exact fast22Shell32Block4
  · exact fast22Shell32Block5
  · exact fast22Shell32Block6
  · exact fast22Shell32Block7
  · exact fast22Shell32Block8
  · exact fast22Shell32Block9
  · exact fast22Shell32Block10
  · exact fast22Shell32Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell33 : weightedShellBall 1 7399 33 = fast22Shells 33 := by decide +kernel

private def fast22Blocks34 : Fin 12 → Ball := ![⟨662745700716146600,46987681652894260,642⟩,⟨0,0,1307⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell34Block0 : fourCells 1 7399 34 0 = fast22Blocks34 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell34Block1 : fourCells 1 7399 34 1 = fast22Blocks34 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell34Block2 : fourCells 1 7399 34 2 = fast22Blocks34 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell34Block3 : fourCells 1 7399 34 3 = fast22Blocks34 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell34Block4 : fourCells 1 7399 34 4 = fast22Blocks34 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell34Block5 : fourCells 1 7399 34 5 = fast22Blocks34 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell34Block6 : fourCells 1 7399 34 6 = fast22Blocks34 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell34Block7 : fourCells 1 7399 34 7 = fast22Blocks34 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell34Block8 : fourCells 1 7399 34 8 = fast22Blocks34 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell34Block9 : fourCells 1 7399 34 9 = fast22Blocks34 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell34Block10 : fourCells 1 7399 34 10 = fast22Blocks34 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell34Block11 : fourCells 1 7399 34 11 = fast22Blocks34 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell34 : weightedShellBall 1 7399 34 = fast22Shells 34 := by
  apply shell_from_blocks 1 7399 34 fast22Blocks34 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast22Shell34Block0
  · exact fast22Shell34Block1
  · exact fast22Shell34Block2
  · exact fast22Shell34Block3
  · exact fast22Shell34Block4
  · exact fast22Shell34Block5
  · exact fast22Shell34Block6
  · exact fast22Shell34Block7
  · exact fast22Shell34Block8
  · exact fast22Shell34Block9
  · exact fast22Shell34Block10
  · exact fast22Shell34Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell35 : weightedShellBall 1 7399 35 = fast22Shells 35 := by decide +kernel

private def fast22Blocks36 : Fin 12 → Ball := ![⟨1167362572834660,78065724893626,885⟩,⟨0,0,1267⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell36Block0 : fourCells 1 7399 36 0 = fast22Blocks36 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell36Block1 : fourCells 1 7399 36 1 = fast22Blocks36 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell36Block2 : fourCells 1 7399 36 2 = fast22Blocks36 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell36Block3 : fourCells 1 7399 36 3 = fast22Blocks36 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell36Block4 : fourCells 1 7399 36 4 = fast22Blocks36 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell36Block5 : fourCells 1 7399 36 5 = fast22Blocks36 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell36Block6 : fourCells 1 7399 36 6 = fast22Blocks36 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell36Block7 : fourCells 1 7399 36 7 = fast22Blocks36 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell36Block8 : fourCells 1 7399 36 8 = fast22Blocks36 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell36Block9 : fourCells 1 7399 36 9 = fast22Blocks36 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell36Block10 : fourCells 1 7399 36 10 = fast22Blocks36 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell36Block11 : fourCells 1 7399 36 11 = fast22Blocks36 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell36 : weightedShellBall 1 7399 36 = fast22Shells 36 := by
  apply shell_from_blocks 1 7399 36 fast22Blocks36 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast22Shell36Block0
  · exact fast22Shell36Block1
  · exact fast22Shell36Block2
  · exact fast22Shell36Block3
  · exact fast22Shell36Block4
  · exact fast22Shell36Block5
  · exact fast22Shell36Block6
  · exact fast22Shell36Block7
  · exact fast22Shell36Block8
  · exact fast22Shell36Block9
  · exact fast22Shell36Block10
  · exact fast22Shell36Block11

private def fast22Blocks37 : Fin 12 → Ball := ![⟨49053064039366,3189809661255,1041⟩,⟨0,0,907⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell37Block0 : fourCells 1 7399 37 0 = fast22Blocks37 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell37Block1 : fourCells 1 7399 37 1 = fast22Blocks37 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell37Block2 : fourCells 1 7399 37 2 = fast22Blocks37 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell37Block3 : fourCells 1 7399 37 3 = fast22Blocks37 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell37Block4 : fourCells 1 7399 37 4 = fast22Blocks37 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell37Block5 : fourCells 1 7399 37 5 = fast22Blocks37 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell37Block6 : fourCells 1 7399 37 6 = fast22Blocks37 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell37Block7 : fourCells 1 7399 37 7 = fast22Blocks37 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell37Block8 : fourCells 1 7399 37 8 = fast22Blocks37 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell37Block9 : fourCells 1 7399 37 9 = fast22Blocks37 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell37Block10 : fourCells 1 7399 37 10 = fast22Blocks37 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell37Block11 : fourCells 1 7399 37 11 = fast22Blocks37 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell37 : weightedShellBall 1 7399 37 = fast22Shells 37 := by
  apply shell_from_blocks 1 7399 37 fast22Blocks37 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast22Shell37Block0
  · exact fast22Shell37Block1
  · exact fast22Shell37Block2
  · exact fast22Shell37Block3
  · exact fast22Shell37Block4
  · exact fast22Shell37Block5
  · exact fast22Shell37Block6
  · exact fast22Shell37Block7
  · exact fast22Shell37Block8
  · exact fast22Shell37Block9
  · exact fast22Shell37Block10
  · exact fast22Shell37Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell38 : weightedShellBall 1 7399 38 = fast22Shells 38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell39 : weightedShellBall 1 7399 39 = fast22Shells 39 := by decide +kernel

private def fast22Blocks40 : Fin 12 → Ball := ![⟨3655541604,219532458,1730⟩,⟨0,0,624⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell40Block0 : fourCells 1 7399 40 0 = fast22Blocks40 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell40Block1 : fourCells 1 7399 40 1 = fast22Blocks40 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell40Block2 : fourCells 1 7399 40 2 = fast22Blocks40 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell40Block3 : fourCells 1 7399 40 3 = fast22Blocks40 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell40Block4 : fourCells 1 7399 40 4 = fast22Blocks40 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell40Block5 : fourCells 1 7399 40 5 = fast22Blocks40 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell40Block6 : fourCells 1 7399 40 6 = fast22Blocks40 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell40Block7 : fourCells 1 7399 40 7 = fast22Blocks40 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell40Block8 : fourCells 1 7399 40 8 = fast22Blocks40 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell40Block9 : fourCells 1 7399 40 9 = fast22Blocks40 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell40Block10 : fourCells 1 7399 40 10 = fast22Blocks40 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell40Block11 : fourCells 1 7399 40 11 = fast22Blocks40 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell40 : weightedShellBall 1 7399 40 = fast22Shells 40 := by
  apply shell_from_blocks 1 7399 40 fast22Blocks40 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast22Shell40Block0
  · exact fast22Shell40Block1
  · exact fast22Shell40Block2
  · exact fast22Shell40Block3
  · exact fast22Shell40Block4
  · exact fast22Shell40Block5
  · exact fast22Shell40Block6
  · exact fast22Shell40Block7
  · exact fast22Shell40Block8
  · exact fast22Shell40Block9
  · exact fast22Shell40Block10
  · exact fast22Shell40Block11

private def fast22Blocks41 : Fin 12 → Ball := ![⟨154038284,9020740,2055⟩,⟨0,0,1143⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell41Block0 : fourCells 1 7399 41 0 = fast22Blocks41 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell41Block1 : fourCells 1 7399 41 1 = fast22Blocks41 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell41Block2 : fourCells 1 7399 41 2 = fast22Blocks41 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell41Block3 : fourCells 1 7399 41 3 = fast22Blocks41 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell41Block4 : fourCells 1 7399 41 4 = fast22Blocks41 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell41Block5 : fourCells 1 7399 41 5 = fast22Blocks41 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell41Block6 : fourCells 1 7399 41 6 = fast22Blocks41 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell41Block7 : fourCells 1 7399 41 7 = fast22Blocks41 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell41Block8 : fourCells 1 7399 41 8 = fast22Blocks41 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell41Block9 : fourCells 1 7399 41 9 = fast22Blocks41 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell41Block10 : fourCells 1 7399 41 10 = fast22Blocks41 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell41Block11 : fourCells 1 7399 41 11 = fast22Blocks41 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell41 : weightedShellBall 1 7399 41 = fast22Shells 41 := by
  apply shell_from_blocks 1 7399 41 fast22Blocks41 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast22Shell41Block0
  · exact fast22Shell41Block1
  · exact fast22Shell41Block2
  · exact fast22Shell41Block3
  · exact fast22Shell41Block4
  · exact fast22Shell41Block5
  · exact fast22Shell41Block6
  · exact fast22Shell41Block7
  · exact fast22Shell41Block8
  · exact fast22Shell41Block9
  · exact fast22Shell41Block10
  · exact fast22Shell41Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell42 : weightedShellBall 1 7399 42 = fast22Shells 42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell43 : weightedShellBall 1 7399 43 = fast22Shells 43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell44 : weightedShellBall 1 7399 44 = fast22Shells 44 := by decide +kernel

private def fast22Blocks45 : Fin 12 → Ball := ![⟨437,-7,4188⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell45Block0 : fourCells 1 7399 45 0 = fast22Blocks45 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell45Block1 : fourCells 1 7399 45 1 = fast22Blocks45 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell45Block2 : fourCells 1 7399 45 2 = fast22Blocks45 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell45Block3 : fourCells 1 7399 45 3 = fast22Blocks45 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell45Block4 : fourCells 1 7399 45 4 = fast22Blocks45 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell45Block5 : fourCells 1 7399 45 5 = fast22Blocks45 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell45Block6 : fourCells 1 7399 45 6 = fast22Blocks45 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell45Block7 : fourCells 1 7399 45 7 = fast22Blocks45 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell45Block8 : fourCells 1 7399 45 8 = fast22Blocks45 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell45Block9 : fourCells 1 7399 45 9 = fast22Blocks45 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell45Block10 : fourCells 1 7399 45 10 = fast22Blocks45 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell45Block11 : fourCells 1 7399 45 11 = fast22Blocks45 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell45 : weightedShellBall 1 7399 45 = fast22Shells 45 := by
  apply shell_from_blocks 1 7399 45 fast22Blocks45 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast22Shell45Block0
  · exact fast22Shell45Block1
  · exact fast22Shell45Block2
  · exact fast22Shell45Block3
  · exact fast22Shell45Block4
  · exact fast22Shell45Block5
  · exact fast22Shell45Block6
  · exact fast22Shell45Block7
  · exact fast22Shell45Block8
  · exact fast22Shell45Block9
  · exact fast22Shell45Block10
  · exact fast22Shell45Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell46 : weightedShellBall 1 7399 46 = fast22Shells 46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell47 : weightedShellBall 1 7399 47 = fast22Shells 47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell48 : weightedShellBall 1 7399 48 = fast22Shells 48 := by decide +kernel

private def fast22Blocks49 : Fin 12 → Ball := ![⟨0,0,6223⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell49Block0 : fourCells 1 7399 49 0 = fast22Blocks49 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell49Block1 : fourCells 1 7399 49 1 = fast22Blocks49 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell49Block2 : fourCells 1 7399 49 2 = fast22Blocks49 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell49Block3 : fourCells 1 7399 49 3 = fast22Blocks49 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell49Block4 : fourCells 1 7399 49 4 = fast22Blocks49 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell49Block5 : fourCells 1 7399 49 5 = fast22Blocks49 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell49Block6 : fourCells 1 7399 49 6 = fast22Blocks49 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell49Block7 : fourCells 1 7399 49 7 = fast22Blocks49 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell49Block8 : fourCells 1 7399 49 8 = fast22Blocks49 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell49Block9 : fourCells 1 7399 49 9 = fast22Blocks49 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell49Block10 : fourCells 1 7399 49 10 = fast22Blocks49 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell49Block11 : fourCells 1 7399 49 11 = fast22Blocks49 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell49 : weightedShellBall 1 7399 49 = fast22Shells 49 := by
  apply shell_from_blocks 1 7399 49 fast22Blocks49 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast22Shell49Block0
  · exact fast22Shell49Block1
  · exact fast22Shell49Block2
  · exact fast22Shell49Block3
  · exact fast22Shell49Block4
  · exact fast22Shell49Block5
  · exact fast22Shell49Block6
  · exact fast22Shell49Block7
  · exact fast22Shell49Block8
  · exact fast22Shell49Block9
  · exact fast22Shell49Block10
  · exact fast22Shell49Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast22Blocks50 : Fin 12 → Ball := ![⟨0,0,6900⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell50Block0 : fourCells 1 7399 50 0 = fast22Blocks50 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell50Block1 : fourCells 1 7399 50 1 = fast22Blocks50 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell50Block2 : fourCells 1 7399 50 2 = fast22Blocks50 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell50Block3 : fourCells 1 7399 50 3 = fast22Blocks50 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell50Block4 : fourCells 1 7399 50 4 = fast22Blocks50 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell50Block5 : fourCells 1 7399 50 5 = fast22Blocks50 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell50Block6 : fourCells 1 7399 50 6 = fast22Blocks50 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell50Block7 : fourCells 1 7399 50 7 = fast22Blocks50 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell50Block8 : fourCells 1 7399 50 8 = fast22Blocks50 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell50Block9 : fourCells 1 7399 50 9 = fast22Blocks50 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell50Block10 : fourCells 1 7399 50 10 = fast22Blocks50 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell50Block11 : fourCells 1 7399 50 11 = fast22Blocks50 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell50 : weightedShellBall 1 7399 50 = fast22Shells 50 := by
  apply shell_from_blocks 1 7399 50 fast22Blocks50 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast22Shell50Block0
  · exact fast22Shell50Block1
  · exact fast22Shell50Block2
  · exact fast22Shell50Block3
  · exact fast22Shell50Block4
  · exact fast22Shell50Block5
  · exact fast22Shell50Block6
  · exact fast22Shell50Block7
  · exact fast22Shell50Block8
  · exact fast22Shell50Block9
  · exact fast22Shell50Block10
  · exact fast22Shell50Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell51 : weightedShellBall 1 7399 51 = fast22Shells 51 := by decide +kernel

private def fast22Blocks52 : Fin 12 → Ball := ![⟨0,0,5827⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell52Block0 : fourCells 1 7399 52 0 = fast22Blocks52 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell52Block1 : fourCells 1 7399 52 1 = fast22Blocks52 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell52Block2 : fourCells 1 7399 52 2 = fast22Blocks52 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell52Block3 : fourCells 1 7399 52 3 = fast22Blocks52 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell52Block4 : fourCells 1 7399 52 4 = fast22Blocks52 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell52Block5 : fourCells 1 7399 52 5 = fast22Blocks52 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell52Block6 : fourCells 1 7399 52 6 = fast22Blocks52 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell52Block7 : fourCells 1 7399 52 7 = fast22Blocks52 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell52Block8 : fourCells 1 7399 52 8 = fast22Blocks52 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell52Block9 : fourCells 1 7399 52 9 = fast22Blocks52 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell52Block10 : fourCells 1 7399 52 10 = fast22Blocks52 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell52Block11 : fourCells 1 7399 52 11 = fast22Blocks52 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell52 : weightedShellBall 1 7399 52 = fast22Shells 52 := by
  apply shell_from_blocks 1 7399 52 fast22Blocks52 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast22Shell52Block0
  · exact fast22Shell52Block1
  · exact fast22Shell52Block2
  · exact fast22Shell52Block3
  · exact fast22Shell52Block4
  · exact fast22Shell52Block5
  · exact fast22Shell52Block6
  · exact fast22Shell52Block7
  · exact fast22Shell52Block8
  · exact fast22Shell52Block9
  · exact fast22Shell52Block10
  · exact fast22Shell52Block11

private def fast22Blocks53 : Fin 12 → Ball := ![⟨0,0,7014⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell53Block0 : fourCells 1 7399 53 0 = fast22Blocks53 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell53Block1 : fourCells 1 7399 53 1 = fast22Blocks53 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell53Block2 : fourCells 1 7399 53 2 = fast22Blocks53 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell53Block3 : fourCells 1 7399 53 3 = fast22Blocks53 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell53Block4 : fourCells 1 7399 53 4 = fast22Blocks53 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell53Block5 : fourCells 1 7399 53 5 = fast22Blocks53 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell53Block6 : fourCells 1 7399 53 6 = fast22Blocks53 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell53Block7 : fourCells 1 7399 53 7 = fast22Blocks53 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell53Block8 : fourCells 1 7399 53 8 = fast22Blocks53 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell53Block9 : fourCells 1 7399 53 9 = fast22Blocks53 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell53Block10 : fourCells 1 7399 53 10 = fast22Blocks53 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell53Block11 : fourCells 1 7399 53 11 = fast22Blocks53 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell53 : weightedShellBall 1 7399 53 = fast22Shells 53 := by
  apply shell_from_blocks 1 7399 53 fast22Blocks53 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast22Shell53Block0
  · exact fast22Shell53Block1
  · exact fast22Shell53Block2
  · exact fast22Shell53Block3
  · exact fast22Shell53Block4
  · exact fast22Shell53Block5
  · exact fast22Shell53Block6
  · exact fast22Shell53Block7
  · exact fast22Shell53Block8
  · exact fast22Shell53Block9
  · exact fast22Shell53Block10
  · exact fast22Shell53Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell54 : weightedShellBall 1 7399 54 = fast22Shells 54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell55 : weightedShellBall 1 7399 55 = fast22Shells 55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell56 : weightedShellBall 1 7399 56 = fast22Shells 56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell57 : weightedShellBall 1 7399 57 = fast22Shells 57 := by decide +kernel

private def fast22Blocks58 : Fin 12 → Ball := ![⟨0,0,8334⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell58Block0 : fourCells 1 7399 58 0 = fast22Blocks58 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell58Block1 : fourCells 1 7399 58 1 = fast22Blocks58 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell58Block2 : fourCells 1 7399 58 2 = fast22Blocks58 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell58Block3 : fourCells 1 7399 58 3 = fast22Blocks58 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell58Block4 : fourCells 1 7399 58 4 = fast22Blocks58 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell58Block5 : fourCells 1 7399 58 5 = fast22Blocks58 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell58Block6 : fourCells 1 7399 58 6 = fast22Blocks58 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell58Block7 : fourCells 1 7399 58 7 = fast22Blocks58 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell58Block8 : fourCells 1 7399 58 8 = fast22Blocks58 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell58Block9 : fourCells 1 7399 58 9 = fast22Blocks58 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell58Block10 : fourCells 1 7399 58 10 = fast22Blocks58 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell58Block11 : fourCells 1 7399 58 11 = fast22Blocks58 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell58 : weightedShellBall 1 7399 58 = fast22Shells 58 := by
  apply shell_from_blocks 1 7399 58 fast22Blocks58 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast22Shell58Block0
  · exact fast22Shell58Block1
  · exact fast22Shell58Block2
  · exact fast22Shell58Block3
  · exact fast22Shell58Block4
  · exact fast22Shell58Block5
  · exact fast22Shell58Block6
  · exact fast22Shell58Block7
  · exact fast22Shell58Block8
  · exact fast22Shell58Block9
  · exact fast22Shell58Block10
  · exact fast22Shell58Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell59 : weightedShellBall 1 7399 59 = fast22Shells 59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shell60 : weightedShellBall 1 7399 60 = fast22Shells 60 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast22Shells_correct : ∀ n : Fin 61, weightedShellBall 1 7399 n.val = fast22Shells n := by
  intro n
  fin_cases n
  · exact fast22Shell0
  · exact fast22Shell1
  · exact fast22Shell2
  · exact fast22Shell3
  · exact fast22Shell4
  · exact fast22Shell5
  · exact fast22Shell6
  · exact fast22Shell7
  · exact fast22Shell8
  · exact fast22Shell9
  · exact fast22Shell10
  · exact fast22Shell11
  · exact fast22Shell12
  · exact fast22Shell13
  · exact fast22Shell14
  · exact fast22Shell15
  · exact fast22Shell16
  · exact fast22Shell17
  · exact fast22Shell18
  · exact fast22Shell19
  · exact fast22Shell20
  · exact fast22Shell21
  · exact fast22Shell22
  · exact fast22Shell23
  · exact fast22Shell24
  · exact fast22Shell25
  · exact fast22Shell26
  · exact fast22Shell27
  · exact fast22Shell28
  · exact fast22Shell29
  · exact fast22Shell30
  · exact fast22Shell31
  · exact fast22Shell32
  · exact fast22Shell33
  · exact fast22Shell34
  · exact fast22Shell35
  · exact fast22Shell36
  · exact fast22Shell37
  · exact fast22Shell38
  · exact fast22Shell39
  · exact fast22Shell40
  · exact fast22Shell41
  · exact fast22Shell42
  · exact fast22Shell43
  · exact fast22Shell44
  · exact fast22Shell45
  · exact fast22Shell46
  · exact fast22Shell47
  · exact fast22Shell48
  · exact fast22Shell49
  · exact fast22Shell50
  · exact fast22Shell51
  · exact fast22Shell52
  · exact fast22Shell53
  · exact fast22Shell54
  · exact fast22Shell55
  · exact fast22Shell56
  · exact fast22Shell57
  · exact fast22Shell58
  · exact fast22Shell59
  · exact fast22Shell60

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private def endpointCert22 : endpointGuard 1 1 false := by
  have h := endpointSum_eq_table 1 7399 fast22Shells fast22Shells_correct
  unfold endpointGuard
  rw [show endpointMilli 1 1 false = 7399 by decide, h]
  decide +kernel

end A263979EndpointRuntime
namespace A263979EndpointRuntime

def fast23Shells : Fin 61 → Ball := ![⟨0,0,0⟩,⟨-10204159065024703810143380382114830585484383407594564418040747760,36997377172680608856277145481147549255316981579534729794239200800,25801615568⟩,⟨9846144992396552301145252813797585088481526106715167124063355456,28280219801822619285338210113501021829871856641805184049617808384,17943991168⟩,⟨0,0,0⟩,⟨427521691794318946306295169391077074749797469206825826658586624,320324778189147866519749614560931997481639983669973183079945216,12541949952⟩,⟨-66562443951627332453869627184342895637859416365829856970967688,-37464725439385040933087135510925711729741012032561714490240680,82054106584⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨13993708340588111825809887184658538576714159439436738707456,4563465817972365954078781621774461548898029521032329691136,9161031680⟩,⟨865038870247942074890570123603003887658882281726828730340,247689080912637958175949341303962841871595015678597748256,21710112804⟩,⟨-86638514951692554147018282552470019613345510653426115072,-22114442938364112753830307019477788660926885435789862272,62018169472⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-152253877556306529825947168925257336399611915238464,-29326026834026320427517638816937193285597624767048,3943264824⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1362924128614980297919311610931813272761647497216,210821654515637180524348690480001778413703528448,6579552256⟩,⟨-53510148466036147969672774283201156960332729184,-7767350280017348253399375258070638236845781888,8964903568⟩,⟨3613134190161186757126949787044512240458530304,494043281863847570599299651280965490522237824,15422654016⟩,⟨0,0,0⟩,⟨-15564808013923945094025239479064469518845952,-1906993246545136789336050611992550143393792,43566862336⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨4979319276468687178821697570690179012,484205122825365352142873351659306572,330256304664⟩,⟨-2194584221358897037216714896001664,-204951485222398494940311322032896,2752454016⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-29146616647050500028438572212208,-2432763261730870519994542386720,771084135304⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1583824727886285032153677824,119498008284218710164504576,5951717376⟩,⟨0,0,0⟩,⟨-2687371895505553365979264,-190556414686227378239232,7903023488⟩,⟨0,0,0⟩,⟨7842874065158235783168,524552033263939891200,14458134528⟩,⟨181677039632226569104,11815643372811533320,7214784224⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-63126522058735616,-3791556797595648,40650604544⟩,⟨2204545785468632,129119233369784,45768778224⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-12087933912,193628232,115845005088⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,143497426492⟩,⟨0,0,318080505600⟩,⟨0,0,0⟩,⟨0,0,2852153344⟩,⟨0,0,269916619728⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,750907001088⟩,⟨0,0,0⟩,⟨0,0,0⟩]

end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell0 : weightedShellBall 1 7400 0 = fast23Shells 0 := by decide +kernel

private def fast23Blocks1 : Fin 12 → Ball := ![⟨-97302438195750653965272811934972432281013496108592945965052306,23847873602324245560349891248287021947679096252923546930984975028,1544⟩,⟨-13005523518022330574821485972866898327128426756669169550627874942,-15464256522348991726527164847479358804042915979282198772583543049,1569⟩,⟨12528059254265451050328754378554862190451894395893787885407108543,-67847525001142555885359858803114129196399649805797241848454238,1411⟩,⟨-1951210327081218114428805168615593128473495501648108370601947119,1199502452663855303460968499114590495010255415634335845107308994,665⟩,⟨-25966121984775937644127477008681164012602495915449818981624919,-267782528593802428673508697319684294702966665516034665836855749,3088⟩,⟨913792547335622754754425227286309941708066101771300784980669,1854763525243187685521105107478027587635593925702802323427749,8653⟩,⟨-10407926831482375279518309083614936556088515653244871383538,50637667462416244742379801672367684620796049449382455280,86014⟩,⟨141944479181172888796524617716218893811863310440101284,-36923924923807959769521695172399281930640074621346329,253300⟩,⟨-341565555843235631944994885465494069444525486694,1336166502206792116281616953962168332984047623164,5434546⟩,⟨3863479845478341192550195721278531562,-68022442188565568194905053446844494786,15597090⟩,⟨1867721404094784053152460520,1247869320875438638448704136,1595920796⟩,⟨0,0,4833095216⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell1Block0 : fourCells 1 7400 1 0 = fast23Blocks1 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell1Block1 : fourCells 1 7400 1 1 = fast23Blocks1 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell1Block2 : fourCells 1 7400 1 2 = fast23Blocks1 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell1Block3 : fourCells 1 7400 1 3 = fast23Blocks1 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell1Block4 : fourCells 1 7400 1 4 = fast23Blocks1 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell1Block5 : fourCells 1 7400 1 5 = fast23Blocks1 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell1Block6 : fourCells 1 7400 1 6 = fast23Blocks1 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell1Block7 : fourCells 1 7400 1 7 = fast23Blocks1 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell1Block8 : fourCells 1 7400 1 8 = fast23Blocks1 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell1Block9 : fourCells 1 7400 1 9 = fast23Blocks1 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell1Block10 : fourCells 1 7400 1 10 = fast23Blocks1 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell1Block11 : fourCells 1 7400 1 11 = fast23Blocks1 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell1 : weightedShellBall 1 7400 1 = fast23Shells 1 := by
  apply shell_from_blocks 1 7400 1 fast23Blocks1 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast23Shell1Block0
  · exact fast23Shell1Block1
  · exact fast23Shell1Block2
  · exact fast23Shell1Block3
  · exact fast23Shell1Block4
  · exact fast23Shell1Block5
  · exact fast23Shell1Block6
  · exact fast23Shell1Block7
  · exact fast23Shell1Block8
  · exact fast23Shell1Block9
  · exact fast23Shell1Block10
  · exact fast23Shell1Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast23Blocks2 : Fin 12 → Ball := ![⟨226937041836814275187211947594750794119948090936395902107562575,505030662038519174594543822102176834434381109035548439127494145,105⟩,⟨-83388357802178541723035612774541642826316266686937651741475385,-57380571410110306475313705323021260397498589749112441792106365,87⟩,⟨10356115943251359177243159064405721299857998674977264591885538,-5841353744468722072191042295193507751651738834173334701796686,242⟩,⟨-58596174860029683598051421849311027750522458020552198495433,70117180930032419551540217681378160278187903702090788069962,495⟩,⟨-188300863089477269785955802935940417350106099830983474326,-419666466808792223278360425203223213434354103780982564893,4040⟩,⟨4032216330306000964852598269431231123988093054192494,5075046550007339634873029884477088822845341681580103,11859⟩,⟨-60105463085074077315549059786029836508715684002,10109034858108536288178243660819782301789052913,237535⟩,⟨2817849358678831713698952481163569154,-1061174093291072248116414740913720941,682133⟩,⟨-17001263735994710964590686,97803724500132125779270018,74834730⟩,⟨0,0,204603636⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell2Block0 : fourCells 1 7400 2 0 = fast23Blocks2 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell2Block1 : fourCells 1 7400 2 1 = fast23Blocks2 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell2Block2 : fourCells 1 7400 2 2 = fast23Blocks2 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell2Block3 : fourCells 1 7400 2 3 = fast23Blocks2 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell2Block4 : fourCells 1 7400 2 4 = fast23Blocks2 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell2Block5 : fourCells 1 7400 2 5 = fast23Blocks2 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell2Block6 : fourCells 1 7400 2 6 = fast23Blocks2 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell2Block7 : fourCells 1 7400 2 7 = fast23Blocks2 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell2Block8 : fourCells 1 7400 2 8 = fast23Blocks2 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell2Block9 : fourCells 1 7400 2 9 = fast23Blocks2 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell2Block10 : fourCells 1 7400 2 10 = fast23Blocks2 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell2Block11 : fourCells 1 7400 2 11 = fast23Blocks2 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell2 : weightedShellBall 1 7400 2 = fast23Shells 2 := by
  apply shell_from_blocks 1 7400 2 fast23Blocks2 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast23Shell2Block0
  · exact fast23Shell2Block1
  · exact fast23Shell2Block2
  · exact fast23Shell2Block3
  · exact fast23Shell2Block4
  · exact fast23Shell2Block5
  · exact fast23Shell2Block6
  · exact fast23Shell2Block7
  · exact fast23Shell2Block8
  · exact fast23Shell2Block9
  · exact fast23Shell2Block10
  · exact fast23Shell2Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell3 : weightedShellBall 1 7400 3 = fast23Shells 3 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast23Blocks4 : Fin 12 → Ball := ![⟨421370025982394071328187371365715541720686401287262153324990,313945311514169403636216983356381231655657285482421079689103,73⟩,⟨-3881962227064097972279237623914481481101014500100010541151,-1113026415866770760994841775579762650941662836795956714724,82⟩,⟨13588520479675142712967995659634655566439091832878324975,-15119151718310629504333550123352943560745312394291585019,283⟩,⟨-132918568386630008469807022739122632880449641708852,253757639040990711785922024420824902656013195981616,638⟩,⟨-1484109749810216749134667262483522270231471877,-2247888515631722872567702341746540596031142977,10796⟩,⟨93307569172577966663099236520082808,94875932579947785248569081556138854,31580⟩,⟨-4256384281553220821664617,1063240764534978634234656,3262147⟩,⟨0,0,8942399⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell4Block0 : fourCells 1 7400 4 0 = fast23Blocks4 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell4Block1 : fourCells 1 7400 4 1 = fast23Blocks4 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell4Block2 : fourCells 1 7400 4 2 = fast23Blocks4 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell4Block3 : fourCells 1 7400 4 3 = fast23Blocks4 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell4Block4 : fourCells 1 7400 4 4 = fast23Blocks4 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell4Block5 : fourCells 1 7400 4 5 = fast23Blocks4 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell4Block6 : fourCells 1 7400 4 6 = fast23Blocks4 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell4Block7 : fourCells 1 7400 4 7 = fast23Blocks4 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell4Block8 : fourCells 1 7400 4 8 = fast23Blocks4 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell4Block9 : fourCells 1 7400 4 9 = fast23Blocks4 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell4Block10 : fourCells 1 7400 4 10 = fast23Blocks4 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell4Block11 : fourCells 1 7400 4 11 = fast23Blocks4 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell4 : weightedShellBall 1 7400 4 = fast23Shells 4 := by
  apply shell_from_blocks 1 7400 4 fast23Blocks4 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast23Shell4Block0
  · exact fast23Shell4Block1
  · exact fast23Shell4Block2
  · exact fast23Shell4Block3
  · exact fast23Shell4Block4
  · exact fast23Shell4Block5
  · exact fast23Shell4Block6
  · exact fast23Shell4Block7
  · exact fast23Shell4Block8
  · exact fast23Shell4Block9
  · exact fast23Shell4Block10
  · exact fast23Shell4Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast23Blocks5 : Fin 12 → Ball := ![⟨15816185251549593304006057828233970121036332973976588981647,8891904170244170485951949844365879417710028903064269044542,72⟩,⟨-28147836503485327423746497446472089327673457287475675246,-5560525478683952500562589410909842390909266504453546258,83⟩,⟨18550717682400571364178576386399357896878510427313100,-23569026558981738763419266989003297606493653428875916,324⟩,⟨-7781726307712933329612262114320264037194085766,16537571319060612657886609862049858951397147686,763⟩,⟨-4292445691702958254530806989289069601662,-6075532761694138989877494386720106821659,19648⟩,⟨492451294751251552652824343,480472543507283002600199487,57122⟩,⟨-40999493093473,10911362911473,13620700⟩,⟨0,0,5763837⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell5Block0 : fourCells 1 7400 5 0 = fast23Blocks5 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell5Block1 : fourCells 1 7400 5 1 = fast23Blocks5 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell5Block2 : fourCells 1 7400 5 2 = fast23Blocks5 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell5Block3 : fourCells 1 7400 5 3 = fast23Blocks5 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell5Block4 : fourCells 1 7400 5 4 = fast23Blocks5 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell5Block5 : fourCells 1 7400 5 5 = fast23Blocks5 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell5Block6 : fourCells 1 7400 5 6 = fast23Blocks5 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell5Block7 : fourCells 1 7400 5 7 = fast23Blocks5 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell5Block8 : fourCells 1 7400 5 8 = fast23Blocks5 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell5Block9 : fourCells 1 7400 5 9 = fast23Blocks5 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell5Block10 : fourCells 1 7400 5 10 = fast23Blocks5 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell5Block11 : fourCells 1 7400 5 11 = fast23Blocks5 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell5 : weightedShellBall 1 7400 5 = fast23Shells 5 := by
  apply shell_from_blocks 1 7400 5 fast23Blocks5 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast23Shell5Block0
  · exact fast23Shell5Block1
  · exact fast23Shell5Block2
  · exact fast23Shell5Block3
  · exact fast23Shell5Block4
  · exact fast23Shell5Block5
  · exact fast23Shell5Block6
  · exact fast23Shell5Block7
  · exact fast23Shell5Block8
  · exact fast23Shell5Block9
  · exact fast23Shell5Block10
  · exact fast23Shell5Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell6 : weightedShellBall 1 7400 6 = fast23Shells 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell7 : weightedShellBall 1 7400 7 = fast23Shells 7 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast23Blocks8 : Fin 12 → Ball := ![⟨854120807721158835651756620081126663488894733100104988,278532679321954961641029965941290901407190408660690969,75⟩,⟨-12632700711038897375288723368857139810599684557658,-829980279334912685584110693465874346681105326572,89⟩,⟨64275825428561963796915241937650675546824214,-100198212544433923544687599945221014664864634,575⟩,⟨-2164048044047409033265163037683244,5468302808875795840509766213622419,1522⟩,⟨-119134327068312951254541,-152968531524231970801278,145659⟩,⟨0,0,411225⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell8Block0 : fourCells 1 7400 8 0 = fast23Blocks8 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell8Block1 : fourCells 1 7400 8 1 = fast23Blocks8 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell8Block2 : fourCells 1 7400 8 2 = fast23Blocks8 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell8Block3 : fourCells 1 7400 8 3 = fast23Blocks8 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell8Block4 : fourCells 1 7400 8 4 = fast23Blocks8 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell8Block5 : fourCells 1 7400 8 5 = fast23Blocks8 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell8Block6 : fourCells 1 7400 8 6 = fast23Blocks8 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell8Block7 : fourCells 1 7400 8 7 = fast23Blocks8 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell8Block8 : fourCells 1 7400 8 8 = fast23Blocks8 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell8Block9 : fourCells 1 7400 8 9 = fast23Blocks8 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell8Block10 : fourCells 1 7400 8 10 = fast23Blocks8 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell8Block11 : fourCells 1 7400 8 11 = fast23Blocks8 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell8 : weightedShellBall 1 7400 8 = fast23Shells 8 := by
  apply shell_from_blocks 1 7400 8 fast23Blocks8 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast23Shell8Block0
  · exact fast23Shell8Block1
  · exact fast23Shell8Block2
  · exact fast23Shell8Block3
  · exact fast23Shell8Block4
  · exact fast23Shell8Block5
  · exact fast23Shell8Block6
  · exact fast23Shell8Block7
  · exact fast23Shell8Block8
  · exact fast23Shell8Block9
  · exact fast23Shell8Block10
  · exact fast23Shell8Block11

private def fast23Blocks9 : Fin 12 → Ball := ![⟨32961496119356662934609358343132101952650691326563136,9437935952930056555846299677926627538244868595868512,77⟩,⟨-100362412822175800824662661595844505969993313938,-4200261746528442555477462150136050681102921903,95⟩,⟨103182366118080494347936349568927942261236,-167244710533638878876543658495786267336078,736⟩,⟨-150083864171103350875814457986,392365653449208283557251908377,1999⟩,⟨-372085594611531463,-469448997965455284,295660⟩,⟨0,0,528674⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell9Block0 : fourCells 1 7400 9 0 = fast23Blocks9 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell9Block1 : fourCells 1 7400 9 1 = fast23Blocks9 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell9Block2 : fourCells 1 7400 9 2 = fast23Blocks9 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell9Block3 : fourCells 1 7400 9 3 = fast23Blocks9 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell9Block4 : fourCells 1 7400 9 4 = fast23Blocks9 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell9Block5 : fourCells 1 7400 9 5 = fast23Blocks9 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell9Block6 : fourCells 1 7400 9 6 = fast23Blocks9 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell9Block7 : fourCells 1 7400 9 7 = fast23Blocks9 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell9Block8 : fourCells 1 7400 9 8 = fast23Blocks9 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell9Block9 : fourCells 1 7400 9 9 = fast23Blocks9 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell9Block10 : fourCells 1 7400 9 10 = fast23Blocks9 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell9Block11 : fourCells 1 7400 9 11 = fast23Blocks9 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell9 : weightedShellBall 1 7400 9 = fast23Shells 9 := by
  apply shell_from_blocks 1 7400 9 fast23Blocks9 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast23Shell9Block0
  · exact fast23Shell9Block1
  · exact fast23Shell9Block2
  · exact fast23Shell9Block3
  · exact fast23Shell9Block4
  · exact fast23Shell9Block5
  · exact fast23Shell9Block6
  · exact fast23Shell9Block7
  · exact fast23Shell9Block8
  · exact fast23Shell9Block9
  · exact fast23Shell9Block10
  · exact fast23Shell9Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast23Blocks10 : Fin 12 → Ball := ![⟨1284371581829710559342766252321313670662113748150835,327835095270193804474281563048630814180520614117206,79⟩,⟨-807522292761327340075262698148418006008913031,-18503365837932552929480880074205078177851931,96⟩,⟨168690169735754684841935524454102580571,-282177377972924703630020770183986611236,959⟩,⟨-10602713571184347748590403,28497682362225977778524575,2665⟩,⟨-1174620780360,-1461479664177,607686⟩,⟨0,0,307902⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell10Block0 : fourCells 1 7400 10 0 = fast23Blocks10 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell10Block1 : fourCells 1 7400 10 1 = fast23Blocks10 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell10Block2 : fourCells 1 7400 10 2 = fast23Blocks10 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell10Block3 : fourCells 1 7400 10 3 = fast23Blocks10 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell10Block4 : fourCells 1 7400 10 4 = fast23Blocks10 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell10Block5 : fourCells 1 7400 10 5 = fast23Blocks10 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell10Block6 : fourCells 1 7400 10 6 = fast23Blocks10 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell10Block7 : fourCells 1 7400 10 7 = fast23Blocks10 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell10Block8 : fourCells 1 7400 10 8 = fast23Blocks10 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell10Block9 : fourCells 1 7400 10 9 = fast23Blocks10 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell10Block10 : fourCells 1 7400 10 10 = fast23Blocks10 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell10Block11 : fourCells 1 7400 10 11 = fast23Blocks10 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell10 : weightedShellBall 1 7400 10 = fast23Shells 10 := by
  apply shell_from_blocks 1 7400 10 fast23Blocks10 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast23Shell10Block0
  · exact fast23Shell10Block1
  · exact fast23Shell10Block2
  · exact fast23Shell10Block3
  · exact fast23Shell10Block4
  · exact fast23Shell10Block5
  · exact fast23Shell10Block6
  · exact fast23Shell10Block7
  · exact fast23Shell10Block8
  · exact fast23Shell10Block9
  · exact fast23Shell10Block10
  · exact fast23Shell10Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell11 : weightedShellBall 1 7400 11 = fast23Shells 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell12 : weightedShellBall 1 7400 12 = fast23Shells 12 := by decide +kernel

private def fast23Blocks13 : Fin 12 → Ball := ![⟨79630689543370919698219149577744998414184221598,15337880136191967715874073697741353503808230420,85⟩,⟨-444884241714856934156796205232354263767,7127238951454999068850178850444522398,110⟩,⟨795898856192679524872837613825,-1422811479243088827714931088550,2353⟩,⟨-4038134143184,11514233578811,6779⟩,⟨0,0,2053050⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell13Block0 : fourCells 1 7400 13 0 = fast23Blocks13 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell13Block1 : fourCells 1 7400 13 1 = fast23Blocks13 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell13Block2 : fourCells 1 7400 13 2 = fast23Blocks13 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell13Block3 : fourCells 1 7400 13 3 = fast23Blocks13 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell13Block4 : fourCells 1 7400 13 4 = fast23Blocks13 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell13Block5 : fourCells 1 7400 13 5 = fast23Blocks13 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell13Block6 : fourCells 1 7400 13 6 = fast23Blocks13 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell13Block7 : fourCells 1 7400 13 7 = fast23Blocks13 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell13Block8 : fourCells 1 7400 13 8 = fast23Blocks13 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell13Block9 : fourCells 1 7400 13 9 = fast23Blocks13 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell13Block10 : fourCells 1 7400 13 10 = fast23Blocks13 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell13Block11 : fourCells 1 7400 13 11 = fast23Blocks13 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell13 : weightedShellBall 1 7400 13 = fast23Shells 13 := by
  apply shell_from_blocks 1 7400 13 fast23Blocks13 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast23Shell13Block0
  · exact fast23Shell13Block1
  · exact fast23Shell13Block2
  · exact fast23Shell13Block3
  · exact fast23Shell13Block4
  · exact fast23Shell13Block5
  · exact fast23Shell13Block6
  · exact fast23Shell13Block7
  · exact fast23Shell13Block8
  · exact fast23Shell13Block9
  · exact fast23Shell13Block10
  · exact fast23Shell13Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell14 : weightedShellBall 1 7400 14 = fast23Shells 14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell15 : weightedShellBall 1 7400 15 = fast23Shells 15 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast23Blocks16 : Fin 12 → Ball := ![⟨5199142946941595782931619461291925841263758,804220789004928539688134870307270464681520,96⟩,⟨-259694622049622905260905685663683,10411046670234109988425161825317,134⟩,⟨4049323072881794326864,-7551526987583373646945,6378⟩,⟨0,0,18491⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell16Block0 : fourCells 1 7400 16 0 = fast23Blocks16 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell16Block1 : fourCells 1 7400 16 1 = fast23Blocks16 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell16Block2 : fourCells 1 7400 16 2 = fast23Blocks16 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell16Block3 : fourCells 1 7400 16 3 = fast23Blocks16 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell16Block4 : fourCells 1 7400 16 4 = fast23Blocks16 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell16Block5 : fourCells 1 7400 16 5 = fast23Blocks16 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell16Block6 : fourCells 1 7400 16 6 = fast23Blocks16 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell16Block7 : fourCells 1 7400 16 7 = fast23Blocks16 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell16Block8 : fourCells 1 7400 16 8 = fast23Blocks16 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell16Block9 : fourCells 1 7400 16 9 = fast23Blocks16 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell16Block10 : fourCells 1 7400 16 10 = fast23Blocks16 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell16Block11 : fourCells 1 7400 16 11 = fast23Blocks16 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell16 : weightedShellBall 1 7400 16 = fast23Shells 16 := by
  apply shell_from_blocks 1 7400 16 fast23Blocks16 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast23Shell16Block0
  · exact fast23Shell16Block1
  · exact fast23Shell16Block2
  · exact fast23Shell16Block3
  · exact fast23Shell16Block4
  · exact fast23Shell16Block5
  · exact fast23Shell16Block6
  · exact fast23Shell16Block7
  · exact fast23Shell16Block8
  · exact fast23Shell16Block9
  · exact fast23Shell16Block10
  · exact fast23Shell16Block11

private def fast23Blocks17 : Fin 12 → Ball := ![⟨211142035996208969676250067103080776752618,30648656365382853512616903913398146266545,100⟩,⟨-2190266554027976201311395327544,101174760855826968800444334420,143⟩,⟨7044658069774483938,-13281175489736798581,9031⟩,⟨0,0,26100⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell17Block0 : fourCells 1 7400 17 0 = fast23Blocks17 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell17Block1 : fourCells 1 7400 17 1 = fast23Blocks17 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell17Block2 : fourCells 1 7400 17 2 = fast23Blocks17 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell17Block3 : fourCells 1 7400 17 3 = fast23Blocks17 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell17Block4 : fourCells 1 7400 17 4 = fast23Blocks17 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell17Block5 : fourCells 1 7400 17 5 = fast23Blocks17 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell17Block6 : fourCells 1 7400 17 6 = fast23Blocks17 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell17Block7 : fourCells 1 7400 17 7 = fast23Blocks17 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell17Block8 : fourCells 1 7400 17 8 = fast23Blocks17 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell17Block9 : fourCells 1 7400 17 9 = fast23Blocks17 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell17Block10 : fourCells 1 7400 17 10 = fast23Blocks17 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell17Block11 : fourCells 1 7400 17 11 = fast23Blocks17 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell17 : weightedShellBall 1 7400 17 = fast23Shells 17 := by
  apply shell_from_blocks 1 7400 17 fast23Blocks17 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast23Shell17Block0
  · exact fast23Shell17Block1
  · exact fast23Shell17Block2
  · exact fast23Shell17Block3
  · exact fast23Shell17Block4
  · exact fast23Shell17Block5
  · exact fast23Shell17Block6
  · exact fast23Shell17Block7
  · exact fast23Shell17Block8
  · exact fast23Shell17Block9
  · exact fast23Shell17Block10
  · exact fast23Shell17Block11

private def fast23Blocks18 : Fin 12 → Ball := ![⟨8604667233865293364983124237138648952510,1176562456807855576731720996377585115418,107⟩,⟨-18540876016730448331122660331,956843724644011790003576217,157⟩,⟨12311264185909797,-23436567971897029,12831⟩,⟨0,0,23634⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell18Block0 : fourCells 1 7400 18 0 = fast23Blocks18 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell18Block1 : fourCells 1 7400 18 1 = fast23Blocks18 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell18Block2 : fourCells 1 7400 18 2 = fast23Blocks18 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell18Block3 : fourCells 1 7400 18 3 = fast23Blocks18 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell18Block4 : fourCells 1 7400 18 4 = fast23Blocks18 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell18Block5 : fourCells 1 7400 18 5 = fast23Blocks18 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell18Block6 : fourCells 1 7400 18 6 = fast23Blocks18 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell18Block7 : fourCells 1 7400 18 7 = fast23Blocks18 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell18Block8 : fourCells 1 7400 18 8 = fast23Blocks18 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell18Block9 : fourCells 1 7400 18 9 = fast23Blocks18 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell18Block10 : fourCells 1 7400 18 10 = fast23Blocks18 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell18Block11 : fourCells 1 7400 18 11 = fast23Blocks18 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell18 : weightedShellBall 1 7400 18 = fast23Shells 18 := by
  apply shell_from_blocks 1 7400 18 fast23Blocks18 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast23Shell18Block0
  · exact fast23Shell18Block1
  · exact fast23Shell18Block2
  · exact fast23Shell18Block3
  · exact fast23Shell18Block4
  · exact fast23Shell18Block5
  · exact fast23Shell18Block6
  · exact fast23Shell18Block7
  · exact fast23Shell18Block8
  · exact fast23Shell18Block9
  · exact fast23Shell18Block10
  · exact fast23Shell18Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell19 : weightedShellBall 1 7400 19 = fast23Shells 19 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast23Blocks20 : Fin 12 → Ball := ![⟨14421259797057890285494118046976043322,1766886235606403422691988369563327958,122⟩,⟨-1341299835652308187088536,81535406671026421833213,189⟩,⟨38036373501,-73618961219,26246⟩,⟨0,0,13809⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell20Block0 : fourCells 1 7400 20 0 = fast23Blocks20 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell20Block1 : fourCells 1 7400 20 1 = fast23Blocks20 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell20Block2 : fourCells 1 7400 20 2 = fast23Blocks20 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell20Block3 : fourCells 1 7400 20 3 = fast23Blocks20 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell20Block4 : fourCells 1 7400 20 4 = fast23Blocks20 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell20Block5 : fourCells 1 7400 20 5 = fast23Blocks20 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell20Block6 : fourCells 1 7400 20 6 = fast23Blocks20 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell20Block7 : fourCells 1 7400 20 7 = fast23Blocks20 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell20Block8 : fourCells 1 7400 20 8 = fast23Blocks20 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell20Block9 : fourCells 1 7400 20 9 = fast23Blocks20 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell20Block10 : fourCells 1 7400 20 10 = fast23Blocks20 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell20Block11 : fourCells 1 7400 20 11 = fast23Blocks20 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell20 : weightedShellBall 1 7400 20 = fast23Shells 20 := by
  apply shell_from_blocks 1 7400 20 fast23Blocks20 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast23Shell20Block0
  · exact fast23Shell20Block1
  · exact fast23Shell20Block2
  · exact fast23Shell20Block3
  · exact fast23Shell20Block4
  · exact fast23Shell20Block5
  · exact fast23Shell20Block6
  · exact fast23Shell20Block7
  · exact fast23Shell20Block8
  · exact fast23Shell20Block9
  · exact fast23Shell20Block10
  · exact fast23Shell20Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell21 : weightedShellBall 1 7400 21 = fast23Shells 21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell22 : weightedShellBall 1 7400 22 = fast23Shells 22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell23 : weightedShellBall 1 7400 23 = fast23Shells 23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell24 : weightedShellBall 1 7400 24 = fast23Shells 24 := by decide +kernel

private def fast23Blocks25 : Fin 12 → Ball := ![⟨1728231810639271960338240232181,168058854971589724943493280015,190⟩,⟨-62306160985498,4812561339458,338⟩,⟨0,0,114098⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell25Block0 : fourCells 1 7400 25 0 = fast23Blocks25 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell25Block1 : fourCells 1 7400 25 1 = fast23Blocks25 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell25Block2 : fourCells 1 7400 25 2 = fast23Blocks25 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell25Block3 : fourCells 1 7400 25 3 = fast23Blocks25 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell25Block4 : fourCells 1 7400 25 4 = fast23Blocks25 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell25Block5 : fourCells 1 7400 25 5 = fast23Blocks25 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell25Block6 : fourCells 1 7400 25 6 = fast23Blocks25 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell25Block7 : fourCells 1 7400 25 7 = fast23Blocks25 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell25Block8 : fourCells 1 7400 25 8 = fast23Blocks25 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell25Block9 : fourCells 1 7400 25 9 = fast23Blocks25 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell25Block10 : fourCells 1 7400 25 10 = fast23Blocks25 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell25Block11 : fourCells 1 7400 25 11 = fast23Blocks25 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell25 : weightedShellBall 1 7400 25 = fast23Shells 25 := by
  apply shell_from_blocks 1 7400 25 fast23Blocks25 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast23Shell25Block0
  · exact fast23Shell25Block1
  · exact fast23Shell25Block2
  · exact fast23Shell25Block3
  · exact fast23Shell25Block4
  · exact fast23Shell25Block5
  · exact fast23Shell25Block6
  · exact fast23Shell25Block7
  · exact fast23Shell25Block8
  · exact fast23Shell25Block9
  · exact fast23Shell25Block10
  · exact fast23Shell25Block11

private def fast23Blocks26 : Fin 12 → Ball := ![⟨71737193428311226910995870532,6699512461506226909932244569,213⟩,⟨-537541539465,42876049169,386⟩,⟨0,0,89374⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell26Block0 : fourCells 1 7400 26 0 = fast23Blocks26 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell26Block1 : fourCells 1 7400 26 1 = fast23Blocks26 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell26Block2 : fourCells 1 7400 26 2 = fast23Blocks26 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell26Block3 : fourCells 1 7400 26 3 = fast23Blocks26 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell26Block4 : fourCells 1 7400 26 4 = fast23Blocks26 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell26Block5 : fourCells 1 7400 26 5 = fast23Blocks26 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell26Block6 : fourCells 1 7400 26 6 = fast23Blocks26 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell26Block7 : fourCells 1 7400 26 7 = fast23Blocks26 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell26Block8 : fourCells 1 7400 26 8 = fast23Blocks26 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell26Block9 : fourCells 1 7400 26 9 = fast23Blocks26 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell26Block10 : fourCells 1 7400 26 10 = fast23Blocks26 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell26Block11 : fourCells 1 7400 26 11 = fast23Blocks26 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell26 : weightedShellBall 1 7400 26 = fast23Shells 26 := by
  apply shell_from_blocks 1 7400 26 fast23Blocks26 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast23Shell26Block0
  · exact fast23Shell26Block1
  · exact fast23Shell26Block2
  · exact fast23Shell26Block3
  · exact fast23Shell26Block4
  · exact fast23Shell26Block5
  · exact fast23Shell26Block6
  · exact fast23Shell26Block7
  · exact fast23Shell26Block8
  · exact fast23Shell26Block9
  · exact fast23Shell26Block10
  · exact fast23Shell26Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell27 : weightedShellBall 1 7400 27 = fast23Shells 27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell28 : weightedShellBall 1 7400 28 = fast23Shells 28 := by decide +kernel

private def fast23Blocks29 : Fin 12 → Ball := ![⟨5175776020936091373865426,432003409080247606582811,308⟩,⟨-348272,30049,595⟩,⟨0,0,136024⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell29Block0 : fourCells 1 7400 29 0 = fast23Blocks29 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell29Block1 : fourCells 1 7400 29 1 = fast23Blocks29 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell29Block2 : fourCells 1 7400 29 2 = fast23Blocks29 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell29Block3 : fourCells 1 7400 29 3 = fast23Blocks29 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell29Block4 : fourCells 1 7400 29 4 = fast23Blocks29 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell29Block5 : fourCells 1 7400 29 5 = fast23Blocks29 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell29Block6 : fourCells 1 7400 29 6 = fast23Blocks29 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell29Block7 : fourCells 1 7400 29 7 = fast23Blocks29 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell29Block8 : fourCells 1 7400 29 8 = fast23Blocks29 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell29Block9 : fourCells 1 7400 29 9 = fast23Blocks29 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell29Block10 : fourCells 1 7400 29 10 = fast23Blocks29 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell29Block11 : fourCells 1 7400 29 11 = fast23Blocks29 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell29 : weightedShellBall 1 7400 29 = fast23Shells 29 := by
  apply shell_from_blocks 1 7400 29 fast23Blocks29 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast23Shell29Block0
  · exact fast23Shell29Block1
  · exact fast23Shell29Block2
  · exact fast23Shell29Block3
  · exact fast23Shell29Block4
  · exact fast23Shell29Block5
  · exact fast23Shell29Block6
  · exact fast23Shell29Block7
  · exact fast23Shell29Block8
  · exact fast23Shell29Block9
  · exact fast23Shell29Block10
  · exact fast23Shell29Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell30 : weightedShellBall 1 7400 30 = fast23Shells 30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell31 : weightedShellBall 1 7400 31 = fast23Shells 31 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast23Blocks32 : Fin 12 → Ball := ![⟨377613241168566949881,28490545340590169469,473⟩,⟨0,0,946⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell32Block0 : fourCells 1 7400 32 0 = fast23Blocks32 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell32Block1 : fourCells 1 7400 32 1 = fast23Blocks32 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell32Block2 : fourCells 1 7400 32 2 = fast23Blocks32 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell32Block3 : fourCells 1 7400 32 3 = fast23Blocks32 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell32Block4 : fourCells 1 7400 32 4 = fast23Blocks32 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell32Block5 : fourCells 1 7400 32 5 = fast23Blocks32 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell32Block6 : fourCells 1 7400 32 6 = fast23Blocks32 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell32Block7 : fourCells 1 7400 32 7 = fast23Blocks32 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell32Block8 : fourCells 1 7400 32 8 = fast23Blocks32 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell32Block9 : fourCells 1 7400 32 9 = fast23Blocks32 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell32Block10 : fourCells 1 7400 32 10 = fast23Blocks32 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell32Block11 : fourCells 1 7400 32 11 = fast23Blocks32 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell32 : weightedShellBall 1 7400 32 = fast23Shells 32 := by
  apply shell_from_blocks 1 7400 32 fast23Blocks32 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast23Shell32Block0
  · exact fast23Shell32Block1
  · exact fast23Shell32Block2
  · exact fast23Shell32Block3
  · exact fast23Shell32Block4
  · exact fast23Shell32Block5
  · exact fast23Shell32Block6
  · exact fast23Shell32Block7
  · exact fast23Shell32Block8
  · exact fast23Shell32Block9
  · exact fast23Shell32Block10
  · exact fast23Shell32Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell33 : weightedShellBall 1 7400 33 = fast23Shells 33 := by decide +kernel

private def fast23Blocks34 : Fin 12 → Ball := ![⟨662744813082393247,46993970445283986,642⟩,⟨0,0,1307⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell34Block0 : fourCells 1 7400 34 0 = fast23Blocks34 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell34Block1 : fourCells 1 7400 34 1 = fast23Blocks34 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell34Block2 : fourCells 1 7400 34 2 = fast23Blocks34 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell34Block3 : fourCells 1 7400 34 3 = fast23Blocks34 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell34Block4 : fourCells 1 7400 34 4 = fast23Blocks34 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell34Block5 : fourCells 1 7400 34 5 = fast23Blocks34 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell34Block6 : fourCells 1 7400 34 6 = fast23Blocks34 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell34Block7 : fourCells 1 7400 34 7 = fast23Blocks34 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell34Block8 : fourCells 1 7400 34 8 = fast23Blocks34 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell34Block9 : fourCells 1 7400 34 9 = fast23Blocks34 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell34Block10 : fourCells 1 7400 34 10 = fast23Blocks34 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell34Block11 : fourCells 1 7400 34 11 = fast23Blocks34 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell34 : weightedShellBall 1 7400 34 = fast23Shells 34 := by
  apply shell_from_blocks 1 7400 34 fast23Blocks34 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast23Shell34Block0
  · exact fast23Shell34Block1
  · exact fast23Shell34Block2
  · exact fast23Shell34Block3
  · exact fast23Shell34Block4
  · exact fast23Shell34Block5
  · exact fast23Shell34Block6
  · exact fast23Shell34Block7
  · exact fast23Shell34Block8
  · exact fast23Shell34Block9
  · exact fast23Shell34Block10
  · exact fast23Shell34Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell35 : weightedShellBall 1 7400 35 = fast23Shells 35 := by decide +kernel

private def fast23Blocks36 : Fin 12 → Ball := ![⟨1167361180346912,78076184268300,885⟩,⟨0,0,1267⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell36Block0 : fourCells 1 7400 36 0 = fast23Blocks36 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell36Block1 : fourCells 1 7400 36 1 = fast23Blocks36 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell36Block2 : fourCells 1 7400 36 2 = fast23Blocks36 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell36Block3 : fourCells 1 7400 36 3 = fast23Blocks36 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell36Block4 : fourCells 1 7400 36 4 = fast23Blocks36 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell36Block5 : fourCells 1 7400 36 5 = fast23Blocks36 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell36Block6 : fourCells 1 7400 36 6 = fast23Blocks36 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell36Block7 : fourCells 1 7400 36 7 = fast23Blocks36 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell36Block8 : fourCells 1 7400 36 8 = fast23Blocks36 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell36Block9 : fourCells 1 7400 36 9 = fast23Blocks36 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell36Block10 : fourCells 1 7400 36 10 = fast23Blocks36 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell36Block11 : fourCells 1 7400 36 11 = fast23Blocks36 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell36 : weightedShellBall 1 7400 36 = fast23Shells 36 := by
  apply shell_from_blocks 1 7400 36 fast23Blocks36 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast23Shell36Block0
  · exact fast23Shell36Block1
  · exact fast23Shell36Block2
  · exact fast23Shell36Block3
  · exact fast23Shell36Block4
  · exact fast23Shell36Block5
  · exact fast23Shell36Block6
  · exact fast23Shell36Block7
  · exact fast23Shell36Block8
  · exact fast23Shell36Block9
  · exact fast23Shell36Block10
  · exact fast23Shell36Block11

private def fast23Blocks37 : Fin 12 → Ball := ![⟨49053008685458,3190237237265,1041⟩,⟨0,0,907⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell37Block0 : fourCells 1 7400 37 0 = fast23Blocks37 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell37Block1 : fourCells 1 7400 37 1 = fast23Blocks37 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell37Block2 : fourCells 1 7400 37 2 = fast23Blocks37 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell37Block3 : fourCells 1 7400 37 3 = fast23Blocks37 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell37Block4 : fourCells 1 7400 37 4 = fast23Blocks37 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell37Block5 : fourCells 1 7400 37 5 = fast23Blocks37 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell37Block6 : fourCells 1 7400 37 6 = fast23Blocks37 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell37Block7 : fourCells 1 7400 37 7 = fast23Blocks37 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell37Block8 : fourCells 1 7400 37 8 = fast23Blocks37 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell37Block9 : fourCells 1 7400 37 9 = fast23Blocks37 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell37Block10 : fourCells 1 7400 37 10 = fast23Blocks37 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell37Block11 : fourCells 1 7400 37 11 = fast23Blocks37 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell37 : weightedShellBall 1 7400 37 = fast23Shells 37 := by
  apply shell_from_blocks 1 7400 37 fast23Blocks37 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast23Shell37Block0
  · exact fast23Shell37Block1
  · exact fast23Shell37Block2
  · exact fast23Shell37Block3
  · exact fast23Shell37Block4
  · exact fast23Shell37Block5
  · exact fast23Shell37Block6
  · exact fast23Shell37Block7
  · exact fast23Shell37Block8
  · exact fast23Shell37Block9
  · exact fast23Shell37Block10
  · exact fast23Shell37Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell38 : weightedShellBall 1 7400 38 = fast23Shells 38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell39 : weightedShellBall 1 7400 39 = fast23Shells 39 := by decide +kernel

private def fast23Blocks40 : Fin 12 → Ball := ![⟨3655538081,219561918,1730⟩,⟨0,0,624⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell40Block0 : fourCells 1 7400 40 0 = fast23Blocks40 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell40Block1 : fourCells 1 7400 40 1 = fast23Blocks40 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell40Block2 : fourCells 1 7400 40 2 = fast23Blocks40 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell40Block3 : fourCells 1 7400 40 3 = fast23Blocks40 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell40Block4 : fourCells 1 7400 40 4 = fast23Blocks40 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell40Block5 : fourCells 1 7400 40 5 = fast23Blocks40 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell40Block6 : fourCells 1 7400 40 6 = fast23Blocks40 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell40Block7 : fourCells 1 7400 40 7 = fast23Blocks40 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell40Block8 : fourCells 1 7400 40 8 = fast23Blocks40 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell40Block9 : fourCells 1 7400 40 9 = fast23Blocks40 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell40Block10 : fourCells 1 7400 40 10 = fast23Blocks40 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell40Block11 : fourCells 1 7400 40 11 = fast23Blocks40 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell40 : weightedShellBall 1 7400 40 = fast23Shells 40 := by
  apply shell_from_blocks 1 7400 40 fast23Blocks40 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast23Shell40Block0
  · exact fast23Shell40Block1
  · exact fast23Shell40Block2
  · exact fast23Shell40Block3
  · exact fast23Shell40Block4
  · exact fast23Shell40Block5
  · exact fast23Shell40Block6
  · exact fast23Shell40Block7
  · exact fast23Shell40Block8
  · exact fast23Shell40Block9
  · exact fast23Shell40Block10
  · exact fast23Shell40Block11

private def fast23Blocks41 : Fin 12 → Ball := ![⟨154038139,9021943,2055⟩,⟨0,0,1143⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell41Block0 : fourCells 1 7400 41 0 = fast23Blocks41 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell41Block1 : fourCells 1 7400 41 1 = fast23Blocks41 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell41Block2 : fourCells 1 7400 41 2 = fast23Blocks41 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell41Block3 : fourCells 1 7400 41 3 = fast23Blocks41 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell41Block4 : fourCells 1 7400 41 4 = fast23Blocks41 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell41Block5 : fourCells 1 7400 41 5 = fast23Blocks41 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell41Block6 : fourCells 1 7400 41 6 = fast23Blocks41 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell41Block7 : fourCells 1 7400 41 7 = fast23Blocks41 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell41Block8 : fourCells 1 7400 41 8 = fast23Blocks41 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell41Block9 : fourCells 1 7400 41 9 = fast23Blocks41 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell41Block10 : fourCells 1 7400 41 10 = fast23Blocks41 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell41Block11 : fourCells 1 7400 41 11 = fast23Blocks41 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell41 : weightedShellBall 1 7400 41 = fast23Shells 41 := by
  apply shell_from_blocks 1 7400 41 fast23Blocks41 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast23Shell41Block0
  · exact fast23Shell41Block1
  · exact fast23Shell41Block2
  · exact fast23Shell41Block3
  · exact fast23Shell41Block4
  · exact fast23Shell41Block5
  · exact fast23Shell41Block6
  · exact fast23Shell41Block7
  · exact fast23Shell41Block8
  · exact fast23Shell41Block9
  · exact fast23Shell41Block10
  · exact fast23Shell41Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell42 : weightedShellBall 1 7400 42 = fast23Shells 42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell43 : weightedShellBall 1 7400 43 = fast23Shells 43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell44 : weightedShellBall 1 7400 44 = fast23Shells 44 := by decide +kernel

private def fast23Blocks45 : Fin 12 → Ball := ![⟨437,-7,4188⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell45Block0 : fourCells 1 7400 45 0 = fast23Blocks45 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell45Block1 : fourCells 1 7400 45 1 = fast23Blocks45 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell45Block2 : fourCells 1 7400 45 2 = fast23Blocks45 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell45Block3 : fourCells 1 7400 45 3 = fast23Blocks45 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell45Block4 : fourCells 1 7400 45 4 = fast23Blocks45 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell45Block5 : fourCells 1 7400 45 5 = fast23Blocks45 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell45Block6 : fourCells 1 7400 45 6 = fast23Blocks45 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell45Block7 : fourCells 1 7400 45 7 = fast23Blocks45 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell45Block8 : fourCells 1 7400 45 8 = fast23Blocks45 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell45Block9 : fourCells 1 7400 45 9 = fast23Blocks45 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell45Block10 : fourCells 1 7400 45 10 = fast23Blocks45 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell45Block11 : fourCells 1 7400 45 11 = fast23Blocks45 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell45 : weightedShellBall 1 7400 45 = fast23Shells 45 := by
  apply shell_from_blocks 1 7400 45 fast23Blocks45 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast23Shell45Block0
  · exact fast23Shell45Block1
  · exact fast23Shell45Block2
  · exact fast23Shell45Block3
  · exact fast23Shell45Block4
  · exact fast23Shell45Block5
  · exact fast23Shell45Block6
  · exact fast23Shell45Block7
  · exact fast23Shell45Block8
  · exact fast23Shell45Block9
  · exact fast23Shell45Block10
  · exact fast23Shell45Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell46 : weightedShellBall 1 7400 46 = fast23Shells 46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell47 : weightedShellBall 1 7400 47 = fast23Shells 47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell48 : weightedShellBall 1 7400 48 = fast23Shells 48 := by decide +kernel

private def fast23Blocks49 : Fin 12 → Ball := ![⟨0,0,6223⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell49Block0 : fourCells 1 7400 49 0 = fast23Blocks49 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell49Block1 : fourCells 1 7400 49 1 = fast23Blocks49 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell49Block2 : fourCells 1 7400 49 2 = fast23Blocks49 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell49Block3 : fourCells 1 7400 49 3 = fast23Blocks49 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell49Block4 : fourCells 1 7400 49 4 = fast23Blocks49 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell49Block5 : fourCells 1 7400 49 5 = fast23Blocks49 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell49Block6 : fourCells 1 7400 49 6 = fast23Blocks49 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell49Block7 : fourCells 1 7400 49 7 = fast23Blocks49 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell49Block8 : fourCells 1 7400 49 8 = fast23Blocks49 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell49Block9 : fourCells 1 7400 49 9 = fast23Blocks49 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell49Block10 : fourCells 1 7400 49 10 = fast23Blocks49 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell49Block11 : fourCells 1 7400 49 11 = fast23Blocks49 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell49 : weightedShellBall 1 7400 49 = fast23Shells 49 := by
  apply shell_from_blocks 1 7400 49 fast23Blocks49 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast23Shell49Block0
  · exact fast23Shell49Block1
  · exact fast23Shell49Block2
  · exact fast23Shell49Block3
  · exact fast23Shell49Block4
  · exact fast23Shell49Block5
  · exact fast23Shell49Block6
  · exact fast23Shell49Block7
  · exact fast23Shell49Block8
  · exact fast23Shell49Block9
  · exact fast23Shell49Block10
  · exact fast23Shell49Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast23Blocks50 : Fin 12 → Ball := ![⟨0,0,6900⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell50Block0 : fourCells 1 7400 50 0 = fast23Blocks50 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell50Block1 : fourCells 1 7400 50 1 = fast23Blocks50 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell50Block2 : fourCells 1 7400 50 2 = fast23Blocks50 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell50Block3 : fourCells 1 7400 50 3 = fast23Blocks50 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell50Block4 : fourCells 1 7400 50 4 = fast23Blocks50 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell50Block5 : fourCells 1 7400 50 5 = fast23Blocks50 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell50Block6 : fourCells 1 7400 50 6 = fast23Blocks50 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell50Block7 : fourCells 1 7400 50 7 = fast23Blocks50 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell50Block8 : fourCells 1 7400 50 8 = fast23Blocks50 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell50Block9 : fourCells 1 7400 50 9 = fast23Blocks50 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell50Block10 : fourCells 1 7400 50 10 = fast23Blocks50 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell50Block11 : fourCells 1 7400 50 11 = fast23Blocks50 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell50 : weightedShellBall 1 7400 50 = fast23Shells 50 := by
  apply shell_from_blocks 1 7400 50 fast23Blocks50 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast23Shell50Block0
  · exact fast23Shell50Block1
  · exact fast23Shell50Block2
  · exact fast23Shell50Block3
  · exact fast23Shell50Block4
  · exact fast23Shell50Block5
  · exact fast23Shell50Block6
  · exact fast23Shell50Block7
  · exact fast23Shell50Block8
  · exact fast23Shell50Block9
  · exact fast23Shell50Block10
  · exact fast23Shell50Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell51 : weightedShellBall 1 7400 51 = fast23Shells 51 := by decide +kernel

private def fast23Blocks52 : Fin 12 → Ball := ![⟨0,0,5827⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell52Block0 : fourCells 1 7400 52 0 = fast23Blocks52 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell52Block1 : fourCells 1 7400 52 1 = fast23Blocks52 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell52Block2 : fourCells 1 7400 52 2 = fast23Blocks52 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell52Block3 : fourCells 1 7400 52 3 = fast23Blocks52 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell52Block4 : fourCells 1 7400 52 4 = fast23Blocks52 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell52Block5 : fourCells 1 7400 52 5 = fast23Blocks52 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell52Block6 : fourCells 1 7400 52 6 = fast23Blocks52 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell52Block7 : fourCells 1 7400 52 7 = fast23Blocks52 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell52Block8 : fourCells 1 7400 52 8 = fast23Blocks52 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell52Block9 : fourCells 1 7400 52 9 = fast23Blocks52 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell52Block10 : fourCells 1 7400 52 10 = fast23Blocks52 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell52Block11 : fourCells 1 7400 52 11 = fast23Blocks52 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell52 : weightedShellBall 1 7400 52 = fast23Shells 52 := by
  apply shell_from_blocks 1 7400 52 fast23Blocks52 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast23Shell52Block0
  · exact fast23Shell52Block1
  · exact fast23Shell52Block2
  · exact fast23Shell52Block3
  · exact fast23Shell52Block4
  · exact fast23Shell52Block5
  · exact fast23Shell52Block6
  · exact fast23Shell52Block7
  · exact fast23Shell52Block8
  · exact fast23Shell52Block9
  · exact fast23Shell52Block10
  · exact fast23Shell52Block11

private def fast23Blocks53 : Fin 12 → Ball := ![⟨0,0,7014⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell53Block0 : fourCells 1 7400 53 0 = fast23Blocks53 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell53Block1 : fourCells 1 7400 53 1 = fast23Blocks53 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell53Block2 : fourCells 1 7400 53 2 = fast23Blocks53 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell53Block3 : fourCells 1 7400 53 3 = fast23Blocks53 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell53Block4 : fourCells 1 7400 53 4 = fast23Blocks53 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell53Block5 : fourCells 1 7400 53 5 = fast23Blocks53 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell53Block6 : fourCells 1 7400 53 6 = fast23Blocks53 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell53Block7 : fourCells 1 7400 53 7 = fast23Blocks53 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell53Block8 : fourCells 1 7400 53 8 = fast23Blocks53 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell53Block9 : fourCells 1 7400 53 9 = fast23Blocks53 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell53Block10 : fourCells 1 7400 53 10 = fast23Blocks53 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell53Block11 : fourCells 1 7400 53 11 = fast23Blocks53 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell53 : weightedShellBall 1 7400 53 = fast23Shells 53 := by
  apply shell_from_blocks 1 7400 53 fast23Blocks53 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast23Shell53Block0
  · exact fast23Shell53Block1
  · exact fast23Shell53Block2
  · exact fast23Shell53Block3
  · exact fast23Shell53Block4
  · exact fast23Shell53Block5
  · exact fast23Shell53Block6
  · exact fast23Shell53Block7
  · exact fast23Shell53Block8
  · exact fast23Shell53Block9
  · exact fast23Shell53Block10
  · exact fast23Shell53Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell54 : weightedShellBall 1 7400 54 = fast23Shells 54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell55 : weightedShellBall 1 7400 55 = fast23Shells 55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell56 : weightedShellBall 1 7400 56 = fast23Shells 56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell57 : weightedShellBall 1 7400 57 = fast23Shells 57 := by decide +kernel

private def fast23Blocks58 : Fin 12 → Ball := ![⟨0,0,8334⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell58Block0 : fourCells 1 7400 58 0 = fast23Blocks58 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell58Block1 : fourCells 1 7400 58 1 = fast23Blocks58 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell58Block2 : fourCells 1 7400 58 2 = fast23Blocks58 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell58Block3 : fourCells 1 7400 58 3 = fast23Blocks58 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell58Block4 : fourCells 1 7400 58 4 = fast23Blocks58 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell58Block5 : fourCells 1 7400 58 5 = fast23Blocks58 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell58Block6 : fourCells 1 7400 58 6 = fast23Blocks58 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell58Block7 : fourCells 1 7400 58 7 = fast23Blocks58 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell58Block8 : fourCells 1 7400 58 8 = fast23Blocks58 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell58Block9 : fourCells 1 7400 58 9 = fast23Blocks58 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell58Block10 : fourCells 1 7400 58 10 = fast23Blocks58 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell58Block11 : fourCells 1 7400 58 11 = fast23Blocks58 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell58 : weightedShellBall 1 7400 58 = fast23Shells 58 := by
  apply shell_from_blocks 1 7400 58 fast23Blocks58 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast23Shell58Block0
  · exact fast23Shell58Block1
  · exact fast23Shell58Block2
  · exact fast23Shell58Block3
  · exact fast23Shell58Block4
  · exact fast23Shell58Block5
  · exact fast23Shell58Block6
  · exact fast23Shell58Block7
  · exact fast23Shell58Block8
  · exact fast23Shell58Block9
  · exact fast23Shell58Block10
  · exact fast23Shell58Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell59 : weightedShellBall 1 7400 59 = fast23Shells 59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shell60 : weightedShellBall 1 7400 60 = fast23Shells 60 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast23Shells_correct : ∀ n : Fin 61, weightedShellBall 1 7400 n.val = fast23Shells n := by
  intro n
  fin_cases n
  · exact fast23Shell0
  · exact fast23Shell1
  · exact fast23Shell2
  · exact fast23Shell3
  · exact fast23Shell4
  · exact fast23Shell5
  · exact fast23Shell6
  · exact fast23Shell7
  · exact fast23Shell8
  · exact fast23Shell9
  · exact fast23Shell10
  · exact fast23Shell11
  · exact fast23Shell12
  · exact fast23Shell13
  · exact fast23Shell14
  · exact fast23Shell15
  · exact fast23Shell16
  · exact fast23Shell17
  · exact fast23Shell18
  · exact fast23Shell19
  · exact fast23Shell20
  · exact fast23Shell21
  · exact fast23Shell22
  · exact fast23Shell23
  · exact fast23Shell24
  · exact fast23Shell25
  · exact fast23Shell26
  · exact fast23Shell27
  · exact fast23Shell28
  · exact fast23Shell29
  · exact fast23Shell30
  · exact fast23Shell31
  · exact fast23Shell32
  · exact fast23Shell33
  · exact fast23Shell34
  · exact fast23Shell35
  · exact fast23Shell36
  · exact fast23Shell37
  · exact fast23Shell38
  · exact fast23Shell39
  · exact fast23Shell40
  · exact fast23Shell41
  · exact fast23Shell42
  · exact fast23Shell43
  · exact fast23Shell44
  · exact fast23Shell45
  · exact fast23Shell46
  · exact fast23Shell47
  · exact fast23Shell48
  · exact fast23Shell49
  · exact fast23Shell50
  · exact fast23Shell51
  · exact fast23Shell52
  · exact fast23Shell53
  · exact fast23Shell54
  · exact fast23Shell55
  · exact fast23Shell56
  · exact fast23Shell57
  · exact fast23Shell58
  · exact fast23Shell59
  · exact fast23Shell60

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private def endpointCert23 : endpointGuard 1 1 true := by
  have h := endpointSum_eq_table 1 7400 fast23Shells fast23Shells_correct
  unfold endpointGuard
  rw [show endpointMilli 1 1 true = 7400 by decide, h]
  decide +kernel

end A263979EndpointRuntime
theorem OMA.solution : OMA.R_oeis_a263979_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro i hbounds
  have h (b : Bool) : A263979Quadrature.endpointGuard 1 i b := by
    apply (A263979EndpointRuntime.endpointGuard_agrees 1 i b).mp
    have ih : i=0 ∨ i=1 := by
      have e : i.val = 0 ∨ i.val = 1 := by omega
      rcases e with e|e
      · exact Or.inl (Fin.ext e)
      · exact Or.inr (Fin.ext e)
    rcases ih with rfl|rfl <;> cases b
    · exact A263979EndpointRuntime.endpointCert20
    · exact A263979EndpointRuntime.endpointCert21
    · exact A263979EndpointRuntime.endpointCert22
    · exact A263979EndpointRuntime.endpointCert23
  simpa [A263979Hecke.thetaUpper,A263979Hecke.harmonicTheta,
    A263979Hecke.thetaGeneratorTerm,A263979Known.left,A263979Known.right,
    A263979Known.upperMillis] using A263979Quadrature.sign_at 1 i h
