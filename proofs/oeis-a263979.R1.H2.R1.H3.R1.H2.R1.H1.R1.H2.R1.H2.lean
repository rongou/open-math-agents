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

def fast24Shells : Fin 61 → Ball := ![⟨0,0,0⟩,⟨-3416549048320893658521260046150836143287353454164537274207228904,26133560882246338738301405453224897972841552447276894628306681080,28841740384⟩,⟨3185532792355631747332587524682077489673100776355495202916705088,18444229932808061446301579671423892631267775453979518594154728000,20633725056⟩,⟨0,0,0⟩,⟨281163672296733386328849505257420888763822007912392471952633856,339564656222130895197400890842419142022629610543022948391226368,14714885120⟩,⟨-50141225218094416189573180890741303620219613242999305409194496,-44324193513804830621482999098276525850322146691254309484576928,96861035864⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨12445249533072190545579982895217449264825254589006183809024,6224236232606650546873429708814100936484545845375465766912,10484236288⟩,⟨788032592767328796205808198334310351909120542781077518724,345164608682513310872420448916655055722060866315804538940,25216836084⟩,⟨-80314306589247259791402920214765896337814315160467502592,-31307028538861811054255532461784656476445111622484452608,69508753536⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-145554608882696728136405450152149549668006276984928,-42707076612473433281648316354899839828469679824280,4700659648⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1323083737370729032091384051515831385354907680768,311447434204540842990056064958371484972318720000,7645691904⟩,⟨-52123313988857141383781104090391873797025219256,-11511665478327472256403786024902717016189902448,10436076328⟩,⟨3529560900342061564232219028517504534747174080,734182585041898672697102020556368399491100608,18460239552⟩,⟨0,0,0⟩,⟨-15273076041811377335760012742400195237195776,-2846015117285733640346195656932932306829312,51208278016⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨4919655093842562959475397388324425968,727396884115404854760665471903830428,374678091216⟩,⟨-2170281003384335838577343540363648,-308160699482565050406492011795072,3547081216⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-28887493882507292658233233509576,-3665647378373275860912424952272,939714970944⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1572275516172542787308224512,180338868594164717378863104,6861881344⟩,⟨0,0,0⟩,⟨-2670028219291536731528960,-287811516647299800685952,9180320768⟩,⟨0,0,0⟩,⟨7797763545779473486848,792814385580026489856,16534139904⟩,⟨180688196953496563272,17863711848740613312,8262927928⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-62832883660161024,-5736786518671360,48300654592⟩,⟨2194789192901896,195406306575496,54856700104⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-11755999800,-1410719976,137890962360⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,173935575772⟩,⟨0,0,385891581504⟩,⟨0,0,0⟩,⟨0,0,3876618240⟩,⟨0,0,366546307800⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1045989845888⟩,⟨0,0,0⟩,⟨0,0,0⟩]

end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell0 : weightedShellBall 1 11248 0 = fast24Shells 0 := by decide +kernel

private def fast24Blocks1 : Fin 12 → Ball := ![⟨-9417554918171092286800420175910095873523379496839547622049981208,7975366662327083639635259867018000782695513632016045046294266160,1793⟩,⟨15008993300837901997132644904182069744913661808987658526413569491,-2940879117400948658303590206563900297578769727283147801425434977,1679⟩,⟨-7467277812761610518456816566306991026924935430082199517466513140,235222586411251106925336727205431491293645109993278875750366493,1834⟩,⟨1180825842862905785751757935656271687762064435322898578894149932,1416221715334657924296743786298497954129294458577728078221857352,655⟩,⟨-158489306217504053477475739452814629873884480100962517689284725,-154305824340310689818813348436967825255669524295074429075829538,3327⟩,⟨-637195077839503325691930034215272877116236185438951651305729,1773622871679056457588377066013544584855589516507378987554042,9061⟩,⟨2826589951716034138471275035566598632036588337606035478126,-9424643922481431661559203243750058942051970315582102704745,96259⟩,⟨-142937910733379788886651191542838123740688019173165877,2094784996135283614909368847294333036713969415393971,281460⟩,⟨1359244927893276507617598245284545495466265886668,1818352502240869218287014883193069168108462074,6226154⟩,⟨-15336825658337796669836914629849671392,-65933385995938509109725002436749755854,17460726⟩,⟨385508507800226761719030628,2204660518759421389652495292,1977327224⟩,⟨0,0,5209024924⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell1Block0 : fourCells 1 11248 1 0 = fast24Blocks1 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell1Block1 : fourCells 1 11248 1 1 = fast24Blocks1 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell1Block2 : fourCells 1 11248 1 2 = fast24Blocks1 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell1Block3 : fourCells 1 11248 1 3 = fast24Blocks1 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell1Block4 : fourCells 1 11248 1 4 = fast24Blocks1 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell1Block5 : fourCells 1 11248 1 5 = fast24Blocks1 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell1Block6 : fourCells 1 11248 1 6 = fast24Blocks1 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell1Block7 : fourCells 1 11248 1 7 = fast24Blocks1 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell1Block8 : fourCells 1 11248 1 8 = fast24Blocks1 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell1Block9 : fourCells 1 11248 1 9 = fast24Blocks1 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell1Block10 : fourCells 1 11248 1 10 = fast24Blocks1 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell1Block11 : fourCells 1 11248 1 11 = fast24Blocks1 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell1 : weightedShellBall 1 11248 1 = fast24Shells 1 := by
  apply shell_from_blocks 1 11248 1 fast24Blocks1 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast24Shell1Block0
  · exact fast24Shell1Block1
  · exact fast24Shell1Block2
  · exact fast24Shell1Block3
  · exact fast24Shell1Block4
  · exact fast24Shell1Block5
  · exact fast24Shell1Block6
  · exact fast24Shell1Block7
  · exact fast24Shell1Block8
  · exact fast24Shell1Block9
  · exact fast24Shell1Block10
  · exact fast24Shell1Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast24Blocks2 : Fin 12 → Ball := ![⟨-8574348939525656926780837613229959263282275492851375130442092,330062510754161581496507216185991901256320528332662825800653492,110⟩,⟨65482494203805245940761412740745112327875833129327269234686505,-48504985448035194565708839518546455312788425910995605186208402,90⟩,⟨-7210423894609523833536830330342667728694914841931272500320994,6601100566351951109182116017652896938639211028957484296659717,260⟩,⟨76637163900632572452097640316166329793553124428957792104196,32615454605492739421875557200820316771416373359386443458778,514⟩,⟨-408652743589753877847070152503232779434926560043374112954,-148633269724135614653110027344013729108617945207148693831,4474⟩,⟨-270365477066776118501552047575165482107954905768908,6311913421619530742002678088251424224393694965117664,12741⟩,⟨3530120463772311373358714925865450275553150714,-59966945064017610625691670632086088627248005873,276456⟩,⟨-2947988509066161116159381601784662928,509334450793178050821710359842446818,779939⟩,⟨98250794414180357660939978,-11413472697624333731760738,87956474⟩,⟨0,0,233370896⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell2Block0 : fourCells 1 11248 2 0 = fast24Blocks2 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell2Block1 : fourCells 1 11248 2 1 = fast24Blocks2 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell2Block2 : fourCells 1 11248 2 2 = fast24Blocks2 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell2Block3 : fourCells 1 11248 2 3 = fast24Blocks2 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell2Block4 : fourCells 1 11248 2 4 = fast24Blocks2 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell2Block5 : fourCells 1 11248 2 5 = fast24Blocks2 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell2Block6 : fourCells 1 11248 2 6 = fast24Blocks2 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell2Block7 : fourCells 1 11248 2 7 = fast24Blocks2 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell2Block8 : fourCells 1 11248 2 8 = fast24Blocks2 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell2Block9 : fourCells 1 11248 2 9 = fast24Blocks2 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell2Block10 : fourCells 1 11248 2 10 = fast24Blocks2 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell2Block11 : fourCells 1 11248 2 11 = fast24Blocks2 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell2 : weightedShellBall 1 11248 2 = fast24Shells 2 := by
  apply shell_from_blocks 1 11248 2 fast24Blocks2 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast24Shell2Block0
  · exact fast24Shell2Block1
  · exact fast24Shell2Block2
  · exact fast24Shell2Block3
  · exact fast24Shell2Block4
  · exact fast24Shell2Block5
  · exact fast24Shell2Block6
  · exact fast24Shell2Block7
  · exact fast24Shell2Block8
  · exact fast24Shell2Block9
  · exact fast24Shell2Block10
  · exact fast24Shell2Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell3 : weightedShellBall 1 11248 3 = fast24Shells 3 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast24Blocks4 : Fin 12 → Ball := ![⟨272947947117811808264847670501471882245077936722688931275148,334887001485389664261287674896145286629971730627919255877770,73⟩,⟨1633546413989976542926435787878074497525222863665112899136,-3298544938410612752807923237019392836174358389482309681697,83⟩,⟨-7595082323630832209636984481441508439913060354765883139,17653016996866201333882261745146709390179992616275355835,313⟩,⟨277803180466891469023060796029515544434349718778891,27949092586453169507745952585231644319939968743277,680⟩,⟨-2636855688858340168103808497531671515135795425,-307955055127326939832090847325151057327055329,12464⟩,⟨14990188879482445309686832904552630,131361622786747816885234917658881903,34944⟩,⟨-254206639373720992435997,-4363914527588932674083452,3900962⟩,⟨0,0,10420486⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell4Block0 : fourCells 1 11248 4 0 = fast24Blocks4 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell4Block1 : fourCells 1 11248 4 1 = fast24Blocks4 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell4Block2 : fourCells 1 11248 4 2 = fast24Blocks4 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell4Block3 : fourCells 1 11248 4 3 = fast24Blocks4 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell4Block4 : fourCells 1 11248 4 4 = fast24Blocks4 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell4Block5 : fourCells 1 11248 4 5 = fast24Blocks4 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell4Block6 : fourCells 1 11248 4 6 = fast24Blocks4 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell4Block7 : fourCells 1 11248 4 7 = fast24Blocks4 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell4Block8 : fourCells 1 11248 4 8 = fast24Blocks4 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell4Block9 : fourCells 1 11248 4 9 = fast24Blocks4 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell4Block10 : fourCells 1 11248 4 10 = fast24Blocks4 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell4Block11 : fourCells 1 11248 4 11 = fast24Blocks4 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell4 : weightedShellBall 1 11248 4 = fast24Shells 4 := by
  apply shell_from_blocks 1 11248 4 fast24Blocks4 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast24Shell4Block0
  · exact fast24Shell4Block1
  · exact fast24Shell4Block2
  · exact fast24Shell4Block3
  · exact fast24Shell4Block4
  · exact fast24Shell4Block5
  · exact fast24Shell4Block6
  · exact fast24Shell4Block7
  · exact fast24Shell4Block8
  · exact fast24Shell4Block9
  · exact fast24Shell4Block10
  · exact fast24Shell4Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast24Blocks5 : Fin 12 → Ball := ![⟨11884046947189849065190108710288139094424495886910536688457,10538682854337962663945499446481032088231113934659243186059,73⟩,⟨9041975199377709875424817259930642987990645551026396608,-25381721282364365971244909566185439868705396024099174943,86⟩,⟨-8937090679245419717746475764864613024682678585414880,27499250373204570215326289745971993035143541855363949,366⟩,⟨17964856637520998519515124230025223560988866637,677127349910862904577679916182708729031738155,820⟩,⟨-7352316644216846780411050048573170796300,-510367657258679951020594366390255313619,22940⟩,⟨98799562685664389172052104,678021318737156964718765283,63706⟩,⟨-3439069925170,-42188675427176,16383905⟩,⟨0,0,6502733⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell5Block0 : fourCells 1 11248 5 0 = fast24Blocks5 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell5Block1 : fourCells 1 11248 5 1 = fast24Blocks5 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell5Block2 : fourCells 1 11248 5 2 = fast24Blocks5 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell5Block3 : fourCells 1 11248 5 3 = fast24Blocks5 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell5Block4 : fourCells 1 11248 5 4 = fast24Blocks5 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell5Block5 : fourCells 1 11248 5 5 = fast24Blocks5 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell5Block6 : fourCells 1 11248 5 6 = fast24Blocks5 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell5Block7 : fourCells 1 11248 5 7 = fast24Blocks5 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell5Block8 : fourCells 1 11248 5 8 = fast24Blocks5 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell5Block9 : fourCells 1 11248 5 9 = fast24Blocks5 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell5Block10 : fourCells 1 11248 5 10 = fast24Blocks5 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell5Block11 : fourCells 1 11248 5 11 = fast24Blocks5 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell5 : weightedShellBall 1 11248 5 = fast24Shells 5 := by
  apply shell_from_blocks 1 11248 5 fast24Blocks5 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast24Shell5Block0
  · exact fast24Shell5Block1
  · exact fast24Shell5Block2
  · exact fast24Shell5Block3
  · exact fast24Shell5Block4
  · exact fast24Shell5Block5
  · exact fast24Shell5Block6
  · exact fast24Shell5Block7
  · exact fast24Shell5Block8
  · exact fast24Shell5Block9
  · exact fast24Shell5Block10
  · exact fast24Shell5Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell6 : weightedShellBall 1 11248 6 = fast24Shells 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell7 : weightedShellBall 1 11248 7 = fast24Shells 7 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast24Blocks8 : Fin 12 → Ball := ![⟨759595811602381041622697380228757277454518055907867455,379909416959505869576233996990356176352565675753390222,77⟩,⟨1938239199596916754210175047757842902621127780277,-12186081007309975458610332386287761415163255534336,93⟩,⟨-20279946066038470619978963142664502951480823,115559701317120321933149565445853397168630393,680⟩,⟨5833883098291507934250781388071809,-327977340258941056537352744061905,1678⟩,⟨-193186483949912686216757,139881139024460355519,173071⟩,⟨0,0,464308⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell8Block0 : fourCells 1 11248 8 0 = fast24Blocks8 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell8Block1 : fourCells 1 11248 8 1 = fast24Blocks8 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell8Block2 : fourCells 1 11248 8 2 = fast24Blocks8 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell8Block3 : fourCells 1 11248 8 3 = fast24Blocks8 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell8Block4 : fourCells 1 11248 8 4 = fast24Blocks8 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell8Block5 : fourCells 1 11248 8 5 = fast24Blocks8 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell8Block6 : fourCells 1 11248 8 6 = fast24Blocks8 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell8Block7 : fourCells 1 11248 8 7 = fast24Blocks8 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell8Block8 : fourCells 1 11248 8 8 = fast24Blocks8 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell8Block9 : fourCells 1 11248 8 9 = fast24Blocks8 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell8Block10 : fourCells 1 11248 8 10 = fast24Blocks8 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell8Block11 : fourCells 1 11248 8 11 = fast24Blocks8 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell8 : weightedShellBall 1 11248 8 = fast24Shells 8 := by
  apply shell_from_blocks 1 11248 8 fast24Blocks8 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast24Shell8Block0
  · exact fast24Shell8Block1
  · exact fast24Shell8Block2
  · exact fast24Shell8Block3
  · exact fast24Shell8Block4
  · exact fast24Shell8Block5
  · exact fast24Shell8Block6
  · exact fast24Shell8Block7
  · exact fast24Shell8Block8
  · exact fast24Shell8Block9
  · exact fast24Shell8Block10
  · exact fast24Shell8Block11

private def fast24Blocks9 : Fin 12 → Ball := ![⟨30027140523324034335481710593552041029576617366867506,13152231835567616928653666351635567749409075903468921,78⟩,⟨12074148862553449199065603857798736019632012070,-97683857878820505612085752675355095525044223630,98⟩,⟨-28574521692788218384265776236353615030239,192156072328292853227222451397012788899723,880⟩,⟨416828330270910109269488352158,-30669001325960294172086223001,2215⟩,⟨-597259453848383574,8123498177287122,352423⟩,⟨0,0,605167⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell9Block0 : fourCells 1 11248 9 0 = fast24Blocks9 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell9Block1 : fourCells 1 11248 9 1 = fast24Blocks9 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell9Block2 : fourCells 1 11248 9 2 = fast24Blocks9 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell9Block3 : fourCells 1 11248 9 3 = fast24Blocks9 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell9Block4 : fourCells 1 11248 9 4 = fast24Blocks9 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell9Block5 : fourCells 1 11248 9 5 = fast24Blocks9 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell9Block6 : fourCells 1 11248 9 6 = fast24Blocks9 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell9Block7 : fourCells 1 11248 9 7 = fast24Blocks9 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell9Block8 : fourCells 1 11248 9 8 = fast24Blocks9 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell9Block9 : fourCells 1 11248 9 9 = fast24Blocks9 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell9Block10 : fourCells 1 11248 9 10 = fast24Blocks9 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell9Block11 : fourCells 1 11248 9 11 = fast24Blocks9 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell9 : weightedShellBall 1 11248 9 = fast24Shells 9 := by
  apply shell_from_blocks 1 11248 9 fast24Blocks9 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast24Shell9Block0
  · exact fast24Shell9Block1
  · exact fast24Shell9Block2
  · exact fast24Shell9Block3
  · exact fast24Shell9Block4
  · exact fast24Shell9Block5
  · exact fast24Shell9Block6
  · exact fast24Shell9Block7
  · exact fast24Shell9Block8
  · exact fast24Shell9Block9
  · exact fast24Shell9Block10
  · exact fast24Shell9Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast24Blocks10 : Fin 12 → Ball := ![⟨1190617609970902014416588421461921932523864450045861,464111152316568122622782893036718010223238783156020,80⟩,⟨75472202195098668582554364833187695755791057,-790912986289100710749106106910970283514305659,100⟩,⟨-41178926385470277330070754692390378982,323097903679940980326421336005644815663,1158⟩,⟨30165898267358426119282130,-2638275986011723911318973,2968⟩,⟨-1870145003534,44657141867,726172⟩,⟨0,0,299953⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell10Block0 : fourCells 1 11248 10 0 = fast24Blocks10 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell10Block1 : fourCells 1 11248 10 1 = fast24Blocks10 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell10Block2 : fourCells 1 11248 10 2 = fast24Blocks10 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell10Block3 : fourCells 1 11248 10 3 = fast24Blocks10 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell10Block4 : fourCells 1 11248 10 4 = fast24Blocks10 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell10Block5 : fourCells 1 11248 10 5 = fast24Blocks10 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell10Block6 : fourCells 1 11248 10 6 = fast24Blocks10 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell10Block7 : fourCells 1 11248 10 7 = fast24Blocks10 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell10Block8 : fourCells 1 11248 10 8 = fast24Blocks10 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell10Block9 : fourCells 1 11248 10 9 = fast24Blocks10 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell10Block10 : fourCells 1 11248 10 10 = fast24Blocks10 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell10Block11 : fourCells 1 11248 10 11 = fast24Blocks10 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell10 : weightedShellBall 1 11248 10 = fast24Shells 10 := by
  apply shell_from_blocks 1 11248 10 fast24Blocks10 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast24Shell10Block0
  · exact fast24Shell10Block1
  · exact fast24Shell10Block2
  · exact fast24Shell10Block3
  · exact fast24Shell10Block4
  · exact fast24Shell10Block5
  · exact fast24Shell10Block6
  · exact fast24Shell10Block7
  · exact fast24Shell10Block8
  · exact fast24Shell10Block9
  · exact fast24Shell10Block10
  · exact fast24Shell10Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell11 : weightedShellBall 1 11248 11 = fast24Shells 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell12 : weightedShellBall 1 11248 12 = fast24Shells 12 := by decide +kernel

private def fast24Blocks13 : Fin 12 → Ball := ![⟨76126887474509742727959116649393389978711191040,22336337580716034932964830207243022366000361888,88⟩,⟨16440429026864664490164429307907349651,-440301060982941431001854633308103938480,117⟩,⟨-135364863695964970672284705922,1615692247423743327739479509708,2914⟩,⟨12090690368675,-1405916895551,7626⟩,⟨0,0,2447759⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell13Block0 : fourCells 1 11248 13 0 = fast24Blocks13 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell13Block1 : fourCells 1 11248 13 1 = fast24Blocks13 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell13Block2 : fourCells 1 11248 13 2 = fast24Blocks13 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell13Block3 : fourCells 1 11248 13 3 = fast24Blocks13 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell13Block4 : fourCells 1 11248 13 4 = fast24Blocks13 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell13Block5 : fourCells 1 11248 13 5 = fast24Blocks13 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell13Block6 : fourCells 1 11248 13 6 = fast24Blocks13 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell13Block7 : fourCells 1 11248 13 7 = fast24Blocks13 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell13Block8 : fourCells 1 11248 13 8 = fast24Blocks13 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell13Block9 : fourCells 1 11248 13 9 = fast24Blocks13 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell13Block10 : fourCells 1 11248 13 10 = fast24Blocks13 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell13Block11 : fourCells 1 11248 13 11 = fast24Blocks13 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell13 : weightedShellBall 1 11248 13 = fast24Shells 13 := by
  apply shell_from_blocks 1 11248 13 fast24Blocks13 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast24Shell13Block0
  · exact fast24Shell13Block1
  · exact fast24Shell13Block2
  · exact fast24Shell13Block3
  · exact fast24Shell13Block4
  · exact fast24Shell13Block5
  · exact fast24Shell13Block6
  · exact fast24Shell13Block7
  · exact fast24Shell13Block8
  · exact fast24Shell13Block9
  · exact fast24Shell13Block10
  · exact fast24Shell13Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell14 : weightedShellBall 1 11248 14 = fast24Shells 14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell15 : weightedShellBall 1 11248 15 = fast24Shells 15 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast24Blocks16 : Fin 12 → Ball := ![⟨5047163915140689481331338953413907058848277,1188077675904214595387075526158801572632286,100⟩,⟨336184300950816911543334569567,-258230544682800186721540650801971,143⟩,⟨-484153886274271305922,8523980624886161346560,8002⟩,⟨0,0,20921⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell16Block0 : fourCells 1 11248 16 0 = fast24Blocks16 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell16Block1 : fourCells 1 11248 16 1 = fast24Blocks16 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell16Block2 : fourCells 1 11248 16 2 = fast24Blocks16 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell16Block3 : fourCells 1 11248 16 3 = fast24Blocks16 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell16Block4 : fourCells 1 11248 16 4 = fast24Blocks16 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell16Block5 : fourCells 1 11248 16 5 = fast24Blocks16 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell16Block6 : fourCells 1 11248 16 6 = fast24Blocks16 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell16Block7 : fourCells 1 11248 16 7 = fast24Blocks16 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell16Block8 : fourCells 1 11248 16 8 = fast24Blocks16 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell16Block9 : fourCells 1 11248 16 9 = fast24Blocks16 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell16Block10 : fourCells 1 11248 16 10 = fast24Blocks16 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell16Block11 : fourCells 1 11248 16 11 = fast24Blocks16 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell16 : weightedShellBall 1 11248 16 = fast24Shells 16 := by
  apply shell_from_blocks 1 11248 16 fast24Blocks16 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast24Shell16Block0
  · exact fast24Shell16Block1
  · exact fast24Shell16Block2
  · exact fast24Shell16Block3
  · exact fast24Shell16Block4
  · exact fast24Shell16Block5
  · exact fast24Shell16Block6
  · exact fast24Shell16Block7
  · exact fast24Shell16Block8
  · exact fast24Shell16Block9
  · exact fast24Shell16Block10
  · exact fast24Shell16Block11

private def fast24Blocks17 : Fin 12 → Ball := ![⟨205669820657460308656015122436651259634391,45423093685406592557509922642880714336090,107⟩,⟨-17123171225144894617308560447,-2180037677305398781402050241882,155⟩,⟨-747727362268740911,14967066670571267506,11345⟩,⟨0,0,29572⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell17Block0 : fourCells 1 11248 17 0 = fast24Blocks17 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell17Block1 : fourCells 1 11248 17 1 = fast24Blocks17 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell17Block2 : fourCells 1 11248 17 2 = fast24Blocks17 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell17Block3 : fourCells 1 11248 17 3 = fast24Blocks17 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell17Block4 : fourCells 1 11248 17 4 = fast24Blocks17 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell17Block5 : fourCells 1 11248 17 5 = fast24Blocks17 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell17Block6 : fourCells 1 11248 17 6 = fast24Blocks17 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell17Block7 : fourCells 1 11248 17 7 = fast24Blocks17 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell17Block8 : fourCells 1 11248 17 8 = fast24Blocks17 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell17Block9 : fourCells 1 11248 17 9 = fast24Blocks17 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell17Block10 : fourCells 1 11248 17 10 = fast24Blocks17 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell17Block11 : fourCells 1 11248 17 11 = fast24Blocks17 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell17 : weightedShellBall 1 11248 17 = fast24Shells 17 := by
  apply shell_from_blocks 1 11248 17 fast24Blocks17 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast24Shell17Block0
  · exact fast24Shell17Block1
  · exact fast24Shell17Block2
  · exact fast24Shell17Block3
  · exact fast24Shell17Block4
  · exact fast24Shell17Block5
  · exact fast24Shell17Block6
  · exact fast24Shell17Block7
  · exact fast24Shell17Block8
  · exact fast24Shell17Block9
  · exact fast24Shell17Block10
  · exact fast24Shell17Block11

private def fast24Blocks18 : Fin 12 → Ball := ![⟨8405637718007414841705426723859859556938,1748453420423844031347370205628770538338,113⟩,⟨-295204283017043197167983157,-18468820115538771150996898685,170⟩,⟨-1157482382420386,26372440875383674,16157⟩,⟨0,0,27523⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell18Block0 : fourCells 1 11248 18 0 = fast24Blocks18 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell18Block1 : fourCells 1 11248 18 1 = fast24Blocks18 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell18Block2 : fourCells 1 11248 18 2 = fast24Blocks18 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell18Block3 : fourCells 1 11248 18 3 = fast24Blocks18 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell18Block4 : fourCells 1 11248 18 4 = fast24Blocks18 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell18Block5 : fourCells 1 11248 18 5 = fast24Blocks18 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell18Block6 : fourCells 1 11248 18 6 = fast24Blocks18 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell18Block7 : fourCells 1 11248 18 7 = fast24Blocks18 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell18Block8 : fourCells 1 11248 18 8 = fast24Blocks18 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell18Block9 : fourCells 1 11248 18 9 = fast24Blocks18 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell18Block10 : fourCells 1 11248 18 10 = fast24Blocks18 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell18Block11 : fourCells 1 11248 18 11 = fast24Blocks18 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell18 : weightedShellBall 1 11248 18 = fast24Shells 18 := by
  apply shell_from_blocks 1 11248 18 fast24Blocks18 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast24Shell18Block0
  · exact fast24Shell18Block1
  · exact fast24Shell18Block2
  · exact fast24Shell18Block3
  · exact fast24Shell18Block4
  · exact fast24Shell18Block5
  · exact fast24Shell18Block6
  · exact fast24Shell18Block7
  · exact fast24Shell18Block8
  · exact fast24Shell18Block9
  · exact fast24Shell18Block10
  · exact fast24Shell18Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell19 : weightedShellBall 1 11248 19 = fast24Shells 19 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast24Blocks20 : Fin 12 → Ball := ![⟨14150961406149397695344175381876372764,2636918062595596910984774372309640412,130⟩,⟨-39840075544028293462934,-1337652777391441441240131,208⟩,⟨-2776277324,82626444791,33139⟩,⟨0,0,13969⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell20Block0 : fourCells 1 11248 20 0 = fast24Blocks20 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell20Block1 : fourCells 1 11248 20 1 = fast24Blocks20 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell20Block2 : fourCells 1 11248 20 2 = fast24Blocks20 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell20Block3 : fourCells 1 11248 20 3 = fast24Blocks20 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell20Block4 : fourCells 1 11248 20 4 = fast24Blocks20 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell20Block5 : fourCells 1 11248 20 5 = fast24Blocks20 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell20Block6 : fourCells 1 11248 20 6 = fast24Blocks20 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell20Block7 : fourCells 1 11248 20 7 = fast24Blocks20 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell20Block8 : fourCells 1 11248 20 8 = fast24Blocks20 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell20Block9 : fourCells 1 11248 20 9 = fast24Blocks20 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell20Block10 : fourCells 1 11248 20 10 = fast24Blocks20 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell20Block11 : fourCells 1 11248 20 11 = fast24Blocks20 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell20 : weightedShellBall 1 11248 20 = fast24Shells 20 := by
  apply shell_from_blocks 1 11248 20 fast24Blocks20 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast24Shell20Block0
  · exact fast24Shell20Block1
  · exact fast24Shell20Block2
  · exact fast24Shell20Block3
  · exact fast24Shell20Block4
  · exact fast24Shell20Block5
  · exact fast24Shell20Block6
  · exact fast24Shell20Block7
  · exact fast24Shell20Block8
  · exact fast24Shell20Block9
  · exact fast24Shell20Block10
  · exact fast24Shell20Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell21 : weightedShellBall 1 11248 21 = fast24Shells 21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell22 : weightedShellBall 1 11248 22 = fast24Shells 22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell23 : weightedShellBall 1 11248 23 = fast24Shells 23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell24 : weightedShellBall 1 11248 24 = fast24Shells 24 := by decide +kernel

private def fast24Blocks25 : Fin 12 → Ball := ![⟨1707523450189771553878410496006,252466324067427273862077888048,212⟩,⟨-3395551002994,-62234879480771,381⟩,⟨0,0,129451⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell25Block0 : fourCells 1 11248 25 0 = fast24Blocks25 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell25Block1 : fourCells 1 11248 25 1 = fast24Blocks25 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell25Block2 : fourCells 1 11248 25 2 = fast24Blocks25 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell25Block3 : fourCells 1 11248 25 3 = fast24Blocks25 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell25Block4 : fourCells 1 11248 25 4 = fast24Blocks25 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell25Block5 : fourCells 1 11248 25 5 = fast24Blocks25 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell25Block6 : fourCells 1 11248 25 6 = fast24Blocks25 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell25Block7 : fourCells 1 11248 25 7 = fast24Blocks25 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell25Block8 : fourCells 1 11248 25 8 = fast24Blocks25 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell25Block9 : fourCells 1 11248 25 9 = fast24Blocks25 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell25Block10 : fourCells 1 11248 25 10 = fast24Blocks25 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell25Block11 : fourCells 1 11248 25 11 = fast24Blocks25 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell25 : weightedShellBall 1 11248 25 = fast24Shells 25 := by
  apply shell_from_blocks 1 11248 25 fast24Blocks25 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast24Shell25Block0
  · exact fast24Shell25Block1
  · exact fast24Shell25Block2
  · exact fast24Shell25Block3
  · exact fast24Shell25Block4
  · exact fast24Shell25Block5
  · exact fast24Shell25Block6
  · exact fast24Shell25Block7
  · exact fast24Shell25Block8
  · exact fast24Shell25Block9
  · exact fast24Shell25Block10
  · exact fast24Shell25Block11

private def fast24Blocks26 : Fin 12 → Ball := ![⟨70942762924435664210780689776,10073244622207278596860143604,238⟩,⟨-31343466307,-537024499913,437⟩,⟨0,0,115273⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell26Block0 : fourCells 1 11248 26 0 = fast24Blocks26 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell26Block1 : fourCells 1 11248 26 1 = fast24Blocks26 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell26Block2 : fourCells 1 11248 26 2 = fast24Blocks26 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell26Block3 : fourCells 1 11248 26 3 = fast24Blocks26 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell26Block4 : fourCells 1 11248 26 4 = fast24Blocks26 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell26Block5 : fourCells 1 11248 26 5 = fast24Blocks26 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell26Block6 : fourCells 1 11248 26 6 = fast24Blocks26 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell26Block7 : fourCells 1 11248 26 7 = fast24Blocks26 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell26Block8 : fourCells 1 11248 26 8 = fast24Blocks26 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell26Block9 : fourCells 1 11248 26 9 = fast24Blocks26 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell26Block10 : fourCells 1 11248 26 10 = fast24Blocks26 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell26Block11 : fourCells 1 11248 26 11 = fast24Blocks26 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell26 : weightedShellBall 1 11248 26 = fast24Shells 26 := by
  apply shell_from_blocks 1 11248 26 fast24Blocks26 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast24Shell26Block0
  · exact fast24Shell26Block1
  · exact fast24Shell26Block2
  · exact fast24Shell26Block3
  · exact fast24Shell26Block4
  · exact fast24Shell26Block5
  · exact fast24Shell26Block6
  · exact fast24Shell26Block7
  · exact fast24Shell26Block8
  · exact fast24Shell26Block9
  · exact fast24Shell26Block10
  · exact fast24Shell26Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell27 : weightedShellBall 1 11248 27 = fast24Shells 27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell28 : weightedShellBall 1 11248 28 = fast24Shells 28 := by decide +kernel

private def fast24Blocks29 : Fin 12 → Ball := ![⟨5129761713085470888406007,650935579657118905526161,353⟩,⟨-23744,-348075,682⟩,⟨0,0,165837⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell29Block0 : fourCells 1 11248 29 0 = fast24Blocks29 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell29Block1 : fourCells 1 11248 29 1 = fast24Blocks29 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell29Block2 : fourCells 1 11248 29 2 = fast24Blocks29 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell29Block3 : fourCells 1 11248 29 3 = fast24Blocks29 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell29Block4 : fourCells 1 11248 29 4 = fast24Blocks29 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell29Block5 : fourCells 1 11248 29 5 = fast24Blocks29 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell29Block6 : fourCells 1 11248 29 6 = fast24Blocks29 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell29Block7 : fourCells 1 11248 29 7 = fast24Blocks29 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell29Block8 : fourCells 1 11248 29 8 = fast24Blocks29 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell29Block9 : fourCells 1 11248 29 9 = fast24Blocks29 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell29Block10 : fourCells 1 11248 29 10 = fast24Blocks29 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell29Block11 : fourCells 1 11248 29 11 = fast24Blocks29 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell29 : weightedShellBall 1 11248 29 = fast24Shells 29 := by
  apply shell_from_blocks 1 11248 29 fast24Blocks29 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast24Shell29Block0
  · exact fast24Shell29Block1
  · exact fast24Shell29Block2
  · exact fast24Shell29Block3
  · exact fast24Shell29Block4
  · exact fast24Shell29Block5
  · exact fast24Shell29Block6
  · exact fast24Shell29Block7
  · exact fast24Shell29Block8
  · exact fast24Shell29Block9
  · exact fast24Shell29Block10
  · exact fast24Shell29Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell30 : weightedShellBall 1 11248 30 = fast24Shells 30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell31 : weightedShellBall 1 11248 31 = fast24Shells 31 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast24Blocks32 : Fin 12 → Ball := ![⟨374859694522033402278,42996136807004145951,545⟩,⟨0,0,1091⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell32Block0 : fourCells 1 11248 32 0 = fast24Blocks32 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell32Block1 : fourCells 1 11248 32 1 = fast24Blocks32 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell32Block2 : fourCells 1 11248 32 2 = fast24Blocks32 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell32Block3 : fourCells 1 11248 32 3 = fast24Blocks32 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell32Block4 : fourCells 1 11248 32 4 = fast24Blocks32 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell32Block5 : fourCells 1 11248 32 5 = fast24Blocks32 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell32Block6 : fourCells 1 11248 32 6 = fast24Blocks32 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell32Block7 : fourCells 1 11248 32 7 = fast24Blocks32 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell32Block8 : fourCells 1 11248 32 8 = fast24Blocks32 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell32Block9 : fourCells 1 11248 32 9 = fast24Blocks32 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell32Block10 : fourCells 1 11248 32 10 = fast24Blocks32 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell32Block11 : fourCells 1 11248 32 11 = fast24Blocks32 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell32 : weightedShellBall 1 11248 32 = fast24Shells 32 := by
  apply shell_from_blocks 1 11248 32 fast24Blocks32 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast24Shell32Block0
  · exact fast24Shell32Block1
  · exact fast24Shell32Block2
  · exact fast24Shell32Block3
  · exact fast24Shell32Block4
  · exact fast24Shell32Block5
  · exact fast24Shell32Block6
  · exact fast24Shell32Block7
  · exact fast24Shell32Block8
  · exact fast24Shell32Block9
  · exact fast24Shell32Block10
  · exact fast24Shell32Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell33 : weightedShellBall 1 11248 33 = fast24Shells 33 := by decide +kernel

private def fast24Blocks34 : Fin 12 → Ball := ![⟨658467611452859330,70978486499164421,748⟩,⟨0,0,1516⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell34Block0 : fourCells 1 11248 34 0 = fast24Blocks34 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell34Block1 : fourCells 1 11248 34 1 = fast24Blocks34 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell34Block2 : fourCells 1 11248 34 2 = fast24Blocks34 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell34Block3 : fourCells 1 11248 34 3 = fast24Blocks34 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell34Block4 : fourCells 1 11248 34 4 = fast24Blocks34 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell34Block5 : fourCells 1 11248 34 5 = fast24Blocks34 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell34Block6 : fourCells 1 11248 34 6 = fast24Blocks34 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell34Block7 : fourCells 1 11248 34 7 = fast24Blocks34 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell34Block8 : fourCells 1 11248 34 8 = fast24Blocks34 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell34Block9 : fourCells 1 11248 34 9 = fast24Blocks34 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell34Block10 : fourCells 1 11248 34 10 = fast24Blocks34 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell34Block11 : fourCells 1 11248 34 11 = fast24Blocks34 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell34 : weightedShellBall 1 11248 34 = fast24Shells 34 := by
  apply shell_from_blocks 1 11248 34 fast24Blocks34 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast24Shell34Block0
  · exact fast24Shell34Block1
  · exact fast24Shell34Block2
  · exact fast24Shell34Block3
  · exact fast24Shell34Block4
  · exact fast24Shell34Block5
  · exact fast24Shell34Block6
  · exact fast24Shell34Block7
  · exact fast24Shell34Block8
  · exact fast24Shell34Block9
  · exact fast24Shell34Block10
  · exact fast24Shell34Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell35 : weightedShellBall 1 11248 35 = fast24Shells 35 := by decide +kernel

private def fast24Blocks36 : Fin 12 → Ball := ![⟨1160646770717157,118005303828379,1034⟩,⟨0,0,1427⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell36Block0 : fourCells 1 11248 36 0 = fast24Blocks36 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell36Block1 : fourCells 1 11248 36 1 = fast24Blocks36 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell36Block2 : fourCells 1 11248 36 2 = fast24Blocks36 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell36Block3 : fourCells 1 11248 36 3 = fast24Blocks36 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell36Block4 : fourCells 1 11248 36 4 = fast24Blocks36 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell36Block5 : fourCells 1 11248 36 5 = fast24Blocks36 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell36Block6 : fourCells 1 11248 36 6 = fast24Blocks36 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell36Block7 : fourCells 1 11248 36 7 = fast24Blocks36 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell36Block8 : fourCells 1 11248 36 8 = fast24Blocks36 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell36Block9 : fourCells 1 11248 36 9 = fast24Blocks36 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell36Block10 : fourCells 1 11248 36 10 = fast24Blocks36 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell36Block11 : fourCells 1 11248 36 11 = fast24Blocks36 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell36 : weightedShellBall 1 11248 36 = fast24Shells 36 := by
  apply shell_from_blocks 1 11248 36 fast24Blocks36 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast24Shell36Block0
  · exact fast24Shell36Block1
  · exact fast24Shell36Block2
  · exact fast24Shell36Block3
  · exact fast24Shell36Block4
  · exact fast24Shell36Block5
  · exact fast24Shell36Block6
  · exact fast24Shell36Block7
  · exact fast24Shell36Block8
  · exact fast24Shell36Block9
  · exact fast24Shell36Block10
  · exact fast24Shell36Block11

private def fast24Blocks37 : Fin 12 → Ball := ![⟨48786020030169,4823222649624,1221⟩,⟨0,0,1010⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell37Block0 : fourCells 1 11248 37 0 = fast24Blocks37 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell37Block1 : fourCells 1 11248 37 1 = fast24Blocks37 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell37Block2 : fourCells 1 11248 37 2 = fast24Blocks37 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell37Block3 : fourCells 1 11248 37 3 = fast24Blocks37 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell37Block4 : fourCells 1 11248 37 4 = fast24Blocks37 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell37Block5 : fourCells 1 11248 37 5 = fast24Blocks37 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell37Block6 : fourCells 1 11248 37 6 = fast24Blocks37 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell37Block7 : fourCells 1 11248 37 7 = fast24Blocks37 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell37Block8 : fourCells 1 11248 37 8 = fast24Blocks37 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell37Block9 : fourCells 1 11248 37 9 = fast24Blocks37 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell37Block10 : fourCells 1 11248 37 10 = fast24Blocks37 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell37Block11 : fourCells 1 11248 37 11 = fast24Blocks37 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell37 : weightedShellBall 1 11248 37 = fast24Shells 37 := by
  apply shell_from_blocks 1 11248 37 fast24Blocks37 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast24Shell37Block0
  · exact fast24Shell37Block1
  · exact fast24Shell37Block2
  · exact fast24Shell37Block3
  · exact fast24Shell37Block4
  · exact fast24Shell37Block5
  · exact fast24Shell37Block6
  · exact fast24Shell37Block7
  · exact fast24Shell37Block8
  · exact fast24Shell37Block9
  · exact fast24Shell37Block10
  · exact fast24Shell37Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell38 : weightedShellBall 1 11248 38 = fast24Shells 38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell39 : weightedShellBall 1 11248 39 = fast24Shells 39 := by decide +kernel

private def fast24Blocks40 : Fin 12 → Ball := ![⟨3638534034,332206510,2049⟩,⟨0,0,748⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell40Block0 : fourCells 1 11248 40 0 = fast24Blocks40 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell40Block1 : fourCells 1 11248 40 1 = fast24Blocks40 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell40Block2 : fourCells 1 11248 40 2 = fast24Blocks40 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell40Block3 : fourCells 1 11248 40 3 = fast24Blocks40 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell40Block4 : fourCells 1 11248 40 4 = fast24Blocks40 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell40Block5 : fourCells 1 11248 40 5 = fast24Blocks40 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell40Block6 : fourCells 1 11248 40 6 = fast24Blocks40 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell40Block7 : fourCells 1 11248 40 7 = fast24Blocks40 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell40Block8 : fourCells 1 11248 40 8 = fast24Blocks40 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell40Block9 : fourCells 1 11248 40 9 = fast24Blocks40 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell40Block10 : fourCells 1 11248 40 10 = fast24Blocks40 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell40Block11 : fourCells 1 11248 40 11 = fast24Blocks40 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell40 : weightedShellBall 1 11248 40 = fast24Shells 40 := by
  apply shell_from_blocks 1 11248 40 fast24Blocks40 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast24Shell40Block0
  · exact fast24Shell40Block1
  · exact fast24Shell40Block2
  · exact fast24Shell40Block3
  · exact fast24Shell40Block4
  · exact fast24Shell40Block5
  · exact fast24Shell40Block6
  · exact fast24Shell40Block7
  · exact fast24Shell40Block8
  · exact fast24Shell40Block9
  · exact fast24Shell40Block10
  · exact fast24Shell40Block11

private def fast24Blocks41 : Fin 12 → Ball := ![⟨153356417,13653617,2441⟩,⟨0,0,1392⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell41Block0 : fourCells 1 11248 41 0 = fast24Blocks41 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell41Block1 : fourCells 1 11248 41 1 = fast24Blocks41 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell41Block2 : fourCells 1 11248 41 2 = fast24Blocks41 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell41Block3 : fourCells 1 11248 41 3 = fast24Blocks41 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell41Block4 : fourCells 1 11248 41 4 = fast24Blocks41 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell41Block5 : fourCells 1 11248 41 5 = fast24Blocks41 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell41Block6 : fourCells 1 11248 41 6 = fast24Blocks41 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell41Block7 : fourCells 1 11248 41 7 = fast24Blocks41 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell41Block8 : fourCells 1 11248 41 8 = fast24Blocks41 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell41Block9 : fourCells 1 11248 41 9 = fast24Blocks41 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell41Block10 : fourCells 1 11248 41 10 = fast24Blocks41 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell41Block11 : fourCells 1 11248 41 11 = fast24Blocks41 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell41 : weightedShellBall 1 11248 41 = fast24Shells 41 := by
  apply shell_from_blocks 1 11248 41 fast24Blocks41 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast24Shell41Block0
  · exact fast24Shell41Block1
  · exact fast24Shell41Block2
  · exact fast24Shell41Block3
  · exact fast24Shell41Block4
  · exact fast24Shell41Block5
  · exact fast24Shell41Block6
  · exact fast24Shell41Block7
  · exact fast24Shell41Block8
  · exact fast24Shell41Block9
  · exact fast24Shell41Block10
  · exact fast24Shell41Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell42 : weightedShellBall 1 11248 42 = fast24Shells 42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell43 : weightedShellBall 1 11248 43 = fast24Shells 43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell44 : weightedShellBall 1 11248 44 = fast24Shells 44 := by decide +kernel

private def fast24Blocks45 : Fin 12 → Ball := ![⟨425,51,4985⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell45Block0 : fourCells 1 11248 45 0 = fast24Blocks45 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell45Block1 : fourCells 1 11248 45 1 = fast24Blocks45 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell45Block2 : fourCells 1 11248 45 2 = fast24Blocks45 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell45Block3 : fourCells 1 11248 45 3 = fast24Blocks45 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell45Block4 : fourCells 1 11248 45 4 = fast24Blocks45 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell45Block5 : fourCells 1 11248 45 5 = fast24Blocks45 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell45Block6 : fourCells 1 11248 45 6 = fast24Blocks45 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell45Block7 : fourCells 1 11248 45 7 = fast24Blocks45 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell45Block8 : fourCells 1 11248 45 8 = fast24Blocks45 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell45Block9 : fourCells 1 11248 45 9 = fast24Blocks45 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell45Block10 : fourCells 1 11248 45 10 = fast24Blocks45 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell45Block11 : fourCells 1 11248 45 11 = fast24Blocks45 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell45 : weightedShellBall 1 11248 45 = fast24Shells 45 := by
  apply shell_from_blocks 1 11248 45 fast24Blocks45 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast24Shell45Block0
  · exact fast24Shell45Block1
  · exact fast24Shell45Block2
  · exact fast24Shell45Block3
  · exact fast24Shell45Block4
  · exact fast24Shell45Block5
  · exact fast24Shell45Block6
  · exact fast24Shell45Block7
  · exact fast24Shell45Block8
  · exact fast24Shell45Block9
  · exact fast24Shell45Block10
  · exact fast24Shell45Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell46 : weightedShellBall 1 11248 46 = fast24Shells 46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell47 : weightedShellBall 1 11248 47 = fast24Shells 47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell48 : weightedShellBall 1 11248 48 = fast24Shells 48 := by decide +kernel

private def fast24Blocks49 : Fin 12 → Ball := ![⟨0,0,7543⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell49Block0 : fourCells 1 11248 49 0 = fast24Blocks49 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell49Block1 : fourCells 1 11248 49 1 = fast24Blocks49 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell49Block2 : fourCells 1 11248 49 2 = fast24Blocks49 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell49Block3 : fourCells 1 11248 49 3 = fast24Blocks49 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell49Block4 : fourCells 1 11248 49 4 = fast24Blocks49 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell49Block5 : fourCells 1 11248 49 5 = fast24Blocks49 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell49Block6 : fourCells 1 11248 49 6 = fast24Blocks49 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell49Block7 : fourCells 1 11248 49 7 = fast24Blocks49 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell49Block8 : fourCells 1 11248 49 8 = fast24Blocks49 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell49Block9 : fourCells 1 11248 49 9 = fast24Blocks49 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell49Block10 : fourCells 1 11248 49 10 = fast24Blocks49 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell49Block11 : fourCells 1 11248 49 11 = fast24Blocks49 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell49 : weightedShellBall 1 11248 49 = fast24Shells 49 := by
  apply shell_from_blocks 1 11248 49 fast24Blocks49 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast24Shell49Block0
  · exact fast24Shell49Block1
  · exact fast24Shell49Block2
  · exact fast24Shell49Block3
  · exact fast24Shell49Block4
  · exact fast24Shell49Block5
  · exact fast24Shell49Block6
  · exact fast24Shell49Block7
  · exact fast24Shell49Block8
  · exact fast24Shell49Block9
  · exact fast24Shell49Block10
  · exact fast24Shell49Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast24Blocks50 : Fin 12 → Ball := ![⟨0,0,8371⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell50Block0 : fourCells 1 11248 50 0 = fast24Blocks50 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell50Block1 : fourCells 1 11248 50 1 = fast24Blocks50 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell50Block2 : fourCells 1 11248 50 2 = fast24Blocks50 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell50Block3 : fourCells 1 11248 50 3 = fast24Blocks50 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell50Block4 : fourCells 1 11248 50 4 = fast24Blocks50 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell50Block5 : fourCells 1 11248 50 5 = fast24Blocks50 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell50Block6 : fourCells 1 11248 50 6 = fast24Blocks50 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell50Block7 : fourCells 1 11248 50 7 = fast24Blocks50 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell50Block8 : fourCells 1 11248 50 8 = fast24Blocks50 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell50Block9 : fourCells 1 11248 50 9 = fast24Blocks50 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell50Block10 : fourCells 1 11248 50 10 = fast24Blocks50 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell50Block11 : fourCells 1 11248 50 11 = fast24Blocks50 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell50 : weightedShellBall 1 11248 50 = fast24Shells 50 := by
  apply shell_from_blocks 1 11248 50 fast24Blocks50 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast24Shell50Block0
  · exact fast24Shell50Block1
  · exact fast24Shell50Block2
  · exact fast24Shell50Block3
  · exact fast24Shell50Block4
  · exact fast24Shell50Block5
  · exact fast24Shell50Block6
  · exact fast24Shell50Block7
  · exact fast24Shell50Block8
  · exact fast24Shell50Block9
  · exact fast24Shell50Block10
  · exact fast24Shell50Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell51 : weightedShellBall 1 11248 51 = fast24Shells 51 := by decide +kernel

private def fast24Blocks52 : Fin 12 → Ball := ![⟨0,0,7920⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell52Block0 : fourCells 1 11248 52 0 = fast24Blocks52 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell52Block1 : fourCells 1 11248 52 1 = fast24Blocks52 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell52Block2 : fourCells 1 11248 52 2 = fast24Blocks52 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell52Block3 : fourCells 1 11248 52 3 = fast24Blocks52 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell52Block4 : fourCells 1 11248 52 4 = fast24Blocks52 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell52Block5 : fourCells 1 11248 52 5 = fast24Blocks52 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell52Block6 : fourCells 1 11248 52 6 = fast24Blocks52 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell52Block7 : fourCells 1 11248 52 7 = fast24Blocks52 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell52Block8 : fourCells 1 11248 52 8 = fast24Blocks52 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell52Block9 : fourCells 1 11248 52 9 = fast24Blocks52 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell52Block10 : fourCells 1 11248 52 10 = fast24Blocks52 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell52Block11 : fourCells 1 11248 52 11 = fast24Blocks52 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell52 : weightedShellBall 1 11248 52 = fast24Shells 52 := by
  apply shell_from_blocks 1 11248 52 fast24Blocks52 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast24Shell52Block0
  · exact fast24Shell52Block1
  · exact fast24Shell52Block2
  · exact fast24Shell52Block3
  · exact fast24Shell52Block4
  · exact fast24Shell52Block5
  · exact fast24Shell52Block6
  · exact fast24Shell52Block7
  · exact fast24Shell52Block8
  · exact fast24Shell52Block9
  · exact fast24Shell52Block10
  · exact fast24Shell52Block11

private def fast24Blocks53 : Fin 12 → Ball := ![⟨0,0,9525⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell53Block0 : fourCells 1 11248 53 0 = fast24Blocks53 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell53Block1 : fourCells 1 11248 53 1 = fast24Blocks53 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell53Block2 : fourCells 1 11248 53 2 = fast24Blocks53 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell53Block3 : fourCells 1 11248 53 3 = fast24Blocks53 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell53Block4 : fourCells 1 11248 53 4 = fast24Blocks53 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell53Block5 : fourCells 1 11248 53 5 = fast24Blocks53 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell53Block6 : fourCells 1 11248 53 6 = fast24Blocks53 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell53Block7 : fourCells 1 11248 53 7 = fast24Blocks53 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell53Block8 : fourCells 1 11248 53 8 = fast24Blocks53 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell53Block9 : fourCells 1 11248 53 9 = fast24Blocks53 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell53Block10 : fourCells 1 11248 53 10 = fast24Blocks53 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell53Block11 : fourCells 1 11248 53 11 = fast24Blocks53 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell53 : weightedShellBall 1 11248 53 = fast24Shells 53 := by
  apply shell_from_blocks 1 11248 53 fast24Blocks53 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast24Shell53Block0
  · exact fast24Shell53Block1
  · exact fast24Shell53Block2
  · exact fast24Shell53Block3
  · exact fast24Shell53Block4
  · exact fast24Shell53Block5
  · exact fast24Shell53Block6
  · exact fast24Shell53Block7
  · exact fast24Shell53Block8
  · exact fast24Shell53Block9
  · exact fast24Shell53Block10
  · exact fast24Shell53Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell54 : weightedShellBall 1 11248 54 = fast24Shells 54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell55 : weightedShellBall 1 11248 55 = fast24Shells 55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell56 : weightedShellBall 1 11248 56 = fast24Shells 56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell57 : weightedShellBall 1 11248 57 = fast24Shells 57 := by decide +kernel

private def fast24Blocks58 : Fin 12 → Ball := ![⟨0,0,11609⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell58Block0 : fourCells 1 11248 58 0 = fast24Blocks58 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell58Block1 : fourCells 1 11248 58 1 = fast24Blocks58 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell58Block2 : fourCells 1 11248 58 2 = fast24Blocks58 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell58Block3 : fourCells 1 11248 58 3 = fast24Blocks58 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell58Block4 : fourCells 1 11248 58 4 = fast24Blocks58 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell58Block5 : fourCells 1 11248 58 5 = fast24Blocks58 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell58Block6 : fourCells 1 11248 58 6 = fast24Blocks58 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell58Block7 : fourCells 1 11248 58 7 = fast24Blocks58 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell58Block8 : fourCells 1 11248 58 8 = fast24Blocks58 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell58Block9 : fourCells 1 11248 58 9 = fast24Blocks58 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell58Block10 : fourCells 1 11248 58 10 = fast24Blocks58 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell58Block11 : fourCells 1 11248 58 11 = fast24Blocks58 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell58 : weightedShellBall 1 11248 58 = fast24Shells 58 := by
  apply shell_from_blocks 1 11248 58 fast24Blocks58 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast24Shell58Block0
  · exact fast24Shell58Block1
  · exact fast24Shell58Block2
  · exact fast24Shell58Block3
  · exact fast24Shell58Block4
  · exact fast24Shell58Block5
  · exact fast24Shell58Block6
  · exact fast24Shell58Block7
  · exact fast24Shell58Block8
  · exact fast24Shell58Block9
  · exact fast24Shell58Block10
  · exact fast24Shell58Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell59 : weightedShellBall 1 11248 59 = fast24Shells 59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shell60 : weightedShellBall 1 11248 60 = fast24Shells 60 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast24Shells_correct : ∀ n : Fin 61, weightedShellBall 1 11248 n.val = fast24Shells n := by
  intro n
  fin_cases n
  · exact fast24Shell0
  · exact fast24Shell1
  · exact fast24Shell2
  · exact fast24Shell3
  · exact fast24Shell4
  · exact fast24Shell5
  · exact fast24Shell6
  · exact fast24Shell7
  · exact fast24Shell8
  · exact fast24Shell9
  · exact fast24Shell10
  · exact fast24Shell11
  · exact fast24Shell12
  · exact fast24Shell13
  · exact fast24Shell14
  · exact fast24Shell15
  · exact fast24Shell16
  · exact fast24Shell17
  · exact fast24Shell18
  · exact fast24Shell19
  · exact fast24Shell20
  · exact fast24Shell21
  · exact fast24Shell22
  · exact fast24Shell23
  · exact fast24Shell24
  · exact fast24Shell25
  · exact fast24Shell26
  · exact fast24Shell27
  · exact fast24Shell28
  · exact fast24Shell29
  · exact fast24Shell30
  · exact fast24Shell31
  · exact fast24Shell32
  · exact fast24Shell33
  · exact fast24Shell34
  · exact fast24Shell35
  · exact fast24Shell36
  · exact fast24Shell37
  · exact fast24Shell38
  · exact fast24Shell39
  · exact fast24Shell40
  · exact fast24Shell41
  · exact fast24Shell42
  · exact fast24Shell43
  · exact fast24Shell44
  · exact fast24Shell45
  · exact fast24Shell46
  · exact fast24Shell47
  · exact fast24Shell48
  · exact fast24Shell49
  · exact fast24Shell50
  · exact fast24Shell51
  · exact fast24Shell52
  · exact fast24Shell53
  · exact fast24Shell54
  · exact fast24Shell55
  · exact fast24Shell56
  · exact fast24Shell57
  · exact fast24Shell58
  · exact fast24Shell59
  · exact fast24Shell60

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private def endpointCert24 : endpointGuard 1 2 false := by
  have h := endpointSum_eq_table 1 11248 fast24Shells fast24Shells_correct
  unfold endpointGuard
  rw [show endpointMilli 1 2 false = 11248 by decide, h]
  decide +kernel

end A263979EndpointRuntime
namespace A263979EndpointRuntime

def fast25Shells : Fin 61 → Ball := ![⟨0,0,0⟩,⟨-3415896774139315991655044258561126098478102022343059614470164788,26131148256504271215688962465013938645254345636234703774927739436,28868775048⟩,⟨3184866492794172583502165633010583311318764274500505311792871040,18442462626353878932941672398168043508390923512417878909077737984,20645752384⟩,⟨0,0,0⟩,⟨281131535774778936917827956453841638056661970442522626544736256,339560996919116800197090722014423130630827032173467342528306176,14719526912⟩,⟨-50137180269181570484981082653985449127940902936343295752776112,-44324946320790891204649790832511266174975132019941143301753872,96920165264⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨12444811565651654273666554003274792149226888214316435783680,6224586705599485186300757685521448286316292210008495112192,10485874688⟩,⟨788010365707614568065089458944699651033024681696576167316,345186207343467422122519692867160662096887479771845160464,25226336412⟩,⟨-80312453832204796600652358273051948194690358838629758720,-31309133391409695671315231182239288015391141430972472064,69539648384⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-145552593151238607154920869595759634821680001121432,-42710310184994679304610326721677828871971490939008,4703671048⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1323071585755385639282525329603556717959620329472,311472374788490003018320674764107300116820918272,7645954048⟩,⟨-52122889696623272343301396358671974952176707432,-11512598670825261228504519596879727736811228688,10436076328⟩,⟨3529535265619644253419388670086027487084630976,734242711299039610093866877444372836711201984,18460239552⟩,⟨0,0,0⟩,⟨-15272986192454246305904126870851243026921472,-2846251926715557029295538069801953575176192,51210436608⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨4919636601570524531637503977559796936,727458888233874910169356653682021836,374695378200⟩,⟨-2170273464423661876170118200083584,-308187052052009009345931411336832,3547264768⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-28887413335671910512075409630632,-3665963274426932257151318680584,939743127704⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1572271920721331439198535680,180354497355260081544888320,6861881344⟩,⟨0,0,0⟩,⟨-2670022815625279921192448,-287836532845300878001536,9180320768⟩,⟨0,0,0⟩,⟨7797749481551412338688,792883465797195371520,16534139904⟩,⟨180687888568370788416,17865270051626397656,8262927928⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-62832791928635392,-5737288503558144,48300654592⟩,⟨2194786201759104,195423509224472,54856700104⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-11755999800,-1410719976,137890962360⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,173935575772⟩,⟨0,0,385891581504⟩,⟨0,0,0⟩,⟨0,0,3877107712⟩,⟨0,0,366546307800⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1045989845888⟩,⟨0,0,0⟩,⟨0,0,0⟩]

end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell0 : weightedShellBall 1 11249 0 = fast25Shells 0 := by decide +kernel

private def fast25Blocks1 : Fin 12 → Ball := ![⟨-9417148900801795375987658702958032512008248908100039717386512235,7971160788342359220075067041175586620548031201140799014248477411,1793⟩,⟨15009177299105884728478828368849263666048064841729559089932749929,-2932537662236072564637728044161561031737553639082795525428972128,1680⟩,⟨-7466180322400747039484944722211162485466855435289439849401175981,229410774053407732680031542091202189259403619166155242425798931,1835⟩,⟨1179073612884763979081311345677563496407762688516289284918898876,1417515238251071006801434732252687701077202708478206397824059576,655⟩,⟨-158258293264970471044387189334929065479400077177056214796131440,-154525055299024164696169587122201941371192913372971500897646508,3328⟩,⟨-640435393570981796208482399612852735628745362008777136043546,1772399495143411473334955365505283041048930828062738590478332,9062⟩,⟨2846478546397404303851741573358543228102859491316853075702,-9418482552700107288131142742874071455030940161007613064547,96264⟩,⟨-142941593793442644944414335641230564866094324559639028,1735856719554313244558453867799415996312005520171896,281567⟩,⟨1359228437126065762725198069118413565861165285730,5614003860532314528065708754639970889683930344,6227696⟩,⟨-15126293519863129321091974641915376652,-65981864269571391292601321619375474972,17472786⟩,⟨377842794781943068707327448,2205984654806419308754176524,1978399044⟩,⟨0,0,5214698052⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell1Block0 : fourCells 1 11249 1 0 = fast25Blocks1 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell1Block1 : fourCells 1 11249 1 1 = fast25Blocks1 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell1Block2 : fourCells 1 11249 1 2 = fast25Blocks1 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell1Block3 : fourCells 1 11249 1 3 = fast25Blocks1 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell1Block4 : fourCells 1 11249 1 4 = fast25Blocks1 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell1Block5 : fourCells 1 11249 1 5 = fast25Blocks1 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell1Block6 : fourCells 1 11249 1 6 = fast25Blocks1 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell1Block7 : fourCells 1 11249 1 7 = fast25Blocks1 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell1Block8 : fourCells 1 11249 1 8 = fast25Blocks1 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell1Block9 : fourCells 1 11249 1 9 = fast25Blocks1 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell1Block10 : fourCells 1 11249 1 10 = fast25Blocks1 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell1Block11 : fourCells 1 11249 1 11 = fast25Blocks1 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell1 : weightedShellBall 1 11249 1 = fast25Shells 1 := by
  apply shell_from_blocks 1 11249 1 fast25Blocks1 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast25Shell1Block0
  · exact fast25Shell1Block1
  · exact fast25Shell1Block2
  · exact fast25Shell1Block3
  · exact fast25Shell1Block4
  · exact fast25Shell1Block5
  · exact fast25Shell1Block6
  · exact fast25Shell1Block7
  · exact fast25Shell1Block8
  · exact fast25Shell1Block9
  · exact fast25Shell1Block10
  · exact fast25Shell1Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast25Blocks2 : Fin 12 → Ball := ![⟨-8599247511203667248373593521909743325725474482405417615334637,330005377016691010320437485111744926431028923409248531125780174,110⟩,⟨65501537730855919382437059479420690439053279550960981367187723,-48469805665898628780433187078965388102877396368526405237505072,90⟩,⟨-7214940484170822215747967844184997999412029563919003416659995,6595354161051017280189543083125456297972710684160290982624361,260⟩,⟨76597648650612638250031198086868678392828940263056719688025,32702230696565011336177264468040773274393378710822271859006,514⟩,⟨-408433941263047285462038803275782211615712080141973768499,-149212071907344298976561498780608964570711233949817432344,4475⟩,⟨-281836548046525560542403528638773625724130340434732,6311361799114878109202724224812859971940238569393456,12743⟩,⟨3655987799252969076938203586387176733697120776,-59959132289208668152158874855165252283278877736,276469⟩,⟨-2949245851278588172264652283026643375,501966852973376132503319365874648291,780248⟩,⟨98282062559450600085608324,-11140017820837252536150480,87980032⟩,⟨0,0,233534940⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell2Block0 : fourCells 1 11249 2 0 = fast25Blocks2 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell2Block1 : fourCells 1 11249 2 1 = fast25Blocks2 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell2Block2 : fourCells 1 11249 2 2 = fast25Blocks2 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell2Block3 : fourCells 1 11249 2 3 = fast25Blocks2 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell2Block4 : fourCells 1 11249 2 4 = fast25Blocks2 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell2Block5 : fourCells 1 11249 2 5 = fast25Blocks2 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell2Block6 : fourCells 1 11249 2 6 = fast25Blocks2 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell2Block7 : fourCells 1 11249 2 7 = fast25Blocks2 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell2Block8 : fourCells 1 11249 2 8 = fast25Blocks2 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell2Block9 : fourCells 1 11249 2 9 = fast25Blocks2 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell2Block10 : fourCells 1 11249 2 10 = fast25Blocks2 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell2Block11 : fourCells 1 11249 2 11 = fast25Blocks2 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell2 : weightedShellBall 1 11249 2 = fast25Shells 2 := by
  apply shell_from_blocks 1 11249 2 fast25Blocks2 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast25Shell2Block0
  · exact fast25Shell2Block1
  · exact fast25Shell2Block2
  · exact fast25Shell2Block3
  · exact fast25Shell2Block4
  · exact fast25Shell2Block5
  · exact fast25Shell2Block6
  · exact fast25Shell2Block7
  · exact fast25Shell2Block8
  · exact fast25Shell2Block9
  · exact fast25Shell2Block10
  · exact fast25Shell2Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell3 : weightedShellBall 1 11249 3 = fast25Shells 3 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast25Blocks4 : Fin 12 → Ball := ![⟨272915133582052435140546035246100481581156551783988683875809,334882604165215698211726556363426176926009867631564487966824,73⟩,⟨1634989379427379768822450383127587384721565412316525126823,-3297715311353302012323561005796020466669596620765140202629,83⟩,⟨-7607834189006408117136361791890457995295132818708330769,17647171701633619648383939053285326803292864635853208055,313⟩,⟨277769383490741850870688481573561769575918538021815,28261282034723437646560305000987405412923253310025,680⟩,⟨-2636408176851166674971472901135438586906913180,-311661303540114237825604482842138606806083053,12463⟩,⟨14753005036301252863060157225383660,131388204171688450125568017288648880,34952⟩,⟨-245087363750699354679064,-4364431229110867235160303,3901228⟩,⟨0,0,10424746⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell4Block0 : fourCells 1 11249 4 0 = fast25Blocks4 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell4Block1 : fourCells 1 11249 4 1 = fast25Blocks4 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell4Block2 : fourCells 1 11249 4 2 = fast25Blocks4 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell4Block3 : fourCells 1 11249 4 3 = fast25Blocks4 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell4Block4 : fourCells 1 11249 4 4 = fast25Blocks4 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell4Block5 : fourCells 1 11249 4 5 = fast25Blocks4 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell4Block6 : fourCells 1 11249 4 6 = fast25Blocks4 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell4Block7 : fourCells 1 11249 4 7 = fast25Blocks4 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell4Block8 : fourCells 1 11249 4 8 = fast25Blocks4 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell4Block9 : fourCells 1 11249 4 9 = fast25Blocks4 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell4Block10 : fourCells 1 11249 4 10 = fast25Blocks4 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell4Block11 : fourCells 1 11249 4 11 = fast25Blocks4 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell4 : weightedShellBall 1 11249 4 = fast25Shells 4 := by
  apply shell_from_blocks 1 11249 4 fast25Blocks4 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast25Shell4Block0
  · exact fast25Shell4Block1
  · exact fast25Shell4Block2
  · exact fast25Shell4Block3
  · exact fast25Shell4Block4
  · exact fast25Shell4Block5
  · exact fast25Shell4Block6
  · exact fast25Shell4Block7
  · exact fast25Shell4Block8
  · exact fast25Shell4Block9
  · exact fast25Shell4Block10
  · exact fast25Shell4Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast25Blocks5 : Fin 12 → Ball := ![⟨11883076437633648101283704614610909204615979371261613625632,10538856920863692183395442931612992625329037617292267806860,73⟩,⟨9053076444376957906798486830128323121439577089888740309,-25377221494556810222949893805907723844875665231391763272,86⟩,⟨-8956889734188400527933051595710226532127080835532775,27492468614067699978054831438837541850830224876879029,366⟩,⟨17963995428077975459472174157196805111592092916,697240067984599363755221062951238567966722852,820⟩,⟨-7351572438444493274708025549476114028389,-520676082773529696661443031566445608383,22940⟩,⟨97577143571655179024888097,678197429958184773055536114,63719⟩,⟨-3350991476308,-42195732015858,16385138⟩,⟨0,0,6515512⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell5Block0 : fourCells 1 11249 5 0 = fast25Blocks5 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell5Block1 : fourCells 1 11249 5 1 = fast25Blocks5 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell5Block2 : fourCells 1 11249 5 2 = fast25Blocks5 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell5Block3 : fourCells 1 11249 5 3 = fast25Blocks5 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell5Block4 : fourCells 1 11249 5 4 = fast25Blocks5 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell5Block5 : fourCells 1 11249 5 5 = fast25Blocks5 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell5Block6 : fourCells 1 11249 5 6 = fast25Blocks5 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell5Block7 : fourCells 1 11249 5 7 = fast25Blocks5 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell5Block8 : fourCells 1 11249 5 8 = fast25Blocks5 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell5Block9 : fourCells 1 11249 5 9 = fast25Blocks5 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell5Block10 : fourCells 1 11249 5 10 = fast25Blocks5 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell5Block11 : fourCells 1 11249 5 11 = fast25Blocks5 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell5 : weightedShellBall 1 11249 5 = fast25Shells 5 := by
  apply shell_from_blocks 1 11249 5 fast25Blocks5 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast25Shell5Block0
  · exact fast25Shell5Block1
  · exact fast25Shell5Block2
  · exact fast25Shell5Block3
  · exact fast25Shell5Block4
  · exact fast25Shell5Block5
  · exact fast25Shell5Block6
  · exact fast25Shell5Block7
  · exact fast25Shell5Block8
  · exact fast25Shell5Block9
  · exact fast25Shell5Block10
  · exact fast25Shell5Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell6 : weightedShellBall 1 11249 6 = fast25Shells 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell7 : weightedShellBall 1 11249 7 = fast25Shells 7 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast25Blocks8 : Fin 12 → Ball := ![⟨759569074949748593915856018131286347037895380792477087,379930807199915449125118851283595300183478331054348812,77⟩,⟨1943481969507645921957148653496615681339399447311,-12185147522812377569532449870738967631999336735357,93⟩,⟨-20362249903393823759753487619202618847256207,115544691518199275085073854328906423389062286,680⟩,⟨5834232468946780752266190231223596,-321489089608326785651283758810564,1678⟩,⟨-193186272303852713804642,-129877491839389338864,173084⟩,⟨0,0,464395⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell8Block0 : fourCells 1 11249 8 0 = fast25Blocks8 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell8Block1 : fourCells 1 11249 8 1 = fast25Blocks8 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell8Block2 : fourCells 1 11249 8 2 = fast25Blocks8 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell8Block3 : fourCells 1 11249 8 3 = fast25Blocks8 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell8Block4 : fourCells 1 11249 8 4 = fast25Blocks8 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell8Block5 : fourCells 1 11249 8 5 = fast25Blocks8 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell8Block6 : fourCells 1 11249 8 6 = fast25Blocks8 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell8Block7 : fourCells 1 11249 8 7 = fast25Blocks8 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell8Block8 : fourCells 1 11249 8 8 = fast25Blocks8 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell8Block9 : fourCells 1 11249 8 9 = fast25Blocks8 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell8Block10 : fourCells 1 11249 8 10 = fast25Blocks8 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell8Block11 : fourCells 1 11249 8 11 = fast25Blocks8 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell8 : weightedShellBall 1 11249 8 = fast25Shells 8 := by
  apply shell_from_blocks 1 11249 8 fast25Blocks8 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast25Shell8Block0
  · exact fast25Shell8Block1
  · exact fast25Shell8Block2
  · exact fast25Shell8Block3
  · exact fast25Shell8Block4
  · exact fast25Shell8Block5
  · exact fast25Shell8Block6
  · exact fast25Shell8Block7
  · exact fast25Shell8Block8
  · exact fast25Shell8Block9
  · exact fast25Shell8Block10
  · exact fast25Shell8Block11

private def fast25Blocks9 : Fin 12 → Ball := ![⟨30026293542793364233768963971938631964890149920047402,13153054824012808029590006315077290504321615173937044,78⟩,⟨12115961705880759071962194590784006192149746747,-97678058493499046310386327370277213254323404211,98⟩,⟨-28711020446397508881972840647866417522279,192135024498236916631342144777504082793438,880⟩,⟨416861469511664216467973066491,-30206029004259343398525392792,2215⟩,⟨-597269673022664372,7290161231597277,352430⟩,⟨0,0,605522⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell9Block0 : fourCells 1 11249 9 0 = fast25Blocks9 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell9Block1 : fourCells 1 11249 9 1 = fast25Blocks9 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell9Block2 : fourCells 1 11249 9 2 = fast25Blocks9 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell9Block3 : fourCells 1 11249 9 3 = fast25Blocks9 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell9Block4 : fourCells 1 11249 9 4 = fast25Blocks9 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell9Block5 : fourCells 1 11249 9 5 = fast25Blocks9 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell9Block6 : fourCells 1 11249 9 6 = fast25Blocks9 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell9Block7 : fourCells 1 11249 9 7 = fast25Blocks9 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell9Block8 : fourCells 1 11249 9 8 = fast25Blocks9 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell9Block9 : fourCells 1 11249 9 9 = fast25Blocks9 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell9Block10 : fourCells 1 11249 9 10 = fast25Blocks9 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell9Block11 : fourCells 1 11249 9 11 = fast25Blocks9 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell9 : weightedShellBall 1 11249 9 = fast25Shells 9 := by
  apply shell_from_blocks 1 11249 9 fast25Blocks9 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast25Shell9Block0
  · exact fast25Shell9Block1
  · exact fast25Shell9Block2
  · exact fast25Shell9Block3
  · exact fast25Shell9Block4
  · exact fast25Shell9Block5
  · exact fast25Shell9Block6
  · exact fast25Shell9Block7
  · exact fast25Shell9Block8
  · exact fast25Shell9Block9
  · exact fast25Shell9Block10
  · exact fast25Shell9Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast25Blocks10 : Fin 12 → Ball := ![⟨1190590143477520053702331271780709297079363664235297,464142355620924289352485259329708580051637361718818,80⟩,⟨75809238571390756665097029784078299172806721,-790876677627563757856259756407951522447218605,100⟩,⟨-41407934460739326927307346451374958630,323067684043460277253522801110752286394,1158⟩,⟨30168767628981965057817239,-2604806382528889552222516,2968⟩,⟨-1870204100257,42049438703,726211⟩,⟨0,0,300372⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell10Block0 : fourCells 1 11249 10 0 = fast25Blocks10 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell10Block1 : fourCells 1 11249 10 1 = fast25Blocks10 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell10Block2 : fourCells 1 11249 10 2 = fast25Blocks10 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell10Block3 : fourCells 1 11249 10 3 = fast25Blocks10 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell10Block4 : fourCells 1 11249 10 4 = fast25Blocks10 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell10Block5 : fourCells 1 11249 10 5 = fast25Blocks10 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell10Block6 : fourCells 1 11249 10 6 = fast25Blocks10 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell10Block7 : fourCells 1 11249 10 7 = fast25Blocks10 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell10Block8 : fourCells 1 11249 10 8 = fast25Blocks10 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell10Block9 : fourCells 1 11249 10 9 = fast25Blocks10 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell10Block10 : fourCells 1 11249 10 10 = fast25Blocks10 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell10Block11 : fourCells 1 11249 10 11 = fast25Blocks10 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell10 : weightedShellBall 1 11249 10 = fast25Shells 10 := by
  apply shell_from_blocks 1 11249 10 fast25Blocks10 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast25Shell10Block0
  · exact fast25Shell10Block1
  · exact fast25Shell10Block2
  · exact fast25Shell10Block3
  · exact fast25Shell10Block4
  · exact fast25Shell10Block5
  · exact fast25Shell10Block6
  · exact fast25Shell10Block7
  · exact fast25Shell10Block8
  · exact fast25Shell10Block9
  · exact fast25Shell10Block10
  · exact fast25Shell10Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell11 : weightedShellBall 1 11249 11 = fast25Shells 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell12 : weightedShellBall 1 11249 12 = fast25Shells 12 := by decide +kernel

private def fast25Blocks13 : Fin 12 → Ball := ![⟨76125833221469361127958140319140426626065278384,22338028779725107990557581497172791695082114071,88⟩,⟨16626144842710014722496282451569972547,-440292745953112277925000386227020646978,117⟩,⟨-136504520315821012581120409260,1615593570236236502238263287637,2914⟩,⟨12092229928790,-1392532133946,7626⟩,⟨0,0,2449334⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell13Block0 : fourCells 1 11249 13 0 = fast25Blocks13 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell13Block1 : fourCells 1 11249 13 1 = fast25Blocks13 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell13Block2 : fourCells 1 11249 13 2 = fast25Blocks13 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell13Block3 : fourCells 1 11249 13 3 = fast25Blocks13 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell13Block4 : fourCells 1 11249 13 4 = fast25Blocks13 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell13Block5 : fourCells 1 11249 13 5 = fast25Blocks13 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell13Block6 : fourCells 1 11249 13 6 = fast25Blocks13 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell13Block7 : fourCells 1 11249 13 7 = fast25Blocks13 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell13Block8 : fourCells 1 11249 13 8 = fast25Blocks13 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell13Block9 : fourCells 1 11249 13 9 = fast25Blocks13 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell13Block10 : fourCells 1 11249 13 10 = fast25Blocks13 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell13Block11 : fourCells 1 11249 13 11 = fast25Blocks13 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell13 : weightedShellBall 1 11249 13 = fast25Shells 13 := by
  apply shell_from_blocks 1 11249 13 fast25Blocks13 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast25Shell13Block0
  · exact fast25Shell13Block1
  · exact fast25Shell13Block2
  · exact fast25Shell13Block3
  · exact fast25Shell13Block4
  · exact fast25Shell13Block5
  · exact fast25Shell13Block6
  · exact fast25Shell13Block7
  · exact fast25Shell13Block8
  · exact fast25Shell13Block9
  · exact fast25Shell13Block10
  · exact fast25Shell13Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell14 : weightedShellBall 1 11249 14 = fast25Shells 14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell15 : weightedShellBall 1 11249 15 = fast25Shells 15 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast25Blocks16 : Fin 12 → Ball := ![⟨5047117560406757948822148933710105272516632,1188172816681607863812332117388386117455638,100⟩,⟨444349466783175394721449440451,-258229861584219870992035831774918,143⟩,⟨-490147421337044681920,8523628405694773969018,8003⟩,⟨0,0,20921⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell16Block0 : fourCells 1 11249 16 0 = fast25Blocks16 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell16Block1 : fourCells 1 11249 16 1 = fast25Blocks16 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell16Block2 : fourCells 1 11249 16 2 = fast25Blocks16 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell16Block3 : fourCells 1 11249 16 3 = fast25Blocks16 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell16Block4 : fourCells 1 11249 16 4 = fast25Blocks16 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell16Block5 : fourCells 1 11249 16 5 = fast25Blocks16 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell16Block6 : fourCells 1 11249 16 6 = fast25Blocks16 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell16Block7 : fourCells 1 11249 16 7 = fast25Blocks16 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell16Block8 : fourCells 1 11249 16 8 = fast25Blocks16 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell16Block9 : fourCells 1 11249 16 9 = fast25Blocks16 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell16Block10 : fourCells 1 11249 16 10 = fast25Blocks16 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell16Block11 : fourCells 1 11249 16 11 = fast25Blocks16 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell16 : weightedShellBall 1 11249 16 = fast25Shells 16 := by
  apply shell_from_blocks 1 11249 16 fast25Blocks16 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast25Shell16Block0
  · exact fast25Shell16Block1
  · exact fast25Shell16Block2
  · exact fast25Shell16Block3
  · exact fast25Shell16Block4
  · exact fast25Shell16Block5
  · exact fast25Shell16Block6
  · exact fast25Shell16Block7
  · exact fast25Shell16Block8
  · exact fast25Shell16Block9
  · exact fast25Shell16Block10
  · exact fast25Shell16Block11

private def fast25Blocks17 : Fin 12 → Ball := ![⟨205668146471745402722673366836002905165118,45426775905875159088806002957608415152559,107⟩,⟨-16211684045298866599468530257,-2180040759231495392964552627459,155⟩,⟨-758242644483731610,14966522605292028434,11345⟩,⟨0,0,29572⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell17Block0 : fourCells 1 11249 17 0 = fast25Blocks17 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell17Block1 : fourCells 1 11249 17 1 = fast25Blocks17 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell17Block2 : fourCells 1 11249 17 2 = fast25Blocks17 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell17Block3 : fourCells 1 11249 17 3 = fast25Blocks17 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell17Block4 : fourCells 1 11249 17 4 = fast25Blocks17 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell17Block5 : fourCells 1 11249 17 5 = fast25Blocks17 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell17Block6 : fourCells 1 11249 17 6 = fast25Blocks17 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell17Block7 : fourCells 1 11249 17 7 = fast25Blocks17 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell17Block8 : fourCells 1 11249 17 8 = fast25Blocks17 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell17Block9 : fourCells 1 11249 17 9 = fast25Blocks17 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell17Block10 : fourCells 1 11249 17 10 = fast25Blocks17 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell17Block11 : fourCells 1 11249 17 11 = fast25Blocks17 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell17 : weightedShellBall 1 11249 17 = fast25Shells 17 := by
  apply shell_from_blocks 1 11249 17 fast25Blocks17 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast25Shell17Block0
  · exact fast25Shell17Block1
  · exact fast25Shell17Block2
  · exact fast25Shell17Block3
  · exact fast25Shell17Block4
  · exact fast25Shell17Block5
  · exact fast25Shell17Block6
  · exact fast25Shell17Block7
  · exact fast25Shell17Block8
  · exact fast25Shell17Block9
  · exact fast25Shell17Block10
  · exact fast25Shell17Block11

private def fast25Blocks18 : Fin 12 → Ball := ![⟨8405576668999973740956033206759751824541,1748596610908195159527588654677706893439,113⟩,⟨-287495006032340152394569840,-18468912352387170755606067006,170⟩,⟨-1175997057073982,26371598143888338,16157⟩,⟨0,0,27523⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell18Block0 : fourCells 1 11249 18 0 = fast25Blocks18 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell18Block1 : fourCells 1 11249 18 1 = fast25Blocks18 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell18Block2 : fourCells 1 11249 18 2 = fast25Blocks18 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell18Block3 : fourCells 1 11249 18 3 = fast25Blocks18 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell18Block4 : fourCells 1 11249 18 4 = fast25Blocks18 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell18Block5 : fourCells 1 11249 18 5 = fast25Blocks18 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell18Block6 : fourCells 1 11249 18 6 = fast25Blocks18 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell18Block7 : fourCells 1 11249 18 7 = fast25Blocks18 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell18Block8 : fourCells 1 11249 18 8 = fast25Blocks18 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell18Block9 : fourCells 1 11249 18 9 = fast25Blocks18 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell18Block10 : fourCells 1 11249 18 10 = fast25Blocks18 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell18Block11 : fourCells 1 11249 18 11 = fast25Blocks18 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell18 : weightedShellBall 1 11249 18 = fast25Shells 18 := by
  apply shell_from_blocks 1 11249 18 fast25Blocks18 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast25Shell18Block0
  · exact fast25Shell18Block1
  · exact fast25Shell18Block2
  · exact fast25Shell18Block3
  · exact fast25Shell18Block4
  · exact fast25Shell18Block5
  · exact fast25Shell18Block6
  · exact fast25Shell18Block7
  · exact fast25Shell18Block8
  · exact fast25Shell18Block9
  · exact fast25Shell18Block10
  · exact fast25Shell18Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell19 : weightedShellBall 1 11249 19 = fast25Shells 19 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast25Blocks20 : Fin 12 → Ball := ![⟨14150878158034764053784910339121208427,2637137473609649964884161345463547802,130⟩,⟨-39283282539465968526614,-1337667520381640335622074,208⟩,⟨-2834212156,82624417999,33140⟩,⟨0,0,13970⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell20Block0 : fourCells 1 11249 20 0 = fast25Blocks20 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell20Block1 : fourCells 1 11249 20 1 = fast25Blocks20 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell20Block2 : fourCells 1 11249 20 2 = fast25Blocks20 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell20Block3 : fourCells 1 11249 20 3 = fast25Blocks20 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell20Block4 : fourCells 1 11249 20 4 = fast25Blocks20 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell20Block5 : fourCells 1 11249 20 5 = fast25Blocks20 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell20Block6 : fourCells 1 11249 20 6 = fast25Blocks20 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell20Block7 : fourCells 1 11249 20 7 = fast25Blocks20 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell20Block8 : fourCells 1 11249 20 8 = fast25Blocks20 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell20Block9 : fourCells 1 11249 20 9 = fast25Blocks20 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell20Block10 : fourCells 1 11249 20 10 = fast25Blocks20 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell20Block11 : fourCells 1 11249 20 11 = fast25Blocks20 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell20 : weightedShellBall 1 11249 20 = fast25Shells 20 := by
  apply shell_from_blocks 1 11249 20 fast25Blocks20 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast25Shell20Block0
  · exact fast25Shell20Block1
  · exact fast25Shell20Block2
  · exact fast25Shell20Block3
  · exact fast25Shell20Block4
  · exact fast25Shell20Block5
  · exact fast25Shell20Block6
  · exact fast25Shell20Block7
  · exact fast25Shell20Block8
  · exact fast25Shell20Block9
  · exact fast25Shell20Block10
  · exact fast25Shell20Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell21 : weightedShellBall 1 11249 21 = fast25Shells 21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell22 : weightedShellBall 1 11249 22 = fast25Shells 22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell23 : weightedShellBall 1 11249 23 = fast25Shells 23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell24 : weightedShellBall 1 11249 24 = fast25Shells 24 := by decide +kernel

private def fast25Blocks25 : Fin 12 → Ball := ![⟨1707517031856056976050787296183,252487844577356613327855934589,212⟩,⟨-3369779211409,-62236228851340,381⟩,⟨0,0,129457⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell25Block0 : fourCells 1 11249 25 0 = fast25Blocks25 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell25Block1 : fourCells 1 11249 25 1 = fast25Blocks25 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell25Block2 : fourCells 1 11249 25 2 = fast25Blocks25 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell25Block3 : fourCells 1 11249 25 3 = fast25Blocks25 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell25Block4 : fourCells 1 11249 25 4 = fast25Blocks25 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell25Block5 : fourCells 1 11249 25 5 = fast25Blocks25 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell25Block6 : fourCells 1 11249 25 6 = fast25Blocks25 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell25Block7 : fourCells 1 11249 25 7 = fast25Blocks25 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell25Block8 : fourCells 1 11249 25 8 = fast25Blocks25 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell25Block9 : fourCells 1 11249 25 9 = fast25Blocks25 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell25Block10 : fourCells 1 11249 25 10 = fast25Blocks25 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell25Block11 : fourCells 1 11249 25 11 = fast25Blocks25 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell25 : weightedShellBall 1 11249 25 = fast25Shells 25 := by
  apply shell_from_blocks 1 11249 25 fast25Blocks25 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast25Shell25Block0
  · exact fast25Shell25Block1
  · exact fast25Shell25Block2
  · exact fast25Shell25Block3
  · exact fast25Shell25Block4
  · exact fast25Shell25Block5
  · exact fast25Shell25Block6
  · exact fast25Shell25Block7
  · exact fast25Shell25Block8
  · exact fast25Shell25Block9
  · exact fast25Shell25Block10
  · exact fast25Shell25Block11

private def fast25Blocks26 : Fin 12 → Ball := ![⟨70942516488744177468690500055,10074106042495064911577134778,238⟩,⟨-31121259728,-537037012807,437⟩,⟨0,0,115279⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell26Block0 : fourCells 1 11249 26 0 = fast25Blocks26 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell26Block1 : fourCells 1 11249 26 1 = fast25Blocks26 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell26Block2 : fourCells 1 11249 26 2 = fast25Blocks26 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell26Block3 : fourCells 1 11249 26 3 = fast25Blocks26 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell26Block4 : fourCells 1 11249 26 4 = fast25Blocks26 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell26Block5 : fourCells 1 11249 26 5 = fast25Blocks26 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell26Block6 : fourCells 1 11249 26 6 = fast25Blocks26 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell26Block7 : fourCells 1 11249 26 7 = fast25Blocks26 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell26Block8 : fourCells 1 11249 26 8 = fast25Blocks26 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell26Block9 : fourCells 1 11249 26 9 = fast25Blocks26 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell26Block10 : fourCells 1 11249 26 10 = fast25Blocks26 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell26Block11 : fourCells 1 11249 26 11 = fast25Blocks26 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell26 : weightedShellBall 1 11249 26 = fast25Shells 26 := by
  apply shell_from_blocks 1 11249 26 fast25Blocks26 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast25Shell26Block0
  · exact fast25Shell26Block1
  · exact fast25Shell26Block2
  · exact fast25Shell26Block3
  · exact fast25Shell26Block4
  · exact fast25Shell26Block5
  · exact fast25Shell26Block6
  · exact fast25Shell26Block7
  · exact fast25Shell26Block8
  · exact fast25Shell26Block9
  · exact fast25Shell26Block10
  · exact fast25Shell26Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell27 : weightedShellBall 1 11249 27 = fast25Shells 27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell28 : weightedShellBall 1 11249 28 = fast25Shells 28 := by decide +kernel

private def fast25Blocks29 : Fin 12 → Ball := ![⟨5129747409799975301172492,650991675609504122475652,353⟩,⟨-23601,-348085,682⟩,⟨0,0,165842⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell29Block0 : fourCells 1 11249 29 0 = fast25Blocks29 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell29Block1 : fourCells 1 11249 29 1 = fast25Blocks29 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell29Block2 : fourCells 1 11249 29 2 = fast25Blocks29 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell29Block3 : fourCells 1 11249 29 3 = fast25Blocks29 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell29Block4 : fourCells 1 11249 29 4 = fast25Blocks29 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell29Block5 : fourCells 1 11249 29 5 = fast25Blocks29 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell29Block6 : fourCells 1 11249 29 6 = fast25Blocks29 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell29Block7 : fourCells 1 11249 29 7 = fast25Blocks29 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell29Block8 : fourCells 1 11249 29 8 = fast25Blocks29 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell29Block9 : fourCells 1 11249 29 9 = fast25Blocks29 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell29Block10 : fourCells 1 11249 29 10 = fast25Blocks29 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell29Block11 : fourCells 1 11249 29 11 = fast25Blocks29 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell29 : weightedShellBall 1 11249 29 = fast25Shells 29 := by
  apply shell_from_blocks 1 11249 29 fast25Blocks29 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast25Shell29Block0
  · exact fast25Shell29Block1
  · exact fast25Shell29Block2
  · exact fast25Shell29Block3
  · exact fast25Shell29Block4
  · exact fast25Shell29Block5
  · exact fast25Shell29Block6
  · exact fast25Shell29Block7
  · exact fast25Shell29Block8
  · exact fast25Shell29Block9
  · exact fast25Shell29Block10
  · exact fast25Shell29Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell30 : weightedShellBall 1 11249 30 = fast25Shells 30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell31 : weightedShellBall 1 11249 31 = fast25Shells 31 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast25Blocks32 : Fin 12 → Ball := ![⟨374858837299664363670,42999862994017620455,545⟩,⟨0,0,1091⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell32Block0 : fourCells 1 11249 32 0 = fast25Blocks32 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell32Block1 : fourCells 1 11249 32 1 = fast25Blocks32 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell32Block2 : fourCells 1 11249 32 2 = fast25Blocks32 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell32Block3 : fourCells 1 11249 32 3 = fast25Blocks32 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell32Block4 : fourCells 1 11249 32 4 = fast25Blocks32 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell32Block5 : fourCells 1 11249 32 5 = fast25Blocks32 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell32Block6 : fourCells 1 11249 32 6 = fast25Blocks32 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell32Block7 : fourCells 1 11249 32 7 = fast25Blocks32 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell32Block8 : fourCells 1 11249 32 8 = fast25Blocks32 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell32Block9 : fourCells 1 11249 32 9 = fast25Blocks32 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell32Block10 : fourCells 1 11249 32 10 = fast25Blocks32 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell32Block11 : fourCells 1 11249 32 11 = fast25Blocks32 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell32 : weightedShellBall 1 11249 32 = fast25Shells 32 := by
  apply shell_from_blocks 1 11249 32 fast25Blocks32 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast25Shell32Block0
  · exact fast25Shell32Block1
  · exact fast25Shell32Block2
  · exact fast25Shell32Block3
  · exact fast25Shell32Block4
  · exact fast25Shell32Block5
  · exact fast25Shell32Block6
  · exact fast25Shell32Block7
  · exact fast25Shell32Block8
  · exact fast25Shell32Block9
  · exact fast25Shell32Block10
  · exact fast25Shell32Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell33 : weightedShellBall 1 11249 33 = fast25Shells 33 := by decide +kernel

private def fast25Blocks34 : Fin 12 → Ball := ![⟨658466278830534404,70984655855737653,748⟩,⟨0,0,1516⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell34Block0 : fourCells 1 11249 34 0 = fast25Blocks34 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell34Block1 : fourCells 1 11249 34 1 = fast25Blocks34 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell34Block2 : fourCells 1 11249 34 2 = fast25Blocks34 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell34Block3 : fourCells 1 11249 34 3 = fast25Blocks34 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell34Block4 : fourCells 1 11249 34 4 = fast25Blocks34 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell34Block5 : fourCells 1 11249 34 5 = fast25Blocks34 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell34Block6 : fourCells 1 11249 34 6 = fast25Blocks34 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell34Block7 : fourCells 1 11249 34 7 = fast25Blocks34 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell34Block8 : fourCells 1 11249 34 8 = fast25Blocks34 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell34Block9 : fourCells 1 11249 34 9 = fast25Blocks34 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell34Block10 : fourCells 1 11249 34 10 = fast25Blocks34 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell34Block11 : fourCells 1 11249 34 11 = fast25Blocks34 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell34 : weightedShellBall 1 11249 34 = fast25Shells 34 := by
  apply shell_from_blocks 1 11249 34 fast25Blocks34 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast25Shell34Block0
  · exact fast25Shell34Block1
  · exact fast25Shell34Block2
  · exact fast25Shell34Block3
  · exact fast25Shell34Block4
  · exact fast25Shell34Block5
  · exact fast25Shell34Block6
  · exact fast25Shell34Block7
  · exact fast25Shell34Block8
  · exact fast25Shell34Block9
  · exact fast25Shell34Block10
  · exact fast25Shell34Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell35 : weightedShellBall 1 11249 35 = fast25Shells 35 := by decide +kernel

private def fast25Blocks36 : Fin 12 → Ball := ![⟨1160644677347592,118015585972805,1034⟩,⟨0,0,1427⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell36Block0 : fourCells 1 11249 36 0 = fast25Blocks36 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell36Block1 : fourCells 1 11249 36 1 = fast25Blocks36 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell36Block2 : fourCells 1 11249 36 2 = fast25Blocks36 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell36Block3 : fourCells 1 11249 36 3 = fast25Blocks36 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell36Block4 : fourCells 1 11249 36 4 = fast25Blocks36 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell36Block5 : fourCells 1 11249 36 5 = fast25Blocks36 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell36Block6 : fourCells 1 11249 36 6 = fast25Blocks36 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell36Block7 : fourCells 1 11249 36 7 = fast25Blocks36 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell36Block8 : fourCells 1 11249 36 8 = fast25Blocks36 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell36Block9 : fourCells 1 11249 36 9 = fast25Blocks36 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell36Block10 : fourCells 1 11249 36 10 = fast25Blocks36 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell36Block11 : fourCells 1 11249 36 11 = fast25Blocks36 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell36 : weightedShellBall 1 11249 36 = fast25Shells 36 := by
  apply shell_from_blocks 1 11249 36 fast25Blocks36 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast25Shell36Block0
  · exact fast25Shell36Block1
  · exact fast25Shell36Block2
  · exact fast25Shell36Block3
  · exact fast25Shell36Block4
  · exact fast25Shell36Block5
  · exact fast25Shell36Block6
  · exact fast25Shell36Block7
  · exact fast25Shell36Block8
  · exact fast25Shell36Block9
  · exact fast25Shell36Block10
  · exact fast25Shell36Block11

private def fast25Blocks37 : Fin 12 → Ball := ![⟨48785936765832,4823643366187,1221⟩,⟨0,0,1010⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell37Block0 : fourCells 1 11249 37 0 = fast25Blocks37 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell37Block1 : fourCells 1 11249 37 1 = fast25Blocks37 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell37Block2 : fourCells 1 11249 37 2 = fast25Blocks37 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell37Block3 : fourCells 1 11249 37 3 = fast25Blocks37 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell37Block4 : fourCells 1 11249 37 4 = fast25Blocks37 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell37Block5 : fourCells 1 11249 37 5 = fast25Blocks37 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell37Block6 : fourCells 1 11249 37 6 = fast25Blocks37 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell37Block7 : fourCells 1 11249 37 7 = fast25Blocks37 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell37Block8 : fourCells 1 11249 37 8 = fast25Blocks37 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell37Block9 : fourCells 1 11249 37 9 = fast25Blocks37 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell37Block10 : fourCells 1 11249 37 10 = fast25Blocks37 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell37Block11 : fourCells 1 11249 37 11 = fast25Blocks37 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell37 : weightedShellBall 1 11249 37 = fast25Shells 37 := by
  apply shell_from_blocks 1 11249 37 fast25Blocks37 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast25Shell37Block0
  · exact fast25Shell37Block1
  · exact fast25Shell37Block2
  · exact fast25Shell37Block3
  · exact fast25Shell37Block4
  · exact fast25Shell37Block5
  · exact fast25Shell37Block6
  · exact fast25Shell37Block7
  · exact fast25Shell37Block8
  · exact fast25Shell37Block9
  · exact fast25Shell37Block10
  · exact fast25Shell37Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell38 : weightedShellBall 1 11249 38 = fast25Shells 38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell39 : weightedShellBall 1 11249 39 = fast25Shells 39 := by decide +kernel

private def fast25Blocks40 : Fin 12 → Ball := ![⟨3638528722,332235579,2049⟩,⟨0,0,748⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell40Block0 : fourCells 1 11249 40 0 = fast25Blocks40 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell40Block1 : fourCells 1 11249 40 1 = fast25Blocks40 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell40Block2 : fourCells 1 11249 40 2 = fast25Blocks40 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell40Block3 : fourCells 1 11249 40 3 = fast25Blocks40 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell40Block4 : fourCells 1 11249 40 4 = fast25Blocks40 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell40Block5 : fourCells 1 11249 40 5 = fast25Blocks40 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell40Block6 : fourCells 1 11249 40 6 = fast25Blocks40 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell40Block7 : fourCells 1 11249 40 7 = fast25Blocks40 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell40Block8 : fourCells 1 11249 40 8 = fast25Blocks40 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell40Block9 : fourCells 1 11249 40 9 = fast25Blocks40 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell40Block10 : fourCells 1 11249 40 10 = fast25Blocks40 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell40Block11 : fourCells 1 11249 40 11 = fast25Blocks40 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell40 : weightedShellBall 1 11249 40 = fast25Shells 40 := by
  apply shell_from_blocks 1 11249 40 fast25Blocks40 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast25Shell40Block0
  · exact fast25Shell40Block1
  · exact fast25Shell40Block2
  · exact fast25Shell40Block3
  · exact fast25Shell40Block4
  · exact fast25Shell40Block5
  · exact fast25Shell40Block6
  · exact fast25Shell40Block7
  · exact fast25Shell40Block8
  · exact fast25Shell40Block9
  · exact fast25Shell40Block10
  · exact fast25Shell40Block11

private def fast25Blocks41 : Fin 12 → Ball := ![⟨153356208,13654819,2441⟩,⟨0,0,1392⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell41Block0 : fourCells 1 11249 41 0 = fast25Blocks41 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell41Block1 : fourCells 1 11249 41 1 = fast25Blocks41 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell41Block2 : fourCells 1 11249 41 2 = fast25Blocks41 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell41Block3 : fourCells 1 11249 41 3 = fast25Blocks41 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell41Block4 : fourCells 1 11249 41 4 = fast25Blocks41 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell41Block5 : fourCells 1 11249 41 5 = fast25Blocks41 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell41Block6 : fourCells 1 11249 41 6 = fast25Blocks41 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell41Block7 : fourCells 1 11249 41 7 = fast25Blocks41 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell41Block8 : fourCells 1 11249 41 8 = fast25Blocks41 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell41Block9 : fourCells 1 11249 41 9 = fast25Blocks41 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell41Block10 : fourCells 1 11249 41 10 = fast25Blocks41 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell41Block11 : fourCells 1 11249 41 11 = fast25Blocks41 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell41 : weightedShellBall 1 11249 41 = fast25Shells 41 := by
  apply shell_from_blocks 1 11249 41 fast25Blocks41 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast25Shell41Block0
  · exact fast25Shell41Block1
  · exact fast25Shell41Block2
  · exact fast25Shell41Block3
  · exact fast25Shell41Block4
  · exact fast25Shell41Block5
  · exact fast25Shell41Block6
  · exact fast25Shell41Block7
  · exact fast25Shell41Block8
  · exact fast25Shell41Block9
  · exact fast25Shell41Block10
  · exact fast25Shell41Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell42 : weightedShellBall 1 11249 42 = fast25Shells 42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell43 : weightedShellBall 1 11249 43 = fast25Shells 43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell44 : weightedShellBall 1 11249 44 = fast25Shells 44 := by decide +kernel

private def fast25Blocks45 : Fin 12 → Ball := ![⟨425,51,4985⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell45Block0 : fourCells 1 11249 45 0 = fast25Blocks45 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell45Block1 : fourCells 1 11249 45 1 = fast25Blocks45 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell45Block2 : fourCells 1 11249 45 2 = fast25Blocks45 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell45Block3 : fourCells 1 11249 45 3 = fast25Blocks45 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell45Block4 : fourCells 1 11249 45 4 = fast25Blocks45 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell45Block5 : fourCells 1 11249 45 5 = fast25Blocks45 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell45Block6 : fourCells 1 11249 45 6 = fast25Blocks45 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell45Block7 : fourCells 1 11249 45 7 = fast25Blocks45 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell45Block8 : fourCells 1 11249 45 8 = fast25Blocks45 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell45Block9 : fourCells 1 11249 45 9 = fast25Blocks45 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell45Block10 : fourCells 1 11249 45 10 = fast25Blocks45 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell45Block11 : fourCells 1 11249 45 11 = fast25Blocks45 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell45 : weightedShellBall 1 11249 45 = fast25Shells 45 := by
  apply shell_from_blocks 1 11249 45 fast25Blocks45 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast25Shell45Block0
  · exact fast25Shell45Block1
  · exact fast25Shell45Block2
  · exact fast25Shell45Block3
  · exact fast25Shell45Block4
  · exact fast25Shell45Block5
  · exact fast25Shell45Block6
  · exact fast25Shell45Block7
  · exact fast25Shell45Block8
  · exact fast25Shell45Block9
  · exact fast25Shell45Block10
  · exact fast25Shell45Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell46 : weightedShellBall 1 11249 46 = fast25Shells 46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell47 : weightedShellBall 1 11249 47 = fast25Shells 47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell48 : weightedShellBall 1 11249 48 = fast25Shells 48 := by decide +kernel

private def fast25Blocks49 : Fin 12 → Ball := ![⟨0,0,7543⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell49Block0 : fourCells 1 11249 49 0 = fast25Blocks49 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell49Block1 : fourCells 1 11249 49 1 = fast25Blocks49 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell49Block2 : fourCells 1 11249 49 2 = fast25Blocks49 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell49Block3 : fourCells 1 11249 49 3 = fast25Blocks49 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell49Block4 : fourCells 1 11249 49 4 = fast25Blocks49 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell49Block5 : fourCells 1 11249 49 5 = fast25Blocks49 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell49Block6 : fourCells 1 11249 49 6 = fast25Blocks49 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell49Block7 : fourCells 1 11249 49 7 = fast25Blocks49 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell49Block8 : fourCells 1 11249 49 8 = fast25Blocks49 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell49Block9 : fourCells 1 11249 49 9 = fast25Blocks49 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell49Block10 : fourCells 1 11249 49 10 = fast25Blocks49 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell49Block11 : fourCells 1 11249 49 11 = fast25Blocks49 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell49 : weightedShellBall 1 11249 49 = fast25Shells 49 := by
  apply shell_from_blocks 1 11249 49 fast25Blocks49 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast25Shell49Block0
  · exact fast25Shell49Block1
  · exact fast25Shell49Block2
  · exact fast25Shell49Block3
  · exact fast25Shell49Block4
  · exact fast25Shell49Block5
  · exact fast25Shell49Block6
  · exact fast25Shell49Block7
  · exact fast25Shell49Block8
  · exact fast25Shell49Block9
  · exact fast25Shell49Block10
  · exact fast25Shell49Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast25Blocks50 : Fin 12 → Ball := ![⟨0,0,8371⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell50Block0 : fourCells 1 11249 50 0 = fast25Blocks50 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell50Block1 : fourCells 1 11249 50 1 = fast25Blocks50 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell50Block2 : fourCells 1 11249 50 2 = fast25Blocks50 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell50Block3 : fourCells 1 11249 50 3 = fast25Blocks50 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell50Block4 : fourCells 1 11249 50 4 = fast25Blocks50 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell50Block5 : fourCells 1 11249 50 5 = fast25Blocks50 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell50Block6 : fourCells 1 11249 50 6 = fast25Blocks50 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell50Block7 : fourCells 1 11249 50 7 = fast25Blocks50 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell50Block8 : fourCells 1 11249 50 8 = fast25Blocks50 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell50Block9 : fourCells 1 11249 50 9 = fast25Blocks50 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell50Block10 : fourCells 1 11249 50 10 = fast25Blocks50 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell50Block11 : fourCells 1 11249 50 11 = fast25Blocks50 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell50 : weightedShellBall 1 11249 50 = fast25Shells 50 := by
  apply shell_from_blocks 1 11249 50 fast25Blocks50 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast25Shell50Block0
  · exact fast25Shell50Block1
  · exact fast25Shell50Block2
  · exact fast25Shell50Block3
  · exact fast25Shell50Block4
  · exact fast25Shell50Block5
  · exact fast25Shell50Block6
  · exact fast25Shell50Block7
  · exact fast25Shell50Block8
  · exact fast25Shell50Block9
  · exact fast25Shell50Block10
  · exact fast25Shell50Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell51 : weightedShellBall 1 11249 51 = fast25Shells 51 := by decide +kernel

private def fast25Blocks52 : Fin 12 → Ball := ![⟨0,0,7921⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell52Block0 : fourCells 1 11249 52 0 = fast25Blocks52 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell52Block1 : fourCells 1 11249 52 1 = fast25Blocks52 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell52Block2 : fourCells 1 11249 52 2 = fast25Blocks52 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell52Block3 : fourCells 1 11249 52 3 = fast25Blocks52 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell52Block4 : fourCells 1 11249 52 4 = fast25Blocks52 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell52Block5 : fourCells 1 11249 52 5 = fast25Blocks52 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell52Block6 : fourCells 1 11249 52 6 = fast25Blocks52 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell52Block7 : fourCells 1 11249 52 7 = fast25Blocks52 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell52Block8 : fourCells 1 11249 52 8 = fast25Blocks52 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell52Block9 : fourCells 1 11249 52 9 = fast25Blocks52 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell52Block10 : fourCells 1 11249 52 10 = fast25Blocks52 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell52Block11 : fourCells 1 11249 52 11 = fast25Blocks52 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell52 : weightedShellBall 1 11249 52 = fast25Shells 52 := by
  apply shell_from_blocks 1 11249 52 fast25Blocks52 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast25Shell52Block0
  · exact fast25Shell52Block1
  · exact fast25Shell52Block2
  · exact fast25Shell52Block3
  · exact fast25Shell52Block4
  · exact fast25Shell52Block5
  · exact fast25Shell52Block6
  · exact fast25Shell52Block7
  · exact fast25Shell52Block8
  · exact fast25Shell52Block9
  · exact fast25Shell52Block10
  · exact fast25Shell52Block11

private def fast25Blocks53 : Fin 12 → Ball := ![⟨0,0,9525⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell53Block0 : fourCells 1 11249 53 0 = fast25Blocks53 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell53Block1 : fourCells 1 11249 53 1 = fast25Blocks53 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell53Block2 : fourCells 1 11249 53 2 = fast25Blocks53 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell53Block3 : fourCells 1 11249 53 3 = fast25Blocks53 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell53Block4 : fourCells 1 11249 53 4 = fast25Blocks53 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell53Block5 : fourCells 1 11249 53 5 = fast25Blocks53 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell53Block6 : fourCells 1 11249 53 6 = fast25Blocks53 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell53Block7 : fourCells 1 11249 53 7 = fast25Blocks53 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell53Block8 : fourCells 1 11249 53 8 = fast25Blocks53 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell53Block9 : fourCells 1 11249 53 9 = fast25Blocks53 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell53Block10 : fourCells 1 11249 53 10 = fast25Blocks53 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell53Block11 : fourCells 1 11249 53 11 = fast25Blocks53 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell53 : weightedShellBall 1 11249 53 = fast25Shells 53 := by
  apply shell_from_blocks 1 11249 53 fast25Blocks53 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast25Shell53Block0
  · exact fast25Shell53Block1
  · exact fast25Shell53Block2
  · exact fast25Shell53Block3
  · exact fast25Shell53Block4
  · exact fast25Shell53Block5
  · exact fast25Shell53Block6
  · exact fast25Shell53Block7
  · exact fast25Shell53Block8
  · exact fast25Shell53Block9
  · exact fast25Shell53Block10
  · exact fast25Shell53Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell54 : weightedShellBall 1 11249 54 = fast25Shells 54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell55 : weightedShellBall 1 11249 55 = fast25Shells 55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell56 : weightedShellBall 1 11249 56 = fast25Shells 56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell57 : weightedShellBall 1 11249 57 = fast25Shells 57 := by decide +kernel

private def fast25Blocks58 : Fin 12 → Ball := ![⟨0,0,11609⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell58Block0 : fourCells 1 11249 58 0 = fast25Blocks58 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell58Block1 : fourCells 1 11249 58 1 = fast25Blocks58 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell58Block2 : fourCells 1 11249 58 2 = fast25Blocks58 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell58Block3 : fourCells 1 11249 58 3 = fast25Blocks58 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell58Block4 : fourCells 1 11249 58 4 = fast25Blocks58 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell58Block5 : fourCells 1 11249 58 5 = fast25Blocks58 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell58Block6 : fourCells 1 11249 58 6 = fast25Blocks58 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell58Block7 : fourCells 1 11249 58 7 = fast25Blocks58 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell58Block8 : fourCells 1 11249 58 8 = fast25Blocks58 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell58Block9 : fourCells 1 11249 58 9 = fast25Blocks58 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell58Block10 : fourCells 1 11249 58 10 = fast25Blocks58 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell58Block11 : fourCells 1 11249 58 11 = fast25Blocks58 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell58 : weightedShellBall 1 11249 58 = fast25Shells 58 := by
  apply shell_from_blocks 1 11249 58 fast25Blocks58 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast25Shell58Block0
  · exact fast25Shell58Block1
  · exact fast25Shell58Block2
  · exact fast25Shell58Block3
  · exact fast25Shell58Block4
  · exact fast25Shell58Block5
  · exact fast25Shell58Block6
  · exact fast25Shell58Block7
  · exact fast25Shell58Block8
  · exact fast25Shell58Block9
  · exact fast25Shell58Block10
  · exact fast25Shell58Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell59 : weightedShellBall 1 11249 59 = fast25Shells 59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shell60 : weightedShellBall 1 11249 60 = fast25Shells 60 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast25Shells_correct : ∀ n : Fin 61, weightedShellBall 1 11249 n.val = fast25Shells n := by
  intro n
  fin_cases n
  · exact fast25Shell0
  · exact fast25Shell1
  · exact fast25Shell2
  · exact fast25Shell3
  · exact fast25Shell4
  · exact fast25Shell5
  · exact fast25Shell6
  · exact fast25Shell7
  · exact fast25Shell8
  · exact fast25Shell9
  · exact fast25Shell10
  · exact fast25Shell11
  · exact fast25Shell12
  · exact fast25Shell13
  · exact fast25Shell14
  · exact fast25Shell15
  · exact fast25Shell16
  · exact fast25Shell17
  · exact fast25Shell18
  · exact fast25Shell19
  · exact fast25Shell20
  · exact fast25Shell21
  · exact fast25Shell22
  · exact fast25Shell23
  · exact fast25Shell24
  · exact fast25Shell25
  · exact fast25Shell26
  · exact fast25Shell27
  · exact fast25Shell28
  · exact fast25Shell29
  · exact fast25Shell30
  · exact fast25Shell31
  · exact fast25Shell32
  · exact fast25Shell33
  · exact fast25Shell34
  · exact fast25Shell35
  · exact fast25Shell36
  · exact fast25Shell37
  · exact fast25Shell38
  · exact fast25Shell39
  · exact fast25Shell40
  · exact fast25Shell41
  · exact fast25Shell42
  · exact fast25Shell43
  · exact fast25Shell44
  · exact fast25Shell45
  · exact fast25Shell46
  · exact fast25Shell47
  · exact fast25Shell48
  · exact fast25Shell49
  · exact fast25Shell50
  · exact fast25Shell51
  · exact fast25Shell52
  · exact fast25Shell53
  · exact fast25Shell54
  · exact fast25Shell55
  · exact fast25Shell56
  · exact fast25Shell57
  · exact fast25Shell58
  · exact fast25Shell59
  · exact fast25Shell60

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private def endpointCert25 : endpointGuard 1 2 true := by
  have h := endpointSum_eq_table 1 11249 fast25Shells fast25Shells_correct
  unfold endpointGuard
  rw [show endpointMilli 1 2 true = 11249 by decide, h]
  decide +kernel

end A263979EndpointRuntime
namespace A263979EndpointRuntime

def fast26Shells : Fin 61 → Ball := ![⟨0,0,0⟩,⟨-2577167627162040171076944637155122058163558017026523577485079216,22934111278815609509957748054152929131357004119041847313678016644,30990844792⟩,⟨2385420161276290730412362358303065032678268028565353221764216064,16093224357875345635669856555640315094394792098111961525712728064,20964883712⟩,⟨0,0,0⟩,⟨235924809668747945802023016741524927200873995079771329802836992,330838782095260164762688029524424471133531114008759083024908288,15606347776⟩,⟨-44191663773722919114966235917265320611240457879813893670735624,-44992749033114807398436668413077966464824998766732865990318232,107865702304⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨11761593812820374522648997086338110100529029062410452041728,6713100666827086320268964572063007259971439586878005346304,11022876672⟩,⟨753008786835448053860434314293486491082569177110485011932,375985719364920508520777834438608113534956850972102015696,26623199556⟩,⟨-77374317208046943277933108889042776637827325946672302336,-34356450776795378601092916876716351905234667864728390144,74777134592⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-142314583182231193307720377418294737793393149221808,-47509167145434567591260861498143895743060411713784,5247614016⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1303420310931817983429916937046230763844795891712,348920846011939542886902054777045007989327265792,7565475840⟩,⟨-51435688795099051379546152939786630950033508328,-12917381372432099612573589595214797712238474064,10330141752⟩,⟨3487962700734406107704011043816930202011897088,824947271493561835511306697640622205222089472,19392846336⟩,⟨0,0,0⟩,⟨-15126976946723112022371062847806716828645376,-3204688510608430946590028079483849745035264,54361980928⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨4889489837773300357626365564592045252,821787536086720693761048963068235924,376334760516⟩,⟨-2157977858120113008807274373830656,-348305234954589200927791604335616,3279309440⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-28755908596661419034392639935968,-4147657190587564616123533606608,874813639144⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1566397281607188769822212096,204214436821714032941596672,7214202880⟩,⟨0,0,0⟩,⟨-2661190129867731045413248,-326051848288552429939840,9658800384⟩,⟨0,0,0⟩,⟨7774752626574838649856,898467202099920162816,17259734016⟩,⟨180183562545685154176,20247410211553738664,8766629496⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-62682859875631104,-6504868708614144,51357220864⟩,⟨2189802700257248,221594076576592,58906907808⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-10981486872,-1161769392,142869974040⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,197871029524⟩,⟨0,0,426781060992⟩,⟨0,0,0⟩,⟨0,0,4188411904⟩,⟨0,0,396100907736⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1141047067648⟩,⟨0,0,0⟩,⟨0,0,0⟩]

end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell0 : weightedShellBall 1 12784 0 = fast26Shells 0 := by decide +kernel

private def fast26Blocks1 : Fin 12 → Ball := ![⟨-7440900657151272920617657709047848310611213071261965337019672587,2397903675744951473227753195245570298362101064352248268596779080,1949⟩,⟨10549161461741431792765607657377612179626374325679998948851730009,7694937231551026701107603300847472437914381977645991672002815450,1818⟩,⟨-2479368847797937474649360279022160774361325527621106930440639249,-5056417629781230055311058747827434106367266078937712757441059123,1689⟩,⟨-1473222423745700962271548201183970493712704259184667687406807014,732647169227733138099544689595619621408751758259344133646334395,707⟩,⟨200000384175375611699502107116010452544424322599758320218255150,-33749830263035607987056390524587932079264154091927588793805164,3487⟩,⟨41893499698285911013279355041101840819416011788485713142605,-1801621768945206021638118035186201074397633498849328854177687,9106⟩,⟨-3717620041620257533655111998493568634604430946958024343569,8824902470007780363038722945676002674929332958318537148806,96144⟩,⟨107937797283630426360936267786986396796821407794251231,90933157547683446261360704925617434453691873422861760,296144⟩,⟨-552632889717712308188054745312413008520011606076,-1230953757403372281895776946492112925725660868624,6364546⟩,⟨-67420094258039211386171864384155321600,2624753678545243678067599715162224696,17487536⟩,⟨2008340195738561760109741296,978354546290043247801250572,2171750444⟩,⟨0,0,5551697628⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell1Block0 : fourCells 1 12784 1 0 = fast26Blocks1 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell1Block1 : fourCells 1 12784 1 1 = fast26Blocks1 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell1Block2 : fourCells 1 12784 1 2 = fast26Blocks1 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell1Block3 : fourCells 1 12784 1 3 = fast26Blocks1 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell1Block4 : fourCells 1 12784 1 4 = fast26Blocks1 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell1Block5 : fourCells 1 12784 1 5 = fast26Blocks1 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell1Block6 : fourCells 1 12784 1 6 = fast26Blocks1 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell1Block7 : fourCells 1 12784 1 7 = fast26Blocks1 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell1Block8 : fourCells 1 12784 1 8 = fast26Blocks1 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell1Block9 : fourCells 1 12784 1 9 = fast26Blocks1 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell1Block10 : fourCells 1 12784 1 10 = fast26Blocks1 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell1Block11 : fourCells 1 12784 1 11 = fast26Blocks1 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell1 : weightedShellBall 1 12784 1 = fast26Shells 1 := by
  apply shell_from_blocks 1 12784 1 fast26Blocks1 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast26Shell1Block0
  · exact fast26Shell1Block1
  · exact fast26Shell1Block2
  · exact fast26Shell1Block3
  · exact fast26Shell1Block4
  · exact fast26Shell1Block5
  · exact fast26Shell1Block6
  · exact fast26Shell1Block7
  · exact fast26Shell1Block8
  · exact fast26Shell1Block9
  · exact fast26Shell1Block10
  · exact fast26Shell1Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast26Blocks2 : Fin 12 → Ball := ![⟨-26751355187065355038012374789088788553669616370314811852159054,247440902066663726907565715609212087940796712419969716345019224,114⟩,⟨72335996641678834082898433139855179285178350559329199192497263,7410668830827683649823858513006537916900868618693057056720238,89⟩,⟨-8268698352574842252434340495153345024498145228800658384738100,-3461016723357963094121664939546366016713138091471490028173927,257⟩,⟨-44100318725896269531723869813309654771058701017402985121667,66318345501821879270927116413594812632205243289357755474462,493⟩,⟨347238514919885869074599653681692588029664554847532161875,-241921887502409230487361663513835814994700217226794364256,4780⟩,⟨-1885609330027114941993545292968135169553148719445124,-5945550410933872023588480218901996674127131546600252,12931⟩,⟨-8416068794375714515686720672868903157012607958,59034967030274357354954495089190975874379430541,280593⟩,⟨2580740034422391117320795332970102571,1493688707880490276706949142808579460,830087⟩,⟨-51931931259756556650623930,-83966396181061901136824114,90675880⟩,⟨0,0,235771084⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell2Block0 : fourCells 1 12784 2 0 = fast26Blocks2 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell2Block1 : fourCells 1 12784 2 1 = fast26Blocks2 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell2Block2 : fourCells 1 12784 2 2 = fast26Blocks2 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell2Block3 : fourCells 1 12784 2 3 = fast26Blocks2 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell2Block4 : fourCells 1 12784 2 4 = fast26Blocks2 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell2Block5 : fourCells 1 12784 2 5 = fast26Blocks2 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell2Block6 : fourCells 1 12784 2 6 = fast26Blocks2 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell2Block7 : fourCells 1 12784 2 7 = fast26Blocks2 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell2Block8 : fourCells 1 12784 2 8 = fast26Blocks2 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell2Block9 : fourCells 1 12784 2 9 = fast26Blocks2 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell2Block10 : fourCells 1 12784 2 10 = fast26Blocks2 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell2Block11 : fourCells 1 12784 2 11 = fast26Blocks2 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell2 : weightedShellBall 1 12784 2 = fast26Shells 2 := by
  apply shell_from_blocks 1 12784 2 fast26Blocks2 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast26Shell2Block0
  · exact fast26Shell2Block1
  · exact fast26Shell2Block2
  · exact fast26Shell2Block3
  · exact fast26Shell2Block4
  · exact fast26Shell2Block5
  · exact fast26Shell2Block6
  · exact fast26Shell2Block7
  · exact fast26Shell2Block8
  · exact fast26Shell2Block9
  · exact fast26Shell2Block10
  · exact fast26Shell2Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell3 : weightedShellBall 1 12784 3 = fast26Shells 3 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast26Blocks4 : Fin 12 → Ball := ![⟨227200710635529060180654809746268899453489686201163987429463,324520336520979670992965339860487058929789165096155601528998,73⟩,⟨3213295613226200256768677326946470767784389775029031571469,-1436428601044109618438503610675151399880645518496484730892,84⟩,⟨-18684236694586163836396541528628611582476922794661409864,839953328926044032712786133829156419996616782481367144,313⟩,⟨-69925716650201701413965624076778855377401207786528,266640024042432067424991192195909567760593529354855,656⟩,⟨1708198902774318614786131806252876447103069479,-2006809928970895528141396012031783189272558188,13540⟩,⟨-61149690466902862868902636088224617,-116732963019257899021309471031413270,35855⟩,⟨-42252616829718975388819,4363011947661803968467865,4008654⟩,⟨0,0,11181399⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell4Block0 : fourCells 1 12784 4 0 = fast26Blocks4 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell4Block1 : fourCells 1 12784 4 1 = fast26Blocks4 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell4Block2 : fourCells 1 12784 4 2 = fast26Blocks4 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell4Block3 : fourCells 1 12784 4 3 = fast26Blocks4 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell4Block4 : fourCells 1 12784 4 4 = fast26Blocks4 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell4Block5 : fourCells 1 12784 4 5 = fast26Blocks4 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell4Block6 : fourCells 1 12784 4 6 = fast26Blocks4 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell4Block7 : fourCells 1 12784 4 7 = fast26Blocks4 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell4Block8 : fourCells 1 12784 4 8 = fast26Blocks4 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell4Block9 : fourCells 1 12784 4 9 = fast26Blocks4 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell4Block10 : fourCells 1 12784 4 10 = fast26Blocks4 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell4Block11 : fourCells 1 12784 4 11 = fast26Blocks4 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell4 : weightedShellBall 1 12784 4 = fast26Shells 4 := by
  apply shell_from_blocks 1 12784 4 fast26Blocks4 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast26Shell4Block0
  · exact fast26Shell4Block1
  · exact fast26Shell4Block2
  · exact fast26Shell4Block3
  · exact fast26Shell4Block4
  · exact fast26Shell4Block5
  · exact fast26Shell4Block6
  · exact fast26Shell4Block7
  · exact fast26Shell4Block8
  · exact fast26Shell4Block9
  · exact fast26Shell4Block10
  · exact fast26Shell4Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast26Blocks5 : Fin 12 → Ball := ![⟨10459612330738967801914193330643591281309904700425360581237,10685513992375903838997569626337164683515901445213377912610,73⟩,⟨22309450805390920174622443121326571816073083573292118478,-13613695915685716353727962954536304068594283398195997679,87⟩,⟨-28097071667774397129455737855417343312089072332130885,4123141524450285547355155296462673656567057864406645,367⟩,⟨-3307860359684140355993324319697304923676529814,17519149796188269297565393602432473266435055893,793⟩,⟨4453158144261271291850972067028525300005,-5828834305605776908800845378050164511329,25041⟩,⟨-338360799600353410778096271,-594146461213397971838072174,65558⟩,⟨699792265489,42272669685711,16890458⟩,⟨0,0,8602467⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell5Block0 : fourCells 1 12784 5 0 = fast26Blocks5 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell5Block1 : fourCells 1 12784 5 1 = fast26Blocks5 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell5Block2 : fourCells 1 12784 5 2 = fast26Blocks5 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell5Block3 : fourCells 1 12784 5 3 = fast26Blocks5 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell5Block4 : fourCells 1 12784 5 4 = fast26Blocks5 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell5Block5 : fourCells 1 12784 5 5 = fast26Blocks5 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell5Block6 : fourCells 1 12784 5 6 = fast26Blocks5 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell5Block7 : fourCells 1 12784 5 7 = fast26Blocks5 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell5Block8 : fourCells 1 12784 5 8 = fast26Blocks5 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell5Block9 : fourCells 1 12784 5 9 = fast26Blocks5 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell5Block10 : fourCells 1 12784 5 10 = fast26Blocks5 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell5Block11 : fourCells 1 12784 5 11 = fast26Blocks5 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell5 : weightedShellBall 1 12784 5 = fast26Shells 5 := by
  apply shell_from_blocks 1 12784 5 fast26Blocks5 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast26Shell5Block0
  · exact fast26Shell5Block1
  · exact fast26Shell5Block2
  · exact fast26Shell5Block3
  · exact fast26Shell5Block4
  · exact fast26Shell5Block5
  · exact fast26Shell5Block6
  · exact fast26Shell5Block7
  · exact fast26Shell5Block8
  · exact fast26Shell5Block9
  · exact fast26Shell5Block10
  · exact fast26Shell5Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell6 : weightedShellBall 1 12784 6 = fast26Shells 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell7 : weightedShellBall 1 12784 7 = fast26Shells 7 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast26Blocks8 : Fin 12 → Ball := ![⟨717861808635767475666698571569693174404413977316384261,409743458682182233691063927767960403800844360205058713,78⟩,⟨8907589954117833147188480813526186613044799476337,-8310595055404304677714835735216485953912975481302,95⟩,⟨-111196781325973576990626892925892857753103939,34643575897662806283658454561465623550002464,688⟩,⟨-471481989543103963839030599141683,5804775465858392830767177573984189,1627⟩,⟨104586614197362721397966,-162001749882062631029558,190261⟩,⟨0,0,480034⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell8Block0 : fourCells 1 12784 8 0 = fast26Blocks8 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell8Block1 : fourCells 1 12784 8 1 = fast26Blocks8 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell8Block2 : fourCells 1 12784 8 2 = fast26Blocks8 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell8Block3 : fourCells 1 12784 8 3 = fast26Blocks8 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell8Block4 : fourCells 1 12784 8 4 = fast26Blocks8 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell8Block5 : fourCells 1 12784 8 5 = fast26Blocks8 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell8Block6 : fourCells 1 12784 8 6 = fast26Blocks8 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell8Block7 : fourCells 1 12784 8 7 = fast26Blocks8 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell8Block8 : fourCells 1 12784 8 8 = fast26Blocks8 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell8Block9 : fourCells 1 12784 8 9 = fast26Blocks8 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell8Block10 : fourCells 1 12784 8 10 = fast26Blocks8 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell8Block11 : fourCells 1 12784 8 11 = fast26Blocks8 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell8 : weightedShellBall 1 12784 8 = fast26Shells 8 := by
  apply shell_from_blocks 1 12784 8 fast26Blocks8 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast26Shell8Block0
  · exact fast26Shell8Block1
  · exact fast26Shell8Block2
  · exact fast26Shell8Block3
  · exact fast26Shell8Block4
  · exact fast26Shell8Block5
  · exact fast26Shell8Block6
  · exact fast26Shell8Block7
  · exact fast26Shell8Block8
  · exact fast26Shell8Block9
  · exact fast26Shell8Block10
  · exact fast26Shell8Block11

private def fast26Blocks9 : Fin 12 → Ball := ![⟨28692538721005969918710543228238312079501772495084319,14326609308512992225472961204979632128347348641720544,78⟩,⟨68611726889371289350562787544715488764707870393,-69171214121089443670275657233614485845093741419,99⟩,⟨-182636234808802997787618699600219800971012,62830910943994958131498982830226574394142,892⟩,⟨-25624304901607604951409149807,416080180919101692728050520176,2152⟩,⟨316153407712031410,-505755405781028559,387940⟩,⟨0,0,623288⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell9Block0 : fourCells 1 12784 9 0 = fast26Blocks9 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell9Block1 : fourCells 1 12784 9 1 = fast26Blocks9 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell9Block2 : fourCells 1 12784 9 2 = fast26Blocks9 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell9Block3 : fourCells 1 12784 9 3 = fast26Blocks9 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell9Block4 : fourCells 1 12784 9 4 = fast26Blocks9 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell9Block5 : fourCells 1 12784 9 5 = fast26Blocks9 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell9Block6 : fourCells 1 12784 9 6 = fast26Blocks9 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell9Block7 : fourCells 1 12784 9 7 = fast26Blocks9 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell9Block8 : fourCells 1 12784 9 8 = fast26Blocks9 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell9Block9 : fourCells 1 12784 9 9 = fast26Blocks9 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell9Block10 : fourCells 1 12784 9 10 = fast26Blocks9 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell9Block11 : fourCells 1 12784 9 11 = fast26Blocks9 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell9 : weightedShellBall 1 12784 9 = fast26Shells 9 := by
  apply shell_from_blocks 1 12784 9 fast26Blocks9 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast26Shell9Block0
  · exact fast26Shell9Block1
  · exact fast26Shell9Block2
  · exact fast26Shell9Block3
  · exact fast26Shell9Block4
  · exact fast26Shell9Block5
  · exact fast26Shell9Block6
  · exact fast26Shell9Block7
  · exact fast26Shell9Block8
  · exact fast26Shell9Block9
  · exact fast26Shell9Block10
  · exact fast26Shell9Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast26Blocks10 : Fin 12 → Ball := ![⟨1147033339821029312369568236355605625100354657788853,509317031234201026988749919061800329022565803660295,80⟩,⟨537196099611866786645762160109608656732975060,-576407532067043595410087137233613013121230525,101⟩,⟨-303982378949922105751123660952380369616,112625104254214349110566118961658576118,1177⟩,⟨-1386499065540442694017865,30185422731755141882875272,2886⟩,⟨971888478174,-1595801313436,800231⟩,⟨0,0,304057⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell10Block0 : fourCells 1 12784 10 0 = fast26Blocks10 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell10Block1 : fourCells 1 12784 10 1 = fast26Blocks10 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell10Block2 : fourCells 1 12784 10 2 = fast26Blocks10 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell10Block3 : fourCells 1 12784 10 3 = fast26Blocks10 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell10Block4 : fourCells 1 12784 10 4 = fast26Blocks10 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell10Block5 : fourCells 1 12784 10 5 = fast26Blocks10 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell10Block6 : fourCells 1 12784 10 6 = fast26Blocks10 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell10Block7 : fourCells 1 12784 10 7 = fast26Blocks10 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell10Block8 : fourCells 1 12784 10 8 = fast26Blocks10 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell10Block9 : fourCells 1 12784 10 9 = fast26Blocks10 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell10Block10 : fourCells 1 12784 10 10 = fast26Blocks10 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell10Block11 : fourCells 1 12784 10 11 = fast26Blocks10 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell10 : weightedShellBall 1 12784 10 = fast26Shells 10 := by
  apply shell_from_blocks 1 12784 10 fast26Blocks10 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast26Shell10Block0
  · exact fast26Shell10Block1
  · exact fast26Shell10Block2
  · exact fast26Shell10Block3
  · exact fast26Shell10Block4
  · exact fast26Shell10Block5
  · exact fast26Shell10Block6
  · exact fast26Shell10Block7
  · exact fast26Shell10Block8
  · exact fast26Shell10Block9
  · exact fast26Shell10Block10
  · exact fast26Shell10Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell11 : weightedShellBall 1 12784 11 = fast26Shells 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell12 : weightedShellBall 1 12784 12 = fast26Shells 12 := by decide +kernel

private def fast26Blocks13 : Fin 12 → Ball := ![⟨74432313102360376718653369805720378163290204935,24847891105891616814371469021850902122814368501,88⟩,⟨277467654740931529157309848442971786791,-339450944022893588838267082120499481164,119⟩,⟨-1486927797802834233871377283442,634913783779880548460577749909,2970⟩,⟨-165118416850,12155862808211,7432⟩,⟨0,0,2733959⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell13Block0 : fourCells 1 12784 13 0 = fast26Blocks13 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell13Block1 : fourCells 1 12784 13 1 = fast26Blocks13 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell13Block2 : fourCells 1 12784 13 2 = fast26Blocks13 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell13Block3 : fourCells 1 12784 13 3 = fast26Blocks13 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell13Block4 : fourCells 1 12784 13 4 = fast26Blocks13 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell13Block5 : fourCells 1 12784 13 5 = fast26Blocks13 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell13Block6 : fourCells 1 12784 13 6 = fast26Blocks13 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell13Block7 : fourCells 1 12784 13 7 = fast26Blocks13 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell13Block8 : fourCells 1 12784 13 8 = fast26Blocks13 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell13Block9 : fourCells 1 12784 13 9 = fast26Blocks13 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell13Block10 : fourCells 1 12784 13 10 = fast26Blocks13 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell13Block11 : fourCells 1 12784 13 11 = fast26Blocks13 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell13 : weightedShellBall 1 12784 13 = fast26Shells 13 := by
  apply shell_from_blocks 1 12784 13 fast26Blocks13 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast26Shell13Block0
  · exact fast26Shell13Block1
  · exact fast26Shell13Block2
  · exact fast26Shell13Block3
  · exact fast26Shell13Block4
  · exact fast26Shell13Block5
  · exact fast26Shell13Block6
  · exact fast26Shell13Block7
  · exact fast26Shell13Block8
  · exact fast26Shell13Block9
  · exact fast26Shell13Block10
  · exact fast26Shell13Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell14 : weightedShellBall 1 12784 14 = fast26Shells 14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell15 : weightedShellBall 1 12784 15 = fast26Shells 15 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast26Blocks16 : Fin 12 → Ball := ![⟨4972153895917031842726652387627874761564172,1331027397407038717260823181613636582205157,102⟩,⟨154661514481385363028812024290942,-205731256910928548426419630556780,148⟩,⟨-7732052085555026803616,3583053797970609346066,8179⟩,⟨0,0,20431⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell16Block0 : fourCells 1 12784 16 0 = fast26Blocks16 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell16Block1 : fourCells 1 12784 16 1 = fast26Blocks16 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell16Block2 : fourCells 1 12784 16 2 = fast26Blocks16 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell16Block3 : fourCells 1 12784 16 3 = fast26Blocks16 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell16Block4 : fourCells 1 12784 16 4 = fast26Blocks16 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell16Block5 : fourCells 1 12784 16 5 = fast26Blocks16 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell16Block6 : fourCells 1 12784 16 6 = fast26Blocks16 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell16Block7 : fourCells 1 12784 16 7 = fast26Blocks16 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell16Block8 : fourCells 1 12784 16 8 = fast26Blocks16 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell16Block9 : fourCells 1 12784 16 9 = fast26Blocks16 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell16Block10 : fourCells 1 12784 16 10 = fast26Blocks16 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell16Block11 : fourCells 1 12784 16 11 = fast26Blocks16 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell16 : weightedShellBall 1 12784 16 = fast26Shells 16 := by
  apply shell_from_blocks 1 12784 16 fast26Blocks16 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast26Shell16Block0
  · exact fast26Shell16Block1
  · exact fast26Shell16Block2
  · exact fast26Shell16Block3
  · exact fast26Shell16Block4
  · exact fast26Shell16Block5
  · exact fast26Shell16Block6
  · exact fast26Shell16Block7
  · exact fast26Shell16Block8
  · exact fast26Shell16Block9
  · exact fast26Shell16Block10
  · exact fast26Shell16Block11

private def fast26Blocks17 : Fin 12 → Ball := ![⟨202956567421527624281110360712200479429072,50969811913554116709217836046907197243246,107⟩,⟨1288166067186542296189095914779,-1750952102648938437622036981092,160⟩,⟨-13525456278433301672,6395152539698919948,11600⟩,⟨0,0,28894⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell17Block0 : fourCells 1 12784 17 0 = fast26Blocks17 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell17Block1 : fourCells 1 12784 17 1 = fast26Blocks17 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell17Block2 : fourCells 1 12784 17 2 = fast26Blocks17 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell17Block3 : fourCells 1 12784 17 3 = fast26Blocks17 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell17Block4 : fourCells 1 12784 17 4 = fast26Blocks17 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell17Block5 : fourCells 1 12784 17 5 = fast26Blocks17 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell17Block6 : fourCells 1 12784 17 6 = fast26Blocks17 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell17Block7 : fourCells 1 12784 17 7 = fast26Blocks17 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell17Block8 : fourCells 1 12784 17 8 = fast26Blocks17 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell17Block9 : fourCells 1 12784 17 9 = fast26Blocks17 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell17Block10 : fourCells 1 12784 17 10 = fast26Blocks17 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell17Block11 : fourCells 1 12784 17 11 = fast26Blocks17 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell17 : weightedShellBall 1 12784 17 = fast26Shells 17 := by
  apply shell_from_blocks 1 12784 17 fast26Blocks17 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast26Shell17Block0
  · exact fast26Shell17Block1
  · exact fast26Shell17Block2
  · exact fast26Shell17Block3
  · exact fast26Shell17Block4
  · exact fast26Shell17Block5
  · exact fast26Shell17Block6
  · exact fast26Shell17Block7
  · exact fast26Shell17Block8
  · exact fast26Shell17Block9
  · exact fast26Shell17Block10
  · exact fast26Shell17Block11

private def fast26Blocks18 : Fin 12 → Ball := ![⟨8306571741945490503768541938081433189796,1964609223774565130475832792999198925879,114⟩,⟨10780709899394107588862043292,-14939512450517725921159634383,176⟩,⟨-23751867592229516,11430503841817572,16530⟩,⟨0,0,29364⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell18Block0 : fourCells 1 12784 18 0 = fast26Blocks18 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell18Block1 : fourCells 1 12784 18 1 = fast26Blocks18 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell18Block2 : fourCells 1 12784 18 2 = fast26Blocks18 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell18Block3 : fourCells 1 12784 18 3 = fast26Blocks18 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell18Block4 : fourCells 1 12784 18 4 = fast26Blocks18 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell18Block5 : fourCells 1 12784 18 5 = fast26Blocks18 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell18Block6 : fourCells 1 12784 18 6 = fast26Blocks18 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell18Block7 : fourCells 1 12784 18 7 = fast26Blocks18 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell18Block8 : fourCells 1 12784 18 8 = fast26Blocks18 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell18Block9 : fourCells 1 12784 18 9 = fast26Blocks18 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell18Block10 : fourCells 1 12784 18 10 = fast26Blocks18 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell18Block11 : fourCells 1 12784 18 11 = fast26Blocks18 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell18 : weightedShellBall 1 12784 18 = fast26Shells 18 := by
  apply shell_from_blocks 1 12784 18 fast26Blocks18 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast26Shell18Block0
  · exact fast26Shell18Block1
  · exact fast26Shell18Block2
  · exact fast26Shell18Block3
  · exact fast26Shell18Block4
  · exact fast26Shell18Block5
  · exact fast26Shell18Block6
  · exact fast26Shell18Block7
  · exact fast26Shell18Block8
  · exact fast26Shell18Block9
  · exact fast26Shell18Block10
  · exact fast26Shell18Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell19 : weightedShellBall 1 12784 19 = fast26Shells 19 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast26Blocks20 : Fin 12 → Ball := ![⟨14015596228210136001175930704649216315,2969239680874952512656135827803509346,132⟩,⟨764458356081762420491792,-1094973491691560518659109,216⟩,⟨-73985033626,36672404997,33932⟩,⟨0,0,16088⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell20Block0 : fourCells 1 12784 20 0 = fast26Blocks20 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell20Block1 : fourCells 1 12784 20 1 = fast26Blocks20 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell20Block2 : fourCells 1 12784 20 2 = fast26Blocks20 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell20Block3 : fourCells 1 12784 20 3 = fast26Blocks20 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell20Block4 : fourCells 1 12784 20 4 = fast26Blocks20 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell20Block5 : fourCells 1 12784 20 5 = fast26Blocks20 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell20Block6 : fourCells 1 12784 20 6 = fast26Blocks20 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell20Block7 : fourCells 1 12784 20 7 = fast26Blocks20 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell20Block8 : fourCells 1 12784 20 8 = fast26Blocks20 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell20Block9 : fourCells 1 12784 20 9 = fast26Blocks20 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell20Block10 : fourCells 1 12784 20 10 = fast26Blocks20 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell20Block11 : fourCells 1 12784 20 11 = fast26Blocks20 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell20 : weightedShellBall 1 12784 20 = fast26Shells 20 := by
  apply shell_from_blocks 1 12784 20 fast26Blocks20 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast26Shell20Block0
  · exact fast26Shell20Block1
  · exact fast26Shell20Block2
  · exact fast26Shell20Block3
  · exact fast26Shell20Block4
  · exact fast26Shell20Block5
  · exact fast26Shell20Block6
  · exact fast26Shell20Block7
  · exact fast26Shell20Block8
  · exact fast26Shell20Block9
  · exact fast26Shell20Block10
  · exact fast26Shell20Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell21 : weightedShellBall 1 12784 21 = fast26Shells 21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell22 : weightedShellBall 1 12784 22 = fast26Shells 22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell23 : weightedShellBall 1 12784 23 = fast26Shells 23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell24 : weightedShellBall 1 12784 24 = fast26Shells 24 := by decide +kernel

private def fast26Blocks25 : Fin 12 → Ball := ![⟨1697053634494010149761481492818,285227614980168030567660391125,216⟩,⟨34187216174025,-52014183753534,402⟩,⟨0,0,130001⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell25Block0 : fourCells 1 12784 25 0 = fast26Blocks25 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell25Block1 : fourCells 1 12784 25 1 = fast26Blocks25 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell25Block2 : fourCells 1 12784 25 2 = fast26Blocks25 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell25Block3 : fourCells 1 12784 25 3 = fast26Blocks25 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell25Block4 : fourCells 1 12784 25 4 = fast26Blocks25 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell25Block5 : fourCells 1 12784 25 5 = fast26Blocks25 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell25Block6 : fourCells 1 12784 25 6 = fast26Blocks25 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell25Block7 : fourCells 1 12784 25 7 = fast26Blocks25 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell25Block8 : fourCells 1 12784 25 8 = fast26Blocks25 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell25Block9 : fourCells 1 12784 25 9 = fast26Blocks25 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell25Block10 : fourCells 1 12784 25 10 = fast26Blocks25 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell25Block11 : fourCells 1 12784 25 11 = fast26Blocks25 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell25 : weightedShellBall 1 12784 25 = fast26Shells 25 := by
  apply shell_from_blocks 1 12784 25 fast26Blocks25 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast26Shell25Block0
  · exact fast26Shell25Block1
  · exact fast26Shell25Block2
  · exact fast26Shell25Block3
  · exact fast26Shell25Block4
  · exact fast26Shell25Block5
  · exact fast26Shell25Block6
  · exact fast26Shell25Block7
  · exact fast26Shell25Block8
  · exact fast26Shell25Block9
  · exact fast26Shell25Block10
  · exact fast26Shell25Block11

private def fast26Blocks26 : Fin 12 → Ball := ![⟨70540594211562271176741743387,11385500619593005187677724505,243⟩,⟨293161315381,-450236837857,462⟩,⟨0,0,106490⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell26Block0 : fourCells 1 12784 26 0 = fast26Blocks26 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell26Block1 : fourCells 1 12784 26 1 = fast26Blocks26 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell26Block2 : fourCells 1 12784 26 2 = fast26Blocks26 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell26Block3 : fourCells 1 12784 26 3 = fast26Blocks26 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell26Block4 : fourCells 1 12784 26 4 = fast26Blocks26 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell26Block5 : fourCells 1 12784 26 5 = fast26Blocks26 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell26Block6 : fourCells 1 12784 26 6 = fast26Blocks26 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell26Block7 : fourCells 1 12784 26 7 = fast26Blocks26 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell26Block8 : fourCells 1 12784 26 8 = fast26Blocks26 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell26Block9 : fourCells 1 12784 26 9 = fast26Blocks26 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell26Block10 : fourCells 1 12784 26 10 = fast26Blocks26 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell26Block11 : fourCells 1 12784 26 11 = fast26Blocks26 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell26 : weightedShellBall 1 12784 26 = fast26Shells 26 := by
  apply shell_from_blocks 1 12784 26 fast26Blocks26 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast26Shell26Block0
  · exact fast26Shell26Block1
  · exact fast26Shell26Block2
  · exact fast26Shell26Block3
  · exact fast26Shell26Block4
  · exact fast26Shell26Block5
  · exact fast26Shell26Block6
  · exact fast26Shell26Block7
  · exact fast26Shell26Block8
  · exact fast26Shell26Block9
  · exact fast26Shell26Block10
  · exact fast26Shell26Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell27 : weightedShellBall 1 12784 27 = fast26Shells 27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell28 : weightedShellBall 1 12784 28 = fast26Shells 28 := by decide +kernel

private def fast26Blocks29 : Fin 12 → Ball := ![⟨5106395159929874572454369,736529556416925210461026,359⟩,⟨186915,-294172,721⟩,⟨0,0,154267⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell29Block0 : fourCells 1 12784 29 0 = fast26Blocks29 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell29Block1 : fourCells 1 12784 29 1 = fast26Blocks29 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell29Block2 : fourCells 1 12784 29 2 = fast26Blocks29 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell29Block3 : fourCells 1 12784 29 3 = fast26Blocks29 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell29Block4 : fourCells 1 12784 29 4 = fast26Blocks29 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell29Block5 : fourCells 1 12784 29 5 = fast26Blocks29 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell29Block6 : fourCells 1 12784 29 6 = fast26Blocks29 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell29Block7 : fourCells 1 12784 29 7 = fast26Blocks29 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell29Block8 : fourCells 1 12784 29 8 = fast26Blocks29 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell29Block9 : fourCells 1 12784 29 9 = fast26Blocks29 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell29Block10 : fourCells 1 12784 29 10 = fast26Blocks29 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell29Block11 : fourCells 1 12784 29 11 = fast26Blocks29 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell29 : weightedShellBall 1 12784 29 = fast26Shells 29 := by
  apply shell_from_blocks 1 12784 29 fast26Blocks29 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast26Shell29Block0
  · exact fast26Shell29Block1
  · exact fast26Shell29Block2
  · exact fast26Shell29Block3
  · exact fast26Shell29Block4
  · exact fast26Shell29Block5
  · exact fast26Shell29Block6
  · exact fast26Shell29Block7
  · exact fast26Shell29Block8
  · exact fast26Shell29Block9
  · exact fast26Shell29Block10
  · exact fast26Shell29Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell30 : weightedShellBall 1 12784 30 = fast26Shells 30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell31 : weightedShellBall 1 12784 31 = fast26Shells 31 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast26Blocks32 : Fin 12 → Ball := ![⟨373458214189336006599,48688515859058864818,559⟩,⟨0,0,1161⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell32Block0 : fourCells 1 12784 32 0 = fast26Blocks32 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell32Block1 : fourCells 1 12784 32 1 = fast26Blocks32 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell32Block2 : fourCells 1 12784 32 2 = fast26Blocks32 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell32Block3 : fourCells 1 12784 32 3 = fast26Blocks32 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell32Block4 : fourCells 1 12784 32 4 = fast26Blocks32 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell32Block5 : fourCells 1 12784 32 5 = fast26Blocks32 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell32Block6 : fourCells 1 12784 32 6 = fast26Blocks32 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell32Block7 : fourCells 1 12784 32 7 = fast26Blocks32 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell32Block8 : fourCells 1 12784 32 8 = fast26Blocks32 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell32Block9 : fourCells 1 12784 32 9 = fast26Blocks32 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell32Block10 : fourCells 1 12784 32 10 = fast26Blocks32 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell32Block11 : fourCells 1 12784 32 11 = fast26Blocks32 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell32 : weightedShellBall 1 12784 32 = fast26Shells 32 := by
  apply shell_from_blocks 1 12784 32 fast26Blocks32 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast26Shell32Block0
  · exact fast26Shell32Block1
  · exact fast26Shell32Block2
  · exact fast26Shell32Block3
  · exact fast26Shell32Block4
  · exact fast26Shell32Block5
  · exact fast26Shell32Block6
  · exact fast26Shell32Block7
  · exact fast26Shell32Block8
  · exact fast26Shell32Block9
  · exact fast26Shell32Block10
  · exact fast26Shell32Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell33 : weightedShellBall 1 12784 33 = fast26Shells 33 := by decide +kernel

private def fast26Blocks34 : Fin 12 → Ball := ![⟨656288010656638429,80409105866798695,768⟩,⟨0,0,1614⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell34Block0 : fourCells 1 12784 34 0 = fast26Blocks34 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell34Block1 : fourCells 1 12784 34 1 = fast26Blocks34 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell34Block2 : fourCells 1 12784 34 2 = fast26Blocks34 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell34Block3 : fourCells 1 12784 34 3 = fast26Blocks34 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell34Block4 : fourCells 1 12784 34 4 = fast26Blocks34 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell34Block5 : fourCells 1 12784 34 5 = fast26Blocks34 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell34Block6 : fourCells 1 12784 34 6 = fast26Blocks34 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell34Block7 : fourCells 1 12784 34 7 = fast26Blocks34 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell34Block8 : fourCells 1 12784 34 8 = fast26Blocks34 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell34Block9 : fourCells 1 12784 34 9 = fast26Blocks34 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell34Block10 : fourCells 1 12784 34 10 = fast26Blocks34 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell34Block11 : fourCells 1 12784 34 11 = fast26Blocks34 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell34 : weightedShellBall 1 12784 34 = fast26Shells 34 := by
  apply shell_from_blocks 1 12784 34 fast26Blocks34 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast26Shell34Block0
  · exact fast26Shell34Block1
  · exact fast26Shell34Block2
  · exact fast26Shell34Block3
  · exact fast26Shell34Block4
  · exact fast26Shell34Block5
  · exact fast26Shell34Block6
  · exact fast26Shell34Block7
  · exact fast26Shell34Block8
  · exact fast26Shell34Block9
  · exact fast26Shell34Block10
  · exact fast26Shell34Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell35 : weightedShellBall 1 12784 35 = fast26Shells 35 := by decide +kernel

private def fast26Blocks36 : Fin 12 → Ball := ![⟨1157221743924629,133731043598644,1067⟩,⟨0,0,1502⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell36Block0 : fourCells 1 12784 36 0 = fast26Blocks36 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell36Block1 : fourCells 1 12784 36 1 = fast26Blocks36 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell36Block2 : fourCells 1 12784 36 2 = fast26Blocks36 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell36Block3 : fourCells 1 12784 36 3 = fast26Blocks36 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell36Block4 : fourCells 1 12784 36 4 = fast26Blocks36 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell36Block5 : fourCells 1 12784 36 5 = fast26Blocks36 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell36Block6 : fourCells 1 12784 36 6 = fast26Blocks36 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell36Block7 : fourCells 1 12784 36 7 = fast26Blocks36 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell36Block8 : fourCells 1 12784 36 8 = fast26Blocks36 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell36Block9 : fourCells 1 12784 36 9 = fast26Blocks36 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell36Block10 : fourCells 1 12784 36 10 = fast26Blocks36 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell36Block11 : fourCells 1 12784 36 11 = fast26Blocks36 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell36 : weightedShellBall 1 12784 36 = fast26Shells 36 := by
  apply shell_from_blocks 1 12784 36 fast26Blocks36 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast26Shell36Block0
  · exact fast26Shell36Block1
  · exact fast26Shell36Block2
  · exact fast26Shell36Block3
  · exact fast26Shell36Block4
  · exact fast26Shell36Block5
  · exact fast26Shell36Block6
  · exact fast26Shell36Block7
  · exact fast26Shell36Block8
  · exact fast26Shell36Block9
  · exact fast26Shell36Block10
  · exact fast26Shell36Block11

private def fast26Blocks37 : Fin 12 → Ball := ![⟨48649768162352,5466823936453,1261⟩,⟨0,0,1106⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell37Block0 : fourCells 1 12784 37 0 = fast26Blocks37 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell37Block1 : fourCells 1 12784 37 1 = fast26Blocks37 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell37Block2 : fourCells 1 12784 37 2 = fast26Blocks37 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell37Block3 : fourCells 1 12784 37 3 = fast26Blocks37 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell37Block4 : fourCells 1 12784 37 4 = fast26Blocks37 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell37Block5 : fourCells 1 12784 37 5 = fast26Blocks37 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell37Block6 : fourCells 1 12784 37 6 = fast26Blocks37 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell37Block7 : fourCells 1 12784 37 7 = fast26Blocks37 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell37Block8 : fourCells 1 12784 37 8 = fast26Blocks37 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell37Block9 : fourCells 1 12784 37 9 = fast26Blocks37 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell37Block10 : fourCells 1 12784 37 10 = fast26Blocks37 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell37Block11 : fourCells 1 12784 37 11 = fast26Blocks37 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell37 : weightedShellBall 1 12784 37 = fast26Shells 37 := by
  apply shell_from_blocks 1 12784 37 fast26Blocks37 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast26Shell37Block0
  · exact fast26Shell37Block1
  · exact fast26Shell37Block2
  · exact fast26Shell37Block3
  · exact fast26Shell37Block4
  · exact fast26Shell37Block5
  · exact fast26Shell37Block6
  · exact fast26Shell37Block7
  · exact fast26Shell37Block8
  · exact fast26Shell37Block9
  · exact fast26Shell37Block10
  · exact fast26Shell37Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell38 : weightedShellBall 1 12784 38 = fast26Shells 38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell39 : weightedShellBall 1 12784 39 = fast26Shells 39 := by decide +kernel

private def fast26Blocks40 : Fin 12 → Ball := ![⟨3629846439,376684704,2113⟩,⟨0,0,861⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell40Block0 : fourCells 1 12784 40 0 = fast26Blocks40 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell40Block1 : fourCells 1 12784 40 1 = fast26Blocks40 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell40Block2 : fourCells 1 12784 40 2 = fast26Blocks40 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell40Block3 : fourCells 1 12784 40 3 = fast26Blocks40 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell40Block4 : fourCells 1 12784 40 4 = fast26Blocks40 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell40Block5 : fourCells 1 12784 40 5 = fast26Blocks40 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell40Block6 : fourCells 1 12784 40 6 = fast26Blocks40 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell40Block7 : fourCells 1 12784 40 7 = fast26Blocks40 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell40Block8 : fourCells 1 12784 40 8 = fast26Blocks40 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell40Block9 : fourCells 1 12784 40 9 = fast26Blocks40 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell40Block10 : fourCells 1 12784 40 10 = fast26Blocks40 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell40Block11 : fourCells 1 12784 40 11 = fast26Blocks40 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell40 : weightedShellBall 1 12784 40 = fast26Shells 40 := by
  apply shell_from_blocks 1 12784 40 fast26Blocks40 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast26Shell40Block0
  · exact fast26Shell40Block1
  · exact fast26Shell40Block2
  · exact fast26Shell40Block3
  · exact fast26Shell40Block4
  · exact fast26Shell40Block5
  · exact fast26Shell40Block6
  · exact fast26Shell40Block7
  · exact fast26Shell40Block8
  · exact fast26Shell40Block9
  · exact fast26Shell40Block10
  · exact fast26Shell40Block11

private def fast26Blocks41 : Fin 12 → Ball := ![⟨153007996,15483434,2514⟩,⟨0,0,1602⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell41Block0 : fourCells 1 12784 41 0 = fast26Blocks41 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell41Block1 : fourCells 1 12784 41 1 = fast26Blocks41 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell41Block2 : fourCells 1 12784 41 2 = fast26Blocks41 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell41Block3 : fourCells 1 12784 41 3 = fast26Blocks41 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell41Block4 : fourCells 1 12784 41 4 = fast26Blocks41 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell41Block5 : fourCells 1 12784 41 5 = fast26Blocks41 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell41Block6 : fourCells 1 12784 41 6 = fast26Blocks41 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell41Block7 : fourCells 1 12784 41 7 = fast26Blocks41 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell41Block8 : fourCells 1 12784 41 8 = fast26Blocks41 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell41Block9 : fourCells 1 12784 41 9 = fast26Blocks41 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell41Block10 : fourCells 1 12784 41 10 = fast26Blocks41 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell41Block11 : fourCells 1 12784 41 11 = fast26Blocks41 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell41 : weightedShellBall 1 12784 41 = fast26Shells 41 := by
  apply shell_from_blocks 1 12784 41 fast26Blocks41 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast26Shell41Block0
  · exact fast26Shell41Block1
  · exact fast26Shell41Block2
  · exact fast26Shell41Block3
  · exact fast26Shell41Block4
  · exact fast26Shell41Block5
  · exact fast26Shell41Block6
  · exact fast26Shell41Block7
  · exact fast26Shell41Block8
  · exact fast26Shell41Block9
  · exact fast26Shell41Block10
  · exact fast26Shell41Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell42 : weightedShellBall 1 12784 42 = fast26Shells 42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell43 : weightedShellBall 1 12784 43 = fast26Shells 43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell44 : weightedShellBall 1 12784 44 = fast26Shells 44 := by decide +kernel

private def fast26Blocks45 : Fin 12 → Ball := ![⟨397,42,5165⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell45Block0 : fourCells 1 12784 45 0 = fast26Blocks45 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell45Block1 : fourCells 1 12784 45 1 = fast26Blocks45 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell45Block2 : fourCells 1 12784 45 2 = fast26Blocks45 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell45Block3 : fourCells 1 12784 45 3 = fast26Blocks45 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell45Block4 : fourCells 1 12784 45 4 = fast26Blocks45 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell45Block5 : fourCells 1 12784 45 5 = fast26Blocks45 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell45Block6 : fourCells 1 12784 45 6 = fast26Blocks45 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell45Block7 : fourCells 1 12784 45 7 = fast26Blocks45 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell45Block8 : fourCells 1 12784 45 8 = fast26Blocks45 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell45Block9 : fourCells 1 12784 45 9 = fast26Blocks45 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell45Block10 : fourCells 1 12784 45 10 = fast26Blocks45 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell45Block11 : fourCells 1 12784 45 11 = fast26Blocks45 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell45 : weightedShellBall 1 12784 45 = fast26Shells 45 := by
  apply shell_from_blocks 1 12784 45 fast26Blocks45 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast26Shell45Block0
  · exact fast26Shell45Block1
  · exact fast26Shell45Block2
  · exact fast26Shell45Block3
  · exact fast26Shell45Block4
  · exact fast26Shell45Block5
  · exact fast26Shell45Block6
  · exact fast26Shell45Block7
  · exact fast26Shell45Block8
  · exact fast26Shell45Block9
  · exact fast26Shell45Block10
  · exact fast26Shell45Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell46 : weightedShellBall 1 12784 46 = fast26Shells 46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell47 : weightedShellBall 1 12784 47 = fast26Shells 47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell48 : weightedShellBall 1 12784 48 = fast26Shells 48 := by decide +kernel

private def fast26Blocks49 : Fin 12 → Ball := ![⟨0,0,8581⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell49Block0 : fourCells 1 12784 49 0 = fast26Blocks49 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell49Block1 : fourCells 1 12784 49 1 = fast26Blocks49 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell49Block2 : fourCells 1 12784 49 2 = fast26Blocks49 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell49Block3 : fourCells 1 12784 49 3 = fast26Blocks49 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell49Block4 : fourCells 1 12784 49 4 = fast26Blocks49 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell49Block5 : fourCells 1 12784 49 5 = fast26Blocks49 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell49Block6 : fourCells 1 12784 49 6 = fast26Blocks49 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell49Block7 : fourCells 1 12784 49 7 = fast26Blocks49 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell49Block8 : fourCells 1 12784 49 8 = fast26Blocks49 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell49Block9 : fourCells 1 12784 49 9 = fast26Blocks49 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell49Block10 : fourCells 1 12784 49 10 = fast26Blocks49 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell49Block11 : fourCells 1 12784 49 11 = fast26Blocks49 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell49 : weightedShellBall 1 12784 49 = fast26Shells 49 := by
  apply shell_from_blocks 1 12784 49 fast26Blocks49 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast26Shell49Block0
  · exact fast26Shell49Block1
  · exact fast26Shell49Block2
  · exact fast26Shell49Block3
  · exact fast26Shell49Block4
  · exact fast26Shell49Block5
  · exact fast26Shell49Block6
  · exact fast26Shell49Block7
  · exact fast26Shell49Block8
  · exact fast26Shell49Block9
  · exact fast26Shell49Block10
  · exact fast26Shell49Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast26Blocks50 : Fin 12 → Ball := ![⟨0,0,9258⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell50Block0 : fourCells 1 12784 50 0 = fast26Blocks50 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell50Block1 : fourCells 1 12784 50 1 = fast26Blocks50 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell50Block2 : fourCells 1 12784 50 2 = fast26Blocks50 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell50Block3 : fourCells 1 12784 50 3 = fast26Blocks50 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell50Block4 : fourCells 1 12784 50 4 = fast26Blocks50 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell50Block5 : fourCells 1 12784 50 5 = fast26Blocks50 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell50Block6 : fourCells 1 12784 50 6 = fast26Blocks50 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell50Block7 : fourCells 1 12784 50 7 = fast26Blocks50 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell50Block8 : fourCells 1 12784 50 8 = fast26Blocks50 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell50Block9 : fourCells 1 12784 50 9 = fast26Blocks50 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell50Block10 : fourCells 1 12784 50 10 = fast26Blocks50 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell50Block11 : fourCells 1 12784 50 11 = fast26Blocks50 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell50 : weightedShellBall 1 12784 50 = fast26Shells 50 := by
  apply shell_from_blocks 1 12784 50 fast26Blocks50 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast26Shell50Block0
  · exact fast26Shell50Block1
  · exact fast26Shell50Block2
  · exact fast26Shell50Block3
  · exact fast26Shell50Block4
  · exact fast26Shell50Block5
  · exact fast26Shell50Block6
  · exact fast26Shell50Block7
  · exact fast26Shell50Block8
  · exact fast26Shell50Block9
  · exact fast26Shell50Block10
  · exact fast26Shell50Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell51 : weightedShellBall 1 12784 51 = fast26Shells 51 := by decide +kernel

private def fast26Blocks52 : Fin 12 → Ball := ![⟨0,0,8557⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell52Block0 : fourCells 1 12784 52 0 = fast26Blocks52 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell52Block1 : fourCells 1 12784 52 1 = fast26Blocks52 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell52Block2 : fourCells 1 12784 52 2 = fast26Blocks52 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell52Block3 : fourCells 1 12784 52 3 = fast26Blocks52 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell52Block4 : fourCells 1 12784 52 4 = fast26Blocks52 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell52Block5 : fourCells 1 12784 52 5 = fast26Blocks52 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell52Block6 : fourCells 1 12784 52 6 = fast26Blocks52 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell52Block7 : fourCells 1 12784 52 7 = fast26Blocks52 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell52Block8 : fourCells 1 12784 52 8 = fast26Blocks52 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell52Block9 : fourCells 1 12784 52 9 = fast26Blocks52 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell52Block10 : fourCells 1 12784 52 10 = fast26Blocks52 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell52Block11 : fourCells 1 12784 52 11 = fast26Blocks52 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell52 : weightedShellBall 1 12784 52 = fast26Shells 52 := by
  apply shell_from_blocks 1 12784 52 fast26Blocks52 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast26Shell52Block0
  · exact fast26Shell52Block1
  · exact fast26Shell52Block2
  · exact fast26Shell52Block3
  · exact fast26Shell52Block4
  · exact fast26Shell52Block5
  · exact fast26Shell52Block6
  · exact fast26Shell52Block7
  · exact fast26Shell52Block8
  · exact fast26Shell52Block9
  · exact fast26Shell52Block10
  · exact fast26Shell52Block11

private def fast26Blocks53 : Fin 12 → Ball := ![⟨0,0,10293⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell53Block0 : fourCells 1 12784 53 0 = fast26Blocks53 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell53Block1 : fourCells 1 12784 53 1 = fast26Blocks53 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell53Block2 : fourCells 1 12784 53 2 = fast26Blocks53 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell53Block3 : fourCells 1 12784 53 3 = fast26Blocks53 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell53Block4 : fourCells 1 12784 53 4 = fast26Blocks53 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell53Block5 : fourCells 1 12784 53 5 = fast26Blocks53 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell53Block6 : fourCells 1 12784 53 6 = fast26Blocks53 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell53Block7 : fourCells 1 12784 53 7 = fast26Blocks53 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell53Block8 : fourCells 1 12784 53 8 = fast26Blocks53 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell53Block9 : fourCells 1 12784 53 9 = fast26Blocks53 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell53Block10 : fourCells 1 12784 53 10 = fast26Blocks53 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell53Block11 : fourCells 1 12784 53 11 = fast26Blocks53 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell53 : weightedShellBall 1 12784 53 = fast26Shells 53 := by
  apply shell_from_blocks 1 12784 53 fast26Blocks53 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast26Shell53Block0
  · exact fast26Shell53Block1
  · exact fast26Shell53Block2
  · exact fast26Shell53Block3
  · exact fast26Shell53Block4
  · exact fast26Shell53Block5
  · exact fast26Shell53Block6
  · exact fast26Shell53Block7
  · exact fast26Shell53Block8
  · exact fast26Shell53Block9
  · exact fast26Shell53Block10
  · exact fast26Shell53Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell54 : weightedShellBall 1 12784 54 = fast26Shells 54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell55 : weightedShellBall 1 12784 55 = fast26Shells 55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell56 : weightedShellBall 1 12784 56 = fast26Shells 56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell57 : weightedShellBall 1 12784 57 = fast26Shells 57 := by decide +kernel

private def fast26Blocks58 : Fin 12 → Ball := ![⟨0,0,12664⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell58Block0 : fourCells 1 12784 58 0 = fast26Blocks58 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell58Block1 : fourCells 1 12784 58 1 = fast26Blocks58 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell58Block2 : fourCells 1 12784 58 2 = fast26Blocks58 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell58Block3 : fourCells 1 12784 58 3 = fast26Blocks58 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell58Block4 : fourCells 1 12784 58 4 = fast26Blocks58 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell58Block5 : fourCells 1 12784 58 5 = fast26Blocks58 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell58Block6 : fourCells 1 12784 58 6 = fast26Blocks58 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell58Block7 : fourCells 1 12784 58 7 = fast26Blocks58 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell58Block8 : fourCells 1 12784 58 8 = fast26Blocks58 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell58Block9 : fourCells 1 12784 58 9 = fast26Blocks58 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell58Block10 : fourCells 1 12784 58 10 = fast26Blocks58 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell58Block11 : fourCells 1 12784 58 11 = fast26Blocks58 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell58 : weightedShellBall 1 12784 58 = fast26Shells 58 := by
  apply shell_from_blocks 1 12784 58 fast26Blocks58 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast26Shell58Block0
  · exact fast26Shell58Block1
  · exact fast26Shell58Block2
  · exact fast26Shell58Block3
  · exact fast26Shell58Block4
  · exact fast26Shell58Block5
  · exact fast26Shell58Block6
  · exact fast26Shell58Block7
  · exact fast26Shell58Block8
  · exact fast26Shell58Block9
  · exact fast26Shell58Block10
  · exact fast26Shell58Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell59 : weightedShellBall 1 12784 59 = fast26Shells 59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shell60 : weightedShellBall 1 12784 60 = fast26Shells 60 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast26Shells_correct : ∀ n : Fin 61, weightedShellBall 1 12784 n.val = fast26Shells n := by
  intro n
  fin_cases n
  · exact fast26Shell0
  · exact fast26Shell1
  · exact fast26Shell2
  · exact fast26Shell3
  · exact fast26Shell4
  · exact fast26Shell5
  · exact fast26Shell6
  · exact fast26Shell7
  · exact fast26Shell8
  · exact fast26Shell9
  · exact fast26Shell10
  · exact fast26Shell11
  · exact fast26Shell12
  · exact fast26Shell13
  · exact fast26Shell14
  · exact fast26Shell15
  · exact fast26Shell16
  · exact fast26Shell17
  · exact fast26Shell18
  · exact fast26Shell19
  · exact fast26Shell20
  · exact fast26Shell21
  · exact fast26Shell22
  · exact fast26Shell23
  · exact fast26Shell24
  · exact fast26Shell25
  · exact fast26Shell26
  · exact fast26Shell27
  · exact fast26Shell28
  · exact fast26Shell29
  · exact fast26Shell30
  · exact fast26Shell31
  · exact fast26Shell32
  · exact fast26Shell33
  · exact fast26Shell34
  · exact fast26Shell35
  · exact fast26Shell36
  · exact fast26Shell37
  · exact fast26Shell38
  · exact fast26Shell39
  · exact fast26Shell40
  · exact fast26Shell41
  · exact fast26Shell42
  · exact fast26Shell43
  · exact fast26Shell44
  · exact fast26Shell45
  · exact fast26Shell46
  · exact fast26Shell47
  · exact fast26Shell48
  · exact fast26Shell49
  · exact fast26Shell50
  · exact fast26Shell51
  · exact fast26Shell52
  · exact fast26Shell53
  · exact fast26Shell54
  · exact fast26Shell55
  · exact fast26Shell56
  · exact fast26Shell57
  · exact fast26Shell58
  · exact fast26Shell59
  · exact fast26Shell60

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private def endpointCert26 : endpointGuard 1 3 false := by
  have h := endpointSum_eq_table 1 12784 fast26Shells fast26Shells_correct
  unfold endpointGuard
  rw [show endpointMilli 1 3 false = 12784 by decide, h]
  decide +kernel

end A263979EndpointRuntime
namespace A263979EndpointRuntime

def fast27Shells : Fin 61 → Ball := ![⟨0,0,0⟩,⟨-2576730478153391077272542228002260748669110282337154036482646944,22932302846960180748227156027971134041900096787561050612114294192,31002378492⟩,⟨2385011633403087165993688442278192705653996550826805960400917504,16091899420617729547714747307997602976914649230780615952191781888,20949956736⟩,⟨0,0,0⟩,⟨235898009679910468345355355264454978798221677649056218922016768,330831421372602719484866289563774106985392824049491334590954496,15609687040⟩,⟨-44187975549919025243098035818991181423834110913403446303574880,-44992894369844368266396939053605638169336190635966594676917712,107865259624⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨11761143446713474062807485156478212948661720466200943345664,6713387094410870789605575384499045072114353671576819286016,11020615680⟩,⟨752985493768673710631665209093215848075881520244372164368,376004252982951527491326111972409611594993540752011001844,26620890084⟩,⟨-77372348032048733155726941869891087578440920820046482432,-34358315631240973057872412741446710003077177943375734016,74737672832⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-142312384744437995831956069302375253641957440883976,-47512183954230380596918265045317709304725827898080,5241610336⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1303406878737309615077624219085265649265727766528,348944683009321187042039398820316110879911051264,7565737984⟩,⟨-51435218356108845483522646402282229426287776360,-12918277981201944274248976525222190701881122288,10330141752⟩,⟨3487934204530794929584676490174238090325282496,825005294887332550992101033469822523476728064,19393266240⟩,⟨0,0,0⟩,⟨-15126876658701846330759173453592831604932608,-3204918609415599897103553910392116914929664,54363060224⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨4889469064934531661617672086220514456,821848415348335638610528142552703684,376343404008⟩,⟨-2157969382074598269435942109698816,-348331145515299836520406435949568,3279462400⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-28755817848161614067402616931328,-4147968828132223378481051381648,874847427256⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1566393224520679589645647872,204229892581933018368704512,7214202880⟩,⟨0,0,0⟩,⟨-2661184027443556757280384,-326076619232540326570880,9658800384⟩,⟨0,0,0⟩,⟨7774736732824290315264,898535678335949758464,17259734016⟩,⟨180183213939789175368,20248955518464572544,8766629496⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-62682756280483840,-6505366825304064,51357220864⟩,⟨2189799294075504,221611064550248,58906907808⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-10981486872,-1161769392,142869974040⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,197894088728⟩,⟨0,0,426781060992⟩,⟨0,0,0⟩,⟨0,0,4188901376⟩,⟨0,0,396100907736⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1141137169280⟩,⟨0,0,0⟩,⟨0,0,0⟩]

end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell0 : weightedShellBall 1 12785 0 = fast27Shells 0 := by decide +kernel

private def fast27Blocks1 : Fin 12 → Ball := ![⟨-7438870686363924062873760043050116445392298275742662985132954338,2394968371674722632123835046911745353527031716336235125914863516,1949⟩,⟨10543846106031074171821266896433608076695894286584380227686178179,7699701363917605239230733066686315165489565424565083674717150188,1818⟩,⟨-2475275036403908955938865928138016392051980638499220512231854798,-5057204738344680661629192139160405207757257430275907575351484247,1690⟩,⟨-1473961553062235227946691813848774791808038129062525956593855601,730865484526933265277616219168320178778611266627148169792127829,707⟩,⟨200037089915623925604930663209642525467988647486239408030259115,-33462099658580678594531233545993021736501447422379400798492377,3488⟩,⟨45196438715423817062074291739031968426311663308650335590295,-1801487327505093520559710454612480637592528322827200530030594,9105⟩,⟨-3736201400734757970957061029491023364841857348329476326812,8816860348685510399348352124507264344352525767042325124336,96150⟩,⟨107708240146757523770309713602031902327519154060113414,91203031144301012665965751064788385272690229710269509,296220⟩,⟨-549190863905179953220439893118339165741615797780,-1232485812606040248845804137956498384625506956826,6360964⟩,⟨-67427974196190968680884937740634643958,2409572109300844525789504980416679338,17473600⟩,⟨2004924965740125316452630548,985327888293332232339322876,2173087124⟩,⟨0,0,5553261808⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell1Block0 : fourCells 1 12785 1 0 = fast27Blocks1 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell1Block1 : fourCells 1 12785 1 1 = fast27Blocks1 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell1Block2 : fourCells 1 12785 1 2 = fast27Blocks1 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell1Block3 : fourCells 1 12785 1 3 = fast27Blocks1 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell1Block4 : fourCells 1 12785 1 4 = fast27Blocks1 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell1Block5 : fourCells 1 12785 1 5 = fast27Blocks1 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell1Block6 : fourCells 1 12785 1 6 = fast27Blocks1 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell1Block7 : fourCells 1 12785 1 7 = fast27Blocks1 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell1Block8 : fourCells 1 12785 1 8 = fast27Blocks1 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell1Block9 : fourCells 1 12785 1 9 = fast27Blocks1 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell1Block10 : fourCells 1 12785 1 10 = fast27Blocks1 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell1Block11 : fourCells 1 12785 1 11 = fast27Blocks1 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell1 : weightedShellBall 1 12785 1 = fast27Shells 1 := by
  apply shell_from_blocks 1 12785 1 fast27Blocks1 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast27Shell1Block0
  · exact fast27Shell1Block1
  · exact fast27Shell1Block2
  · exact fast27Shell1Block3
  · exact fast27Shell1Block4
  · exact fast27Shell1Block5
  · exact fast27Shell1Block6
  · exact fast27Shell1Block7
  · exact fast27Shell1Block8
  · exact fast27Shell1Block9
  · exact fast27Shell1Block10
  · exact fast27Shell1Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast27Blocks2 : Fin 12 → Ball := ![⟨-26751407690234467514716800413080199213532526699686320961416694,247392257604963134738850698628551333566225248241297677960371820,114⟩,⟨72326723076751864775092270668527255714070341305801745169718188,7444550546739634034374882768332285266588929394008067457283006,89⟩,⟨-8265681569440593459869637808196509791302449574287653533239704,-3466904252763439290449478666397603799380369535511886586803677,257⟩,⟨-44174618852966587978311149660508936840794217056358519936464,66265977884905519386454868228020934022978967039673710419610,493⟩,⟨347575574193890311551474299854943260304294590872844685782,-241423723354900644366334231595719191029556590227285228905,4778⟩,⟨-1874785594261461569491005769493723503452020515707931,-5948914935348336158034060547728532573642142111532899,12928⟩,⟨-8539926231868796670886456292252561634742582579,59016873070080886249952600313599794718100218544,280612⟩,⟨2576994545017836854171848382814200758,1500127916945264325779997847516020979,830297⟩,⟨-51698017418528169424457020,-84110470085446604507751886,90626056⟩,⟨0,0,235587450⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell2Block0 : fourCells 1 12785 2 0 = fast27Blocks2 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell2Block1 : fourCells 1 12785 2 1 = fast27Blocks2 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell2Block2 : fourCells 1 12785 2 2 = fast27Blocks2 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell2Block3 : fourCells 1 12785 2 3 = fast27Blocks2 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell2Block4 : fourCells 1 12785 2 4 = fast27Blocks2 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell2Block5 : fourCells 1 12785 2 5 = fast27Blocks2 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell2Block6 : fourCells 1 12785 2 6 = fast27Blocks2 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell2Block7 : fourCells 1 12785 2 7 = fast27Blocks2 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell2Block8 : fourCells 1 12785 2 8 = fast27Blocks2 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell2Block9 : fourCells 1 12785 2 9 = fast27Blocks2 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell2Block10 : fourCells 1 12785 2 10 = fast27Blocks2 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell2Block11 : fourCells 1 12785 2 11 = fast27Blocks2 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell2 : weightedShellBall 1 12785 2 = fast27Shells 2 := by
  apply shell_from_blocks 1 12785 2 fast27Blocks2 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast27Shell2Block0
  · exact fast27Shell2Block1
  · exact fast27Shell2Block2
  · exact fast27Shell2Block3
  · exact fast27Shell2Block4
  · exact fast27Shell2Block5
  · exact fast27Shell2Block6
  · exact fast27Shell2Block7
  · exact fast27Shell2Block8
  · exact fast27Shell2Block9
  · exact fast27Shell2Block10
  · exact fast27Shell2Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell3 : weightedShellBall 1 12785 3 = fast27Shells 3 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast27Blocks4 : Fin 12 → Ball := ![⟨227173993454181662267060095702871186979441279955440546284670,324511679340798992390554287151700551343101778139770065815812,73⟩,⟨3213841193451177959145616790607148629667715092382780064787,-1434946008950777946272257869550133685613875915108727508037,84⟩,⟨-18684499372213348096531476242591975732305497014165445212,826335777214445393039909979185034474763967895688153949,313⟩,⟨-70224771144616739041180783887040502527434676330500,266558918753478786233776907229698057239133652233181,656⟩,⟨1711010018708088128860895630901431107518515658,-2004396214002680895843304045373393897906400229,13536⟩,⟨-60938739505357959871585127505364543,-116842887519627601215374637065815332,35850⟩,⟨-51368859790198033933828,4362908545072675674957135,4009025⟩,⟨0,0,11184298⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell4Block0 : fourCells 1 12785 4 0 = fast27Blocks4 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell4Block1 : fourCells 1 12785 4 1 = fast27Blocks4 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell4Block2 : fourCells 1 12785 4 2 = fast27Blocks4 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell4Block3 : fourCells 1 12785 4 3 = fast27Blocks4 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell4Block4 : fourCells 1 12785 4 4 = fast27Blocks4 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell4Block5 : fourCells 1 12785 4 5 = fast27Blocks4 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell4Block6 : fourCells 1 12785 4 6 = fast27Blocks4 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell4Block7 : fourCells 1 12785 4 7 = fast27Blocks4 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell4Block8 : fourCells 1 12785 4 8 = fast27Blocks4 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell4Block9 : fourCells 1 12785 4 9 = fast27Blocks4 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell4Block10 : fourCells 1 12785 4 10 = fast27Blocks4 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell4Block11 : fourCells 1 12785 4 11 = fast27Blocks4 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell4 : weightedShellBall 1 12785 4 = fast27Shells 4 := by
  apply shell_from_blocks 1 12785 4 fast27Blocks4 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast27Shell4Block0
  · exact fast27Shell4Block1
  · exact fast27Shell4Block2
  · exact fast27Shell4Block3
  · exact fast27Shell4Block4
  · exact fast27Shell4Block5
  · exact fast27Shell4Block6
  · exact fast27Shell4Block7
  · exact fast27Shell4Block8
  · exact fast27Shell4Block9
  · exact fast27Shell4Block10
  · exact fast27Shell4Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast27Blocks5 : Fin 12 → Ball := ![⟨10458731962790433682702212628689225720893297078774873330721,10685538339629713669384969784799132586557672910363083129279,73⟩,⟨22315005487550596167121325102017044560859661569960552228,-13603550152763655454295729222873459967817787012564003806,87⟩,⟨-28099698037941467156987547758057692196590373794954172,4102783610620799378583797288851021909995340358641358,367⟩,⟨-3327451185587119110353418579619497370527853412,17515335607915751163792561671118982846913838218,793⟩,⟨4461312386973273699803403251195956739994,-5822565389207135213299196664244430506083,25034⟩,⟨-337288835338090033383490056,-594754509258960599956198753,65545⟩,⟨611547150877,42274003704369,16892145⟩,⟨0,0,8600695⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell5Block0 : fourCells 1 12785 5 0 = fast27Blocks5 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell5Block1 : fourCells 1 12785 5 1 = fast27Blocks5 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell5Block2 : fourCells 1 12785 5 2 = fast27Blocks5 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell5Block3 : fourCells 1 12785 5 3 = fast27Blocks5 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell5Block4 : fourCells 1 12785 5 4 = fast27Blocks5 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell5Block5 : fourCells 1 12785 5 5 = fast27Blocks5 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell5Block6 : fourCells 1 12785 5 6 = fast27Blocks5 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell5Block7 : fourCells 1 12785 5 7 = fast27Blocks5 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell5Block8 : fourCells 1 12785 5 8 = fast27Blocks5 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell5Block9 : fourCells 1 12785 5 9 = fast27Blocks5 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell5Block10 : fourCells 1 12785 5 10 = fast27Blocks5 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell5Block11 : fourCells 1 12785 5 11 = fast27Blocks5 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell5 : weightedShellBall 1 12785 5 = fast27Shells 5 := by
  apply shell_from_blocks 1 12785 5 fast27Blocks5 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast27Shell5Block0
  · exact fast27Shell5Block1
  · exact fast27Shell5Block2
  · exact fast27Shell5Block3
  · exact fast27Shell5Block4
  · exact fast27Shell5Block5
  · exact fast27Shell5Block6
  · exact fast27Shell5Block7
  · exact fast27Shell5Block8
  · exact fast27Shell5Block9
  · exact fast27Shell5Block10
  · exact fast27Shell5Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell6 : weightedShellBall 1 12785 6 = fast27Shells 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell7 : weightedShellBall 1 12785 7 = fast27Shells 7 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast27Blocks8 : Fin 12 → Ball := ![⟨717834316968064343915254987974530256653623504610082059,409760936922747868032685767948057915375984301570439514,78⟩,⟨8911091976979623246902773319217458108209751466306,-8306683211000747864460763958508417901981092244420,95⟩,⟨-111220885134246785393875119237114527284808825,34564133051511627857321829342546619449620640,688⟩,⟨-477935158875740417760207868685432,5804234422793662998911014537989806,1627⟩,⟨104812585484357840343313,-161855347247860253353191,190215⟩,⟨0,0,479942⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell8Block0 : fourCells 1 12785 8 0 = fast27Blocks8 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell8Block1 : fourCells 1 12785 8 1 = fast27Blocks8 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell8Block2 : fourCells 1 12785 8 2 = fast27Blocks8 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell8Block3 : fourCells 1 12785 8 3 = fast27Blocks8 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell8Block4 : fourCells 1 12785 8 4 = fast27Blocks8 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell8Block5 : fourCells 1 12785 8 5 = fast27Blocks8 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell8Block6 : fourCells 1 12785 8 6 = fast27Blocks8 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell8Block7 : fourCells 1 12785 8 7 = fast27Blocks8 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell8Block8 : fourCells 1 12785 8 8 = fast27Blocks8 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell8Block9 : fourCells 1 12785 8 9 = fast27Blocks8 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell8Block10 : fourCells 1 12785 8 10 = fast27Blocks8 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell8Block11 : fourCells 1 12785 8 11 = fast27Blocks8 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell8 : weightedShellBall 1 12785 8 = fast27Shells 8 := by
  apply shell_from_blocks 1 12785 8 fast27Blocks8 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast27Shell8Block0
  · exact fast27Shell8Block1
  · exact fast27Shell8Block2
  · exact fast27Shell8Block3
  · exact fast27Shell8Block4
  · exact fast27Shell8Block5
  · exact fast27Shell8Block6
  · exact fast27Shell8Block7
  · exact fast27Shell8Block8
  · exact fast27Shell8Block9
  · exact fast27Shell8Block10
  · exact fast27Shell8Block11

private def fast27Blocks9 : Fin 12 → Ball := ![⟨28691651134065515069135207695197566357074518959846143,14327315482638954772006067117873484976650857224646930,78⟩,⟨68640872298049567410080288698779330190662393590,-69141330236333871996546406225335897742306779062,99⟩,⟨-182680111856637981938588994332940114630518,62700838322079144174362471257766156349281,892⟩,⟨-26086292080967546194546623481,416050720579719129027076337310,2152⟩,⟨316858418342031038,-505313298611154558,387853⟩,⟨0,0,623287⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell9Block0 : fourCells 1 12785 9 0 = fast27Blocks9 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell9Block1 : fourCells 1 12785 9 1 = fast27Blocks9 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell9Block2 : fourCells 1 12785 9 2 = fast27Blocks9 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell9Block3 : fourCells 1 12785 9 3 = fast27Blocks9 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell9Block4 : fourCells 1 12785 9 4 = fast27Blocks9 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell9Block5 : fourCells 1 12785 9 5 = fast27Blocks9 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell9Block6 : fourCells 1 12785 9 6 = fast27Blocks9 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell9Block7 : fourCells 1 12785 9 7 = fast27Blocks9 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell9Block8 : fourCells 1 12785 9 8 = fast27Blocks9 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell9Block9 : fourCells 1 12785 9 9 = fast27Blocks9 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell9Block10 : fourCells 1 12785 9 10 = fast27Blocks9 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell9Block11 : fourCells 1 12785 9 11 = fast27Blocks9 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell9 : weightedShellBall 1 12785 9 = fast27Shells 9 := by
  apply shell_from_blocks 1 12785 9 fast27Blocks9 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast27Shell9Block0
  · exact fast27Shell9Block1
  · exact fast27Shell9Block2
  · exact fast27Shell9Block3
  · exact fast27Shell9Block4
  · exact fast27Shell9Block5
  · exact fast27Shell9Block6
  · exact fast27Shell9Block7
  · exact fast27Shell9Block8
  · exact fast27Shell9Block9
  · exact fast27Shell9Block10
  · exact fast27Shell9Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast27Blocks10 : Fin 12 → Ball := ![⟨1147004147571809698962141098298191310214354646510686,509344676495875087860289470451894438273469498932861,80⟩,⟨537438704471843453380108732644925561392044490,-576175171364176163347764118456924405103774763,101⟩,⟨-304061167801814067542226925304738276150,112409170955867133245233582923713140331,1177⟩,⟨-1419981117766686562165626,30183822090380878541253753,2886⟩,⟨974111804272,-1594443323296,800068⟩,⟨0,0,303635⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell10Block0 : fourCells 1 12785 10 0 = fast27Blocks10 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell10Block1 : fourCells 1 12785 10 1 = fast27Blocks10 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell10Block2 : fourCells 1 12785 10 2 = fast27Blocks10 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell10Block3 : fourCells 1 12785 10 3 = fast27Blocks10 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell10Block4 : fourCells 1 12785 10 4 = fast27Blocks10 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell10Block5 : fourCells 1 12785 10 5 = fast27Blocks10 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell10Block6 : fourCells 1 12785 10 6 = fast27Blocks10 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell10Block7 : fourCells 1 12785 10 7 = fast27Blocks10 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell10Block8 : fourCells 1 12785 10 8 = fast27Blocks10 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell10Block9 : fourCells 1 12785 10 9 = fast27Blocks10 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell10Block10 : fourCells 1 12785 10 10 = fast27Blocks10 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell10Block11 : fourCells 1 12785 10 11 = fast27Blocks10 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell10 : weightedShellBall 1 12785 10 = fast27Shells 10 := by
  apply shell_from_blocks 1 12785 10 fast27Blocks10 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast27Shell10Block0
  · exact fast27Shell10Block1
  · exact fast27Shell10Block2
  · exact fast27Shell10Block3
  · exact fast27Shell10Block4
  · exact fast27Shell10Block5
  · exact fast27Shell10Block6
  · exact fast27Shell10Block7
  · exact fast27Shell10Block8
  · exact fast27Shell10Block9
  · exact fast27Shell10Block10
  · exact fast27Shell10Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell11 : weightedShellBall 1 12785 11 = fast27Shells 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell12 : weightedShellBall 1 12785 12 = fast27Shells 12 := by decide +kernel

private def fast27Blocks13 : Fin 12 → Ball := ![⟨74431163291656890978096421271642483903346641686,24849468934641502401845818730894496478029501687,88⟩,⟨277609844731010378775449344218660647776,-339332726572885876400734670022186024636,119⟩,⟨-1487372454177648703653707696872,633863418049190427761258966514,2970⟩,⟨-178572897567,12155662110775,7433⟩,⟨0,0,2730818⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell13Block0 : fourCells 1 12785 13 0 = fast27Blocks13 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell13Block1 : fourCells 1 12785 13 1 = fast27Blocks13 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell13Block2 : fourCells 1 12785 13 2 = fast27Blocks13 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell13Block3 : fourCells 1 12785 13 3 = fast27Blocks13 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell13Block4 : fourCells 1 12785 13 4 = fast27Blocks13 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell13Block5 : fourCells 1 12785 13 5 = fast27Blocks13 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell13Block6 : fourCells 1 12785 13 6 = fast27Blocks13 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell13Block7 : fourCells 1 12785 13 7 = fast27Blocks13 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell13Block8 : fourCells 1 12785 13 8 = fast27Blocks13 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell13Block9 : fourCells 1 12785 13 9 = fast27Blocks13 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell13Block10 : fourCells 1 12785 13 10 = fast27Blocks13 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell13Block11 : fourCells 1 12785 13 11 = fast27Blocks13 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell13 : weightedShellBall 1 12785 13 = fast27Shells 13 := by
  apply shell_from_blocks 1 12785 13 fast27Blocks13 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast27Shell13Block0
  · exact fast27Shell13Block1
  · exact fast27Shell13Block2
  · exact fast27Shell13Block3
  · exact fast27Shell13Block4
  · exact fast27Shell13Block5
  · exact fast27Shell13Block6
  · exact fast27Shell13Block7
  · exact fast27Shell13Block8
  · exact fast27Shell13Block9
  · exact fast27Shell13Block10
  · exact fast27Shell13Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell14 : weightedShellBall 1 12785 14 = fast27Shells 14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell15 : weightedShellBall 1 12785 15 = fast27Shells 15 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast27Blocks16 : Fin 12 → Ball := ![⟨4972102656161283633916596417596092288262785,1331118328335705929101736111028246211526965,102⟩,⟨154747307396772522865717682153467,-205666000508666845716338591717173,148⟩,⟨-7734559795971159435540,3577611291471099061939,8180⟩,⟨0,0,20431⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell16Block0 : fourCells 1 12785 16 0 = fast27Blocks16 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell16Block1 : fourCells 1 12785 16 1 = fast27Blocks16 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell16Block2 : fourCells 1 12785 16 2 = fast27Blocks16 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell16Block3 : fourCells 1 12785 16 3 = fast27Blocks16 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell16Block4 : fourCells 1 12785 16 4 = fast27Blocks16 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell16Block5 : fourCells 1 12785 16 5 = fast27Blocks16 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell16Block6 : fourCells 1 12785 16 6 = fast27Blocks16 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell16Block7 : fourCells 1 12785 16 7 = fast27Blocks16 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell16Block8 : fourCells 1 12785 16 8 = fast27Blocks16 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell16Block9 : fourCells 1 12785 16 9 = fast27Blocks16 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell16Block10 : fourCells 1 12785 16 10 = fast27Blocks16 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell16Block11 : fourCells 1 12785 16 11 = fast27Blocks16 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell16 : weightedShellBall 1 12785 16 = fast27Shells 16 := by
  apply shell_from_blocks 1 12785 16 fast27Blocks16 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast27Shell16Block0
  · exact fast27Shell16Block1
  · exact fast27Shell16Block2
  · exact fast27Shell16Block3
  · exact fast27Shell16Block4
  · exact fast27Shell16Block5
  · exact fast27Shell16Block6
  · exact fast27Shell16Block7
  · exact fast27Shell16Block8
  · exact fast27Shell16Block9
  · exact fast27Shell16Block10
  · exact fast27Shell16Block11

private def fast27Blocks17 : Fin 12 → Ball := ![⟨202954711148482425942499125052959986653613,50973349780791510803849922496190380291809,107⟩,⟨1288895293674978137238345344926,-1750409939525929474380715533183,160⟩,⟨-13529930774780804184,6385640798808922208,11600⟩,⟨0,0,28894⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell17Block0 : fourCells 1 12785 17 0 = fast27Blocks17 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell17Block1 : fourCells 1 12785 17 1 = fast27Blocks17 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell17Block2 : fourCells 1 12785 17 2 = fast27Blocks17 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell17Block3 : fourCells 1 12785 17 3 = fast27Blocks17 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell17Block4 : fourCells 1 12785 17 4 = fast27Blocks17 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell17Block5 : fourCells 1 12785 17 5 = fast27Blocks17 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell17Block6 : fourCells 1 12785 17 6 = fast27Blocks17 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell17Block7 : fourCells 1 12785 17 7 = fast27Blocks17 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell17Block8 : fourCells 1 12785 17 8 = fast27Blocks17 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell17Block9 : fourCells 1 12785 17 9 = fast27Blocks17 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell17Block10 : fourCells 1 12785 17 10 = fast27Blocks17 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell17Block11 : fourCells 1 12785 17 11 = fast27Blocks17 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell17 : weightedShellBall 1 12785 17 = fast27Shells 17 := by
  apply shell_from_blocks 1 12785 17 fast27Blocks17 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast27Shell17Block0
  · exact fast27Shell17Block1
  · exact fast27Shell17Block2
  · exact fast27Shell17Block3
  · exact fast27Shell17Block4
  · exact fast27Shell17Block5
  · exact fast27Shell17Block6
  · exact fast27Shell17Block7
  · exact fast27Shell17Block8
  · exact fast27Shell17Block9
  · exact fast27Shell17Block10
  · exact fast27Shell17Block11

private def fast27Blocks18 : Fin 12 → Ball := ![⟨8306503878329964603581315833102957150582,1964747406296686411603364797079481482410,114⟩,⟨10786924350512553946529396615,-14934985105650460555681238057,176⟩,⟨-23759862705544098,11413813949630563,16530⟩,⟨0,0,29365⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell18Block0 : fourCells 1 12785 18 0 = fast27Blocks18 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell18Block1 : fourCells 1 12785 18 1 = fast27Blocks18 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell18Block2 : fourCells 1 12785 18 2 = fast27Blocks18 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell18Block3 : fourCells 1 12785 18 3 = fast27Blocks18 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell18Block4 : fourCells 1 12785 18 4 = fast27Blocks18 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell18Block5 : fourCells 1 12785 18 5 = fast27Blocks18 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell18Block6 : fourCells 1 12785 18 6 = fast27Blocks18 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell18Block7 : fourCells 1 12785 18 7 = fast27Blocks18 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell18Block8 : fourCells 1 12785 18 8 = fast27Blocks18 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell18Block9 : fourCells 1 12785 18 9 = fast27Blocks18 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell18Block10 : fourCells 1 12785 18 10 = fast27Blocks18 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell18Block11 : fourCells 1 12785 18 11 = fast27Blocks18 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell18 : weightedShellBall 1 12785 18 = fast27Shells 18 := by
  apply shell_from_blocks 1 12785 18 fast27Blocks18 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast27Shell18Block0
  · exact fast27Shell18Block1
  · exact fast27Shell18Block2
  · exact fast27Shell18Block3
  · exact fast27Shell18Block4
  · exact fast27Shell18Block5
  · exact fast27Shell18Block6
  · exact fast27Shell18Block7
  · exact fast27Shell18Block8
  · exact fast27Shell18Block9
  · exact fast27Shell18Block10
  · exact fast27Shell18Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell19 : weightedShellBall 1 12785 19 = fast27Shells 19 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast27Blocks20 : Fin 12 → Ball := ![⟨14015503308361210236457325489879824596,2969452874296561232898218878158457762,132⟩,⟨764912861465215795217534,-1094653661796366754941415,216⟩,⟨-74010668682,36620489037,33933⟩,⟨0,0,16088⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell20Block0 : fourCells 1 12785 20 0 = fast27Blocks20 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell20Block1 : fourCells 1 12785 20 1 = fast27Blocks20 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell20Block2 : fourCells 1 12785 20 2 = fast27Blocks20 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell20Block3 : fourCells 1 12785 20 3 = fast27Blocks20 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell20Block4 : fourCells 1 12785 20 4 = fast27Blocks20 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell20Block5 : fourCells 1 12785 20 5 = fast27Blocks20 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell20Block6 : fourCells 1 12785 20 6 = fast27Blocks20 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell20Block7 : fourCells 1 12785 20 7 = fast27Blocks20 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell20Block8 : fourCells 1 12785 20 8 = fast27Blocks20 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell20Block9 : fourCells 1 12785 20 9 = fast27Blocks20 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell20Block10 : fourCells 1 12785 20 10 = fast27Blocks20 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell20Block11 : fourCells 1 12785 20 11 = fast27Blocks20 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell20 : weightedShellBall 1 12785 20 = fast27Shells 20 := by
  apply shell_from_blocks 1 12785 20 fast27Blocks20 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast27Shell20Block0
  · exact fast27Shell20Block1
  · exact fast27Shell20Block2
  · exact fast27Shell20Block3
  · exact fast27Shell20Block4
  · exact fast27Shell20Block5
  · exact fast27Shell20Block6
  · exact fast27Shell20Block7
  · exact fast27Shell20Block8
  · exact fast27Shell20Block9
  · exact fast27Shell20Block10
  · exact fast27Shell20Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell21 : weightedShellBall 1 12785 21 = fast27Shells 21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell22 : weightedShellBall 1 12785 22 = fast27Shells 22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell23 : weightedShellBall 1 12785 23 = fast27Shells 23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell24 : weightedShellBall 1 12785 24 = fast27Shells 24 := by decide +kernel

private def fast27Blocks25 : Fin 12 → Ball := ![⟨1697046424616763073208171548619,285248745072594197494827535419,216⟩,⟨34208716933335,-51999976099488,402⟩,⟨0,0,130004⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell25Block0 : fourCells 1 12785 25 0 = fast27Blocks25 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell25Block1 : fourCells 1 12785 25 1 = fast27Blocks25 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell25Block2 : fourCells 1 12785 25 2 = fast27Blocks25 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell25Block3 : fourCells 1 12785 25 3 = fast27Blocks25 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell25Block4 : fourCells 1 12785 25 4 = fast27Blocks25 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell25Block5 : fourCells 1 12785 25 5 = fast27Blocks25 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell25Block6 : fourCells 1 12785 25 6 = fast27Blocks25 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell25Block7 : fourCells 1 12785 25 7 = fast27Blocks25 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell25Block8 : fourCells 1 12785 25 8 = fast27Blocks25 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell25Block9 : fourCells 1 12785 25 9 = fast27Blocks25 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell25Block10 : fourCells 1 12785 25 10 = fast27Blocks25 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell25Block11 : fourCells 1 12785 25 11 = fast27Blocks25 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell25 : weightedShellBall 1 12785 25 = fast27Shells 25 := by
  apply shell_from_blocks 1 12785 25 fast27Blocks25 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast27Shell25Block0
  · exact fast27Shell25Block1
  · exact fast27Shell25Block2
  · exact fast27Shell25Block3
  · exact fast27Shell25Block4
  · exact fast27Shell25Block5
  · exact fast27Shell25Block6
  · exact fast27Shell25Block7
  · exact fast27Shell25Block8
  · exact fast27Shell25Block9
  · exact fast27Shell25Block10
  · exact fast27Shell25Block11

private def fast27Blocks26 : Fin 12 → Ball := ![⟨70540317144174890836227165288,11386347591373556821728832820,243⟩,⟨293347302210,-450115128716,462⟩,⟨0,0,106495⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell26Block0 : fourCells 1 12785 26 0 = fast27Blocks26 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell26Block1 : fourCells 1 12785 26 1 = fast27Blocks26 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell26Block2 : fourCells 1 12785 26 2 = fast27Blocks26 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell26Block3 : fourCells 1 12785 26 3 = fast27Blocks26 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell26Block4 : fourCells 1 12785 26 4 = fast27Blocks26 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell26Block5 : fourCells 1 12785 26 5 = fast27Blocks26 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell26Block6 : fourCells 1 12785 26 6 = fast27Blocks26 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell26Block7 : fourCells 1 12785 26 7 = fast27Blocks26 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell26Block8 : fourCells 1 12785 26 8 = fast27Blocks26 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell26Block9 : fourCells 1 12785 26 9 = fast27Blocks26 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell26Block10 : fourCells 1 12785 26 10 = fast27Blocks26 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell26Block11 : fourCells 1 12785 26 11 = fast27Blocks26 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell26 : weightedShellBall 1 12785 26 = fast27Shells 26 := by
  apply shell_from_blocks 1 12785 26 fast27Blocks26 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast27Shell26Block0
  · exact fast27Shell26Block1
  · exact fast27Shell26Block2
  · exact fast27Shell26Block3
  · exact fast27Shell26Block4
  · exact fast27Shell26Block5
  · exact fast27Shell26Block6
  · exact fast27Shell26Block7
  · exact fast27Shell26Block8
  · exact fast27Shell26Block9
  · exact fast27Shell26Block10
  · exact fast27Shell26Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell27 : weightedShellBall 1 12785 27 = fast27Shells 27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell28 : weightedShellBall 1 12785 28 = fast27Shells 28 := by decide +kernel

private def fast27Blocks29 : Fin 12 → Ball := ![⟨5106379045060868875955429,736584896154994995897468,359⟩,⟨187035,-294094,721⟩,⟨0,0,154273⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell29Block0 : fourCells 1 12785 29 0 = fast27Blocks29 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell29Block1 : fourCells 1 12785 29 1 = fast27Blocks29 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell29Block2 : fourCells 1 12785 29 2 = fast27Blocks29 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell29Block3 : fourCells 1 12785 29 3 = fast27Blocks29 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell29Block4 : fourCells 1 12785 29 4 = fast27Blocks29 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell29Block5 : fourCells 1 12785 29 5 = fast27Blocks29 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell29Block6 : fourCells 1 12785 29 6 = fast27Blocks29 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell29Block7 : fourCells 1 12785 29 7 = fast27Blocks29 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell29Block8 : fourCells 1 12785 29 8 = fast27Blocks29 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell29Block9 : fourCells 1 12785 29 9 = fast27Blocks29 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell29Block10 : fourCells 1 12785 29 10 = fast27Blocks29 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell29Block11 : fourCells 1 12785 29 11 = fast27Blocks29 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell29 : weightedShellBall 1 12785 29 = fast27Shells 29 := by
  apply shell_from_blocks 1 12785 29 fast27Blocks29 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast27Shell29Block0
  · exact fast27Shell29Block1
  · exact fast27Shell29Block2
  · exact fast27Shell29Block3
  · exact fast27Shell29Block4
  · exact fast27Shell29Block5
  · exact fast27Shell29Block6
  · exact fast27Shell29Block7
  · exact fast27Shell29Block8
  · exact fast27Shell29Block9
  · exact fast27Shell29Block10
  · exact fast27Shell29Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell30 : weightedShellBall 1 12785 30 = fast27Shells 30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell31 : weightedShellBall 1 12785 31 = fast27Shells 31 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast27Blocks32 : Fin 12 → Ball := ![⟨373457246904535195743,48692200799449209778,559⟩,⟨0,0,1161⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell32Block0 : fourCells 1 12785 32 0 = fast27Blocks32 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell32Block1 : fourCells 1 12785 32 1 = fast27Blocks32 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell32Block2 : fourCells 1 12785 32 2 = fast27Blocks32 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell32Block3 : fourCells 1 12785 32 3 = fast27Blocks32 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell32Block4 : fourCells 1 12785 32 4 = fast27Blocks32 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell32Block5 : fourCells 1 12785 32 5 = fast27Blocks32 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell32Block6 : fourCells 1 12785 32 6 = fast27Blocks32 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell32Block7 : fourCells 1 12785 32 7 = fast27Blocks32 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell32Block8 : fourCells 1 12785 32 8 = fast27Blocks32 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell32Block9 : fourCells 1 12785 32 9 = fast27Blocks32 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell32Block10 : fourCells 1 12785 32 10 = fast27Blocks32 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell32Block11 : fourCells 1 12785 32 11 = fast27Blocks32 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell32 : weightedShellBall 1 12785 32 = fast27Shells 32 := by
  apply shell_from_blocks 1 12785 32 fast27Blocks32 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast27Shell32Block0
  · exact fast27Shell32Block1
  · exact fast27Shell32Block2
  · exact fast27Shell32Block3
  · exact fast27Shell32Block4
  · exact fast27Shell32Block5
  · exact fast27Shell32Block6
  · exact fast27Shell32Block7
  · exact fast27Shell32Block8
  · exact fast27Shell32Block9
  · exact fast27Shell32Block10
  · exact fast27Shell32Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell33 : weightedShellBall 1 12785 33 = fast27Shells 33 := by decide +kernel

private def fast27Blocks34 : Fin 12 → Ball := ![⟨656286505710495507,80415214740181865,768⟩,⟨0,0,1614⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell34Block0 : fourCells 1 12785 34 0 = fast27Blocks34 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell34Block1 : fourCells 1 12785 34 1 = fast27Blocks34 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell34Block2 : fourCells 1 12785 34 2 = fast27Blocks34 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell34Block3 : fourCells 1 12785 34 3 = fast27Blocks34 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell34Block4 : fourCells 1 12785 34 4 = fast27Blocks34 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell34Block5 : fourCells 1 12785 34 5 = fast27Blocks34 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell34Block6 : fourCells 1 12785 34 6 = fast27Blocks34 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell34Block7 : fourCells 1 12785 34 7 = fast27Blocks34 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell34Block8 : fourCells 1 12785 34 8 = fast27Blocks34 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell34Block9 : fourCells 1 12785 34 9 = fast27Blocks34 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell34Block10 : fourCells 1 12785 34 10 = fast27Blocks34 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell34Block11 : fourCells 1 12785 34 11 = fast27Blocks34 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell34 : weightedShellBall 1 12785 34 = fast27Shells 34 := by
  apply shell_from_blocks 1 12785 34 fast27Blocks34 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast27Shell34Block0
  · exact fast27Shell34Block1
  · exact fast27Shell34Block2
  · exact fast27Shell34Block3
  · exact fast27Shell34Block4
  · exact fast27Shell34Block5
  · exact fast27Shell34Block6
  · exact fast27Shell34Block7
  · exact fast27Shell34Block8
  · exact fast27Shell34Block9
  · exact fast27Shell34Block10
  · exact fast27Shell34Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell35 : weightedShellBall 1 12785 35 = fast27Shells 35 := by decide +kernel

private def fast27Blocks36 : Fin 12 → Ball := ![⟨1157219378242451,133741235844376,1067⟩,⟨0,0,1502⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell36Block0 : fourCells 1 12785 36 0 = fast27Blocks36 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell36Block1 : fourCells 1 12785 36 1 = fast27Blocks36 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell36Block2 : fourCells 1 12785 36 2 = fast27Blocks36 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell36Block3 : fourCells 1 12785 36 3 = fast27Blocks36 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell36Block4 : fourCells 1 12785 36 4 = fast27Blocks36 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell36Block5 : fourCells 1 12785 36 5 = fast27Blocks36 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell36Block6 : fourCells 1 12785 36 6 = fast27Blocks36 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell36Block7 : fourCells 1 12785 36 7 = fast27Blocks36 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell36Block8 : fourCells 1 12785 36 8 = fast27Blocks36 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell36Block9 : fourCells 1 12785 36 9 = fast27Blocks36 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell36Block10 : fourCells 1 12785 36 10 = fast27Blocks36 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell36Block11 : fourCells 1 12785 36 11 = fast27Blocks36 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell36 : weightedShellBall 1 12785 36 = fast27Shells 36 := by
  apply shell_from_blocks 1 12785 36 fast27Blocks36 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast27Shell36Block0
  · exact fast27Shell36Block1
  · exact fast27Shell36Block2
  · exact fast27Shell36Block3
  · exact fast27Shell36Block4
  · exact fast27Shell36Block5
  · exact fast27Shell36Block6
  · exact fast27Shell36Block7
  · exact fast27Shell36Block8
  · exact fast27Shell36Block9
  · exact fast27Shell36Block10
  · exact fast27Shell36Block11

private def fast27Blocks37 : Fin 12 → Ball := ![⟨48649674038361,5467241171088,1261⟩,⟨0,0,1106⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell37Block0 : fourCells 1 12785 37 0 = fast27Blocks37 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell37Block1 : fourCells 1 12785 37 1 = fast27Blocks37 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell37Block2 : fourCells 1 12785 37 2 = fast27Blocks37 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell37Block3 : fourCells 1 12785 37 3 = fast27Blocks37 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell37Block4 : fourCells 1 12785 37 4 = fast27Blocks37 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell37Block5 : fourCells 1 12785 37 5 = fast27Blocks37 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell37Block6 : fourCells 1 12785 37 6 = fast27Blocks37 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell37Block7 : fourCells 1 12785 37 7 = fast27Blocks37 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell37Block8 : fourCells 1 12785 37 8 = fast27Blocks37 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell37Block9 : fourCells 1 12785 37 9 = fast27Blocks37 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell37Block10 : fourCells 1 12785 37 10 = fast27Blocks37 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell37Block11 : fourCells 1 12785 37 11 = fast27Blocks37 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell37 : weightedShellBall 1 12785 37 = fast27Shells 37 := by
  apply shell_from_blocks 1 12785 37 fast27Blocks37 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast27Shell37Block0
  · exact fast27Shell37Block1
  · exact fast27Shell37Block2
  · exact fast27Shell37Block3
  · exact fast27Shell37Block4
  · exact fast27Shell37Block5
  · exact fast27Shell37Block6
  · exact fast27Shell37Block7
  · exact fast27Shell37Block8
  · exact fast27Shell37Block9
  · exact fast27Shell37Block10
  · exact fast27Shell37Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell38 : weightedShellBall 1 12785 38 = fast27Shells 38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell39 : weightedShellBall 1 12785 39 = fast27Shells 39 := by decide +kernel

private def fast27Blocks40 : Fin 12 → Ball := ![⟨3629840440,376713549,2113⟩,⟨0,0,861⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell40Block0 : fourCells 1 12785 40 0 = fast27Blocks40 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell40Block1 : fourCells 1 12785 40 1 = fast27Blocks40 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell40Block2 : fourCells 1 12785 40 2 = fast27Blocks40 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell40Block3 : fourCells 1 12785 40 3 = fast27Blocks40 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell40Block4 : fourCells 1 12785 40 4 = fast27Blocks40 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell40Block5 : fourCells 1 12785 40 5 = fast27Blocks40 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell40Block6 : fourCells 1 12785 40 6 = fast27Blocks40 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell40Block7 : fourCells 1 12785 40 7 = fast27Blocks40 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell40Block8 : fourCells 1 12785 40 8 = fast27Blocks40 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell40Block9 : fourCells 1 12785 40 9 = fast27Blocks40 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell40Block10 : fourCells 1 12785 40 10 = fast27Blocks40 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell40Block11 : fourCells 1 12785 40 11 = fast27Blocks40 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell40 : weightedShellBall 1 12785 40 = fast27Shells 40 := by
  apply shell_from_blocks 1 12785 40 fast27Blocks40 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast27Shell40Block0
  · exact fast27Shell40Block1
  · exact fast27Shell40Block2
  · exact fast27Shell40Block3
  · exact fast27Shell40Block4
  · exact fast27Shell40Block5
  · exact fast27Shell40Block6
  · exact fast27Shell40Block7
  · exact fast27Shell40Block8
  · exact fast27Shell40Block9
  · exact fast27Shell40Block10
  · exact fast27Shell40Block11

private def fast27Blocks41 : Fin 12 → Ball := ![⟨153007758,15484621,2514⟩,⟨0,0,1602⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell41Block0 : fourCells 1 12785 41 0 = fast27Blocks41 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell41Block1 : fourCells 1 12785 41 1 = fast27Blocks41 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell41Block2 : fourCells 1 12785 41 2 = fast27Blocks41 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell41Block3 : fourCells 1 12785 41 3 = fast27Blocks41 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell41Block4 : fourCells 1 12785 41 4 = fast27Blocks41 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell41Block5 : fourCells 1 12785 41 5 = fast27Blocks41 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell41Block6 : fourCells 1 12785 41 6 = fast27Blocks41 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell41Block7 : fourCells 1 12785 41 7 = fast27Blocks41 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell41Block8 : fourCells 1 12785 41 8 = fast27Blocks41 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell41Block9 : fourCells 1 12785 41 9 = fast27Blocks41 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell41Block10 : fourCells 1 12785 41 10 = fast27Blocks41 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell41Block11 : fourCells 1 12785 41 11 = fast27Blocks41 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell41 : weightedShellBall 1 12785 41 = fast27Shells 41 := by
  apply shell_from_blocks 1 12785 41 fast27Blocks41 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast27Shell41Block0
  · exact fast27Shell41Block1
  · exact fast27Shell41Block2
  · exact fast27Shell41Block3
  · exact fast27Shell41Block4
  · exact fast27Shell41Block5
  · exact fast27Shell41Block6
  · exact fast27Shell41Block7
  · exact fast27Shell41Block8
  · exact fast27Shell41Block9
  · exact fast27Shell41Block10
  · exact fast27Shell41Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell42 : weightedShellBall 1 12785 42 = fast27Shells 42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell43 : weightedShellBall 1 12785 43 = fast27Shells 43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell44 : weightedShellBall 1 12785 44 = fast27Shells 44 := by decide +kernel

private def fast27Blocks45 : Fin 12 → Ball := ![⟨397,42,5165⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell45Block0 : fourCells 1 12785 45 0 = fast27Blocks45 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell45Block1 : fourCells 1 12785 45 1 = fast27Blocks45 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell45Block2 : fourCells 1 12785 45 2 = fast27Blocks45 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell45Block3 : fourCells 1 12785 45 3 = fast27Blocks45 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell45Block4 : fourCells 1 12785 45 4 = fast27Blocks45 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell45Block5 : fourCells 1 12785 45 5 = fast27Blocks45 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell45Block6 : fourCells 1 12785 45 6 = fast27Blocks45 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell45Block7 : fourCells 1 12785 45 7 = fast27Blocks45 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell45Block8 : fourCells 1 12785 45 8 = fast27Blocks45 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell45Block9 : fourCells 1 12785 45 9 = fast27Blocks45 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell45Block10 : fourCells 1 12785 45 10 = fast27Blocks45 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell45Block11 : fourCells 1 12785 45 11 = fast27Blocks45 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell45 : weightedShellBall 1 12785 45 = fast27Shells 45 := by
  apply shell_from_blocks 1 12785 45 fast27Blocks45 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast27Shell45Block0
  · exact fast27Shell45Block1
  · exact fast27Shell45Block2
  · exact fast27Shell45Block3
  · exact fast27Shell45Block4
  · exact fast27Shell45Block5
  · exact fast27Shell45Block6
  · exact fast27Shell45Block7
  · exact fast27Shell45Block8
  · exact fast27Shell45Block9
  · exact fast27Shell45Block10
  · exact fast27Shell45Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell46 : weightedShellBall 1 12785 46 = fast27Shells 46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell47 : weightedShellBall 1 12785 47 = fast27Shells 47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell48 : weightedShellBall 1 12785 48 = fast27Shells 48 := by decide +kernel

private def fast27Blocks49 : Fin 12 → Ball := ![⟨0,0,8582⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell49Block0 : fourCells 1 12785 49 0 = fast27Blocks49 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell49Block1 : fourCells 1 12785 49 1 = fast27Blocks49 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell49Block2 : fourCells 1 12785 49 2 = fast27Blocks49 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell49Block3 : fourCells 1 12785 49 3 = fast27Blocks49 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell49Block4 : fourCells 1 12785 49 4 = fast27Blocks49 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell49Block5 : fourCells 1 12785 49 5 = fast27Blocks49 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell49Block6 : fourCells 1 12785 49 6 = fast27Blocks49 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell49Block7 : fourCells 1 12785 49 7 = fast27Blocks49 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell49Block8 : fourCells 1 12785 49 8 = fast27Blocks49 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell49Block9 : fourCells 1 12785 49 9 = fast27Blocks49 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell49Block10 : fourCells 1 12785 49 10 = fast27Blocks49 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell49Block11 : fourCells 1 12785 49 11 = fast27Blocks49 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell49 : weightedShellBall 1 12785 49 = fast27Shells 49 := by
  apply shell_from_blocks 1 12785 49 fast27Blocks49 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast27Shell49Block0
  · exact fast27Shell49Block1
  · exact fast27Shell49Block2
  · exact fast27Shell49Block3
  · exact fast27Shell49Block4
  · exact fast27Shell49Block5
  · exact fast27Shell49Block6
  · exact fast27Shell49Block7
  · exact fast27Shell49Block8
  · exact fast27Shell49Block9
  · exact fast27Shell49Block10
  · exact fast27Shell49Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast27Blocks50 : Fin 12 → Ball := ![⟨0,0,9258⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell50Block0 : fourCells 1 12785 50 0 = fast27Blocks50 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell50Block1 : fourCells 1 12785 50 1 = fast27Blocks50 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell50Block2 : fourCells 1 12785 50 2 = fast27Blocks50 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell50Block3 : fourCells 1 12785 50 3 = fast27Blocks50 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell50Block4 : fourCells 1 12785 50 4 = fast27Blocks50 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell50Block5 : fourCells 1 12785 50 5 = fast27Blocks50 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell50Block6 : fourCells 1 12785 50 6 = fast27Blocks50 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell50Block7 : fourCells 1 12785 50 7 = fast27Blocks50 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell50Block8 : fourCells 1 12785 50 8 = fast27Blocks50 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell50Block9 : fourCells 1 12785 50 9 = fast27Blocks50 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell50Block10 : fourCells 1 12785 50 10 = fast27Blocks50 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell50Block11 : fourCells 1 12785 50 11 = fast27Blocks50 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell50 : weightedShellBall 1 12785 50 = fast27Shells 50 := by
  apply shell_from_blocks 1 12785 50 fast27Blocks50 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast27Shell50Block0
  · exact fast27Shell50Block1
  · exact fast27Shell50Block2
  · exact fast27Shell50Block3
  · exact fast27Shell50Block4
  · exact fast27Shell50Block5
  · exact fast27Shell50Block6
  · exact fast27Shell50Block7
  · exact fast27Shell50Block8
  · exact fast27Shell50Block9
  · exact fast27Shell50Block10
  · exact fast27Shell50Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell51 : weightedShellBall 1 12785 51 = fast27Shells 51 := by decide +kernel

private def fast27Blocks52 : Fin 12 → Ball := ![⟨0,0,8558⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell52Block0 : fourCells 1 12785 52 0 = fast27Blocks52 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell52Block1 : fourCells 1 12785 52 1 = fast27Blocks52 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell52Block2 : fourCells 1 12785 52 2 = fast27Blocks52 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell52Block3 : fourCells 1 12785 52 3 = fast27Blocks52 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell52Block4 : fourCells 1 12785 52 4 = fast27Blocks52 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell52Block5 : fourCells 1 12785 52 5 = fast27Blocks52 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell52Block6 : fourCells 1 12785 52 6 = fast27Blocks52 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell52Block7 : fourCells 1 12785 52 7 = fast27Blocks52 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell52Block8 : fourCells 1 12785 52 8 = fast27Blocks52 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell52Block9 : fourCells 1 12785 52 9 = fast27Blocks52 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell52Block10 : fourCells 1 12785 52 10 = fast27Blocks52 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell52Block11 : fourCells 1 12785 52 11 = fast27Blocks52 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell52 : weightedShellBall 1 12785 52 = fast27Shells 52 := by
  apply shell_from_blocks 1 12785 52 fast27Blocks52 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast27Shell52Block0
  · exact fast27Shell52Block1
  · exact fast27Shell52Block2
  · exact fast27Shell52Block3
  · exact fast27Shell52Block4
  · exact fast27Shell52Block5
  · exact fast27Shell52Block6
  · exact fast27Shell52Block7
  · exact fast27Shell52Block8
  · exact fast27Shell52Block9
  · exact fast27Shell52Block10
  · exact fast27Shell52Block11

private def fast27Blocks53 : Fin 12 → Ball := ![⟨0,0,10293⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell53Block0 : fourCells 1 12785 53 0 = fast27Blocks53 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell53Block1 : fourCells 1 12785 53 1 = fast27Blocks53 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell53Block2 : fourCells 1 12785 53 2 = fast27Blocks53 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell53Block3 : fourCells 1 12785 53 3 = fast27Blocks53 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell53Block4 : fourCells 1 12785 53 4 = fast27Blocks53 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell53Block5 : fourCells 1 12785 53 5 = fast27Blocks53 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell53Block6 : fourCells 1 12785 53 6 = fast27Blocks53 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell53Block7 : fourCells 1 12785 53 7 = fast27Blocks53 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell53Block8 : fourCells 1 12785 53 8 = fast27Blocks53 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell53Block9 : fourCells 1 12785 53 9 = fast27Blocks53 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell53Block10 : fourCells 1 12785 53 10 = fast27Blocks53 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell53Block11 : fourCells 1 12785 53 11 = fast27Blocks53 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell53 : weightedShellBall 1 12785 53 = fast27Shells 53 := by
  apply shell_from_blocks 1 12785 53 fast27Blocks53 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast27Shell53Block0
  · exact fast27Shell53Block1
  · exact fast27Shell53Block2
  · exact fast27Shell53Block3
  · exact fast27Shell53Block4
  · exact fast27Shell53Block5
  · exact fast27Shell53Block6
  · exact fast27Shell53Block7
  · exact fast27Shell53Block8
  · exact fast27Shell53Block9
  · exact fast27Shell53Block10
  · exact fast27Shell53Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell54 : weightedShellBall 1 12785 54 = fast27Shells 54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell55 : weightedShellBall 1 12785 55 = fast27Shells 55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell56 : weightedShellBall 1 12785 56 = fast27Shells 56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell57 : weightedShellBall 1 12785 57 = fast27Shells 57 := by decide +kernel

private def fast27Blocks58 : Fin 12 → Ball := ![⟨0,0,12665⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell58Block0 : fourCells 1 12785 58 0 = fast27Blocks58 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell58Block1 : fourCells 1 12785 58 1 = fast27Blocks58 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell58Block2 : fourCells 1 12785 58 2 = fast27Blocks58 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell58Block3 : fourCells 1 12785 58 3 = fast27Blocks58 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell58Block4 : fourCells 1 12785 58 4 = fast27Blocks58 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell58Block5 : fourCells 1 12785 58 5 = fast27Blocks58 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell58Block6 : fourCells 1 12785 58 6 = fast27Blocks58 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell58Block7 : fourCells 1 12785 58 7 = fast27Blocks58 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell58Block8 : fourCells 1 12785 58 8 = fast27Blocks58 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell58Block9 : fourCells 1 12785 58 9 = fast27Blocks58 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell58Block10 : fourCells 1 12785 58 10 = fast27Blocks58 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell58Block11 : fourCells 1 12785 58 11 = fast27Blocks58 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell58 : weightedShellBall 1 12785 58 = fast27Shells 58 := by
  apply shell_from_blocks 1 12785 58 fast27Blocks58 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast27Shell58Block0
  · exact fast27Shell58Block1
  · exact fast27Shell58Block2
  · exact fast27Shell58Block3
  · exact fast27Shell58Block4
  · exact fast27Shell58Block5
  · exact fast27Shell58Block6
  · exact fast27Shell58Block7
  · exact fast27Shell58Block8
  · exact fast27Shell58Block9
  · exact fast27Shell58Block10
  · exact fast27Shell58Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell59 : weightedShellBall 1 12785 59 = fast27Shells 59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shell60 : weightedShellBall 1 12785 60 = fast27Shells 60 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast27Shells_correct : ∀ n : Fin 61, weightedShellBall 1 12785 n.val = fast27Shells n := by
  intro n
  fin_cases n
  · exact fast27Shell0
  · exact fast27Shell1
  · exact fast27Shell2
  · exact fast27Shell3
  · exact fast27Shell4
  · exact fast27Shell5
  · exact fast27Shell6
  · exact fast27Shell7
  · exact fast27Shell8
  · exact fast27Shell9
  · exact fast27Shell10
  · exact fast27Shell11
  · exact fast27Shell12
  · exact fast27Shell13
  · exact fast27Shell14
  · exact fast27Shell15
  · exact fast27Shell16
  · exact fast27Shell17
  · exact fast27Shell18
  · exact fast27Shell19
  · exact fast27Shell20
  · exact fast27Shell21
  · exact fast27Shell22
  · exact fast27Shell23
  · exact fast27Shell24
  · exact fast27Shell25
  · exact fast27Shell26
  · exact fast27Shell27
  · exact fast27Shell28
  · exact fast27Shell29
  · exact fast27Shell30
  · exact fast27Shell31
  · exact fast27Shell32
  · exact fast27Shell33
  · exact fast27Shell34
  · exact fast27Shell35
  · exact fast27Shell36
  · exact fast27Shell37
  · exact fast27Shell38
  · exact fast27Shell39
  · exact fast27Shell40
  · exact fast27Shell41
  · exact fast27Shell42
  · exact fast27Shell43
  · exact fast27Shell44
  · exact fast27Shell45
  · exact fast27Shell46
  · exact fast27Shell47
  · exact fast27Shell48
  · exact fast27Shell49
  · exact fast27Shell50
  · exact fast27Shell51
  · exact fast27Shell52
  · exact fast27Shell53
  · exact fast27Shell54
  · exact fast27Shell55
  · exact fast27Shell56
  · exact fast27Shell57
  · exact fast27Shell58
  · exact fast27Shell59
  · exact fast27Shell60

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private def endpointCert27 : endpointGuard 1 3 true := by
  have h := endpointSum_eq_table 1 12785 fast27Shells fast27Shells_correct
  unfold endpointGuard
  rw [show endpointMilli 1 3 true = 12785 by decide, h]
  decide +kernel

end A263979EndpointRuntime
theorem OMA.solution : OMA.R_oeis_a263979_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro i hlo hhi
  have h (b : Bool) : A263979Quadrature.endpointGuard 1 i b := by
    apply (A263979EndpointRuntime.endpointGuard_agrees 1 i b).mp
    have ih : i=2 ∨ i=3 := by
      have e : i.val = 2 ∨ i.val = 3 := by omega
      rcases e with e|e
      · exact Or.inl (Fin.ext e)
      · exact Or.inr (Fin.ext e)
    rcases ih with rfl|rfl <;> cases b
    · exact A263979EndpointRuntime.endpointCert24
    · exact A263979EndpointRuntime.endpointCert25
    · exact A263979EndpointRuntime.endpointCert26
    · exact A263979EndpointRuntime.endpointCert27
  simpa [A263979Hecke.thetaUpper,A263979Hecke.harmonicTheta,
    A263979Hecke.thetaGeneratorTerm,A263979Known.left,A263979Known.right,
    A263979Known.upperMillis] using A263979Quadrature.sign_at 1 i h
