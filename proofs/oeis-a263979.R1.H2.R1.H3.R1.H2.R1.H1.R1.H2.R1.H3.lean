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

def fast28Shells : Fin 61 → Ball := ![⟨0,0,0⟩,⟨-1820490409568814027732466325392596862974619721601329897841465924,19422571524176510611307705948066350439521370716523014501976675392,32959833772⟩,⟨1674042246588054316965145315388808128282548075327284430562037440,13556991562912723691686050496349212039237853325369424760668907968,22555587968⟩,⟨0,0,0⟩,⟨182877949422271222607080369972077352207985818403110245744181248,310651110996199883553077157693618177119452171231450087017529344,16997402624⟩,⟨-36440997619014676443522469013972840143602604589480548741818744,-44563021835236642093874484674667986110311449907478701350241384,125098610736⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨10726606608362034832902031995991311159299583029706770350080,7265492431268988469746376501475652409608474109098010411008,11479121920⟩,⟨698671372023119967824603220369813417134586983867344724040,413302792080690503231867153471989748571149675015409643776,27478937664⟩,⟨-72728414684900448477289080149236617256399449331422611968,-38215642893620006541860348749770477788585205182602514432,80417468032⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-137017152916299496938110778892894753815444899041144,-54029228684616118793461035947939453007887297833608,4960789160⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1270689867280630303770072327776161141967524986880,401484014261122422285603960291954789712040296448,8174436352⟩,⟨-50286423622946673776985302901507261905723957360,-14903183674973689588908886215232077739977619176,11178632088⟩,⟨3418196267684373078604626459795567486969439488,953927653035124003769285886549390040606291968,21258479808⟩,⟨0,0,0⟩,⟨-14880595570969479499829119104175014289967104,-3719103521965695672020415820420832040706048,57709957120⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨4838179171491766895006201890788079764,959080734280025694803676718559223744,480866271600⟩,⟨-2137025845352070742467280025208704,-406806004626556216804689910825472,4368445824⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-28531185297111897386332409600672,-4853238934158124842590986465072,1087025507912⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1556337327682877164896649216,239279481469672162844475392,7851737088⟩,⟨0,0,0⟩,⟨-2646048016047660534519936,-382310748864948593235712,10546826112⟩,⟨0,0,0⟩,⟨7735291923846756722688,1054127430755667569664,19147622400⟩,⟨179317826680431897880,23761588323245738704,9614774048⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-62425213028433920,-7639060949696512,60181544960⟩,⟨2181236582521728,260281989734024,67679972552⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-10981486872,-1327736448,173297267640⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,225726547956⟩,⟨0,0,489152499264⟩,⟨0,0,0⟩,⟨0,0,4731236352⟩,⟨0,0,447013324032⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1294309943680⟩,⟨0,0,0⟩,⟨0,0,0⟩]

end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell0 : weightedShellBall 1 15074 0 = fast28Shells 0 := by decide +kernel

private def fast28Blocks1 : Fin 12 → Ball := ![⟨-1620907494282418909468696713100000538520105995711112049605338614,-1399738076041147234372680649871757469004627065256331571165328190,2092⟩,⟨-2619900001754244553039860312984040464830300530611188849843214262,9254196489268469754153760788794170524610876081973072816994814781,1985⟩,⟨3176101006796304684444991202465975259295403142445677421600479842,-1913770288303144269661769105293704538535405952683438952498791908,1870⟩,⟨789549037557573977405772980138845361921197486598072294075536152,-1095028170162120130033799619789195278352969512807910238351357794,726⟩,⟨-178498435620569298323220980526203159272056937604690544224931969,9181468366478593796017159016887943297837090183991884910441720,3234⟩,⟨-1474642650408351708854766490491055838817233568934455500313490,796866891464575770885289141530342323388237115085920327163598,9336⟩,⟨7927425288198822005848129151784264191787882571590607719041,4591001510780814966007123388275619442506857523185168504089,115279⟩,⟨136271153319107278315381334832263679182057585935305837,22616850848555680137145416257185430699352126847434696,298963⟩,⟨-408384361080260445599986228984987905349479062970,-1268489009006299278075635244098538773947930533322,6764424⟩,⟨-37036322136428639108237053516633113644,-55942599532588301552428718966722518542,18569362⟩,⟨-1180562235787826601393432404,1888161514016901367914339720,2215806232⟩,⟨0,0,5998384940⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell1Block0 : fourCells 1 15074 1 0 = fast28Blocks1 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell1Block1 : fourCells 1 15074 1 1 = fast28Blocks1 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell1Block2 : fourCells 1 15074 1 2 = fast28Blocks1 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell1Block3 : fourCells 1 15074 1 3 = fast28Blocks1 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell1Block4 : fourCells 1 15074 1 4 = fast28Blocks1 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell1Block5 : fourCells 1 15074 1 5 = fast28Blocks1 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell1Block6 : fourCells 1 15074 1 6 = fast28Blocks1 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell1Block7 : fourCells 1 15074 1 7 = fast28Blocks1 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell1Block8 : fourCells 1 15074 1 8 = fast28Blocks1 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell1Block9 : fourCells 1 15074 1 9 = fast28Blocks1 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell1Block10 : fourCells 1 15074 1 10 = fast28Blocks1 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell1Block11 : fourCells 1 15074 1 11 = fast28Blocks1 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell1 : weightedShellBall 1 15074 1 = fast28Shells 1 := by
  apply shell_from_blocks 1 15074 1 fast28Blocks1 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast28Shell1Block0
  · exact fast28Shell1Block1
  · exact fast28Shell1Block2
  · exact fast28Shell1Block3
  · exact fast28Shell1Block4
  · exact fast28Shell1Block5
  · exact fast28Shell1Block6
  · exact fast28Shell1Block7
  · exact fast28Shell1Block8
  · exact fast28Shell1Block9
  · exact fast28Shell1Block10
  · exact fast28Shell1Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast28Blocks2 : Fin 12 → Ball := ![⟨-783140201206337632953228471235308409677485809173834550626220,163875311711744269749398138557345693606477806767860168181031642,119⟩,⟨23179559528827734214525411301715580937462862061589065287932689,54974796825277775570431660091275724898659247184789487072241260,91⟩,⟨3757022177442700319310090307045822895436326584349146523016387,-6948330576217383848974822229805491314775044920263310972977315,266⟩,⟨3824131438999935505467776657249039760953407885047015069615,-73978463804366864179007707554685701523430197003304466862627,501⟩,⟨-355529578364745166141927427059799816060644803558259293988,193668887521092110666038864930500249918998368130849472053,4490⟩,⟨-3986440655059419633182133007801647079400976569520638,4623478236115413444334819584535812751046129946786253,13449⟩,⟨57266418213236433552406159153485451802131578308,13747692490922810769970252521179731511210034814,343177⟩,⟨2962942422987017187588387720248789296,-111815323342818511823893162447379507,850899⟩,⟨-44126475917295592599413614,-87966861731738387486894886,98117256⟩,⟨0,0,253100814⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell2Block0 : fourCells 1 15074 2 0 = fast28Blocks2 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell2Block1 : fourCells 1 15074 2 1 = fast28Blocks2 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell2Block2 : fourCells 1 15074 2 2 = fast28Blocks2 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell2Block3 : fourCells 1 15074 2 3 = fast28Blocks2 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell2Block4 : fourCells 1 15074 2 4 = fast28Blocks2 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell2Block5 : fourCells 1 15074 2 5 = fast28Blocks2 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell2Block6 : fourCells 1 15074 2 6 = fast28Blocks2 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell2Block7 : fourCells 1 15074 2 7 = fast28Blocks2 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell2Block8 : fourCells 1 15074 2 8 = fast28Blocks2 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell2Block9 : fourCells 1 15074 2 9 = fast28Blocks2 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell2Block10 : fourCells 1 15074 2 10 = fast28Blocks2 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell2Block11 : fourCells 1 15074 2 11 = fast28Blocks2 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell2 : weightedShellBall 1 15074 2 = fast28Shells 2 := by
  apply shell_from_blocks 1 15074 2 fast28Blocks2 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast28Shell2Block0
  · exact fast28Shell2Block1
  · exact fast28Shell2Block2
  · exact fast28Shell2Block3
  · exact fast28Shell2Block4
  · exact fast28Shell2Block5
  · exact fast28Shell2Block6
  · exact fast28Shell2Block7
  · exact fast28Shell2Block8
  · exact fast28Shell2Block9
  · exact fast28Shell2Block10
  · exact fast28Shell2Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell3 : weightedShellBall 1 15074 3 = fast28Shells 3 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast28Blocks4 : Fin 12 → Ball := ![⟨175886551389821614844921201253924855760751163614628123976051,301543040210129360195768472976316971045743579919650885498910,74⟩,⟨2704332620540116550426030628524632808747255556657744869547,1845057083184876562847884804578314424331635736113499586874,85⟩,⟨863555189859303806283197018812329251968981349560563290,-17871454334319260051725354472329935423100489361623202209,330⟩,⟨-82863014458966339414290079424178790512679773937092,-256755314132061050978072837121073710783463878061156,674⟩,⟨-1835412960187968481638559929500504596973220012,1845415798215957804710172596344932396255349375,12937⟩,⟨-63895839797983697028922788452881975,114404019172150248854130017350809181,37925⟩,⟨4334666082571717119989743,356791407522860485622081,4967140⟩,⟨0,0,11579861⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell4Block0 : fourCells 1 15074 4 0 = fast28Blocks4 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell4Block1 : fourCells 1 15074 4 1 = fast28Blocks4 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell4Block2 : fourCells 1 15074 4 2 = fast28Blocks4 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell4Block3 : fourCells 1 15074 4 3 = fast28Blocks4 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell4Block4 : fourCells 1 15074 4 4 = fast28Blocks4 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell4Block5 : fourCells 1 15074 4 5 = fast28Blocks4 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell4Block6 : fourCells 1 15074 4 6 = fast28Blocks4 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell4Block7 : fourCells 1 15074 4 7 = fast28Blocks4 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell4Block8 : fourCells 1 15074 4 8 = fast28Blocks4 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell4Block9 : fourCells 1 15074 4 9 = fast28Blocks4 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell4Block10 : fourCells 1 15074 4 10 = fast28Blocks4 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell4Block11 : fourCells 1 15074 4 11 = fast28Blocks4 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell4 : weightedShellBall 1 15074 4 = fast28Shells 4 := by
  apply shell_from_blocks 1 15074 4 fast28Blocks4 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast28Shell4Block0
  · exact fast28Shell4Block1
  · exact fast28Shell4Block2
  · exact fast28Shell4Block3
  · exact fast28Shell4Block4
  · exact fast28Shell4Block5
  · exact fast28Shell4Block6
  · exact fast28Shell4Block7
  · exact fast28Shell4Block8
  · exact fast28Shell4Block9
  · exact fast28Shell4Block10
  · exact fast28Shell4Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast28Blocks5 : Fin 12 → Ball := ![⟨8621230294428053199377225490464142734974858880286591051581,10558948358611627291390978892669440346533529906947369988362,75⟩,⟨22271832038660982608475502403898804450935703479751249717,11055861275336360969687752677968666906113803418222542449,86⟩,⟨-1742443234064713059722646341460100141246467795696913,-27503732994752375671139291222178808687925478585483653,390⟩,⟨-6716250150688167279365509660289948845544888233,-16245448646467383219431731752018380019936372525,820⟩,⟨-4806376961107861968391108758734600402281,5462820234531703884537096186550463803238,24037⟩,⟨-307481823921514957330551790,607926794462115022221650519,69664⟩,⟨42136592601728,2165248935709,20980920⟩,⟨0,0,8596354⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell5Block0 : fourCells 1 15074 5 0 = fast28Blocks5 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell5Block1 : fourCells 1 15074 5 1 = fast28Blocks5 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell5Block2 : fourCells 1 15074 5 2 = fast28Blocks5 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell5Block3 : fourCells 1 15074 5 3 = fast28Blocks5 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell5Block4 : fourCells 1 15074 5 4 = fast28Blocks5 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell5Block5 : fourCells 1 15074 5 5 = fast28Blocks5 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell5Block6 : fourCells 1 15074 5 6 = fast28Blocks5 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell5Block7 : fourCells 1 15074 5 7 = fast28Blocks5 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell5Block8 : fourCells 1 15074 5 8 = fast28Blocks5 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell5Block9 : fourCells 1 15074 5 9 = fast28Blocks5 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell5Block10 : fourCells 1 15074 5 10 = fast28Blocks5 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell5Block11 : fourCells 1 15074 5 11 = fast28Blocks5 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell5 : weightedShellBall 1 15074 5 = fast28Shells 5 := by
  apply shell_from_blocks 1 15074 5 fast28Blocks5 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast28Shell5Block0
  · exact fast28Shell5Block1
  · exact fast28Shell5Block2
  · exact fast28Shell5Block3
  · exact fast28Shell5Block4
  · exact fast28Shell5Block5
  · exact fast28Shell5Block6
  · exact fast28Shell5Block7
  · exact fast28Shell5Block8
  · exact fast28Shell5Block9
  · exact fast28Shell5Block10
  · exact fast28Shell5Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell6 : weightedShellBall 1 15074 6 = fast28Shells 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell7 : weightedShellBall 1 15074 7 = fast28Shells 7 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast28Blocks8 : Fin 12 → Ball := ![⟨654688514445896827412267158051942805719144482346350149,443447690828406326024269706444205024897407534600984647,79⟩,⟨11595955220993749059123348351202262175951801475751,2775058989655464085986114115548248207526170857267,95⟩,⟨-27458468564358971884812173908260842989643660,-111700884452895439749234164098102010750156578,752⟩,⟨-2849145697539665792312826129907537,-5041765170347014108149886992170501,1706⟩,⟨-113118030528074250273583,155405451779055543361777,184093⟩,⟨0,0,513905⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell8Block0 : fourCells 1 15074 8 0 = fast28Blocks8 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell8Block1 : fourCells 1 15074 8 1 = fast28Blocks8 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell8Block2 : fourCells 1 15074 8 2 = fast28Blocks8 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell8Block3 : fourCells 1 15074 8 3 = fast28Blocks8 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell8Block4 : fourCells 1 15074 8 4 = fast28Blocks8 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell8Block5 : fourCells 1 15074 8 5 = fast28Blocks8 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell8Block6 : fourCells 1 15074 8 6 = fast28Blocks8 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell8Block7 : fourCells 1 15074 8 7 = fast28Blocks8 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell8Block8 : fourCells 1 15074 8 8 = fast28Blocks8 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell8Block9 : fourCells 1 15074 8 9 = fast28Blocks8 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell8Block10 : fourCells 1 15074 8 10 = fast28Blocks8 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell8Block11 : fourCells 1 15074 8 11 = fast28Blocks8 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell8 : weightedShellBall 1 15074 8 = fast28Shells 8 := by
  apply shell_from_blocks 1 15074 8 fast28Blocks8 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast28Shell8Block0
  · exact fast28Shell8Block1
  · exact fast28Shell8Block2
  · exact fast28Shell8Block3
  · exact fast28Shell8Block4
  · exact fast28Shell8Block5
  · exact fast28Shell8Block6
  · exact fast28Shell8Block7
  · exact fast28Shell8Block8
  · exact fast28Shell8Block9
  · exact fast28Shell8Block10
  · exact fast28Shell8Block11

private def fast28Blocks9 : Fin 12 → Ball := ![⟨26622043301027074811747912230098989860545478899630088,15748449762508096436473477697061311023086450918021266,81⟩,⟨94026532841182785001546174832166282722021606159,18157226730582366907136492829897711638125523192,100⟩,⟨-51915391552849996851433075953371471354669,-184053385557481659651456073298604673233556,981⟩,⟨-212370726556528004097972090866,-356554790135853739622717999350,2260⟩,⟨-341839372543659302,486927140139161152,375915⟩,⟨0,0,667719⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell9Block0 : fourCells 1 15074 9 0 = fast28Blocks9 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell9Block1 : fourCells 1 15074 9 1 = fast28Blocks9 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell9Block2 : fourCells 1 15074 9 2 = fast28Blocks9 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell9Block3 : fourCells 1 15074 9 3 = fast28Blocks9 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell9Block4 : fourCells 1 15074 9 4 = fast28Blocks9 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell9Block5 : fourCells 1 15074 9 5 = fast28Blocks9 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell9Block6 : fourCells 1 15074 9 6 = fast28Blocks9 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell9Block7 : fourCells 1 15074 9 7 = fast28Blocks9 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell9Block8 : fourCells 1 15074 9 8 = fast28Blocks9 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell9Block9 : fourCells 1 15074 9 9 = fast28Blocks9 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell9Block10 : fourCells 1 15074 9 10 = fast28Blocks9 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell9Block11 : fourCells 1 15074 9 11 = fast28Blocks9 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell9 : weightedShellBall 1 15074 9 = fast28Shells 9 := by
  apply shell_from_blocks 1 15074 9 fast28Blocks9 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast28Shell9Block0
  · exact fast28Shell9Block1
  · exact fast28Shell9Block2
  · exact fast28Shell9Block3
  · exact fast28Shell9Block4
  · exact fast28Shell9Block5
  · exact fast28Shell9Block6
  · exact fast28Shell9Block7
  · exact fast28Shell9Block8
  · exact fast28Shell9Block9
  · exact fast28Shell9Block10
  · exact fast28Shell9Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast28Blocks10 : Fin 12 → Ball := ![⟨1078160028872229833330433310678411322558061715245207,566526844174824957245257069133032972630609747222472,83⟩,⟨767571480193478130802799892197126257366183670,119974260601716085387985878066306456059719962,102⟩,⟨-95693357290969203185293797399914416298,-306998983573978771632099806807880976601,1305⟩,⟨-15876804995685449966092465,-25581468962427202888939346,3038⟩,⟨-1050419322886,1540628038185,776380⟩,⟨0,0,411239⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell10Block0 : fourCells 1 15074 10 0 = fast28Blocks10 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell10Block1 : fourCells 1 15074 10 1 = fast28Blocks10 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell10Block2 : fourCells 1 15074 10 2 = fast28Blocks10 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell10Block3 : fourCells 1 15074 10 3 = fast28Blocks10 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell10Block4 : fourCells 1 15074 10 4 = fast28Blocks10 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell10Block5 : fourCells 1 15074 10 5 = fast28Blocks10 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell10Block6 : fourCells 1 15074 10 6 = fast28Blocks10 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell10Block7 : fourCells 1 15074 10 7 = fast28Blocks10 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell10Block8 : fourCells 1 15074 10 8 = fast28Blocks10 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell10Block9 : fourCells 1 15074 10 9 = fast28Blocks10 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell10Block10 : fourCells 1 15074 10 10 = fast28Blocks10 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell10Block11 : fourCells 1 15074 10 11 = fast28Blocks10 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell10 : weightedShellBall 1 15074 10 = fast28Shells 10 := by
  apply shell_from_blocks 1 15074 10 fast28Blocks10 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast28Shell10Block0
  · exact fast28Shell10Block1
  · exact fast28Shell10Block2
  · exact fast28Shell10Block3
  · exact fast28Shell10Block4
  · exact fast28Shell10Block5
  · exact fast28Shell10Block6
  · exact fast28Shell10Block7
  · exact fast28Shell10Block8
  · exact fast28Shell10Block9
  · exact fast28Shell10Block10
  · exact fast28Shell10Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell11 : weightedShellBall 1 15074 11 = fast28Shells 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell12 : weightedShellBall 1 15074 12 = fast28Shells 12 := by decide +kernel

private def fast28Blocks13 : Fin 12 → Ball := ![⟨71661690422477458287832521621402263097947901230,28257964758467919090345204011826237516207395413,92⟩,⟨433327718500290482613419253186541736795,34741349567527434056347814453269058157,121⟩,⟨-565261718202972788886756516141,-1506480882865276838456135628479,3332⟩,⟨-6782960685147,-10057332824132,7867⟩,⟨0,0,2583143⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell13Block0 : fourCells 1 15074 13 0 = fast28Blocks13 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell13Block1 : fourCells 1 15074 13 1 = fast28Blocks13 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell13Block2 : fourCells 1 15074 13 2 = fast28Blocks13 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell13Block3 : fourCells 1 15074 13 3 = fast28Blocks13 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell13Block4 : fourCells 1 15074 13 4 = fast28Blocks13 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell13Block5 : fourCells 1 15074 13 5 = fast28Blocks13 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell13Block6 : fourCells 1 15074 13 6 = fast28Blocks13 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell13Block7 : fourCells 1 15074 13 7 = fast28Blocks13 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell13Block8 : fourCells 1 15074 13 8 = fast28Blocks13 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell13Block9 : fourCells 1 15074 13 9 = fast28Blocks13 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell13Block10 : fourCells 1 15074 13 10 = fast28Blocks13 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell13Block11 : fourCells 1 15074 13 11 = fast28Blocks13 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell13 : weightedShellBall 1 15074 13 = fast28Shells 13 := by
  apply shell_from_blocks 1 15074 13 fast28Blocks13 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast28Shell13Block0
  · exact fast28Shell13Block1
  · exact fast28Shell13Block2
  · exact fast28Shell13Block3
  · exact fast28Shell13Block4
  · exact fast28Shell13Block5
  · exact fast28Shell13Block6
  · exact fast28Shell13Block7
  · exact fast28Shell13Block8
  · exact fast28Shell13Block9
  · exact fast28Shell13Block10
  · exact fast28Shell13Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell14 : weightedShellBall 1 15074 14 = fast28Shells 14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell15 : weightedShellBall 1 15074 15 = fast28Shells 15 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast28Blocks16 : Fin 12 → Ball := ![⟨4847297161917017837609147218852917073233456,1531539971385683468817800797812194088644492,108⟩,⟨255796736712325937000036999139048,8368740226311399868957605130662,150⟩,⟨-3265118376753427049609,-7842207553760680774512,9242⟩,⟨0,0,21683⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell16Block0 : fourCells 1 15074 16 0 = fast28Blocks16 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell16Block1 : fourCells 1 15074 16 1 = fast28Blocks16 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell16Block2 : fourCells 1 15074 16 2 = fast28Blocks16 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell16Block3 : fourCells 1 15074 16 3 = fast28Blocks16 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell16Block4 : fourCells 1 15074 16 4 = fast28Blocks16 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell16Block5 : fourCells 1 15074 16 5 = fast28Blocks16 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell16Block6 : fourCells 1 15074 16 6 = fast28Blocks16 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell16Block7 : fourCells 1 15074 16 7 = fast28Blocks16 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell16Block8 : fourCells 1 15074 16 8 = fast28Blocks16 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell16Block9 : fourCells 1 15074 16 9 = fast28Blocks16 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell16Block10 : fourCells 1 15074 16 10 = fast28Blocks16 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell16Block11 : fourCells 1 15074 16 11 = fast28Blocks16 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell16 : weightedShellBall 1 15074 16 = fast28Shells 16 := by
  apply shell_from_blocks 1 15074 16 fast28Blocks16 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast28Shell16Block0
  · exact fast28Shell16Block1
  · exact fast28Shell16Block2
  · exact fast28Shell16Block3
  · exact fast28Shell16Block4
  · exact fast28Shell16Block5
  · exact fast28Shell16Block6
  · exact fast28Shell16Block7
  · exact fast28Shell16Block8
  · exact fast28Shell16Block9
  · exact fast28Shell16Block10
  · exact fast28Shell16Block11

private def fast28Blocks17 : Fin 12 → Ball := ![⟨198421760560618400851853951295096446103222,58805453435092590365130451585133264717047,115⟩,⟨2162438888142527976731163741513,44604578335106783200064731929,164⟩,⟨-5858902232365733005,-13720339859901705133,13141⟩,⟨0,0,30689⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell17Block0 : fourCells 1 15074 17 0 = fast28Blocks17 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell17Block1 : fourCells 1 15074 17 1 = fast28Blocks17 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell17Block2 : fourCells 1 15074 17 2 = fast28Blocks17 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell17Block3 : fourCells 1 15074 17 3 = fast28Blocks17 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell17Block4 : fourCells 1 15074 17 4 = fast28Blocks17 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell17Block5 : fourCells 1 15074 17 5 = fast28Blocks17 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell17Block6 : fourCells 1 15074 17 6 = fast28Blocks17 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell17Block7 : fourCells 1 15074 17 7 = fast28Blocks17 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell17Block8 : fourCells 1 15074 17 8 = fast28Blocks17 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell17Block9 : fourCells 1 15074 17 9 = fast28Blocks17 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell17Block10 : fourCells 1 15074 17 10 = fast28Blocks17 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell17Block11 : fourCells 1 15074 17 11 = fast28Blocks17 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell17 : weightedShellBall 1 15074 17 = fast28Shells 17 := by
  apply shell_from_blocks 1 15074 17 fast28Blocks17 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast28Shell17Block0
  · exact fast28Shell17Block1
  · exact fast28Shell17Block2
  · exact fast28Shell17Block3
  · exact fast28Shell17Block4
  · exact fast28Shell17Block5
  · exact fast28Shell17Block6
  · exact fast28Shell17Block7
  · exact fast28Shell17Block8
  · exact fast28Shell17Block9
  · exact fast28Shell17Block10
  · exact fast28Shell17Block11

private def fast28Blocks18 : Fin 12 → Ball := ![⟨8140423210249657064305451694209026261215,2271775579739768851829366289846722967826,123⟩,⟨18340093627387424150982618223,181240975884445534090403003,181⟩,⟨-10519929016350266,-24096555296013037,18753⟩,⟨0,0,31570⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell18Block0 : fourCells 1 15074 18 0 = fast28Blocks18 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell18Block1 : fourCells 1 15074 18 1 = fast28Blocks18 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell18Block2 : fourCells 1 15074 18 2 = fast28Blocks18 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell18Block3 : fourCells 1 15074 18 3 = fast28Blocks18 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell18Block4 : fourCells 1 15074 18 4 = fast28Blocks18 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell18Block5 : fourCells 1 15074 18 5 = fast28Blocks18 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell18Block6 : fourCells 1 15074 18 6 = fast28Blocks18 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell18Block7 : fourCells 1 15074 18 7 = fast28Blocks18 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell18Block8 : fourCells 1 15074 18 8 = fast28Blocks18 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell18Block9 : fourCells 1 15074 18 9 = fast28Blocks18 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell18Block10 : fourCells 1 15074 18 10 = fast28Blocks18 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell18Block11 : fourCells 1 15074 18 11 = fast28Blocks18 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell18 : weightedShellBall 1 15074 18 = fast28Shells 18 := by
  apply shell_from_blocks 1 15074 18 fast28Blocks18 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast28Shell18Block0
  · exact fast28Shell18Block1
  · exact fast28Shell18Block2
  · exact fast28Shell18Block3
  · exact fast28Shell18Block4
  · exact fast28Shell18Block5
  · exact fast28Shell18Block6
  · exact fast28Shell18Block7
  · exact fast28Shell18Block8
  · exact fast28Shell18Block9
  · exact fast28Shell18Block10
  · exact fast28Shell18Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell19 : weightedShellBall 1 15074 19 = fast28Shells 19 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast28Blocks20 : Fin 12 → Ball := ![⟨13787316520183567294477398818998667078,3445860562779541209551365138075902349,146⟩,⟨1330546179028278731910150,-11152902942553874384414,223⟩,⟨-34001058829,-75065162347,38585⟩,⟨0,0,14516⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell20Block0 : fourCells 1 15074 20 0 = fast28Blocks20 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell20Block1 : fourCells 1 15074 20 1 = fast28Blocks20 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell20Block2 : fourCells 1 15074 20 2 = fast28Blocks20 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell20Block3 : fourCells 1 15074 20 3 = fast28Blocks20 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell20Block4 : fourCells 1 15074 20 4 = fast28Blocks20 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell20Block5 : fourCells 1 15074 20 5 = fast28Blocks20 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell20Block6 : fourCells 1 15074 20 6 = fast28Blocks20 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell20Block7 : fourCells 1 15074 20 7 = fast28Blocks20 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell20Block8 : fourCells 1 15074 20 8 = fast28Blocks20 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell20Block9 : fourCells 1 15074 20 9 = fast28Blocks20 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell20Block10 : fourCells 1 15074 20 10 = fast28Blocks20 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell20Block11 : fourCells 1 15074 20 11 = fast28Blocks20 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell20 : weightedShellBall 1 15074 20 = fast28Shells 20 := by
  apply shell_from_blocks 1 15074 20 fast28Blocks20 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast28Shell20Block0
  · exact fast28Shell20Block1
  · exact fast28Shell20Block2
  · exact fast28Shell20Block3
  · exact fast28Shell20Block4
  · exact fast28Shell20Block5
  · exact fast28Shell20Block6
  · exact fast28Shell20Block7
  · exact fast28Shell20Block8
  · exact fast28Shell20Block9
  · exact fast28Shell20Block10
  · exact fast28Shell20Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell21 : weightedShellBall 1 15074 21 = fast28Shells 21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell22 : weightedShellBall 1 15074 22 = fast28Shells 22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell23 : weightedShellBall 1 15074 23 = fast28Shells 23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell24 : weightedShellBall 1 15074 24 = fast28Shells 24 := by decide +kernel

private def fast28Blocks25 : Fin 12 → Ball := ![⟨1679244628730529298658842898260,332879605006874201600206403148,247⟩,⟨62046136717891,-2559930765052,417⟩,⟨0,0,166236⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell25Block0 : fourCells 1 15074 25 0 = fast28Blocks25 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell25Block1 : fourCells 1 15074 25 1 = fast28Blocks25 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell25Block2 : fourCells 1 15074 25 2 = fast28Blocks25 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell25Block3 : fourCells 1 15074 25 3 = fast28Blocks25 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell25Block4 : fourCells 1 15074 25 4 = fast28Blocks25 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell25Block5 : fourCells 1 15074 25 5 = fast28Blocks25 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell25Block6 : fourCells 1 15074 25 6 = fast28Blocks25 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell25Block7 : fourCells 1 15074 25 7 = fast28Blocks25 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell25Block8 : fourCells 1 15074 25 8 = fast28Blocks25 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell25Block9 : fourCells 1 15074 25 9 = fast28Blocks25 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell25Block10 : fourCells 1 15074 25 10 = fast28Blocks25 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell25Block11 : fourCells 1 15074 25 11 = fast28Blocks25 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell25 : weightedShellBall 1 15074 25 = fast28Shells 25 := by
  apply shell_from_blocks 1 15074 25 fast28Blocks25 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast28Shell25Block0
  · exact fast28Shell25Block1
  · exact fast28Shell25Block2
  · exact fast28Shell25Block3
  · exact fast28Shell25Block4
  · exact fast28Shell25Block5
  · exact fast28Shell25Block6
  · exact fast28Shell25Block7
  · exact fast28Shell25Block8
  · exact fast28Shell25Block9
  · exact fast28Shell25Block10
  · exact fast28Shell25Block11

private def fast28Blocks26 : Fin 12 → Ball := ![⟨69855708856958378859964162690,13297790423200713178723594335,279⟩,⟨535540545247,-24804598819,480⟩,⟨0,0,142038⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell26Block0 : fourCells 1 15074 26 0 = fast28Blocks26 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell26Block1 : fourCells 1 15074 26 1 = fast28Blocks26 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell26Block2 : fourCells 1 15074 26 2 = fast28Blocks26 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell26Block3 : fourCells 1 15074 26 3 = fast28Blocks26 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell26Block4 : fourCells 1 15074 26 4 = fast28Blocks26 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell26Block5 : fourCells 1 15074 26 5 = fast28Blocks26 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell26Block6 : fourCells 1 15074 26 6 = fast28Blocks26 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell26Block7 : fourCells 1 15074 26 7 = fast28Blocks26 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell26Block8 : fourCells 1 15074 26 8 = fast28Blocks26 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell26Block9 : fourCells 1 15074 26 9 = fast28Blocks26 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell26Block10 : fourCells 1 15074 26 10 = fast28Blocks26 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell26Block11 : fourCells 1 15074 26 11 = fast28Blocks26 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell26 : weightedShellBall 1 15074 26 = fast28Shells 26 := by
  apply shell_from_blocks 1 15074 26 fast28Blocks26 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast28Shell26Block0
  · exact fast28Shell26Block1
  · exact fast28Shell26Block2
  · exact fast28Shell26Block3
  · exact fast28Shell26Block4
  · exact fast28Shell26Block5
  · exact fast28Shell26Block6
  · exact fast28Shell26Block7
  · exact fast28Shell26Block8
  · exact fast28Shell26Block9
  · exact fast28Shell26Block10
  · exact fast28Shell26Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell27 : weightedShellBall 1 15074 27 = fast28Shells 27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell28 : weightedShellBall 1 15074 28 = fast28Shells 28 := by decide +kernel

private def fast28Blocks29 : Fin 12 → Ball := ![⟨5066489414462441236913719,861824821847067070697625,421⟩,⟨347317,-20639,751⟩,⟨0,0,191859⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell29Block0 : fourCells 1 15074 29 0 = fast28Blocks29 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell29Block1 : fourCells 1 15074 29 1 = fast28Blocks29 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell29Block2 : fourCells 1 15074 29 2 = fast28Blocks29 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell29Block3 : fourCells 1 15074 29 3 = fast28Blocks29 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell29Block4 : fourCells 1 15074 29 4 = fast28Blocks29 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell29Block5 : fourCells 1 15074 29 5 = fast28Blocks29 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell29Block6 : fourCells 1 15074 29 6 = fast28Blocks29 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell29Block7 : fourCells 1 15074 29 7 = fast28Blocks29 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell29Block8 : fourCells 1 15074 29 8 = fast28Blocks29 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell29Block9 : fourCells 1 15074 29 9 = fast28Blocks29 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell29Block10 : fourCells 1 15074 29 10 = fast28Blocks29 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell29Block11 : fourCells 1 15074 29 11 = fast28Blocks29 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell29 : weightedShellBall 1 15074 29 = fast28Shells 29 := by
  apply shell_from_blocks 1 15074 29 fast28Blocks29 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast28Shell29Block0
  · exact fast28Shell29Block1
  · exact fast28Shell29Block2
  · exact fast28Shell29Block3
  · exact fast28Shell29Block4
  · exact fast28Shell29Block5
  · exact fast28Shell29Block6
  · exact fast28Shell29Block7
  · exact fast28Shell29Block8
  · exact fast28Shell29Block9
  · exact fast28Shell29Block10
  · exact fast28Shell29Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell30 : weightedShellBall 1 15074 30 = fast28Shells 30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell31 : weightedShellBall 1 15074 31 = fast28Shells 31 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast28Blocks32 : Fin 12 → Ball := ![⟨371059734268874446129,57048673980157890998,662⟩,⟨0,0,1210⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell32Block0 : fourCells 1 15074 32 0 = fast28Blocks32 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell32Block1 : fourCells 1 15074 32 1 = fast28Blocks32 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell32Block2 : fourCells 1 15074 32 2 = fast28Blocks32 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell32Block3 : fourCells 1 15074 32 3 = fast28Blocks32 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell32Block4 : fourCells 1 15074 32 4 = fast28Blocks32 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell32Block5 : fourCells 1 15074 32 5 = fast28Blocks32 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell32Block6 : fourCells 1 15074 32 6 = fast28Blocks32 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell32Block7 : fourCells 1 15074 32 7 = fast28Blocks32 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell32Block8 : fourCells 1 15074 32 8 = fast28Blocks32 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell32Block9 : fourCells 1 15074 32 9 = fast28Blocks32 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell32Block10 : fourCells 1 15074 32 10 = fast28Blocks32 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell32Block11 : fourCells 1 15074 32 11 = fast28Blocks32 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell32 : weightedShellBall 1 15074 32 = fast28Shells 32 := by
  apply shell_from_blocks 1 15074 32 fast28Blocks32 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast28Shell32Block0
  · exact fast28Shell32Block1
  · exact fast28Shell32Block2
  · exact fast28Shell32Block3
  · exact fast28Shell32Block4
  · exact fast28Shell32Block5
  · exact fast28Shell32Block6
  · exact fast28Shell32Block7
  · exact fast28Shell32Block8
  · exact fast28Shell32Block9
  · exact fast28Shell32Block10
  · exact fast28Shell32Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell33 : weightedShellBall 1 15074 33 = fast28Shells 33 := by decide +kernel

private def fast28Blocks34 : Fin 12 → Ball := ![⟨652553746184297103,94283365179059026,913⟩,⟨0,0,1688⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell34Block0 : fourCells 1 15074 34 0 = fast28Blocks34 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell34Block1 : fourCells 1 15074 34 1 = fast28Blocks34 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell34Block2 : fourCells 1 15074 34 2 = fast28Blocks34 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell34Block3 : fourCells 1 15074 34 3 = fast28Blocks34 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell34Block4 : fourCells 1 15074 34 4 = fast28Blocks34 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell34Block5 : fourCells 1 15074 34 5 = fast28Blocks34 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell34Block6 : fourCells 1 15074 34 6 = fast28Blocks34 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell34Block7 : fourCells 1 15074 34 7 = fast28Blocks34 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell34Block8 : fourCells 1 15074 34 8 = fast28Blocks34 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell34Block9 : fourCells 1 15074 34 9 = fast28Blocks34 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell34Block10 : fourCells 1 15074 34 10 = fast28Blocks34 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell34Block11 : fourCells 1 15074 34 11 = fast28Blocks34 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell34 : weightedShellBall 1 15074 34 = fast28Shells 34 := by
  apply shell_from_blocks 1 15074 34 fast28Blocks34 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast28Shell34Block0
  · exact fast28Shell34Block1
  · exact fast28Shell34Block2
  · exact fast28Shell34Block3
  · exact fast28Shell34Block4
  · exact fast28Shell34Block5
  · exact fast28Shell34Block6
  · exact fast28Shell34Block7
  · exact fast28Shell34Block8
  · exact fast28Shell34Block9
  · exact fast28Shell34Block10
  · exact fast28Shell34Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell35 : weightedShellBall 1 15074 35 = fast28Shells 35 := by decide +kernel

private def fast28Blocks36 : Fin 12 → Ball := ![⟨1151348273034842,156900063877051,1277⟩,⟨0,0,1573⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell36Block0 : fourCells 1 15074 36 0 = fast28Blocks36 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell36Block1 : fourCells 1 15074 36 1 = fast28Blocks36 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell36Block2 : fourCells 1 15074 36 2 = fast28Blocks36 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell36Block3 : fourCells 1 15074 36 3 = fast28Blocks36 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell36Block4 : fourCells 1 15074 36 4 = fast28Blocks36 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell36Block5 : fourCells 1 15074 36 5 = fast28Blocks36 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell36Block6 : fourCells 1 15074 36 6 = fast28Blocks36 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell36Block7 : fourCells 1 15074 36 7 = fast28Blocks36 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell36Block8 : fourCells 1 15074 36 8 = fast28Blocks36 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell36Block9 : fourCells 1 15074 36 9 = fast28Blocks36 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell36Block10 : fourCells 1 15074 36 10 = fast28Blocks36 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell36Block11 : fourCells 1 15074 36 11 = fast28Blocks36 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell36 : weightedShellBall 1 15074 36 = fast28Shells 36 := by
  apply shell_from_blocks 1 15074 36 fast28Blocks36 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast28Shell36Block0
  · exact fast28Shell36Block1
  · exact fast28Shell36Block2
  · exact fast28Shell36Block3
  · exact fast28Shell36Block4
  · exact fast28Shell36Block5
  · exact fast28Shell36Block6
  · exact fast28Shell36Block7
  · exact fast28Shell36Block8
  · exact fast28Shell36Block9
  · exact fast28Shell36Block10
  · exact fast28Shell36Block11

private def fast28Blocks37 : Fin 12 → Ball := ![⟨48416018487635,6415656049658,1512⟩,⟨0,0,1084⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell37Block0 : fourCells 1 15074 37 0 = fast28Blocks37 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell37Block1 : fourCells 1 15074 37 1 = fast28Blocks37 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell37Block2 : fourCells 1 15074 37 2 = fast28Blocks37 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell37Block3 : fourCells 1 15074 37 3 = fast28Blocks37 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell37Block4 : fourCells 1 15074 37 4 = fast28Blocks37 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell37Block5 : fourCells 1 15074 37 5 = fast28Blocks37 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell37Block6 : fourCells 1 15074 37 6 = fast28Blocks37 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell37Block7 : fourCells 1 15074 37 7 = fast28Blocks37 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell37Block8 : fourCells 1 15074 37 8 = fast28Blocks37 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell37Block9 : fourCells 1 15074 37 9 = fast28Blocks37 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell37Block10 : fourCells 1 15074 37 10 = fast28Blocks37 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell37Block11 : fourCells 1 15074 37 11 = fast28Blocks37 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell37 : weightedShellBall 1 15074 37 = fast28Shells 37 := by
  apply shell_from_blocks 1 15074 37 fast28Blocks37 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast28Shell37Block0
  · exact fast28Shell37Block1
  · exact fast28Shell37Block2
  · exact fast28Shell37Block3
  · exact fast28Shell37Block4
  · exact fast28Shell37Block5
  · exact fast28Shell37Block6
  · exact fast28Shell37Block7
  · exact fast28Shell37Block8
  · exact fast28Shell37Block9
  · exact fast28Shell37Block10
  · exact fast28Shell37Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell38 : weightedShellBall 1 15074 38 = fast28Shells 38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell39 : weightedShellBall 1 15074 39 = fast28Shells 39 := by decide +kernel

private def fast28Blocks40 : Fin 12 → Ball := ![⟨3614926595,442363642,2552⟩,⟨0,0,933⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell40Block0 : fourCells 1 15074 40 0 = fast28Blocks40 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell40Block1 : fourCells 1 15074 40 1 = fast28Blocks40 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell40Block2 : fourCells 1 15074 40 2 = fast28Blocks40 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell40Block3 : fourCells 1 15074 40 3 = fast28Blocks40 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell40Block4 : fourCells 1 15074 40 4 = fast28Blocks40 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell40Block5 : fourCells 1 15074 40 5 = fast28Blocks40 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell40Block6 : fourCells 1 15074 40 6 = fast28Blocks40 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell40Block7 : fourCells 1 15074 40 7 = fast28Blocks40 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell40Block8 : fourCells 1 15074 40 8 = fast28Blocks40 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell40Block9 : fourCells 1 15074 40 9 = fast28Blocks40 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell40Block10 : fourCells 1 15074 40 10 = fast28Blocks40 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell40Block11 : fourCells 1 15074 40 11 = fast28Blocks40 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell40 : weightedShellBall 1 15074 40 = fast28Shells 40 := by
  apply shell_from_blocks 1 15074 40 fast28Blocks40 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast28Shell40Block0
  · exact fast28Shell40Block1
  · exact fast28Shell40Block2
  · exact fast28Shell40Block3
  · exact fast28Shell40Block4
  · exact fast28Shell40Block5
  · exact fast28Shell40Block6
  · exact fast28Shell40Block7
  · exact fast28Shell40Block8
  · exact fast28Shell40Block9
  · exact fast28Shell40Block10
  · exact fast28Shell40Block11

private def fast28Blocks41 : Fin 12 → Ball := ![⟨152409456,18186673,3037⟩,⟨0,0,1692⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell41Block0 : fourCells 1 15074 41 0 = fast28Blocks41 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell41Block1 : fourCells 1 15074 41 1 = fast28Blocks41 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell41Block2 : fourCells 1 15074 41 2 = fast28Blocks41 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell41Block3 : fourCells 1 15074 41 3 = fast28Blocks41 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell41Block4 : fourCells 1 15074 41 4 = fast28Blocks41 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell41Block5 : fourCells 1 15074 41 5 = fast28Blocks41 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell41Block6 : fourCells 1 15074 41 6 = fast28Blocks41 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell41Block7 : fourCells 1 15074 41 7 = fast28Blocks41 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell41Block8 : fourCells 1 15074 41 8 = fast28Blocks41 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell41Block9 : fourCells 1 15074 41 9 = fast28Blocks41 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell41Block10 : fourCells 1 15074 41 10 = fast28Blocks41 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell41Block11 : fourCells 1 15074 41 11 = fast28Blocks41 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell41 : weightedShellBall 1 15074 41 = fast28Shells 41 := by
  apply shell_from_blocks 1 15074 41 fast28Blocks41 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast28Shell41Block0
  · exact fast28Shell41Block1
  · exact fast28Shell41Block2
  · exact fast28Shell41Block3
  · exact fast28Shell41Block4
  · exact fast28Shell41Block5
  · exact fast28Shell41Block6
  · exact fast28Shell41Block7
  · exact fast28Shell41Block8
  · exact fast28Shell41Block9
  · exact fast28Shell41Block10
  · exact fast28Shell41Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell42 : weightedShellBall 1 15074 42 = fast28Shells 42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell43 : weightedShellBall 1 15074 43 = fast28Shells 43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell44 : weightedShellBall 1 15074 44 = fast28Shells 44 := by decide +kernel

private def fast28Blocks45 : Fin 12 → Ball := ![⟨397,48,6265⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell45Block0 : fourCells 1 15074 45 0 = fast28Blocks45 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell45Block1 : fourCells 1 15074 45 1 = fast28Blocks45 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell45Block2 : fourCells 1 15074 45 2 = fast28Blocks45 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell45Block3 : fourCells 1 15074 45 3 = fast28Blocks45 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell45Block4 : fourCells 1 15074 45 4 = fast28Blocks45 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell45Block5 : fourCells 1 15074 45 5 = fast28Blocks45 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell45Block6 : fourCells 1 15074 45 6 = fast28Blocks45 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell45Block7 : fourCells 1 15074 45 7 = fast28Blocks45 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell45Block8 : fourCells 1 15074 45 8 = fast28Blocks45 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell45Block9 : fourCells 1 15074 45 9 = fast28Blocks45 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell45Block10 : fourCells 1 15074 45 10 = fast28Blocks45 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell45Block11 : fourCells 1 15074 45 11 = fast28Blocks45 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell45 : weightedShellBall 1 15074 45 = fast28Shells 45 := by
  apply shell_from_blocks 1 15074 45 fast28Blocks45 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast28Shell45Block0
  · exact fast28Shell45Block1
  · exact fast28Shell45Block2
  · exact fast28Shell45Block3
  · exact fast28Shell45Block4
  · exact fast28Shell45Block5
  · exact fast28Shell45Block6
  · exact fast28Shell45Block7
  · exact fast28Shell45Block8
  · exact fast28Shell45Block9
  · exact fast28Shell45Block10
  · exact fast28Shell45Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell46 : weightedShellBall 1 15074 46 = fast28Shells 46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell47 : weightedShellBall 1 15074 47 = fast28Shells 47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell48 : weightedShellBall 1 15074 48 = fast28Shells 48 := by decide +kernel

private def fast28Blocks49 : Fin 12 → Ball := ![⟨0,0,9789⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell49Block0 : fourCells 1 15074 49 0 = fast28Blocks49 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell49Block1 : fourCells 1 15074 49 1 = fast28Blocks49 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell49Block2 : fourCells 1 15074 49 2 = fast28Blocks49 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell49Block3 : fourCells 1 15074 49 3 = fast28Blocks49 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell49Block4 : fourCells 1 15074 49 4 = fast28Blocks49 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell49Block5 : fourCells 1 15074 49 5 = fast28Blocks49 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell49Block6 : fourCells 1 15074 49 6 = fast28Blocks49 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell49Block7 : fourCells 1 15074 49 7 = fast28Blocks49 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell49Block8 : fourCells 1 15074 49 8 = fast28Blocks49 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell49Block9 : fourCells 1 15074 49 9 = fast28Blocks49 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell49Block10 : fourCells 1 15074 49 10 = fast28Blocks49 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell49Block11 : fourCells 1 15074 49 11 = fast28Blocks49 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell49 : weightedShellBall 1 15074 49 = fast28Shells 49 := by
  apply shell_from_blocks 1 15074 49 fast28Blocks49 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast28Shell49Block0
  · exact fast28Shell49Block1
  · exact fast28Shell49Block2
  · exact fast28Shell49Block3
  · exact fast28Shell49Block4
  · exact fast28Shell49Block5
  · exact fast28Shell49Block6
  · exact fast28Shell49Block7
  · exact fast28Shell49Block8
  · exact fast28Shell49Block9
  · exact fast28Shell49Block10
  · exact fast28Shell49Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast28Blocks50 : Fin 12 → Ball := ![⟨0,0,10611⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell50Block0 : fourCells 1 15074 50 0 = fast28Blocks50 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell50Block1 : fourCells 1 15074 50 1 = fast28Blocks50 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell50Block2 : fourCells 1 15074 50 2 = fast28Blocks50 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell50Block3 : fourCells 1 15074 50 3 = fast28Blocks50 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell50Block4 : fourCells 1 15074 50 4 = fast28Blocks50 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell50Block5 : fourCells 1 15074 50 5 = fast28Blocks50 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell50Block6 : fourCells 1 15074 50 6 = fast28Blocks50 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell50Block7 : fourCells 1 15074 50 7 = fast28Blocks50 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell50Block8 : fourCells 1 15074 50 8 = fast28Blocks50 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell50Block9 : fourCells 1 15074 50 9 = fast28Blocks50 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell50Block10 : fourCells 1 15074 50 10 = fast28Blocks50 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell50Block11 : fourCells 1 15074 50 11 = fast28Blocks50 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell50 : weightedShellBall 1 15074 50 = fast28Shells 50 := by
  apply shell_from_blocks 1 15074 50 fast28Blocks50 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast28Shell50Block0
  · exact fast28Shell50Block1
  · exact fast28Shell50Block2
  · exact fast28Shell50Block3
  · exact fast28Shell50Block4
  · exact fast28Shell50Block5
  · exact fast28Shell50Block6
  · exact fast28Shell50Block7
  · exact fast28Shell50Block8
  · exact fast28Shell50Block9
  · exact fast28Shell50Block10
  · exact fast28Shell50Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell51 : weightedShellBall 1 15074 51 = fast28Shells 51 := by decide +kernel

private def fast28Blocks52 : Fin 12 → Ball := ![⟨0,0,9666⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell52Block0 : fourCells 1 15074 52 0 = fast28Blocks52 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell52Block1 : fourCells 1 15074 52 1 = fast28Blocks52 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell52Block2 : fourCells 1 15074 52 2 = fast28Blocks52 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell52Block3 : fourCells 1 15074 52 3 = fast28Blocks52 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell52Block4 : fourCells 1 15074 52 4 = fast28Blocks52 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell52Block5 : fourCells 1 15074 52 5 = fast28Blocks52 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell52Block6 : fourCells 1 15074 52 6 = fast28Blocks52 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell52Block7 : fourCells 1 15074 52 7 = fast28Blocks52 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell52Block8 : fourCells 1 15074 52 8 = fast28Blocks52 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell52Block9 : fourCells 1 15074 52 9 = fast28Blocks52 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell52Block10 : fourCells 1 15074 52 10 = fast28Blocks52 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell52Block11 : fourCells 1 15074 52 11 = fast28Blocks52 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell52 : weightedShellBall 1 15074 52 = fast28Shells 52 := by
  apply shell_from_blocks 1 15074 52 fast28Blocks52 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast28Shell52Block0
  · exact fast28Shell52Block1
  · exact fast28Shell52Block2
  · exact fast28Shell52Block3
  · exact fast28Shell52Block4
  · exact fast28Shell52Block5
  · exact fast28Shell52Block6
  · exact fast28Shell52Block7
  · exact fast28Shell52Block8
  · exact fast28Shell52Block9
  · exact fast28Shell52Block10
  · exact fast28Shell52Block11

private def fast28Blocks53 : Fin 12 → Ball := ![⟨0,0,11616⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell53Block0 : fourCells 1 15074 53 0 = fast28Blocks53 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell53Block1 : fourCells 1 15074 53 1 = fast28Blocks53 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell53Block2 : fourCells 1 15074 53 2 = fast28Blocks53 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell53Block3 : fourCells 1 15074 53 3 = fast28Blocks53 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell53Block4 : fourCells 1 15074 53 4 = fast28Blocks53 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell53Block5 : fourCells 1 15074 53 5 = fast28Blocks53 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell53Block6 : fourCells 1 15074 53 6 = fast28Blocks53 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell53Block7 : fourCells 1 15074 53 7 = fast28Blocks53 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell53Block8 : fourCells 1 15074 53 8 = fast28Blocks53 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell53Block9 : fourCells 1 15074 53 9 = fast28Blocks53 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell53Block10 : fourCells 1 15074 53 10 = fast28Blocks53 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell53Block11 : fourCells 1 15074 53 11 = fast28Blocks53 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell53 : weightedShellBall 1 15074 53 = fast28Shells 53 := by
  apply shell_from_blocks 1 15074 53 fast28Blocks53 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast28Shell53Block0
  · exact fast28Shell53Block1
  · exact fast28Shell53Block2
  · exact fast28Shell53Block3
  · exact fast28Shell53Block4
  · exact fast28Shell53Block5
  · exact fast28Shell53Block6
  · exact fast28Shell53Block7
  · exact fast28Shell53Block8
  · exact fast28Shell53Block9
  · exact fast28Shell53Block10
  · exact fast28Shell53Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell54 : weightedShellBall 1 15074 54 = fast28Shells 54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell55 : weightedShellBall 1 15074 55 = fast28Shells 55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell56 : weightedShellBall 1 15074 56 = fast28Shells 56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell57 : weightedShellBall 1 15074 57 = fast28Shells 57 := by decide +kernel

private def fast28Blocks58 : Fin 12 → Ball := ![⟨0,0,14365⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell58Block0 : fourCells 1 15074 58 0 = fast28Blocks58 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell58Block1 : fourCells 1 15074 58 1 = fast28Blocks58 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell58Block2 : fourCells 1 15074 58 2 = fast28Blocks58 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell58Block3 : fourCells 1 15074 58 3 = fast28Blocks58 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell58Block4 : fourCells 1 15074 58 4 = fast28Blocks58 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell58Block5 : fourCells 1 15074 58 5 = fast28Blocks58 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell58Block6 : fourCells 1 15074 58 6 = fast28Blocks58 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell58Block7 : fourCells 1 15074 58 7 = fast28Blocks58 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell58Block8 : fourCells 1 15074 58 8 = fast28Blocks58 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell58Block9 : fourCells 1 15074 58 9 = fast28Blocks58 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell58Block10 : fourCells 1 15074 58 10 = fast28Blocks58 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell58Block11 : fourCells 1 15074 58 11 = fast28Blocks58 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell58 : weightedShellBall 1 15074 58 = fast28Shells 58 := by
  apply shell_from_blocks 1 15074 58 fast28Blocks58 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast28Shell58Block0
  · exact fast28Shell58Block1
  · exact fast28Shell58Block2
  · exact fast28Shell58Block3
  · exact fast28Shell58Block4
  · exact fast28Shell58Block5
  · exact fast28Shell58Block6
  · exact fast28Shell58Block7
  · exact fast28Shell58Block8
  · exact fast28Shell58Block9
  · exact fast28Shell58Block10
  · exact fast28Shell58Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell59 : weightedShellBall 1 15074 59 = fast28Shells 59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shell60 : weightedShellBall 1 15074 60 = fast28Shells 60 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast28Shells_correct : ∀ n : Fin 61, weightedShellBall 1 15074 n.val = fast28Shells n := by
  intro n
  fin_cases n
  · exact fast28Shell0
  · exact fast28Shell1
  · exact fast28Shell2
  · exact fast28Shell3
  · exact fast28Shell4
  · exact fast28Shell5
  · exact fast28Shell6
  · exact fast28Shell7
  · exact fast28Shell8
  · exact fast28Shell9
  · exact fast28Shell10
  · exact fast28Shell11
  · exact fast28Shell12
  · exact fast28Shell13
  · exact fast28Shell14
  · exact fast28Shell15
  · exact fast28Shell16
  · exact fast28Shell17
  · exact fast28Shell18
  · exact fast28Shell19
  · exact fast28Shell20
  · exact fast28Shell21
  · exact fast28Shell22
  · exact fast28Shell23
  · exact fast28Shell24
  · exact fast28Shell25
  · exact fast28Shell26
  · exact fast28Shell27
  · exact fast28Shell28
  · exact fast28Shell29
  · exact fast28Shell30
  · exact fast28Shell31
  · exact fast28Shell32
  · exact fast28Shell33
  · exact fast28Shell34
  · exact fast28Shell35
  · exact fast28Shell36
  · exact fast28Shell37
  · exact fast28Shell38
  · exact fast28Shell39
  · exact fast28Shell40
  · exact fast28Shell41
  · exact fast28Shell42
  · exact fast28Shell43
  · exact fast28Shell44
  · exact fast28Shell45
  · exact fast28Shell46
  · exact fast28Shell47
  · exact fast28Shell48
  · exact fast28Shell49
  · exact fast28Shell50
  · exact fast28Shell51
  · exact fast28Shell52
  · exact fast28Shell53
  · exact fast28Shell54
  · exact fast28Shell55
  · exact fast28Shell56
  · exact fast28Shell57
  · exact fast28Shell58
  · exact fast28Shell59
  · exact fast28Shell60

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private def endpointCert28 : endpointGuard 1 4 false := by
  have h := endpointSum_eq_table 1 15074 fast28Shells fast28Shells_correct
  unfold endpointGuard
  rw [show endpointMilli 1 4 false = 15074 by decide, h]
  decide +kernel

end A263979EndpointRuntime
namespace A263979EndpointRuntime

def fast29Shells : Fin 61 → Ball := ![⟨0,0,0⟩,⟨-1820238339508151061139853944846054196832769379029064115511618256,19421271006448891514589205855396072341422620353521568026455189472,32923464640⟩,⟨1673806606162091645185206372903277651183976043152306341852896448,13556063639249744520174671449104610944262678937538204108793564736,22549189376⟩,⟨0,0,0⟩,⟨182858164792571000858034130350008920947623947909895991484385280,310641330921333331213254719798853706306035152697188628052251648,16995986432⟩,⟨-36437922494670713222501644045201978827454046036557963973985456,-44562555257956197396257159778226192809967942295854447844150760,125135032760⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨10726156414541976224886660630674461189511005133547407704064,7265690098364170165481103496785565367148051678415839199232,11479400448⟩,⟨698647373881931786611358109810598361551236212457235264764,413316892510294633075345387784067503363871575049313628028,27483294168⟩,⟨-72726339152296557902710570577263845442473067176842981376,-38217149604772640746357593125536877763238394195963456896,80359253504⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-137014735346742472794512787051794645541491272515512,-54031903229505615737640398231953208024538865640600,4953634456⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1270674761340813251643729679112738165972747419648,401506057099280358708062440545235679036786606080,8171028480⟩,⟨-50285891841824631140385914817066530624297217176,-14904020411368455098001893629628740130826454368,11172803152⟩,⟨3418163915368779436470659460927691077763423872,953982215526199335048167355077441906387284416,21259739520⟩,⟨0,0,0⟩,⟨-14880480921797159587682096890689640177653760,-3719322477448953568845249305071524366860288,57709957120⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨4838155164957540574837112207804914608,959139719378822700563019887435075352,480918132552⟩,⟨-2137016035355631086519178677113472,-406831169464298858604951673823104,4368598784⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-28531079890285923359584635804992,-4853543353891508720370557944560,1087076190080⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1556332602805165615300476928,239294643008182867533496320,7851737088⟩,⟨0,0,0⟩,⟨-2646040899261791204478720,-382335101956304161675008,10546826112⟩,⟨0,0,0⟩,⟨7735273366458672138240,1054194876398782955520,19147622400⟩,⟨179317419440984526384,23763111610694379944,9614774048⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-62425091663757312,-7639552987791360,60181544960⟩,⟨2181232317638704,260298648538856,67679972552⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-10981486872,-1327736448,173297267640⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,225726547956⟩,⟨0,0,489152499264⟩,⟨0,0,0⟩,⟨0,0,4731725824⟩,⟨0,0,447051806584⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1294400045312⟩,⟨0,0,0⟩,⟨0,0,0⟩]

end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell0 : weightedShellBall 1 15075 0 = fast29Shells 0 := by decide +kernel

private def fast29Blocks1 : Fin 12 → Ball := ![⟨-1618222977136548161707942208556554933409212510913783304123911118,-1400102054779018912357961096896842035863310907642901142528878708,2092⟩,⟨-2624362193792646364604355628455414942326034703136593888518246119,9251368934510388832432975753575670952925856890322431543462843509,1985⟩,⟨3176761944350819741876684426707689564428853079842487178435786758,-1911657790931768484453090245400955042516393003506681152416618213,1871⟩,⟨790733566067934269948439640102155035590531292594824131765929451,-1094018235482948384945773194493527816976501841805575849120943157,726⟩,⟨-178501793158096814794479670942860159143170372838357919434300673,8928147395778782219540261631006156167967735665383581441712044,3232⟩,⟨-1476048898113682821819417170624285219189275324098028054164179,794143239516500002359171879614273937791769807217291031699128,9340⟩,⟨7917553401039850593165026067385389837475743777589814132647,4607637317313610955910200873112457988326254243927790278239,115271⟩,⟨136212611806994225892106187112465952657829610216561753,22958501755081144311739445481187993191873905579331154,298931⟩,⟨-404839077981956567447253817148105710269048134938,-1269616786184898203571147885813922691718537461882,6776174⟩,⟨-36857509953191340127857978433997884994,-56060357390995090055854934056688833606,18549426⟩,⟨-1187116007419662695933673152,1884043995872025676600668860,2211259892⟩,⟨0,0,5993847220⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell1Block0 : fourCells 1 15075 1 0 = fast29Blocks1 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell1Block1 : fourCells 1 15075 1 1 = fast29Blocks1 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell1Block2 : fourCells 1 15075 1 2 = fast29Blocks1 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell1Block3 : fourCells 1 15075 1 3 = fast29Blocks1 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell1Block4 : fourCells 1 15075 1 4 = fast29Blocks1 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell1Block5 : fourCells 1 15075 1 5 = fast29Blocks1 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell1Block6 : fourCells 1 15075 1 6 = fast29Blocks1 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell1Block7 : fourCells 1 15075 1 7 = fast29Blocks1 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell1Block8 : fourCells 1 15075 1 8 = fast29Blocks1 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell1Block9 : fourCells 1 15075 1 9 = fast29Blocks1 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell1Block10 : fourCells 1 15075 1 10 = fast29Blocks1 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell1Block11 : fourCells 1 15075 1 11 = fast29Blocks1 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell1 : weightedShellBall 1 15075 1 = fast29Shells 1 := by
  apply shell_from_blocks 1 15075 1 fast29Blocks1 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast29Shell1Block0
  · exact fast29Shell1Block1
  · exact fast29Shell1Block2
  · exact fast29Shell1Block3
  · exact fast29Shell1Block4
  · exact fast29Shell1Block5
  · exact fast29Shell1Block6
  · exact fast29Shell1Block7
  · exact fast29Shell1Block8
  · exact fast29Shell1Block9
  · exact fast29Shell1Block10
  · exact fast29Shell1Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast29Blocks2 : Fin 12 → Ball := ![⟨-764495415205495975526788431569229829594213839149714927338011,163852262442462198408802736012554011605574311114735104993726916,119⟩,⟨23152323893865070138401409133075488646992463219483788153680185,54980253202504320399352568001057690136813852790862513911505993,91⟩,⟨3761847553785729086934469430995722330759663671751791364111208,-6945242793997755731542397485857568243362926388970077061659171,266⟩,⟨3907989561513578573533171564599753350241176220850418672574,-73971652809235155552373234635468016996635021773818825480281,500⟩,⟨-355796729400732881071097910864594021591012046833528031208,193160501531951431810853157200200339203565512859912393524,4484⟩,⟨-3994791376590096235270207726753602947730454000667384,4616184387474564165847171644997419187742377691561014,13456⟩,⟨57237107390642523565583831966402071493190003080,13867762333184549517616120726025388636399529222,343163⟩,⟨2963204639179066165265422154564997069,-104413008851292419573733276355191236,850811⟩,⟨-43881466261768288643976006,-88089173300729881466486532,98287544⟩,⟨0,0,252830650⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell2Block0 : fourCells 1 15075 2 0 = fast29Blocks2 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell2Block1 : fourCells 1 15075 2 1 = fast29Blocks2 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell2Block2 : fourCells 1 15075 2 2 = fast29Blocks2 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell2Block3 : fourCells 1 15075 2 3 = fast29Blocks2 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell2Block4 : fourCells 1 15075 2 4 = fast29Blocks2 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell2Block5 : fourCells 1 15075 2 5 = fast29Blocks2 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell2Block6 : fourCells 1 15075 2 6 = fast29Blocks2 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell2Block7 : fourCells 1 15075 2 7 = fast29Blocks2 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell2Block8 : fourCells 1 15075 2 8 = fast29Blocks2 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell2Block9 : fourCells 1 15075 2 9 = fast29Blocks2 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell2Block10 : fourCells 1 15075 2 10 = fast29Blocks2 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell2Block11 : fourCells 1 15075 2 11 = fast29Blocks2 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell2 : weightedShellBall 1 15075 2 = fast29Shells 2 := by
  apply shell_from_blocks 1 15075 2 fast29Blocks2 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast29Shell2Block0
  · exact fast29Shell2Block1
  · exact fast29Shell2Block2
  · exact fast29Shell2Block3
  · exact fast29Shell2Block4
  · exact fast29Shell2Block5
  · exact fast29Shell2Block6
  · exact fast29Shell2Block7
  · exact fast29Shell2Block8
  · exact fast29Shell2Block9
  · exact fast29Shell2Block10
  · exact fast29Shell2Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell3 : weightedShellBall 1 15075 3 = fast29Shells 3 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast29Blocks4 : Fin 12 → Ball := ![⟨175868122106924096241194298363476612575056056019847174856580,301532353228602998824747880626824820203022934409961668476835,74⟩,⟨2703428032172012020177724040259903234283976889810258893227,1846192218160318162652861064398718232418723764825201221243,85⟩,⟨876498724636577093720669369895557148198133732714585852,-17870462054929470300954465181544969229928643820699546952,330⟩,⟨-82573788818903027658505865589163872179310426408227,-256845649077756890459279886181760016329838176942047,674⟩,⟨-1837994138695892611770275391861804848000372397,1842823601051248604684260837245402899293849565,12921⟩,⟨-64102058192972923109615238854800188,114288201280653351509127549645456603,37943⟩,⟨4333904624186764937429123,365846986074271337067030,4966954⟩,⟨0,0,11578662⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell4Block0 : fourCells 1 15075 4 0 = fast29Blocks4 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell4Block1 : fourCells 1 15075 4 1 = fast29Blocks4 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell4Block2 : fourCells 1 15075 4 2 = fast29Blocks4 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell4Block3 : fourCells 1 15075 4 3 = fast29Blocks4 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell4Block4 : fourCells 1 15075 4 4 = fast29Blocks4 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell4Block5 : fourCells 1 15075 4 5 = fast29Blocks4 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell4Block6 : fourCells 1 15075 4 6 = fast29Blocks4 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell4Block7 : fourCells 1 15075 4 7 = fast29Blocks4 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell4Block8 : fourCells 1 15075 4 8 = fast29Blocks4 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell4Block9 : fourCells 1 15075 4 9 = fast29Blocks4 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell4Block10 : fourCells 1 15075 4 10 = fast29Blocks4 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell4Block11 : fourCells 1 15075 4 11 = fast29Blocks4 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell4 : weightedShellBall 1 15075 4 = fast29Shells 4 := by
  apply shell_from_blocks 1 15075 4 fast29Blocks4 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast29Shell4Block0
  · exact fast29Shell4Block1
  · exact fast29Shell4Block2
  · exact fast29Shell4Block3
  · exact fast29Shell4Block4
  · exact fast29Shell4Block5
  · exact fast29Shell4Block6
  · exact fast29Shell4Block7
  · exact fast29Shell4Block8
  · exact fast29Shell4Block9
  · exact fast29Shell4Block10
  · exact fast29Shell4Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast29Blocks5 : Fin 12 → Ball := ![⟨8620506239813402314870790054897823823113689162204639835027,10558828170536999090491860279966876265966591016789120497486,75⟩,⟨22266472975442134463175526026809022603507091926351619334,11065381983488051958078237161056349720541018466996809119,86⟩,⟨-1722585108179352367631748144180557252094539619736867,-27504601910440931817487734210877155216276981856815809,390⟩,⟨-6698024536265582089299870156506876227398477720,-16252846381871439105429660839214110110528336124,819⟩,⟨-4814012622019997194900153771458264372854,5456055859954504918427924457688350814433,24010⟩,⟨-308576513614190527695734836,607370570062292239700175291,69695⟩,⟨42131940372182,2253199740839,20979974⟩,⟨0,0,8605936⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell5Block0 : fourCells 1 15075 5 0 = fast29Blocks5 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell5Block1 : fourCells 1 15075 5 1 = fast29Blocks5 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell5Block2 : fourCells 1 15075 5 2 = fast29Blocks5 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell5Block3 : fourCells 1 15075 5 3 = fast29Blocks5 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell5Block4 : fourCells 1 15075 5 4 = fast29Blocks5 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell5Block5 : fourCells 1 15075 5 5 = fast29Blocks5 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell5Block6 : fourCells 1 15075 5 6 = fast29Blocks5 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell5Block7 : fourCells 1 15075 5 7 = fast29Blocks5 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell5Block8 : fourCells 1 15075 5 8 = fast29Blocks5 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell5Block9 : fourCells 1 15075 5 9 = fast29Blocks5 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell5Block10 : fourCells 1 15075 5 10 = fast29Blocks5 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell5Block11 : fourCells 1 15075 5 11 = fast29Blocks5 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell5 : weightedShellBall 1 15075 5 = fast29Shells 5 := by
  apply shell_from_blocks 1 15075 5 fast29Blocks5 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast29Shell5Block0
  · exact fast29Shell5Block1
  · exact fast29Shell5Block2
  · exact fast29Shell5Block3
  · exact fast29Shell5Block4
  · exact fast29Shell5Block5
  · exact fast29Shell5Block6
  · exact fast29Shell5Block7
  · exact fast29Shell5Block8
  · exact fast29Shell5Block9
  · exact fast29Shell5Block10
  · exact fast29Shell5Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell6 : weightedShellBall 1 15075 6 = fast29Shells 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell7 : weightedShellBall 1 15075 7 = fast29Shells 7 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast29Blocks8 : Fin 12 → Ball := ![⟨654661038105432104867627854934341142029597840380214457,443459750513300475454130516793703890373959295401013412,79⟩,⟨11594645455919866051789252638659964198185652289615,2780016154284939874122528666961308300451546307443,95⟩,⟨-27378733661093643072247943375535699002393975,-111719764937232214640202432066984686771385122,753⟩,⟨-2843530980679242294461036607577690,-5044916333595311810882818079941542,1704⟩,⟨-113334737434231001914261,155247124077708979191307,183882⟩,⟨0,0,514134⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell8Block0 : fourCells 1 15075 8 0 = fast29Blocks8 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell8Block1 : fourCells 1 15075 8 1 = fast29Blocks8 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell8Block2 : fourCells 1 15075 8 2 = fast29Blocks8 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell8Block3 : fourCells 1 15075 8 3 = fast29Blocks8 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell8Block4 : fourCells 1 15075 8 4 = fast29Blocks8 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell8Block5 : fourCells 1 15075 8 5 = fast29Blocks8 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell8Block6 : fourCells 1 15075 8 6 = fast29Blocks8 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell8Block7 : fourCells 1 15075 8 7 = fast29Blocks8 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell8Block8 : fourCells 1 15075 8 8 = fast29Blocks8 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell8Block9 : fourCells 1 15075 8 9 = fast29Blocks8 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell8Block10 : fourCells 1 15075 8 10 = fast29Blocks8 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell8Block11 : fourCells 1 15075 8 11 = fast29Blocks8 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell8 : weightedShellBall 1 15075 8 = fast29Shells 8 := by
  apply shell_from_blocks 1 15075 8 fast29Blocks8 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast29Shell8Block0
  · exact fast29Shell8Block1
  · exact fast29Shell8Block2
  · exact fast29Shell8Block3
  · exact fast29Shell8Block4
  · exact fast29Shell8Block5
  · exact fast29Shell8Block6
  · exact fast29Shell8Block7
  · exact fast29Shell8Block8
  · exact fast29Shell8Block9
  · exact fast29Shell8Block10
  · exact fast29Shell8Block11

private def fast29Blocks9 : Fin 12 → Ball := ![⟨26621128885641925675902357780623424256728006476463403,15748987004473322784695127649154865660339090094297673,81⟩,⟨94018004272160225277149165992919104422539038146,18197291875902922853846317641814408510289854130,100⟩,⟨-51784385001142289090887015177126033791420,-184089364521092630544262341376140175304539,981⟩,⟨-211974237686899708872779091402,-356789632273078901876204029270,2259⟩,⟨-342517981320693896,486449162186666293,375486⟩,⟨0,0,668315⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell9Block0 : fourCells 1 15075 9 0 = fast29Blocks9 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell9Block1 : fourCells 1 15075 9 1 = fast29Blocks9 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell9Block2 : fourCells 1 15075 9 2 = fast29Blocks9 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell9Block3 : fourCells 1 15075 9 3 = fast29Blocks9 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell9Block4 : fourCells 1 15075 9 4 = fast29Blocks9 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell9Block5 : fourCells 1 15075 9 5 = fast29Blocks9 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell9Block6 : fourCells 1 15075 9 6 = fast29Blocks9 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell9Block7 : fourCells 1 15075 9 7 = fast29Blocks9 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell9Block8 : fourCells 1 15075 9 8 = fast29Blocks9 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell9Block9 : fourCells 1 15075 9 9 = fast29Blocks9 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell9Block10 : fourCells 1 15075 9 10 = fast29Blocks9 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell9Block11 : fourCells 1 15075 9 11 = fast29Blocks9 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell9 : weightedShellBall 1 15075 9 = fast29Shells 9 := by
  apply shell_from_blocks 1 15075 9 fast29Blocks9 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast29Shell9Block0
  · exact fast29Shell9Block1
  · exact fast29Shell9Block2
  · exact fast29Shell9Block3
  · exact fast29Shell9Block4
  · exact fast29Shell9Block5
  · exact fast29Shell9Block6
  · exact fast29Shell9Block7
  · exact fast29Shell9Block8
  · exact fast29Shell9Block9
  · exact fast29Shell9Block10
  · exact fast29Shell9Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast29Blocks10 : Fin 12 → Ball := ![⟨1078129260240639611516567248828504383883233343132318,566549180055422577377337470473183066640126987128975,83⟩,⟨767515275329913751897957072376505375922034859,120300266377815784417961087688063768794474838,102⟩,⟨-95475367840321383344254500796521505123,-307065570885247478026499400431925158556,1305⟩,⟨-15848392292377612479385303,-25599020616737071414144874,3036⟩,⟨-1052565379055,1539160462358,775487⟩,⟨0,0,411271⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell10Block0 : fourCells 1 15075 10 0 = fast29Blocks10 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell10Block1 : fourCells 1 15075 10 1 = fast29Blocks10 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell10Block2 : fourCells 1 15075 10 2 = fast29Blocks10 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell10Block3 : fourCells 1 15075 10 3 = fast29Blocks10 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell10Block4 : fourCells 1 15075 10 4 = fast29Blocks10 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell10Block5 : fourCells 1 15075 10 5 = fast29Blocks10 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell10Block6 : fourCells 1 15075 10 6 = fast29Blocks10 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell10Block7 : fourCells 1 15075 10 7 = fast29Blocks10 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell10Block8 : fourCells 1 15075 10 8 = fast29Blocks10 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell10Block9 : fourCells 1 15075 10 9 = fast29Blocks10 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell10Block10 : fourCells 1 15075 10 10 = fast29Blocks10 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell10Block11 : fourCells 1 15075 10 11 = fast29Blocks10 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell10 : weightedShellBall 1 15075 10 = fast29Shells 10 := by
  apply shell_from_blocks 1 15075 10 fast29Blocks10 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast29Shell10Block0
  · exact fast29Shell10Block1
  · exact fast29Shell10Block2
  · exact fast29Shell10Block3
  · exact fast29Shell10Block4
  · exact fast29Shell10Block5
  · exact fast29Shell10Block6
  · exact fast29Shell10Block7
  · exact fast29Shell10Block8
  · exact fast29Shell10Block9
  · exact fast29Shell10Block10
  · exact fast29Shell10Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell11 : weightedShellBall 1 15075 11 = fast29Shells 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell12 : weightedShellBall 1 15075 12 = fast29Shells 12 := by decide +kernel

private def fast29Blocks13 : Fin 12 → Ball := ![⟨71660426003269480358137057822669192852973138548,28259363578834313867671079957031641487801377951,92⟩,⟨433311311416579878267700022753478971349,34923854866004093809328219595246258179,121⟩,⟨-564197696000518452798289265043,-1506875802306133277783632216707,3332⟩,⟨-6771818037053,-10064823962498,7861⟩,⟨0,0,2579407⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell13Block0 : fourCells 1 15075 13 0 = fast29Blocks13 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell13Block1 : fourCells 1 15075 13 1 = fast29Blocks13 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell13Block2 : fourCells 1 15075 13 2 = fast29Blocks13 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell13Block3 : fourCells 1 15075 13 3 = fast29Blocks13 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell13Block4 : fourCells 1 15075 13 4 = fast29Blocks13 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell13Block5 : fourCells 1 15075 13 5 = fast29Blocks13 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell13Block6 : fourCells 1 15075 13 6 = fast29Blocks13 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell13Block7 : fourCells 1 15075 13 7 = fast29Blocks13 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell13Block8 : fourCells 1 15075 13 8 = fast29Blocks13 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell13Block9 : fourCells 1 15075 13 9 = fast29Blocks13 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell13Block10 : fourCells 1 15075 13 10 = fast29Blocks13 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell13Block11 : fourCells 1 15075 13 11 = fast29Blocks13 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell13 : weightedShellBall 1 15075 13 = fast29Shells 13 := by
  apply shell_from_blocks 1 15075 13 fast29Blocks13 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast29Shell13Block0
  · exact fast29Shell13Block1
  · exact fast29Shell13Block2
  · exact fast29Shell13Block3
  · exact fast29Shell13Block4
  · exact fast29Shell13Block5
  · exact fast29Shell13Block6
  · exact fast29Shell13Block7
  · exact fast29Shell13Block8
  · exact fast29Shell13Block9
  · exact fast29Shell13Block10
  · exact fast29Shell13Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell14 : weightedShellBall 1 15075 14 = fast29Shells 14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell15 : weightedShellBall 1 15075 15 = fast29Shells 15 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast29Blocks16 : Fin 12 → Ball := ![⟨4847239537329707237798312070683227745795502,1531624058140024097671454705681703902699052,108⟩,⟨255792531964048171563953214598889,8475805855304733506227048188570,150⟩,⟨-3259598659160002551574,-7844489598256271944802,9243⟩,⟨0,0,21669⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell16Block0 : fourCells 1 15075 16 0 = fast29Blocks16 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell16Block1 : fourCells 1 15075 16 1 = fast29Blocks16 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell16Block2 : fourCells 1 15075 16 2 = fast29Blocks16 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell16Block3 : fourCells 1 15075 16 3 = fast29Blocks16 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell16Block4 : fourCells 1 15075 16 4 = fast29Blocks16 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell16Block5 : fourCells 1 15075 16 5 = fast29Blocks16 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell16Block6 : fourCells 1 15075 16 6 = fast29Blocks16 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell16Block7 : fourCells 1 15075 16 7 = fast29Blocks16 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell16Block8 : fourCells 1 15075 16 8 = fast29Blocks16 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell16Block9 : fourCells 1 15075 16 9 = fast29Blocks16 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell16Block10 : fourCells 1 15075 16 10 = fast29Blocks16 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell16Block11 : fourCells 1 15075 16 11 = fast29Blocks16 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell16 : weightedShellBall 1 15075 16 = fast29Shells 16 := by
  apply shell_from_blocks 1 15075 16 fast29Blocks16 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast29Shell16Block0
  · exact fast29Shell16Block1
  · exact fast29Shell16Block2
  · exact fast29Shell16Block3
  · exact fast29Shell16Block4
  · exact fast29Shell16Block5
  · exact fast29Shell16Block6
  · exact fast29Shell16Block7
  · exact fast29Shell16Block8
  · exact fast29Shell16Block9
  · exact fast29Shell16Block10
  · exact fast29Shell16Block11

private def fast29Blocks17 : Fin 12 → Ball := ![⟨198419662241850303003106305149474710152457,58808755056018663289598530989054190874554,115⟩,⟨2162414966161179640022723430325,45508156806705289192444254679,164⟩,⟨-5849253864480268689,-13724434325030395709,13141⟩,⟨0,0,30666⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell17Block0 : fourCells 1 15075 17 0 = fast29Blocks17 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell17Block1 : fourCells 1 15075 17 1 = fast29Blocks17 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell17Block2 : fourCells 1 15075 17 2 = fast29Blocks17 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell17Block3 : fourCells 1 15075 17 3 = fast29Blocks17 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell17Block4 : fourCells 1 15075 17 4 = fast29Blocks17 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell17Block5 : fourCells 1 15075 17 5 = fast29Blocks17 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell17Block6 : fourCells 1 15075 17 6 = fast29Blocks17 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell17Block7 : fourCells 1 15075 17 7 = fast29Blocks17 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell17Block8 : fourCells 1 15075 17 8 = fast29Blocks17 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell17Block9 : fourCells 1 15075 17 9 = fast29Blocks17 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell17Block10 : fourCells 1 15075 17 10 = fast29Blocks17 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell17Block11 : fourCells 1 15075 17 11 = fast29Blocks17 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell17 : weightedShellBall 1 15075 17 = fast29Shells 17 := by
  apply shell_from_blocks 1 15075 17 fast29Blocks17 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast29Shell17Block0
  · exact fast29Shell17Block1
  · exact fast29Shell17Block2
  · exact fast29Shell17Block3
  · exact fast29Shell17Block4
  · exact fast29Shell17Block5
  · exact fast29Shell17Block6
  · exact fast29Shell17Block7
  · exact fast29Shell17Block8
  · exact fast29Shell17Block9
  · exact fast29Shell17Block10
  · exact fast29Shell17Block11

private def fast29Blocks18 : Fin 12 → Ball := ![⟨8140346163316087501957631162279128708198,2271905520133459119827836532510432929301,123⟩,⟨18339977825042665972906026800,188892689732903370111598170,181⟩,⟨-10502997473983580,-24103905993424392,18755⟩,⟨0,0,31571⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell18Block0 : fourCells 1 15075 18 0 = fast29Blocks18 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell18Block1 : fourCells 1 15075 18 1 = fast29Blocks18 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell18Block2 : fourCells 1 15075 18 2 = fast29Blocks18 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell18Block3 : fourCells 1 15075 18 3 = fast29Blocks18 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell18Block4 : fourCells 1 15075 18 4 = fast29Blocks18 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell18Block5 : fourCells 1 15075 18 5 = fast29Blocks18 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell18Block6 : fourCells 1 15075 18 6 = fast29Blocks18 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell18Block7 : fourCells 1 15075 18 7 = fast29Blocks18 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell18Block8 : fourCells 1 15075 18 8 = fast29Blocks18 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell18Block9 : fourCells 1 15075 18 9 = fast29Blocks18 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell18Block10 : fourCells 1 15075 18 10 = fast29Blocks18 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell18Block11 : fourCells 1 15075 18 11 = fast29Blocks18 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell18 : weightedShellBall 1 15075 18 = fast29Shells 18 := by
  apply shell_from_blocks 1 15075 18 fast29Blocks18 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast29Shell18Block0
  · exact fast29Shell18Block1
  · exact fast29Shell18Block2
  · exact fast29Shell18Block3
  · exact fast29Shell18Block4
  · exact fast29Shell18Block5
  · exact fast29Shell18Block6
  · exact fast29Shell18Block7
  · exact fast29Shell18Block8
  · exact fast29Shell18Block9
  · exact fast29Shell18Block10
  · exact fast29Shell18Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell19 : weightedShellBall 1 15075 19 = fast29Shells 19 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast29Blocks20 : Fin 12 → Ball := ![⟨13787210294298990760719608552831094760,3446063431578515077034687069410900064,146⟩,⟨1330548432002244698032809,-10599259128384754711144,223⟩,⟨-33948385884,-75088911392,38585⟩,⟨0,0,14516⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell20Block0 : fourCells 1 15075 20 0 = fast29Blocks20 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell20Block1 : fourCells 1 15075 20 1 = fast29Blocks20 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell20Block2 : fourCells 1 15075 20 2 = fast29Blocks20 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell20Block3 : fourCells 1 15075 20 3 = fast29Blocks20 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell20Block4 : fourCells 1 15075 20 4 = fast29Blocks20 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell20Block5 : fourCells 1 15075 20 5 = fast29Blocks20 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell20Block6 : fourCells 1 15075 20 6 = fast29Blocks20 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell20Block7 : fourCells 1 15075 20 7 = fast29Blocks20 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell20Block8 : fourCells 1 15075 20 8 = fast29Blocks20 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell20Block9 : fourCells 1 15075 20 9 = fast29Blocks20 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell20Block10 : fourCells 1 15075 20 10 = fast29Blocks20 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell20Block11 : fourCells 1 15075 20 11 = fast29Blocks20 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell20 : weightedShellBall 1 15075 20 = fast29Shells 20 := by
  apply shell_from_blocks 1 15075 20 fast29Blocks20 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast29Shell20Block0
  · exact fast29Shell20Block1
  · exact fast29Shell20Block2
  · exact fast29Shell20Block3
  · exact fast29Shell20Block4
  · exact fast29Shell20Block5
  · exact fast29Shell20Block6
  · exact fast29Shell20Block7
  · exact fast29Shell20Block8
  · exact fast29Shell20Block9
  · exact fast29Shell20Block10
  · exact fast29Shell20Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell21 : weightedShellBall 1 15075 21 = fast29Shells 21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell22 : weightedShellBall 1 15075 22 = fast29Shells 22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell23 : weightedShellBall 1 15075 23 = fast29Shells 23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell24 : weightedShellBall 1 15075 24 = fast29Shells 24 := by decide +kernel

private def fast29Blocks25 : Fin 12 → Ball := ![⟨1679236296495978846073730800249,332900077669588648152130085271,247⟩,⟨62047123204523,-2534240965653,417⟩,⟨0,0,166254⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell25Block0 : fourCells 1 15075 25 0 = fast29Blocks25 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell25Block1 : fourCells 1 15075 25 1 = fast29Blocks25 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell25Block2 : fourCells 1 15075 25 2 = fast29Blocks25 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell25Block3 : fourCells 1 15075 25 3 = fast29Blocks25 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell25Block4 : fourCells 1 15075 25 4 = fast29Blocks25 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell25Block5 : fourCells 1 15075 25 5 = fast29Blocks25 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell25Block6 : fourCells 1 15075 25 6 = fast29Blocks25 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell25Block7 : fourCells 1 15075 25 7 = fast29Blocks25 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell25Block8 : fourCells 1 15075 25 8 = fast29Blocks25 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell25Block9 : fourCells 1 15075 25 9 = fast29Blocks25 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell25Block10 : fourCells 1 15075 25 10 = fast29Blocks25 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell25Block11 : fourCells 1 15075 25 11 = fast29Blocks25 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell25 : weightedShellBall 1 15075 25 = fast29Shells 25 := by
  apply shell_from_blocks 1 15075 25 fast29Blocks25 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast29Shell25Block0
  · exact fast29Shell25Block1
  · exact fast29Shell25Block2
  · exact fast29Shell25Block3
  · exact fast29Shell25Block4
  · exact fast29Shell25Block5
  · exact fast29Shell25Block6
  · exact fast29Shell25Block7
  · exact fast29Shell25Block8
  · exact fast29Shell25Block9
  · exact fast29Shell25Block10
  · exact fast29Shell25Block11

private def fast29Blocks26 : Fin 12 → Ball := ![⟨69855388185003630692194901280,13298613018576714806387155647,279⟩,⟨535550217611,-24583034510,480⟩,⟨0,0,142043⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell26Block0 : fourCells 1 15075 26 0 = fast29Blocks26 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell26Block1 : fourCells 1 15075 26 1 = fast29Blocks26 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell26Block2 : fourCells 1 15075 26 2 = fast29Blocks26 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell26Block3 : fourCells 1 15075 26 3 = fast29Blocks26 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell26Block4 : fourCells 1 15075 26 4 = fast29Blocks26 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell26Block5 : fourCells 1 15075 26 5 = fast29Blocks26 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell26Block6 : fourCells 1 15075 26 6 = fast29Blocks26 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell26Block7 : fourCells 1 15075 26 7 = fast29Blocks26 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell26Block8 : fourCells 1 15075 26 8 = fast29Blocks26 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell26Block9 : fourCells 1 15075 26 9 = fast29Blocks26 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell26Block10 : fourCells 1 15075 26 10 = fast29Blocks26 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell26Block11 : fourCells 1 15075 26 11 = fast29Blocks26 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell26 : weightedShellBall 1 15075 26 = fast29Shells 26 := by
  apply shell_from_blocks 1 15075 26 fast29Blocks26 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast29Shell26Block0
  · exact fast29Shell26Block1
  · exact fast29Shell26Block2
  · exact fast29Shell26Block3
  · exact fast29Shell26Block4
  · exact fast29Shell26Block5
  · exact fast29Shell26Block6
  · exact fast29Shell26Block7
  · exact fast29Shell26Block8
  · exact fast29Shell26Block9
  · exact fast29Shell26Block10
  · exact fast29Shell26Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell27 : weightedShellBall 1 15075 27 = fast29Shells 27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell28 : weightedShellBall 1 15075 28 = fast29Shells 28 := by decide +kernel

private def fast29Blocks29 : Fin 12 → Ball := ![⟨5066470696608189890745373,861878879866062132235024,422⟩,⟨347323,-20494,751⟩,⟨0,0,191867⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell29Block0 : fourCells 1 15075 29 0 = fast29Blocks29 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell29Block1 : fourCells 1 15075 29 1 = fast29Blocks29 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell29Block2 : fourCells 1 15075 29 2 = fast29Blocks29 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell29Block3 : fourCells 1 15075 29 3 = fast29Blocks29 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell29Block4 : fourCells 1 15075 29 4 = fast29Blocks29 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell29Block5 : fourCells 1 15075 29 5 = fast29Blocks29 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell29Block6 : fourCells 1 15075 29 6 = fast29Blocks29 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell29Block7 : fourCells 1 15075 29 7 = fast29Blocks29 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell29Block8 : fourCells 1 15075 29 8 = fast29Blocks29 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell29Block9 : fourCells 1 15075 29 9 = fast29Blocks29 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell29Block10 : fourCells 1 15075 29 10 = fast29Blocks29 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell29Block11 : fourCells 1 15075 29 11 = fast29Blocks29 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell29 : weightedShellBall 1 15075 29 = fast29Shells 29 := by
  apply shell_from_blocks 1 15075 29 fast29Blocks29 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast29Shell29Block0
  · exact fast29Shell29Block1
  · exact fast29Shell29Block2
  · exact fast29Shell29Block3
  · exact fast29Shell29Block4
  · exact fast29Shell29Block5
  · exact fast29Shell29Block6
  · exact fast29Shell29Block7
  · exact fast29Shell29Block8
  · exact fast29Shell29Block9
  · exact fast29Shell29Block10
  · exact fast29Shell29Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell30 : weightedShellBall 1 15075 30 = fast29Shells 30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell31 : weightedShellBall 1 15075 31 = fast29Shells 31 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast29Blocks32 : Fin 12 → Ball := ![⟨371058607770244029832,57052288772626606830,662⟩,⟨0,0,1210⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell32Block0 : fourCells 1 15075 32 0 = fast29Blocks32 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell32Block1 : fourCells 1 15075 32 1 = fast29Blocks32 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell32Block2 : fourCells 1 15075 32 2 = fast29Blocks32 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell32Block3 : fourCells 1 15075 32 3 = fast29Blocks32 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell32Block4 : fourCells 1 15075 32 4 = fast29Blocks32 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell32Block5 : fourCells 1 15075 32 5 = fast29Blocks32 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell32Block6 : fourCells 1 15075 32 6 = fast29Blocks32 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell32Block7 : fourCells 1 15075 32 7 = fast29Blocks32 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell32Block8 : fourCells 1 15075 32 8 = fast29Blocks32 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell32Block9 : fourCells 1 15075 32 9 = fast29Blocks32 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell32Block10 : fourCells 1 15075 32 10 = fast29Blocks32 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell32Block11 : fourCells 1 15075 32 11 = fast29Blocks32 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell32 : weightedShellBall 1 15075 32 = fast29Shells 32 := by
  apply shell_from_blocks 1 15075 32 fast29Blocks32 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast29Shell32Block0
  · exact fast29Shell32Block1
  · exact fast29Shell32Block2
  · exact fast29Shell32Block3
  · exact fast29Shell32Block4
  · exact fast29Shell32Block5
  · exact fast29Shell32Block6
  · exact fast29Shell32Block7
  · exact fast29Shell32Block8
  · exact fast29Shell32Block9
  · exact fast29Shell32Block10
  · exact fast29Shell32Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell33 : weightedShellBall 1 15075 33 = fast29Shells 33 := by decide +kernel

private def fast29Blocks34 : Fin 12 → Ball := ![⟨652551991081875810,94289371003934034,913⟩,⟨0,0,1688⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell34Block0 : fourCells 1 15075 34 0 = fast29Blocks34 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell34Block1 : fourCells 1 15075 34 1 = fast29Blocks34 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell34Block2 : fourCells 1 15075 34 2 = fast29Blocks34 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell34Block3 : fourCells 1 15075 34 3 = fast29Blocks34 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell34Block4 : fourCells 1 15075 34 4 = fast29Blocks34 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell34Block5 : fourCells 1 15075 34 5 = fast29Blocks34 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell34Block6 : fourCells 1 15075 34 6 = fast29Blocks34 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell34Block7 : fourCells 1 15075 34 7 = fast29Blocks34 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell34Block8 : fourCells 1 15075 34 8 = fast29Blocks34 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell34Block9 : fourCells 1 15075 34 9 = fast29Blocks34 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell34Block10 : fourCells 1 15075 34 10 = fast29Blocks34 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell34Block11 : fourCells 1 15075 34 11 = fast29Blocks34 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell34 : weightedShellBall 1 15075 34 = fast29Shells 34 := by
  apply shell_from_blocks 1 15075 34 fast29Blocks34 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast29Shell34Block0
  · exact fast29Shell34Block1
  · exact fast29Shell34Block2
  · exact fast29Shell34Block3
  · exact fast29Shell34Block4
  · exact fast29Shell34Block5
  · exact fast29Shell34Block6
  · exact fast29Shell34Block7
  · exact fast29Shell34Block8
  · exact fast29Shell34Block9
  · exact fast29Shell34Block10
  · exact fast29Shell34Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell35 : weightedShellBall 1 15075 35 = fast29Shells 35 := by decide +kernel

private def fast29Blocks36 : Fin 12 → Ball := ![⟨1151345510887410,156910102725680,1277⟩,⟨0,0,1573⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell36Block0 : fourCells 1 15075 36 0 = fast29Blocks36 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell36Block1 : fourCells 1 15075 36 1 = fast29Blocks36 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell36Block2 : fourCells 1 15075 36 2 = fast29Blocks36 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell36Block3 : fourCells 1 15075 36 3 = fast29Blocks36 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell36Block4 : fourCells 1 15075 36 4 = fast29Blocks36 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell36Block5 : fourCells 1 15075 36 5 = fast29Blocks36 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell36Block6 : fourCells 1 15075 36 6 = fast29Blocks36 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell36Block7 : fourCells 1 15075 36 7 = fast29Blocks36 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell36Block8 : fourCells 1 15075 36 8 = fast29Blocks36 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell36Block9 : fourCells 1 15075 36 9 = fast29Blocks36 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell36Block10 : fourCells 1 15075 36 10 = fast29Blocks36 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell36Block11 : fourCells 1 15075 36 11 = fast29Blocks36 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell36 : weightedShellBall 1 15075 36 = fast29Shells 36 := by
  apply shell_from_blocks 1 15075 36 fast29Blocks36 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast29Shell36Block0
  · exact fast29Shell36Block1
  · exact fast29Shell36Block2
  · exact fast29Shell36Block3
  · exact fast29Shell36Block4
  · exact fast29Shell36Block5
  · exact fast29Shell36Block6
  · exact fast29Shell36Block7
  · exact fast29Shell36Block8
  · exact fast29Shell36Block9
  · exact fast29Shell36Block10
  · exact fast29Shell36Block11

private def fast29Blocks37 : Fin 12 → Ball := ![⟨48415908532518,6416067339013,1512⟩,⟨0,0,1084⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell37Block0 : fourCells 1 15075 37 0 = fast29Blocks37 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell37Block1 : fourCells 1 15075 37 1 = fast29Blocks37 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell37Block2 : fourCells 1 15075 37 2 = fast29Blocks37 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell37Block3 : fourCells 1 15075 37 3 = fast29Blocks37 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell37Block4 : fourCells 1 15075 37 4 = fast29Blocks37 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell37Block5 : fourCells 1 15075 37 5 = fast29Blocks37 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell37Block6 : fourCells 1 15075 37 6 = fast29Blocks37 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell37Block7 : fourCells 1 15075 37 7 = fast29Blocks37 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell37Block8 : fourCells 1 15075 37 8 = fast29Blocks37 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell37Block9 : fourCells 1 15075 37 9 = fast29Blocks37 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell37Block10 : fourCells 1 15075 37 10 = fast29Blocks37 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell37Block11 : fourCells 1 15075 37 11 = fast29Blocks37 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell37 : weightedShellBall 1 15075 37 = fast29Shells 37 := by
  apply shell_from_blocks 1 15075 37 fast29Blocks37 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast29Shell37Block0
  · exact fast29Shell37Block1
  · exact fast29Shell37Block2
  · exact fast29Shell37Block3
  · exact fast29Shell37Block4
  · exact fast29Shell37Block5
  · exact fast29Shell37Block6
  · exact fast29Shell37Block7
  · exact fast29Shell37Block8
  · exact fast29Shell37Block9
  · exact fast29Shell37Block10
  · exact fast29Shell37Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell38 : weightedShellBall 1 15075 38 = fast29Shells 38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell39 : weightedShellBall 1 15075 39 = fast29Shells 39 := by decide +kernel

private def fast29Blocks40 : Fin 12 → Ball := ![⟨3614919567,442392135,2552⟩,⟨0,0,933⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell40Block0 : fourCells 1 15075 40 0 = fast29Blocks40 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell40Block1 : fourCells 1 15075 40 1 = fast29Blocks40 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell40Block2 : fourCells 1 15075 40 2 = fast29Blocks40 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell40Block3 : fourCells 1 15075 40 3 = fast29Blocks40 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell40Block4 : fourCells 1 15075 40 4 = fast29Blocks40 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell40Block5 : fourCells 1 15075 40 5 = fast29Blocks40 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell40Block6 : fourCells 1 15075 40 6 = fast29Blocks40 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell40Block7 : fourCells 1 15075 40 7 = fast29Blocks40 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell40Block8 : fourCells 1 15075 40 8 = fast29Blocks40 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell40Block9 : fourCells 1 15075 40 9 = fast29Blocks40 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell40Block10 : fourCells 1 15075 40 10 = fast29Blocks40 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell40Block11 : fourCells 1 15075 40 11 = fast29Blocks40 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell40 : weightedShellBall 1 15075 40 = fast29Shells 40 := by
  apply shell_from_blocks 1 15075 40 fast29Blocks40 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast29Shell40Block0
  · exact fast29Shell40Block1
  · exact fast29Shell40Block2
  · exact fast29Shell40Block3
  · exact fast29Shell40Block4
  · exact fast29Shell40Block5
  · exact fast29Shell40Block6
  · exact fast29Shell40Block7
  · exact fast29Shell40Block8
  · exact fast29Shell40Block9
  · exact fast29Shell40Block10
  · exact fast29Shell40Block11

private def fast29Blocks41 : Fin 12 → Ball := ![⟨152409158,18187837,3037⟩,⟨0,0,1692⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell41Block0 : fourCells 1 15075 41 0 = fast29Blocks41 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell41Block1 : fourCells 1 15075 41 1 = fast29Blocks41 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell41Block2 : fourCells 1 15075 41 2 = fast29Blocks41 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell41Block3 : fourCells 1 15075 41 3 = fast29Blocks41 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell41Block4 : fourCells 1 15075 41 4 = fast29Blocks41 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell41Block5 : fourCells 1 15075 41 5 = fast29Blocks41 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell41Block6 : fourCells 1 15075 41 6 = fast29Blocks41 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell41Block7 : fourCells 1 15075 41 7 = fast29Blocks41 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell41Block8 : fourCells 1 15075 41 8 = fast29Blocks41 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell41Block9 : fourCells 1 15075 41 9 = fast29Blocks41 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell41Block10 : fourCells 1 15075 41 10 = fast29Blocks41 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell41Block11 : fourCells 1 15075 41 11 = fast29Blocks41 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell41 : weightedShellBall 1 15075 41 = fast29Shells 41 := by
  apply shell_from_blocks 1 15075 41 fast29Blocks41 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast29Shell41Block0
  · exact fast29Shell41Block1
  · exact fast29Shell41Block2
  · exact fast29Shell41Block3
  · exact fast29Shell41Block4
  · exact fast29Shell41Block5
  · exact fast29Shell41Block6
  · exact fast29Shell41Block7
  · exact fast29Shell41Block8
  · exact fast29Shell41Block9
  · exact fast29Shell41Block10
  · exact fast29Shell41Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell42 : weightedShellBall 1 15075 42 = fast29Shells 42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell43 : weightedShellBall 1 15075 43 = fast29Shells 43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell44 : weightedShellBall 1 15075 44 = fast29Shells 44 := by decide +kernel

private def fast29Blocks45 : Fin 12 → Ball := ![⟨397,48,6265⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell45Block0 : fourCells 1 15075 45 0 = fast29Blocks45 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell45Block1 : fourCells 1 15075 45 1 = fast29Blocks45 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell45Block2 : fourCells 1 15075 45 2 = fast29Blocks45 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell45Block3 : fourCells 1 15075 45 3 = fast29Blocks45 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell45Block4 : fourCells 1 15075 45 4 = fast29Blocks45 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell45Block5 : fourCells 1 15075 45 5 = fast29Blocks45 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell45Block6 : fourCells 1 15075 45 6 = fast29Blocks45 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell45Block7 : fourCells 1 15075 45 7 = fast29Blocks45 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell45Block8 : fourCells 1 15075 45 8 = fast29Blocks45 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell45Block9 : fourCells 1 15075 45 9 = fast29Blocks45 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell45Block10 : fourCells 1 15075 45 10 = fast29Blocks45 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell45Block11 : fourCells 1 15075 45 11 = fast29Blocks45 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell45 : weightedShellBall 1 15075 45 = fast29Shells 45 := by
  apply shell_from_blocks 1 15075 45 fast29Blocks45 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast29Shell45Block0
  · exact fast29Shell45Block1
  · exact fast29Shell45Block2
  · exact fast29Shell45Block3
  · exact fast29Shell45Block4
  · exact fast29Shell45Block5
  · exact fast29Shell45Block6
  · exact fast29Shell45Block7
  · exact fast29Shell45Block8
  · exact fast29Shell45Block9
  · exact fast29Shell45Block10
  · exact fast29Shell45Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell46 : weightedShellBall 1 15075 46 = fast29Shells 46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell47 : weightedShellBall 1 15075 47 = fast29Shells 47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell48 : weightedShellBall 1 15075 48 = fast29Shells 48 := by decide +kernel

private def fast29Blocks49 : Fin 12 → Ball := ![⟨0,0,9789⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell49Block0 : fourCells 1 15075 49 0 = fast29Blocks49 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell49Block1 : fourCells 1 15075 49 1 = fast29Blocks49 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell49Block2 : fourCells 1 15075 49 2 = fast29Blocks49 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell49Block3 : fourCells 1 15075 49 3 = fast29Blocks49 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell49Block4 : fourCells 1 15075 49 4 = fast29Blocks49 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell49Block5 : fourCells 1 15075 49 5 = fast29Blocks49 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell49Block6 : fourCells 1 15075 49 6 = fast29Blocks49 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell49Block7 : fourCells 1 15075 49 7 = fast29Blocks49 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell49Block8 : fourCells 1 15075 49 8 = fast29Blocks49 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell49Block9 : fourCells 1 15075 49 9 = fast29Blocks49 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell49Block10 : fourCells 1 15075 49 10 = fast29Blocks49 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell49Block11 : fourCells 1 15075 49 11 = fast29Blocks49 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell49 : weightedShellBall 1 15075 49 = fast29Shells 49 := by
  apply shell_from_blocks 1 15075 49 fast29Blocks49 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast29Shell49Block0
  · exact fast29Shell49Block1
  · exact fast29Shell49Block2
  · exact fast29Shell49Block3
  · exact fast29Shell49Block4
  · exact fast29Shell49Block5
  · exact fast29Shell49Block6
  · exact fast29Shell49Block7
  · exact fast29Shell49Block8
  · exact fast29Shell49Block9
  · exact fast29Shell49Block10
  · exact fast29Shell49Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast29Blocks50 : Fin 12 → Ball := ![⟨0,0,10611⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell50Block0 : fourCells 1 15075 50 0 = fast29Blocks50 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell50Block1 : fourCells 1 15075 50 1 = fast29Blocks50 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell50Block2 : fourCells 1 15075 50 2 = fast29Blocks50 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell50Block3 : fourCells 1 15075 50 3 = fast29Blocks50 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell50Block4 : fourCells 1 15075 50 4 = fast29Blocks50 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell50Block5 : fourCells 1 15075 50 5 = fast29Blocks50 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell50Block6 : fourCells 1 15075 50 6 = fast29Blocks50 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell50Block7 : fourCells 1 15075 50 7 = fast29Blocks50 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell50Block8 : fourCells 1 15075 50 8 = fast29Blocks50 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell50Block9 : fourCells 1 15075 50 9 = fast29Blocks50 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell50Block10 : fourCells 1 15075 50 10 = fast29Blocks50 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell50Block11 : fourCells 1 15075 50 11 = fast29Blocks50 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell50 : weightedShellBall 1 15075 50 = fast29Shells 50 := by
  apply shell_from_blocks 1 15075 50 fast29Blocks50 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast29Shell50Block0
  · exact fast29Shell50Block1
  · exact fast29Shell50Block2
  · exact fast29Shell50Block3
  · exact fast29Shell50Block4
  · exact fast29Shell50Block5
  · exact fast29Shell50Block6
  · exact fast29Shell50Block7
  · exact fast29Shell50Block8
  · exact fast29Shell50Block9
  · exact fast29Shell50Block10
  · exact fast29Shell50Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell51 : weightedShellBall 1 15075 51 = fast29Shells 51 := by decide +kernel

private def fast29Blocks52 : Fin 12 → Ball := ![⟨0,0,9667⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell52Block0 : fourCells 1 15075 52 0 = fast29Blocks52 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell52Block1 : fourCells 1 15075 52 1 = fast29Blocks52 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell52Block2 : fourCells 1 15075 52 2 = fast29Blocks52 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell52Block3 : fourCells 1 15075 52 3 = fast29Blocks52 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell52Block4 : fourCells 1 15075 52 4 = fast29Blocks52 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell52Block5 : fourCells 1 15075 52 5 = fast29Blocks52 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell52Block6 : fourCells 1 15075 52 6 = fast29Blocks52 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell52Block7 : fourCells 1 15075 52 7 = fast29Blocks52 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell52Block8 : fourCells 1 15075 52 8 = fast29Blocks52 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell52Block9 : fourCells 1 15075 52 9 = fast29Blocks52 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell52Block10 : fourCells 1 15075 52 10 = fast29Blocks52 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell52Block11 : fourCells 1 15075 52 11 = fast29Blocks52 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell52 : weightedShellBall 1 15075 52 = fast29Shells 52 := by
  apply shell_from_blocks 1 15075 52 fast29Blocks52 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast29Shell52Block0
  · exact fast29Shell52Block1
  · exact fast29Shell52Block2
  · exact fast29Shell52Block3
  · exact fast29Shell52Block4
  · exact fast29Shell52Block5
  · exact fast29Shell52Block6
  · exact fast29Shell52Block7
  · exact fast29Shell52Block8
  · exact fast29Shell52Block9
  · exact fast29Shell52Block10
  · exact fast29Shell52Block11

private def fast29Blocks53 : Fin 12 → Ball := ![⟨0,0,11617⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell53Block0 : fourCells 1 15075 53 0 = fast29Blocks53 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell53Block1 : fourCells 1 15075 53 1 = fast29Blocks53 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell53Block2 : fourCells 1 15075 53 2 = fast29Blocks53 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell53Block3 : fourCells 1 15075 53 3 = fast29Blocks53 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell53Block4 : fourCells 1 15075 53 4 = fast29Blocks53 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell53Block5 : fourCells 1 15075 53 5 = fast29Blocks53 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell53Block6 : fourCells 1 15075 53 6 = fast29Blocks53 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell53Block7 : fourCells 1 15075 53 7 = fast29Blocks53 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell53Block8 : fourCells 1 15075 53 8 = fast29Blocks53 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell53Block9 : fourCells 1 15075 53 9 = fast29Blocks53 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell53Block10 : fourCells 1 15075 53 10 = fast29Blocks53 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell53Block11 : fourCells 1 15075 53 11 = fast29Blocks53 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell53 : weightedShellBall 1 15075 53 = fast29Shells 53 := by
  apply shell_from_blocks 1 15075 53 fast29Blocks53 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast29Shell53Block0
  · exact fast29Shell53Block1
  · exact fast29Shell53Block2
  · exact fast29Shell53Block3
  · exact fast29Shell53Block4
  · exact fast29Shell53Block5
  · exact fast29Shell53Block6
  · exact fast29Shell53Block7
  · exact fast29Shell53Block8
  · exact fast29Shell53Block9
  · exact fast29Shell53Block10
  · exact fast29Shell53Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell54 : weightedShellBall 1 15075 54 = fast29Shells 54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell55 : weightedShellBall 1 15075 55 = fast29Shells 55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell56 : weightedShellBall 1 15075 56 = fast29Shells 56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell57 : weightedShellBall 1 15075 57 = fast29Shells 57 := by decide +kernel

private def fast29Blocks58 : Fin 12 → Ball := ![⟨0,0,14366⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell58Block0 : fourCells 1 15075 58 0 = fast29Blocks58 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell58Block1 : fourCells 1 15075 58 1 = fast29Blocks58 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell58Block2 : fourCells 1 15075 58 2 = fast29Blocks58 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell58Block3 : fourCells 1 15075 58 3 = fast29Blocks58 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell58Block4 : fourCells 1 15075 58 4 = fast29Blocks58 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell58Block5 : fourCells 1 15075 58 5 = fast29Blocks58 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell58Block6 : fourCells 1 15075 58 6 = fast29Blocks58 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell58Block7 : fourCells 1 15075 58 7 = fast29Blocks58 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell58Block8 : fourCells 1 15075 58 8 = fast29Blocks58 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell58Block9 : fourCells 1 15075 58 9 = fast29Blocks58 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell58Block10 : fourCells 1 15075 58 10 = fast29Blocks58 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell58Block11 : fourCells 1 15075 58 11 = fast29Blocks58 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell58 : weightedShellBall 1 15075 58 = fast29Shells 58 := by
  apply shell_from_blocks 1 15075 58 fast29Blocks58 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast29Shell58Block0
  · exact fast29Shell58Block1
  · exact fast29Shell58Block2
  · exact fast29Shell58Block3
  · exact fast29Shell58Block4
  · exact fast29Shell58Block5
  · exact fast29Shell58Block6
  · exact fast29Shell58Block7
  · exact fast29Shell58Block8
  · exact fast29Shell58Block9
  · exact fast29Shell58Block10
  · exact fast29Shell58Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell59 : weightedShellBall 1 15075 59 = fast29Shells 59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shell60 : weightedShellBall 1 15075 60 = fast29Shells 60 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast29Shells_correct : ∀ n : Fin 61, weightedShellBall 1 15075 n.val = fast29Shells n := by
  intro n
  fin_cases n
  · exact fast29Shell0
  · exact fast29Shell1
  · exact fast29Shell2
  · exact fast29Shell3
  · exact fast29Shell4
  · exact fast29Shell5
  · exact fast29Shell6
  · exact fast29Shell7
  · exact fast29Shell8
  · exact fast29Shell9
  · exact fast29Shell10
  · exact fast29Shell11
  · exact fast29Shell12
  · exact fast29Shell13
  · exact fast29Shell14
  · exact fast29Shell15
  · exact fast29Shell16
  · exact fast29Shell17
  · exact fast29Shell18
  · exact fast29Shell19
  · exact fast29Shell20
  · exact fast29Shell21
  · exact fast29Shell22
  · exact fast29Shell23
  · exact fast29Shell24
  · exact fast29Shell25
  · exact fast29Shell26
  · exact fast29Shell27
  · exact fast29Shell28
  · exact fast29Shell29
  · exact fast29Shell30
  · exact fast29Shell31
  · exact fast29Shell32
  · exact fast29Shell33
  · exact fast29Shell34
  · exact fast29Shell35
  · exact fast29Shell36
  · exact fast29Shell37
  · exact fast29Shell38
  · exact fast29Shell39
  · exact fast29Shell40
  · exact fast29Shell41
  · exact fast29Shell42
  · exact fast29Shell43
  · exact fast29Shell44
  · exact fast29Shell45
  · exact fast29Shell46
  · exact fast29Shell47
  · exact fast29Shell48
  · exact fast29Shell49
  · exact fast29Shell50
  · exact fast29Shell51
  · exact fast29Shell52
  · exact fast29Shell53
  · exact fast29Shell54
  · exact fast29Shell55
  · exact fast29Shell56
  · exact fast29Shell57
  · exact fast29Shell58
  · exact fast29Shell59
  · exact fast29Shell60

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private def endpointCert29 : endpointGuard 1 4 true := by
  have h := endpointSum_eq_table 1 15075 fast29Shells fast29Shells_correct
  unfold endpointGuard
  rw [show endpointMilli 1 4 true = 15075 by decide, h]
  decide +kernel

end A263979EndpointRuntime
namespace A263979EndpointRuntime

def fast30Shells : Fin 61 → Ball := ![⟨0,0,0⟩,⟨-1581281692480583485063277163222475754296947749785231295153667088,18142357867222028963787291306010454466135591134876802987566789692,34897786716⟩,⟨1451157852904490794289837474922117985144091785755208009164124352,12645903073599938688564825146781450852050222085493143216722646080,24129441152⟩,⟨0,0,0⟩,⟨163461320417891435646828018092509019498792131487375693017779200,300147980369566344210742076435840866611319576189983161110223872,16517356544⟩,⟨-33348339218578933957751822587158584075662351404734191643800168,-43970767084444698830661695032292686177510809101869174433701704,107242404648⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨10255076970469387193684285918047669990898227189780233175040,7454109236814574047030338992205267691248293238962252824576,11365416960⟩,⟨673355017950256266693864827523676552985642729351840834064,427142371833920182396351280741997165952129193462334475668,29279958408⟩,⟨-70526837022582070553967433694429054790157684345374360064,-39718883421110211874202719844788094803329463736646051072,75782431360⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-134426016994594426275488931643212733456199009242656,-56763126592297332284976623198541822010177328499776,5133924584⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1254408853270741776112014196373465517381552963584,424260019857154091993839752409360511862609018880,8677490688⟩,⟨-49712538065039937843439086470192851594725840632,-15769762388969708975686312865460327746032179640,11868473992⟩,⟨3383244236324610873872830197524332488556628352,1010545476808495918829502510854638194968986176,22069314432⟩,⟨0,0,0⟩,⟨-14756517460630023536899270219058195009130496,-3946991870501900090454013358284630073397248,61446479872⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨4812126778214339598552299178091505688,1020753801091034204084316210397059876,458986712184⟩,⟨-2126375829265948089257191502292864,-433133671349191304056065355045248,4317479552⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-28416648277752060548758671969144,-5172192129449813183410009408688,1173072566472⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1551199726179761978695745536,255181856105725684273381376,8040480768⟩,⟨0,0,0⟩,⟨-2638306814519042782639360,-407868123567472992172928,10782011008⟩,⟨0,0,0⟩,⟨7715100289727449046016,1124941550730286196736,19933682688⟩,⟨178874665299099677296,25361284465586817840,10425881720⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-62293193593520128,-8156186235305984,62012030976⟩,⟨2176845713708264,277929431661376,70628180280⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-11921966856,-1355397624,175178227608⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,231145460896⟩,⟨0,0,501783522240⟩,⟨0,0,0⟩,⟨0,0,4971077632⟩,⟨0,0,472219395592⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1378104461440⟩,⟨0,0,0⟩,⟨0,0,0⟩]

end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell0 : weightedShellBall 1 16128 0 = fast30Shells 0 := by decide +kernel

private def fast30Blocks1 : Fin 12 → Ball := ![⟨1036191533088584182545636724211047508176353052825157082198606261,-1219109210176036737806810796895018466313571702577795619966744032,2073⟩,⟨-5921068800432235486860109489126016007006471973542968826146642653,5443298933721819243194776993418537903822234708123172982227808164,2100⟩,⟨3331851484515363988909599551425196359747363919892392179689502490,168226550361337866471331383015886763052263197827314078879465526,1866⟩,⟨1180143172726666467725293241177915441409776128479512566209475433,312579945700978087802326778388198010335782810799875162892667837,725⟩,⟨-22202950135230331133189418615334402073902487962108671750733072,-167807369348686606765453629239186864157605475918247296143343547,3027⟩,⟨-226577373413495210708588608793450787362650754462890703415879,-1602806245177957554208255991617798382015278613795977561231780,9195⟩,⟨-8285380714135803115184042024155688647156738798903851139738,3422746664241026226736132190721736905677153172697732686910,96122⟩,⟨-129167708634668273393922254947194410767550512861740902,44607949296765293566993627468871868392560304274587463,302855⟩,⟨647195442122420871183108879954603024819542548154,1155281868261564629848795250790075781166703718014,7225700⟩,⟨23745440837525598852670069595982648090,62541999871222540528151316506210503564,19779804⟩,⟨1961369833849425737902475044,-1046759339694153258358420696,2561540652⟩,⟨0,0,6135482560⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell1Block0 : fourCells 1 16128 1 0 = fast30Blocks1 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell1Block1 : fourCells 1 16128 1 1 = fast30Blocks1 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell1Block2 : fourCells 1 16128 1 2 = fast30Blocks1 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell1Block3 : fourCells 1 16128 1 3 = fast30Blocks1 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell1Block4 : fourCells 1 16128 1 4 = fast30Blocks1 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell1Block5 : fourCells 1 16128 1 5 = fast30Blocks1 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell1Block6 : fourCells 1 16128 1 6 = fast30Blocks1 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell1Block7 : fourCells 1 16128 1 7 = fast30Blocks1 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell1Block8 : fourCells 1 16128 1 8 = fast30Blocks1 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell1Block9 : fourCells 1 16128 1 9 = fast30Blocks1 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell1Block10 : fourCells 1 16128 1 10 = fast30Blocks1 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell1Block11 : fourCells 1 16128 1 11 = fast30Blocks1 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell1 : weightedShellBall 1 16128 1 = fast30Shells 1 := by
  apply shell_from_blocks 1 16128 1 fast30Blocks1 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast30Shell1Block0
  · exact fast30Shell1Block1
  · exact fast30Shell1Block2
  · exact fast30Shell1Block3
  · exact fast30Shell1Block4
  · exact fast30Shell1Block5
  · exact fast30Shell1Block6
  · exact fast30Shell1Block7
  · exact fast30Shell1Block8
  · exact fast30Shell1Block9
  · exact fast30Shell1Block10
  · exact fast30Shell1Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast30Blocks2 : Fin 12 → Ball := ![⟨19559391933047313540503296684788091186107079469242436003177716,146132823938885850786956634982406836115339263741266143362409133,119⟩,⟨-4065195728918324921164496038928095031779213158869825760235447,53800537880581263497231547163200571705359176325874100573513519,92⟩,⟨7112542576462812284125177798621897033720968920086501937448631,-2318023011292757579836697741169693257333825363219107978073366,261⟩,⟨67818215972486584764829761295147177833836928009732541844520,-22770862337967705500489401842921232641180064849274378628287,529⟩,⟨-215541951608506417069099721930649011491806248625532369466,-332415584500723391048899936021849402809395644809547024652,4203⟩,⟨-2979965340733052008645895203378328442348691013702225,-5252883705274821481465141401525614353998855861076404,13333⟩,⟨-44980299974025656762131764206449628292464755087,37438640266761115250342606260534466785711097650,288523⟩,⟨-2526094358925153342908236277943917211,1536151289064099096264808086157798726,868300⟩,⟨61301131600418167375698012,76784352397127294721275026,105311068⟩,⟨0,0,270536090⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell2Block0 : fourCells 1 16128 2 0 = fast30Blocks2 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell2Block1 : fourCells 1 16128 2 1 = fast30Blocks2 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell2Block2 : fourCells 1 16128 2 2 = fast30Blocks2 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell2Block3 : fourCells 1 16128 2 3 = fast30Blocks2 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell2Block4 : fourCells 1 16128 2 4 = fast30Blocks2 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell2Block5 : fourCells 1 16128 2 5 = fast30Blocks2 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell2Block6 : fourCells 1 16128 2 6 = fast30Blocks2 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell2Block7 : fourCells 1 16128 2 7 = fast30Blocks2 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell2Block8 : fourCells 1 16128 2 8 = fast30Blocks2 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell2Block9 : fourCells 1 16128 2 9 = fast30Blocks2 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell2Block10 : fourCells 1 16128 2 10 = fast30Blocks2 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell2Block11 : fourCells 1 16128 2 11 = fast30Blocks2 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell2 : weightedShellBall 1 16128 2 = fast30Shells 2 := by
  apply shell_from_blocks 1 16128 2 fast30Blocks2 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast30Shell2Block0
  · exact fast30Shell2Block1
  · exact fast30Shell2Block2
  · exact fast30Shell2Block3
  · exact fast30Shell2Block4
  · exact fast30Shell2Block5
  · exact fast30Shell2Block6
  · exact fast30Shell2Block7
  · exact fast30Shell2Block8
  · exact fast30Shell2Block9
  · exact fast30Shell2Block10
  · exact fast30Shell2Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell3 : weightedShellBall 1 16128 3 = fast30Shells 3 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast30Blocks4 : Fin 12 → Ball := ![⟨158081136577212880961992158970041196779769557526994585133980,290362091980671818931455879254860195482626582373837102677464,73⟩,⟨1536352964440271066570591677448912758051783021023897914996,2763216751069831761694385326384105307005528931812164417482,85⟩,⟨12705974728201093216128188080053539967575955521633928037,-12046480238327352814169855996318769410983706309240492382,325⟩,⟨204217741529022285615175079836272003468806030964848,-171847037748384847030928722994285823265591464983654,719⟩,⟨-1989526945590911870568523754256900613715620519,-1652573648341298708989448059670162050213702613,12203⟩,⟨-87120408832193924009054194610308104,-97376234426560641769410927629243580,37875⟩,⟨-2842093463111897496800563,3282882908862259712098986,4200381⟩,⟨0,0,11878570⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell4Block0 : fourCells 1 16128 4 0 = fast30Blocks4 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell4Block1 : fourCells 1 16128 4 1 = fast30Blocks4 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell4Block2 : fourCells 1 16128 4 2 = fast30Blocks4 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell4Block3 : fourCells 1 16128 4 3 = fast30Blocks4 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell4Block4 : fourCells 1 16128 4 4 = fast30Blocks4 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell4Block5 : fourCells 1 16128 4 5 = fast30Blocks4 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell4Block6 : fourCells 1 16128 4 6 = fast30Blocks4 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell4Block7 : fourCells 1 16128 4 7 = fast30Blocks4 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell4Block8 : fourCells 1 16128 4 8 = fast30Blocks4 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell4Block9 : fourCells 1 16128 4 9 = fast30Blocks4 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell4Block10 : fourCells 1 16128 4 10 = fast30Blocks4 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell4Block11 : fourCells 1 16128 4 11 = fast30Blocks4 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell4 : weightedShellBall 1 16128 4 = fast30Shells 4 := by
  apply shell_from_blocks 1 16128 4 fast30Blocks4 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast30Shell4Block0
  · exact fast30Shell4Block1
  · exact fast30Shell4Block2
  · exact fast30Shell4Block3
  · exact fast30Shell4Block4
  · exact fast30Shell4Block5
  · exact fast30Shell4Block6
  · exact fast30Shell4Block7
  · exact fast30Shell4Block8
  · exact fast30Shell4Block9
  · exact fast30Shell4Block10
  · exact fast30Shell4Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast30Blocks5 : Fin 12 → Ball := ![⟨7895275638223667951197482388553594950824929192865334479000,10410176100877797938014923078445341111778720849636696821232,75⟩,⟨14654577761367492439231390795420722266648514089645274714,19343562320857592822423362986746850627142478502250675622,86⟩,⟨17416492860311892570909301699696733183649726015954966,-20829115012365145418970715328179357618146387225540909,383⟩,⟨12363727978046327963203418437941249352381058995,-12319909377898492165881894442099743959695874976,879⟩,⟨-5862211807135601124248343296072782285599,-4259547234647951639034224501166164074489,22735⟩,⟨-475141324048229181443458217,-486454147156002143794865978,69708⟩,⟨-26525310501136,32754454309617,17764197⟩,⟨0,0,7578940⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell5Block0 : fourCells 1 16128 5 0 = fast30Blocks5 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell5Block1 : fourCells 1 16128 5 1 = fast30Blocks5 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell5Block2 : fourCells 1 16128 5 2 = fast30Blocks5 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell5Block3 : fourCells 1 16128 5 3 = fast30Blocks5 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell5Block4 : fourCells 1 16128 5 4 = fast30Blocks5 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell5Block5 : fourCells 1 16128 5 5 = fast30Blocks5 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell5Block6 : fourCells 1 16128 5 6 = fast30Blocks5 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell5Block7 : fourCells 1 16128 5 7 = fast30Blocks5 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell5Block8 : fourCells 1 16128 5 8 = fast30Blocks5 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell5Block9 : fourCells 1 16128 5 9 = fast30Blocks5 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell5Block10 : fourCells 1 16128 5 10 = fast30Blocks5 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell5Block11 : fourCells 1 16128 5 11 = fast30Blocks5 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell5 : weightedShellBall 1 16128 5 = fast30Shells 5 := by
  apply shell_from_blocks 1 16128 5 fast30Blocks5 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast30Shell5Block0
  · exact fast30Shell5Block1
  · exact fast30Shell5Block2
  · exact fast30Shell5Block3
  · exact fast30Shell5Block4
  · exact fast30Shell5Block5
  · exact fast30Shell5Block6
  · exact fast30Shell5Block7
  · exact fast30Shell5Block8
  · exact fast30Shell5Block9
  · exact fast30Shell5Block10
  · exact fast30Shell5Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell6 : weightedShellBall 1 16128 6 = fast30Shells 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell7 : weightedShellBall 1 16128 7 = fast30Shells 7 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast30Blocks8 : Fin 12 → Ball := ![⟨625911111183009037350223129804877850326447259204325931,454955234202561621046271871682032572214017203426438093,79⟩,⟨9114009602962293057522466415961010372447673104589,7487870760351766989492751089933841509960841354081,95⟩,⟨55763683561460111993049863782580408341177042,-99776193570998928896316607375582145702034701,740⟩,⟨3528639913536125742688427704339492,-4570846656992832236427325610568899,1845⟩,⟨-165568019179168546712119,-97020835101357569308885,174936⟩,⟨0,0,515995⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell8Block0 : fourCells 1 16128 8 0 = fast30Blocks8 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell8Block1 : fourCells 1 16128 8 1 = fast30Blocks8 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell8Block2 : fourCells 1 16128 8 2 = fast30Blocks8 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell8Block3 : fourCells 1 16128 8 3 = fast30Blocks8 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell8Block4 : fourCells 1 16128 8 4 = fast30Blocks8 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell8Block5 : fourCells 1 16128 8 5 = fast30Blocks8 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell8Block6 : fourCells 1 16128 8 6 = fast30Blocks8 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell8Block7 : fourCells 1 16128 8 7 = fast30Blocks8 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell8Block8 : fourCells 1 16128 8 8 = fast30Blocks8 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell8Block9 : fourCells 1 16128 8 9 = fast30Blocks8 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell8Block10 : fourCells 1 16128 8 10 = fast30Blocks8 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell8Block11 : fourCells 1 16128 8 11 = fast30Blocks8 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell8 : weightedShellBall 1 16128 8 = fast30Shells 8 := by
  apply shell_from_blocks 1 16128 8 fast30Blocks8 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast30Shell8Block0
  · exact fast30Shell8Block1
  · exact fast30Shell8Block2
  · exact fast30Shell8Block3
  · exact fast30Shell8Block4
  · exact fast30Shell8Block5
  · exact fast30Shell8Block6
  · exact fast30Shell8Block7
  · exact fast30Shell8Block8
  · exact fast30Shell8Block9
  · exact fast30Shell8Block10
  · exact fast30Shell8Block11

private def fast30Blocks9 : Fin 12 → Ball := ![⟨25657408228400278069220505470459974230704520395404101,16275753744032100890244993621300438131677630658062074,80⟩,⟨76070791082134847588277246945264221918183146733,56796981605100701240061709165571836622126383864,101⟩,⟨86808775274171079725533053823026707517381,-169315562796559807096694469256564229443029,967⟩,⟨244985236217112162242076224017,-333808011782363776922391783826,2450⟩,⟨-518035517400707076,-290991008753436486,357642⟩,⟨0,0,754442⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell9Block0 : fourCells 1 16128 9 0 = fast30Blocks9 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell9Block1 : fourCells 1 16128 9 1 = fast30Blocks9 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell9Block2 : fourCells 1 16128 9 2 = fast30Blocks9 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell9Block3 : fourCells 1 16128 9 3 = fast30Blocks9 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell9Block4 : fourCells 1 16128 9 4 = fast30Blocks9 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell9Block5 : fourCells 1 16128 9 5 = fast30Blocks9 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell9Block6 : fourCells 1 16128 9 6 = fast30Blocks9 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell9Block7 : fourCells 1 16128 9 7 = fast30Blocks9 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell9Block8 : fourCells 1 16128 9 8 = fast30Blocks9 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell9Block9 : fourCells 1 16128 9 9 = fast30Blocks9 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell9Block10 : fourCells 1 16128 9 10 = fast30Blocks9 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell9Block11 : fourCells 1 16128 9 11 = fast30Blocks9 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell9 : weightedShellBall 1 16128 9 = fast30Shells 9 := by
  apply shell_from_blocks 1 16128 9 fast30Blocks9 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast30Shell9Block0
  · exact fast30Shell9Block1
  · exact fast30Shell9Block2
  · exact fast30Shell9Block3
  · exact fast30Shell9Block4
  · exact fast30Shell9Block5
  · exact fast30Shell9Block6
  · exact fast30Shell9Block7
  · exact fast30Shell9Block8
  · exact fast30Shell9Block9
  · exact fast30Shell9Block10
  · exact fast30Shell9Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast30Blocks10 : Fin 12 → Ball := ![⟨1045522921398249578310197022859587582332782148759388,588811282666842560648318494580564662440458243574709,83⟩,⟨635032205449101967730502824649117753840104672,437878842208759651681046903429094380723288092,104⟩,⟨137811682466302837925094439612157633988,-289076301312183720077666542589081669682,1284⟩,⟨17305785995834652030062469,-24568857235900258152985904,3303⟩,⟨-1637161478473,-888439147353,739344⟩,⟨0,0,379317⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell10Block0 : fourCells 1 16128 10 0 = fast30Blocks10 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell10Block1 : fourCells 1 16128 10 1 = fast30Blocks10 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell10Block2 : fourCells 1 16128 10 2 = fast30Blocks10 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell10Block3 : fourCells 1 16128 10 3 = fast30Blocks10 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell10Block4 : fourCells 1 16128 10 4 = fast30Blocks10 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell10Block5 : fourCells 1 16128 10 5 = fast30Blocks10 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell10Block6 : fourCells 1 16128 10 6 = fast30Blocks10 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell10Block7 : fourCells 1 16128 10 7 = fast30Blocks10 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell10Block8 : fourCells 1 16128 10 8 = fast30Blocks10 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell10Block9 : fourCells 1 16128 10 9 = fast30Blocks10 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell10Block10 : fourCells 1 16128 10 10 = fast30Blocks10 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell10Block11 : fourCells 1 16128 10 11 = fast30Blocks10 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell10 : weightedShellBall 1 16128 10 = fast30Shells 10 := by
  apply shell_from_blocks 1 16128 10 fast30Blocks10 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast30Shell10Block0
  · exact fast30Shell10Block1
  · exact fast30Shell10Block2
  · exact fast30Shell10Block3
  · exact fast30Shell10Block4
  · exact fast30Shell10Block5
  · exact fast30Shell10Block6
  · exact fast30Shell10Block7
  · exact fast30Shell10Block8
  · exact fast30Shell10Block9
  · exact fast30Shell10Block10
  · exact fast30Shell10Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell11 : weightedShellBall 1 16128 11 = fast30Shells 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell12 : weightedShellBall 1 16128 12 = fast30Shells 12 := by decide +kernel

private def fast30Blocks13 : Fin 12 → Ball := ![⟨70306493869312017003273565703151512933366973549,29687827498992571471405701793899708277204897611,92⟩,⟨374722724170627703642552268545552219864,216644110081870118116849762658567210816,122⟩,⟨601982063103675256643947426433,-1487911477233687838364878033464,3288⟩,⟨6571798133942,-10180633965915,8579⟩,⟨0,0,2673026⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell13Block0 : fourCells 1 16128 13 0 = fast30Blocks13 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell13Block1 : fourCells 1 16128 13 1 = fast30Blocks13 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell13Block2 : fourCells 1 16128 13 2 = fast30Blocks13 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell13Block3 : fourCells 1 16128 13 3 = fast30Blocks13 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell13Block4 : fourCells 1 16128 13 4 = fast30Blocks13 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell13Block5 : fourCells 1 16128 13 5 = fast30Blocks13 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell13Block6 : fourCells 1 16128 13 6 = fast30Blocks13 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell13Block7 : fourCells 1 16128 13 7 = fast30Blocks13 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell13Block8 : fourCells 1 16128 13 8 = fast30Blocks13 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell13Block9 : fourCells 1 16128 13 9 = fast30Blocks13 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell13Block10 : fourCells 1 16128 13 10 = fast30Blocks13 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell13Block11 : fourCells 1 16128 13 11 = fast30Blocks13 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell13 : weightedShellBall 1 16128 13 = fast30Shells 13 := by
  apply shell_from_blocks 1 16128 13 fast30Blocks13 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast30Shell13Block0
  · exact fast30Shell13Block1
  · exact fast30Shell13Block2
  · exact fast30Shell13Block3
  · exact fast30Shell13Block4
  · exact fast30Shell13Block5
  · exact fast30Shell13Block6
  · exact fast30Shell13Block7
  · exact fast30Shell13Block8
  · exact fast30Shell13Block9
  · exact fast30Shell13Block10
  · exact fast30Shell13Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell14 : weightedShellBall 1 16128 14 = fast30Shells 14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell15 : weightedShellBall 1 16128 15 = fast30Shells 15 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast30Blocks16 : Fin 12 → Ball := ![⟨4785190022320621100746721398260039215076377,1618423537546627732119623505401389666206681,108⟩,⟨227069390400354531939717491625513,116466185711533402185130419326146,153⟩,⟨2880568417283993758746,-7976699726105535275682,9134⟩,⟨0,0,23707⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell16Block0 : fourCells 1 16128 16 0 = fast30Blocks16 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell16Block1 : fourCells 1 16128 16 1 = fast30Blocks16 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell16Block2 : fourCells 1 16128 16 2 = fast30Blocks16 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell16Block3 : fourCells 1 16128 16 3 = fast30Blocks16 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell16Block4 : fourCells 1 16128 16 4 = fast30Blocks16 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell16Block5 : fourCells 1 16128 16 5 = fast30Blocks16 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell16Block6 : fourCells 1 16128 16 6 = fast30Blocks16 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell16Block7 : fourCells 1 16128 16 7 = fast30Blocks16 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell16Block8 : fourCells 1 16128 16 8 = fast30Blocks16 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell16Block9 : fourCells 1 16128 16 9 = fast30Blocks16 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell16Block10 : fourCells 1 16128 16 10 = fast30Blocks16 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell16Block11 : fourCells 1 16128 16 11 = fast30Blocks16 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell16 : weightedShellBall 1 16128 16 = fast30Shells 16 := by
  apply shell_from_blocks 1 16128 16 fast30Blocks16 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast30Shell16Block0
  · exact fast30Shell16Block1
  · exact fast30Shell16Block2
  · exact fast30Shell16Block3
  · exact fast30Shell16Block4
  · exact fast30Shell16Block5
  · exact fast30Shell16Block6
  · exact fast30Shell16Block7
  · exact fast30Shell16Block8
  · exact fast30Shell16Block9
  · exact fast30Shell16Block10
  · exact fast30Shell16Block11

private def fast30Blocks17 : Fin 12 → Ball := ![⟨196157304778205925061292247539714342435990,62224827128091411172086802605425996669089,116⟩,⟨1932091619465661891762301318629,959809572293844260979002024929,167⟩,⟨4924268264713274982,-14059910297136442873,12980⟩,⟨0,0,33568⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell17Block0 : fourCells 1 16128 17 0 = fast30Blocks17 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell17Block1 : fourCells 1 16128 17 1 = fast30Blocks17 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell17Block2 : fourCells 1 16128 17 2 = fast30Blocks17 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell17Block3 : fourCells 1 16128 17 3 = fast30Blocks17 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell17Block4 : fourCells 1 16128 17 4 = fast30Blocks17 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell17Block5 : fourCells 1 16128 17 5 = fast30Blocks17 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell17Block6 : fourCells 1 16128 17 6 = fast30Blocks17 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell17Block7 : fourCells 1 16128 17 7 = fast30Blocks17 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell17Block8 : fourCells 1 16128 17 8 = fast30Blocks17 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell17Block9 : fourCells 1 16128 17 9 = fast30Blocks17 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell17Block10 : fourCells 1 16128 17 10 = fast30Blocks17 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell17Block11 : fourCells 1 16128 17 11 = fast30Blocks17 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell17 : weightedShellBall 1 16128 17 = fast30Shells 17 := by
  apply shell_from_blocks 1 16128 17 fast30Blocks17 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast30Shell17Block0
  · exact fast30Shell17Block1
  · exact fast30Shell17Block2
  · exact fast30Shell17Block3
  · exact fast30Shell17Block4
  · exact fast30Shell17Block5
  · exact fast30Shell17Block6
  · exact fast30Shell17Block7
  · exact fast30Shell17Block8
  · exact fast30Shell17Block9
  · exact fast30Shell17Block10
  · exact fast30Shell17Block11

private def fast30Blocks18 : Fin 12 → Ball := ![⟨8057185062103934989422386872517904711429,2406610741515099497212964832840709627915,123⟩,⟨16480329014271607458262876347,7953197759011971774619128819,183⟩,⟨8466574311780262,-24856420888610965,18534⟩,⟨0,0,33718⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell18Block0 : fourCells 1 16128 18 0 = fast30Blocks18 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell18Block1 : fourCells 1 16128 18 1 = fast30Blocks18 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell18Block2 : fourCells 1 16128 18 2 = fast30Blocks18 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell18Block3 : fourCells 1 16128 18 3 = fast30Blocks18 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell18Block4 : fourCells 1 16128 18 4 = fast30Blocks18 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell18Block5 : fourCells 1 16128 18 5 = fast30Blocks18 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell18Block6 : fourCells 1 16128 18 6 = fast30Blocks18 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell18Block7 : fourCells 1 16128 18 7 = fast30Blocks18 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell18Block8 : fourCells 1 16128 18 8 = fast30Blocks18 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell18Block9 : fourCells 1 16128 18 9 = fast30Blocks18 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell18Block10 : fourCells 1 16128 18 10 = fast30Blocks18 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell18Block11 : fourCells 1 16128 18 11 = fast30Blocks18 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell18 : weightedShellBall 1 16128 18 = fast30Shells 18 := by
  apply shell_from_blocks 1 16128 18 fast30Blocks18 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast30Shell18Block0
  · exact fast30Shell18Block1
  · exact fast30Shell18Block2
  · exact fast30Shell18Block3
  · exact fast30Shell18Block4
  · exact fast30Shell18Block5
  · exact fast30Shell18Block6
  · exact fast30Shell18Block7
  · exact fast30Shell18Block8
  · exact fast30Shell18Block9
  · exact fast30Shell18Block10
  · exact fast30Shell18Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell19 : weightedShellBall 1 16128 19 = fast30Shells 19 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast30Blocks20 : Fin 12 → Ball := ![⟨13672354442737414653852556373979994551,3657005928402683166362634490161071692,145⟩,⟨1207130068879628415959924,553842255958965940536160,226⟩,⟨25401975851,-78302903814,38155⟩,⟨0,0,18406⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell20Block0 : fourCells 1 16128 20 0 = fast30Blocks20 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell20Block1 : fourCells 1 16128 20 1 = fast30Blocks20 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell20Block2 : fourCells 1 16128 20 2 = fast30Blocks20 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell20Block3 : fourCells 1 16128 20 3 = fast30Blocks20 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell20Block4 : fourCells 1 16128 20 4 = fast30Blocks20 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell20Block5 : fourCells 1 16128 20 5 = fast30Blocks20 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell20Block6 : fourCells 1 16128 20 6 = fast30Blocks20 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell20Block7 : fourCells 1 16128 20 7 = fast30Blocks20 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell20Block8 : fourCells 1 16128 20 8 = fast30Blocks20 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell20Block9 : fourCells 1 16128 20 9 = fast30Blocks20 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell20Block10 : fourCells 1 16128 20 10 = fast30Blocks20 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell20Block11 : fourCells 1 16128 20 11 = fast30Blocks20 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell20 : weightedShellBall 1 16128 20 = fast30Shells 20 := by
  apply shell_from_blocks 1 16128 20 fast30Blocks20 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast30Shell20Block0
  · exact fast30Shell20Block1
  · exact fast30Shell20Block2
  · exact fast30Shell20Block3
  · exact fast30Shell20Block4
  · exact fast30Shell20Block5
  · exact fast30Shell20Block6
  · exact fast30Shell20Block7
  · exact fast30Shell20Block8
  · exact fast30Shell20Block9
  · exact fast30Shell20Block10
  · exact fast30Shell20Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell21 : weightedShellBall 1 16128 21 = fast30Shells 21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell22 : weightedShellBall 1 16128 22 = fast30Shells 22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell23 : weightedShellBall 1 16128 23 = fast30Shells 23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell24 : weightedShellBall 1 16128 24 = fast30Shells 24 := by decide +kernel

private def fast30Blocks25 : Fin 12 → Ball := ![⟨1670202313444961631346456794580,354285212883068834436451367479,249⟩,⟨57246174231662,23873702518380,426⟩,⟨0,0,158631⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell25Block0 : fourCells 1 16128 25 0 = fast30Blocks25 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell25Block1 : fourCells 1 16128 25 1 = fast30Blocks25 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell25Block2 : fourCells 1 16128 25 2 = fast30Blocks25 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell25Block3 : fourCells 1 16128 25 3 = fast30Blocks25 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell25Block4 : fourCells 1 16128 25 4 = fast30Blocks25 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell25Block5 : fourCells 1 16128 25 5 = fast30Blocks25 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell25Block6 : fourCells 1 16128 25 6 = fast30Blocks25 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell25Block7 : fourCells 1 16128 25 7 = fast30Blocks25 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell25Block8 : fourCells 1 16128 25 8 = fast30Blocks25 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell25Block9 : fourCells 1 16128 25 9 = fast30Blocks25 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell25Block10 : fourCells 1 16128 25 10 = fast30Blocks25 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell25Block11 : fourCells 1 16128 25 11 = fast30Blocks25 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell25 : weightedShellBall 1 16128 25 = fast30Shells 25 := by
  apply shell_from_blocks 1 16128 25 fast30Blocks25 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast30Shell25Block0
  · exact fast30Shell25Block1
  · exact fast30Shell25Block2
  · exact fast30Shell25Block3
  · exact fast30Shell25Block4
  · exact fast30Shell25Block5
  · exact fast30Shell25Block6
  · exact fast30Shell25Block7
  · exact fast30Shell25Block8
  · exact fast30Shell25Block9
  · exact fast30Shell25Block10
  · exact fast30Shell25Block11

private def fast30Blocks26 : Fin 12 → Ball := ![⟨69507578101005101794681490779,14158396683747100478290237580,281⟩,⟨495367917638,203458760689,491⟩,⟨0,0,140359⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell26Block0 : fourCells 1 16128 26 0 = fast30Blocks26 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell26Block1 : fourCells 1 16128 26 1 = fast30Blocks26 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell26Block2 : fourCells 1 16128 26 2 = fast30Blocks26 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell26Block3 : fourCells 1 16128 26 3 = fast30Blocks26 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell26Block4 : fourCells 1 16128 26 4 = fast30Blocks26 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell26Block5 : fourCells 1 16128 26 5 = fast30Blocks26 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell26Block6 : fourCells 1 16128 26 6 = fast30Blocks26 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell26Block7 : fourCells 1 16128 26 7 = fast30Blocks26 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell26Block8 : fourCells 1 16128 26 8 = fast30Blocks26 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell26Block9 : fourCells 1 16128 26 9 = fast30Blocks26 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell26Block10 : fourCells 1 16128 26 10 = fast30Blocks26 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell26Block11 : fourCells 1 16128 26 11 = fast30Blocks26 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell26 : weightedShellBall 1 16128 26 = fast30Shells 26 := by
  apply shell_from_blocks 1 16128 26 fast30Blocks26 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast30Shell26Block0
  · exact fast30Shell26Block1
  · exact fast30Shell26Block2
  · exact fast30Shell26Block3
  · exact fast30Shell26Block4
  · exact fast30Shell26Block5
  · exact fast30Shell26Block6
  · exact fast30Shell26Block7
  · exact fast30Shell26Block8
  · exact fast30Shell26Block9
  · exact fast30Shell26Block10
  · exact fast30Shell26Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell27 : weightedShellBall 1 16128 27 = fast30Shells 27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell28 : weightedShellBall 1 16128 28 = fast30Shells 28 := by decide +kernel

private def fast30Blocks29 : Fin 12 → Ball := ![⟨5046150245580823316840732,918463653035685423800820,424⟩,⟨323365,127574,771⟩,⟨0,0,207116⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell29Block0 : fourCells 1 16128 29 0 = fast30Blocks29 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell29Block1 : fourCells 1 16128 29 1 = fast30Blocks29 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell29Block2 : fourCells 1 16128 29 2 = fast30Blocks29 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell29Block3 : fourCells 1 16128 29 3 = fast30Blocks29 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell29Block4 : fourCells 1 16128 29 4 = fast30Blocks29 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell29Block5 : fourCells 1 16128 29 5 = fast30Blocks29 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell29Block6 : fourCells 1 16128 29 6 = fast30Blocks29 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell29Block7 : fourCells 1 16128 29 7 = fast30Blocks29 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell29Block8 : fourCells 1 16128 29 8 = fast30Blocks29 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell29Block9 : fourCells 1 16128 29 9 = fast30Blocks29 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell29Block10 : fourCells 1 16128 29 10 = fast30Blocks29 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell29Block11 : fourCells 1 16128 29 11 = fast30Blocks29 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell29 : weightedShellBall 1 16128 29 = fast30Shells 29 := by
  apply shell_from_blocks 1 16128 29 fast30Blocks29 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast30Shell29Block0
  · exact fast30Shell29Block1
  · exact fast30Shell29Block2
  · exact fast30Shell29Block3
  · exact fast30Shell29Block4
  · exact fast30Shell29Block5
  · exact fast30Shell29Block6
  · exact fast30Shell29Block7
  · exact fast30Shell29Block8
  · exact fast30Shell29Block9
  · exact fast30Shell29Block10
  · exact fast30Shell29Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell30 : weightedShellBall 1 16128 30 = fast30Shells 30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell31 : weightedShellBall 1 16128 31 = fast30Shells 31 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast30Blocks32 : Fin 12 → Ball := ![⟨369834834618511671709,60840095545226498669,672⟩,⟨0,0,1245⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell32Block0 : fourCells 1 16128 32 0 = fast30Blocks32 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell32Block1 : fourCells 1 16128 32 1 = fast30Blocks32 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell32Block2 : fourCells 1 16128 32 2 = fast30Blocks32 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell32Block3 : fourCells 1 16128 32 3 = fast30Blocks32 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell32Block4 : fourCells 1 16128 32 4 = fast30Blocks32 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell32Block5 : fourCells 1 16128 32 5 = fast30Blocks32 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell32Block6 : fourCells 1 16128 32 6 = fast30Blocks32 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell32Block7 : fourCells 1 16128 32 7 = fast30Blocks32 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell32Block8 : fourCells 1 16128 32 8 = fast30Blocks32 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell32Block9 : fourCells 1 16128 32 9 = fast30Blocks32 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell32Block10 : fourCells 1 16128 32 10 = fast30Blocks32 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell32Block11 : fourCells 1 16128 32 11 = fast30Blocks32 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell32 : weightedShellBall 1 16128 32 = fast30Shells 32 := by
  apply shell_from_blocks 1 16128 32 fast30Blocks32 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast30Shell32Block0
  · exact fast30Shell32Block1
  · exact fast30Shell32Block2
  · exact fast30Shell32Block3
  · exact fast30Shell32Block4
  · exact fast30Shell32Block5
  · exact fast30Shell32Block6
  · exact fast30Shell32Block7
  · exact fast30Shell32Block8
  · exact fast30Shell32Block9
  · exact fast30Shell32Block10
  · exact fast30Shell32Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell33 : weightedShellBall 1 16128 33 = fast30Shells 33 := by decide +kernel

private def fast30Blocks34 : Fin 12 → Ball := ![⟨650644653822091030,100586183761194569,925⟩,⟨0,0,1734⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell34Block0 : fourCells 1 16128 34 0 = fast30Blocks34 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell34Block1 : fourCells 1 16128 34 1 = fast30Blocks34 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell34Block2 : fourCells 1 16128 34 2 = fast30Blocks34 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell34Block3 : fourCells 1 16128 34 3 = fast30Blocks34 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell34Block4 : fourCells 1 16128 34 4 = fast30Blocks34 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell34Block5 : fourCells 1 16128 34 5 = fast30Blocks34 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell34Block6 : fourCells 1 16128 34 6 = fast30Blocks34 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell34Block7 : fourCells 1 16128 34 7 = fast30Blocks34 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell34Block8 : fourCells 1 16128 34 8 = fast30Blocks34 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell34Block9 : fourCells 1 16128 34 9 = fast30Blocks34 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell34Block10 : fourCells 1 16128 34 10 = fast30Blocks34 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell34Block11 : fourCells 1 16128 34 11 = fast30Blocks34 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell34 : weightedShellBall 1 16128 34 = fast30Shells 34 := by
  apply shell_from_blocks 1 16128 34 fast30Blocks34 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast30Shell34Block0
  · exact fast30Shell34Block1
  · exact fast30Shell34Block2
  · exact fast30Shell34Block3
  · exact fast30Shell34Block4
  · exact fast30Shell34Block5
  · exact fast30Shell34Block6
  · exact fast30Shell34Block7
  · exact fast30Shell34Block8
  · exact fast30Shell34Block9
  · exact fast30Shell34Block10
  · exact fast30Shell34Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell35 : weightedShellBall 1 16128 35 = fast30Shells 35 := by decide +kernel

private def fast30Blocks36 : Fin 12 → Ball := ![⟨1148342878629319,167440288543674,1293⟩,⟨0,0,1674⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell36Block0 : fourCells 1 16128 36 0 = fast30Blocks36 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell36Block1 : fourCells 1 16128 36 1 = fast30Blocks36 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell36Block2 : fourCells 1 16128 36 2 = fast30Blocks36 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell36Block3 : fourCells 1 16128 36 3 = fast30Blocks36 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell36Block4 : fourCells 1 16128 36 4 = fast30Blocks36 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell36Block5 : fourCells 1 16128 36 5 = fast30Blocks36 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell36Block6 : fourCells 1 16128 36 6 = fast30Blocks36 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell36Block7 : fourCells 1 16128 36 7 = fast30Blocks36 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell36Block8 : fourCells 1 16128 36 8 = fast30Blocks36 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell36Block9 : fourCells 1 16128 36 9 = fast30Blocks36 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell36Block10 : fourCells 1 16128 36 10 = fast30Blocks36 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell36Block11 : fourCells 1 16128 36 11 = fast30Blocks36 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell36 : weightedShellBall 1 16128 36 = fast30Shells 36 := by
  apply shell_from_blocks 1 16128 36 fast30Blocks36 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast30Shell36Block0
  · exact fast30Shell36Block1
  · exact fast30Shell36Block2
  · exact fast30Shell36Block3
  · exact fast30Shell36Block4
  · exact fast30Shell36Block5
  · exact fast30Shell36Block6
  · exact fast30Shell36Block7
  · exact fast30Shell36Block8
  · exact fast30Shell36Block9
  · exact fast30Shell36Block10
  · exact fast30Shell36Block11

private def fast30Blocks37 : Fin 12 → Ball := ![⟨48296364407342,6847575839430,1532⟩,⟨0,0,1283⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell37Block0 : fourCells 1 16128 37 0 = fast30Blocks37 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell37Block1 : fourCells 1 16128 37 1 = fast30Blocks37 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell37Block2 : fourCells 1 16128 37 2 = fast30Blocks37 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell37Block3 : fourCells 1 16128 37 3 = fast30Blocks37 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell37Block4 : fourCells 1 16128 37 4 = fast30Blocks37 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell37Block5 : fourCells 1 16128 37 5 = fast30Blocks37 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell37Block6 : fourCells 1 16128 37 6 = fast30Blocks37 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell37Block7 : fourCells 1 16128 37 7 = fast30Blocks37 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell37Block8 : fourCells 1 16128 37 8 = fast30Blocks37 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell37Block9 : fourCells 1 16128 37 9 = fast30Blocks37 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell37Block10 : fourCells 1 16128 37 10 = fast30Blocks37 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell37Block11 : fourCells 1 16128 37 11 = fast30Blocks37 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell37 : weightedShellBall 1 16128 37 = fast30Shells 37 := by
  apply shell_from_blocks 1 16128 37 fast30Blocks37 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast30Shell37Block0
  · exact fast30Shell37Block1
  · exact fast30Shell37Block2
  · exact fast30Shell37Block3
  · exact fast30Shell37Block4
  · exact fast30Shell37Block5
  · exact fast30Shell37Block6
  · exact fast30Shell37Block7
  · exact fast30Shell37Block8
  · exact fast30Shell37Block9
  · exact fast30Shell37Block10
  · exact fast30Shell37Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell38 : weightedShellBall 1 16128 38 = fast30Shells 38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell39 : weightedShellBall 1 16128 39 = fast30Shells 39 := by decide +kernel

private def fast30Blocks40 : Fin 12 → Ball := ![⟨3607281598,472309394,2578⟩,⟨0,0,1013⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell40Block0 : fourCells 1 16128 40 0 = fast30Blocks40 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell40Block1 : fourCells 1 16128 40 1 = fast30Blocks40 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell40Block2 : fourCells 1 16128 40 2 = fast30Blocks40 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell40Block3 : fourCells 1 16128 40 3 = fast30Blocks40 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell40Block4 : fourCells 1 16128 40 4 = fast30Blocks40 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell40Block5 : fourCells 1 16128 40 5 = fast30Blocks40 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell40Block6 : fourCells 1 16128 40 6 = fast30Blocks40 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell40Block7 : fourCells 1 16128 40 7 = fast30Blocks40 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell40Block8 : fourCells 1 16128 40 8 = fast30Blocks40 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell40Block9 : fourCells 1 16128 40 9 = fast30Blocks40 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell40Block10 : fourCells 1 16128 40 10 = fast30Blocks40 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell40Block11 : fourCells 1 16128 40 11 = fast30Blocks40 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell40 : weightedShellBall 1 16128 40 = fast30Shells 40 := by
  apply shell_from_blocks 1 16128 40 fast30Blocks40 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast30Shell40Block0
  · exact fast30Shell40Block1
  · exact fast30Shell40Block2
  · exact fast30Shell40Block3
  · exact fast30Shell40Block4
  · exact fast30Shell40Block5
  · exact fast30Shell40Block6
  · exact fast30Shell40Block7
  · exact fast30Shell40Block8
  · exact fast30Shell40Block9
  · exact fast30Shell40Block10
  · exact fast30Shell40Block11

private def fast30Blocks41 : Fin 12 → Ball := ![⟨152102653,19419752,3081⟩,⟨0,0,1854⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell41Block0 : fourCells 1 16128 41 0 = fast30Blocks41 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell41Block1 : fourCells 1 16128 41 1 = fast30Blocks41 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell41Block2 : fourCells 1 16128 41 2 = fast30Blocks41 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell41Block3 : fourCells 1 16128 41 3 = fast30Blocks41 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell41Block4 : fourCells 1 16128 41 4 = fast30Blocks41 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell41Block5 : fourCells 1 16128 41 5 = fast30Blocks41 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell41Block6 : fourCells 1 16128 41 6 = fast30Blocks41 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell41Block7 : fourCells 1 16128 41 7 = fast30Blocks41 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell41Block8 : fourCells 1 16128 41 8 = fast30Blocks41 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell41Block9 : fourCells 1 16128 41 9 = fast30Blocks41 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell41Block10 : fourCells 1 16128 41 10 = fast30Blocks41 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell41Block11 : fourCells 1 16128 41 11 = fast30Blocks41 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell41 : weightedShellBall 1 16128 41 = fast30Shells 41 := by
  apply shell_from_blocks 1 16128 41 fast30Blocks41 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast30Shell41Block0
  · exact fast30Shell41Block1
  · exact fast30Shell41Block2
  · exact fast30Shell41Block3
  · exact fast30Shell41Block4
  · exact fast30Shell41Block5
  · exact fast30Shell41Block6
  · exact fast30Shell41Block7
  · exact fast30Shell41Block8
  · exact fast30Shell41Block9
  · exact fast30Shell41Block10
  · exact fast30Shell41Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell42 : weightedShellBall 1 16128 42 = fast30Shells 42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell43 : weightedShellBall 1 16128 43 = fast30Shells 43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell44 : weightedShellBall 1 16128 44 = fast30Shells 44 := by decide +kernel

private def fast30Blocks45 : Fin 12 → Ball := ![⟨431,49,6333⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell45Block0 : fourCells 1 16128 45 0 = fast30Blocks45 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell45Block1 : fourCells 1 16128 45 1 = fast30Blocks45 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell45Block2 : fourCells 1 16128 45 2 = fast30Blocks45 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell45Block3 : fourCells 1 16128 45 3 = fast30Blocks45 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell45Block4 : fourCells 1 16128 45 4 = fast30Blocks45 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell45Block5 : fourCells 1 16128 45 5 = fast30Blocks45 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell45Block6 : fourCells 1 16128 45 6 = fast30Blocks45 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell45Block7 : fourCells 1 16128 45 7 = fast30Blocks45 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell45Block8 : fourCells 1 16128 45 8 = fast30Blocks45 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell45Block9 : fourCells 1 16128 45 9 = fast30Blocks45 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell45Block10 : fourCells 1 16128 45 10 = fast30Blocks45 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell45Block11 : fourCells 1 16128 45 11 = fast30Blocks45 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell45 : weightedShellBall 1 16128 45 = fast30Shells 45 := by
  apply shell_from_blocks 1 16128 45 fast30Blocks45 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast30Shell45Block0
  · exact fast30Shell45Block1
  · exact fast30Shell45Block2
  · exact fast30Shell45Block3
  · exact fast30Shell45Block4
  · exact fast30Shell45Block5
  · exact fast30Shell45Block6
  · exact fast30Shell45Block7
  · exact fast30Shell45Block8
  · exact fast30Shell45Block9
  · exact fast30Shell45Block10
  · exact fast30Shell45Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell46 : weightedShellBall 1 16128 46 = fast30Shells 46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell47 : weightedShellBall 1 16128 47 = fast30Shells 47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell48 : weightedShellBall 1 16128 48 = fast30Shells 48 := by decide +kernel

private def fast30Blocks49 : Fin 12 → Ball := ![⟨0,0,10024⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell49Block0 : fourCells 1 16128 49 0 = fast30Blocks49 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell49Block1 : fourCells 1 16128 49 1 = fast30Blocks49 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell49Block2 : fourCells 1 16128 49 2 = fast30Blocks49 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell49Block3 : fourCells 1 16128 49 3 = fast30Blocks49 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell49Block4 : fourCells 1 16128 49 4 = fast30Blocks49 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell49Block5 : fourCells 1 16128 49 5 = fast30Blocks49 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell49Block6 : fourCells 1 16128 49 6 = fast30Blocks49 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell49Block7 : fourCells 1 16128 49 7 = fast30Blocks49 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell49Block8 : fourCells 1 16128 49 8 = fast30Blocks49 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell49Block9 : fourCells 1 16128 49 9 = fast30Blocks49 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell49Block10 : fourCells 1 16128 49 10 = fast30Blocks49 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell49Block11 : fourCells 1 16128 49 11 = fast30Blocks49 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell49 : weightedShellBall 1 16128 49 = fast30Shells 49 := by
  apply shell_from_blocks 1 16128 49 fast30Blocks49 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast30Shell49Block0
  · exact fast30Shell49Block1
  · exact fast30Shell49Block2
  · exact fast30Shell49Block3
  · exact fast30Shell49Block4
  · exact fast30Shell49Block5
  · exact fast30Shell49Block6
  · exact fast30Shell49Block7
  · exact fast30Shell49Block8
  · exact fast30Shell49Block9
  · exact fast30Shell49Block10
  · exact fast30Shell49Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast30Blocks50 : Fin 12 → Ball := ![⟨0,0,10885⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell50Block0 : fourCells 1 16128 50 0 = fast30Blocks50 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell50Block1 : fourCells 1 16128 50 1 = fast30Blocks50 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell50Block2 : fourCells 1 16128 50 2 = fast30Blocks50 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell50Block3 : fourCells 1 16128 50 3 = fast30Blocks50 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell50Block4 : fourCells 1 16128 50 4 = fast30Blocks50 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell50Block5 : fourCells 1 16128 50 5 = fast30Blocks50 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell50Block6 : fourCells 1 16128 50 6 = fast30Blocks50 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell50Block7 : fourCells 1 16128 50 7 = fast30Blocks50 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell50Block8 : fourCells 1 16128 50 8 = fast30Blocks50 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell50Block9 : fourCells 1 16128 50 9 = fast30Blocks50 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell50Block10 : fourCells 1 16128 50 10 = fast30Blocks50 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell50Block11 : fourCells 1 16128 50 11 = fast30Blocks50 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell50 : weightedShellBall 1 16128 50 = fast30Shells 50 := by
  apply shell_from_blocks 1 16128 50 fast30Blocks50 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast30Shell50Block0
  · exact fast30Shell50Block1
  · exact fast30Shell50Block2
  · exact fast30Shell50Block3
  · exact fast30Shell50Block4
  · exact fast30Shell50Block5
  · exact fast30Shell50Block6
  · exact fast30Shell50Block7
  · exact fast30Shell50Block8
  · exact fast30Shell50Block9
  · exact fast30Shell50Block10
  · exact fast30Shell50Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell51 : weightedShellBall 1 16128 51 = fast30Shells 51 := by decide +kernel

private def fast30Blocks52 : Fin 12 → Ball := ![⟨0,0,10156⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell52Block0 : fourCells 1 16128 52 0 = fast30Blocks52 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell52Block1 : fourCells 1 16128 52 1 = fast30Blocks52 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell52Block2 : fourCells 1 16128 52 2 = fast30Blocks52 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell52Block3 : fourCells 1 16128 52 3 = fast30Blocks52 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell52Block4 : fourCells 1 16128 52 4 = fast30Blocks52 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell52Block5 : fourCells 1 16128 52 5 = fast30Blocks52 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell52Block6 : fourCells 1 16128 52 6 = fast30Blocks52 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell52Block7 : fourCells 1 16128 52 7 = fast30Blocks52 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell52Block8 : fourCells 1 16128 52 8 = fast30Blocks52 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell52Block9 : fourCells 1 16128 52 9 = fast30Blocks52 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell52Block10 : fourCells 1 16128 52 10 = fast30Blocks52 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell52Block11 : fourCells 1 16128 52 11 = fast30Blocks52 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell52 : weightedShellBall 1 16128 52 = fast30Shells 52 := by
  apply shell_from_blocks 1 16128 52 fast30Blocks52 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast30Shell52Block0
  · exact fast30Shell52Block1
  · exact fast30Shell52Block2
  · exact fast30Shell52Block3
  · exact fast30Shell52Block4
  · exact fast30Shell52Block5
  · exact fast30Shell52Block6
  · exact fast30Shell52Block7
  · exact fast30Shell52Block8
  · exact fast30Shell52Block9
  · exact fast30Shell52Block10
  · exact fast30Shell52Block11

private def fast30Blocks53 : Fin 12 → Ball := ![⟨0,0,12271⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell53Block0 : fourCells 1 16128 53 0 = fast30Blocks53 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell53Block1 : fourCells 1 16128 53 1 = fast30Blocks53 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell53Block2 : fourCells 1 16128 53 2 = fast30Blocks53 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell53Block3 : fourCells 1 16128 53 3 = fast30Blocks53 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell53Block4 : fourCells 1 16128 53 4 = fast30Blocks53 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell53Block5 : fourCells 1 16128 53 5 = fast30Blocks53 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell53Block6 : fourCells 1 16128 53 6 = fast30Blocks53 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell53Block7 : fourCells 1 16128 53 7 = fast30Blocks53 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell53Block8 : fourCells 1 16128 53 8 = fast30Blocks53 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell53Block9 : fourCells 1 16128 53 9 = fast30Blocks53 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell53Block10 : fourCells 1 16128 53 10 = fast30Blocks53 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell53Block11 : fourCells 1 16128 53 11 = fast30Blocks53 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell53 : weightedShellBall 1 16128 53 = fast30Shells 53 := by
  apply shell_from_blocks 1 16128 53 fast30Blocks53 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast30Shell53Block0
  · exact fast30Shell53Block1
  · exact fast30Shell53Block2
  · exact fast30Shell53Block3
  · exact fast30Shell53Block4
  · exact fast30Shell53Block5
  · exact fast30Shell53Block6
  · exact fast30Shell53Block7
  · exact fast30Shell53Block8
  · exact fast30Shell53Block9
  · exact fast30Shell53Block10
  · exact fast30Shell53Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell54 : weightedShellBall 1 16128 54 = fast30Shells 54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell55 : weightedShellBall 1 16128 55 = fast30Shells 55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell56 : weightedShellBall 1 16128 56 = fast30Shells 56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell57 : weightedShellBall 1 16128 57 = fast30Shells 57 := by decide +kernel

private def fast30Blocks58 : Fin 12 → Ball := ![⟨0,0,15295⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell58Block0 : fourCells 1 16128 58 0 = fast30Blocks58 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell58Block1 : fourCells 1 16128 58 1 = fast30Blocks58 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell58Block2 : fourCells 1 16128 58 2 = fast30Blocks58 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell58Block3 : fourCells 1 16128 58 3 = fast30Blocks58 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell58Block4 : fourCells 1 16128 58 4 = fast30Blocks58 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell58Block5 : fourCells 1 16128 58 5 = fast30Blocks58 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell58Block6 : fourCells 1 16128 58 6 = fast30Blocks58 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell58Block7 : fourCells 1 16128 58 7 = fast30Blocks58 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell58Block8 : fourCells 1 16128 58 8 = fast30Blocks58 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell58Block9 : fourCells 1 16128 58 9 = fast30Blocks58 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell58Block10 : fourCells 1 16128 58 10 = fast30Blocks58 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell58Block11 : fourCells 1 16128 58 11 = fast30Blocks58 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell58 : weightedShellBall 1 16128 58 = fast30Shells 58 := by
  apply shell_from_blocks 1 16128 58 fast30Blocks58 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast30Shell58Block0
  · exact fast30Shell58Block1
  · exact fast30Shell58Block2
  · exact fast30Shell58Block3
  · exact fast30Shell58Block4
  · exact fast30Shell58Block5
  · exact fast30Shell58Block6
  · exact fast30Shell58Block7
  · exact fast30Shell58Block8
  · exact fast30Shell58Block9
  · exact fast30Shell58Block10
  · exact fast30Shell58Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell59 : weightedShellBall 1 16128 59 = fast30Shells 59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shell60 : weightedShellBall 1 16128 60 = fast30Shells 60 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast30Shells_correct : ∀ n : Fin 61, weightedShellBall 1 16128 n.val = fast30Shells n := by
  intro n
  fin_cases n
  · exact fast30Shell0
  · exact fast30Shell1
  · exact fast30Shell2
  · exact fast30Shell3
  · exact fast30Shell4
  · exact fast30Shell5
  · exact fast30Shell6
  · exact fast30Shell7
  · exact fast30Shell8
  · exact fast30Shell9
  · exact fast30Shell10
  · exact fast30Shell11
  · exact fast30Shell12
  · exact fast30Shell13
  · exact fast30Shell14
  · exact fast30Shell15
  · exact fast30Shell16
  · exact fast30Shell17
  · exact fast30Shell18
  · exact fast30Shell19
  · exact fast30Shell20
  · exact fast30Shell21
  · exact fast30Shell22
  · exact fast30Shell23
  · exact fast30Shell24
  · exact fast30Shell25
  · exact fast30Shell26
  · exact fast30Shell27
  · exact fast30Shell28
  · exact fast30Shell29
  · exact fast30Shell30
  · exact fast30Shell31
  · exact fast30Shell32
  · exact fast30Shell33
  · exact fast30Shell34
  · exact fast30Shell35
  · exact fast30Shell36
  · exact fast30Shell37
  · exact fast30Shell38
  · exact fast30Shell39
  · exact fast30Shell40
  · exact fast30Shell41
  · exact fast30Shell42
  · exact fast30Shell43
  · exact fast30Shell44
  · exact fast30Shell45
  · exact fast30Shell46
  · exact fast30Shell47
  · exact fast30Shell48
  · exact fast30Shell49
  · exact fast30Shell50
  · exact fast30Shell51
  · exact fast30Shell52
  · exact fast30Shell53
  · exact fast30Shell54
  · exact fast30Shell55
  · exact fast30Shell56
  · exact fast30Shell57
  · exact fast30Shell58
  · exact fast30Shell59
  · exact fast30Shell60

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private def endpointCert30 : endpointGuard 1 5 false := by
  have h := endpointSum_eq_table 1 16128 fast30Shells fast30Shells_correct
  unfold endpointGuard
  rw [show endpointMilli 1 5 false = 16128 by decide, h]
  decide +kernel

end A263979EndpointRuntime
namespace A263979EndpointRuntime

def fast31Shells : Fin 61 → Ball := ![⟨0,0,0⟩,⟨-1581077779592854282714371326839027922773061607912164008483609136,18141223679760973223609867592268342309959196953866730550059972464,34901911108⟩,⟨1450968355395143022579735291833493178944783434101153340733978752,12645097801366306729826243235998855061957592352644687953488130048,24146442816⟩,⟨0,0,0⟩,⟨163444202166887410146859426311573921134784394589356497418002432,300137891459684822087869697118054798988937839761756429179808768,16523589632⟩,⟨-33345544499902769606496209224549372812475817403878427631914336,-43970118807892264006043516352857152063015451622677254031395592,107266895392⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨10254632982955046493164402134713182636004440429212797190144,7454269894215557102962079785583842489608664705814109913088,11366891520⟩,⟨673331007219229131984467918022061721087009320107949248024,427154545475036735173280280041634536249455061592460237596,29270851740⟩,⟨-70524737417242438174042851973953034529374450440261344640,-39720229711389657597292987729330098872948449812394289280,75737235840⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-134423519940974079340809919162356536880882547507592,-56765639299648372588044093697040791443211276970792,5126047144⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1254393075267727650190090952778733878383731015680,424281190329201288633286355564417343335589216256,8681422848⟩,⟨-49711981191519263583046966131169386643809082336,-15770569828591943880173634869461797948041610424,11875316656⟩,⟨3383210283183445988002255911825822776863599552,1010598336694590751192197914379990869635235520,22086950400⟩,⟨0,0,0⟩,⟨-14756396717551669592484039736902840222709760,-3947205297055708613533074939608853640640512,61447559168⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨4812101356090800161167877476883631840,1020811833732541128088960494631506792,459003999168⟩,⟨-2126365432982404185855849917403136,-433158460525595610414089760560896,4317663104⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-28416536367368934736626283630632,-5172492897109227836643866690280,1173111985936⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1551194703005153039965224960,255196868287751231469780992,8040480768⟩,⟨0,0,0⟩,⟨-2638299243031717206262272,-407892264177870943352960,10782011008⟩,⟨0,0,0⟩,⟨7715080534833004538880,1125008471549971049472,19933682688⟩,⟨178874231665660513096,25362796532483034424,10425881720⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-62293064371568640,-8156675424059392,62012030976⟩,⟨2176841448825240,277946133401272,70628180280⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-11921966856,-1355397624,175178227608⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,231191579304⟩,⟨0,0,501783522240⟩,⟨0,0,0⟩,⟨0,0,4971077632⟩,⟨0,0,472257878144⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1378194563072⟩,⟨0,0,0⟩,⟨0,0,0⟩]

end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell0 : weightedShellBall 1 16129 0 = fast31Shells 0 := by decide +kernel

private def fast31Blocks1 : Fin 12 → Ball := ![⟨1038486958065484878950824271785250817343577774367787474189810452,-1218440069266393139635587692840502806109498088566983795796342969,2073⟩,⟨-5922804161247193475386147545905689359135570939553212906237866963,5439220679160585730304855081728693483363580125954842602792837805,2100⟩,⟨3331572543158001928617980138496743825596627200917445242710937929,170064482646439945980004132464295824582994596201019988320857847,1867⟩,⟨1179671990756080630049122090269445474285539386599286906944430761,313890734528087744763610917384648289385066180514790054431493225,725⟩,⟨-21964839946949797394120104632678349978220458395481024005763511,-167830148595370460705406241958778227464811067178031454190557625,3024⟩,⟨-223643142275014212744575380048287669274912598469108293238813,-1603163760908441611563763527904584331644461955099807302342421,9198⟩,⟨-8292412085503373263604672239888512514018530294094531539422,3405183517488520116670389794583614108957492560540731993053,96238⟩,⟨-129277861894170331056298978246951072153036061096073915,44283281209527347559231672479176507945131993874628747,302888⟩,⟨643963926805840085817607162452620383783094385858,1157076910384250327291845365523289475526532146532,7236858⟩,⟨23545671946051366156890315687071636516,62617280051165395240049249083592092278,19787138⟩,⟨1964993027857233098032378824,-1039934275280272095471813356,2564385420⟩,⟨0,0,6133650248⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell1Block0 : fourCells 1 16129 1 0 = fast31Blocks1 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell1Block1 : fourCells 1 16129 1 1 = fast31Blocks1 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell1Block2 : fourCells 1 16129 1 2 = fast31Blocks1 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell1Block3 : fourCells 1 16129 1 3 = fast31Blocks1 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell1Block4 : fourCells 1 16129 1 4 = fast31Blocks1 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell1Block5 : fourCells 1 16129 1 5 = fast31Blocks1 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell1Block6 : fourCells 1 16129 1 6 = fast31Blocks1 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell1Block7 : fourCells 1 16129 1 7 = fast31Blocks1 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell1Block8 : fourCells 1 16129 1 8 = fast31Blocks1 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell1Block9 : fourCells 1 16129 1 9 = fast31Blocks1 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell1Block10 : fourCells 1 16129 1 10 = fast31Blocks1 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell1Block11 : fourCells 1 16129 1 11 = fast31Blocks1 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell1 : weightedShellBall 1 16129 1 = fast31Shells 1 := by
  apply shell_from_blocks 1 16129 1 fast31Blocks1 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast31Shell1Block0
  · exact fast31Shell1Block1
  · exact fast31Shell1Block2
  · exact fast31Shell1Block3
  · exact fast31Shell1Block4
  · exact fast31Shell1Block5
  · exact fast31Shell1Block6
  · exact fast31Shell1Block7
  · exact fast31Shell1Block8
  · exact fast31Shell1Block9
  · exact fast31Shell1Block10
  · exact fast31Shell1Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast31Blocks2 : Fin 12 → Ball := ![⟨19578569042186925409886388362826897755937289658227147412983617,146121989325027465663320843534653004582845238696940563710252013,119⟩,⟨-4088666310944603662585620887689698141159708026141815511287878,53793481623833905713639580916416122294430168792618699803109898,92⟩,⟨7113851190967438798835076061329351915958195808944440573228033,-2312791807018833183374439504518181931389336216858713232318157,261⟩,⟨67841699979159009776252755720163833079529623574141738636877,-22693276480225900788467203453581534676394761065307985347600,529⟩,⟨-215066169373207786340145250442178766990762198700406008163,-332713755576299064897827015763994638987530616490094416346,4200⟩,⟨-2970391561832900326746025231813730483340954276037283,-5258230684138444848833831120347765180853708492384054,13338⟩,⟨-45058484489355375256302477685787805774290322438,37343940873965402387990603354333875548272635345,288870⟩,⟨-2529916660790831800750231575619208429,1529831953979306598539911524312285581,868390⟩,⟨61087141876803611326984082,76954503836121132979435352,105474710⟩,⟨0,0,270637660⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell2Block0 : fourCells 1 16129 2 0 = fast31Blocks2 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell2Block1 : fourCells 1 16129 2 1 = fast31Blocks2 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell2Block2 : fourCells 1 16129 2 2 = fast31Blocks2 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell2Block3 : fourCells 1 16129 2 3 = fast31Blocks2 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell2Block4 : fourCells 1 16129 2 4 = fast31Blocks2 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell2Block5 : fourCells 1 16129 2 5 = fast31Blocks2 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell2Block6 : fourCells 1 16129 2 6 = fast31Blocks2 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell2Block7 : fourCells 1 16129 2 7 = fast31Blocks2 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell2Block8 : fourCells 1 16129 2 8 = fast31Blocks2 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell2Block9 : fourCells 1 16129 2 9 = fast31Blocks2 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell2Block10 : fourCells 1 16129 2 10 = fast31Blocks2 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell2Block11 : fourCells 1 16129 2 11 = fast31Blocks2 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell2 : weightedShellBall 1 16129 2 = fast31Shells 2 := by
  apply shell_from_blocks 1 16129 2 fast31Blocks2 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast31Shell2Block0
  · exact fast31Shell2Block1
  · exact fast31Shell2Block2
  · exact fast31Shell2Block3
  · exact fast31Shell2Block4
  · exact fast31Shell2Block5
  · exact fast31Shell2Block6
  · exact fast31Shell2Block7
  · exact fast31Shell2Block8
  · exact fast31Shell2Block9
  · exact fast31Shell2Block10
  · exact fast31Shell2Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell3 : weightedShellBall 1 16129 3 = fast31Shells 3 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast31Blocks4 : Fin 12 → Ball := ![⟨158065676884882045697945701641915923118130813910328566811307,290351647343070507283598820024630179471024956331270544966952,73⟩,⟨1535087161907171862590099612244122331530118165344161236340,2763799484026792432428416800250608113882692425688437694258,85⟩,⟨12714427405376413775632782746876141979887486542708823156,-12037026881302844725262199900933918083787580846876771633,325⟩,⟨204408379687672934469702165610907268559875806569961,-171615882443510273982970088029824330787827650582414,720⟩,⟨-1987190441873054942689958793934894634871823193,-1655357606352017118071122112758560631162849303,12199⟩,⟨-86944269987036624379776273488738951,-97533041308154184436122803521556596,37885⟩,⟨-2848941888110014428368852,3276932273437490491969643,4205357⟩,⟨0,0,11879674⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell4Block0 : fourCells 1 16129 4 0 = fast31Blocks4 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell4Block1 : fourCells 1 16129 4 1 = fast31Blocks4 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell4Block2 : fourCells 1 16129 4 2 = fast31Blocks4 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell4Block3 : fourCells 1 16129 4 3 = fast31Blocks4 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell4Block4 : fourCells 1 16129 4 4 = fast31Blocks4 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell4Block5 : fourCells 1 16129 4 5 = fast31Blocks4 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell4Block6 : fourCells 1 16129 4 6 = fast31Blocks4 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell4Block7 : fourCells 1 16129 4 7 = fast31Blocks4 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell4Block8 : fourCells 1 16129 4 8 = fast31Blocks4 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell4Block9 : fourCells 1 16129 4 9 = fast31Blocks4 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell4Block10 : fourCells 1 16129 4 10 = fast31Blocks4 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell4Block11 : fourCells 1 16129 4 11 = fast31Blocks4 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell4 : weightedShellBall 1 16129 4 = fast31Shells 4 := by
  apply shell_from_blocks 1 16129 4 fast31Blocks4 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast31Shell4Block0
  · exact fast31Shell4Block1
  · exact fast31Shell4Block2
  · exact fast31Shell4Block3
  · exact fast31Shell4Block4
  · exact fast31Shell4Block5
  · exact fast31Shell4Block6
  · exact fast31Shell4Block7
  · exact fast31Shell4Block8
  · exact fast31Shell4Block9
  · exact fast31Shell4Block10
  · exact fast31Shell4Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast31Blocks5 : Fin 12 → Ball := ![⟨7894621541597999811431454272423286352306268240443985684706,10410016368978304295569696537712263097176658884815947378120,75⟩,⟨14645775702134072317921819362891363105414355708288364955,19349515582374781422447529051132990327012567405878974647,86⟩,⟨17431241276563690488960429661276088897818886426237699,-20816262731719690578346818248895206530070860746911823,383⟩,⟨12377415744669112647567502406314392964683709345,-12305985376441464488227584009472177298001819289,879⟩,⟨-5856211293764883651166637160557595737993,-4267743716353692246552595299899539794221,22721⟩,⟨-474262931003018414233199128,-487308837670800553870925730,69733⟩,⟨-26593597841388,32698979690183,17785031⟩,⟨0,0,7563904⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell5Block0 : fourCells 1 16129 5 0 = fast31Blocks5 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell5Block1 : fourCells 1 16129 5 1 = fast31Blocks5 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell5Block2 : fourCells 1 16129 5 2 = fast31Blocks5 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell5Block3 : fourCells 1 16129 5 3 = fast31Blocks5 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell5Block4 : fourCells 1 16129 5 4 = fast31Blocks5 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell5Block5 : fourCells 1 16129 5 5 = fast31Blocks5 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell5Block6 : fourCells 1 16129 5 6 = fast31Blocks5 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell5Block7 : fourCells 1 16129 5 7 = fast31Blocks5 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell5Block8 : fourCells 1 16129 5 8 = fast31Blocks5 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell5Block9 : fourCells 1 16129 5 9 = fast31Blocks5 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell5Block10 : fourCells 1 16129 5 10 = fast31Blocks5 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell5Block11 : fourCells 1 16129 5 11 = fast31Blocks5 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell5 : weightedShellBall 1 16129 5 = fast31Shells 5 := by
  apply shell_from_blocks 1 16129 5 fast31Blocks5 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast31Shell5Block0
  · exact fast31Shell5Block1
  · exact fast31Shell5Block2
  · exact fast31Shell5Block3
  · exact fast31Shell5Block4
  · exact fast31Shell5Block5
  · exact fast31Shell5Block6
  · exact fast31Shell5Block7
  · exact fast31Shell5Block8
  · exact fast31Shell5Block9
  · exact fast31Shell5Block10
  · exact fast31Shell5Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell6 : weightedShellBall 1 16129 6 = fast31Shells 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell7 : weightedShellBall 1 16129 7 = fast31Shells 7 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast31Blocks8 : Fin 12 → Ball := ![⟨625884015647413246237048057163180457823554320870423712,454965036117588831436604067265338422946898614359861551,79⟩,⟨9110697817226436727314753589599833894141959715556,7491705264511131228654212632444595767792679977310,95⟩,⟨55834376758994760045997484796855327086832160,-99735843603177935876005338733015821109118924,740⟩,⟨3533709267450540797734750986037234,-4566908063791953224410677182237329,1846⟩,⟨-165432128720643612188521,-97251756586057075258126,174845⟩,⟨0,0,516175⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell8Block0 : fourCells 1 16129 8 0 = fast31Blocks8 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell8Block1 : fourCells 1 16129 8 1 = fast31Blocks8 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell8Block2 : fourCells 1 16129 8 2 = fast31Blocks8 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell8Block3 : fourCells 1 16129 8 3 = fast31Blocks8 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell8Block4 : fourCells 1 16129 8 4 = fast31Blocks8 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell8Block5 : fourCells 1 16129 8 5 = fast31Blocks8 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell8Block6 : fourCells 1 16129 8 6 = fast31Blocks8 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell8Block7 : fourCells 1 16129 8 7 = fast31Blocks8 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell8Block8 : fourCells 1 16129 8 8 = fast31Blocks8 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell8Block9 : fourCells 1 16129 8 9 = fast31Blocks8 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell8Block10 : fourCells 1 16129 8 10 = fast31Blocks8 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell8Block11 : fourCells 1 16129 8 11 = fast31Blocks8 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell8 : weightedShellBall 1 16129 8 = fast31Shells 8 := by
  apply shell_from_blocks 1 16129 8 fast31Blocks8 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast31Shell8Block0
  · exact fast31Shell8Block1
  · exact fast31Shell8Block2
  · exact fast31Shell8Block3
  · exact fast31Shell8Block4
  · exact fast31Shell8Block5
  · exact fast31Shell8Block6
  · exact fast31Shell8Block7
  · exact fast31Shell8Block8
  · exact fast31Shell8Block9
  · exact fast31Shell8Block10
  · exact fast31Shell8Block11

private def fast31Blocks9 : Fin 12 → Ball := ![⟨25656493349684782681404209470453329636950853040819748,16276217575794400913409395120056663725247329719427552,80⟩,⟨76045870307180127227692495201584045380677849002,56829002071107047408204766679332454700273233781,101⟩,⟨86928580187107225137030566077592566269448,-169253030467128224407099468189180174706893,967⟩,⟨245355172391827910494408326745,-333535043794881039541407828250,2452⟩,⟨-517628379521646697,-291713094205261831,357447⟩,⟨0,0,754288⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell9Block0 : fourCells 1 16129 9 0 = fast31Blocks9 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell9Block1 : fourCells 1 16129 9 1 = fast31Blocks9 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell9Block2 : fourCells 1 16129 9 2 = fast31Blocks9 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell9Block3 : fourCells 1 16129 9 3 = fast31Blocks9 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell9Block4 : fourCells 1 16129 9 4 = fast31Blocks9 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell9Block5 : fourCells 1 16129 9 5 = fast31Blocks9 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell9Block6 : fourCells 1 16129 9 6 = fast31Blocks9 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell9Block7 : fourCells 1 16129 9 7 = fast31Blocks9 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell9Block8 : fourCells 1 16129 9 8 = fast31Blocks9 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell9Block9 : fourCells 1 16129 9 9 = fast31Blocks9 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell9Block10 : fourCells 1 16129 9 10 = fast31Blocks9 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell9Block11 : fourCells 1 16129 9 11 = fast31Blocks9 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell9 : weightedShellBall 1 16129 9 = fast31Shells 9 := by
  apply shell_from_blocks 1 16129 9 fast31Blocks9 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast31Shell9Block0
  · exact fast31Shell9Block1
  · exact fast31Shell9Block2
  · exact fast31Shell9Block3
  · exact fast31Shell9Block4
  · exact fast31Shell9Block5
  · exact fast31Shell9Block6
  · exact fast31Shell9Block7
  · exact fast31Shell9Block8
  · exact fast31Shell9Block9
  · exact fast31Shell9Block10
  · exact fast31Shell9Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast31Blocks10 : Fin 12 → Ball := ![⟨1045491796035501932309642044482668860676969037544098,588831240450593940313458673269977498942688973917186,83⟩,⟨634841412325423589107296430140536801414142887,438145960122435416123146118311924894417725323,104⟩,⟨138015956920218072930324146672181566794,-288977400010508801235109841274315340845,1284⟩,⟨17332995498665363863190206,-24549601882344375160525195,3305⟩,⟨-1635919471420,-890720028214,738977⟩,⟨0,0,379012⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell10Block0 : fourCells 1 16129 10 0 = fast31Blocks10 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell10Block1 : fourCells 1 16129 10 1 = fast31Blocks10 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell10Block2 : fourCells 1 16129 10 2 = fast31Blocks10 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell10Block3 : fourCells 1 16129 10 3 = fast31Blocks10 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell10Block4 : fourCells 1 16129 10 4 = fast31Blocks10 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell10Block5 : fourCells 1 16129 10 5 = fast31Blocks10 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell10Block6 : fourCells 1 16129 10 6 = fast31Blocks10 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell10Block7 : fourCells 1 16129 10 7 = fast31Blocks10 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell10Block8 : fourCells 1 16129 10 8 = fast31Blocks10 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell10Block9 : fourCells 1 16129 10 9 = fast31Blocks10 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell10Block10 : fourCells 1 16129 10 10 = fast31Blocks10 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell10Block11 : fourCells 1 16129 10 11 = fast31Blocks10 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell10 : weightedShellBall 1 16129 10 = fast31Shells 10 := by
  apply shell_from_blocks 1 16129 10 fast31Blocks10 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast31Shell10Block0
  · exact fast31Shell10Block1
  · exact fast31Shell10Block2
  · exact fast31Shell10Block3
  · exact fast31Shell10Block4
  · exact fast31Shell10Block5
  · exact fast31Shell10Block6
  · exact fast31Shell10Block7
  · exact fast31Shell10Block8
  · exact fast31Shell10Block9
  · exact fast31Shell10Block10
  · exact fast31Shell10Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell11 : weightedShellBall 1 16129 11 = fast31Shells 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell12 : weightedShellBall 1 16129 12 = fast31Shells 12 := by decide +kernel

private def fast31Blocks13 : Fin 12 → Ball := ![⟨70305187879017710266137765345952370608949525776,29689141676320464299068434591186182585520660387,92⟩,⟨374629820166820809267282111662172501661,216801070968772294871074793190440171349,122⟩,⟨603029876831512653865949918449,-1487482939871758459617674638076,3288⟩,⟨6583054909505,-10173343057169,8586⟩,⟨0,0,2668899⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell13Block0 : fourCells 1 16129 13 0 = fast31Blocks13 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell13Block1 : fourCells 1 16129 13 1 = fast31Blocks13 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell13Block2 : fourCells 1 16129 13 2 = fast31Blocks13 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell13Block3 : fourCells 1 16129 13 3 = fast31Blocks13 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell13Block4 : fourCells 1 16129 13 4 = fast31Blocks13 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell13Block5 : fourCells 1 16129 13 5 = fast31Blocks13 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell13Block6 : fourCells 1 16129 13 6 = fast31Blocks13 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell13Block7 : fourCells 1 16129 13 7 = fast31Blocks13 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell13Block8 : fourCells 1 16129 13 8 = fast31Blocks13 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell13Block9 : fourCells 1 16129 13 9 = fast31Blocks13 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell13Block10 : fourCells 1 16129 13 10 = fast31Blocks13 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell13Block11 : fourCells 1 16129 13 11 = fast31Blocks13 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell13 : weightedShellBall 1 16129 13 = fast31Shells 13 := by
  apply shell_from_blocks 1 16129 13 fast31Blocks13 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast31Shell13Block0
  · exact fast31Shell13Block1
  · exact fast31Shell13Block2
  · exact fast31Shell13Block3
  · exact fast31Shell13Block4
  · exact fast31Shell13Block5
  · exact fast31Shell13Block6
  · exact fast31Shell13Block7
  · exact fast31Shell13Block8
  · exact fast31Shell13Block9
  · exact fast31Shell13Block10
  · exact fast31Shell13Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell14 : weightedShellBall 1 16129 14 = fast31Shells 14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell15 : weightedShellBall 1 16129 15 = fast31Shells 15 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast31Blocks16 : Fin 12 → Ball := ![⟨4785129834015715502612807979494463850439482,1618504296488363457262222357212716952587844,108⟩,⟨227019979371652318134553403255657,116560892085376156394630481701659,153⟩,⟨2886171406069867824831,-7974659678143091120904,9134⟩,⟨0,0,23722⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell16Block0 : fourCells 1 16129 16 0 = fast31Blocks16 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell16Block1 : fourCells 1 16129 16 1 = fast31Blocks16 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell16Block2 : fourCells 1 16129 16 2 = fast31Blocks16 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell16Block3 : fourCells 1 16129 16 3 = fast31Blocks16 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell16Block4 : fourCells 1 16129 16 4 = fast31Blocks16 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell16Block5 : fourCells 1 16129 16 5 = fast31Blocks16 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell16Block6 : fourCells 1 16129 16 6 = fast31Blocks16 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell16Block7 : fourCells 1 16129 16 7 = fast31Blocks16 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell16Block8 : fourCells 1 16129 16 8 = fast31Blocks16 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell16Block9 : fourCells 1 16129 16 9 = fast31Blocks16 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell16Block10 : fourCells 1 16129 16 10 = fast31Blocks16 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell16Block11 : fourCells 1 16129 16 11 = fast31Blocks16 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell16 : weightedShellBall 1 16129 16 = fast31Shells 16 := by
  apply shell_from_blocks 1 16129 16 fast31Blocks16 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast31Shell16Block0
  · exact fast31Shell16Block1
  · exact fast31Shell16Block2
  · exact fast31Shell16Block3
  · exact fast31Shell16Block4
  · exact fast31Shell16Block5
  · exact fast31Shell16Block6
  · exact fast31Shell16Block7
  · exact fast31Shell16Block8
  · exact fast31Shell16Block9
  · exact fast31Shell16Block10
  · exact fast31Shell16Block11

private def fast31Blocks17 : Fin 12 → Ball := ![⟨196155107449058179902184100875391302907769,62228013148886065904980151314596561168034,116⟩,⟨1931685556975419875222654547126,960614388657578798364153662655,167⟩,⟨4934137361462554453,-14056427467967474232,12980⟩,⟨0,0,33595⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell17Block0 : fourCells 1 16129 17 0 = fast31Blocks17 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell17Block1 : fourCells 1 16129 17 1 = fast31Blocks17 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell17Block2 : fourCells 1 16129 17 2 = fast31Blocks17 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell17Block3 : fourCells 1 16129 17 3 = fast31Blocks17 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell17Block4 : fourCells 1 16129 17 4 = fast31Blocks17 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell17Block5 : fourCells 1 16129 17 5 = fast31Blocks17 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell17Block6 : fourCells 1 16129 17 6 = fast31Blocks17 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell17Block7 : fourCells 1 16129 17 7 = fast31Blocks17 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell17Block8 : fourCells 1 16129 17 8 = fast31Blocks17 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell17Block9 : fourCells 1 16129 17 9 = fast31Blocks17 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell17Block10 : fourCells 1 16129 17 10 = fast31Blocks17 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell17Block11 : fourCells 1 16129 17 11 = fast31Blocks17 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell17 : weightedShellBall 1 16129 17 = fast31Shells 17 := by
  apply shell_from_blocks 1 16129 17 fast31Blocks17 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast31Shell17Block0
  · exact fast31Shell17Block1
  · exact fast31Shell17Block2
  · exact fast31Shell17Block3
  · exact fast31Shell17Block4
  · exact fast31Shell17Block5
  · exact fast31Shell17Block6
  · exact fast31Shell17Block7
  · exact fast31Shell17Block8
  · exact fast31Shell17Block9
  · exact fast31Shell17Block10
  · exact fast31Shell17Block11

private def fast31Blocks18 : Fin 12 → Ball := ![⟨8057104202809516559157987833679289548017,2406736627160608835469712839527102260296,123⟩,⟨16476972702276296587968676962,7960054543738685533388708809,183⟩,⟨8484010821471484,-24850439646991350,18534⟩,⟨0,0,33760⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell18Block0 : fourCells 1 16129 18 0 = fast31Blocks18 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell18Block1 : fourCells 1 16129 18 1 = fast31Blocks18 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell18Block2 : fourCells 1 16129 18 2 = fast31Blocks18 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell18Block3 : fourCells 1 16129 18 3 = fast31Blocks18 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell18Block4 : fourCells 1 16129 18 4 = fast31Blocks18 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell18Block5 : fourCells 1 16129 18 5 = fast31Blocks18 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell18Block6 : fourCells 1 16129 18 6 = fast31Blocks18 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell18Block7 : fourCells 1 16129 18 7 = fast31Blocks18 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell18Block8 : fourCells 1 16129 18 8 = fast31Blocks18 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell18Block9 : fourCells 1 16129 18 9 = fast31Blocks18 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell18Block10 : fourCells 1 16129 18 10 = fast31Blocks18 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell18Block11 : fourCells 1 16129 18 11 = fast31Blocks18 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell18 : weightedShellBall 1 16129 18 = fast31Shells 18 := by
  apply shell_from_blocks 1 16129 18 fast31Blocks18 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast31Shell18Block0
  · exact fast31Shell18Block1
  · exact fast31Shell18Block2
  · exact fast31Shell18Block3
  · exact fast31Shell18Block4
  · exact fast31Shell18Block5
  · exact fast31Shell18Block6
  · exact fast31Shell18Block7
  · exact fast31Shell18Block8
  · exact fast31Shell18Block9
  · exact fast31Shell18Block10
  · exact fast31Shell18Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell19 : weightedShellBall 1 16129 19 = fast31Shells 19 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast31Blocks20 : Fin 12 → Ball := ![⟨13672242570666774446502454389875551669,3657203674483283837697214900082458785,145⟩,⟨1206897340235390710469360,554343425549405633058023,226⟩,⟨25456844156,-78284993911,38156⟩,⟨0,0,18406⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell20Block0 : fourCells 1 16129 20 0 = fast31Blocks20 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell20Block1 : fourCells 1 16129 20 1 = fast31Blocks20 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell20Block2 : fourCells 1 16129 20 2 = fast31Blocks20 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell20Block3 : fourCells 1 16129 20 3 = fast31Blocks20 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell20Block4 : fourCells 1 16129 20 4 = fast31Blocks20 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell20Block5 : fourCells 1 16129 20 5 = fast31Blocks20 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell20Block6 : fourCells 1 16129 20 6 = fast31Blocks20 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell20Block7 : fourCells 1 16129 20 7 = fast31Blocks20 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell20Block8 : fourCells 1 16129 20 8 = fast31Blocks20 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell20Block9 : fourCells 1 16129 20 9 = fast31Blocks20 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell20Block10 : fourCells 1 16129 20 10 = fast31Blocks20 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell20Block11 : fourCells 1 16129 20 11 = fast31Blocks20 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell20 : weightedShellBall 1 16129 20 = fast31Shells 20 := by
  apply shell_from_blocks 1 16129 20 fast31Blocks20 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast31Shell20Block0
  · exact fast31Shell20Block1
  · exact fast31Shell20Block2
  · exact fast31Shell20Block3
  · exact fast31Shell20Block4
  · exact fast31Shell20Block5
  · exact fast31Shell20Block6
  · exact fast31Shell20Block7
  · exact fast31Shell20Block8
  · exact fast31Shell20Block9
  · exact fast31Shell20Block10
  · exact fast31Shell20Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell21 : weightedShellBall 1 16129 21 = fast31Shells 21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell22 : weightedShellBall 1 16129 22 = fast31Shells 22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell23 : weightedShellBall 1 16129 23 = fast31Shells 23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell24 : weightedShellBall 1 16129 24 = fast31Shells 24 := by decide +kernel

private def fast31Blocks25 : Fin 12 → Ball := ![⟨1670193489884921509591589756639,354305354965056157593498803703,249⟩,⟨57236219238921,23897371030375,426⟩,⟨0,0,158637⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell25Block0 : fourCells 1 16129 25 0 = fast31Blocks25 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell25Block1 : fourCells 1 16129 25 1 = fast31Blocks25 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell25Block2 : fourCells 1 16129 25 2 = fast31Blocks25 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell25Block3 : fourCells 1 16129 25 3 = fast31Blocks25 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell25Block4 : fourCells 1 16129 25 4 = fast31Blocks25 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell25Block5 : fourCells 1 16129 25 5 = fast31Blocks25 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell25Block6 : fourCells 1 16129 25 6 = fast31Blocks25 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell25Block7 : fourCells 1 16129 25 7 = fast31Blocks25 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell25Block8 : fourCells 1 16129 25 8 = fast31Blocks25 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell25Block9 : fourCells 1 16129 25 9 = fast31Blocks25 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell25Block10 : fourCells 1 16129 25 10 = fast31Blocks25 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell25Block11 : fourCells 1 16129 25 11 = fast31Blocks25 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell25 : weightedShellBall 1 16129 25 = fast31Shells 25 := by
  apply shell_from_blocks 1 16129 25 fast31Blocks25 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast31Shell25Block0
  · exact fast31Shell25Block1
  · exact fast31Shell25Block2
  · exact fast31Shell25Block3
  · exact fast31Shell25Block4
  · exact fast31Shell25Block5
  · exact fast31Shell25Block6
  · exact fast31Shell25Block7
  · exact fast31Shell25Block8
  · exact fast31Shell25Block9
  · exact fast31Shell25Block10
  · exact fast31Shell25Block11

private def fast31Blocks26 : Fin 12 → Ball := ![⟨69507238264330680266218192169,14159206999398391873156969467,281⟩,⟨495283178039,203663433271,491⟩,⟨0,0,140365⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell26Block0 : fourCells 1 16129 26 0 = fast31Blocks26 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell26Block1 : fourCells 1 16129 26 1 = fast31Blocks26 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell26Block2 : fourCells 1 16129 26 2 = fast31Blocks26 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell26Block3 : fourCells 1 16129 26 3 = fast31Blocks26 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell26Block4 : fourCells 1 16129 26 4 = fast31Blocks26 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell26Block5 : fourCells 1 16129 26 5 = fast31Blocks26 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell26Block6 : fourCells 1 16129 26 6 = fast31Blocks26 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell26Block7 : fourCells 1 16129 26 7 = fast31Blocks26 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell26Block8 : fourCells 1 16129 26 8 = fast31Blocks26 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell26Block9 : fourCells 1 16129 26 9 = fast31Blocks26 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell26Block10 : fourCells 1 16129 26 10 = fast31Blocks26 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell26Block11 : fourCells 1 16129 26 11 = fast31Blocks26 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell26 : weightedShellBall 1 16129 26 = fast31Shells 26 := by
  apply shell_from_blocks 1 16129 26 fast31Blocks26 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast31Shell26Block0
  · exact fast31Shell26Block1
  · exact fast31Shell26Block2
  · exact fast31Shell26Block3
  · exact fast31Shell26Block4
  · exact fast31Shell26Block5
  · exact fast31Shell26Block6
  · exact fast31Shell26Block7
  · exact fast31Shell26Block8
  · exact fast31Shell26Block9
  · exact fast31Shell26Block10
  · exact fast31Shell26Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell27 : weightedShellBall 1 16129 27 = fast31Shells 27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell28 : weightedShellBall 1 16129 28 = fast31Shells 28 := by decide +kernel

private def fast31Blocks29 : Fin 12 → Ball := ![⟨5046130372842779981575578,918517062529429493294811,424⟩,⟨323313,127704,771⟩,⟨0,0,207123⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell29Block0 : fourCells 1 16129 29 0 = fast31Blocks29 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell29Block1 : fourCells 1 16129 29 1 = fast31Blocks29 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell29Block2 : fourCells 1 16129 29 2 = fast31Blocks29 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell29Block3 : fourCells 1 16129 29 3 = fast31Blocks29 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell29Block4 : fourCells 1 16129 29 4 = fast31Blocks29 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell29Block5 : fourCells 1 16129 29 5 = fast31Blocks29 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell29Block6 : fourCells 1 16129 29 6 = fast31Blocks29 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell29Block7 : fourCells 1 16129 29 7 = fast31Blocks29 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell29Block8 : fourCells 1 16129 29 8 = fast31Blocks29 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell29Block9 : fourCells 1 16129 29 9 = fast31Blocks29 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell29Block10 : fourCells 1 16129 29 10 = fast31Blocks29 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell29Block11 : fourCells 1 16129 29 11 = fast31Blocks29 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell29 : weightedShellBall 1 16129 29 = fast31Shells 29 := by
  apply shell_from_blocks 1 16129 29 fast31Blocks29 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast31Shell29Block0
  · exact fast31Shell29Block1
  · exact fast31Shell29Block2
  · exact fast31Shell29Block3
  · exact fast31Shell29Block4
  · exact fast31Shell29Block5
  · exact fast31Shell29Block6
  · exact fast31Shell29Block7
  · exact fast31Shell29Block8
  · exact fast31Shell29Block9
  · exact fast31Shell29Block10
  · exact fast31Shell29Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell30 : weightedShellBall 1 16129 30 = fast31Shells 30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell31 : weightedShellBall 1 16129 31 = fast31Shells 31 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast31Blocks32 : Fin 12 → Ball := ![⟨369833637000358829490,60843674728334243648,672⟩,⟨0,0,1245⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell32Block0 : fourCells 1 16129 32 0 = fast31Blocks32 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell32Block1 : fourCells 1 16129 32 1 = fast31Blocks32 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell32Block2 : fourCells 1 16129 32 2 = fast31Blocks32 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell32Block3 : fourCells 1 16129 32 3 = fast31Blocks32 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell32Block4 : fourCells 1 16129 32 4 = fast31Blocks32 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell32Block5 : fourCells 1 16129 32 5 = fast31Blocks32 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell32Block6 : fourCells 1 16129 32 6 = fast31Blocks32 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell32Block7 : fourCells 1 16129 32 7 = fast31Blocks32 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell32Block8 : fourCells 1 16129 32 8 = fast31Blocks32 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell32Block9 : fourCells 1 16129 32 9 = fast31Blocks32 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell32Block10 : fourCells 1 16129 32 10 = fast31Blocks32 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell32Block11 : fourCells 1 16129 32 11 = fast31Blocks32 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell32 : weightedShellBall 1 16129 32 = fast31Shells 32 := by
  apply shell_from_blocks 1 16129 32 fast31Blocks32 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast31Shell32Block0
  · exact fast31Shell32Block1
  · exact fast31Shell32Block2
  · exact fast31Shell32Block3
  · exact fast31Shell32Block4
  · exact fast31Shell32Block5
  · exact fast31Shell32Block6
  · exact fast31Shell32Block7
  · exact fast31Shell32Block8
  · exact fast31Shell32Block9
  · exact fast31Shell32Block10
  · exact fast31Shell32Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell33 : weightedShellBall 1 16129 33 = fast31Shells 33 := by decide +kernel

private def fast31Blocks34 : Fin 12 → Ball := ![⟨650642786583708156,100592137185189455,925⟩,⟨0,0,1734⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell34Block0 : fourCells 1 16129 34 0 = fast31Blocks34 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell34Block1 : fourCells 1 16129 34 1 = fast31Blocks34 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell34Block2 : fourCells 1 16129 34 2 = fast31Blocks34 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell34Block3 : fourCells 1 16129 34 3 = fast31Blocks34 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell34Block4 : fourCells 1 16129 34 4 = fast31Blocks34 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell34Block5 : fourCells 1 16129 34 5 = fast31Blocks34 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell34Block6 : fourCells 1 16129 34 6 = fast31Blocks34 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell34Block7 : fourCells 1 16129 34 7 = fast31Blocks34 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell34Block8 : fourCells 1 16129 34 8 = fast31Blocks34 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell34Block9 : fourCells 1 16129 34 9 = fast31Blocks34 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell34Block10 : fourCells 1 16129 34 10 = fast31Blocks34 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell34Block11 : fourCells 1 16129 34 11 = fast31Blocks34 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell34 : weightedShellBall 1 16129 34 = fast31Shells 34 := by
  apply shell_from_blocks 1 16129 34 fast31Blocks34 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast31Shell34Block0
  · exact fast31Shell34Block1
  · exact fast31Shell34Block2
  · exact fast31Shell34Block3
  · exact fast31Shell34Block4
  · exact fast31Shell34Block5
  · exact fast31Shell34Block6
  · exact fast31Shell34Block7
  · exact fast31Shell34Block8
  · exact fast31Shell34Block9
  · exact fast31Shell34Block10
  · exact fast31Shell34Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell35 : weightedShellBall 1 16129 35 = fast31Shells 35 := by decide +kernel

private def fast31Blocks36 : Fin 12 → Ball := ![⟨1148339938240795,167450249275723,1293⟩,⟨0,0,1674⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell36Block0 : fourCells 1 16129 36 0 = fast31Blocks36 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell36Block1 : fourCells 1 16129 36 1 = fast31Blocks36 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell36Block2 : fourCells 1 16129 36 2 = fast31Blocks36 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell36Block3 : fourCells 1 16129 36 3 = fast31Blocks36 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell36Block4 : fourCells 1 16129 36 4 = fast31Blocks36 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell36Block5 : fourCells 1 16129 36 5 = fast31Blocks36 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell36Block6 : fourCells 1 16129 36 6 = fast31Blocks36 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell36Block7 : fourCells 1 16129 36 7 = fast31Blocks36 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell36Block8 : fourCells 1 16129 36 8 = fast31Blocks36 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell36Block9 : fourCells 1 16129 36 9 = fast31Blocks36 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell36Block10 : fourCells 1 16129 36 10 = fast31Blocks36 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell36Block11 : fourCells 1 16129 36 11 = fast31Blocks36 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell36 : weightedShellBall 1 16129 36 = fast31Shells 36 := by
  apply shell_from_blocks 1 16129 36 fast31Blocks36 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast31Shell36Block0
  · exact fast31Shell36Block1
  · exact fast31Shell36Block2
  · exact fast31Shell36Block3
  · exact fast31Shell36Block4
  · exact fast31Shell36Block5
  · exact fast31Shell36Block6
  · exact fast31Shell36Block7
  · exact fast31Shell36Block8
  · exact fast31Shell36Block9
  · exact fast31Shell36Block10
  · exact fast31Shell36Block11

private def fast31Blocks37 : Fin 12 → Ball := ![⟨48296247325817,6847984099223,1532⟩,⟨0,0,1283⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell37Block0 : fourCells 1 16129 37 0 = fast31Blocks37 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell37Block1 : fourCells 1 16129 37 1 = fast31Blocks37 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell37Block2 : fourCells 1 16129 37 2 = fast31Blocks37 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell37Block3 : fourCells 1 16129 37 3 = fast31Blocks37 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell37Block4 : fourCells 1 16129 37 4 = fast31Blocks37 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell37Block5 : fourCells 1 16129 37 5 = fast31Blocks37 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell37Block6 : fourCells 1 16129 37 6 = fast31Blocks37 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell37Block7 : fourCells 1 16129 37 7 = fast31Blocks37 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell37Block8 : fourCells 1 16129 37 8 = fast31Blocks37 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell37Block9 : fourCells 1 16129 37 9 = fast31Blocks37 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell37Block10 : fourCells 1 16129 37 10 = fast31Blocks37 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell37Block11 : fourCells 1 16129 37 11 = fast31Blocks37 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell37 : weightedShellBall 1 16129 37 = fast31Shells 37 := by
  apply shell_from_blocks 1 16129 37 fast31Blocks37 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast31Shell37Block0
  · exact fast31Shell37Block1
  · exact fast31Shell37Block2
  · exact fast31Shell37Block3
  · exact fast31Shell37Block4
  · exact fast31Shell37Block5
  · exact fast31Shell37Block6
  · exact fast31Shell37Block7
  · exact fast31Shell37Block8
  · exact fast31Shell37Block9
  · exact fast31Shell37Block10
  · exact fast31Shell37Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell38 : weightedShellBall 1 16129 38 = fast31Shells 38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell39 : weightedShellBall 1 16129 39 = fast31Shells 39 := by decide +kernel

private def fast31Blocks40 : Fin 12 → Ball := ![⟨3607274115,472337722,2578⟩,⟨0,0,1013⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell40Block0 : fourCells 1 16129 40 0 = fast31Blocks40 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell40Block1 : fourCells 1 16129 40 1 = fast31Blocks40 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell40Block2 : fourCells 1 16129 40 2 = fast31Blocks40 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell40Block3 : fourCells 1 16129 40 3 = fast31Blocks40 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell40Block4 : fourCells 1 16129 40 4 = fast31Blocks40 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell40Block5 : fourCells 1 16129 40 5 = fast31Blocks40 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell40Block6 : fourCells 1 16129 40 6 = fast31Blocks40 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell40Block7 : fourCells 1 16129 40 7 = fast31Blocks40 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell40Block8 : fourCells 1 16129 40 8 = fast31Blocks40 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell40Block9 : fourCells 1 16129 40 9 = fast31Blocks40 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell40Block10 : fourCells 1 16129 40 10 = fast31Blocks40 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell40Block11 : fourCells 1 16129 40 11 = fast31Blocks40 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell40 : weightedShellBall 1 16129 40 = fast31Shells 40 := by
  apply shell_from_blocks 1 16129 40 fast31Blocks40 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast31Shell40Block0
  · exact fast31Shell40Block1
  · exact fast31Shell40Block2
  · exact fast31Shell40Block3
  · exact fast31Shell40Block4
  · exact fast31Shell40Block5
  · exact fast31Shell40Block6
  · exact fast31Shell40Block7
  · exact fast31Shell40Block8
  · exact fast31Shell40Block9
  · exact fast31Shell40Block10
  · exact fast31Shell40Block11

private def fast31Blocks41 : Fin 12 → Ball := ![⟨152102355,19420919,3081⟩,⟨0,0,1854⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell41Block0 : fourCells 1 16129 41 0 = fast31Blocks41 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell41Block1 : fourCells 1 16129 41 1 = fast31Blocks41 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell41Block2 : fourCells 1 16129 41 2 = fast31Blocks41 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell41Block3 : fourCells 1 16129 41 3 = fast31Blocks41 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell41Block4 : fourCells 1 16129 41 4 = fast31Blocks41 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell41Block5 : fourCells 1 16129 41 5 = fast31Blocks41 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell41Block6 : fourCells 1 16129 41 6 = fast31Blocks41 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell41Block7 : fourCells 1 16129 41 7 = fast31Blocks41 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell41Block8 : fourCells 1 16129 41 8 = fast31Blocks41 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell41Block9 : fourCells 1 16129 41 9 = fast31Blocks41 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell41Block10 : fourCells 1 16129 41 10 = fast31Blocks41 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell41Block11 : fourCells 1 16129 41 11 = fast31Blocks41 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell41 : weightedShellBall 1 16129 41 = fast31Shells 41 := by
  apply shell_from_blocks 1 16129 41 fast31Blocks41 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast31Shell41Block0
  · exact fast31Shell41Block1
  · exact fast31Shell41Block2
  · exact fast31Shell41Block3
  · exact fast31Shell41Block4
  · exact fast31Shell41Block5
  · exact fast31Shell41Block6
  · exact fast31Shell41Block7
  · exact fast31Shell41Block8
  · exact fast31Shell41Block9
  · exact fast31Shell41Block10
  · exact fast31Shell41Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell42 : weightedShellBall 1 16129 42 = fast31Shells 42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell43 : weightedShellBall 1 16129 43 = fast31Shells 43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell44 : weightedShellBall 1 16129 44 = fast31Shells 44 := by decide +kernel

private def fast31Blocks45 : Fin 12 → Ball := ![⟨431,49,6333⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell45Block0 : fourCells 1 16129 45 0 = fast31Blocks45 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell45Block1 : fourCells 1 16129 45 1 = fast31Blocks45 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell45Block2 : fourCells 1 16129 45 2 = fast31Blocks45 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell45Block3 : fourCells 1 16129 45 3 = fast31Blocks45 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell45Block4 : fourCells 1 16129 45 4 = fast31Blocks45 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell45Block5 : fourCells 1 16129 45 5 = fast31Blocks45 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell45Block6 : fourCells 1 16129 45 6 = fast31Blocks45 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell45Block7 : fourCells 1 16129 45 7 = fast31Blocks45 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell45Block8 : fourCells 1 16129 45 8 = fast31Blocks45 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell45Block9 : fourCells 1 16129 45 9 = fast31Blocks45 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell45Block10 : fourCells 1 16129 45 10 = fast31Blocks45 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell45Block11 : fourCells 1 16129 45 11 = fast31Blocks45 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell45 : weightedShellBall 1 16129 45 = fast31Shells 45 := by
  apply shell_from_blocks 1 16129 45 fast31Blocks45 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast31Shell45Block0
  · exact fast31Shell45Block1
  · exact fast31Shell45Block2
  · exact fast31Shell45Block3
  · exact fast31Shell45Block4
  · exact fast31Shell45Block5
  · exact fast31Shell45Block6
  · exact fast31Shell45Block7
  · exact fast31Shell45Block8
  · exact fast31Shell45Block9
  · exact fast31Shell45Block10
  · exact fast31Shell45Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell46 : weightedShellBall 1 16129 46 = fast31Shells 46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell47 : weightedShellBall 1 16129 47 = fast31Shells 47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell48 : weightedShellBall 1 16129 48 = fast31Shells 48 := by decide +kernel

private def fast31Blocks49 : Fin 12 → Ball := ![⟨0,0,10026⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell49Block0 : fourCells 1 16129 49 0 = fast31Blocks49 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell49Block1 : fourCells 1 16129 49 1 = fast31Blocks49 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell49Block2 : fourCells 1 16129 49 2 = fast31Blocks49 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell49Block3 : fourCells 1 16129 49 3 = fast31Blocks49 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell49Block4 : fourCells 1 16129 49 4 = fast31Blocks49 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell49Block5 : fourCells 1 16129 49 5 = fast31Blocks49 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell49Block6 : fourCells 1 16129 49 6 = fast31Blocks49 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell49Block7 : fourCells 1 16129 49 7 = fast31Blocks49 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell49Block8 : fourCells 1 16129 49 8 = fast31Blocks49 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell49Block9 : fourCells 1 16129 49 9 = fast31Blocks49 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell49Block10 : fourCells 1 16129 49 10 = fast31Blocks49 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell49Block11 : fourCells 1 16129 49 11 = fast31Blocks49 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell49 : weightedShellBall 1 16129 49 = fast31Shells 49 := by
  apply shell_from_blocks 1 16129 49 fast31Blocks49 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast31Shell49Block0
  · exact fast31Shell49Block1
  · exact fast31Shell49Block2
  · exact fast31Shell49Block3
  · exact fast31Shell49Block4
  · exact fast31Shell49Block5
  · exact fast31Shell49Block6
  · exact fast31Shell49Block7
  · exact fast31Shell49Block8
  · exact fast31Shell49Block9
  · exact fast31Shell49Block10
  · exact fast31Shell49Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast31Blocks50 : Fin 12 → Ball := ![⟨0,0,10885⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell50Block0 : fourCells 1 16129 50 0 = fast31Blocks50 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell50Block1 : fourCells 1 16129 50 1 = fast31Blocks50 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell50Block2 : fourCells 1 16129 50 2 = fast31Blocks50 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell50Block3 : fourCells 1 16129 50 3 = fast31Blocks50 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell50Block4 : fourCells 1 16129 50 4 = fast31Blocks50 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell50Block5 : fourCells 1 16129 50 5 = fast31Blocks50 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell50Block6 : fourCells 1 16129 50 6 = fast31Blocks50 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell50Block7 : fourCells 1 16129 50 7 = fast31Blocks50 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell50Block8 : fourCells 1 16129 50 8 = fast31Blocks50 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell50Block9 : fourCells 1 16129 50 9 = fast31Blocks50 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell50Block10 : fourCells 1 16129 50 10 = fast31Blocks50 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell50Block11 : fourCells 1 16129 50 11 = fast31Blocks50 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell50 : weightedShellBall 1 16129 50 = fast31Shells 50 := by
  apply shell_from_blocks 1 16129 50 fast31Blocks50 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast31Shell50Block0
  · exact fast31Shell50Block1
  · exact fast31Shell50Block2
  · exact fast31Shell50Block3
  · exact fast31Shell50Block4
  · exact fast31Shell50Block5
  · exact fast31Shell50Block6
  · exact fast31Shell50Block7
  · exact fast31Shell50Block8
  · exact fast31Shell50Block9
  · exact fast31Shell50Block10
  · exact fast31Shell50Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell51 : weightedShellBall 1 16129 51 = fast31Shells 51 := by decide +kernel

private def fast31Blocks52 : Fin 12 → Ball := ![⟨0,0,10156⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell52Block0 : fourCells 1 16129 52 0 = fast31Blocks52 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell52Block1 : fourCells 1 16129 52 1 = fast31Blocks52 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell52Block2 : fourCells 1 16129 52 2 = fast31Blocks52 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell52Block3 : fourCells 1 16129 52 3 = fast31Blocks52 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell52Block4 : fourCells 1 16129 52 4 = fast31Blocks52 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell52Block5 : fourCells 1 16129 52 5 = fast31Blocks52 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell52Block6 : fourCells 1 16129 52 6 = fast31Blocks52 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell52Block7 : fourCells 1 16129 52 7 = fast31Blocks52 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell52Block8 : fourCells 1 16129 52 8 = fast31Blocks52 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell52Block9 : fourCells 1 16129 52 9 = fast31Blocks52 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell52Block10 : fourCells 1 16129 52 10 = fast31Blocks52 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell52Block11 : fourCells 1 16129 52 11 = fast31Blocks52 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell52 : weightedShellBall 1 16129 52 = fast31Shells 52 := by
  apply shell_from_blocks 1 16129 52 fast31Blocks52 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast31Shell52Block0
  · exact fast31Shell52Block1
  · exact fast31Shell52Block2
  · exact fast31Shell52Block3
  · exact fast31Shell52Block4
  · exact fast31Shell52Block5
  · exact fast31Shell52Block6
  · exact fast31Shell52Block7
  · exact fast31Shell52Block8
  · exact fast31Shell52Block9
  · exact fast31Shell52Block10
  · exact fast31Shell52Block11

private def fast31Blocks53 : Fin 12 → Ball := ![⟨0,0,12272⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell53Block0 : fourCells 1 16129 53 0 = fast31Blocks53 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell53Block1 : fourCells 1 16129 53 1 = fast31Blocks53 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell53Block2 : fourCells 1 16129 53 2 = fast31Blocks53 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell53Block3 : fourCells 1 16129 53 3 = fast31Blocks53 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell53Block4 : fourCells 1 16129 53 4 = fast31Blocks53 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell53Block5 : fourCells 1 16129 53 5 = fast31Blocks53 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell53Block6 : fourCells 1 16129 53 6 = fast31Blocks53 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell53Block7 : fourCells 1 16129 53 7 = fast31Blocks53 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell53Block8 : fourCells 1 16129 53 8 = fast31Blocks53 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell53Block9 : fourCells 1 16129 53 9 = fast31Blocks53 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell53Block10 : fourCells 1 16129 53 10 = fast31Blocks53 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell53Block11 : fourCells 1 16129 53 11 = fast31Blocks53 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell53 : weightedShellBall 1 16129 53 = fast31Shells 53 := by
  apply shell_from_blocks 1 16129 53 fast31Blocks53 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast31Shell53Block0
  · exact fast31Shell53Block1
  · exact fast31Shell53Block2
  · exact fast31Shell53Block3
  · exact fast31Shell53Block4
  · exact fast31Shell53Block5
  · exact fast31Shell53Block6
  · exact fast31Shell53Block7
  · exact fast31Shell53Block8
  · exact fast31Shell53Block9
  · exact fast31Shell53Block10
  · exact fast31Shell53Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell54 : weightedShellBall 1 16129 54 = fast31Shells 54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell55 : weightedShellBall 1 16129 55 = fast31Shells 55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell56 : weightedShellBall 1 16129 56 = fast31Shells 56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell57 : weightedShellBall 1 16129 57 = fast31Shells 57 := by decide +kernel

private def fast31Blocks58 : Fin 12 → Ball := ![⟨0,0,15296⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell58Block0 : fourCells 1 16129 58 0 = fast31Blocks58 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell58Block1 : fourCells 1 16129 58 1 = fast31Blocks58 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell58Block2 : fourCells 1 16129 58 2 = fast31Blocks58 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell58Block3 : fourCells 1 16129 58 3 = fast31Blocks58 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell58Block4 : fourCells 1 16129 58 4 = fast31Blocks58 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell58Block5 : fourCells 1 16129 58 5 = fast31Blocks58 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell58Block6 : fourCells 1 16129 58 6 = fast31Blocks58 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell58Block7 : fourCells 1 16129 58 7 = fast31Blocks58 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell58Block8 : fourCells 1 16129 58 8 = fast31Blocks58 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell58Block9 : fourCells 1 16129 58 9 = fast31Blocks58 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell58Block10 : fourCells 1 16129 58 10 = fast31Blocks58 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell58Block11 : fourCells 1 16129 58 11 = fast31Blocks58 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell58 : weightedShellBall 1 16129 58 = fast31Shells 58 := by
  apply shell_from_blocks 1 16129 58 fast31Blocks58 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast31Shell58Block0
  · exact fast31Shell58Block1
  · exact fast31Shell58Block2
  · exact fast31Shell58Block3
  · exact fast31Shell58Block4
  · exact fast31Shell58Block5
  · exact fast31Shell58Block6
  · exact fast31Shell58Block7
  · exact fast31Shell58Block8
  · exact fast31Shell58Block9
  · exact fast31Shell58Block10
  · exact fast31Shell58Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell59 : weightedShellBall 1 16129 59 = fast31Shells 59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shell60 : weightedShellBall 1 16129 60 = fast31Shells 60 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast31Shells_correct : ∀ n : Fin 61, weightedShellBall 1 16129 n.val = fast31Shells n := by
  intro n
  fin_cases n
  · exact fast31Shell0
  · exact fast31Shell1
  · exact fast31Shell2
  · exact fast31Shell3
  · exact fast31Shell4
  · exact fast31Shell5
  · exact fast31Shell6
  · exact fast31Shell7
  · exact fast31Shell8
  · exact fast31Shell9
  · exact fast31Shell10
  · exact fast31Shell11
  · exact fast31Shell12
  · exact fast31Shell13
  · exact fast31Shell14
  · exact fast31Shell15
  · exact fast31Shell16
  · exact fast31Shell17
  · exact fast31Shell18
  · exact fast31Shell19
  · exact fast31Shell20
  · exact fast31Shell21
  · exact fast31Shell22
  · exact fast31Shell23
  · exact fast31Shell24
  · exact fast31Shell25
  · exact fast31Shell26
  · exact fast31Shell27
  · exact fast31Shell28
  · exact fast31Shell29
  · exact fast31Shell30
  · exact fast31Shell31
  · exact fast31Shell32
  · exact fast31Shell33
  · exact fast31Shell34
  · exact fast31Shell35
  · exact fast31Shell36
  · exact fast31Shell37
  · exact fast31Shell38
  · exact fast31Shell39
  · exact fast31Shell40
  · exact fast31Shell41
  · exact fast31Shell42
  · exact fast31Shell43
  · exact fast31Shell44
  · exact fast31Shell45
  · exact fast31Shell46
  · exact fast31Shell47
  · exact fast31Shell48
  · exact fast31Shell49
  · exact fast31Shell50
  · exact fast31Shell51
  · exact fast31Shell52
  · exact fast31Shell53
  · exact fast31Shell54
  · exact fast31Shell55
  · exact fast31Shell56
  · exact fast31Shell57
  · exact fast31Shell58
  · exact fast31Shell59
  · exact fast31Shell60

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private def endpointCert31 : endpointGuard 1 5 true := by
  have h := endpointSum_eq_table 1 16129 fast31Shells fast31Shells_correct
  unfold endpointGuard
  rw [show endpointMilli 1 5 true = 16129 by decide, h]
  decide +kernel

end A263979EndpointRuntime
theorem OMA.solution : OMA.R_oeis_a263979_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro i hlo hhi
  have h (b : Bool) : A263979Quadrature.endpointGuard 1 i b := by
    apply (A263979EndpointRuntime.endpointGuard_agrees 1 i b).mp
    have ih : i=4 ∨ i=5 := by
      have e : i.val = 4 ∨ i.val = 5 := by omega
      rcases e with e|e
      · exact Or.inl (Fin.ext e)
      · exact Or.inr (Fin.ext e)
    rcases ih with rfl|rfl <;> cases b
    · exact A263979EndpointRuntime.endpointCert28
    · exact A263979EndpointRuntime.endpointCert29
    · exact A263979EndpointRuntime.endpointCert30
    · exact A263979EndpointRuntime.endpointCert31
  simpa [A263979Hecke.thetaUpper,A263979Hecke.harmonicTheta,
    A263979Hecke.thetaGeneratorTerm,A263979Known.left,A263979Known.right,
    A263979Known.upperMillis] using A263979Quadrature.sign_at 1 i h
