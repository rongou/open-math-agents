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

def fast32Shells : Fin 61 → Ball := ![⟨0,0,0⟩,⟨-1115873471530615749230041483031107498407018655191348167349039488,15307877158622765016182633844126463443684628097286034695135341996,39851282932⟩,⟨1020271224197726733281414224197436534999723998743289986977344576,10642695775674390833366991094087948266201039490506972185644474304,24891945728⟩,⟨0,0,0⟩,⟨121738224503929109503260636887040410628643114126224948632794112,270593369738447990874069742087665603082882528333764684388122624,20210812928⟩,⟨-26145498182435100686607163719867528464664858849884588520201128,-41574573793966030224978355314531713012199721367178328830939392,143262386672⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨8982403639663654078289460355721110222365975473279846023168,7793197444182718622554063139028814004832790060062646665216,12831817728⟩,⟨603117814511958209040648313382260691101702881701958781104,455793018525810561585846446771786802876650171448489914988,32494585968⟩,⟨-64287076451405419842951782761365148838777394670906281984,-43071845590158978041127091586048538500655722462157438080,97666034688⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-126774154101585213900434880054301268151526939836600,-63531423474334127046731617938653709922227392169224,6759535664⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1205236983421580125134168613509608178614442131456,483236091412475886345608493754293868351308169216,10122952704⟩,⟨-47970216247037768725742477447237262776265735704,-18035389524462171285838532889890903506051499512,13868812768⟩,⟨3276656423486491246586669964173891685937150464,1159759018782715587839422266212149802392582848,24742843200⟩,⟨0,0,0⟩,⟨-14375431905690977180482438660322185101139968,-4555101088370527948757863699314018150678528,70793183232⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨4731202884586854171085593510953309292,1188465237710319355758467041091602056,587691189228⟩,⟨-2093243478290160113501389540474880,-504908832949827932247026602853632,5394899200⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-28058979132505888069730012076576,-6047006827607889419713213800096,1290255370240⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1535111551410432541055778816,298991629701596206935834624,8657043456⟩,⟨0,0,0⟩,⟨-2614029802795083232483456,-478439993576065174118784,11670036736⟩,⟨0,0,0⟩,⟨7651699034959198983168,1320861207308320078848,22332174336⟩,⟨177482385033933772304,29790905284740836264,11533284432⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-61877842277007360,-9591262404870144,68850450432⟩,⟨2163026591074160,326933867866856,78399426864⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-11728338624,-1963943496,194485728456⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,250446014644⟩,⟨0,0,557793350400⟩,⟨0,0,0⟩,⟨0,0,5195255808⟩,⟨0,0,494808653616⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1436310115712⟩,⟨0,0,0⟩,⟨0,0,0⟩]

end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell0 : weightedShellBall 1 19091 0 = fast32Shells 0 := by decide +kernel

private def fast32Blocks1 : Fin 12 → Ball := ![⟨4664647179929343476325858453119674176448720556670004775226490496,3211233341480730052489000900109052300740637531633597205607533888,2260⟩,⟨-2900846216172107345354738569138947502059589584853656256483664180,-2564764688638675449296404641709739815178543522930117702941985044,2047⟩,⟨-1093480940015929496402468075092722761224722972887559735939187280,3462403731137626522655997798959971507964159015411747306999851429,2444⟩,⟨-832137051437370702512755523342950470775864264461370518867562409,-372929492997288269023553072069579434776320946035487102567024726,739⟩,⟨-115891604046485748253719131707578235753859375311562339073303058,91784078795375068674734900831540237458994568467749569828719680,3752⟩,⟨-1252083899610076242025066693591495660339035517218734951168929,-761166089115561727175566857416471886178417656908091981106147,9261⟩,⟨-7652149896747491839499888609572129277395885410713902421970,3486063344219645169762134170777167108429998640460851430304,122009⟩,⟨-90596004636034234920362875090082375875397291897834456,-96305451589724520187967041540745208477749520628919435,348577⟩,⟨-1292739788701451028523395021489997139542647867972,122217612962484189645473470248125695493418707106,7547010⟩,⟨-21641659612910426995323593753254975142,-62662605843674303657200501647480691344,19853570⟩,⟨-2051291730354932930045764972,-827121017015157297322680212,2895704648⟩,⟨0,0,7039224416⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell1Block0 : fourCells 1 19091 1 0 = fast32Blocks1 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell1Block1 : fourCells 1 19091 1 1 = fast32Blocks1 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell1Block2 : fourCells 1 19091 1 2 = fast32Blocks1 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell1Block3 : fourCells 1 19091 1 3 = fast32Blocks1 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell1Block4 : fourCells 1 19091 1 4 = fast32Blocks1 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell1Block5 : fourCells 1 19091 1 5 = fast32Blocks1 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell1Block6 : fourCells 1 19091 1 6 = fast32Blocks1 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell1Block7 : fourCells 1 19091 1 7 = fast32Blocks1 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell1Block8 : fourCells 1 19091 1 8 = fast32Blocks1 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell1Block9 : fourCells 1 19091 1 9 = fast32Blocks1 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell1Block10 : fourCells 1 19091 1 10 = fast32Blocks1 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell1Block11 : fourCells 1 19091 1 11 = fast32Blocks1 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell1 : weightedShellBall 1 19091 1 = fast32Shells 1 := by
  apply shell_from_blocks 1 19091 1 fast32Blocks1 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast32Shell1Block0
  · exact fast32Shell1Block1
  · exact fast32Shell1Block2
  · exact fast32Shell1Block3
  · exact fast32Shell1Block4
  · exact fast32Shell1Block5
  · exact fast32Shell1Block6
  · exact fast32Shell1Block7
  · exact fast32Shell1Block8
  · exact fast32Shell1Block9
  · exact fast32Shell1Block10
  · exact fast32Shell1Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast32Blocks2 : Fin 12 → Ball := ![⟨56618678863720378855253389790502427433606351628353139912258567,150147288805716150197772464017814774125807988820916621111279572,125⟩,⟨-39094637201828468490202015143051902683023448312511918191998743,9782044921321559902513343494792427179767744642441775100147933,93⟩,⟨-1517843608971730061859764190053510208526390260754702220636020,6354687339789666680716682316024536021744002258311622800869601,283⟩,⟨-64289611382992139553772574900548881266704666624883982785068,7770259735250251090596638451207569627792241681017720950111,569⟩,⟨-170557669393355036546779566788373162699907891731488835809,330169219647914301120029365894378182580241846705812842265,5332⟩,⟨-5778273035605811511838591403582978033087261337956337,-869957741453481468807939962473979055939633966324818,13660⟩,⟨-41565473379874151377965720984691071082882705556,39566418512402832779638664795894599003602428707,374991⟩,⟨-2463854761965099396014886943812460143,-1585349487319245383774032770434850760,1018949⟩,⟨-93853062261160709948359882,27315700769347098653352300,112258868⟩,⟨0,0,275263782⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell2Block0 : fourCells 1 19091 2 0 = fast32Blocks2 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell2Block1 : fourCells 1 19091 2 1 = fast32Blocks2 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell2Block2 : fourCells 1 19091 2 2 = fast32Blocks2 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell2Block3 : fourCells 1 19091 2 3 = fast32Blocks2 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell2Block4 : fourCells 1 19091 2 4 = fast32Blocks2 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell2Block5 : fourCells 1 19091 2 5 = fast32Blocks2 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell2Block6 : fourCells 1 19091 2 6 = fast32Blocks2 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell2Block7 : fourCells 1 19091 2 7 = fast32Blocks2 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell2Block8 : fourCells 1 19091 2 8 = fast32Blocks2 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell2Block9 : fourCells 1 19091 2 9 = fast32Blocks2 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell2Block10 : fourCells 1 19091 2 10 = fast32Blocks2 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell2Block11 : fourCells 1 19091 2 11 = fast32Blocks2 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell2 : weightedShellBall 1 19091 2 = fast32Shells 2 := by
  apply shell_from_blocks 1 19091 2 fast32Blocks2 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast32Shell2Block0
  · exact fast32Shell2Block1
  · exact fast32Shell2Block2
  · exact fast32Shell2Block3
  · exact fast32Shell2Block4
  · exact fast32Shell2Block5
  · exact fast32Shell2Block6
  · exact fast32Shell2Block7
  · exact fast32Shell2Block8
  · exact fast32Shell2Block9
  · exact fast32Shell2Block10
  · exact fast32Shell2Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell3 : weightedShellBall 1 19091 3 = fast32Shells 3 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast32Blocks4 : Fin 12 → Ball := ![⟨120902757011509613867300574296725943075590008862554375610465,262208738567119454677004955577986641486583980936487847387392,74⟩,⟨-2020868497712670205794518212920182090699627070706184224276,2026470054649902104589142641511093497251791203583407472295,85⟩,⟨3096577806079212055807411854551804998209176972993571829,16128885772598121895814821614637832767474873982541166293,361⟩,⟨-224484389109137385089290758831736427519390770801719,127658651122065737759578103721794167848858518965685,787⟩,⟨-362765146383795666729954390324130183555670500,2510062403069456711776092365420491487191384579,15983⟩,⟨-128900702420485471976279841914405618,12250083684366710318057005493331636,39553⟩,⟨-2513755571900513392680968,3513154315664537074889896,5548592⟩,⟨0,0,14131687⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell4Block0 : fourCells 1 19091 4 0 = fast32Blocks4 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell4Block1 : fourCells 1 19091 4 1 = fast32Blocks4 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell4Block2 : fourCells 1 19091 4 2 = fast32Blocks4 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell4Block3 : fourCells 1 19091 4 3 = fast32Blocks4 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell4Block4 : fourCells 1 19091 4 4 = fast32Blocks4 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell4Block5 : fourCells 1 19091 4 5 = fast32Blocks4 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell4Block6 : fourCells 1 19091 4 6 = fast32Blocks4 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell4Block7 : fourCells 1 19091 4 7 = fast32Blocks4 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell4Block8 : fourCells 1 19091 4 8 = fast32Blocks4 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell4Block9 : fourCells 1 19091 4 9 = fast32Blocks4 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell4Block10 : fourCells 1 19091 4 10 = fast32Blocks4 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell4Block11 : fourCells 1 19091 4 11 = fast32Blocks4 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell4 : weightedShellBall 1 19091 4 = fast32Shells 4 := by
  apply shell_from_blocks 1 19091 4 fast32Blocks4 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast32Shell4Block0
  · exact fast32Shell4Block1
  · exact fast32Shell4Block2
  · exact fast32Shell4Block3
  · exact fast32Shell4Block4
  · exact fast32Shell4Block5
  · exact fast32Shell4Block6
  · exact fast32Shell4Block7
  · exact fast32Shell4Block8
  · exact fast32Shell4Block9
  · exact fast32Shell4Block10
  · exact fast32Shell4Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast32Blocks5 : Fin 12 → Ball := ![⟨6214996261703263745198551144199935402342897951923754486726,9843002988869896720475165725400604548389889734780155676736,75⟩,⟨-13510402478721272292866095568714340604256062433722606722,18114114887948210530648584514604235752623943803753065336,88⟩,⟨8017078593561592523109381296326410198269805995049827,24687970021989548413764657714508360880286700325481356,432⟩,⟨-13975529591060414374201589098244663392243843215,9806275577307268767545183403875248367205893192,971⟩,⟨-493683863213660123875364421929125274872,7136575499764678299228033929308846981332,30014⟩,⟨-668847693053904308628745138,98246733700941308468494281,73171⟩,⟨-23108963478323,35080942897079,23544305⟩,⟨0,0,10331586⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell5Block0 : fourCells 1 19091 5 0 = fast32Blocks5 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell5Block1 : fourCells 1 19091 5 1 = fast32Blocks5 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell5Block2 : fourCells 1 19091 5 2 = fast32Blocks5 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell5Block3 : fourCells 1 19091 5 3 = fast32Blocks5 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell5Block4 : fourCells 1 19091 5 4 = fast32Blocks5 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell5Block5 : fourCells 1 19091 5 5 = fast32Blocks5 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell5Block6 : fourCells 1 19091 5 6 = fast32Blocks5 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell5Block7 : fourCells 1 19091 5 7 = fast32Blocks5 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell5Block8 : fourCells 1 19091 5 8 = fast32Blocks5 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell5Block9 : fourCells 1 19091 5 9 = fast32Blocks5 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell5Block10 : fourCells 1 19091 5 10 = fast32Blocks5 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell5Block11 : fourCells 1 19091 5 11 = fast32Blocks5 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell5 : weightedShellBall 1 19091 5 = fast32Shells 5 := by
  apply shell_from_blocks 1 19091 5 fast32Blocks5 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast32Shell5Block0
  · exact fast32Shell5Block1
  · exact fast32Shell5Block2
  · exact fast32Shell5Block3
  · exact fast32Shell5Block4
  · exact fast32Shell5Block5
  · exact fast32Shell5Block6
  · exact fast32Shell5Block7
  · exact fast32Shell5Block8
  · exact fast32Shell5Block9
  · exact fast32Shell5Block10
  · exact fast32Shell5Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell6 : weightedShellBall 1 19091 6 = fast32Shells 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell7 : weightedShellBall 1 19091 7 = fast32Shells 7 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast32Blocks8 : Fin 12 → Ball := ![⟨548246719340714583288181118867619176743235626282546621,475648455723945689858477133870461688601199815881320751,79⟩,⟨-4309749255208290552221904000163990665584378920771,10567871745637671455092491098763431666214840177636,97⟩,⟨55980449120860855891781526840588151030446538,97101557143492364634230297236084187533948048,865⟩,⟨-4142807315790666218706351673499575,3947426767007670961652844880727491,2077⟩,⟨8670471127716434730289,190715806554533303196598,233900⟩,⟨0,0,546174⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell8Block0 : fourCells 1 19091 8 0 = fast32Blocks8 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell8Block1 : fourCells 1 19091 8 1 = fast32Blocks8 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell8Block2 : fourCells 1 19091 8 2 = fast32Blocks8 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell8Block3 : fourCells 1 19091 8 3 = fast32Blocks8 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell8Block4 : fourCells 1 19091 8 4 = fast32Blocks8 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell8Block5 : fourCells 1 19091 8 5 = fast32Blocks8 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell8Block6 : fourCells 1 19091 8 6 = fast32Blocks8 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell8Block7 : fourCells 1 19091 8 7 = fast32Blocks8 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell8Block8 : fourCells 1 19091 8 8 = fast32Blocks8 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell8Block9 : fourCells 1 19091 8 9 = fast32Blocks8 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell8Block10 : fourCells 1 19091 8 10 = fast32Blocks8 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell8Block11 : fourCells 1 19091 8 11 = fast32Blocks8 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell8 : weightedShellBall 1 19091 8 = fast32Shells 8 := by
  apply shell_from_blocks 1 19091 8 fast32Blocks8 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast32Shell8Block0
  · exact fast32Shell8Block1
  · exact fast32Shell8Block2
  · exact fast32Shell8Block3
  · exact fast32Shell8Block4
  · exact fast32Shell8Block5
  · exact fast32Shell8Block6
  · exact fast32Shell8Block7
  · exact fast32Shell8Block8
  · exact fast32Shell8Block9
  · exact fast32Shell8Block10
  · exact fast32Shell8Block11

private def fast32Blocks9 : Fin 12 → Ball := ![⟨22981199981151837521193831843309174091965165485648114,17367425992794167855711242718374583799234038440181281,82⟩,⟨-30399177670986608187053393920979346791795900362,87287256760520951540041498474499811198530644264,103⟩,⟨100144128448035671798369317786841921818168,158283694128208941141463900451115394386714,1139⟩,⟨-289462541975956382116833258829,291897971409342250545515994437,2773⟩,⟨39530585176195225,590422366386758931,479257⟩,⟨0,0,754818⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell9Block0 : fourCells 1 19091 9 0 = fast32Blocks9 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell9Block1 : fourCells 1 19091 9 1 = fast32Blocks9 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell9Block2 : fourCells 1 19091 9 2 = fast32Blocks9 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell9Block3 : fourCells 1 19091 9 3 = fast32Blocks9 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell9Block4 : fourCells 1 19091 9 4 = fast32Blocks9 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell9Block5 : fourCells 1 19091 9 5 = fast32Blocks9 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell9Block6 : fourCells 1 19091 9 6 = fast32Blocks9 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell9Block7 : fourCells 1 19091 9 7 = fast32Blocks9 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell9Block8 : fourCells 1 19091 9 8 = fast32Blocks9 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell9Block9 : fourCells 1 19091 9 9 = fast32Blocks9 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell9Block10 : fourCells 1 19091 9 10 = fast32Blocks9 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell9Block11 : fourCells 1 19091 9 11 = fast32Blocks9 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell9 : weightedShellBall 1 19091 9 = fast32Shells 9 := by
  apply shell_from_blocks 1 19091 9 fast32Blocks9 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast32Shell9Block0
  · exact fast32Shell9Block1
  · exact fast32Shell9Block2
  · exact fast32Shell9Block3
  · exact fast32Shell9Block4
  · exact fast32Shell9Block5
  · exact fast32Shell9Block6
  · exact fast32Shell9Block7
  · exact fast32Shell9Block8
  · exact fast32Shell9Block9
  · exact fast32Shell9Block10
  · exact fast32Shell9Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast32Blocks10 : Fin 12 → Ball := ![⟨953022579527364064909973219128942534507088286806599,638516912572779206927193543318393336846245578343924,85⟩,⟨-217522599131070264594120843580123615812306353,722480312378737098717647219437193410039167331,104⟩,⟨177841346365025186198474042121615779485,261385770822334075658174543627713771897,1527⟩,⟨-20548822617604215919905841,21687389785829236394472561,3749⟩,⟨155787626974,1849973932342,992552⟩,⟨0,0,449831⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell10Block0 : fourCells 1 19091 10 0 = fast32Blocks10 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell10Block1 : fourCells 1 19091 10 1 = fast32Blocks10 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell10Block2 : fourCells 1 19091 10 2 = fast32Blocks10 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell10Block3 : fourCells 1 19091 10 3 = fast32Blocks10 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell10Block4 : fourCells 1 19091 10 4 = fast32Blocks10 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell10Block5 : fourCells 1 19091 10 5 = fast32Blocks10 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell10Block6 : fourCells 1 19091 10 6 = fast32Blocks10 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell10Block7 : fourCells 1 19091 10 7 = fast32Blocks10 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell10Block8 : fourCells 1 19091 10 8 = fast32Blocks10 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell10Block9 : fourCells 1 19091 10 9 = fast32Blocks10 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell10Block10 : fourCells 1 19091 10 10 = fast32Blocks10 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell10Block11 : fourCells 1 19091 10 11 = fast32Blocks10 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell10 : weightedShellBall 1 19091 10 = fast32Shells 10 := by
  apply shell_from_blocks 1 19091 10 fast32Blocks10 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast32Shell10Block0
  · exact fast32Shell10Block1
  · exact fast32Shell10Block2
  · exact fast32Shell10Block3
  · exact fast32Shell10Block4
  · exact fast32Shell10Block5
  · exact fast32Shell10Block6
  · exact fast32Shell10Block7
  · exact fast32Shell10Block8
  · exact fast32Shell10Block9
  · exact fast32Shell10Block10
  · exact fast32Shell10Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell11 : weightedShellBall 1 19091 11 = fast32Shells 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell12 : weightedShellBall 1 19091 12 = fast32Shells 12 := by decide +kernel

private def fast32Blocks13 : Fin 12 → Ball := ![⟨66304473987898448685057272108428388133752615120,33227731524236564935646669127934225763107168813,95⟩,⟨-85395722735720946253380475609751224485,418406805699982877212662054801272601226,125⟩,⟨986037565386741461544232950916,1250736362623134730119816078554,3974⟩,⟨-7880197239126,9149605088734,9813⟩,⟨0,0,3521315⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell13Block0 : fourCells 1 19091 13 0 = fast32Blocks13 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell13Block1 : fourCells 1 19091 13 1 = fast32Blocks13 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell13Block2 : fourCells 1 19091 13 2 = fast32Blocks13 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell13Block3 : fourCells 1 19091 13 3 = fast32Blocks13 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell13Block4 : fourCells 1 19091 13 4 = fast32Blocks13 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell13Block5 : fourCells 1 19091 13 5 = fast32Blocks13 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell13Block6 : fourCells 1 19091 13 6 = fast32Blocks13 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell13Block7 : fourCells 1 19091 13 7 = fast32Blocks13 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell13Block8 : fourCells 1 19091 13 8 = fast32Blocks13 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell13Block9 : fourCells 1 19091 13 9 = fast32Blocks13 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell13Block10 : fourCells 1 19091 13 10 = fast32Blocks13 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell13Block11 : fourCells 1 19091 13 11 = fast32Blocks13 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell13 : weightedShellBall 1 19091 13 = fast32Shells 13 := by
  apply shell_from_blocks 1 19091 13 fast32Blocks13 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast32Shell13Block0
  · exact fast32Shell13Block1
  · exact fast32Shell13Block2
  · exact fast32Shell13Block3
  · exact fast32Shell13Block4
  · exact fast32Shell13Block5
  · exact fast32Shell13Block6
  · exact fast32Shell13Block7
  · exact fast32Shell13Block8
  · exact fast32Shell13Block9
  · exact fast32Shell13Block10
  · exact fast32Shell13Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell14 : weightedShellBall 1 19091 14 = fast32Shells 14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell15 : weightedShellBall 1 19091 15 = fast32Shells 15 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast32Blocks16 : Fin 12 → Ball := ![⟨4597614225124476179713279705852531784745638,1843399396312173577270779096852936344463321,112⟩,⟨-36051019752633395751595081400781,250310730376674068630474544942712,158⟩,⟨5512036111863050280792,6387829367868820796406,11130⟩,⟨0,0,27216⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell16Block0 : fourCells 1 19091 16 0 = fast32Blocks16 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell16Block1 : fourCells 1 19091 16 1 = fast32Blocks16 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell16Block2 : fourCells 1 19091 16 2 = fast32Blocks16 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell16Block3 : fourCells 1 19091 16 3 = fast32Blocks16 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell16Block4 : fourCells 1 19091 16 4 = fast32Blocks16 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell16Block5 : fourCells 1 19091 16 5 = fast32Blocks16 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell16Block6 : fourCells 1 19091 16 6 = fast32Blocks16 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell16Block7 : fourCells 1 19091 16 7 = fast32Blocks16 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell16Block8 : fourCells 1 19091 16 8 = fast32Blocks16 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell16Block9 : fourCells 1 19091 16 9 = fast32Blocks16 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell16Block10 : fourCells 1 19091 16 10 = fast32Blocks16 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell16Block11 : fourCells 1 19091 16 11 = fast32Blocks16 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell16 : weightedShellBall 1 19091 16 = fast32Shells 16 := by
  apply shell_from_blocks 1 19091 16 fast32Blocks16 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast32Shell16Block0
  · exact fast32Shell16Block1
  · exact fast32Shell16Block2
  · exact fast32Shell16Block3
  · exact fast32Shell16Block4
  · exact fast32Shell16Block5
  · exact fast32Shell16Block6
  · exact fast32Shell16Block7
  · exact fast32Shell16Block8
  · exact fast32Shell16Block9
  · exact fast32Shell16Block10
  · exact fast32Shell16Block11

private def fast32Blocks17 : Fin 12 → Ball := ![⟨189282396252671457657333903486451393600398,71164610325153310424941444937754257812713,120⟩,⟨-273304599551184185871454393985,2122531954220285102246520800128,172⟩,⟨9814583212410521584,11116679793499560600,15852⟩,⟨0,0,38580⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell17Block0 : fourCells 1 19091 17 0 = fast32Blocks17 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell17Block1 : fourCells 1 19091 17 1 = fast32Blocks17 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell17Block2 : fourCells 1 19091 17 2 = fast32Blocks17 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell17Block3 : fourCells 1 19091 17 3 = fast32Blocks17 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell17Block4 : fourCells 1 19091 17 4 = fast32Blocks17 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell17Block5 : fourCells 1 19091 17 5 = fast32Blocks17 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell17Block6 : fourCells 1 19091 17 6 = fast32Blocks17 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell17Block7 : fourCells 1 19091 17 7 = fast32Blocks17 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell17Block8 : fourCells 1 19091 17 8 = fast32Blocks17 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell17Block9 : fourCells 1 19091 17 9 = fast32Blocks17 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell17Block10 : fourCells 1 19091 17 10 = fast32Blocks17 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell17Block11 : fourCells 1 19091 17 11 = fast32Blocks17 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell17 : weightedShellBall 1 19091 17 = fast32Shells 17 := by
  apply shell_from_blocks 1 19091 17 fast32Blocks17 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast32Shell17Block0
  · exact fast32Shell17Block1
  · exact fast32Shell17Block2
  · exact fast32Shell17Block3
  · exact fast32Shell17Block4
  · exact fast32Shell17Block5
  · exact fast32Shell17Block6
  · exact fast32Shell17Block7
  · exact fast32Shell17Block8
  · exact fast32Shell17Block9
  · exact fast32Shell17Block10
  · exact fast32Shell17Block11

private def fast32Blocks18 : Fin 12 → Ball := ![⟨7803346535130325955999305666934278055321,2761962302752860275151632563538080834914,130⟩,⟨-2079388720445228021892130130,18048284517754029433734502063,190⟩,⟨17505031686257825,19428909733308410,22667⟩,⟨0,0,35938⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell18Block0 : fourCells 1 19091 18 0 = fast32Blocks18 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell18Block1 : fourCells 1 19091 18 1 = fast32Blocks18 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell18Block2 : fourCells 1 19091 18 2 = fast32Blocks18 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell18Block3 : fourCells 1 19091 18 3 = fast32Blocks18 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell18Block4 : fourCells 1 19091 18 4 = fast32Blocks18 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell18Block5 : fourCells 1 19091 18 5 = fast32Blocks18 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell18Block6 : fourCells 1 19091 18 6 = fast32Blocks18 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell18Block7 : fourCells 1 19091 18 7 = fast32Blocks18 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell18Block8 : fourCells 1 19091 18 8 = fast32Blocks18 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell18Block9 : fourCells 1 19091 18 9 = fast32Blocks18 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell18Block10 : fourCells 1 19091 18 10 = fast32Blocks18 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell18Block11 : fourCells 1 19091 18 11 = fast32Blocks18 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell18 : weightedShellBall 1 19091 18 = fast32Shells 18 := by
  apply shell_from_blocks 1 19091 18 fast32Blocks18 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast32Shell18Block0
  · exact fast32Shell18Block1
  · exact fast32Shell18Block2
  · exact fast32Shell18Block3
  · exact fast32Shell18Block4
  · exact fast32Shell18Block5
  · exact fast32Shell18Block6
  · exact fast32Shell18Block7
  · exact fast32Shell18Block8
  · exact fast32Shell18Block9
  · exact fast32Shell18Block10
  · exact fast32Shell18Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell19 : weightedShellBall 1 19091 19 = fast32Shells 19 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast32Blocks20 : Fin 12 → Ball := ![⟨13319267286908418101823252337416060538,4220437292799295937103399508778634694,153⟩,⟨-121230082378100943992854,1314783920178485165100178,237⟩,⟨55957613424,60004411096,46761⟩,⟨0,0,18441⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell20Block0 : fourCells 1 19091 20 0 = fast32Blocks20 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell20Block1 : fourCells 1 19091 20 1 = fast32Blocks20 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell20Block2 : fourCells 1 19091 20 2 = fast32Blocks20 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell20Block3 : fourCells 1 19091 20 3 = fast32Blocks20 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell20Block4 : fourCells 1 19091 20 4 = fast32Blocks20 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell20Block5 : fourCells 1 19091 20 5 = fast32Blocks20 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell20Block6 : fourCells 1 19091 20 6 = fast32Blocks20 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell20Block7 : fourCells 1 19091 20 7 = fast32Blocks20 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell20Block8 : fourCells 1 19091 20 8 = fast32Blocks20 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell20Block9 : fourCells 1 19091 20 9 = fast32Blocks20 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell20Block10 : fourCells 1 19091 20 10 = fast32Blocks20 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell20Block11 : fourCells 1 19091 20 11 = fast32Blocks20 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell20 : weightedShellBall 1 19091 20 = fast32Shells 20 := by
  apply shell_from_blocks 1 19091 20 fast32Blocks20 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast32Shell20Block0
  · exact fast32Shell20Block1
  · exact fast32Shell20Block2
  · exact fast32Shell20Block3
  · exact fast32Shell20Block4
  · exact fast32Shell20Block5
  · exact fast32Shell20Block6
  · exact fast32Shell20Block7
  · exact fast32Shell20Block8
  · exact fast32Shell20Block9
  · exact fast32Shell20Block10
  · exact fast32Shell20Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell21 : weightedShellBall 1 19091 21 = fast32Shells 21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell22 : weightedShellBall 1 19091 22 = fast32Shells 22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell23 : weightedShellBall 1 19091 23 = fast32Shells 23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell24 : weightedShellBall 1 19091 24 = fast32Shells 24 := by decide +kernel

private def fast32Blocks25 : Fin 12 → Ball := ![⟨1642115091187747098093309787240,412494824213518972872561666479,266⟩,⟨-3139466996287,61711539426375,449⟩,⟨0,0,203262⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell25Block0 : fourCells 1 19091 25 0 = fast32Blocks25 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell25Block1 : fourCells 1 19091 25 1 = fast32Blocks25 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell25Block2 : fourCells 1 19091 25 2 = fast32Blocks25 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell25Block3 : fourCells 1 19091 25 3 = fast32Blocks25 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell25Block4 : fourCells 1 19091 25 4 = fast32Blocks25 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell25Block5 : fourCells 1 19091 25 5 = fast32Blocks25 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell25Block6 : fourCells 1 19091 25 6 = fast32Blocks25 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell25Block7 : fourCells 1 19091 25 7 = fast32Blocks25 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell25Block8 : fourCells 1 19091 25 8 = fast32Blocks25 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell25Block9 : fourCells 1 19091 25 9 = fast32Blocks25 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell25Block10 : fourCells 1 19091 25 10 = fast32Blocks25 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell25Block11 : fourCells 1 19091 25 11 = fast32Blocks25 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell25 : weightedShellBall 1 19091 25 = fast32Shells 25 := by
  apply shell_from_blocks 1 19091 25 fast32Blocks25 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast32Shell25Block0
  · exact fast32Shell25Block1
  · exact fast32Shell25Block2
  · exact fast32Shell25Block3
  · exact fast32Shell25Block4
  · exact fast32Shell25Block5
  · exact fast32Shell25Block6
  · exact fast32Shell25Block7
  · exact fast32Shell25Block8
  · exact fast32Shell25Block9
  · exact fast32Shell25Block10
  · exact fast32Shell25Block11

private def fast32Blocks26 : Fin 12 → Ball := ![⟨68424538385530861474487783170,16504603587533600808627277316,303⟩,⟨-23736294530,533129606930,519⟩,⟨0,0,175528⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell26Block0 : fourCells 1 19091 26 0 = fast32Blocks26 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell26Block1 : fourCells 1 19091 26 1 = fast32Blocks26 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell26Block2 : fourCells 1 19091 26 2 = fast32Blocks26 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell26Block3 : fourCells 1 19091 26 3 = fast32Blocks26 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell26Block4 : fourCells 1 19091 26 4 = fast32Blocks26 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell26Block5 : fourCells 1 19091 26 5 = fast32Blocks26 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell26Block6 : fourCells 1 19091 26 6 = fast32Blocks26 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell26Block7 : fourCells 1 19091 26 7 = fast32Blocks26 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell26Block8 : fourCells 1 19091 26 8 = fast32Blocks26 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell26Block9 : fourCells 1 19091 26 9 = fast32Blocks26 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell26Block10 : fourCells 1 19091 26 10 = fast32Blocks26 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell26Block11 : fourCells 1 19091 26 11 = fast32Blocks26 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell26 : weightedShellBall 1 19091 26 = fast32Shells 26 := by
  apply shell_from_blocks 1 19091 26 fast32Blocks26 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast32Shell26Block0
  · exact fast32Shell26Block1
  · exact fast32Shell26Block2
  · exact fast32Shell26Block3
  · exact fast32Shell26Block4
  · exact fast32Shell26Block5
  · exact fast32Shell26Block6
  · exact fast32Shell26Block7
  · exact fast32Shell26Block8
  · exact fast32Shell26Block9
  · exact fast32Shell26Block10
  · exact fast32Shell26Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell27 : weightedShellBall 1 19091 27 = fast32Shells 27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell28 : weightedShellBall 1 19091 28 = fast32Shells 28 := by decide +kernel

private def fast32Blocks29 : Fin 12 → Ball := ![⟨4982636342481501435141125,1073810841092492427708636,463⟩,⟨-9737,346512,819⟩,⟨0,0,227838⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell29Block0 : fourCells 1 19091 29 0 = fast32Blocks29 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell29Block1 : fourCells 1 19091 29 1 = fast32Blocks29 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell29Block2 : fourCells 1 19091 29 2 = fast32Blocks29 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell29Block3 : fourCells 1 19091 29 3 = fast32Blocks29 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell29Block4 : fourCells 1 19091 29 4 = fast32Blocks29 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell29Block5 : fourCells 1 19091 29 5 = fast32Blocks29 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell29Block6 : fourCells 1 19091 29 6 = fast32Blocks29 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell29Block7 : fourCells 1 19091 29 7 = fast32Blocks29 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell29Block8 : fourCells 1 19091 29 8 = fast32Blocks29 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell29Block9 : fourCells 1 19091 29 9 = fast32Blocks29 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell29Block10 : fourCells 1 19091 29 10 = fast32Blocks29 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell29Block11 : fourCells 1 19091 29 11 = fast32Blocks29 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell29 : weightedShellBall 1 19091 29 = fast32Shells 29 := by
  apply shell_from_blocks 1 19091 29 fast32Blocks29 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast32Shell29Block0
  · exact fast32Shell29Block1
  · exact fast32Shell29Block2
  · exact fast32Shell29Block3
  · exact fast32Shell29Block4
  · exact fast32Shell29Block5
  · exact fast32Shell29Block6
  · exact fast32Shell29Block7
  · exact fast32Shell29Block8
  · exact fast32Shell29Block9
  · exact fast32Shell29Block10
  · exact fast32Shell29Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell30 : weightedShellBall 1 19091 30 = fast32Shells 30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell31 : weightedShellBall 1 19091 31 = fast32Shells 31 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast32Blocks32 : Fin 12 → Ball := ![⟨365999114849670539154,71285159516715099081,735⟩,⟨0,0,1329⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell32Block0 : fourCells 1 19091 32 0 = fast32Blocks32 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell32Block1 : fourCells 1 19091 32 1 = fast32Blocks32 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell32Block2 : fourCells 1 19091 32 2 = fast32Blocks32 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell32Block3 : fourCells 1 19091 32 3 = fast32Blocks32 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell32Block4 : fourCells 1 19091 32 4 = fast32Blocks32 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell32Block5 : fourCells 1 19091 32 5 = fast32Blocks32 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell32Block6 : fourCells 1 19091 32 6 = fast32Blocks32 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell32Block7 : fourCells 1 19091 32 7 = fast32Blocks32 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell32Block8 : fourCells 1 19091 32 8 = fast32Blocks32 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell32Block9 : fourCells 1 19091 32 9 = fast32Blocks32 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell32Block10 : fourCells 1 19091 32 10 = fast32Blocks32 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell32Block11 : fourCells 1 19091 32 11 = fast32Blocks32 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell32 : weightedShellBall 1 19091 32 = fast32Shells 32 := by
  apply shell_from_blocks 1 19091 32 fast32Blocks32 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast32Shell32Block0
  · exact fast32Shell32Block1
  · exact fast32Shell32Block2
  · exact fast32Shell32Block3
  · exact fast32Shell32Block4
  · exact fast32Shell32Block5
  · exact fast32Shell32Block6
  · exact fast32Shell32Block7
  · exact fast32Shell32Block8
  · exact fast32Shell32Block9
  · exact fast32Shell32Block10
  · exact fast32Shell32Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell33 : weightedShellBall 1 19091 33 = fast32Shells 33 := by decide +kernel

private def fast32Blocks34 : Fin 12 → Ball := ![⟨644657591285602063,117990228536664957,1021⟩,⟨0,0,1857⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell34Block0 : fourCells 1 19091 34 0 = fast32Blocks34 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell34Block1 : fourCells 1 19091 34 1 = fast32Blocks34 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell34Block2 : fourCells 1 19091 34 2 = fast32Blocks34 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell34Block3 : fourCells 1 19091 34 3 = fast32Blocks34 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell34Block4 : fourCells 1 19091 34 4 = fast32Blocks34 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell34Block5 : fourCells 1 19091 34 5 = fast32Blocks34 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell34Block6 : fourCells 1 19091 34 6 = fast32Blocks34 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell34Block7 : fourCells 1 19091 34 7 = fast32Blocks34 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell34Block8 : fourCells 1 19091 34 8 = fast32Blocks34 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell34Block9 : fourCells 1 19091 34 9 = fast32Blocks34 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell34Block10 : fourCells 1 19091 34 10 = fast32Blocks34 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell34Block11 : fourCells 1 19091 34 11 = fast32Blocks34 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell34 : weightedShellBall 1 19091 34 = fast32Shells 34 := by
  apply shell_from_blocks 1 19091 34 fast32Blocks34 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast32Shell34Block0
  · exact fast32Shell34Block1
  · exact fast32Shell34Block2
  · exact fast32Shell34Block3
  · exact fast32Shell34Block4
  · exact fast32Shell34Block5
  · exact fast32Shell34Block6
  · exact fast32Shell34Block7
  · exact fast32Shell34Block8
  · exact fast32Shell34Block9
  · exact fast32Shell34Block10
  · exact fast32Shell34Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell35 : weightedShellBall 1 19091 35 = fast32Shells 35 := by decide +kernel

private def fast32Blocks36 : Fin 12 → Ball := ![⟨1138906011100037,196601664801407,1426⟩,⟨0,0,1898⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell36Block0 : fourCells 1 19091 36 0 = fast32Blocks36 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell36Block1 : fourCells 1 19091 36 1 = fast32Blocks36 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell36Block2 : fourCells 1 19091 36 2 = fast32Blocks36 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell36Block3 : fourCells 1 19091 36 3 = fast32Blocks36 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell36Block4 : fourCells 1 19091 36 4 = fast32Blocks36 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell36Block5 : fourCells 1 19091 36 5 = fast32Blocks36 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell36Block6 : fourCells 1 19091 36 6 = fast32Blocks36 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell36Block7 : fourCells 1 19091 36 7 = fast32Blocks36 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell36Block8 : fourCells 1 19091 36 8 = fast32Blocks36 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell36Block9 : fourCells 1 19091 36 9 = fast32Blocks36 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell36Block10 : fourCells 1 19091 36 10 = fast32Blocks36 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell36Block11 : fourCells 1 19091 36 11 = fast32Blocks36 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell36 : weightedShellBall 1 19091 36 = fast32Shells 36 := by
  apply shell_from_blocks 1 19091 36 fast32Blocks36 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast32Shell36Block0
  · exact fast32Shell36Block1
  · exact fast32Shell36Block2
  · exact fast32Shell36Block3
  · exact fast32Shell36Block4
  · exact fast32Shell36Block5
  · exact fast32Shell36Block6
  · exact fast32Shell36Block7
  · exact fast32Shell36Block8
  · exact fast32Shell36Block9
  · exact fast32Shell36Block10
  · exact fast32Shell36Block11

private def fast32Blocks37 : Fin 12 → Ball := ![⟨47920447141858,8043578531653,1697⟩,⟨0,0,1417⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell37Block0 : fourCells 1 19091 37 0 = fast32Blocks37 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell37Block1 : fourCells 1 19091 37 1 = fast32Blocks37 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell37Block2 : fourCells 1 19091 37 2 = fast32Blocks37 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell37Block3 : fourCells 1 19091 37 3 = fast32Blocks37 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell37Block4 : fourCells 1 19091 37 4 = fast32Blocks37 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell37Block5 : fourCells 1 19091 37 5 = fast32Blocks37 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell37Block6 : fourCells 1 19091 37 6 = fast32Blocks37 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell37Block7 : fourCells 1 19091 37 7 = fast32Blocks37 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell37Block8 : fourCells 1 19091 37 8 = fast32Blocks37 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell37Block9 : fourCells 1 19091 37 9 = fast32Blocks37 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell37Block10 : fourCells 1 19091 37 10 = fast32Blocks37 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell37Block11 : fourCells 1 19091 37 11 = fast32Blocks37 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell37 : weightedShellBall 1 19091 37 = fast32Shells 37 := by
  apply shell_from_blocks 1 19091 37 fast32Blocks37 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast32Shell37Block0
  · exact fast32Shell37Block1
  · exact fast32Shell37Block2
  · exact fast32Shell37Block3
  · exact fast32Shell37Block4
  · exact fast32Shell37Block5
  · exact fast32Shell37Block6
  · exact fast32Shell37Block7
  · exact fast32Shell37Block8
  · exact fast32Shell37Block9
  · exact fast32Shell37Block10
  · exact fast32Shell37Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell38 : weightedShellBall 1 19091 38 = fast32Shells 38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell39 : weightedShellBall 1 19091 39 = fast32Shells 39 := by decide +kernel

private def fast32Blocks40 : Fin 12 → Ball := ![⟨3583229385,555411954,2865⟩,⟨0,0,1122⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell40Block0 : fourCells 1 19091 40 0 = fast32Blocks40 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell40Block1 : fourCells 1 19091 40 1 = fast32Blocks40 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell40Block2 : fourCells 1 19091 40 2 = fast32Blocks40 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell40Block3 : fourCells 1 19091 40 3 = fast32Blocks40 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell40Block4 : fourCells 1 19091 40 4 = fast32Blocks40 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell40Block5 : fourCells 1 19091 40 5 = fast32Blocks40 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell40Block6 : fourCells 1 19091 40 6 = fast32Blocks40 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell40Block7 : fourCells 1 19091 40 7 = fast32Blocks40 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell40Block8 : fourCells 1 19091 40 8 = fast32Blocks40 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell40Block9 : fourCells 1 19091 40 9 = fast32Blocks40 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell40Block10 : fourCells 1 19091 40 10 = fast32Blocks40 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell40Block11 : fourCells 1 19091 40 11 = fast32Blocks40 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell40 : weightedShellBall 1 19091 40 = fast32Shells 40 := by
  apply shell_from_blocks 1 19091 40 fast32Blocks40 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast32Shell40Block0
  · exact fast32Shell40Block1
  · exact fast32Shell40Block2
  · exact fast32Shell40Block3
  · exact fast32Shell40Block4
  · exact fast32Shell40Block5
  · exact fast32Shell40Block6
  · exact fast32Shell40Block7
  · exact fast32Shell40Block8
  · exact fast32Shell40Block9
  · exact fast32Shell40Block10
  · exact fast32Shell40Block11

private def fast32Blocks41 : Fin 12 → Ball := ![⟨151137070,22843837,3413⟩,⟨0,0,2065⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell41Block0 : fourCells 1 19091 41 0 = fast32Blocks41 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell41Block1 : fourCells 1 19091 41 1 = fast32Blocks41 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell41Block2 : fourCells 1 19091 41 2 = fast32Blocks41 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell41Block3 : fourCells 1 19091 41 3 = fast32Blocks41 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell41Block4 : fourCells 1 19091 41 4 = fast32Blocks41 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell41Block5 : fourCells 1 19091 41 5 = fast32Blocks41 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell41Block6 : fourCells 1 19091 41 6 = fast32Blocks41 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell41Block7 : fourCells 1 19091 41 7 = fast32Blocks41 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell41Block8 : fourCells 1 19091 41 8 = fast32Blocks41 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell41Block9 : fourCells 1 19091 41 9 = fast32Blocks41 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell41Block10 : fourCells 1 19091 41 10 = fast32Blocks41 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell41Block11 : fourCells 1 19091 41 11 = fast32Blocks41 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell41 : weightedShellBall 1 19091 41 = fast32Shells 41 := by
  apply shell_from_blocks 1 19091 41 fast32Blocks41 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast32Shell41Block0
  · exact fast32Shell41Block1
  · exact fast32Shell41Block2
  · exact fast32Shell41Block3
  · exact fast32Shell41Block4
  · exact fast32Shell41Block5
  · exact fast32Shell41Block6
  · exact fast32Shell41Block7
  · exact fast32Shell41Block8
  · exact fast32Shell41Block9
  · exact fast32Shell41Block10
  · exact fast32Shell41Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell42 : weightedShellBall 1 19091 42 = fast32Shells 42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell43 : weightedShellBall 1 19091 43 = fast32Shells 43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell44 : weightedShellBall 1 19091 44 = fast32Shells 44 := by decide +kernel

private def fast32Blocks45 : Fin 12 → Ball := ![⟨424,71,7031⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell45Block0 : fourCells 1 19091 45 0 = fast32Blocks45 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell45Block1 : fourCells 1 19091 45 1 = fast32Blocks45 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell45Block2 : fourCells 1 19091 45 2 = fast32Blocks45 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell45Block3 : fourCells 1 19091 45 3 = fast32Blocks45 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell45Block4 : fourCells 1 19091 45 4 = fast32Blocks45 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell45Block5 : fourCells 1 19091 45 5 = fast32Blocks45 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell45Block6 : fourCells 1 19091 45 6 = fast32Blocks45 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell45Block7 : fourCells 1 19091 45 7 = fast32Blocks45 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell45Block8 : fourCells 1 19091 45 8 = fast32Blocks45 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell45Block9 : fourCells 1 19091 45 9 = fast32Blocks45 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell45Block10 : fourCells 1 19091 45 10 = fast32Blocks45 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell45Block11 : fourCells 1 19091 45 11 = fast32Blocks45 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell45 : weightedShellBall 1 19091 45 = fast32Shells 45 := by
  apply shell_from_blocks 1 19091 45 fast32Blocks45 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast32Shell45Block0
  · exact fast32Shell45Block1
  · exact fast32Shell45Block2
  · exact fast32Shell45Block3
  · exact fast32Shell45Block4
  · exact fast32Shell45Block5
  · exact fast32Shell45Block6
  · exact fast32Shell45Block7
  · exact fast32Shell45Block8
  · exact fast32Shell45Block9
  · exact fast32Shell45Block10
  · exact fast32Shell45Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell46 : weightedShellBall 1 19091 46 = fast32Shells 46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell47 : weightedShellBall 1 19091 47 = fast32Shells 47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell48 : weightedShellBall 1 19091 48 = fast32Shells 48 := by decide +kernel

private def fast32Blocks49 : Fin 12 → Ball := ![⟨0,0,10861⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell49Block0 : fourCells 1 19091 49 0 = fast32Blocks49 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell49Block1 : fourCells 1 19091 49 1 = fast32Blocks49 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell49Block2 : fourCells 1 19091 49 2 = fast32Blocks49 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell49Block3 : fourCells 1 19091 49 3 = fast32Blocks49 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell49Block4 : fourCells 1 19091 49 4 = fast32Blocks49 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell49Block5 : fourCells 1 19091 49 5 = fast32Blocks49 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell49Block6 : fourCells 1 19091 49 6 = fast32Blocks49 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell49Block7 : fourCells 1 19091 49 7 = fast32Blocks49 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell49Block8 : fourCells 1 19091 49 8 = fast32Blocks49 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell49Block9 : fourCells 1 19091 49 9 = fast32Blocks49 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell49Block10 : fourCells 1 19091 49 10 = fast32Blocks49 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell49Block11 : fourCells 1 19091 49 11 = fast32Blocks49 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell49 : weightedShellBall 1 19091 49 = fast32Shells 49 := by
  apply shell_from_blocks 1 19091 49 fast32Blocks49 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast32Shell49Block0
  · exact fast32Shell49Block1
  · exact fast32Shell49Block2
  · exact fast32Shell49Block3
  · exact fast32Shell49Block4
  · exact fast32Shell49Block5
  · exact fast32Shell49Block6
  · exact fast32Shell49Block7
  · exact fast32Shell49Block8
  · exact fast32Shell49Block9
  · exact fast32Shell49Block10
  · exact fast32Shell49Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast32Blocks50 : Fin 12 → Ball := ![⟨0,0,12100⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell50Block0 : fourCells 1 19091 50 0 = fast32Blocks50 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell50Block1 : fourCells 1 19091 50 1 = fast32Blocks50 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell50Block2 : fourCells 1 19091 50 2 = fast32Blocks50 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell50Block3 : fourCells 1 19091 50 3 = fast32Blocks50 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell50Block4 : fourCells 1 19091 50 4 = fast32Blocks50 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell50Block5 : fourCells 1 19091 50 5 = fast32Blocks50 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell50Block6 : fourCells 1 19091 50 6 = fast32Blocks50 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell50Block7 : fourCells 1 19091 50 7 = fast32Blocks50 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell50Block8 : fourCells 1 19091 50 8 = fast32Blocks50 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell50Block9 : fourCells 1 19091 50 9 = fast32Blocks50 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell50Block10 : fourCells 1 19091 50 10 = fast32Blocks50 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell50Block11 : fourCells 1 19091 50 11 = fast32Blocks50 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell50 : weightedShellBall 1 19091 50 = fast32Shells 50 := by
  apply shell_from_blocks 1 19091 50 fast32Blocks50 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast32Shell50Block0
  · exact fast32Shell50Block1
  · exact fast32Shell50Block2
  · exact fast32Shell50Block3
  · exact fast32Shell50Block4
  · exact fast32Shell50Block5
  · exact fast32Shell50Block6
  · exact fast32Shell50Block7
  · exact fast32Shell50Block8
  · exact fast32Shell50Block9
  · exact fast32Shell50Block10
  · exact fast32Shell50Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell51 : weightedShellBall 1 19091 51 = fast32Shells 51 := by decide +kernel

private def fast32Blocks52 : Fin 12 → Ball := ![⟨0,0,10614⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell52Block0 : fourCells 1 19091 52 0 = fast32Blocks52 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell52Block1 : fourCells 1 19091 52 1 = fast32Blocks52 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell52Block2 : fourCells 1 19091 52 2 = fast32Blocks52 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell52Block3 : fourCells 1 19091 52 3 = fast32Blocks52 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell52Block4 : fourCells 1 19091 52 4 = fast32Blocks52 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell52Block5 : fourCells 1 19091 52 5 = fast32Blocks52 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell52Block6 : fourCells 1 19091 52 6 = fast32Blocks52 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell52Block7 : fourCells 1 19091 52 7 = fast32Blocks52 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell52Block8 : fourCells 1 19091 52 8 = fast32Blocks52 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell52Block9 : fourCells 1 19091 52 9 = fast32Blocks52 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell52Block10 : fourCells 1 19091 52 10 = fast32Blocks52 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell52Block11 : fourCells 1 19091 52 11 = fast32Blocks52 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell52 : weightedShellBall 1 19091 52 = fast32Shells 52 := by
  apply shell_from_blocks 1 19091 52 fast32Blocks52 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast32Shell52Block0
  · exact fast32Shell52Block1
  · exact fast32Shell52Block2
  · exact fast32Shell52Block3
  · exact fast32Shell52Block4
  · exact fast32Shell52Block5
  · exact fast32Shell52Block6
  · exact fast32Shell52Block7
  · exact fast32Shell52Block8
  · exact fast32Shell52Block9
  · exact fast32Shell52Block10
  · exact fast32Shell52Block11

private def fast32Blocks53 : Fin 12 → Ball := ![⟨0,0,12858⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell53Block0 : fourCells 1 19091 53 0 = fast32Blocks53 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell53Block1 : fourCells 1 19091 53 1 = fast32Blocks53 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell53Block2 : fourCells 1 19091 53 2 = fast32Blocks53 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell53Block3 : fourCells 1 19091 53 3 = fast32Blocks53 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell53Block4 : fourCells 1 19091 53 4 = fast32Blocks53 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell53Block5 : fourCells 1 19091 53 5 = fast32Blocks53 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell53Block6 : fourCells 1 19091 53 6 = fast32Blocks53 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell53Block7 : fourCells 1 19091 53 7 = fast32Blocks53 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell53Block8 : fourCells 1 19091 53 8 = fast32Blocks53 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell53Block9 : fourCells 1 19091 53 9 = fast32Blocks53 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell53Block10 : fourCells 1 19091 53 10 = fast32Blocks53 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell53Block11 : fourCells 1 19091 53 11 = fast32Blocks53 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell53 : weightedShellBall 1 19091 53 = fast32Shells 53 := by
  apply shell_from_blocks 1 19091 53 fast32Blocks53 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast32Shell53Block0
  · exact fast32Shell53Block1
  · exact fast32Shell53Block2
  · exact fast32Shell53Block3
  · exact fast32Shell53Block4
  · exact fast32Shell53Block5
  · exact fast32Shell53Block6
  · exact fast32Shell53Block7
  · exact fast32Shell53Block8
  · exact fast32Shell53Block9
  · exact fast32Shell53Block10
  · exact fast32Shell53Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell54 : weightedShellBall 1 19091 54 = fast32Shells 54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell55 : weightedShellBall 1 19091 55 = fast32Shells 55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell56 : weightedShellBall 1 19091 56 = fast32Shells 56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell57 : weightedShellBall 1 19091 57 = fast32Shells 57 := by decide +kernel

private def fast32Blocks58 : Fin 12 → Ball := ![⟨0,0,15941⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell58Block0 : fourCells 1 19091 58 0 = fast32Blocks58 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell58Block1 : fourCells 1 19091 58 1 = fast32Blocks58 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell58Block2 : fourCells 1 19091 58 2 = fast32Blocks58 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell58Block3 : fourCells 1 19091 58 3 = fast32Blocks58 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell58Block4 : fourCells 1 19091 58 4 = fast32Blocks58 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell58Block5 : fourCells 1 19091 58 5 = fast32Blocks58 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell58Block6 : fourCells 1 19091 58 6 = fast32Blocks58 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell58Block7 : fourCells 1 19091 58 7 = fast32Blocks58 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell58Block8 : fourCells 1 19091 58 8 = fast32Blocks58 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell58Block9 : fourCells 1 19091 58 9 = fast32Blocks58 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell58Block10 : fourCells 1 19091 58 10 = fast32Blocks58 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell58Block11 : fourCells 1 19091 58 11 = fast32Blocks58 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell58 : weightedShellBall 1 19091 58 = fast32Shells 58 := by
  apply shell_from_blocks 1 19091 58 fast32Blocks58 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast32Shell58Block0
  · exact fast32Shell58Block1
  · exact fast32Shell58Block2
  · exact fast32Shell58Block3
  · exact fast32Shell58Block4
  · exact fast32Shell58Block5
  · exact fast32Shell58Block6
  · exact fast32Shell58Block7
  · exact fast32Shell58Block8
  · exact fast32Shell58Block9
  · exact fast32Shell58Block10
  · exact fast32Shell58Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell59 : weightedShellBall 1 19091 59 = fast32Shells 59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shell60 : weightedShellBall 1 19091 60 = fast32Shells 60 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast32Shells_correct : ∀ n : Fin 61, weightedShellBall 1 19091 n.val = fast32Shells n := by
  intro n
  fin_cases n
  · exact fast32Shell0
  · exact fast32Shell1
  · exact fast32Shell2
  · exact fast32Shell3
  · exact fast32Shell4
  · exact fast32Shell5
  · exact fast32Shell6
  · exact fast32Shell7
  · exact fast32Shell8
  · exact fast32Shell9
  · exact fast32Shell10
  · exact fast32Shell11
  · exact fast32Shell12
  · exact fast32Shell13
  · exact fast32Shell14
  · exact fast32Shell15
  · exact fast32Shell16
  · exact fast32Shell17
  · exact fast32Shell18
  · exact fast32Shell19
  · exact fast32Shell20
  · exact fast32Shell21
  · exact fast32Shell22
  · exact fast32Shell23
  · exact fast32Shell24
  · exact fast32Shell25
  · exact fast32Shell26
  · exact fast32Shell27
  · exact fast32Shell28
  · exact fast32Shell29
  · exact fast32Shell30
  · exact fast32Shell31
  · exact fast32Shell32
  · exact fast32Shell33
  · exact fast32Shell34
  · exact fast32Shell35
  · exact fast32Shell36
  · exact fast32Shell37
  · exact fast32Shell38
  · exact fast32Shell39
  · exact fast32Shell40
  · exact fast32Shell41
  · exact fast32Shell42
  · exact fast32Shell43
  · exact fast32Shell44
  · exact fast32Shell45
  · exact fast32Shell46
  · exact fast32Shell47
  · exact fast32Shell48
  · exact fast32Shell49
  · exact fast32Shell50
  · exact fast32Shell51
  · exact fast32Shell52
  · exact fast32Shell53
  · exact fast32Shell54
  · exact fast32Shell55
  · exact fast32Shell56
  · exact fast32Shell57
  · exact fast32Shell58
  · exact fast32Shell59
  · exact fast32Shell60

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private def endpointCert32 : endpointGuard 1 6 false := by
  have h := endpointSum_eq_table 1 19091 fast32Shells fast32Shells_correct
  unfold endpointGuard
  rw [show endpointMilli 1 6 false = 19091 by decide, h]
  decide +kernel

end A263979EndpointRuntime
namespace A263979EndpointRuntime

def fast33Shells : Fin 61 → Ball := ![⟨0,0,0⟩,⟨-1115753320302948143050256939064353004473876957410625602404753012,15307070311652906192376099572838848143819053410503087337047946476,39880907408⟩,⟨1020160439095312806822538786849051113988620397595030588332322496,10642127985063914054945593577362051034481097624356898569951924352,24897425024⟩,⟨0,0,0⟩,⟨121726763859414748230057022280174596261497037916280837809055744,270583735239696988933508790524860510990384260225392421732134912,20211819520⟩,⟨-26143406009838190168663743525477080324776148018488589643787328,-41573654018115814777540199505363032677158968252183250793735096,143238085648⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨8981991554239781567476056742791466767833812708851491946496,7793269562599105296612609672278765293277604351987244367872,12835012608⟩,⟨603094596565058633210791085512820502372037668334502084904,455800330188473921561911973569583175906959538141436746324,32517628200⟩,⟨-64284980377932337141558856479660196445276765681213848064,-43072770946294969442797747337947543068291046554910111872,97692477440⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-126771502682228439329637722016945580575926048110304,-63533480098930944129842350919413046202223951961600,6755518552⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1205219652973630420111066180161388226003051479040,483254709289335796040327305955484801266104139776,10123476992⟩,⟨-47969599739597432431326629450148869777628773304,-18036110496911774232615354112140581717709633232,13869826496⟩,⟨3276618580915910499073117444790604184377019584,1159806816594422399261906722271424694628460672,24744102912⟩,⟨0,0,0⟩,⟨-14375295874604159030580811265757295939428352,-4555297883333768550216604945722033296054272,70794262528⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨4731173750017273128573228674548988460,1188520351855281359190107965190099328,587720000868⟩,⟨-2093231535811700308826801612969216,-504932468116172198967060263599872,5395082752⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-28058849843032075673687015958976,-6047296307146365058583913738016,1290322946464⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1535105723572959146965729280,299006178132722288909352960,8657043456⟩,⟨0,0,0⟩,⟨-2614020998752454514361856,-478463472841846286536064,11670036736⟩,⟨0,0,0⟩,⟨7651676020836123657216,1320926491298663847936,22332174336⟩,⟨177481879437196030080,29792382325504082800,11533284432⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-61877691348254720,-9591741802250240,68867719168⟩,⟨2163021524736608,326950183191176,78399426864⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-11728338624,-1963943496,194485728456⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,250469073848⟩,⟨0,0,557839449024⟩,⟨0,0,0⟩,⟨0,0,5195255808⟩,⟨0,0,494808653616⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1436400217344⟩,⟨0,0,0⟩,⟨0,0,0⟩]

end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell0 : weightedShellBall 1 19092 0 = fast33Shells 0 := by decide +kernel

private def fast33Blocks1 : Fin 12 → Ball := ![⟨4664660720083959368729184686764400676518434614637641825611457080,3213071656376395923976818269169279956699827092593198356971967590,2260⟩,⟨-2898719102799744645154424071591539595649710965888993451501032111,-2565206077956409339973881605026243673594706014984165958354253629,2047⟩,⟨-1095954569908623840481545818211749173372626387553006090744234757,3461847177914850039782206203546017560830265681263444894138810164,2443⟩,⟨-831651301658975289704568009657014025626511562966173716326379716,-373802384250523671614703137540274576076688593135262453581231565,738⟩,⟨-116015760711509571676231499127644893511397362306434477153149555,91617152472739628740119431735681241211748211382951465935828320,3753⟩,⟨-1250655683378158537311732344048292010945387676640200976444362,-763416404891666001511007020461971382050076956162198445429324,9264⟩,⟨-7659307110424233943619196954486685628640099330795356431578,3469857596693215670976933397815689346997248071004382804290,122009⟩,⟨-90353181636996250605562091001568187753978919749234880,-96531178639138745733892100827564278118855443368768909,348592⟩,⟨-1293066727899354449729699845045126066058727341234,118608444569877345416934447276988365177017831504,7556538⟩,⟨-21441526638030269541706878360546922172,-62731137632695619077783099059793453190,19849176⟩,⟨-2048400772912796155131474968,-834243865872713950642118632,2896068752⟩,⟨0,0,7046261280⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell1Block0 : fourCells 1 19092 1 0 = fast33Blocks1 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell1Block1 : fourCells 1 19092 1 1 = fast33Blocks1 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell1Block2 : fourCells 1 19092 1 2 = fast33Blocks1 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell1Block3 : fourCells 1 19092 1 3 = fast33Blocks1 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell1Block4 : fourCells 1 19092 1 4 = fast33Blocks1 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell1Block5 : fourCells 1 19092 1 5 = fast33Blocks1 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell1Block6 : fourCells 1 19092 1 6 = fast33Blocks1 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell1Block7 : fourCells 1 19092 1 7 = fast33Blocks1 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell1Block8 : fourCells 1 19092 1 8 = fast33Blocks1 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell1Block9 : fourCells 1 19092 1 9 = fast33Blocks1 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell1Block10 : fourCells 1 19092 1 10 = fast33Blocks1 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell1Block11 : fourCells 1 19092 1 11 = fast33Blocks1 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell1 : weightedShellBall 1 19092 1 = fast33Shells 1 := by
  apply shell_from_blocks 1 19092 1 fast33Blocks1 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast33Shell1Block0
  · exact fast33Shell1Block1
  · exact fast33Shell1Block2
  · exact fast33Shell1Block3
  · exact fast33Shell1Block4
  · exact fast33Shell1Block5
  · exact fast33Shell1Block6
  · exact fast33Shell1Block7
  · exact fast33Shell1Block8
  · exact fast33Shell1Block9
  · exact fast33Shell1Block10
  · exact fast33Shell1Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast33Blocks2 : Fin 12 → Ball := ![⟨56621642062474976659242839089015281370062593888427814667854709,150156331317725625767702645808824977109342681149406445806242217,125⟩,⟨-39094854245090710462551023868758631858858957467400094621117816,9765552925600214867067510428901179510583557166187777749801430,93⟩,⟨-1522313765247589239261447267559819567850596335387365271418242,6353337965311825604149473126166457900956091267635472789606159,283⟩,⟨-64296165071135126179826660480920994733955116080756817293255,7697638396244476655634349517489777197204886266614705657230,569⟩,⟨-171020424620161220211580435274772060919273948592591707400,329920470136268932129949954542001524651094161363909994644,5332⟩,⟨-5776617415340855572358533740861578472517979027174802,-880429354843029553944026564853552548121906223967763,13662⟩,⟨-41648087303135026561358740089132743220505845104,39478860537128354927718727065025534125259401235,375005⟩,⟨-2459879115326955777948800576182924361,-1591493500066764952436904940585415050,1018993⟩,⟨-93928526429126876707681190,27054404776411586744178716,112397594⟩,⟨0,0,275210610⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell2Block0 : fourCells 1 19092 2 0 = fast33Blocks2 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell2Block1 : fourCells 1 19092 2 1 = fast33Blocks2 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell2Block2 : fourCells 1 19092 2 2 = fast33Blocks2 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell2Block3 : fourCells 1 19092 2 3 = fast33Blocks2 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell2Block4 : fourCells 1 19092 2 4 = fast33Blocks2 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell2Block5 : fourCells 1 19092 2 5 = fast33Blocks2 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell2Block6 : fourCells 1 19092 2 6 = fast33Blocks2 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell2Block7 : fourCells 1 19092 2 7 = fast33Blocks2 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell2Block8 : fourCells 1 19092 2 8 = fast33Blocks2 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell2Block9 : fourCells 1 19092 2 9 = fast33Blocks2 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell2Block10 : fourCells 1 19092 2 10 = fast33Blocks2 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell2Block11 : fourCells 1 19092 2 11 = fast33Blocks2 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell2 : weightedShellBall 1 19092 2 = fast33Shells 2 := by
  apply shell_from_blocks 1 19092 2 fast33Blocks2 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast33Shell2Block0
  · exact fast33Shell2Block1
  · exact fast33Shell2Block2
  · exact fast33Shell2Block3
  · exact fast33Shell2Block4
  · exact fast33Shell2Block5
  · exact fast33Shell2Block6
  · exact fast33Shell2Block7
  · exact fast33Shell2Block8
  · exact fast33Shell2Block9
  · exact fast33Shell2Block10
  · exact fast33Shell2Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell3 : weightedShellBall 1 19092 3 = fast33Shells 3 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast33Blocks4 : Fin 12 → Ball := ![⟨120892385017373465944340234061749361577462269773136278171676,262200269722841556811557376791572799229557510709907707216806,74⟩,⟨-2021676850004250495062589059569521761487583117083651076543,2025528340307127870283896930316267547114799948148906817298,85⟩,⟨3084888715600467264680910720291501885063826598258782863,16130754459996069857161745619768696956409528481493822195,361⟩,⟨-224624734560365796652644916642330038637814476237647,127405400470979703901257030388946030742955766817222,787⟩,⟨-366287761339517596643818221727699994246598987,2509532701526860763978488207610735720558730672,15985⟩,⟨-128922175564174604460951838293225348,12017404244905376658622341784533106,39563⟩,⟨-2521085322102885864143108,3507888108838803568910489,5549011⟩,⟨0,0,14132239⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell4Block0 : fourCells 1 19092 4 0 = fast33Blocks4 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell4Block1 : fourCells 1 19092 4 1 = fast33Blocks4 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell4Block2 : fourCells 1 19092 4 2 = fast33Blocks4 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell4Block3 : fourCells 1 19092 4 3 = fast33Blocks4 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell4Block4 : fourCells 1 19092 4 4 = fast33Blocks4 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell4Block5 : fourCells 1 19092 4 5 = fast33Blocks4 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell4Block6 : fourCells 1 19092 4 6 = fast33Blocks4 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell4Block7 : fourCells 1 19092 4 7 = fast33Blocks4 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell4Block8 : fourCells 1 19092 4 8 = fast33Blocks4 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell4Block9 : fourCells 1 19092 4 9 = fast33Blocks4 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell4Block10 : fourCells 1 19092 4 10 = fast33Blocks4 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell4Block11 : fourCells 1 19092 4 11 = fast33Blocks4 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell4 : weightedShellBall 1 19092 4 = fast33Shells 4 := by
  apply shell_from_blocks 1 19092 4 fast33Blocks4 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast33Shell4Block0
  · exact fast33Shell4Block1
  · exact fast33Shell4Block2
  · exact fast33Shell4Block3
  · exact fast33Shell4Block4
  · exact fast33Shell4Block5
  · exact fast33Shell4Block6
  · exact fast33Shell4Block7
  · exact fast33Shell4Block8
  · exact fast33Shell4Block9
  · exact fast33Shell4Block10
  · exact fast33Shell4Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast33Blocks5 : Fin 12 → Ball := ![⟨6214507543387351593188258455003843506694580741086432036733,9842791116378518371460832127402342325027081486565154332673,75⟩,⟨-13517912176209584520439413851772163747984042985521119359,18107818867156730864488109983307599586148087390460297402,88⟩,⟨7999219872392210862804789048664327905008432741365559,24693329879382102124151410726863832526400662058215568,432⟩,⟨-13986371754566667486182712011283334408932686909,9790569523097312949121670764554125587065979933,971⟩,⟨-503682653435985463538290752013037729075,7135843380171632364437992247958825815572,30022⟩,⟨-669022242919053644799884314,97040952970921401393604013,73192⟩,⟨-23182112143027,35032587009520,23546271⟩,⟨0,0,10323827⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell5Block0 : fourCells 1 19092 5 0 = fast33Blocks5 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell5Block1 : fourCells 1 19092 5 1 = fast33Blocks5 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell5Block2 : fourCells 1 19092 5 2 = fast33Blocks5 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell5Block3 : fourCells 1 19092 5 3 = fast33Blocks5 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell5Block4 : fourCells 1 19092 5 4 = fast33Blocks5 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell5Block5 : fourCells 1 19092 5 5 = fast33Blocks5 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell5Block6 : fourCells 1 19092 5 6 = fast33Blocks5 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell5Block7 : fourCells 1 19092 5 7 = fast33Blocks5 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell5Block8 : fourCells 1 19092 5 8 = fast33Blocks5 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell5Block9 : fourCells 1 19092 5 9 = fast33Blocks5 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell5Block10 : fourCells 1 19092 5 10 = fast33Blocks5 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell5Block11 : fourCells 1 19092 5 11 = fast33Blocks5 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell5 : weightedShellBall 1 19092 5 = fast33Shells 5 := by
  apply shell_from_blocks 1 19092 5 fast33Blocks5 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast33Shell5Block0
  · exact fast33Shell5Block1
  · exact fast33Shell5Block2
  · exact fast33Shell5Block3
  · exact fast33Shell5Block4
  · exact fast33Shell5Block5
  · exact fast33Shell5Block6
  · exact fast33Shell5Block7
  · exact fast33Shell5Block8
  · exact fast33Shell5Block9
  · exact fast33Shell5Block10
  · exact fast33Shell5Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell6 : weightedShellBall 1 19092 6 = fast33Shells 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell7 : weightedShellBall 1 19092 7 = fast33Shells 7 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast33Blocks8 : Fin 12 → Ball := ![⟨548221572114393282379146479360337689773289376511357986,475652859452132256823041159871510954868296728283116020,79⟩,⟨-4314221098824911005353351357265223520913063761116,10565902332617780718825234314890779845851865009244,97⟩,⟨55910960472777094096387694404036922049265852,97140673281250435323602207561052437655502707,865⟩,⟨-4147178675233287793865706966921518,3942806638176952655643172668562002,2077⟩,⟨8404181479554188045365,190727367437465777031485,233949⟩,⟨0,0,546320⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell8Block0 : fourCells 1 19092 8 0 = fast33Blocks8 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell8Block1 : fourCells 1 19092 8 1 = fast33Blocks8 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell8Block2 : fourCells 1 19092 8 2 = fast33Blocks8 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell8Block3 : fourCells 1 19092 8 3 = fast33Blocks8 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell8Block4 : fourCells 1 19092 8 4 = fast33Blocks8 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell8Block5 : fourCells 1 19092 8 5 = fast33Blocks8 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell8Block6 : fourCells 1 19092 8 6 = fast33Blocks8 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell8Block7 : fourCells 1 19092 8 7 = fast33Blocks8 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell8Block8 : fourCells 1 19092 8 8 = fast33Blocks8 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell8Block9 : fourCells 1 19092 8 9 = fast33Blocks8 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell8Block10 : fourCells 1 19092 8 10 = fast33Blocks8 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell8Block11 : fourCells 1 19092 8 11 = fast33Blocks8 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell8 : weightedShellBall 1 19092 8 = fast33Shells 8 := by
  apply shell_from_blocks 1 19092 8 fast33Blocks8 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast33Shell8Block0
  · exact fast33Shell8Block1
  · exact fast33Shell8Block2
  · exact fast33Shell8Block3
  · exact fast33Shell8Block4
  · exact fast33Shell8Block5
  · exact fast33Shell8Block6
  · exact fast33Shell8Block7
  · exact fast33Shell8Block8
  · exact fast33Shell8Block9
  · exact fast33Shell8Block10
  · exact fast33Shell8Block11

private def fast33Blocks9 : Fin 12 → Ball := ![⟨22980315322632823905527435569350513150111515627851683,17367704609805203603282849686457167878498852559397736,82⟩,⟨-30436089864961188476517613798943367929563657709,87273456421285789034204401667499143985103135301,103⟩,⟨100031194770882841561143675676929112764556,158353832232197859543477832625078003632243,1139⟩,⟨-289785661045606996936814562247,291575675386851098713429825035,2773⟩,⟨38706800708419983,590476060209810506,479357⟩,⟨0,0,755596⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell9Block0 : fourCells 1 19092 9 0 = fast33Blocks9 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell9Block1 : fourCells 1 19092 9 1 = fast33Blocks9 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell9Block2 : fourCells 1 19092 9 2 = fast33Blocks9 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell9Block3 : fourCells 1 19092 9 3 = fast33Blocks9 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell9Block4 : fourCells 1 19092 9 4 = fast33Blocks9 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell9Block5 : fourCells 1 19092 9 5 = fast33Blocks9 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell9Block6 : fourCells 1 19092 9 6 = fast33Blocks9 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell9Block7 : fourCells 1 19092 9 7 = fast33Blocks9 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell9Block8 : fourCells 1 19092 9 8 = fast33Blocks9 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell9Block9 : fourCells 1 19092 9 9 = fast33Blocks9 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell9Block10 : fourCells 1 19092 9 10 = fast33Blocks9 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell9Block11 : fourCells 1 19092 9 11 = fast33Blocks9 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell9 : weightedShellBall 1 19092 9 = fast33Shells 9 := by
  apply shell_from_blocks 1 19092 9 fast33Blocks9 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast33Shell9Block0
  · exact fast33Shell9Block1
  · exact fast33Shell9Block2
  · exact fast33Shell9Block3
  · exact fast33Shell9Block4
  · exact fast33Shell9Block5
  · exact fast33Shell9Block6
  · exact fast33Shell9Block7
  · exact fast33Shell9Block8
  · exact fast33Shell9Block9
  · exact fast33Shell9Block10
  · exact fast33Shell9Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast33Blocks10 : Fin 12 → Ball := ![⟨952991506636983040360380801033285338470711992459140,638530630592795288316545597869903183208389502668915,85⟩,⟨-217827679891292617157055683841022510699257184,722382141396241858586775446975969729044068210,104⟩,⟨177655331531568715417418277399875707557,261510454607939947633918548603999115064,1528⟩,⟨-20572819134456826991933432,21664539983411889887941519,3749⟩,⟨153208003963,1850187098579,992756⟩,⟨0,0,450018⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell10Block0 : fourCells 1 19092 10 0 = fast33Blocks10 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell10Block1 : fourCells 1 19092 10 1 = fast33Blocks10 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell10Block2 : fourCells 1 19092 10 2 = fast33Blocks10 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell10Block3 : fourCells 1 19092 10 3 = fast33Blocks10 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell10Block4 : fourCells 1 19092 10 4 = fast33Blocks10 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell10Block5 : fourCells 1 19092 10 5 = fast33Blocks10 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell10Block6 : fourCells 1 19092 10 6 = fast33Blocks10 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell10Block7 : fourCells 1 19092 10 7 = fast33Blocks10 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell10Block8 : fourCells 1 19092 10 8 = fast33Blocks10 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell10Block9 : fourCells 1 19092 10 9 = fast33Blocks10 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell10Block10 : fourCells 1 19092 10 10 = fast33Blocks10 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell10Block11 : fourCells 1 19092 10 11 = fast33Blocks10 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell10 : weightedShellBall 1 19092 10 = fast33Shells 10 := by
  apply shell_from_blocks 1 19092 10 fast33Blocks10 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast33Shell10Block0
  · exact fast33Shell10Block1
  · exact fast33Shell10Block2
  · exact fast33Shell10Block3
  · exact fast33Shell10Block4
  · exact fast33Shell10Block5
  · exact fast33Shell10Block6
  · exact fast33Shell10Block7
  · exact fast33Shell10Block8
  · exact fast33Shell10Block9
  · exact fast33Shell10Block10
  · exact fast33Shell10Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell11 : weightedShellBall 1 19092 11 = fast33Shells 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell12 : weightedShellBall 1 19092 12 = fast33Shells 12 := by decide +kernel

private def fast33Blocks13 : Fin 12 → Ball := ![⟨66303087262469151085399010763977297165816191141,33228807164754101391429778216431101746321766639,95⟩,⟨-85571432755887557874994799060230213650,418368776086139468879550400322903097758,125⟩,⟨985152627663813315525269768105,1251427798363962550611155484984,3974⟩,⟨-7890308649304,9140866487419,9813⟩,⟨0,0,3519214⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell13Block0 : fourCells 1 19092 13 0 = fast33Blocks13 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell13Block1 : fourCells 1 19092 13 1 = fast33Blocks13 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell13Block2 : fourCells 1 19092 13 2 = fast33Blocks13 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell13Block3 : fourCells 1 19092 13 3 = fast33Blocks13 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell13Block4 : fourCells 1 19092 13 4 = fast33Blocks13 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell13Block5 : fourCells 1 19092 13 5 = fast33Blocks13 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell13Block6 : fourCells 1 19092 13 6 = fast33Blocks13 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell13Block7 : fourCells 1 19092 13 7 = fast33Blocks13 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell13Block8 : fourCells 1 19092 13 8 = fast33Blocks13 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell13Block9 : fourCells 1 19092 13 9 = fast33Blocks13 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell13Block10 : fourCells 1 19092 13 10 = fast33Blocks13 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell13Block11 : fourCells 1 19092 13 11 = fast33Blocks13 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell13 : weightedShellBall 1 19092 13 = fast33Shells 13 := by
  apply shell_from_blocks 1 19092 13 fast33Blocks13 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast33Shell13Block0
  · exact fast33Shell13Block1
  · exact fast33Shell13Block2
  · exact fast33Shell13Block3
  · exact fast33Shell13Block4
  · exact fast33Shell13Block5
  · exact fast33Shell13Block6
  · exact fast33Shell13Block7
  · exact fast33Shell13Block8
  · exact fast33Shell13Block9
  · exact fast33Shell13Block10
  · exact fast33Shell13Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell14 : weightedShellBall 1 19092 14 = fast33Shells 14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell15 : weightedShellBall 1 19092 15 = fast33Shells 15 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast33Blocks16 : Fin 12 → Ball := ![⟨4597548114712174979327435896399679680928504,1843470417876138744823171679415892026907427,112⟩,⟨-36155615505939263952902161254863,250294803297905906156453285170694,158⟩,⟨5507533818283767264269,6391690686065337282933,11131⟩,⟨0,0,27217⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell16Block0 : fourCells 1 19092 16 0 = fast33Blocks16 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell16Block1 : fourCells 1 19092 16 1 = fast33Blocks16 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell16Block2 : fourCells 1 19092 16 2 = fast33Blocks16 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell16Block3 : fourCells 1 19092 16 3 = fast33Blocks16 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell16Block4 : fourCells 1 19092 16 4 = fast33Blocks16 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell16Block5 : fourCells 1 19092 16 5 = fast33Blocks16 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell16Block6 : fourCells 1 19092 16 6 = fast33Blocks16 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell16Block7 : fourCells 1 19092 16 7 = fast33Blocks16 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell16Block8 : fourCells 1 19092 16 8 = fast33Blocks16 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell16Block9 : fourCells 1 19092 16 9 = fast33Blocks16 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell16Block10 : fourCells 1 19092 16 10 = fast33Blocks16 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell16Block11 : fourCells 1 19092 16 11 = fast33Blocks16 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell16 : weightedShellBall 1 19092 16 = fast33Shells 16 := by
  apply shell_from_blocks 1 19092 16 fast33Blocks16 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast33Shell16Block0
  · exact fast33Shell16Block1
  · exact fast33Shell16Block2
  · exact fast33Shell16Block3
  · exact fast33Shell16Block4
  · exact fast33Shell16Block5
  · exact fast33Shell16Block6
  · exact fast33Shell16Block7
  · exact fast33Shell16Block8
  · exact fast33Shell16Block9
  · exact fast33Shell16Block10
  · exact fast33Shell16Block11

private def fast33Blocks17 : Fin 12 → Ball := ![⟨189279963618118157991864611521744811830316,71167455161044727040667566874370827224630,120⟩,⟨-274190255650778602302723955182,2122411413089397707681841667180,172⟩,⟨9806755693134897163,11123552597184787716,15852⟩,⟨0,0,38584⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell17Block0 : fourCells 1 19092 17 0 = fast33Blocks17 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell17Block1 : fourCells 1 19092 17 1 = fast33Blocks17 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell17Block2 : fourCells 1 19092 17 2 = fast33Blocks17 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell17Block3 : fourCells 1 19092 17 3 = fast33Blocks17 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell17Block4 : fourCells 1 19092 17 4 = fast33Blocks17 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell17Block5 : fourCells 1 19092 17 5 = fast33Blocks17 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell17Block6 : fourCells 1 19092 17 6 = fast33Blocks17 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell17Block7 : fourCells 1 19092 17 7 = fast33Blocks17 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell17Block8 : fourCells 1 19092 17 8 = fast33Blocks17 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell17Block9 : fourCells 1 19092 17 9 = fast33Blocks17 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell17Block10 : fourCells 1 19092 17 10 = fast33Blocks17 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell17Block11 : fourCells 1 19092 17 11 = fast33Blocks17 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell17 : weightedShellBall 1 19092 17 = fast33Shells 17 := by
  apply shell_from_blocks 1 19092 17 fast33Blocks17 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast33Shell17Block0
  · exact fast33Shell17Block1
  · exact fast33Shell17Block2
  · exact fast33Shell17Block3
  · exact fast33Shell17Block4
  · exact fast33Shell17Block5
  · exact fast33Shell17Block6
  · exact fast33Shell17Block7
  · exact fast33Shell17Block8
  · exact fast33Shell17Block9
  · exact fast33Shell17Block10
  · exact fast33Shell17Block11

private def fast33Blocks18 : Fin 12 → Ball := ![⟨7803256413172503240671662560721413750270,2762076133084810425775581801931961247761,130⟩,⟨-2086909621922381782589283410,18047368534304645563544343852,190⟩,⟨17491363445062311,19441163389524005,22669⟩,⟨0,0,35939⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell18Block0 : fourCells 1 19092 18 0 = fast33Blocks18 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell18Block1 : fourCells 1 19092 18 1 = fast33Blocks18 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell18Block2 : fourCells 1 19092 18 2 = fast33Blocks18 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell18Block3 : fourCells 1 19092 18 3 = fast33Blocks18 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell18Block4 : fourCells 1 19092 18 4 = fast33Blocks18 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell18Block5 : fourCells 1 19092 18 5 = fast33Blocks18 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell18Block6 : fourCells 1 19092 18 6 = fast33Blocks18 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell18Block7 : fourCells 1 19092 18 7 = fast33Blocks18 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell18Block8 : fourCells 1 19092 18 8 = fast33Blocks18 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell18Block9 : fourCells 1 19092 18 9 = fast33Blocks18 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell18Block10 : fourCells 1 19092 18 10 = fast33Blocks18 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell18Block11 : fourCells 1 19092 18 11 = fast33Blocks18 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell18 : weightedShellBall 1 19092 18 = fast33Shells 18 := by
  apply shell_from_blocks 1 19092 18 fast33Blocks18 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast33Shell18Block0
  · exact fast33Shell18Block1
  · exact fast33Shell18Block2
  · exact fast33Shell18Block3
  · exact fast33Shell18Block4
  · exact fast33Shell18Block5
  · exact fast33Shell18Block6
  · exact fast33Shell18Block7
  · exact fast33Shell18Block8
  · exact fast33Shell18Block9
  · exact fast33Shell18Block10
  · exact fast33Shell18Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell19 : weightedShellBall 1 19092 19 = fast33Shells 19 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast33Blocks20 : Fin 12 → Ball := ![⟨13319141250041036438249239591534229591,4220619629214181806252609582341066743,153⟩,⟨-121776672794199901202808,1314730579366892061937673,237⟩,⟨55915464029,60043554541,46762⟩,⟨0,0,18441⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell20Block0 : fourCells 1 19092 20 0 = fast33Blocks20 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell20Block1 : fourCells 1 19092 20 1 = fast33Blocks20 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell20Block2 : fourCells 1 19092 20 2 = fast33Blocks20 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell20Block3 : fourCells 1 19092 20 3 = fast33Blocks20 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell20Block4 : fourCells 1 19092 20 4 = fast33Blocks20 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell20Block5 : fourCells 1 19092 20 5 = fast33Blocks20 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell20Block6 : fourCells 1 19092 20 6 = fast33Blocks20 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell20Block7 : fourCells 1 19092 20 7 = fast33Blocks20 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell20Block8 : fourCells 1 19092 20 8 = fast33Blocks20 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell20Block9 : fourCells 1 19092 20 9 = fast33Blocks20 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell20Block10 : fourCells 1 19092 20 10 = fast33Blocks20 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell20Block11 : fourCells 1 19092 20 11 = fast33Blocks20 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell20 : weightedShellBall 1 19092 20 = fast33Shells 20 := by
  apply shell_from_blocks 1 19092 20 fast33Blocks20 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast33Shell20Block0
  · exact fast33Shell20Block1
  · exact fast33Shell20Block2
  · exact fast33Shell20Block3
  · exact fast33Shell20Block4
  · exact fast33Shell20Block5
  · exact fast33Shell20Block6
  · exact fast33Shell20Block7
  · exact fast33Shell20Block8
  · exact fast33Shell20Block9
  · exact fast33Shell20Block10
  · exact fast33Shell20Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell21 : weightedShellBall 1 19092 21 = fast33Shells 21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell22 : weightedShellBall 1 19092 22 = fast33Shells 22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell23 : weightedShellBall 1 19092 23 = fast33Shells 23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell24 : weightedShellBall 1 19092 24 = fast33Shells 24 := by decide +kernel

private def fast33Blocks25 : Fin 12 → Ball := ![⟨1642104979104720570468091692023,412513953338054057802001509724,266⟩,⟨-3165005621758,61710149817028,449⟩,⟨0,0,203272⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell25Block0 : fourCells 1 19092 25 0 = fast33Blocks25 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell25Block1 : fourCells 1 19092 25 1 = fast33Blocks25 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell25Block2 : fourCells 1 19092 25 2 = fast33Blocks25 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell25Block3 : fourCells 1 19092 25 3 = fast33Blocks25 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell25Block4 : fourCells 1 19092 25 4 = fast33Blocks25 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell25Block5 : fourCells 1 19092 25 5 = fast33Blocks25 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell25Block6 : fourCells 1 19092 25 6 = fast33Blocks25 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell25Block7 : fourCells 1 19092 25 7 = fast33Blocks25 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell25Block8 : fourCells 1 19092 25 8 = fast33Blocks25 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell25Block9 : fourCells 1 19092 25 9 = fast33Blocks25 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell25Block10 : fourCells 1 19092 25 10 = fast33Blocks25 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell25Block11 : fourCells 1 19092 25 11 = fast33Blocks25 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell25 : weightedShellBall 1 19092 25 = fast33Shells 25 := by
  apply shell_from_blocks 1 19092 25 fast33Blocks25 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast33Shell25Block0
  · exact fast33Shell25Block1
  · exact fast33Shell25Block2
  · exact fast33Shell25Block3
  · exact fast33Shell25Block4
  · exact fast33Shell25Block5
  · exact fast33Shell25Block6
  · exact fast33Shell25Block7
  · exact fast33Shell25Block8
  · exact fast33Shell25Block9
  · exact fast33Shell25Block10
  · exact fast33Shell25Block11

private def fast33Blocks26 : Fin 12 → Ball := ![⟨68424148006397107399309849390,16505376180575712037718416794,303⟩,⟨-23956763192,533119065672,520⟩,⟨0,0,175533⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell26Block0 : fourCells 1 19092 26 0 = fast33Blocks26 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell26Block1 : fourCells 1 19092 26 1 = fast33Blocks26 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell26Block2 : fourCells 1 19092 26 2 = fast33Blocks26 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell26Block3 : fourCells 1 19092 26 3 = fast33Blocks26 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell26Block4 : fourCells 1 19092 26 4 = fast33Blocks26 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell26Block5 : fourCells 1 19092 26 5 = fast33Blocks26 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell26Block6 : fourCells 1 19092 26 6 = fast33Blocks26 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell26Block7 : fourCells 1 19092 26 7 = fast33Blocks26 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell26Block8 : fourCells 1 19092 26 8 = fast33Blocks26 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell26Block9 : fourCells 1 19092 26 9 = fast33Blocks26 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell26Block10 : fourCells 1 19092 26 10 = fast33Blocks26 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell26Block11 : fourCells 1 19092 26 11 = fast33Blocks26 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell26 : weightedShellBall 1 19092 26 = fast33Shells 26 := by
  apply shell_from_blocks 1 19092 26 fast33Blocks26 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast33Shell26Block0
  · exact fast33Shell26Block1
  · exact fast33Shell26Block2
  · exact fast33Shell26Block3
  · exact fast33Shell26Block4
  · exact fast33Shell26Block5
  · exact fast33Shell26Block6
  · exact fast33Shell26Block7
  · exact fast33Shell26Block8
  · exact fast33Shell26Block9
  · exact fast33Shell26Block10
  · exact fast33Shell26Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell27 : weightedShellBall 1 19092 27 = fast33Shells 27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell28 : weightedShellBall 1 19092 28 = fast33Shells 28 := by decide +kernel

private def fast33Blocks29 : Fin 12 → Ball := ![⟨4982613383612332468959968,1073862246072766372379603,463⟩,⟨-9880,346505,819⟩,⟨0,0,227850⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell29Block0 : fourCells 1 19092 29 0 = fast33Blocks29 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell29Block1 : fourCells 1 19092 29 1 = fast33Blocks29 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell29Block2 : fourCells 1 19092 29 2 = fast33Blocks29 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell29Block3 : fourCells 1 19092 29 3 = fast33Blocks29 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell29Block4 : fourCells 1 19092 29 4 = fast33Blocks29 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell29Block5 : fourCells 1 19092 29 5 = fast33Blocks29 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell29Block6 : fourCells 1 19092 29 6 = fast33Blocks29 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell29Block7 : fourCells 1 19092 29 7 = fast33Blocks29 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell29Block8 : fourCells 1 19092 29 8 = fast33Blocks29 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell29Block9 : fourCells 1 19092 29 9 = fast33Blocks29 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell29Block10 : fourCells 1 19092 29 10 = fast33Blocks29 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell29Block11 : fourCells 1 19092 29 11 = fast33Blocks29 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell29 : weightedShellBall 1 19092 29 = fast33Shells 29 := by
  apply shell_from_blocks 1 19092 29 fast33Blocks29 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast33Shell29Block0
  · exact fast33Shell29Block1
  · exact fast33Shell29Block2
  · exact fast33Shell29Block3
  · exact fast33Shell29Block4
  · exact fast33Shell29Block5
  · exact fast33Shell29Block6
  · exact fast33Shell29Block7
  · exact fast33Shell29Block8
  · exact fast33Shell29Block9
  · exact fast33Shell29Block10
  · exact fast33Shell29Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell30 : weightedShellBall 1 19092 30 = fast33Shells 30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell31 : weightedShellBall 1 19092 31 = fast33Shells 31 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast33Blocks32 : Fin 12 → Ball := ![⟨365997725384940897695,71288628132992336490,735⟩,⟨0,0,1329⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell32Block0 : fourCells 1 19092 32 0 = fast33Blocks32 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell32Block1 : fourCells 1 19092 32 1 = fast33Blocks32 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell32Block2 : fourCells 1 19092 32 2 = fast33Blocks32 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell32Block3 : fourCells 1 19092 32 3 = fast33Blocks32 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell32Block4 : fourCells 1 19092 32 4 = fast33Blocks32 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell32Block5 : fourCells 1 19092 32 5 = fast33Blocks32 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell32Block6 : fourCells 1 19092 32 6 = fast33Blocks32 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell32Block7 : fourCells 1 19092 32 7 = fast33Blocks32 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell32Block8 : fourCells 1 19092 32 8 = fast33Blocks32 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell32Block9 : fourCells 1 19092 32 9 = fast33Blocks32 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell32Block10 : fourCells 1 19092 32 10 = fast33Blocks32 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell32Block11 : fourCells 1 19092 32 11 = fast33Blocks32 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell32 : weightedShellBall 1 19092 32 = fast33Shells 32 := by
  apply shell_from_blocks 1 19092 32 fast33Blocks32 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast33Shell32Block0
  · exact fast33Shell32Block1
  · exact fast33Shell32Block2
  · exact fast33Shell32Block3
  · exact fast33Shell32Block4
  · exact fast33Shell32Block5
  · exact fast33Shell32Block6
  · exact fast33Shell32Block7
  · exact fast33Shell32Block8
  · exact fast33Shell32Block9
  · exact fast33Shell32Block10
  · exact fast33Shell32Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell33 : weightedShellBall 1 19092 33 = fast33Shells 33 := by decide +kernel

private def fast33Blocks34 : Fin 12 → Ball := ![⟨644655420081238388,117996018863503397,1021⟩,⟨0,0,1857⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell34Block0 : fourCells 1 19092 34 0 = fast33Blocks34 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell34Block1 : fourCells 1 19092 34 1 = fast33Blocks34 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell34Block2 : fourCells 1 19092 34 2 = fast33Blocks34 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell34Block3 : fourCells 1 19092 34 3 = fast33Blocks34 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell34Block4 : fourCells 1 19092 34 4 = fast33Blocks34 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell34Block5 : fourCells 1 19092 34 5 = fast33Blocks34 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell34Block6 : fourCells 1 19092 34 6 = fast33Blocks34 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell34Block7 : fourCells 1 19092 34 7 = fast33Blocks34 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell34Block8 : fourCells 1 19092 34 8 = fast33Blocks34 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell34Block9 : fourCells 1 19092 34 9 = fast33Blocks34 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell34Block10 : fourCells 1 19092 34 10 = fast33Blocks34 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell34Block11 : fourCells 1 19092 34 11 = fast33Blocks34 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell34 : weightedShellBall 1 19092 34 = fast33Shells 34 := by
  apply shell_from_blocks 1 19092 34 fast33Blocks34 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast33Shell34Block0
  · exact fast33Shell34Block1
  · exact fast33Shell34Block2
  · exact fast33Shell34Block3
  · exact fast33Shell34Block4
  · exact fast33Shell34Block5
  · exact fast33Shell34Block6
  · exact fast33Shell34Block7
  · exact fast33Shell34Block8
  · exact fast33Shell34Block9
  · exact fast33Shell34Block10
  · exact fast33Shell34Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell35 : weightedShellBall 1 19092 35 = fast33Shells 35 := by decide +kernel

private def fast33Blocks36 : Fin 12 → Ball := ![⟨1138902585596369,196611381901974,1426⟩,⟨0,0,1898⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell36Block0 : fourCells 1 19092 36 0 = fast33Blocks36 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell36Block1 : fourCells 1 19092 36 1 = fast33Blocks36 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell36Block2 : fourCells 1 19092 36 2 = fast33Blocks36 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell36Block3 : fourCells 1 19092 36 3 = fast33Blocks36 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell36Block4 : fourCells 1 19092 36 4 = fast33Blocks36 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell36Block5 : fourCells 1 19092 36 5 = fast33Blocks36 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell36Block6 : fourCells 1 19092 36 6 = fast33Blocks36 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell36Block7 : fourCells 1 19092 36 7 = fast33Blocks36 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell36Block8 : fourCells 1 19092 36 8 = fast33Blocks36 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell36Block9 : fourCells 1 19092 36 9 = fast33Blocks36 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell36Block10 : fourCells 1 19092 36 10 = fast33Blocks36 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell36Block11 : fourCells 1 19092 36 11 = fast33Blocks36 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell36 : weightedShellBall 1 19092 36 = fast33Shells 36 := by
  apply shell_from_blocks 1 19092 36 fast33Blocks36 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast33Shell36Block0
  · exact fast33Shell36Block1
  · exact fast33Shell36Block2
  · exact fast33Shell36Block3
  · exact fast33Shell36Block4
  · exact fast33Shell36Block5
  · exact fast33Shell36Block6
  · exact fast33Shell36Block7
  · exact fast33Shell36Block8
  · exact fast33Shell36Block9
  · exact fast33Shell36Block10
  · exact fast33Shell36Block11

private def fast33Blocks37 : Fin 12 → Ball := ![⟨47920310630160,8043977334350,1697⟩,⟨0,0,1417⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell37Block0 : fourCells 1 19092 37 0 = fast33Blocks37 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell37Block1 : fourCells 1 19092 37 1 = fast33Blocks37 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell37Block2 : fourCells 1 19092 37 2 = fast33Blocks37 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell37Block3 : fourCells 1 19092 37 3 = fast33Blocks37 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell37Block4 : fourCells 1 19092 37 4 = fast33Blocks37 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell37Block5 : fourCells 1 19092 37 5 = fast33Blocks37 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell37Block6 : fourCells 1 19092 37 6 = fast33Blocks37 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell37Block7 : fourCells 1 19092 37 7 = fast33Blocks37 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell37Block8 : fourCells 1 19092 37 8 = fast33Blocks37 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell37Block9 : fourCells 1 19092 37 9 = fast33Blocks37 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell37Block10 : fourCells 1 19092 37 10 = fast33Blocks37 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell37Block11 : fourCells 1 19092 37 11 = fast33Blocks37 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell37 : weightedShellBall 1 19092 37 = fast33Shells 37 := by
  apply shell_from_blocks 1 19092 37 fast33Blocks37 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast33Shell37Block0
  · exact fast33Shell37Block1
  · exact fast33Shell37Block2
  · exact fast33Shell37Block3
  · exact fast33Shell37Block4
  · exact fast33Shell37Block5
  · exact fast33Shell37Block6
  · exact fast33Shell37Block7
  · exact fast33Shell37Block8
  · exact fast33Shell37Block9
  · exact fast33Shell37Block10
  · exact fast33Shell37Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell38 : weightedShellBall 1 19092 38 = fast33Shells 38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell39 : weightedShellBall 1 19092 39 = fast33Shells 39 := by decide +kernel

private def fast33Blocks40 : Fin 12 → Ball := ![⟨3583220645,555439715,2865⟩,⟨0,0,1123⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell40Block0 : fourCells 1 19092 40 0 = fast33Blocks40 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell40Block1 : fourCells 1 19092 40 1 = fast33Blocks40 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell40Block2 : fourCells 1 19092 40 2 = fast33Blocks40 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell40Block3 : fourCells 1 19092 40 3 = fast33Blocks40 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell40Block4 : fourCells 1 19092 40 4 = fast33Blocks40 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell40Block5 : fourCells 1 19092 40 5 = fast33Blocks40 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell40Block6 : fourCells 1 19092 40 6 = fast33Blocks40 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell40Block7 : fourCells 1 19092 40 7 = fast33Blocks40 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell40Block8 : fourCells 1 19092 40 8 = fast33Blocks40 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell40Block9 : fourCells 1 19092 40 9 = fast33Blocks40 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell40Block10 : fourCells 1 19092 40 10 = fast33Blocks40 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell40Block11 : fourCells 1 19092 40 11 = fast33Blocks40 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell40 : weightedShellBall 1 19092 40 = fast33Shells 40 := by
  apply shell_from_blocks 1 19092 40 fast33Blocks40 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast33Shell40Block0
  · exact fast33Shell40Block1
  · exact fast33Shell40Block2
  · exact fast33Shell40Block3
  · exact fast33Shell40Block4
  · exact fast33Shell40Block5
  · exact fast33Shell40Block6
  · exact fast33Shell40Block7
  · exact fast33Shell40Block8
  · exact fast33Shell40Block9
  · exact fast33Shell40Block10
  · exact fast33Shell40Block11

private def fast33Blocks41 : Fin 12 → Ball := ![⟨151136716,22844977,3413⟩,⟨0,0,2065⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell41Block0 : fourCells 1 19092 41 0 = fast33Blocks41 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell41Block1 : fourCells 1 19092 41 1 = fast33Blocks41 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell41Block2 : fourCells 1 19092 41 2 = fast33Blocks41 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell41Block3 : fourCells 1 19092 41 3 = fast33Blocks41 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell41Block4 : fourCells 1 19092 41 4 = fast33Blocks41 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell41Block5 : fourCells 1 19092 41 5 = fast33Blocks41 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell41Block6 : fourCells 1 19092 41 6 = fast33Blocks41 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell41Block7 : fourCells 1 19092 41 7 = fast33Blocks41 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell41Block8 : fourCells 1 19092 41 8 = fast33Blocks41 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell41Block9 : fourCells 1 19092 41 9 = fast33Blocks41 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell41Block10 : fourCells 1 19092 41 10 = fast33Blocks41 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell41Block11 : fourCells 1 19092 41 11 = fast33Blocks41 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell41 : weightedShellBall 1 19092 41 = fast33Shells 41 := by
  apply shell_from_blocks 1 19092 41 fast33Blocks41 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast33Shell41Block0
  · exact fast33Shell41Block1
  · exact fast33Shell41Block2
  · exact fast33Shell41Block3
  · exact fast33Shell41Block4
  · exact fast33Shell41Block5
  · exact fast33Shell41Block6
  · exact fast33Shell41Block7
  · exact fast33Shell41Block8
  · exact fast33Shell41Block9
  · exact fast33Shell41Block10
  · exact fast33Shell41Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell42 : weightedShellBall 1 19092 42 = fast33Shells 42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell43 : weightedShellBall 1 19092 43 = fast33Shells 43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell44 : weightedShellBall 1 19092 44 = fast33Shells 44 := by decide +kernel

private def fast33Blocks45 : Fin 12 → Ball := ![⟨424,71,7031⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell45Block0 : fourCells 1 19092 45 0 = fast33Blocks45 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell45Block1 : fourCells 1 19092 45 1 = fast33Blocks45 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell45Block2 : fourCells 1 19092 45 2 = fast33Blocks45 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell45Block3 : fourCells 1 19092 45 3 = fast33Blocks45 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell45Block4 : fourCells 1 19092 45 4 = fast33Blocks45 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell45Block5 : fourCells 1 19092 45 5 = fast33Blocks45 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell45Block6 : fourCells 1 19092 45 6 = fast33Blocks45 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell45Block7 : fourCells 1 19092 45 7 = fast33Blocks45 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell45Block8 : fourCells 1 19092 45 8 = fast33Blocks45 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell45Block9 : fourCells 1 19092 45 9 = fast33Blocks45 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell45Block10 : fourCells 1 19092 45 10 = fast33Blocks45 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell45Block11 : fourCells 1 19092 45 11 = fast33Blocks45 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell45 : weightedShellBall 1 19092 45 = fast33Shells 45 := by
  apply shell_from_blocks 1 19092 45 fast33Blocks45 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast33Shell45Block0
  · exact fast33Shell45Block1
  · exact fast33Shell45Block2
  · exact fast33Shell45Block3
  · exact fast33Shell45Block4
  · exact fast33Shell45Block5
  · exact fast33Shell45Block6
  · exact fast33Shell45Block7
  · exact fast33Shell45Block8
  · exact fast33Shell45Block9
  · exact fast33Shell45Block10
  · exact fast33Shell45Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell46 : weightedShellBall 1 19092 46 = fast33Shells 46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell47 : weightedShellBall 1 19092 47 = fast33Shells 47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell48 : weightedShellBall 1 19092 48 = fast33Shells 48 := by decide +kernel

private def fast33Blocks49 : Fin 12 → Ball := ![⟨0,0,10862⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell49Block0 : fourCells 1 19092 49 0 = fast33Blocks49 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell49Block1 : fourCells 1 19092 49 1 = fast33Blocks49 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell49Block2 : fourCells 1 19092 49 2 = fast33Blocks49 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell49Block3 : fourCells 1 19092 49 3 = fast33Blocks49 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell49Block4 : fourCells 1 19092 49 4 = fast33Blocks49 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell49Block5 : fourCells 1 19092 49 5 = fast33Blocks49 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell49Block6 : fourCells 1 19092 49 6 = fast33Blocks49 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell49Block7 : fourCells 1 19092 49 7 = fast33Blocks49 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell49Block8 : fourCells 1 19092 49 8 = fast33Blocks49 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell49Block9 : fourCells 1 19092 49 9 = fast33Blocks49 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell49Block10 : fourCells 1 19092 49 10 = fast33Blocks49 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell49Block11 : fourCells 1 19092 49 11 = fast33Blocks49 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell49 : weightedShellBall 1 19092 49 = fast33Shells 49 := by
  apply shell_from_blocks 1 19092 49 fast33Blocks49 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast33Shell49Block0
  · exact fast33Shell49Block1
  · exact fast33Shell49Block2
  · exact fast33Shell49Block3
  · exact fast33Shell49Block4
  · exact fast33Shell49Block5
  · exact fast33Shell49Block6
  · exact fast33Shell49Block7
  · exact fast33Shell49Block8
  · exact fast33Shell49Block9
  · exact fast33Shell49Block10
  · exact fast33Shell49Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast33Blocks50 : Fin 12 → Ball := ![⟨0,0,12101⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell50Block0 : fourCells 1 19092 50 0 = fast33Blocks50 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell50Block1 : fourCells 1 19092 50 1 = fast33Blocks50 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell50Block2 : fourCells 1 19092 50 2 = fast33Blocks50 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell50Block3 : fourCells 1 19092 50 3 = fast33Blocks50 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell50Block4 : fourCells 1 19092 50 4 = fast33Blocks50 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell50Block5 : fourCells 1 19092 50 5 = fast33Blocks50 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell50Block6 : fourCells 1 19092 50 6 = fast33Blocks50 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell50Block7 : fourCells 1 19092 50 7 = fast33Blocks50 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell50Block8 : fourCells 1 19092 50 8 = fast33Blocks50 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell50Block9 : fourCells 1 19092 50 9 = fast33Blocks50 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell50Block10 : fourCells 1 19092 50 10 = fast33Blocks50 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell50Block11 : fourCells 1 19092 50 11 = fast33Blocks50 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell50 : weightedShellBall 1 19092 50 = fast33Shells 50 := by
  apply shell_from_blocks 1 19092 50 fast33Blocks50 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast33Shell50Block0
  · exact fast33Shell50Block1
  · exact fast33Shell50Block2
  · exact fast33Shell50Block3
  · exact fast33Shell50Block4
  · exact fast33Shell50Block5
  · exact fast33Shell50Block6
  · exact fast33Shell50Block7
  · exact fast33Shell50Block8
  · exact fast33Shell50Block9
  · exact fast33Shell50Block10
  · exact fast33Shell50Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell51 : weightedShellBall 1 19092 51 = fast33Shells 51 := by decide +kernel

private def fast33Blocks52 : Fin 12 → Ball := ![⟨0,0,10614⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell52Block0 : fourCells 1 19092 52 0 = fast33Blocks52 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell52Block1 : fourCells 1 19092 52 1 = fast33Blocks52 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell52Block2 : fourCells 1 19092 52 2 = fast33Blocks52 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell52Block3 : fourCells 1 19092 52 3 = fast33Blocks52 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell52Block4 : fourCells 1 19092 52 4 = fast33Blocks52 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell52Block5 : fourCells 1 19092 52 5 = fast33Blocks52 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell52Block6 : fourCells 1 19092 52 6 = fast33Blocks52 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell52Block7 : fourCells 1 19092 52 7 = fast33Blocks52 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell52Block8 : fourCells 1 19092 52 8 = fast33Blocks52 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell52Block9 : fourCells 1 19092 52 9 = fast33Blocks52 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell52Block10 : fourCells 1 19092 52 10 = fast33Blocks52 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell52Block11 : fourCells 1 19092 52 11 = fast33Blocks52 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell52 : weightedShellBall 1 19092 52 = fast33Shells 52 := by
  apply shell_from_blocks 1 19092 52 fast33Blocks52 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast33Shell52Block0
  · exact fast33Shell52Block1
  · exact fast33Shell52Block2
  · exact fast33Shell52Block3
  · exact fast33Shell52Block4
  · exact fast33Shell52Block5
  · exact fast33Shell52Block6
  · exact fast33Shell52Block7
  · exact fast33Shell52Block8
  · exact fast33Shell52Block9
  · exact fast33Shell52Block10
  · exact fast33Shell52Block11

private def fast33Blocks53 : Fin 12 → Ball := ![⟨0,0,12858⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell53Block0 : fourCells 1 19092 53 0 = fast33Blocks53 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell53Block1 : fourCells 1 19092 53 1 = fast33Blocks53 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell53Block2 : fourCells 1 19092 53 2 = fast33Blocks53 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell53Block3 : fourCells 1 19092 53 3 = fast33Blocks53 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell53Block4 : fourCells 1 19092 53 4 = fast33Blocks53 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell53Block5 : fourCells 1 19092 53 5 = fast33Blocks53 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell53Block6 : fourCells 1 19092 53 6 = fast33Blocks53 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell53Block7 : fourCells 1 19092 53 7 = fast33Blocks53 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell53Block8 : fourCells 1 19092 53 8 = fast33Blocks53 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell53Block9 : fourCells 1 19092 53 9 = fast33Blocks53 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell53Block10 : fourCells 1 19092 53 10 = fast33Blocks53 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell53Block11 : fourCells 1 19092 53 11 = fast33Blocks53 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell53 : weightedShellBall 1 19092 53 = fast33Shells 53 := by
  apply shell_from_blocks 1 19092 53 fast33Blocks53 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast33Shell53Block0
  · exact fast33Shell53Block1
  · exact fast33Shell53Block2
  · exact fast33Shell53Block3
  · exact fast33Shell53Block4
  · exact fast33Shell53Block5
  · exact fast33Shell53Block6
  · exact fast33Shell53Block7
  · exact fast33Shell53Block8
  · exact fast33Shell53Block9
  · exact fast33Shell53Block10
  · exact fast33Shell53Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell54 : weightedShellBall 1 19092 54 = fast33Shells 54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell55 : weightedShellBall 1 19092 55 = fast33Shells 55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell56 : weightedShellBall 1 19092 56 = fast33Shells 56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell57 : weightedShellBall 1 19092 57 = fast33Shells 57 := by decide +kernel

private def fast33Blocks58 : Fin 12 → Ball := ![⟨0,0,15942⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell58Block0 : fourCells 1 19092 58 0 = fast33Blocks58 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell58Block1 : fourCells 1 19092 58 1 = fast33Blocks58 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell58Block2 : fourCells 1 19092 58 2 = fast33Blocks58 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell58Block3 : fourCells 1 19092 58 3 = fast33Blocks58 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell58Block4 : fourCells 1 19092 58 4 = fast33Blocks58 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell58Block5 : fourCells 1 19092 58 5 = fast33Blocks58 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell58Block6 : fourCells 1 19092 58 6 = fast33Blocks58 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell58Block7 : fourCells 1 19092 58 7 = fast33Blocks58 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell58Block8 : fourCells 1 19092 58 8 = fast33Blocks58 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell58Block9 : fourCells 1 19092 58 9 = fast33Blocks58 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell58Block10 : fourCells 1 19092 58 10 = fast33Blocks58 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell58Block11 : fourCells 1 19092 58 11 = fast33Blocks58 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell58 : weightedShellBall 1 19092 58 = fast33Shells 58 := by
  apply shell_from_blocks 1 19092 58 fast33Blocks58 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast33Shell58Block0
  · exact fast33Shell58Block1
  · exact fast33Shell58Block2
  · exact fast33Shell58Block3
  · exact fast33Shell58Block4
  · exact fast33Shell58Block5
  · exact fast33Shell58Block6
  · exact fast33Shell58Block7
  · exact fast33Shell58Block8
  · exact fast33Shell58Block9
  · exact fast33Shell58Block10
  · exact fast33Shell58Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell59 : weightedShellBall 1 19092 59 = fast33Shells 59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shell60 : weightedShellBall 1 19092 60 = fast33Shells 60 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast33Shells_correct : ∀ n : Fin 61, weightedShellBall 1 19092 n.val = fast33Shells n := by
  intro n
  fin_cases n
  · exact fast33Shell0
  · exact fast33Shell1
  · exact fast33Shell2
  · exact fast33Shell3
  · exact fast33Shell4
  · exact fast33Shell5
  · exact fast33Shell6
  · exact fast33Shell7
  · exact fast33Shell8
  · exact fast33Shell9
  · exact fast33Shell10
  · exact fast33Shell11
  · exact fast33Shell12
  · exact fast33Shell13
  · exact fast33Shell14
  · exact fast33Shell15
  · exact fast33Shell16
  · exact fast33Shell17
  · exact fast33Shell18
  · exact fast33Shell19
  · exact fast33Shell20
  · exact fast33Shell21
  · exact fast33Shell22
  · exact fast33Shell23
  · exact fast33Shell24
  · exact fast33Shell25
  · exact fast33Shell26
  · exact fast33Shell27
  · exact fast33Shell28
  · exact fast33Shell29
  · exact fast33Shell30
  · exact fast33Shell31
  · exact fast33Shell32
  · exact fast33Shell33
  · exact fast33Shell34
  · exact fast33Shell35
  · exact fast33Shell36
  · exact fast33Shell37
  · exact fast33Shell38
  · exact fast33Shell39
  · exact fast33Shell40
  · exact fast33Shell41
  · exact fast33Shell42
  · exact fast33Shell43
  · exact fast33Shell44
  · exact fast33Shell45
  · exact fast33Shell46
  · exact fast33Shell47
  · exact fast33Shell48
  · exact fast33Shell49
  · exact fast33Shell50
  · exact fast33Shell51
  · exact fast33Shell52
  · exact fast33Shell53
  · exact fast33Shell54
  · exact fast33Shell55
  · exact fast33Shell56
  · exact fast33Shell57
  · exact fast33Shell58
  · exact fast33Shell59
  · exact fast33Shell60

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private def endpointCert33 : endpointGuard 1 6 true := by
  have h := endpointSum_eq_table 1 19092 fast33Shells fast33Shells_correct
  unfold endpointGuard
  rw [show endpointMilli 1 6 true = 19092 by decide, h]
  decide +kernel

end A263979EndpointRuntime
namespace A263979EndpointRuntime

def fast34Shells : Fin 61 → Ball := ![⟨0,0,0⟩,⟨-970181813653620450187025870799491503336669087087062202840221792,14293192691223910170548555117547696850880741761103633477446758996,38982243808⟩,⟨886103705380559016250751542047258553290430881455505354094931904,9929589880121587911118957404028142636602053983818719484489579712,27927697984⟩,⟨0,0,0⟩,⟨107579215260854974017020647846856034096721408792043630624146432,257945372842214585098889840564190381078447731666120184932347904,19991714816⟩,⟨-23510057803091221862698457416285922459002762669922558670901408,-40302301667246945400785294438946666947798223893175937387564832,146102815488⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨8440003244588029157562764504606188469929853923343454093312,7867955331406313387720324691777944234882337381067590729728,14327709696⟩,⟨572276025255899612047710833981971378401974335292484688716,464339509688931131401393945033427177064267739531398690108,35237871288⟩,⟨-61482355496314858544280234310961108461821976911419834240,-44200779722171600529584364225053662756263123831353621504,104574001280⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-123174564479464870205975714046433000514880313571304,-66164537273387208571395832851855515193075877655184,7571170104⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1181515978862724281174001537587328134623513804800,507516507095161728121213705679496002111491014656,10501488640⟩,⟨-47124747540045836750753377998005343418949927016,-18979272665697067163150786753379882349527667184,14393670440⟩,⟨3224674131363141829490606168527087803068218176,1222534384598641634297247535915316668820831808,25835433408⟩,⟨0,0,0⟩,⟨-14188077082242685965261388294669693421142016,-4814836396576917756385774613468212032980992,76839399424⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨4690905335160008093901166677671715612,1261747789590554862806798259206982876,630738660552⟩,⟨-2076715519423486971981415136884864,-536366332412671902461296900487040,5609012608⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-27879791452242506097173843691896,-6433204577270283150699491679280,1417394404344⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1527025923739719046543704064,318434365508594662771785728,9340715008⟩,⟨0,0,0⟩,⟨-2601808062084772474534528,-509846408062506200572672,12606721408⟩,⟨0,0,0⟩,⟨7619735725663575849984,1408252727134024252416,23010739200⟩,⟨176780036232327539936,31768784436149528472,11751802024⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-61667975483817984,-10233713262526464,71371685888⟩,⟨2156040798550976,348888383674432,80789478760⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-11285759808,-2102249376,211276062288⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,283582090792⟩,⟨0,0,615001742784⟩,⟨0,0,0⟩,⟨0,0,5894221824⟩,⟨0,0,555572603224⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1539836890880⟩,⟨0,0,0⟩,⟨0,0,0⟩]

end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell0 : weightedShellBall 1 20438 0 = fast34Shells 0 := by decide +kernel

private def fast34Blocks1 : Fin 12 → Ball := ![⟨3993608195175936018858118658667934093604234637953177827953299905,5479741979268580223446010234710457271324913455609367402860509195,2448⟩,⟨-717826568681440806917267823923699140560377577302053562654730406,-2116482920199837476058418804593965652813242549155929198894093000,2055⟩,⟨-3716819624575552879174448862913681635727440091574992722618704123,1114783952428508606575391954632089371555967335978245369606997321,2475⟩,⟨244616527001912361631601793470789751096020764234810425701047214,-772836332576840441967508790367076587982291880508916543134607055,726⟩,⟨-47516129394839126093503708288853898099396177831635738315568003,-131697005657481161139820776647015047915683388922449957038683931,4042⟩,⟨1386079914791376198018623396467577370852368831102098002174973,-206045282351824023962785309172231174915714407854226543786242,10127⟩,⟨6067081207001641131466115024203837803812962428885737354207,-5455287546784260399928890306022420604505193618530245606332,126306⟩,⟨64579827436800629488160656197920653890044775329170731,112945757539260802341759405092000627820255399288476383,331077⟩,⟨1113872792804717166196509037519635646157720671954,642526586828681427142360416393637803603570694672,8813924⟩,⟨-48429180679301292834831418446868755460,44828726562623241941735708035754998170,21743976⟩,⟨-761530347738875250696016440,2070383723683297014136790568,2958260396⟩,⟨0,0,6756263400⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell1Block0 : fourCells 1 20438 1 0 = fast34Blocks1 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell1Block1 : fourCells 1 20438 1 1 = fast34Blocks1 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell1Block2 : fourCells 1 20438 1 2 = fast34Blocks1 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell1Block3 : fourCells 1 20438 1 3 = fast34Blocks1 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell1Block4 : fourCells 1 20438 1 4 = fast34Blocks1 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell1Block5 : fourCells 1 20438 1 5 = fast34Blocks1 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell1Block6 : fourCells 1 20438 1 6 = fast34Blocks1 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell1Block7 : fourCells 1 20438 1 7 = fast34Blocks1 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell1Block8 : fourCells 1 20438 1 8 = fast34Blocks1 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell1Block9 : fourCells 1 20438 1 9 = fast34Blocks1 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell1Block10 : fourCells 1 20438 1 10 = fast34Blocks1 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell1Block11 : fourCells 1 20438 1 11 = fast34Blocks1 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell1 : weightedShellBall 1 20438 1 = fast34Shells 1 := by
  apply shell_from_blocks 1 20438 1 fast34Blocks1 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast34Shell1Block0
  · exact fast34Shell1Block1
  · exact fast34Shell1Block2
  · exact fast34Shell1Block3
  · exact fast34Shell1Block4
  · exact fast34Shell1Block5
  · exact fast34Shell1Block6
  · exact fast34Shell1Block7
  · exact fast34Shell1Block8
  · exact fast34Shell1Block9
  · exact fast34Shell1Block10
  · exact fast34Shell1Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast34Blocks2 : Fin 12 → Ball := ![⟨54070218956694638057024440212788327587363656759843938043788809,162743891676085963405232754097286488688560175266885533539242577,128⟩,⟨-34457646098498478045671008847758544941726608544978163943754233,-9802801976350581227814335268881741627984364953754947013700340,93⟩,⟨-5756052367082834998570000214737317184507213272025414273910284,2269975890945488357963243077155242745431222180737332439387524,294⟩,⟨-10901236321286012941606020315208813908862858850335343694491,-60962777905566242843264741061900266414832290575133497853042,567⟩,⟨-248863126396196868958159196275658838481276915675918815850,-260932876016106787257463904065840766175353986459560789418,5843⟩,⟨4905564888096633648469220447646378007398822073743992,-2999427035052528283998512870865916728621754117720612,15047⟩,⟨26937848490182062194824979503319557835354750438,-50039464904059831328038378948889321556000168366,392764⟩,⟨2043176018541706702509567173885294590,2081175545876372655141065703760875224,975223⟩,⟨92447907879144091280330340,30953279124738772395876136,131765254⟩,⟨0,0,303215068⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell2Block0 : fourCells 1 20438 2 0 = fast34Blocks2 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell2Block1 : fourCells 1 20438 2 1 = fast34Blocks2 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell2Block2 : fourCells 1 20438 2 2 = fast34Blocks2 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell2Block3 : fourCells 1 20438 2 3 = fast34Blocks2 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell2Block4 : fourCells 1 20438 2 4 = fast34Blocks2 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell2Block5 : fourCells 1 20438 2 5 = fast34Blocks2 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell2Block6 : fourCells 1 20438 2 6 = fast34Blocks2 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell2Block7 : fourCells 1 20438 2 7 = fast34Blocks2 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell2Block8 : fourCells 1 20438 2 8 = fast34Blocks2 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell2Block9 : fourCells 1 20438 2 9 = fast34Blocks2 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell2Block10 : fourCells 1 20438 2 10 = fast34Blocks2 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell2Block11 : fourCells 1 20438 2 11 = fast34Blocks2 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell2 : weightedShellBall 1 20438 2 = fast34Shells 2 := by
  apply shell_from_blocks 1 20438 2 fast34Blocks2 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast34Shell2Block0
  · exact fast34Shell2Block1
  · exact fast34Shell2Block2
  · exact fast34Shell2Block3
  · exact fast34Shell2Block4
  · exact fast34Shell2Block5
  · exact fast34Shell2Block6
  · exact fast34Shell2Block7
  · exact fast34Shell2Block8
  · exact fast34Shell2Block9
  · exact fast34Shell2Block10
  · exact fast34Shell2Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell3 : weightedShellBall 1 20438 3 = fast34Shells 3 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast34Blocks4 : Fin 12 → Ball := ![⟨107747918469588894957263285256178075200775249786129648961424,251327751742785985510929329809429285874328337286470471900757,74⟩,⟨-2678887219747619359312688024405077126805416156395077923423,560694383942996150405198327923612951338877391632321566679,87⟩,⟨-11203707792795704706263565833036618806405142643422846752,11332252307855473434838270740810588496908152090252218208,377⟩,⟨-138867548865048305737764247839788139506026081683188,-212810531344160700840692614740870372852079429742589,790⟩,⟨-2245464699390799294412865304706003243368353188,-1125029973962682499352457211636197039539135101,17730⟩,⟨89284064043800144003270018208981943,-92958934569070086145864028555961249,43925⟩,⟨1247364914525640200894577,-4124074354961850027748709,5865479⟩,⟨0,0,13594697⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell4Block0 : fourCells 1 20438 4 0 = fast34Blocks4 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell4Block1 : fourCells 1 20438 4 1 = fast34Blocks4 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell4Block2 : fourCells 1 20438 4 2 = fast34Blocks4 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell4Block3 : fourCells 1 20438 4 3 = fast34Blocks4 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell4Block4 : fourCells 1 20438 4 4 = fast34Blocks4 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell4Block5 : fourCells 1 20438 4 5 = fast34Blocks4 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell4Block6 : fourCells 1 20438 4 6 = fast34Blocks4 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell4Block7 : fourCells 1 20438 4 7 = fast34Blocks4 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell4Block8 : fourCells 1 20438 4 8 = fast34Blocks4 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell4Block9 : fourCells 1 20438 4 9 = fast34Blocks4 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell4Block10 : fourCells 1 20438 4 10 = fast34Blocks4 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell4Block11 : fourCells 1 20438 4 11 = fast34Blocks4 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell4 : weightedShellBall 1 20438 4 = fast34Shells 4 := by
  apply shell_from_blocks 1 20438 4 fast34Blocks4 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast34Shell4Block0
  · exact fast34Shell4Block1
  · exact fast34Shell4Block2
  · exact fast34Shell4Block3
  · exact fast34Shell4Block4
  · exact fast34Shell4Block5
  · exact fast34Shell4Block6
  · exact fast34Shell4Block7
  · exact fast34Shell4Block8
  · exact fast34Shell4Block9
  · exact fast34Shell4Block10
  · exact fast34Shell4Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast34Blocks5 : Fin 12 → Ball := ![⟨5596953757447625092888203497265448435713843540159790022745,9551895296952751499328796807933559575660904862037095883243,76⟩,⟨-20548909429994654607431926787889866218646033468235830766,7453989464166285228390106993598607360217624358656770162,89⟩,⟨-15426021465159353958277837573626720048462969524994158,20179262026767428322480303015949978007598714335044263,456⟩,⟨-10581339064329018794991886485861186354337809695,-13160535841178035575699770406870687002767521419,975⟩,⟨-6584861547022396239046810709471563339326,-2675333627455987580694226790514346845607,33410⟩,⟨439819143377364850154347568,-510750636594262152996792226,81430⟩,⟨10480130950620,-40606974311764,24949031⟩,⟨0,0,9588901⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell5Block0 : fourCells 1 20438 5 0 = fast34Blocks5 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell5Block1 : fourCells 1 20438 5 1 = fast34Blocks5 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell5Block2 : fourCells 1 20438 5 2 = fast34Blocks5 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell5Block3 : fourCells 1 20438 5 3 = fast34Blocks5 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell5Block4 : fourCells 1 20438 5 4 = fast34Blocks5 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell5Block5 : fourCells 1 20438 5 5 = fast34Blocks5 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell5Block6 : fourCells 1 20438 5 6 = fast34Blocks5 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell5Block7 : fourCells 1 20438 5 7 = fast34Blocks5 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell5Block8 : fourCells 1 20438 5 8 = fast34Blocks5 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell5Block9 : fourCells 1 20438 5 9 = fast34Blocks5 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell5Block10 : fourCells 1 20438 5 10 = fast34Blocks5 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell5Block11 : fourCells 1 20438 5 11 = fast34Blocks5 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell5 : weightedShellBall 1 20438 5 = fast34Shells 5 := by
  apply shell_from_blocks 1 20438 5 fast34Blocks5 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast34Shell5Block0
  · exact fast34Shell5Block1
  · exact fast34Shell5Block2
  · exact fast34Shell5Block3
  · exact fast34Shell5Block4
  · exact fast34Shell5Block5
  · exact fast34Shell5Block6
  · exact fast34Shell5Block7
  · exact fast34Shell5Block8
  · exact fast34Shell5Block9
  · exact fast34Shell5Block10
  · exact fast34Shell5Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell6 : weightedShellBall 1 20438 6 = fast34Shells 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell7 : weightedShellBall 1 20438 7 = fast34Shells 7 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast34Blocks8 : Fin 12 → Ball := ![⟨515146137505561566941734841822286896271124707053925091,480215472197838150762517709540065563962937143128207412,80⟩,⟨-9220674840585338436641199871144356783742053345587,6410721912759345289560105281684960147253139184201,98⟩,⟨-46783655087676636179493182237242955338347766,100653959751993049511310962500877054120511260,927⟩,⟨-4222363722146211160877789556006858,-3823470293208545408664116012368289,2099⟩,⟨-183800537103159355281637,-49749335467171956858392,261715⟩,⟨0,0,609575⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell8Block0 : fourCells 1 20438 8 0 = fast34Blocks8 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell8Block1 : fourCells 1 20438 8 1 = fast34Blocks8 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell8Block2 : fourCells 1 20438 8 2 = fast34Blocks8 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell8Block3 : fourCells 1 20438 8 3 = fast34Blocks8 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell8Block4 : fourCells 1 20438 8 4 = fast34Blocks8 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell8Block5 : fourCells 1 20438 8 5 = fast34Blocks8 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell8Block6 : fourCells 1 20438 8 6 = fast34Blocks8 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell8Block7 : fourCells 1 20438 8 7 = fast34Blocks8 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell8Block8 : fourCells 1 20438 8 8 = fast34Blocks8 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell8Block9 : fourCells 1 20438 8 9 = fast34Blocks8 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell8Block10 : fourCells 1 20438 8 10 = fast34Blocks8 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell8Block11 : fourCells 1 20438 8 11 = fast34Blocks8 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell8 : weightedShellBall 1 20438 8 = fast34Shells 8 := by
  apply shell_from_blocks 1 20438 8 fast34Blocks8 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast34Shell8Block0
  · exact fast34Shell8Block1
  · exact fast34Shell8Block2
  · exact fast34Shell8Block3
  · exact fast34Shell8Block4
  · exact fast34Shell8Block5
  · exact fast34Shell8Block6
  · exact fast34Shell8Block7
  · exact fast34Shell8Block8
  · exact fast34Shell8Block9
  · exact fast34Shell8Block10
  · exact fast34Shell8Block11

private def fast34Blocks9 : Fin 12 → Ball := ![⟨21806047619513635445234972321826341459356448197186156,17693112270209484564748559059467427389374068518426394,83⟩,⟨-71958114392444285628346959366538664928623047757,56061006164765918579230585717938975000033607783,106⟩,⟨-70954171208488329551221797556668355453384,171758511178651879302411107419397871627276,1225⟩,⟨-311750255114750562917408025231,-265667243562045785156664260097,2804⟩,⟨-573380715425791445,-141230538096110749,536729⟩,⟨0,0,801755⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell9Block0 : fourCells 1 20438 9 0 = fast34Blocks9 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell9Block1 : fourCells 1 20438 9 1 = fast34Blocks9 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell9Block2 : fourCells 1 20438 9 2 = fast34Blocks9 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell9Block3 : fourCells 1 20438 9 3 = fast34Blocks9 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell9Block4 : fourCells 1 20438 9 4 = fast34Blocks9 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell9Block5 : fourCells 1 20438 9 5 = fast34Blocks9 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell9Block6 : fourCells 1 20438 9 6 = fast34Blocks9 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell9Block7 : fourCells 1 20438 9 7 = fast34Blocks9 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell9Block8 : fourCells 1 20438 9 8 = fast34Blocks9 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell9Block9 : fourCells 1 20438 9 9 = fast34Blocks9 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell9Block10 : fourCells 1 20438 9 10 = fast34Blocks9 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell9Block11 : fourCells 1 20438 9 11 = fast34Blocks9 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell9 : weightedShellBall 1 20438 9 = fast34Shells 9 := by
  apply shell_from_blocks 1 20438 9 fast34Blocks9 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast34Shell9Block0
  · exact fast34Shell9Block1
  · exact fast34Shell9Block2
  · exact fast34Shell9Block3
  · exact fast34Shell9Block4
  · exact fast34Shell9Block5
  · exact fast34Shell9Block6
  · exact fast34Shell9Block7
  · exact fast34Shell9Block8
  · exact fast34Shell9Block9
  · exact fast34Shell9Block10
  · exact fast34Shell9Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast34Blocks10 : Fin 12 → Ball := ![⟨911444405043165238478605615657876570257284819801992,655253009943422480972665049713631923467007363616226,86⟩,⟨-567633264649352822548965572210708112326677842,484514472209011238100848419670633474918184000,109⟩,⟨-109635848383934347590389979155639056035,294359612639269547933515652865612625470,1647⟩,⟨-23133359776289302042982328,-18766091864433572073172946,3795⟩,⟨-1807420914122,-410252120966,1112342⟩,⟨0,0,432276⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell10Block0 : fourCells 1 20438 10 0 = fast34Blocks10 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell10Block1 : fourCells 1 20438 10 1 = fast34Blocks10 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell10Block2 : fourCells 1 20438 10 2 = fast34Blocks10 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell10Block3 : fourCells 1 20438 10 3 = fast34Blocks10 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell10Block4 : fourCells 1 20438 10 4 = fast34Blocks10 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell10Block5 : fourCells 1 20438 10 5 = fast34Blocks10 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell10Block6 : fourCells 1 20438 10 6 = fast34Blocks10 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell10Block7 : fourCells 1 20438 10 7 = fast34Blocks10 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell10Block8 : fourCells 1 20438 10 8 = fast34Blocks10 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell10Block9 : fourCells 1 20438 10 9 = fast34Blocks10 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell10Block10 : fourCells 1 20438 10 10 = fast34Blocks10 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell10Block11 : fourCells 1 20438 10 11 = fast34Blocks10 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell10 : weightedShellBall 1 20438 10 = fast34Shells 10 := by
  apply shell_from_blocks 1 20438 10 fast34Blocks10 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast34Shell10Block0
  · exact fast34Shell10Block1
  · exact fast34Shell10Block2
  · exact fast34Shell10Block3
  · exact fast34Shell10Block4
  · exact fast34Shell10Block5
  · exact fast34Shell10Block6
  · exact fast34Shell10Block7
  · exact fast34Shell10Block8
  · exact fast34Shell10Block9
  · exact fast34Shell10Block10
  · exact fast34Shell10Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell11 : weightedShellBall 1 20438 11 = fast34Shells 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell12 : weightedShellBall 1 20438 12 = fast34Shells 12 := by decide +kernel

private def fast34Blocks13 : Fin 12 → Ball := ![⟨64421843641731246825285539362321862835827108102,34604883206165101059017648640886908078148045730,98⟩,⟨-294730791254969115568297551032932290699,305020675958776561452468349087296794391,130⟩,⟨-441668037786475661633203305329,1523730807088577550778663855793,4312⟩,⟨-9733038628407,-7110910015132,9959⟩,⟨0,0,3945318⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell13Block0 : fourCells 1 20438 13 0 = fast34Blocks13 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell13Block1 : fourCells 1 20438 13 1 = fast34Blocks13 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell13Block2 : fourCells 1 20438 13 2 = fast34Blocks13 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell13Block3 : fourCells 1 20438 13 3 = fast34Blocks13 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell13Block4 : fourCells 1 20438 13 4 = fast34Blocks13 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell13Block5 : fourCells 1 20438 13 5 = fast34Blocks13 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell13Block6 : fourCells 1 20438 13 6 = fast34Blocks13 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell13Block7 : fourCells 1 20438 13 7 = fast34Blocks13 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell13Block8 : fourCells 1 20438 13 8 = fast34Blocks13 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell13Block9 : fourCells 1 20438 13 9 = fast34Blocks13 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell13Block10 : fourCells 1 20438 13 10 = fast34Blocks13 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell13Block11 : fourCells 1 20438 13 11 = fast34Blocks13 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell13 : weightedShellBall 1 20438 13 = fast34Shells 13 := by
  apply shell_from_blocks 1 20438 13 fast34Blocks13 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast34Shell13Block0
  · exact fast34Shell13Block1
  · exact fast34Shell13Block2
  · exact fast34Shell13Block3
  · exact fast34Shell13Block4
  · exact fast34Shell13Block5
  · exact fast34Shell13Block6
  · exact fast34Shell13Block7
  · exact fast34Shell13Block8
  · exact fast34Shell13Block9
  · exact fast34Shell13Block10
  · exact fast34Shell13Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell14 : weightedShellBall 1 20438 14 = fast34Shells 14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell15 : weightedShellBall 1 20438 15 = fast34Shells 15 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast34Blocks16 : Fin 12 → Ball := ![⟨4507125774023301098652420291497176769754883,1936021831683978031070991231998000001871335,116⟩,⟨-163421486017703856322310153591646,191486324851968375312815807898064,165⟩,⟨-1959104900940321365287,8183984301031122113425,12113⟩,⟨0,0,27666⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell16Block0 : fourCells 1 20438 16 0 = fast34Blocks16 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell16Block1 : fourCells 1 20438 16 1 = fast34Blocks16 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell16Block2 : fourCells 1 20438 16 2 = fast34Blocks16 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell16Block3 : fourCells 1 20438 16 3 = fast34Blocks16 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell16Block4 : fourCells 1 20438 16 4 = fast34Blocks16 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell16Block5 : fourCells 1 20438 16 5 = fast34Blocks16 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell16Block6 : fourCells 1 20438 16 6 = fast34Blocks16 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell16Block7 : fourCells 1 20438 16 7 = fast34Blocks16 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell16Block8 : fourCells 1 20438 16 8 = fast34Blocks16 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell16Block9 : fourCells 1 20438 16 9 = fast34Blocks16 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell16Block10 : fourCells 1 20438 16 10 = fast34Blocks16 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell16Block11 : fourCells 1 20438 16 11 = fast34Blocks16 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell16 : weightedShellBall 1 20438 16 = fast34Shells 16 := by
  apply shell_from_blocks 1 20438 16 fast34Blocks16 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast34Shell16Block0
  · exact fast34Shell16Block1
  · exact fast34Shell16Block2
  · exact fast34Shell16Block3
  · exact fast34Shell16Block4
  · exact fast34Shell16Block5
  · exact fast34Shell16Block6
  · exact fast34Shell16Block7
  · exact fast34Shell16Block8
  · exact fast34Shell16Block9
  · exact fast34Shell16Block10
  · exact fast34Shell16Block11

private def fast34Blocks17 : Fin 12 → Ball := ![⟨185946319093050234512886433029076361475903,74889014273180457631755242719551422027599,125⟩,⟨-1357643400658274038618507458850,1643034125983046075464062540288,182⟩,⟨-3270270780214970090,14428909851629093875,17261⟩,⟨0,0,39227⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell17Block0 : fourCells 1 20438 17 0 = fast34Blocks17 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell17Block1 : fourCells 1 20438 17 1 = fast34Blocks17 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell17Block2 : fourCells 1 20438 17 2 = fast34Blocks17 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell17Block3 : fourCells 1 20438 17 3 = fast34Blocks17 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell17Block4 : fourCells 1 20438 17 4 = fast34Blocks17 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell17Block5 : fourCells 1 20438 17 5 = fast34Blocks17 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell17Block6 : fourCells 1 20438 17 6 = fast34Blocks17 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell17Block7 : fourCells 1 20438 17 7 = fast34Blocks17 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell17Block8 : fourCells 1 20438 17 8 = fast34Blocks17 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell17Block9 : fourCells 1 20438 17 9 = fast34Blocks17 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell17Block10 : fourCells 1 20438 17 10 = fast34Blocks17 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell17Block11 : fourCells 1 20438 17 11 = fast34Blocks17 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell17 : weightedShellBall 1 20438 17 = fast34Shells 17 := by
  apply shell_from_blocks 1 20438 17 fast34Blocks17 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast34Shell17Block0
  · exact fast34Shell17Block1
  · exact fast34Shell17Block2
  · exact fast34Shell17Block3
  · exact fast34Shell17Block4
  · exact fast34Shell17Block5
  · exact fast34Shell17Block6
  · exact fast34Shell17Block7
  · exact fast34Shell17Block8
  · exact fast34Shell17Block9
  · exact fast34Shell17Block10
  · exact fast34Shell17Block11

private def fast34Blocks18 : Fin 12 → Ball := ![⟨7679550876790647038634318571094194215101,2911461630736344696136911526619200786771,134⟩,⟨-11331220041000870531738223018,14116443307430092238618970951,201⟩,⟨-5494612791775814,25512475334174655,24699⟩,⟨0,0,36493⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell18Block0 : fourCells 1 20438 18 0 = fast34Blocks18 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell18Block1 : fourCells 1 20438 18 1 = fast34Blocks18 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell18Block2 : fourCells 1 20438 18 2 = fast34Blocks18 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell18Block3 : fourCells 1 20438 18 3 = fast34Blocks18 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell18Block4 : fourCells 1 20438 18 4 = fast34Blocks18 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell18Block5 : fourCells 1 20438 18 5 = fast34Blocks18 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell18Block6 : fourCells 1 20438 18 6 = fast34Blocks18 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell18Block7 : fourCells 1 20438 18 7 = fast34Blocks18 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell18Block8 : fourCells 1 20438 18 8 = fast34Blocks18 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell18Block9 : fourCells 1 20438 18 9 = fast34Blocks18 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell18Block10 : fourCells 1 20438 18 10 = fast34Blocks18 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell18Block11 : fourCells 1 20438 18 11 = fast34Blocks18 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell18 : weightedShellBall 1 20438 18 = fast34Shells 18 := by
  apply shell_from_blocks 1 20438 18 fast34Blocks18 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast34Shell18Block0
  · exact fast34Shell18Block1
  · exact fast34Shell18Block2
  · exact fast34Shell18Block3
  · exact fast34Shell18Block4
  · exact fast34Shell18Block5
  · exact fast34Shell18Block6
  · exact fast34Shell18Block7
  · exact fast34Shell18Block8
  · exact fast34Shell18Block9
  · exact fast34Shell18Block10
  · exact fast34Shell18Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell19 : weightedShellBall 1 20438 19 = fast34Shells 19 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast34Blocks20 : Fin 12 → Ball := ![⟨13145677443670270515781148643535132127,4461089818340648453516882786657869242,160⟩,⟨-798966492178507726611955,1046277479780340713328114,250⟩,⟨-15776857476,80375530171,51032⟩,⟨0,0,19752⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell20Block0 : fourCells 1 20438 20 0 = fast34Blocks20 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell20Block1 : fourCells 1 20438 20 1 = fast34Blocks20 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell20Block2 : fourCells 1 20438 20 2 = fast34Blocks20 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell20Block3 : fourCells 1 20438 20 3 = fast34Blocks20 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell20Block4 : fourCells 1 20438 20 4 = fast34Blocks20 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell20Block5 : fourCells 1 20438 20 5 = fast34Blocks20 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell20Block6 : fourCells 1 20438 20 6 = fast34Blocks20 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell20Block7 : fourCells 1 20438 20 7 = fast34Blocks20 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell20Block8 : fourCells 1 20438 20 8 = fast34Blocks20 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell20Block9 : fourCells 1 20438 20 9 = fast34Blocks20 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell20Block10 : fourCells 1 20438 20 10 = fast34Blocks20 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell20Block11 : fourCells 1 20438 20 11 = fast34Blocks20 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell20 : weightedShellBall 1 20438 20 = fast34Shells 20 := by
  apply shell_from_blocks 1 20438 20 fast34Blocks20 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast34Shell20Block0
  · exact fast34Shell20Block1
  · exact fast34Shell20Block2
  · exact fast34Shell20Block3
  · exact fast34Shell20Block4
  · exact fast34Shell20Block5
  · exact fast34Shell20Block6
  · exact fast34Shell20Block7
  · exact fast34Shell20Block8
  · exact fast34Shell20Block9
  · exact fast34Shell20Block10
  · exact fast34Shell20Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell21 : weightedShellBall 1 20438 21 = fast34Shells 21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell22 : weightedShellBall 1 20438 22 = fast34Shells 22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell23 : weightedShellBall 1 20438 23 = fast34Shells 23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell24 : weightedShellBall 1 20438 24 = fast34Shells 24 := by decide +kernel

private def fast34Blocks25 : Fin 12 → Ball := ![⟨1628128539423652452777383514021,437929874727906747757276983275,283⟩,⟨-35247119121688,50608521790834,481⟩,⟨0,0,218154⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell25Block0 : fourCells 1 20438 25 0 = fast34Blocks25 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell25Block1 : fourCells 1 20438 25 1 = fast34Blocks25 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell25Block2 : fourCells 1 20438 25 2 = fast34Blocks25 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell25Block3 : fourCells 1 20438 25 3 = fast34Blocks25 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell25Block4 : fourCells 1 20438 25 4 = fast34Blocks25 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell25Block5 : fourCells 1 20438 25 5 = fast34Blocks25 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell25Block6 : fourCells 1 20438 25 6 = fast34Blocks25 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell25Block7 : fourCells 1 20438 25 7 = fast34Blocks25 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell25Block8 : fourCells 1 20438 25 8 = fast34Blocks25 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell25Block9 : fourCells 1 20438 25 9 = fast34Blocks25 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell25Block10 : fourCells 1 20438 25 10 = fast34Blocks25 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell25Block11 : fourCells 1 20438 25 11 = fast34Blocks25 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell25 : weightedShellBall 1 20438 25 = fast34Shells 25 := by
  apply shell_from_blocks 1 20438 25 fast34Blocks25 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast34Shell25Block0
  · exact fast34Shell25Block1
  · exact fast34Shell25Block2
  · exact fast34Shell25Block3
  · exact fast34Shell25Block4
  · exact fast34Shell25Block5
  · exact fast34Shell25Block6
  · exact fast34Shell25Block7
  · exact fast34Shell25Block8
  · exact fast34Shell25Block9
  · exact fast34Shell25Block10
  · exact fast34Shell25Block11

private def fast34Blocks26 : Fin 12 → Ball := ![⟨67884267763581556655486509299,17532895280225937795033108881,321⟩,⟨-301491506132,439188154864,558⟩,⟨0,0,182470⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell26Block0 : fourCells 1 20438 26 0 = fast34Blocks26 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell26Block1 : fourCells 1 20438 26 1 = fast34Blocks26 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell26Block2 : fourCells 1 20438 26 2 = fast34Blocks26 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell26Block3 : fourCells 1 20438 26 3 = fast34Blocks26 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell26Block4 : fourCells 1 20438 26 4 = fast34Blocks26 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell26Block5 : fourCells 1 20438 26 5 = fast34Blocks26 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell26Block6 : fourCells 1 20438 26 6 = fast34Blocks26 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell26Block7 : fourCells 1 20438 26 7 = fast34Blocks26 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell26Block8 : fourCells 1 20438 26 8 = fast34Blocks26 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell26Block9 : fourCells 1 20438 26 9 = fast34Blocks26 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell26Block10 : fourCells 1 20438 26 10 = fast34Blocks26 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell26Block11 : fourCells 1 20438 26 11 = fast34Blocks26 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell26 : weightedShellBall 1 20438 26 = fast34Shells 26 := by
  apply shell_from_blocks 1 20438 26 fast34Blocks26 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast34Shell26Block0
  · exact fast34Shell26Block1
  · exact fast34Shell26Block2
  · exact fast34Shell26Block3
  · exact fast34Shell26Block4
  · exact fast34Shell26Block5
  · exact fast34Shell26Block6
  · exact fast34Shell26Block7
  · exact fast34Shell26Block8
  · exact fast34Shell26Block9
  · exact fast34Shell26Block10
  · exact fast34Shell26Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell27 : weightedShellBall 1 20438 27 = fast34Shells 27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell28 : weightedShellBall 1 20438 28 = fast34Shells 28 := by decide +kernel

private def fast34Blocks29 : Fin 12 → Ball := ![⟨4950816687048244559787557,1142390775300546502700120,494⟩,⟨-190884,288770,883⟩,⟨0,0,250320⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell29Block0 : fourCells 1 20438 29 0 = fast34Blocks29 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell29Block1 : fourCells 1 20438 29 1 = fast34Blocks29 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell29Block2 : fourCells 1 20438 29 2 = fast34Blocks29 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell29Block3 : fourCells 1 20438 29 3 = fast34Blocks29 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell29Block4 : fourCells 1 20438 29 4 = fast34Blocks29 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell29Block5 : fourCells 1 20438 29 5 = fast34Blocks29 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell29Block6 : fourCells 1 20438 29 6 = fast34Blocks29 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell29Block7 : fourCells 1 20438 29 7 = fast34Blocks29 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell29Block8 : fourCells 1 20438 29 8 = fast34Blocks29 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell29Block9 : fourCells 1 20438 29 9 = fast34Blocks29 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell29Block10 : fourCells 1 20438 29 10 = fast34Blocks29 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell29Block11 : fourCells 1 20438 29 11 = fast34Blocks29 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell29 : weightedShellBall 1 20438 29 = fast34Shells 29 := by
  apply shell_from_blocks 1 20438 29 fast34Blocks29 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast34Shell29Block0
  · exact fast34Shell29Block1
  · exact fast34Shell29Block2
  · exact fast34Shell29Block3
  · exact fast34Shell29Block4
  · exact fast34Shell29Block5
  · exact fast34Shell29Block6
  · exact fast34Shell29Block7
  · exact fast34Shell29Block8
  · exact fast34Shell29Block9
  · exact fast34Shell29Block10
  · exact fast34Shell29Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell30 : weightedShellBall 1 20438 30 = fast34Shells 30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell31 : weightedShellBall 1 20438 31 = fast34Shells 31 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast34Blocks32 : Fin 12 → Ball := ![⟨364071350989274751316,75920668961666742032,789⟩,⟨0,0,1438⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell32Block0 : fourCells 1 20438 32 0 = fast34Blocks32 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell32Block1 : fourCells 1 20438 32 1 = fast34Blocks32 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell32Block2 : fourCells 1 20438 32 2 = fast34Blocks32 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell32Block3 : fourCells 1 20438 32 3 = fast34Blocks32 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell32Block4 : fourCells 1 20438 32 4 = fast34Blocks32 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell32Block5 : fourCells 1 20438 32 5 = fast34Blocks32 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell32Block6 : fourCells 1 20438 32 6 = fast34Blocks32 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell32Block7 : fourCells 1 20438 32 7 = fast34Blocks32 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell32Block8 : fourCells 1 20438 32 8 = fast34Blocks32 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell32Block9 : fourCells 1 20438 32 9 = fast34Blocks32 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell32Block10 : fourCells 1 20438 32 10 = fast34Blocks32 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell32Block11 : fourCells 1 20438 32 11 = fast34Blocks32 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell32 : weightedShellBall 1 20438 32 = fast34Shells 32 := by
  apply shell_from_blocks 1 20438 32 fast34Blocks32 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast34Shell32Block0
  · exact fast34Shell32Block1
  · exact fast34Shell32Block2
  · exact fast34Shell32Block3
  · exact fast34Shell32Block4
  · exact fast34Shell32Block5
  · exact fast34Shell32Block6
  · exact fast34Shell32Block7
  · exact fast34Shell32Block8
  · exact fast34Shell32Block9
  · exact fast34Shell32Block10
  · exact fast34Shell32Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell33 : weightedShellBall 1 20438 33 = fast34Shells 33 := by decide +kernel

private def fast34Blocks34 : Fin 12 → Ball := ![⟨641643533098812619,125735505002946106,1100⟩,⟨0,0,2009⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell34Block0 : fourCells 1 20438 34 0 = fast34Blocks34 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell34Block1 : fourCells 1 20438 34 1 = fast34Blocks34 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell34Block2 : fourCells 1 20438 34 2 = fast34Blocks34 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell34Block3 : fourCells 1 20438 34 3 = fast34Blocks34 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell34Block4 : fourCells 1 20438 34 4 = fast34Blocks34 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell34Block5 : fourCells 1 20438 34 5 = fast34Blocks34 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell34Block6 : fourCells 1 20438 34 6 = fast34Blocks34 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell34Block7 : fourCells 1 20438 34 7 = fast34Blocks34 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell34Block8 : fourCells 1 20438 34 8 = fast34Blocks34 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell34Block9 : fourCells 1 20438 34 9 = fast34Blocks34 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell34Block10 : fourCells 1 20438 34 10 = fast34Blocks34 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell34Block11 : fourCells 1 20438 34 11 = fast34Blocks34 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell34 : weightedShellBall 1 20438 34 = fast34Shells 34 := by
  apply shell_from_blocks 1 20438 34 fast34Blocks34 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast34Shell34Block0
  · exact fast34Shell34Block1
  · exact fast34Shell34Block2
  · exact fast34Shell34Block3
  · exact fast34Shell34Block4
  · exact fast34Shell34Block5
  · exact fast34Shell34Block6
  · exact fast34Shell34Block7
  · exact fast34Shell34Block8
  · exact fast34Shell34Block9
  · exact fast34Shell34Block10
  · exact fast34Shell34Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell35 : weightedShellBall 1 20438 35 = fast34Shells 35 := by decide +kernel

private def fast34Blocks36 : Fin 12 → Ball := ![⟨1134148478828431,209609328431919,1540⟩,⟨0,0,1885⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell36Block0 : fourCells 1 20438 36 0 = fast34Blocks36 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell36Block1 : fourCells 1 20438 36 1 = fast34Blocks36 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell36Block2 : fourCells 1 20438 36 2 = fast34Blocks36 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell36Block3 : fourCells 1 20438 36 3 = fast34Blocks36 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell36Block4 : fourCells 1 20438 36 4 = fast34Blocks36 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell36Block5 : fourCells 1 20438 36 5 = fast34Blocks36 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell36Block6 : fourCells 1 20438 36 6 = fast34Blocks36 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell36Block7 : fourCells 1 20438 36 7 = fast34Blocks36 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell36Block8 : fourCells 1 20438 36 8 = fast34Blocks36 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell36Block9 : fourCells 1 20438 36 9 = fast34Blocks36 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell36Block10 : fourCells 1 20438 36 10 = fast34Blocks36 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell36Block11 : fourCells 1 20438 36 11 = fast34Blocks36 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell36 : weightedShellBall 1 20438 36 = fast34Shells 36 := by
  apply shell_from_blocks 1 20438 36 fast34Blocks36 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast34Shell36Block0
  · exact fast34Shell36Block1
  · exact fast34Shell36Block2
  · exact fast34Shell36Block3
  · exact fast34Shell36Block4
  · exact fast34Shell36Block5
  · exact fast34Shell36Block6
  · exact fast34Shell36Block7
  · exact fast34Shell36Block8
  · exact fast34Shell36Block9
  · exact fast34Shell36Block10
  · exact fast34Shell36Block11

private def fast34Blocks37 : Fin 12 → Ball := ![⟨47730812161372,8577608166819,1829⟩,⟨0,0,1344⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell37Block0 : fourCells 1 20438 37 0 = fast34Blocks37 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell37Block1 : fourCells 1 20438 37 1 = fast34Blocks37 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell37Block2 : fourCells 1 20438 37 2 = fast34Blocks37 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell37Block3 : fourCells 1 20438 37 3 = fast34Blocks37 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell37Block4 : fourCells 1 20438 37 4 = fast34Blocks37 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell37Block5 : fourCells 1 20438 37 5 = fast34Blocks37 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell37Block6 : fourCells 1 20438 37 6 = fast34Blocks37 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell37Block7 : fourCells 1 20438 37 7 = fast34Blocks37 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell37Block8 : fourCells 1 20438 37 8 = fast34Blocks37 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell37Block9 : fourCells 1 20438 37 9 = fast34Blocks37 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell37Block10 : fourCells 1 20438 37 10 = fast34Blocks37 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell37Block11 : fourCells 1 20438 37 11 = fast34Blocks37 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell37 : weightedShellBall 1 20438 37 = fast34Shells 37 := by
  apply shell_from_blocks 1 20438 37 fast34Blocks37 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast34Shell37Block0
  · exact fast34Shell37Block1
  · exact fast34Shell37Block2
  · exact fast34Shell37Block3
  · exact fast34Shell37Block4
  · exact fast34Shell37Block5
  · exact fast34Shell37Block6
  · exact fast34Shell37Block7
  · exact fast34Shell37Block8
  · exact fast34Shell37Block9
  · exact fast34Shell37Block10
  · exact fast34Shell37Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell38 : weightedShellBall 1 20438 38 = fast34Shells 38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell39 : weightedShellBall 1 20438 39 = fast34Shells 39 := by decide +kernel

private def fast34Blocks40 : Fin 12 → Ball := ![⟨3571076394,592615074,3099⟩,⟨0,0,1034⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell40Block0 : fourCells 1 20438 40 0 = fast34Blocks40 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell40Block1 : fourCells 1 20438 40 1 = fast34Blocks40 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell40Block2 : fourCells 1 20438 40 2 = fast34Blocks40 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell40Block3 : fourCells 1 20438 40 3 = fast34Blocks40 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell40Block4 : fourCells 1 20438 40 4 = fast34Blocks40 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell40Block5 : fourCells 1 20438 40 5 = fast34Blocks40 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell40Block6 : fourCells 1 20438 40 6 = fast34Blocks40 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell40Block7 : fourCells 1 20438 40 7 = fast34Blocks40 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell40Block8 : fourCells 1 20438 40 8 = fast34Blocks40 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell40Block9 : fourCells 1 20438 40 9 = fast34Blocks40 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell40Block10 : fourCells 1 20438 40 10 = fast34Blocks40 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell40Block11 : fourCells 1 20438 40 11 = fast34Blocks40 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell40 : weightedShellBall 1 20438 40 = fast34Shells 40 := by
  apply shell_from_blocks 1 20438 40 fast34Blocks40 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast34Shell40Block0
  · exact fast34Shell40Block1
  · exact fast34Shell40Block2
  · exact fast34Shell40Block3
  · exact fast34Shell40Block4
  · exact fast34Shell40Block5
  · exact fast34Shell40Block6
  · exact fast34Shell40Block7
  · exact fast34Shell40Block8
  · exact fast34Shell40Block9
  · exact fast34Shell40Block10
  · exact fast34Shell40Block11

private def fast34Blocks41 : Fin 12 → Ball := ![⟨150648952,24377864,3710⟩,⟨0,0,1935⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell41Block0 : fourCells 1 20438 41 0 = fast34Blocks41 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell41Block1 : fourCells 1 20438 41 1 = fast34Blocks41 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell41Block2 : fourCells 1 20438 41 2 = fast34Blocks41 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell41Block3 : fourCells 1 20438 41 3 = fast34Blocks41 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell41Block4 : fourCells 1 20438 41 4 = fast34Blocks41 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell41Block5 : fourCells 1 20438 41 5 = fast34Blocks41 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell41Block6 : fourCells 1 20438 41 6 = fast34Blocks41 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell41Block7 : fourCells 1 20438 41 7 = fast34Blocks41 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell41Block8 : fourCells 1 20438 41 8 = fast34Blocks41 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell41Block9 : fourCells 1 20438 41 9 = fast34Blocks41 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell41Block10 : fourCells 1 20438 41 10 = fast34Blocks41 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell41Block11 : fourCells 1 20438 41 11 = fast34Blocks41 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell41 : weightedShellBall 1 20438 41 = fast34Shells 41 := by
  apply shell_from_blocks 1 20438 41 fast34Blocks41 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast34Shell41Block0
  · exact fast34Shell41Block1
  · exact fast34Shell41Block2
  · exact fast34Shell41Block3
  · exact fast34Shell41Block4
  · exact fast34Shell41Block5
  · exact fast34Shell41Block6
  · exact fast34Shell41Block7
  · exact fast34Shell41Block8
  · exact fast34Shell41Block9
  · exact fast34Shell41Block10
  · exact fast34Shell41Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell42 : weightedShellBall 1 20438 42 = fast34Shells 42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell43 : weightedShellBall 1 20438 43 = fast34Shells 43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell44 : weightedShellBall 1 20438 44 = fast34Shells 44 := by decide +kernel

private def fast34Blocks45 : Fin 12 → Ball := ![⟨408,76,7638⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell45Block0 : fourCells 1 20438 45 0 = fast34Blocks45 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell45Block1 : fourCells 1 20438 45 1 = fast34Blocks45 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell45Block2 : fourCells 1 20438 45 2 = fast34Blocks45 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell45Block3 : fourCells 1 20438 45 3 = fast34Blocks45 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell45Block4 : fourCells 1 20438 45 4 = fast34Blocks45 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell45Block5 : fourCells 1 20438 45 5 = fast34Blocks45 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell45Block6 : fourCells 1 20438 45 6 = fast34Blocks45 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell45Block7 : fourCells 1 20438 45 7 = fast34Blocks45 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell45Block8 : fourCells 1 20438 45 8 = fast34Blocks45 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell45Block9 : fourCells 1 20438 45 9 = fast34Blocks45 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell45Block10 : fourCells 1 20438 45 10 = fast34Blocks45 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell45Block11 : fourCells 1 20438 45 11 = fast34Blocks45 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell45 : weightedShellBall 1 20438 45 = fast34Shells 45 := by
  apply shell_from_blocks 1 20438 45 fast34Blocks45 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast34Shell45Block0
  · exact fast34Shell45Block1
  · exact fast34Shell45Block2
  · exact fast34Shell45Block3
  · exact fast34Shell45Block4
  · exact fast34Shell45Block5
  · exact fast34Shell45Block6
  · exact fast34Shell45Block7
  · exact fast34Shell45Block8
  · exact fast34Shell45Block9
  · exact fast34Shell45Block10
  · exact fast34Shell45Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell46 : weightedShellBall 1 20438 46 = fast34Shells 46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell47 : weightedShellBall 1 20438 47 = fast34Shells 47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell48 : weightedShellBall 1 20438 48 = fast34Shells 48 := by decide +kernel

private def fast34Blocks49 : Fin 12 → Ball := ![⟨0,0,12298⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell49Block0 : fourCells 1 20438 49 0 = fast34Blocks49 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell49Block1 : fourCells 1 20438 49 1 = fast34Blocks49 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell49Block2 : fourCells 1 20438 49 2 = fast34Blocks49 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell49Block3 : fourCells 1 20438 49 3 = fast34Blocks49 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell49Block4 : fourCells 1 20438 49 4 = fast34Blocks49 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell49Block5 : fourCells 1 20438 49 5 = fast34Blocks49 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell49Block6 : fourCells 1 20438 49 6 = fast34Blocks49 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell49Block7 : fourCells 1 20438 49 7 = fast34Blocks49 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell49Block8 : fourCells 1 20438 49 8 = fast34Blocks49 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell49Block9 : fourCells 1 20438 49 9 = fast34Blocks49 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell49Block10 : fourCells 1 20438 49 10 = fast34Blocks49 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell49Block11 : fourCells 1 20438 49 11 = fast34Blocks49 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell49 : weightedShellBall 1 20438 49 = fast34Shells 49 := by
  apply shell_from_blocks 1 20438 49 fast34Blocks49 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast34Shell49Block0
  · exact fast34Shell49Block1
  · exact fast34Shell49Block2
  · exact fast34Shell49Block3
  · exact fast34Shell49Block4
  · exact fast34Shell49Block5
  · exact fast34Shell49Block6
  · exact fast34Shell49Block7
  · exact fast34Shell49Block8
  · exact fast34Shell49Block9
  · exact fast34Shell49Block10
  · exact fast34Shell49Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast34Blocks50 : Fin 12 → Ball := ![⟨0,0,13341⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell50Block0 : fourCells 1 20438 50 0 = fast34Blocks50 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell50Block1 : fourCells 1 20438 50 1 = fast34Blocks50 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell50Block2 : fourCells 1 20438 50 2 = fast34Blocks50 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell50Block3 : fourCells 1 20438 50 3 = fast34Blocks50 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell50Block4 : fourCells 1 20438 50 4 = fast34Blocks50 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell50Block5 : fourCells 1 20438 50 5 = fast34Blocks50 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell50Block6 : fourCells 1 20438 50 6 = fast34Blocks50 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell50Block7 : fourCells 1 20438 50 7 = fast34Blocks50 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell50Block8 : fourCells 1 20438 50 8 = fast34Blocks50 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell50Block9 : fourCells 1 20438 50 9 = fast34Blocks50 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell50Block10 : fourCells 1 20438 50 10 = fast34Blocks50 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell50Block11 : fourCells 1 20438 50 11 = fast34Blocks50 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell50 : weightedShellBall 1 20438 50 = fast34Shells 50 := by
  apply shell_from_blocks 1 20438 50 fast34Blocks50 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast34Shell50Block0
  · exact fast34Shell50Block1
  · exact fast34Shell50Block2
  · exact fast34Shell50Block3
  · exact fast34Shell50Block4
  · exact fast34Shell50Block5
  · exact fast34Shell50Block6
  · exact fast34Shell50Block7
  · exact fast34Shell50Block8
  · exact fast34Shell50Block9
  · exact fast34Shell50Block10
  · exact fast34Shell50Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell51 : weightedShellBall 1 20438 51 = fast34Shells 51 := by decide +kernel

private def fast34Blocks52 : Fin 12 → Ball := ![⟨0,0,12042⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell52Block0 : fourCells 1 20438 52 0 = fast34Blocks52 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell52Block1 : fourCells 1 20438 52 1 = fast34Blocks52 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell52Block2 : fourCells 1 20438 52 2 = fast34Blocks52 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell52Block3 : fourCells 1 20438 52 3 = fast34Blocks52 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell52Block4 : fourCells 1 20438 52 4 = fast34Blocks52 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell52Block5 : fourCells 1 20438 52 5 = fast34Blocks52 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell52Block6 : fourCells 1 20438 52 6 = fast34Blocks52 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell52Block7 : fourCells 1 20438 52 7 = fast34Blocks52 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell52Block8 : fourCells 1 20438 52 8 = fast34Blocks52 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell52Block9 : fourCells 1 20438 52 9 = fast34Blocks52 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell52Block10 : fourCells 1 20438 52 10 = fast34Blocks52 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell52Block11 : fourCells 1 20438 52 11 = fast34Blocks52 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell52 : weightedShellBall 1 20438 52 = fast34Shells 52 := by
  apply shell_from_blocks 1 20438 52 fast34Blocks52 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast34Shell52Block0
  · exact fast34Shell52Block1
  · exact fast34Shell52Block2
  · exact fast34Shell52Block3
  · exact fast34Shell52Block4
  · exact fast34Shell52Block5
  · exact fast34Shell52Block6
  · exact fast34Shell52Block7
  · exact fast34Shell52Block8
  · exact fast34Shell52Block9
  · exact fast34Shell52Block10
  · exact fast34Shell52Block11

private def fast34Blocks53 : Fin 12 → Ball := ![⟨0,0,14437⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell53Block0 : fourCells 1 20438 53 0 = fast34Blocks53 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell53Block1 : fourCells 1 20438 53 1 = fast34Blocks53 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell53Block2 : fourCells 1 20438 53 2 = fast34Blocks53 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell53Block3 : fourCells 1 20438 53 3 = fast34Blocks53 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell53Block4 : fourCells 1 20438 53 4 = fast34Blocks53 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell53Block5 : fourCells 1 20438 53 5 = fast34Blocks53 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell53Block6 : fourCells 1 20438 53 6 = fast34Blocks53 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell53Block7 : fourCells 1 20438 53 7 = fast34Blocks53 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell53Block8 : fourCells 1 20438 53 8 = fast34Blocks53 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell53Block9 : fourCells 1 20438 53 9 = fast34Blocks53 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell53Block10 : fourCells 1 20438 53 10 = fast34Blocks53 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell53Block11 : fourCells 1 20438 53 11 = fast34Blocks53 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell53 : weightedShellBall 1 20438 53 = fast34Shells 53 := by
  apply shell_from_blocks 1 20438 53 fast34Blocks53 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast34Shell53Block0
  · exact fast34Shell53Block1
  · exact fast34Shell53Block2
  · exact fast34Shell53Block3
  · exact fast34Shell53Block4
  · exact fast34Shell53Block5
  · exact fast34Shell53Block6
  · exact fast34Shell53Block7
  · exact fast34Shell53Block8
  · exact fast34Shell53Block9
  · exact fast34Shell53Block10
  · exact fast34Shell53Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell54 : weightedShellBall 1 20438 54 = fast34Shells 54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell55 : weightedShellBall 1 20438 55 = fast34Shells 55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell56 : weightedShellBall 1 20438 56 = fast34Shells 56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell57 : weightedShellBall 1 20438 57 = fast34Shells 57 := by decide +kernel

private def fast34Blocks58 : Fin 12 → Ball := ![⟨0,0,17090⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell58Block0 : fourCells 1 20438 58 0 = fast34Blocks58 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell58Block1 : fourCells 1 20438 58 1 = fast34Blocks58 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell58Block2 : fourCells 1 20438 58 2 = fast34Blocks58 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell58Block3 : fourCells 1 20438 58 3 = fast34Blocks58 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell58Block4 : fourCells 1 20438 58 4 = fast34Blocks58 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell58Block5 : fourCells 1 20438 58 5 = fast34Blocks58 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell58Block6 : fourCells 1 20438 58 6 = fast34Blocks58 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell58Block7 : fourCells 1 20438 58 7 = fast34Blocks58 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell58Block8 : fourCells 1 20438 58 8 = fast34Blocks58 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell58Block9 : fourCells 1 20438 58 9 = fast34Blocks58 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell58Block10 : fourCells 1 20438 58 10 = fast34Blocks58 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell58Block11 : fourCells 1 20438 58 11 = fast34Blocks58 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell58 : weightedShellBall 1 20438 58 = fast34Shells 58 := by
  apply shell_from_blocks 1 20438 58 fast34Blocks58 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast34Shell58Block0
  · exact fast34Shell58Block1
  · exact fast34Shell58Block2
  · exact fast34Shell58Block3
  · exact fast34Shell58Block4
  · exact fast34Shell58Block5
  · exact fast34Shell58Block6
  · exact fast34Shell58Block7
  · exact fast34Shell58Block8
  · exact fast34Shell58Block9
  · exact fast34Shell58Block10
  · exact fast34Shell58Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell59 : weightedShellBall 1 20438 59 = fast34Shells 59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shell60 : weightedShellBall 1 20438 60 = fast34Shells 60 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast34Shells_correct : ∀ n : Fin 61, weightedShellBall 1 20438 n.val = fast34Shells n := by
  intro n
  fin_cases n
  · exact fast34Shell0
  · exact fast34Shell1
  · exact fast34Shell2
  · exact fast34Shell3
  · exact fast34Shell4
  · exact fast34Shell5
  · exact fast34Shell6
  · exact fast34Shell7
  · exact fast34Shell8
  · exact fast34Shell9
  · exact fast34Shell10
  · exact fast34Shell11
  · exact fast34Shell12
  · exact fast34Shell13
  · exact fast34Shell14
  · exact fast34Shell15
  · exact fast34Shell16
  · exact fast34Shell17
  · exact fast34Shell18
  · exact fast34Shell19
  · exact fast34Shell20
  · exact fast34Shell21
  · exact fast34Shell22
  · exact fast34Shell23
  · exact fast34Shell24
  · exact fast34Shell25
  · exact fast34Shell26
  · exact fast34Shell27
  · exact fast34Shell28
  · exact fast34Shell29
  · exact fast34Shell30
  · exact fast34Shell31
  · exact fast34Shell32
  · exact fast34Shell33
  · exact fast34Shell34
  · exact fast34Shell35
  · exact fast34Shell36
  · exact fast34Shell37
  · exact fast34Shell38
  · exact fast34Shell39
  · exact fast34Shell40
  · exact fast34Shell41
  · exact fast34Shell42
  · exact fast34Shell43
  · exact fast34Shell44
  · exact fast34Shell45
  · exact fast34Shell46
  · exact fast34Shell47
  · exact fast34Shell48
  · exact fast34Shell49
  · exact fast34Shell50
  · exact fast34Shell51
  · exact fast34Shell52
  · exact fast34Shell53
  · exact fast34Shell54
  · exact fast34Shell55
  · exact fast34Shell56
  · exact fast34Shell57
  · exact fast34Shell58
  · exact fast34Shell59
  · exact fast34Shell60

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private def endpointCert34 : endpointGuard 1 7 false := by
  have h := endpointSum_eq_table 1 20438 fast34Shells fast34Shells_correct
  unfold endpointGuard
  rw [show endpointMilli 1 7 false = 20438 by decide, h]
  decide +kernel

end A263979EndpointRuntime
namespace A263979EndpointRuntime

def fast35Shells : Fin 61 → Ball := ![⟨0,0,0⟩,⟨-970084577715025619235767702162643432165946954433461876941837412,14292489466708455634995710319947031871535891750033326972611454244,38911759592⟩,⟨886014268893242773166217201690155858453316227800489282149353920,9929096294037474104872998486299058314021044122923172500001200320,27889425344⟩,⟨0,0,0⟩,⟨107569590076034606908180631680964650095913847259785302192097280,257936242837658392424174215591265410737996892922707558287655936,19972096000⟩,⟨-23508231316745520722090900262276104989948885621629406101617960,-40301338475803133172888907373826506443186372036917310410436928,145989649616⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨8439610332629656932806096959586276755838464983916090605568,7867994986738371664397632413558675830742473860335944073216,14319419392⟩,⟨572253475962253601136985201947990456824961846864597488820,464344919901534998252948237365142438607321976565301590088,35214986520⟩,⟨-61480289754911416328810464055764688568903055718614552960,-44201532648567250820920030628628229775397742117506523904,104524016384⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-123171874357091113453541856960645960846585756227160,-66166390847356260971815084413636779831862005136384,7570600328⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1181498105031629726386986046638873052929987444736,507533938214176558530321061095794124989714137088,10496507904⟩,⟨-47124109245291670455190935790110681310706957400,-18979953036759285435690560912514809542476643312,14385814048⟩,⟨3224634821883195287429540819593433514045259584,1222579785372632874134079905435417545599031680,25819477056⟩,⟨0,0,0⟩,⟨-14187935025331595418562324653744892693809152,-4815025209587340739043728888943936571201536,76840478720⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨4690874650285245669501641298806071320,1261801473084683670157759385600256444,630802046160⟩,⟨-2076702926682971269648572889885824,-536389400237523025610206532141824,5609196160⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-27879654732654542552491877742408,-6433488468035499924739131196672,1417456349216⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1527019747863525286888865792,318448683133228491334483968,9340715008⟩,⟨0,0,0⟩,⟨-2601798721738153711993344,-509869557269220107857408,12606721408⟩,⟨0,0,0⟩,⟨7619711286382851078144,1408317192322028669952,23024176128⟩,⟨176779499100382766816,31770243937487142488,11751802024⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-61667814815498240,-10234187824660480,71371685888⟩,⟨2156035488914728,348904627440312,80803790448⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-11285759808,-2102249376,211276062288⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,283605149996⟩,⟨0,0,615047841408⟩,⟨0,0,0⟩,⟨0,0,5894221824⟩,⟨0,0,555572603224⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1539926992512⟩,⟨0,0,0⟩,⟨0,0,0⟩]

end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell0 : weightedShellBall 1 20439 0 = fast35Shells 0 := by decide +kernel

private def fast35Blocks1 : Fin 12 → Ball := ![⟨3992646159423319740874157646790749387388991687100279136351674421,5481189955899066654822230565351077929214376022005947011623943505,2448⟩,⟨-716870861917379437795558408238476745706393823995338308703204955,-2115641574317736265318082592083067327566747496978131374455157691,2055⟩,⟨-3717784646705753612767632090239713174132995016282242917712673369,1112054249394754899705379348454256703340072311596208002420999813,2475⟩,⟨245424749290104894722202609542779117708588932690081929461604114,-772512789528735199674531006058058572354527716116280062834692590,726⟩,⟨-47329029335957630256097381217199840161900700982058846869699203,-131758511127229300806218115747663007831569183770875757733912884,4040⟩,⟨1386406337631743229358510841060827958658775560504752368778373,-203521375693787096697834044592091176842913292421585302359068,10120⟩,⟨6078414981071794382052409240888553270550901023155040049627,-5442380419644691321255233949603104733066130823984052298534,126244⟩,⟨64295713323029523096839106979223557752952852950831873,113105906180583406050205709977717129929368634427830542,330678⟩,⟨1112067215660045864626718598801776809476926858012,645627585018624734792474857597163216735114942102,8807428⟩,⟨-48571805052578809628404577775723220310,44673813432843649889389831566913878138,21708084⟩,⟨-768719874725798923326457936,2067720363712292557029690228,2955257188⟩,⟨0,0,6741688412⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell1Block0 : fourCells 1 20439 1 0 = fast35Blocks1 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell1Block1 : fourCells 1 20439 1 1 = fast35Blocks1 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell1Block2 : fourCells 1 20439 1 2 = fast35Blocks1 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell1Block3 : fourCells 1 20439 1 3 = fast35Blocks1 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell1Block4 : fourCells 1 20439 1 4 = fast35Blocks1 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell1Block5 : fourCells 1 20439 1 5 = fast35Blocks1 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell1Block6 : fourCells 1 20439 1 6 = fast35Blocks1 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell1Block7 : fourCells 1 20439 1 7 = fast35Blocks1 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell1Block8 : fourCells 1 20439 1 8 = fast35Blocks1 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell1Block9 : fourCells 1 20439 1 9 = fast35Blocks1 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell1Block10 : fourCells 1 20439 1 10 = fast35Blocks1 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell1Block11 : fourCells 1 20439 1 11 = fast35Blocks1 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell1 : weightedShellBall 1 20439 1 = fast35Shells 1 := by
  apply shell_from_blocks 1 20439 1 fast35Blocks1 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast35Shell1Block0
  · exact fast35Shell1Block1
  · exact fast35Shell1Block2
  · exact fast35Shell1Block3
  · exact fast35Shell1Block4
  · exact fast35Shell1Block5
  · exact fast35Shell1Block6
  · exact fast35Shell1Block7
  · exact fast35Shell1Block8
  · exact fast35Shell1Block9
  · exact fast35Shell1Block10
  · exact fast35Shell1Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast35Blocks2 : Fin 12 → Ball := ![⟨54063711157378375287753397120499610039213671124050405287361072,162752629841790331103998937347631967834153096874547228273751022,128⟩,⟨-34451214189036830008396345996519833324576750181457559207436421,-9815047847062612965765736032646529147025736777878856503744111,93⟩,⟨-5757443100942198924872048899179682392838720207310079719956120,2265781860659372513802627911553571293173908157950128643363729,294⟩,⟨-10832432025351366616339413978061474210490537394986705256346,-60972979937114415261884142592082874308420469289834856389017,567⟩,⟨-248488828040288927131971404474980983393970897913198865809,-261278123904505542902615172533330646195043184569215751904,5841⟩,⟨4910936589240230378312476959235724691500542369524623,-2990488860105470264504339750156373703848812179498603,15038⟩,⟨27042540380520714228141047345687754185125465074,-49982484972942112233641165048724341077956822345,392578⟩,⟨2037964422229084438082555179954769504,2086264965741343262181901385770376728,974052⟩,⟨92361241370582871127978078,31210321924818978337233256,131669906⟩,⟨0,0,302713774⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell2Block0 : fourCells 1 20439 2 0 = fast35Blocks2 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell2Block1 : fourCells 1 20439 2 1 = fast35Blocks2 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell2Block2 : fourCells 1 20439 2 2 = fast35Blocks2 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell2Block3 : fourCells 1 20439 2 3 = fast35Blocks2 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell2Block4 : fourCells 1 20439 2 4 = fast35Blocks2 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell2Block5 : fourCells 1 20439 2 5 = fast35Blocks2 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell2Block6 : fourCells 1 20439 2 6 = fast35Blocks2 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell2Block7 : fourCells 1 20439 2 7 = fast35Blocks2 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell2Block8 : fourCells 1 20439 2 8 = fast35Blocks2 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell2Block9 : fourCells 1 20439 2 9 = fast35Blocks2 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell2Block10 : fourCells 1 20439 2 10 = fast35Blocks2 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell2Block11 : fourCells 1 20439 2 11 = fast35Blocks2 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell2 : weightedShellBall 1 20439 2 = fast35Shells 2 := by
  apply shell_from_blocks 1 20439 2 fast35Blocks2 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast35Shell2Block0
  · exact fast35Shell2Block1
  · exact fast35Shell2Block2
  · exact fast35Shell2Block3
  · exact fast35Shell2Block4
  · exact fast35Shell2Block5
  · exact fast35Shell2Block6
  · exact fast35Shell2Block7
  · exact fast35Shell2Block8
  · exact fast35Shell2Block9
  · exact fast35Shell2Block10
  · exact fast35Shell2Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell3 : weightedShellBall 1 20439 3 = fast35Shells 3 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast35Blocks4 : Fin 12 → Ball := ![⟨107738679561183204489656481682501530807048205805121414397413,251320013126796676685059809849646136249063016022255706969152,74⟩,⟨-2679040015385716993367672084973644289920885791437320043564,559525292533574958670631758063958046069578142177701059163,87⟩,⟨-11211598540372940550884410188494020316499726805343442309,11323939785041187696075199844230576676021322989487434288,377⟩,⟨-138627324880941211490192322009800811909406098137872,-212963390806041302571613348128347565145774367241942,789⟩,⟨-2243866026655022558794374429125734547492621946,-1128173652489025252678231393302161338225320977,17726⟩,⟨89451353763740734151037741235240309,-92797343166716791591199170441944382,43892⟩,⟨1255975832783967688779939,-4121451066236308261065013,5862742⟩,⟨0,0,13578313⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell4Block0 : fourCells 1 20439 4 0 = fast35Blocks4 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell4Block1 : fourCells 1 20439 4 1 = fast35Blocks4 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell4Block2 : fourCells 1 20439 4 2 = fast35Blocks4 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell4Block3 : fourCells 1 20439 4 3 = fast35Blocks4 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell4Block4 : fourCells 1 20439 4 4 = fast35Blocks4 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell4Block5 : fourCells 1 20439 4 5 = fast35Blocks4 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell4Block6 : fourCells 1 20439 4 6 = fast35Blocks4 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell4Block7 : fourCells 1 20439 4 7 = fast35Blocks4 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell4Block8 : fourCells 1 20439 4 8 = fast35Blocks4 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell4Block9 : fourCells 1 20439 4 9 = fast35Blocks4 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell4Block10 : fourCells 1 20439 4 10 = fast35Blocks4 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell4Block11 : fourCells 1 20439 4 11 = fast35Blocks4 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell4 : weightedShellBall 1 20439 4 = fast35Shells 4 := by
  apply shell_from_blocks 1 20439 4 fast35Blocks4 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast35Shell4Block0
  · exact fast35Shell4Block1
  · exact fast35Shell4Block2
  · exact fast35Shell4Block3
  · exact fast35Shell4Block4
  · exact fast35Shell4Block5
  · exact fast35Shell4Block6
  · exact fast35Shell4Block7
  · exact fast35Shell4Block8
  · exact fast35Shell4Block9
  · exact fast35Shell4Block10
  · exact fast35Shell4Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast35Blocks5 : Fin 12 → Ball := ![⟨5596523247601348228290980305978508003118714224923839590964,9551675891927905106119170914227492051875549166888761324693,76⟩,⟨-20551612680219054958183465578065247803926703064432363448,7444944917935166558858788972413060761038901229652551350,89⟩,⟨-15440236577637365881354349599793865759070148804653836,20167864469821313880021429281579327982549284490209004,456⟩,⟨-10566538377563665150323003140130206022536762774,-13172241950413292327504934224269565721925353869,974⟩,⟨-6581073770076457615087258041613490836968,-2684544967921070652954583725652837184497,33405⟩,⟨440737885780473602838639647,-509956022346308944770518296,81368⟩,⟨10564855385850,-40584957743177,24937485⟩,⟨0,0,9573673⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell5Block0 : fourCells 1 20439 5 0 = fast35Blocks5 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell5Block1 : fourCells 1 20439 5 1 = fast35Blocks5 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell5Block2 : fourCells 1 20439 5 2 = fast35Blocks5 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell5Block3 : fourCells 1 20439 5 3 = fast35Blocks5 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell5Block4 : fourCells 1 20439 5 4 = fast35Blocks5 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell5Block5 : fourCells 1 20439 5 5 = fast35Blocks5 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell5Block6 : fourCells 1 20439 5 6 = fast35Blocks5 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell5Block7 : fourCells 1 20439 5 7 = fast35Blocks5 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell5Block8 : fourCells 1 20439 5 8 = fast35Blocks5 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell5Block9 : fourCells 1 20439 5 9 = fast35Blocks5 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell5Block10 : fourCells 1 20439 5 10 = fast35Blocks5 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell5Block11 : fourCells 1 20439 5 11 = fast35Blocks5 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell5 : weightedShellBall 1 20439 5 = fast35Shells 5 := by
  apply shell_from_blocks 1 20439 5 fast35Blocks5 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast35Shell5Block0
  · exact fast35Shell5Block1
  · exact fast35Shell5Block2
  · exact fast35Shell5Block3
  · exact fast35Shell5Block4
  · exact fast35Shell5Block5
  · exact fast35Shell5Block6
  · exact fast35Shell5Block7
  · exact fast35Shell5Block8
  · exact fast35Shell5Block9
  · exact fast35Shell5Block10
  · exact fast35Shell5Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell6 : weightedShellBall 1 20439 6 = fast35Shells 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell7 : weightedShellBall 1 20439 7 = fast35Shells 7 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast35Blocks8 : Fin 12 → Ball := ![⟨515122158688688391668689756358054743446290552391586342,480217896586122352163073943987704306586203184126648260,80⟩,⟨-9223300667938000243517724720010140409652326455099,6406703050919979015798090130988407695574356450150,98⟩,⟨-46854869386512262719120975897017360510023787,100619920268820461655597850507156987067707382,927⟩,⟨-4218097033031689724801840642690966,-3828147241764741840072549481943491,2097⟩,⟨-183730535717888858944163,-50005788517750491717277,261666⟩,⟨0,0,609120⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell8Block0 : fourCells 1 20439 8 0 = fast35Blocks8 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell8Block1 : fourCells 1 20439 8 1 = fast35Blocks8 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell8Block2 : fourCells 1 20439 8 2 = fast35Blocks8 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell8Block3 : fourCells 1 20439 8 3 = fast35Blocks8 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell8Block4 : fourCells 1 20439 8 4 = fast35Blocks8 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell8Block5 : fourCells 1 20439 8 5 = fast35Blocks8 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell8Block6 : fourCells 1 20439 8 6 = fast35Blocks8 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell8Block7 : fourCells 1 20439 8 7 = fast35Blocks8 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell8Block8 : fourCells 1 20439 8 8 = fast35Blocks8 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell8Block9 : fourCells 1 20439 8 9 = fast35Blocks8 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell8Block10 : fourCells 1 20439 8 10 = fast35Blocks8 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell8Block11 : fourCells 1 20439 8 11 = fast35Blocks8 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell8 : weightedShellBall 1 20439 8 = fast35Shells 8 := by
  apply shell_from_blocks 1 20439 8 fast35Blocks8 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast35Shell8Block0
  · exact fast35Shell8Block1
  · exact fast35Shell8Block2
  · exact fast35Shell8Block3
  · exact fast35Shell8Block4
  · exact fast35Shell8Block5
  · exact fast35Shell8Block6
  · exact fast35Shell8Block7
  · exact fast35Shell8Block8
  · exact fast35Shell8Block9
  · exact fast35Shell8Block10
  · exact fast35Shell8Block11

private def fast35Blocks9 : Fin 12 → Ball := ![⟨21805188425551261971197210438044132995163918548017672,17693318451868018480800622899809546999508537508257202,83⟩,⟨-71981254702417929723906564123998201844470264325,56029805076976812367151639647296891773567603324,106⟩,⟨-71075589809424660037091950265038196371063,171707097369299942256918738744047309213403,1225⟩,⟨-311454281262121092855533729441,-266012409723676252455666203486,2802⟩,⟨-573182223067337438,-142030068525710041,536634⟩,⟨0,0,800980⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell9Block0 : fourCells 1 20439 9 0 = fast35Blocks9 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell9Block1 : fourCells 1 20439 9 1 = fast35Blocks9 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell9Block2 : fourCells 1 20439 9 2 = fast35Blocks9 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell9Block3 : fourCells 1 20439 9 3 = fast35Blocks9 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell9Block4 : fourCells 1 20439 9 4 = fast35Blocks9 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell9Block5 : fourCells 1 20439 9 5 = fast35Blocks9 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell9Block6 : fourCells 1 20439 9 6 = fast35Blocks9 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell9Block7 : fourCells 1 20439 9 7 = fast35Blocks9 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell9Block8 : fourCells 1 20439 9 8 = fast35Blocks9 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell9Block9 : fourCells 1 20439 9 9 = fast35Blocks9 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell9Block10 : fourCells 1 20439 9 10 = fast35Blocks9 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell9Block11 : fourCells 1 20439 9 11 = fast35Blocks9 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell9 : weightedShellBall 1 20439 9 = fast35Shells 9 := by
  apply shell_from_blocks 1 20439 9 fast35Blocks9 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast35Shell9Block0
  · exact fast35Shell9Block1
  · exact fast35Shell9Block2
  · exact fast35Shell9Block3
  · exact fast35Shell9Block4
  · exact fast35Shell9Block5
  · exact fast35Shell9Block6
  · exact fast35Shell9Block7
  · exact fast35Shell9Block8
  · exact fast35Shell9Block9
  · exact fast35Shell9Block10
  · exact fast35Shell9Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast35Blocks10 : Fin 12 → Ball := ![⟨911413781705604594833036640245754603988511540041352,655264171929263044364601564103253095382460506864480,86⟩,⟨-567834061278492956982517176595719820306282024,484269553959886043187000374992712100266566229,109⟩,⟨-109843723700601531349967878647121015001,294280452273179046998584954538571722798,1647⟩,⟨-23112481115446007433356857,-18791693001093667863820254,3793⟩,⟨-1806844849185,-412771099819,1112157⟩,⟨0,0,431722⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell10Block0 : fourCells 1 20439 10 0 = fast35Blocks10 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell10Block1 : fourCells 1 20439 10 1 = fast35Blocks10 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell10Block2 : fourCells 1 20439 10 2 = fast35Blocks10 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell10Block3 : fourCells 1 20439 10 3 = fast35Blocks10 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell10Block4 : fourCells 1 20439 10 4 = fast35Blocks10 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell10Block5 : fourCells 1 20439 10 5 = fast35Blocks10 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell10Block6 : fourCells 1 20439 10 6 = fast35Blocks10 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell10Block7 : fourCells 1 20439 10 7 = fast35Blocks10 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell10Block8 : fourCells 1 20439 10 8 = fast35Blocks10 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell10Block9 : fourCells 1 20439 10 9 = fast35Blocks10 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell10Block10 : fourCells 1 20439 10 10 = fast35Blocks10 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell10Block11 : fourCells 1 20439 10 11 = fast35Blocks10 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell10 : weightedShellBall 1 20439 10 = fast35Shells 10 := by
  apply shell_from_blocks 1 20439 10 fast35Blocks10 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast35Shell10Block0
  · exact fast35Shell10Block1
  · exact fast35Shell10Block2
  · exact fast35Shell10Block3
  · exact fast35Shell10Block4
  · exact fast35Shell10Block5
  · exact fast35Shell10Block6
  · exact fast35Shell10Block7
  · exact fast35Shell10Block8
  · exact fast35Shell10Block9
  · exact fast35Shell10Block10
  · exact fast35Shell10Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell11 : weightedShellBall 1 20439 11 = fast35Shells 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell12 : weightedShellBall 1 20439 12 = fast35Shells 12 := by decide +kernel

private def fast35Blocks13 : Fin 12 → Ball := ![⟨64420436674089339344391665773041807348601945332,34605852648743150331666554819660873671024169518,98⟩,⟨-294857585003354839748773666316209992530,304895059950261585414810712693144008997,130⟩,⟨-442740875731043256387479827746,1523414477136677364184205599247,4312⟩,⟨-9725149700251,-7121667708130,9951⟩,⟨0,0,3945028⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell13Block0 : fourCells 1 20439 13 0 = fast35Blocks13 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell13Block1 : fourCells 1 20439 13 1 = fast35Blocks13 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell13Block2 : fourCells 1 20439 13 2 = fast35Blocks13 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell13Block3 : fourCells 1 20439 13 3 = fast35Blocks13 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell13Block4 : fourCells 1 20439 13 4 = fast35Blocks13 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell13Block5 : fourCells 1 20439 13 5 = fast35Blocks13 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell13Block6 : fourCells 1 20439 13 6 = fast35Blocks13 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell13Block7 : fourCells 1 20439 13 7 = fast35Blocks13 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell13Block8 : fourCells 1 20439 13 8 = fast35Blocks13 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell13Block9 : fourCells 1 20439 13 9 = fast35Blocks13 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell13Block10 : fourCells 1 20439 13 10 = fast35Blocks13 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell13Block11 : fourCells 1 20439 13 11 = fast35Blocks13 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell13 : weightedShellBall 1 20439 13 = fast35Shells 13 := by
  apply shell_from_blocks 1 20439 13 fast35Blocks13 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast35Shell13Block0
  · exact fast35Shell13Block1
  · exact fast35Shell13Block2
  · exact fast35Shell13Block3
  · exact fast35Shell13Block4
  · exact fast35Shell13Block5
  · exact fast35Shell13Block6
  · exact fast35Shell13Block7
  · exact fast35Shell13Block8
  · exact fast35Shell13Block9
  · exact fast35Shell13Block10
  · exact fast35Shell13Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell14 : weightedShellBall 1 20439 14 = fast35Shells 14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell15 : weightedShellBall 1 20439 15 = fast35Shells 15 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast35Blocks16 : Fin 12 → Ball := ![⟨4507057590768777959305421301357144783364419,1936088326126089723016745366299565334192909,116⟩,⟨-163500987917553865319199032316782,191417290411660565353497860416302,165⟩,⟨-1964853339607994204118,8182588762411220176991,12114⟩,⟨0,0,27646⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell16Block0 : fourCells 1 20439 16 0 = fast35Blocks16 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell16Block1 : fourCells 1 20439 16 1 = fast35Blocks16 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell16Block2 : fourCells 1 20439 16 2 = fast35Blocks16 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell16Block3 : fourCells 1 20439 16 3 = fast35Blocks16 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell16Block4 : fourCells 1 20439 16 4 = fast35Blocks16 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell16Block5 : fourCells 1 20439 16 5 = fast35Blocks16 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell16Block6 : fourCells 1 20439 16 6 = fast35Blocks16 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell16Block7 : fourCells 1 20439 16 7 = fast35Blocks16 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell16Block8 : fourCells 1 20439 16 8 = fast35Blocks16 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell16Block9 : fourCells 1 20439 16 9 = fast35Blocks16 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell16Block10 : fourCells 1 20439 16 10 = fast35Blocks16 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell16Block11 : fourCells 1 20439 16 11 = fast35Blocks16 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell16 : weightedShellBall 1 20439 16 = fast35Shells 16 := by
  apply shell_from_blocks 1 20439 16 fast35Blocks16 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast35Shell16Block0
  · exact fast35Shell16Block1
  · exact fast35Shell16Block2
  · exact fast35Shell16Block3
  · exact fast35Shell16Block4
  · exact fast35Shell16Block5
  · exact fast35Shell16Block6
  · exact fast35Shell16Block7
  · exact fast35Shell16Block8
  · exact fast35Shell16Block9
  · exact fast35Shell16Block10
  · exact fast35Shell16Block11

private def fast35Blocks17 : Fin 12 → Ball := ![⟨185943800489424829964742552249411669580326,74891698902834026527897438091097937524679,125⟩,⟨-1358325122450469370509385954001,1642461980605453235070502588546,182⟩,⟨-3280398904961620000,14426583625151629241,17262⟩,⟨0,0,39195⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell17Block0 : fourCells 1 20439 17 0 = fast35Blocks17 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell17Block1 : fourCells 1 20439 17 1 = fast35Blocks17 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell17Block2 : fourCells 1 20439 17 2 = fast35Blocks17 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell17Block3 : fourCells 1 20439 17 3 = fast35Blocks17 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell17Block4 : fourCells 1 20439 17 4 = fast35Blocks17 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell17Block5 : fourCells 1 20439 17 5 = fast35Blocks17 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell17Block6 : fourCells 1 20439 17 6 = fast35Blocks17 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell17Block7 : fourCells 1 20439 17 7 = fast35Blocks17 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell17Block8 : fourCells 1 20439 17 8 = fast35Blocks17 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell17Block9 : fourCells 1 20439 17 9 = fast35Blocks17 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell17Block10 : fourCells 1 20439 17 10 = fast35Blocks17 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell17Block11 : fourCells 1 20439 17 11 = fast35Blocks17 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell17 : weightedShellBall 1 20439 17 = fast35Shells 17 := by
  apply shell_from_blocks 1 20439 17 fast35Blocks17 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast35Shell17Block0
  · exact fast35Shell17Block1
  · exact fast35Shell17Block2
  · exact fast35Shell17Block3
  · exact fast35Shell17Block4
  · exact fast35Shell17Block5
  · exact fast35Shell17Block6
  · exact fast35Shell17Block7
  · exact fast35Shell17Block8
  · exact fast35Shell17Block9
  · exact fast35Shell17Block10
  · exact fast35Shell17Block11

private def fast35Blocks18 : Fin 12 → Ball := ![⟨7679457261392974989108152555913867451901,2911569752530834009591014663842737521191,134⟩,⟨-11337073228467831980787187638,14111678314004565038320530756,201⟩,⟨-5512509913268842,25508571830097723,24699⟩,⟨0,0,36455⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell18Block0 : fourCells 1 20439 18 0 = fast35Blocks18 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell18Block1 : fourCells 1 20439 18 1 = fast35Blocks18 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell18Block2 : fourCells 1 20439 18 2 = fast35Blocks18 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell18Block3 : fourCells 1 20439 18 3 = fast35Blocks18 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell18Block4 : fourCells 1 20439 18 4 = fast35Blocks18 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell18Block5 : fourCells 1 20439 18 5 = fast35Blocks18 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell18Block6 : fourCells 1 20439 18 6 = fast35Blocks18 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell18Block7 : fourCells 1 20439 18 7 = fast35Blocks18 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell18Block8 : fourCells 1 20439 18 8 = fast35Blocks18 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell18Block9 : fourCells 1 20439 18 9 = fast35Blocks18 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell18Block10 : fourCells 1 20439 18 10 = fast35Blocks18 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell18Block11 : fourCells 1 20439 18 11 = fast35Blocks18 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell18 : weightedShellBall 1 20439 18 = fast35Shells 18 := by
  apply shell_from_blocks 1 20439 18 fast35Blocks18 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast35Shell18Block0
  · exact fast35Shell18Block1
  · exact fast35Shell18Block2
  · exact fast35Shell18Block3
  · exact fast35Shell18Block4
  · exact fast35Shell18Block5
  · exact fast35Shell18Block6
  · exact fast35Shell18Block7
  · exact fast35Shell18Block8
  · exact fast35Shell18Block9
  · exact fast35Shell18Block10
  · exact fast35Shell18Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell19 : weightedShellBall 1 20439 19 = fast35Shells 19 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast35Blocks20 : Fin 12 → Ball := ![⟨13145545823696611687145097316666113534,4461264759237699256942733345097428508,160⟩,⟨-799399725960517462205135,1045942746442564205505248,250⟩,⟨-15833180912,80364346185,51033⟩,⟨0,0,19752⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell20Block0 : fourCells 1 20439 20 0 = fast35Blocks20 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell20Block1 : fourCells 1 20439 20 1 = fast35Blocks20 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell20Block2 : fourCells 1 20439 20 2 = fast35Blocks20 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell20Block3 : fourCells 1 20439 20 3 = fast35Blocks20 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell20Block4 : fourCells 1 20439 20 4 = fast35Blocks20 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell20Block5 : fourCells 1 20439 20 5 = fast35Blocks20 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell20Block6 : fourCells 1 20439 20 6 = fast35Blocks20 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell20Block7 : fourCells 1 20439 20 7 = fast35Blocks20 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell20Block8 : fourCells 1 20439 20 8 = fast35Blocks20 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell20Block9 : fourCells 1 20439 20 9 = fast35Blocks20 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell20Block10 : fourCells 1 20439 20 10 = fast35Blocks20 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell20Block11 : fourCells 1 20439 20 11 = fast35Blocks20 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell20 : weightedShellBall 1 20439 20 = fast35Shells 20 := by
  apply shell_from_blocks 1 20439 20 fast35Blocks20 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast35Shell20Block0
  · exact fast35Shell20Block1
  · exact fast35Shell20Block2
  · exact fast35Shell20Block3
  · exact fast35Shell20Block4
  · exact fast35Shell20Block5
  · exact fast35Shell20Block6
  · exact fast35Shell20Block7
  · exact fast35Shell20Block8
  · exact fast35Shell20Block9
  · exact fast35Shell20Block10
  · exact fast35Shell20Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell21 : weightedShellBall 1 20439 21 = fast35Shells 21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell22 : weightedShellBall 1 20439 22 = fast35Shells 22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell23 : weightedShellBall 1 20439 23 = fast35Shells 23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell24 : weightedShellBall 1 20439 24 = fast35Shells 24 := by decide +kernel

private def fast35Blocks25 : Fin 12 → Ball := ![⟨1628117889257690909338921025849,437948507299370505944321633849,283⟩,⟨-35268010345719,50593855084172,481⟩,⟨0,0,218176⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell25Block0 : fourCells 1 20439 25 0 = fast35Blocks25 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell25Block1 : fourCells 1 20439 25 1 = fast35Blocks25 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell25Block2 : fourCells 1 20439 25 2 = fast35Blocks25 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell25Block3 : fourCells 1 20439 25 3 = fast35Blocks25 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell25Block4 : fourCells 1 20439 25 4 = fast35Blocks25 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell25Block5 : fourCells 1 20439 25 5 = fast35Blocks25 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell25Block6 : fourCells 1 20439 25 6 = fast35Blocks25 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell25Block7 : fourCells 1 20439 25 7 = fast35Blocks25 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell25Block8 : fourCells 1 20439 25 8 = fast35Blocks25 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell25Block9 : fourCells 1 20439 25 9 = fast35Blocks25 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell25Block10 : fourCells 1 20439 25 10 = fast35Blocks25 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell25Block11 : fourCells 1 20439 25 11 = fast35Blocks25 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell25 : weightedShellBall 1 20439 25 = fast35Shells 25 := by
  apply shell_from_blocks 1 20439 25 fast35Blocks25 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast35Shell25Block0
  · exact fast35Shell25Block1
  · exact fast35Shell25Block2
  · exact fast35Shell25Block3
  · exact fast35Shell25Block4
  · exact fast35Shell25Block5
  · exact fast35Shell25Block6
  · exact fast35Shell25Block7
  · exact fast35Shell25Block8
  · exact fast35Shell25Block9
  · exact fast35Shell25Block10
  · exact fast35Shell25Block11

private def fast35Blocks26 : Fin 12 → Ball := ![⟨67883856128496707599285574768,17533649327847901810224775532,321⟩,⟨-301672705721,439062833390,558⟩,⟨0,0,182476⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell26Block0 : fourCells 1 20439 26 0 = fast35Blocks26 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell26Block1 : fourCells 1 20439 26 1 = fast35Blocks26 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell26Block2 : fourCells 1 20439 26 2 = fast35Blocks26 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell26Block3 : fourCells 1 20439 26 3 = fast35Blocks26 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell26Block4 : fourCells 1 20439 26 4 = fast35Blocks26 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell26Block5 : fourCells 1 20439 26 5 = fast35Blocks26 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell26Block6 : fourCells 1 20439 26 6 = fast35Blocks26 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell26Block7 : fourCells 1 20439 26 7 = fast35Blocks26 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell26Block8 : fourCells 1 20439 26 8 = fast35Blocks26 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell26Block9 : fourCells 1 20439 26 9 = fast35Blocks26 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell26Block10 : fourCells 1 20439 26 10 = fast35Blocks26 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell26Block11 : fourCells 1 20439 26 11 = fast35Blocks26 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell26 : weightedShellBall 1 20439 26 = fast35Shells 26 := by
  apply shell_from_blocks 1 20439 26 fast35Blocks26 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast35Shell26Block0
  · exact fast35Shell26Block1
  · exact fast35Shell26Block2
  · exact fast35Shell26Block3
  · exact fast35Shell26Block4
  · exact fast35Shell26Block5
  · exact fast35Shell26Block6
  · exact fast35Shell26Block7
  · exact fast35Shell26Block8
  · exact fast35Shell26Block9
  · exact fast35Shell26Block10
  · exact fast35Shell26Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell27 : weightedShellBall 1 20439 27 = fast35Shells 27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell28 : weightedShellBall 1 20439 28 = fast35Shells 28 := by decide +kernel

private def fast35Blocks29 : Fin 12 → Ball := ![⟨4950792408759840008858882,1142441187841836191932847,494⟩,⟨-191003,288689,883⟩,⟨0,0,250331⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell29Block0 : fourCells 1 20439 29 0 = fast35Blocks29 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell29Block1 : fourCells 1 20439 29 1 = fast35Blocks29 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell29Block2 : fourCells 1 20439 29 2 = fast35Blocks29 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell29Block3 : fourCells 1 20439 29 3 = fast35Blocks29 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell29Block4 : fourCells 1 20439 29 4 = fast35Blocks29 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell29Block5 : fourCells 1 20439 29 5 = fast35Blocks29 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell29Block6 : fourCells 1 20439 29 6 = fast35Blocks29 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell29Block7 : fourCells 1 20439 29 7 = fast35Blocks29 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell29Block8 : fourCells 1 20439 29 8 = fast35Blocks29 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell29Block9 : fourCells 1 20439 29 9 = fast35Blocks29 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell29Block10 : fourCells 1 20439 29 10 = fast35Blocks29 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell29Block11 : fourCells 1 20439 29 11 = fast35Blocks29 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell29 : weightedShellBall 1 20439 29 = fast35Shells 29 := by
  apply shell_from_blocks 1 20439 29 fast35Blocks29 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast35Shell29Block0
  · exact fast35Shell29Block1
  · exact fast35Shell29Block2
  · exact fast35Shell29Block3
  · exact fast35Shell29Block4
  · exact fast35Shell29Block5
  · exact fast35Shell29Block6
  · exact fast35Shell29Block7
  · exact fast35Shell29Block8
  · exact fast35Shell29Block9
  · exact fast35Shell29Block10
  · exact fast35Shell29Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell30 : weightedShellBall 1 20439 30 = fast35Shells 30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell31 : weightedShellBall 1 20439 31 = fast35Shells 31 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast35Blocks32 : Fin 12 → Ball := ![⟨364069878545647927973,75924082549388048967,789⟩,⟨0,0,1438⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell32Block0 : fourCells 1 20439 32 0 = fast35Blocks32 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell32Block1 : fourCells 1 20439 32 1 = fast35Blocks32 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell32Block2 : fourCells 1 20439 32 2 = fast35Blocks32 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell32Block3 : fourCells 1 20439 32 3 = fast35Blocks32 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell32Block4 : fourCells 1 20439 32 4 = fast35Blocks32 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell32Block5 : fourCells 1 20439 32 5 = fast35Blocks32 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell32Block6 : fourCells 1 20439 32 6 = fast35Blocks32 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell32Block7 : fourCells 1 20439 32 7 = fast35Blocks32 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell32Block8 : fourCells 1 20439 32 8 = fast35Blocks32 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell32Block9 : fourCells 1 20439 32 9 = fast35Blocks32 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell32Block10 : fourCells 1 20439 32 10 = fast35Blocks32 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell32Block11 : fourCells 1 20439 32 11 = fast35Blocks32 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell32 : weightedShellBall 1 20439 32 = fast35Shells 32 := by
  apply shell_from_blocks 1 20439 32 fast35Blocks32 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast35Shell32Block0
  · exact fast35Shell32Block1
  · exact fast35Shell32Block2
  · exact fast35Shell32Block3
  · exact fast35Shell32Block4
  · exact fast35Shell32Block5
  · exact fast35Shell32Block6
  · exact fast35Shell32Block7
  · exact fast35Shell32Block8
  · exact fast35Shell32Block9
  · exact fast35Shell32Block10
  · exact fast35Shell32Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell33 : weightedShellBall 1 20439 33 = fast35Shells 33 := by decide +kernel

private def fast35Blocks34 : Fin 12 → Ball := ![⟨641641229634121212,125741213932440484,1100⟩,⟨0,0,2009⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell34Block0 : fourCells 1 20439 34 0 = fast35Blocks34 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell34Block1 : fourCells 1 20439 34 1 = fast35Blocks34 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell34Block2 : fourCells 1 20439 34 2 = fast35Blocks34 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell34Block3 : fourCells 1 20439 34 3 = fast35Blocks34 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell34Block4 : fourCells 1 20439 34 4 = fast35Blocks34 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell34Block5 : fourCells 1 20439 34 5 = fast35Blocks34 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell34Block6 : fourCells 1 20439 34 6 = fast35Blocks34 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell34Block7 : fourCells 1 20439 34 7 = fast35Blocks34 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell34Block8 : fourCells 1 20439 34 8 = fast35Blocks34 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell34Block9 : fourCells 1 20439 34 9 = fast35Blocks34 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell34Block10 : fourCells 1 20439 34 10 = fast35Blocks34 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell34Block11 : fourCells 1 20439 34 11 = fast35Blocks34 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell34 : weightedShellBall 1 20439 34 = fast35Shells 34 := by
  apply shell_from_blocks 1 20439 34 fast35Blocks34 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast35Shell34Block0
  · exact fast35Shell34Block1
  · exact fast35Shell34Block2
  · exact fast35Shell34Block3
  · exact fast35Shell34Block4
  · exact fast35Shell34Block5
  · exact fast35Shell34Block6
  · exact fast35Shell34Block7
  · exact fast35Shell34Block8
  · exact fast35Shell34Block9
  · exact fast35Shell34Block10
  · exact fast35Shell34Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell35 : weightedShellBall 1 20439 35 = fast35Shells 35 := by decide +kernel

private def fast35Blocks36 : Fin 12 → Ball := ![⟨1134144841199246,209618923659043,1541⟩,⟨0,0,1886⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell36Block0 : fourCells 1 20439 36 0 = fast35Blocks36 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell36Block1 : fourCells 1 20439 36 1 = fast35Blocks36 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell36Block2 : fourCells 1 20439 36 2 = fast35Blocks36 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell36Block3 : fourCells 1 20439 36 3 = fast35Blocks36 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell36Block4 : fourCells 1 20439 36 4 = fast35Blocks36 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell36Block5 : fourCells 1 20439 36 5 = fast35Blocks36 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell36Block6 : fourCells 1 20439 36 6 = fast35Blocks36 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell36Block7 : fourCells 1 20439 36 7 = fast35Blocks36 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell36Block8 : fourCells 1 20439 36 8 = fast35Blocks36 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell36Block9 : fourCells 1 20439 36 9 = fast35Blocks36 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell36Block10 : fourCells 1 20439 36 10 = fast35Blocks36 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell36Block11 : fourCells 1 20439 36 11 = fast35Blocks36 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell36 : weightedShellBall 1 20439 36 = fast35Shells 36 := by
  apply shell_from_blocks 1 20439 36 fast35Blocks36 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast35Shell36Block0
  · exact fast35Shell36Block1
  · exact fast35Shell36Block2
  · exact fast35Shell36Block3
  · exact fast35Shell36Block4
  · exact fast35Shell36Block5
  · exact fast35Shell36Block6
  · exact fast35Shell36Block7
  · exact fast35Shell36Block8
  · exact fast35Shell36Block9
  · exact fast35Shell36Block10
  · exact fast35Shell36Block11

private def fast35Blocks37 : Fin 12 → Ball := ![⟨47730667135132,8578002233851,1829⟩,⟨0,0,1344⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell37Block0 : fourCells 1 20439 37 0 = fast35Blocks37 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell37Block1 : fourCells 1 20439 37 1 = fast35Blocks37 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell37Block2 : fourCells 1 20439 37 2 = fast35Blocks37 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell37Block3 : fourCells 1 20439 37 3 = fast35Blocks37 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell37Block4 : fourCells 1 20439 37 4 = fast35Blocks37 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell37Block5 : fourCells 1 20439 37 5 = fast35Blocks37 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell37Block6 : fourCells 1 20439 37 6 = fast35Blocks37 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell37Block7 : fourCells 1 20439 37 7 = fast35Blocks37 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell37Block8 : fourCells 1 20439 37 8 = fast35Blocks37 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell37Block9 : fourCells 1 20439 37 9 = fast35Blocks37 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell37Block10 : fourCells 1 20439 37 10 = fast35Blocks37 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell37Block11 : fourCells 1 20439 37 11 = fast35Blocks37 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell37 : weightedShellBall 1 20439 37 = fast35Shells 37 := by
  apply shell_from_blocks 1 20439 37 fast35Blocks37 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast35Shell37Block0
  · exact fast35Shell37Block1
  · exact fast35Shell37Block2
  · exact fast35Shell37Block3
  · exact fast35Shell37Block4
  · exact fast35Shell37Block5
  · exact fast35Shell37Block6
  · exact fast35Shell37Block7
  · exact fast35Shell37Block8
  · exact fast35Shell37Block9
  · exact fast35Shell37Block10
  · exact fast35Shell37Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell38 : weightedShellBall 1 20439 38 = fast35Shells 38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell39 : weightedShellBall 1 20439 39 = fast35Shells 39 := by decide +kernel

private def fast35Blocks40 : Fin 12 → Ball := ![⟨3571067090,592642555,3099⟩,⟨0,0,1034⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell40Block0 : fourCells 1 20439 40 0 = fast35Blocks40 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell40Block1 : fourCells 1 20439 40 1 = fast35Blocks40 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell40Block2 : fourCells 1 20439 40 2 = fast35Blocks40 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell40Block3 : fourCells 1 20439 40 3 = fast35Blocks40 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell40Block4 : fourCells 1 20439 40 4 = fast35Blocks40 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell40Block5 : fourCells 1 20439 40 5 = fast35Blocks40 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell40Block6 : fourCells 1 20439 40 6 = fast35Blocks40 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell40Block7 : fourCells 1 20439 40 7 = fast35Blocks40 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell40Block8 : fourCells 1 20439 40 8 = fast35Blocks40 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell40Block9 : fourCells 1 20439 40 9 = fast35Blocks40 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell40Block10 : fourCells 1 20439 40 10 = fast35Blocks40 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell40Block11 : fourCells 1 20439 40 11 = fast35Blocks40 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell40 : weightedShellBall 1 20439 40 = fast35Shells 40 := by
  apply shell_from_blocks 1 20439 40 fast35Blocks40 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast35Shell40Block0
  · exact fast35Shell40Block1
  · exact fast35Shell40Block2
  · exact fast35Shell40Block3
  · exact fast35Shell40Block4
  · exact fast35Shell40Block5
  · exact fast35Shell40Block6
  · exact fast35Shell40Block7
  · exact fast35Shell40Block8
  · exact fast35Shell40Block9
  · exact fast35Shell40Block10
  · exact fast35Shell40Block11

private def fast35Blocks41 : Fin 12 → Ball := ![⟨150648581,24378999,3710⟩,⟨0,0,1936⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell41Block0 : fourCells 1 20439 41 0 = fast35Blocks41 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell41Block1 : fourCells 1 20439 41 1 = fast35Blocks41 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell41Block2 : fourCells 1 20439 41 2 = fast35Blocks41 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell41Block3 : fourCells 1 20439 41 3 = fast35Blocks41 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell41Block4 : fourCells 1 20439 41 4 = fast35Blocks41 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell41Block5 : fourCells 1 20439 41 5 = fast35Blocks41 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell41Block6 : fourCells 1 20439 41 6 = fast35Blocks41 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell41Block7 : fourCells 1 20439 41 7 = fast35Blocks41 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell41Block8 : fourCells 1 20439 41 8 = fast35Blocks41 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell41Block9 : fourCells 1 20439 41 9 = fast35Blocks41 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell41Block10 : fourCells 1 20439 41 10 = fast35Blocks41 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell41Block11 : fourCells 1 20439 41 11 = fast35Blocks41 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell41 : weightedShellBall 1 20439 41 = fast35Shells 41 := by
  apply shell_from_blocks 1 20439 41 fast35Blocks41 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast35Shell41Block0
  · exact fast35Shell41Block1
  · exact fast35Shell41Block2
  · exact fast35Shell41Block3
  · exact fast35Shell41Block4
  · exact fast35Shell41Block5
  · exact fast35Shell41Block6
  · exact fast35Shell41Block7
  · exact fast35Shell41Block8
  · exact fast35Shell41Block9
  · exact fast35Shell41Block10
  · exact fast35Shell41Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell42 : weightedShellBall 1 20439 42 = fast35Shells 42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell43 : weightedShellBall 1 20439 43 = fast35Shells 43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell44 : weightedShellBall 1 20439 44 = fast35Shells 44 := by decide +kernel

private def fast35Blocks45 : Fin 12 → Ball := ![⟨408,76,7638⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell45Block0 : fourCells 1 20439 45 0 = fast35Blocks45 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell45Block1 : fourCells 1 20439 45 1 = fast35Blocks45 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell45Block2 : fourCells 1 20439 45 2 = fast35Blocks45 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell45Block3 : fourCells 1 20439 45 3 = fast35Blocks45 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell45Block4 : fourCells 1 20439 45 4 = fast35Blocks45 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell45Block5 : fourCells 1 20439 45 5 = fast35Blocks45 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell45Block6 : fourCells 1 20439 45 6 = fast35Blocks45 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell45Block7 : fourCells 1 20439 45 7 = fast35Blocks45 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell45Block8 : fourCells 1 20439 45 8 = fast35Blocks45 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell45Block9 : fourCells 1 20439 45 9 = fast35Blocks45 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell45Block10 : fourCells 1 20439 45 10 = fast35Blocks45 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell45Block11 : fourCells 1 20439 45 11 = fast35Blocks45 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell45 : weightedShellBall 1 20439 45 = fast35Shells 45 := by
  apply shell_from_blocks 1 20439 45 fast35Blocks45 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast35Shell45Block0
  · exact fast35Shell45Block1
  · exact fast35Shell45Block2
  · exact fast35Shell45Block3
  · exact fast35Shell45Block4
  · exact fast35Shell45Block5
  · exact fast35Shell45Block6
  · exact fast35Shell45Block7
  · exact fast35Shell45Block8
  · exact fast35Shell45Block9
  · exact fast35Shell45Block10
  · exact fast35Shell45Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell46 : weightedShellBall 1 20439 46 = fast35Shells 46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell47 : weightedShellBall 1 20439 47 = fast35Shells 47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell48 : weightedShellBall 1 20439 48 = fast35Shells 48 := by decide +kernel

private def fast35Blocks49 : Fin 12 → Ball := ![⟨0,0,12299⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell49Block0 : fourCells 1 20439 49 0 = fast35Blocks49 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell49Block1 : fourCells 1 20439 49 1 = fast35Blocks49 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell49Block2 : fourCells 1 20439 49 2 = fast35Blocks49 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell49Block3 : fourCells 1 20439 49 3 = fast35Blocks49 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell49Block4 : fourCells 1 20439 49 4 = fast35Blocks49 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell49Block5 : fourCells 1 20439 49 5 = fast35Blocks49 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell49Block6 : fourCells 1 20439 49 6 = fast35Blocks49 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell49Block7 : fourCells 1 20439 49 7 = fast35Blocks49 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell49Block8 : fourCells 1 20439 49 8 = fast35Blocks49 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell49Block9 : fourCells 1 20439 49 9 = fast35Blocks49 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell49Block10 : fourCells 1 20439 49 10 = fast35Blocks49 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell49Block11 : fourCells 1 20439 49 11 = fast35Blocks49 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell49 : weightedShellBall 1 20439 49 = fast35Shells 49 := by
  apply shell_from_blocks 1 20439 49 fast35Blocks49 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast35Shell49Block0
  · exact fast35Shell49Block1
  · exact fast35Shell49Block2
  · exact fast35Shell49Block3
  · exact fast35Shell49Block4
  · exact fast35Shell49Block5
  · exact fast35Shell49Block6
  · exact fast35Shell49Block7
  · exact fast35Shell49Block8
  · exact fast35Shell49Block9
  · exact fast35Shell49Block10
  · exact fast35Shell49Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast35Blocks50 : Fin 12 → Ball := ![⟨0,0,13342⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell50Block0 : fourCells 1 20439 50 0 = fast35Blocks50 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell50Block1 : fourCells 1 20439 50 1 = fast35Blocks50 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell50Block2 : fourCells 1 20439 50 2 = fast35Blocks50 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell50Block3 : fourCells 1 20439 50 3 = fast35Blocks50 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell50Block4 : fourCells 1 20439 50 4 = fast35Blocks50 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell50Block5 : fourCells 1 20439 50 5 = fast35Blocks50 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell50Block6 : fourCells 1 20439 50 6 = fast35Blocks50 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell50Block7 : fourCells 1 20439 50 7 = fast35Blocks50 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell50Block8 : fourCells 1 20439 50 8 = fast35Blocks50 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell50Block9 : fourCells 1 20439 50 9 = fast35Blocks50 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell50Block10 : fourCells 1 20439 50 10 = fast35Blocks50 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell50Block11 : fourCells 1 20439 50 11 = fast35Blocks50 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell50 : weightedShellBall 1 20439 50 = fast35Shells 50 := by
  apply shell_from_blocks 1 20439 50 fast35Blocks50 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast35Shell50Block0
  · exact fast35Shell50Block1
  · exact fast35Shell50Block2
  · exact fast35Shell50Block3
  · exact fast35Shell50Block4
  · exact fast35Shell50Block5
  · exact fast35Shell50Block6
  · exact fast35Shell50Block7
  · exact fast35Shell50Block8
  · exact fast35Shell50Block9
  · exact fast35Shell50Block10
  · exact fast35Shell50Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell51 : weightedShellBall 1 20439 51 = fast35Shells 51 := by decide +kernel

private def fast35Blocks52 : Fin 12 → Ball := ![⟨0,0,12042⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell52Block0 : fourCells 1 20439 52 0 = fast35Blocks52 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell52Block1 : fourCells 1 20439 52 1 = fast35Blocks52 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell52Block2 : fourCells 1 20439 52 2 = fast35Blocks52 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell52Block3 : fourCells 1 20439 52 3 = fast35Blocks52 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell52Block4 : fourCells 1 20439 52 4 = fast35Blocks52 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell52Block5 : fourCells 1 20439 52 5 = fast35Blocks52 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell52Block6 : fourCells 1 20439 52 6 = fast35Blocks52 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell52Block7 : fourCells 1 20439 52 7 = fast35Blocks52 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell52Block8 : fourCells 1 20439 52 8 = fast35Blocks52 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell52Block9 : fourCells 1 20439 52 9 = fast35Blocks52 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell52Block10 : fourCells 1 20439 52 10 = fast35Blocks52 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell52Block11 : fourCells 1 20439 52 11 = fast35Blocks52 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell52 : weightedShellBall 1 20439 52 = fast35Shells 52 := by
  apply shell_from_blocks 1 20439 52 fast35Blocks52 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast35Shell52Block0
  · exact fast35Shell52Block1
  · exact fast35Shell52Block2
  · exact fast35Shell52Block3
  · exact fast35Shell52Block4
  · exact fast35Shell52Block5
  · exact fast35Shell52Block6
  · exact fast35Shell52Block7
  · exact fast35Shell52Block8
  · exact fast35Shell52Block9
  · exact fast35Shell52Block10
  · exact fast35Shell52Block11

private def fast35Blocks53 : Fin 12 → Ball := ![⟨0,0,14437⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell53Block0 : fourCells 1 20439 53 0 = fast35Blocks53 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell53Block1 : fourCells 1 20439 53 1 = fast35Blocks53 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell53Block2 : fourCells 1 20439 53 2 = fast35Blocks53 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell53Block3 : fourCells 1 20439 53 3 = fast35Blocks53 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell53Block4 : fourCells 1 20439 53 4 = fast35Blocks53 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell53Block5 : fourCells 1 20439 53 5 = fast35Blocks53 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell53Block6 : fourCells 1 20439 53 6 = fast35Blocks53 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell53Block7 : fourCells 1 20439 53 7 = fast35Blocks53 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell53Block8 : fourCells 1 20439 53 8 = fast35Blocks53 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell53Block9 : fourCells 1 20439 53 9 = fast35Blocks53 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell53Block10 : fourCells 1 20439 53 10 = fast35Blocks53 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell53Block11 : fourCells 1 20439 53 11 = fast35Blocks53 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell53 : weightedShellBall 1 20439 53 = fast35Shells 53 := by
  apply shell_from_blocks 1 20439 53 fast35Blocks53 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast35Shell53Block0
  · exact fast35Shell53Block1
  · exact fast35Shell53Block2
  · exact fast35Shell53Block3
  · exact fast35Shell53Block4
  · exact fast35Shell53Block5
  · exact fast35Shell53Block6
  · exact fast35Shell53Block7
  · exact fast35Shell53Block8
  · exact fast35Shell53Block9
  · exact fast35Shell53Block10
  · exact fast35Shell53Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell54 : weightedShellBall 1 20439 54 = fast35Shells 54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell55 : weightedShellBall 1 20439 55 = fast35Shells 55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell56 : weightedShellBall 1 20439 56 = fast35Shells 56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell57 : weightedShellBall 1 20439 57 = fast35Shells 57 := by decide +kernel

private def fast35Blocks58 : Fin 12 → Ball := ![⟨0,0,17091⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell58Block0 : fourCells 1 20439 58 0 = fast35Blocks58 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell58Block1 : fourCells 1 20439 58 1 = fast35Blocks58 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell58Block2 : fourCells 1 20439 58 2 = fast35Blocks58 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell58Block3 : fourCells 1 20439 58 3 = fast35Blocks58 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell58Block4 : fourCells 1 20439 58 4 = fast35Blocks58 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell58Block5 : fourCells 1 20439 58 5 = fast35Blocks58 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell58Block6 : fourCells 1 20439 58 6 = fast35Blocks58 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell58Block7 : fourCells 1 20439 58 7 = fast35Blocks58 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell58Block8 : fourCells 1 20439 58 8 = fast35Blocks58 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell58Block9 : fourCells 1 20439 58 9 = fast35Blocks58 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell58Block10 : fourCells 1 20439 58 10 = fast35Blocks58 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell58Block11 : fourCells 1 20439 58 11 = fast35Blocks58 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell58 : weightedShellBall 1 20439 58 = fast35Shells 58 := by
  apply shell_from_blocks 1 20439 58 fast35Blocks58 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast35Shell58Block0
  · exact fast35Shell58Block1
  · exact fast35Shell58Block2
  · exact fast35Shell58Block3
  · exact fast35Shell58Block4
  · exact fast35Shell58Block5
  · exact fast35Shell58Block6
  · exact fast35Shell58Block7
  · exact fast35Shell58Block8
  · exact fast35Shell58Block9
  · exact fast35Shell58Block10
  · exact fast35Shell58Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell59 : weightedShellBall 1 20439 59 = fast35Shells 59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shell60 : weightedShellBall 1 20439 60 = fast35Shells 60 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast35Shells_correct : ∀ n : Fin 61, weightedShellBall 1 20439 n.val = fast35Shells n := by
  intro n
  fin_cases n
  · exact fast35Shell0
  · exact fast35Shell1
  · exact fast35Shell2
  · exact fast35Shell3
  · exact fast35Shell4
  · exact fast35Shell5
  · exact fast35Shell6
  · exact fast35Shell7
  · exact fast35Shell8
  · exact fast35Shell9
  · exact fast35Shell10
  · exact fast35Shell11
  · exact fast35Shell12
  · exact fast35Shell13
  · exact fast35Shell14
  · exact fast35Shell15
  · exact fast35Shell16
  · exact fast35Shell17
  · exact fast35Shell18
  · exact fast35Shell19
  · exact fast35Shell20
  · exact fast35Shell21
  · exact fast35Shell22
  · exact fast35Shell23
  · exact fast35Shell24
  · exact fast35Shell25
  · exact fast35Shell26
  · exact fast35Shell27
  · exact fast35Shell28
  · exact fast35Shell29
  · exact fast35Shell30
  · exact fast35Shell31
  · exact fast35Shell32
  · exact fast35Shell33
  · exact fast35Shell34
  · exact fast35Shell35
  · exact fast35Shell36
  · exact fast35Shell37
  · exact fast35Shell38
  · exact fast35Shell39
  · exact fast35Shell40
  · exact fast35Shell41
  · exact fast35Shell42
  · exact fast35Shell43
  · exact fast35Shell44
  · exact fast35Shell45
  · exact fast35Shell46
  · exact fast35Shell47
  · exact fast35Shell48
  · exact fast35Shell49
  · exact fast35Shell50
  · exact fast35Shell51
  · exact fast35Shell52
  · exact fast35Shell53
  · exact fast35Shell54
  · exact fast35Shell55
  · exact fast35Shell56
  · exact fast35Shell57
  · exact fast35Shell58
  · exact fast35Shell59
  · exact fast35Shell60

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private def endpointCert35 : endpointGuard 1 7 true := by
  have h := endpointSum_eq_table 1 20439 fast35Shells fast35Shells_correct
  unfold endpointGuard
  rw [show endpointMilli 1 7 true = 20439 by decide, h]
  decide +kernel

end A263979EndpointRuntime
theorem OMA.solution : OMA.R_oeis_a263979_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H4 := by
  intro i hlo hhi
  have h (b : Bool) : A263979Quadrature.endpointGuard 1 i b := by
    apply (A263979EndpointRuntime.endpointGuard_agrees 1 i b).mp
    have ih : i=6 ∨ i=7 := by
      have e : i.val = 6 ∨ i.val = 7 := by omega
      rcases e with e|e
      · exact Or.inl (Fin.ext e)
      · exact Or.inr (Fin.ext e)
    rcases ih with rfl|rfl <;> cases b
    · exact A263979EndpointRuntime.endpointCert32
    · exact A263979EndpointRuntime.endpointCert33
    · exact A263979EndpointRuntime.endpointCert34
    · exact A263979EndpointRuntime.endpointCert35
  simpa [A263979Hecke.thetaUpper,A263979Hecke.harmonicTheta,
    A263979Hecke.thetaGeneratorTerm,A263979Known.left,A263979Known.right,
    A263979Known.upperMillis] using A263979Quadrature.sign_at 1 i h
