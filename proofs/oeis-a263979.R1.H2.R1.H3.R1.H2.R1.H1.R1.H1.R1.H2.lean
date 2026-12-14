import OMAReductions.R_oeis_a263979_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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

def fast04Shells : Fin 61 → Ball := ![⟨0,0,0⟩,⟨1310717341292705546615382192967319132493971367623084589776147924,24550154490067124922775898227438717953438431528697183824855792152,12702120⟩,⟨-1326424027790253423728715835586237168752362973139518247778976752,-3901620610239356738071840315779410316647903042045356991226056240,9272048⟩,⟨0,0,0⟩,⟨16313407776621294198486739170548756161010515484487778923870144,17613164074678827666175043107993758716275249560107360832256960,6627392⟩,⟨-605520578483828582000403115055129500933930871047464909637696,-502509003664999092179408682871054398766565410304695067462216,13868120⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-178980216664592292152867144125517706528884968478851013888,-88956110855277946796598426341710857243673271698113248512,4986368⟩,⟨9016396754917820431470713012349191009619134406979719372,3961040609233624638916486470080064124001372206037535216,10527084⟩,⟨248732004170150909878989327132292616073549443998025824,97950344055831172100079974398705664666690328689414272,9650144⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-68605218723043762596994055477568872514559944290176,-20635671564690039105275105073477405766003428085560,126908264⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨4942677713764191307472937177229397512720911360,1203566186258061890467981055763005285154160640,4251648⟩,⟨254016478971495045509155670872164946109652992,58166854633385315967191969618260323603634912,7376376⟩,⟨-10471041365666209709806699124264675626722336,-2262908669743234800281102603495732360974368,8722080⟩,⟨0,0,0⟩,⟨-12237288483688360177930511918750452215808,-2377367307941744449381763434926965272064,8295168⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-2848971871829319009370240978158396,-441916836135671819976663322428144,57594108⟩,⟨262968016986918059371462161381344,39210120535301542232138156952864,121303840⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1642640027731441454703638696,219432106375880421976050560,15384512⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-1502552578658376727691264,-181797731078717615034368,3964928⟩,⟨0,0,0⟩,⟨-3324252820284598730528,-378430403206437350720,6769728⟩,⟨0,0,0⟩,⟨5902893483676830720,634471673524985088,8154432⟩,⟨414140233930549232,43305223359539504,13378456⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨12819378568192,1239520629760,7845376⟩,⟨-1832790900472,-172874522128,34402312⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-1873368,-108864,18819864⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,64519672⟩,⟨0,0,53690208⟩,⟨0,0,0⟩,⟨0,0,118398336⟩,⟨0,0,93084928⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,15859456⟩,⟨0,0,0⟩,⟨0,0,0⟩]

end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell0 : weightedShellBall 0 12102 0 = fast04Shells 0 := by decide +kernel

private def fast04Blocks1 : Fin 12 → Ball := ![⟨-3176728810408298604101903974813198940765313350637379278090211806,6124240166887166961866619658311736890404568768772006659641267650,1247⟩,⟨4930339530913352899868380055691449661569055372769967653177975996,312422503010081690112102598322974960608603877579860914588520047,626⟩,⟨-1400934623848076719858724447220729133105354903126029153804665663,-452837349041551738953899784498967786646460415170929810750998184,433⟩,⟨-28793953951793837841381464586370090683641421530196382577831767,165100532831295686737347268057436591406179261795952646283146800,172⟩,⟨3842055542721759342105713856205022129725740554593907071403017,-11373954770474747169510425143031860950531308543921724975138412,359⟩,⟨-44987361344316782407279279692089796790877507813670348952050,-13343400353066580940707515096765943994016949436892052358188,417⟩,⟨124436130992966481930643330517594565529649950640688735273,67001419228898969203748158677917900120787221030027326572,1464⟩,⟨484216731767800526985455985781542285086831401033391,-802787738965952605320765096416751949692652488105103,1918⟩,⟨-3670472786645194599690336469586600410807155890,3522252698090751076006960475873585630064860342,17800⟩,⟨69043979886533128309295226584605208,91038470654809439339942296381663638,24738⟩,⟨-731449275104215850898728,-2011569360292140506237124,1313808⟩,⟨0,0,1812548⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell1Block0 : fourCells 0 12102 1 0 = fast04Blocks1 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell1Block1 : fourCells 0 12102 1 1 = fast04Blocks1 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell1Block2 : fourCells 0 12102 1 2 = fast04Blocks1 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell1Block3 : fourCells 0 12102 1 3 = fast04Blocks1 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell1Block4 : fourCells 0 12102 1 4 = fast04Blocks1 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell1Block5 : fourCells 0 12102 1 5 = fast04Blocks1 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell1Block6 : fourCells 0 12102 1 6 = fast04Blocks1 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell1Block7 : fourCells 0 12102 1 7 = fast04Blocks1 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell1Block8 : fourCells 0 12102 1 8 = fast04Blocks1 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell1Block9 : fourCells 0 12102 1 9 = fast04Blocks1 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell1Block10 : fourCells 0 12102 1 10 = fast04Blocks1 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell1Block11 : fourCells 0 12102 1 11 = fast04Blocks1 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell1 : weightedShellBall 0 12102 1 = fast04Shells 1 := by
  apply shell_from_blocks 0 12102 1 fast04Blocks1 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast04Shell1Block0
  · exact fast04Shell1Block1
  · exact fast04Shell1Block2
  · exact fast04Shell1Block3
  · exact fast04Shell1Block4
  · exact fast04Shell1Block5
  · exact fast04Shell1Block6
  · exact fast04Shell1Block7
  · exact fast04Shell1Block8
  · exact fast04Shell1Block9
  · exact fast04Shell1Block10
  · exact fast04Shell1Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast04Blocks2 : Fin 12 → Ball := ![⟨57267406317375107276241996457383873561684915992653870742377474,253890582888396634962569612892048673015406045560167120812716679,100⟩,⟨27708277738724734820280699059882341008497757456270662691774150,-10487076507352231325696665545765293434199117015671405617651338,73⟩,⟨-2076202585372656485812805395853662517160705488063831177969981,439761593718153051499964107182168962260798458855787270551207,147⟩,⟨2021279397920190608479453581983413663406781276020161023844,8045128107983531724634741843390122913894056802580740164960,156⟩,⟨-1013068542571661325739954297317771356387268897609217401,-24962909375263033274023343441709896098455698196961221189,413⟩,⟨-165725112948912787328930895179086898700132886034396,-1369068755118293578360570678336171211750369352914,504⟩,⟨866336608668796974741668435758858064853401955,241180865876527095350829163359788160311465640,3477⟩,⟨7631541051859455305834360602729360,-18701086946434820390294980698684292,4627⟩,⟨-240136699640226891898958,292410725097496463639762,245360⟩,⟨0,0,324646⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell2Block0 : fourCells 0 12102 2 0 = fast04Blocks2 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell2Block1 : fourCells 0 12102 2 1 = fast04Blocks2 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell2Block2 : fourCells 0 12102 2 2 = fast04Blocks2 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell2Block3 : fourCells 0 12102 2 3 = fast04Blocks2 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell2Block4 : fourCells 0 12102 2 4 = fast04Blocks2 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell2Block5 : fourCells 0 12102 2 5 = fast04Blocks2 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell2Block6 : fourCells 0 12102 2 6 = fast04Blocks2 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell2Block7 : fourCells 0 12102 2 7 = fast04Blocks2 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell2Block8 : fourCells 0 12102 2 8 = fast04Blocks2 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell2Block9 : fourCells 0 12102 2 9 = fast04Blocks2 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell2Block10 : fourCells 0 12102 2 10 = fast04Blocks2 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell2Block11 : fourCells 0 12102 2 11 = fast04Blocks2 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell2 : weightedShellBall 0 12102 2 = fast04Shells 2 := by
  apply shell_from_blocks 0 12102 2 fast04Blocks2 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast04Shell2Block0
  · exact fast04Shell2Block1
  · exact fast04Shell2Block2
  · exact fast04Shell2Block3
  · exact fast04Shell2Block4
  · exact fast04Shell2Block5
  · exact fast04Shell2Block6
  · exact fast04Shell2Block7
  · exact fast04Shell2Block8
  · exact fast04Shell2Block9
  · exact fast04Shell2Block10
  · exact fast04Shell2Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell3 : weightedShellBall 0 12102 3 = fast04Shells 3 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast04Blocks4 : Fin 12 → Ball := ![⟨253858879103340091802054118712502793356608159610227521661027,276235229176958502437966629406538371956279620657855778883472,72⟩,⟨1041823567575142975978556572535709206336592107479093396510,-1031942549390519260201346063169108986191164150664967938143,72⟩,⟨-3706175922714085031526382761426470354826423540099589172,2402013955167127858217076445642270311116827546711658399,158⟩,⟨14715242482897702150092829454837301650434207241787,25333685485319533480998894168337505031710518142568,174⟩,⟨-41324543547980484244138378462293950570785688,-153506957985861516126120119689918883749741153,777⟩,⟨-3532061346459365757372145249012868,523104806642984878281619962104676,1011⟩,⟨66106297166616642773875,10198507647493259894196,44177⟩,⟨0,0,57112⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell4Block0 : fourCells 0 12102 4 0 = fast04Blocks4 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell4Block1 : fourCells 0 12102 4 1 = fast04Blocks4 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell4Block2 : fourCells 0 12102 4 2 = fast04Blocks4 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell4Block3 : fourCells 0 12102 4 3 = fast04Blocks4 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell4Block4 : fourCells 0 12102 4 4 = fast04Blocks4 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell4Block5 : fourCells 0 12102 4 5 = fast04Blocks4 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell4Block6 : fourCells 0 12102 4 6 = fast04Blocks4 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell4Block7 : fourCells 0 12102 4 7 = fast04Blocks4 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell4Block8 : fourCells 0 12102 4 8 = fast04Blocks4 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell4Block9 : fourCells 0 12102 4 9 = fast04Blocks4 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell4Block10 : fourCells 0 12102 4 10 = fast04Blocks4 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell4Block11 : fourCells 0 12102 4 11 = fast04Blocks4 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell4 : weightedShellBall 0 12102 4 = fast04Shells 4 := by
  apply shell_from_blocks 0 12102 4 fast04Blocks4 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast04Shell4Block0
  · exact fast04Shell4Block1
  · exact fast04Shell4Block2
  · exact fast04Shell4Block3
  · exact fast04Shell4Block4
  · exact fast04Shell4Block5
  · exact fast04Shell4Block6
  · exact fast04Shell4Block7
  · exact fast04Shell4Block8
  · exact fast04Shell4Block9
  · exact fast04Shell4Block10
  · exact fast04Shell4Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast04Blocks5 : Fin 12 → Ball := ![⟨10805956818691922669349292535453336364982214383659449258132,8981858890351369316770211733472502770880694069529666831735,72⟩,⟨6915982610829100012472828267400129087939941539903617157,-8487970212474731198197022248516038605480795335318001359,73⟩,⟨-5328378298924047146718882011421047101019211106417401,4145305929367309060856537072842023514445530423895215,171⟩,⟨1057547685515845687698135914958276437414559400,1588407889510963178635128550591833243076978292,188⟩,⟨-135793150256235234339600854744280616319,-424002908242298036467743277477452356222,1254⟩,⟨-18315063930888193165198749,3311592806051295442549240,1664⟩,⟨645086755596,83714879210,185093⟩,⟨0,0,59130⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell5Block0 : fourCells 0 12102 5 0 = fast04Blocks5 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell5Block1 : fourCells 0 12102 5 1 = fast04Blocks5 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell5Block2 : fourCells 0 12102 5 2 = fast04Blocks5 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell5Block3 : fourCells 0 12102 5 3 = fast04Blocks5 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell5Block4 : fourCells 0 12102 5 4 = fast04Blocks5 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell5Block5 : fourCells 0 12102 5 5 = fast04Blocks5 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell5Block6 : fourCells 0 12102 5 6 = fast04Blocks5 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell5Block7 : fourCells 0 12102 5 7 = fast04Blocks5 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell5Block8 : fourCells 0 12102 5 8 = fast04Blocks5 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell5Block9 : fourCells 0 12102 5 9 = fast04Blocks5 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell5Block10 : fourCells 0 12102 5 10 = fast04Blocks5 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell5Block11 : fourCells 0 12102 5 11 = fast04Blocks5 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell5 : weightedShellBall 0 12102 5 = fast04Shells 5 := by
  apply shell_from_blocks 0 12102 5 fast04Blocks5 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast04Shell5Block0
  · exact fast04Shell5Block1
  · exact fast04Shell5Block2
  · exact fast04Shell5Block3
  · exact fast04Shell5Block4
  · exact fast04Shell5Block5
  · exact fast04Shell5Block6
  · exact fast04Shell5Block7
  · exact fast04Shell5Block8
  · exact fast04Shell5Block9
  · exact fast04Shell5Block10
  · exact fast04Shell5Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell6 : weightedShellBall 0 12102 6 = fast04Shells 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell7 : weightedShellBall 0 12102 7 = fast04Shells 7 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast04Blocks8 : Fin 12 → Ball := ![⟨699138942664204940760079785059232297233298040916273884,347489327809831373009135796015590429630952161858039756,76⟩,⟨2528701489188512524804146011070666828471772701110,-4519801511522631658778834857461184851316290624719,77⟩,⟨-19630488050864944404004472447127750847746639,20109629296245387680587614501928216438126444,238⟩,⟨397636939069047116803432547731144,490198035998427741687542465022508,274⟩,⟨-4401441345286268447726,-10974581617886899809112,8061⟩,⟨0,0,10752⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell8Block0 : fourCells 0 12102 8 0 = fast04Blocks8 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell8Block1 : fourCells 0 12102 8 1 = fast04Blocks8 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell8Block2 : fourCells 0 12102 8 2 = fast04Blocks8 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell8Block3 : fourCells 0 12102 8 3 = fast04Blocks8 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell8Block4 : fourCells 0 12102 8 4 = fast04Blocks8 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell8Block5 : fourCells 0 12102 8 5 = fast04Blocks8 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell8Block6 : fourCells 0 12102 8 6 = fast04Blocks8 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell8Block7 : fourCells 0 12102 8 7 = fast04Blocks8 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell8Block8 : fourCells 0 12102 8 8 = fast04Blocks8 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell8Block9 : fourCells 0 12102 8 9 = fast04Blocks8 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell8Block10 : fourCells 0 12102 8 10 = fast04Blocks8 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell8Block11 : fourCells 0 12102 8 11 = fast04Blocks8 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell8 : weightedShellBall 0 12102 8 = fast04Shells 8 := by
  apply shell_from_blocks 0 12102 8 fast04Blocks8 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast04Shell8Block0
  · exact fast04Shell8Block1
  · exact fast04Shell8Block2
  · exact fast04Shell8Block3
  · exact fast04Shell8Block4
  · exact fast04Shell8Block5
  · exact fast04Shell8Block6
  · exact fast04Shell8Block7
  · exact fast04Shell8Block8
  · exact fast04Shell8Block9
  · exact fast04Shell8Block10
  · exact fast04Shell8Block11

private def fast04Blocks9 : Fin 12 → Ball := ![⟨27828365984425743677023710829575467337869140508372501,12225470928057397764094812679140822442908690260063633,76⟩,⟨19061648693520081244115528529007387669185314287,-36948975571080529746715552260088220700760425105,80⟩,⟨-31781544417598256729296091316978209696525,34298745189487239268461886044525039501964,280⟩,⟨29152209222629348875032894245,34667760457657298264214199294,328⟩,⟨-14093847236082905,-33829012685322702,16203⟩,⟨0,0,15524⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell9Block0 : fourCells 0 12102 9 0 = fast04Blocks9 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell9Block1 : fourCells 0 12102 9 1 = fast04Blocks9 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell9Block2 : fourCells 0 12102 9 2 = fast04Blocks9 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell9Block3 : fourCells 0 12102 9 3 = fast04Blocks9 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell9Block4 : fourCells 0 12102 9 4 = fast04Blocks9 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell9Block5 : fourCells 0 12102 9 5 = fast04Blocks9 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell9Block6 : fourCells 0 12102 9 6 = fast04Blocks9 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell9Block7 : fourCells 0 12102 9 7 = fast04Blocks9 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell9Block8 : fourCells 0 12102 9 8 = fast04Blocks9 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell9Block9 : fourCells 0 12102 9 9 = fast04Blocks9 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell9Block10 : fourCells 0 12102 9 10 = fast04Blocks9 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell9Block11 : fourCells 0 12102 9 11 = fast04Blocks9 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell9 : weightedShellBall 0 12102 9 = fast04Shells 9 := by
  apply shell_from_blocks 0 12102 9 fast04Blocks9 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast04Shell9Block0
  · exact fast04Shell9Block1
  · exact fast04Shell9Block2
  · exact fast04Shell9Block3
  · exact fast04Shell9Block4
  · exact fast04Shell9Block5
  · exact fast04Shell9Block6
  · exact fast04Shell9Block7
  · exact fast04Shell9Block8
  · exact fast04Shell9Block9
  · exact fast04Shell9Block10
  · exact fast04Shell9Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast04Blocks10 : Fin 12 → Ball := ![⟨1110410586502978915922476370325285307619031073512488,437278625589567046584929037092743527665991240091364,76⟩,⟨146399532775120943982921004218933690048060815,-303911808152455404296693188183039747542129335,79⟩,⟨-52271940789430701587290457432307405193,58838460117999963897041657270632184554,339⟩,⟨2153032657090245130162950,2487912188121458878904127,404⟩,⟨-45355054159,-105670258682,33172⟩,⟨0,0,9011⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell10Block0 : fourCells 0 12102 10 0 = fast04Blocks10 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell10Block1 : fourCells 0 12102 10 1 = fast04Blocks10 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell10Block2 : fourCells 0 12102 10 2 = fast04Blocks10 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell10Block3 : fourCells 0 12102 10 3 = fast04Blocks10 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell10Block4 : fourCells 0 12102 10 4 = fast04Blocks10 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell10Block5 : fourCells 0 12102 10 5 = fast04Blocks10 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell10Block6 : fourCells 0 12102 10 6 = fast04Blocks10 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell10Block7 : fourCells 0 12102 10 7 = fast04Blocks10 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell10Block8 : fourCells 0 12102 10 8 = fast04Blocks10 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell10Block9 : fourCells 0 12102 10 9 = fast04Blocks10 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell10Block10 : fourCells 0 12102 10 10 = fast04Blocks10 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell10Block11 : fourCells 0 12102 10 11 = fast04Blocks10 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell10 : weightedShellBall 0 12102 10 = fast04Shells 10 := by
  apply shell_from_blocks 0 12102 10 fast04Blocks10 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast04Shell10Block0
  · exact fast04Shell10Block1
  · exact fast04Shell10Block2
  · exact fast04Shell10Block3
  · exact fast04Shell10Block4
  · exact fast04Shell10Block5
  · exact fast04Shell10Block6
  · exact fast04Shell10Block7
  · exact fast04Shell10Block8
  · exact fast04Shell10Block9
  · exact fast04Shell10Block10
  · exact fast04Shell10Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell11 : weightedShellBall 0 12102 11 = fast04Shells 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell12 : weightedShellBall 0 12102 12 = fast04Shells 12 := by decide +kernel

private def fast04Blocks13 : Fin 12 → Ball := ![⟨72064305309229566790308210972495972758037623769,21676125767974354702813021442802488358227146264,84⟩,⟨72118923581701698143054361766635719322,-174812549226450968215455914955539111530,87⟩,⟨-249116993697935973539018770117,306489947900255742599139241084,711⟩,⟨899387385314,979268762087,866⟩,⟨0,0,131559⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell13Block0 : fourCells 0 12102 13 0 = fast04Blocks13 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell13Block1 : fourCells 0 12102 13 1 = fast04Blocks13 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell13Block2 : fourCells 0 12102 13 2 = fast04Blocks13 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell13Block3 : fourCells 0 12102 13 3 = fast04Blocks13 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell13Block4 : fourCells 0 12102 13 4 = fast04Blocks13 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell13Block5 : fourCells 0 12102 13 5 = fast04Blocks13 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell13Block6 : fourCells 0 12102 13 6 = fast04Blocks13 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell13Block7 : fourCells 0 12102 13 7 = fast04Blocks13 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell13Block8 : fourCells 0 12102 13 8 = fast04Blocks13 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell13Block9 : fourCells 0 12102 13 9 = fast04Blocks13 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell13Block10 : fourCells 0 12102 13 10 = fast04Blocks13 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell13Block11 : fourCells 0 12102 13 11 = fast04Blocks13 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell13 : weightedShellBall 0 12102 13 = fast04Shells 13 := by
  apply shell_from_blocks 0 12102 13 fast04Blocks13 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast04Shell13Block0
  · exact fast04Shell13Block1
  · exact fast04Shell13Block2
  · exact fast04Shell13Block3
  · exact fast04Shell13Block4
  · exact fast04Shell13Block5
  · exact fast04Shell13Block6
  · exact fast04Shell13Block7
  · exact fast04Shell13Block8
  · exact fast04Shell13Block9
  · exact fast04Shell13Block10
  · exact fast04Shell13Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell14 : weightedShellBall 0 12102 14 = fast04Shells 14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell15 : weightedShellBall 0 12102 15 = fast04Shells 15 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast04Blocks16 : Fin 12 → Ball := ![⟨4826833704809080383423612050008078331638862,1175357603872270027187536111589796358681218,94⟩,⟨38762690281701286388247233976315,-104631462279056175475025703315971,99⟩,⟨-1273124258242057098662,1657813653789193418113,1779⟩,⟨0,0,2180⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell16Block0 : fourCells 0 12102 16 0 = fast04Blocks16 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell16Block1 : fourCells 0 12102 16 1 = fast04Blocks16 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell16Block2 : fourCells 0 12102 16 2 = fast04Blocks16 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell16Block3 : fourCells 0 12102 16 3 = fast04Blocks16 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell16Block4 : fourCells 0 12102 16 4 = fast04Blocks16 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell16Block5 : fourCells 0 12102 16 5 = fast04Blocks16 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell16Block6 : fourCells 0 12102 16 6 = fast04Blocks16 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell16Block7 : fourCells 0 12102 16 7 = fast04Blocks16 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell16Block8 : fourCells 0 12102 16 8 = fast04Blocks16 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell16Block9 : fourCells 0 12102 16 9 = fast04Blocks16 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell16Block10 : fourCells 0 12102 16 10 = fast04Blocks16 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell16Block11 : fourCells 0 12102 16 11 = fast04Blocks16 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell16 : weightedShellBall 0 12102 16 = fast04Shells 16 := by
  apply shell_from_blocks 0 12102 16 fast04Blocks16 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast04Shell16Block0
  · exact fast04Shell16Block1
  · exact fast04Shell16Block2
  · exact fast04Shell16Block3
  · exact fast04Shell16Block4
  · exact fast04Shell16Block5
  · exact fast04Shell16Block6
  · exact fast04Shell16Block7
  · exact fast04Shell16Block8
  · exact fast04Shell16Block9
  · exact fast04Shell16Block10
  · exact fast04Shell16Block11

private def fast04Blocks17 : Fin 12 → Ball := ![⟨197217763176307058784711505018119799243848,45160601424323694357199432697624587902361,99⟩,⟨319529343517164390085046389569,-887890034848348296657290717592,103⟩,⟨-2216867704111076233,2929277806245985755,2483⟩,⟨0,0,3042⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell17Block0 : fourCells 0 12102 17 0 = fast04Blocks17 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell17Block1 : fourCells 0 12102 17 1 = fast04Blocks17 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell17Block2 : fourCells 0 12102 17 2 = fast04Blocks17 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell17Block3 : fourCells 0 12102 17 3 = fast04Blocks17 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell17Block4 : fourCells 0 12102 17 4 = fast04Blocks17 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell17Block5 : fourCells 0 12102 17 5 = fast04Blocks17 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell17Block6 : fourCells 0 12102 17 6 = fast04Blocks17 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell17Block7 : fourCells 0 12102 17 7 = fast04Blocks17 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell17Block8 : fourCells 0 12102 17 8 = fast04Blocks17 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell17Block9 : fourCells 0 12102 17 9 = fast04Blocks17 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell17Block10 : fourCells 0 12102 17 10 = fast04Blocks17 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell17Block11 : fourCells 0 12102 17 11 = fast04Blocks17 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell17 : weightedShellBall 0 12102 17 = fast04Shells 17 := by
  apply shell_from_blocks 0 12102 17 fast04Blocks17 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast04Shell17Block0
  · exact fast04Shell17Block1
  · exact fast04Shell17Block2
  · exact fast04Shell17Block3
  · exact fast04Shell17Block4
  · exact fast04Shell17Block5
  · exact fast04Shell17Block6
  · exact fast04Shell17Block7
  · exact fast04Shell17Block8
  · exact fast04Shell17Block9
  · exact fast04Shell17Block10
  · exact fast04Shell17Block11

private def fast04Blocks18 : Fin 12 → Ball := ![⟨8079507226591649043370411381966587908623,1746071504439064843582485739434173694012,104⟩,⟨2648572221181325466934012245,-7556510032257439358509574003,111⟩,⟨-3876982383320002,5190275981220249,3491⟩,⟨0,0,3024⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell18Block0 : fourCells 0 12102 18 0 = fast04Blocks18 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell18Block1 : fourCells 0 12102 18 1 = fast04Blocks18 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell18Block2 : fourCells 0 12102 18 2 = fast04Blocks18 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell18Block3 : fourCells 0 12102 18 3 = fast04Blocks18 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell18Block4 : fourCells 0 12102 18 4 = fast04Blocks18 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell18Block5 : fourCells 0 12102 18 5 = fast04Blocks18 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell18Block6 : fourCells 0 12102 18 6 = fast04Blocks18 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell18Block7 : fourCells 0 12102 18 7 = fast04Blocks18 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell18Block8 : fourCells 0 12102 18 8 = fast04Blocks18 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell18Block9 : fourCells 0 12102 18 9 = fast04Blocks18 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell18Block10 : fourCells 0 12102 18 10 = fast04Blocks18 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell18Block11 : fourCells 0 12102 18 11 = fast04Blocks18 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell18 : weightedShellBall 0 12102 18 = fast04Shells 18 := by
  apply shell_from_blocks 0 12102 18 fast04Blocks18 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast04Shell18Block0
  · exact fast04Shell18Block1
  · exact fast04Shell18Block2
  · exact fast04Shell18Block3
  · exact fast04Shell18Block4
  · exact fast04Shell18Block5
  · exact fast04Shell18Block6
  · exact fast04Shell18Block7
  · exact fast04Shell18Block8
  · exact fast04Shell18Block9
  · exact fast04Shell18Block10
  · exact fast04Shell18Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell19 : weightedShellBall 0 12102 19 = fast04Shells 19 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast04Blocks20 : Fin 12 → Ball := ![⟨13657688039830574541581553686358150130,2653311727614105632067664237556398027,119⟩,⟨184585573035520666373841,-551559096946134633341294,126⟩,⟨-11990537123,16415074151,7056⟩,⟨0,0,1957⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell20Block0 : fourCells 0 12102 20 0 = fast04Blocks20 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell20Block1 : fourCells 0 12102 20 1 = fast04Blocks20 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell20Block2 : fourCells 0 12102 20 2 = fast04Blocks20 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell20Block3 : fourCells 0 12102 20 3 = fast04Blocks20 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell20Block4 : fourCells 0 12102 20 4 = fast04Blocks20 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell20Block5 : fourCells 0 12102 20 5 = fast04Blocks20 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell20Block6 : fourCells 0 12102 20 6 = fast04Blocks20 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell20Block7 : fourCells 0 12102 20 7 = fast04Blocks20 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell20Block8 : fourCells 0 12102 20 8 = fast04Blocks20 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell20Block9 : fourCells 0 12102 20 9 = fast04Blocks20 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell20Block10 : fourCells 0 12102 20 10 = fast04Blocks20 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell20Block11 : fourCells 0 12102 20 11 = fast04Blocks20 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell20 : weightedShellBall 0 12102 20 = fast04Shells 20 := by
  apply shell_from_blocks 0 12102 20 fast04Blocks20 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast04Shell20Block0
  · exact fast04Shell20Block1
  · exact fast04Shell20Block2
  · exact fast04Shell20Block3
  · exact fast04Shell20Block4
  · exact fast04Shell20Block5
  · exact fast04Shell20Block6
  · exact fast04Shell20Block7
  · exact fast04Shell20Block8
  · exact fast04Shell20Block9
  · exact fast04Shell20Block10
  · exact fast04Shell20Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell21 : weightedShellBall 0 12102 21 = fast04Shells 21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell22 : weightedShellBall 0 12102 22 = fast04Shells 22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell23 : weightedShellBall 0 12102 23 = fast04Shells 23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell24 : weightedShellBall 0 12102 24 = fast04Shells 24 := by decide +kernel

private def fast04Blocks25 : Fin 12 → Ball := ![⟨1660240018548554193291331951154,257527293785356564467535318997,188⟩,⟨7973377243577,-26019596319913,201⟩,⟨0,0,33174⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell25Block0 : fourCells 0 12102 25 0 = fast04Blocks25 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell25Block1 : fourCells 0 12102 25 1 = fast04Blocks25 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell25Block2 : fourCells 0 12102 25 2 = fast04Blocks25 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell25Block3 : fourCells 0 12102 25 3 = fast04Blocks25 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell25Block4 : fourCells 0 12102 25 4 = fast04Blocks25 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell25Block5 : fourCells 0 12102 25 5 = fast04Blocks25 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell25Block6 : fourCells 0 12102 25 6 = fast04Blocks25 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell25Block7 : fourCells 0 12102 25 7 = fast04Blocks25 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell25Block8 : fourCells 0 12102 25 8 = fast04Blocks25 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell25Block9 : fourCells 0 12102 25 9 = fast04Blocks25 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell25Block10 : fourCells 0 12102 25 10 = fast04Blocks25 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell25Block11 : fourCells 0 12102 25 11 = fast04Blocks25 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell25 : weightedShellBall 0 12102 25 = fast04Shells 25 := by
  apply shell_from_blocks 0 12102 25 fast04Blocks25 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast04Shell25Block0
  · exact fast04Shell25Block1
  · exact fast04Shell25Block2
  · exact fast04Shell25Block3
  · exact fast04Shell25Block4
  · exact fast04Shell25Block5
  · exact fast04Shell25Block6
  · exact fast04Shell25Block7
  · exact fast04Shell25Block8
  · exact fast04Shell25Block9
  · exact fast04Shell25Block10
  · exact fast04Shell25Block11

private def fast04Blocks26 : Fin 12 → Ball := ![⟨69056727149925960901418080821,10296775350656917827976801039,211⟩,⟨67978495172,-224999343856,226⟩,⟨0,0,31418⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell26Block0 : fourCells 0 12102 26 0 = fast04Blocks26 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell26Block1 : fourCells 0 12102 26 1 = fast04Blocks26 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell26Block2 : fourCells 0 12102 26 2 = fast04Blocks26 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell26Block3 : fourCells 0 12102 26 3 = fast04Blocks26 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell26Block4 : fourCells 0 12102 26 4 = fast04Blocks26 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell26Block5 : fourCells 0 12102 26 5 = fast04Blocks26 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell26Block6 : fourCells 0 12102 26 6 = fast04Blocks26 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell26Block7 : fourCells 0 12102 26 7 = fast04Blocks26 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell26Block8 : fourCells 0 12102 26 8 = fast04Blocks26 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell26Block9 : fourCells 0 12102 26 9 = fast04Blocks26 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell26Block10 : fourCells 0 12102 26 10 = fast04Blocks26 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell26Block11 : fourCells 0 12102 26 11 = fast04Blocks26 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell26 : weightedShellBall 0 12102 26 = fast04Shells 26 := by
  apply shell_from_blocks 0 12102 26 fast04Blocks26 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast04Shell26Block0
  · exact fast04Shell26Block1
  · exact fast04Shell26Block2
  · exact fast04Shell26Block3
  · exact fast04Shell26Block4
  · exact fast04Shell26Block5
  · exact fast04Shell26Block6
  · exact fast04Shell26Block7
  · exact fast04Shell26Block8
  · exact fast04Shell26Block9
  · exact fast04Shell26Block10
  · exact fast04Shell26Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell27 : weightedShellBall 0 12102 27 = fast04Shells 27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell28 : weightedShellBall 0 12102 28 = fast04Shells 28 := by decide +kernel

private def fast04Blocks29 : Fin 12 → Ball := ![⟨5008048865034882483809888,669000324316708603732157,305⟩,⟨42669,-146637,329⟩,⟨0,0,46270⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell29Block0 : fourCells 0 12102 29 0 = fast04Blocks29 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell29Block1 : fourCells 0 12102 29 1 = fast04Blocks29 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell29Block2 : fourCells 0 12102 29 2 = fast04Blocks29 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell29Block3 : fourCells 0 12102 29 3 = fast04Blocks29 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell29Block4 : fourCells 0 12102 29 4 = fast04Blocks29 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell29Block5 : fourCells 0 12102 29 5 = fast04Blocks29 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell29Block6 : fourCells 0 12102 29 6 = fast04Blocks29 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell29Block7 : fourCells 0 12102 29 7 = fast04Blocks29 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell29Block8 : fourCells 0 12102 29 8 = fast04Blocks29 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell29Block9 : fourCells 0 12102 29 9 = fast04Blocks29 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell29Block10 : fourCells 0 12102 29 10 = fast04Blocks29 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell29Block11 : fourCells 0 12102 29 11 = fast04Blocks29 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell29 : weightedShellBall 0 12102 29 = fast04Shells 29 := by
  apply shell_from_blocks 0 12102 29 fast04Blocks29 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast04Shell29Block0
  · exact fast04Shell29Block1
  · exact fast04Shell29Block2
  · exact fast04Shell29Block3
  · exact fast04Shell29Block4
  · exact fast04Shell29Block5
  · exact fast04Shell29Block6
  · exact fast04Shell29Block7
  · exact fast04Shell29Block8
  · exact fast04Shell29Block9
  · exact fast04Shell29Block10
  · exact fast04Shell29Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell30 : weightedShellBall 0 12102 30 = fast04Shells 30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell31 : weightedShellBall 0 12102 31 = fast04Shells 31 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast04Blocks32 : Fin 12 → Ball := ![⟨366834125649017755784,44384211689140042733,464⟩,⟨0,0,504⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell32Block0 : fourCells 0 12102 32 0 = fast04Blocks32 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell32Block1 : fourCells 0 12102 32 1 = fast04Blocks32 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell32Block2 : fourCells 0 12102 32 2 = fast04Blocks32 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell32Block3 : fourCells 0 12102 32 3 = fast04Blocks32 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell32Block4 : fourCells 0 12102 32 4 = fast04Blocks32 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell32Block5 : fourCells 0 12102 32 5 = fast04Blocks32 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell32Block6 : fourCells 0 12102 32 6 = fast04Blocks32 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell32Block7 : fourCells 0 12102 32 7 = fast04Blocks32 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell32Block8 : fourCells 0 12102 32 8 = fast04Blocks32 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell32Block9 : fourCells 0 12102 32 9 = fast04Blocks32 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell32Block10 : fourCells 0 12102 32 10 = fast04Blocks32 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell32Block11 : fourCells 0 12102 32 11 = fast04Blocks32 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell32 : weightedShellBall 0 12102 32 = fast04Shells 32 := by
  apply shell_from_blocks 0 12102 32 fast04Blocks32 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast04Shell32Block0
  · exact fast04Shell32Block1
  · exact fast04Shell32Block2
  · exact fast04Shell32Block3
  · exact fast04Shell32Block4
  · exact fast04Shell32Block5
  · exact fast04Shell32Block6
  · exact fast04Shell32Block7
  · exact fast04Shell32Block8
  · exact fast04Shell32Block9
  · exact fast04Shell32Block10
  · exact fast04Shell32Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell33 : weightedShellBall 0 12102 33 = fast04Shells 33 := by decide +kernel

private def fast04Blocks34 : Fin 12 → Ball := ![⟨645235407663936089,73453106212429610,631⟩,⟨0,0,683⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell34Block0 : fourCells 0 12102 34 0 = fast04Blocks34 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell34Block1 : fourCells 0 12102 34 1 = fast04Blocks34 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell34Block2 : fourCells 0 12102 34 2 = fast04Blocks34 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell34Block3 : fourCells 0 12102 34 3 = fast04Blocks34 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell34Block4 : fourCells 0 12102 34 4 = fast04Blocks34 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell34Block5 : fourCells 0 12102 34 5 = fast04Blocks34 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell34Block6 : fourCells 0 12102 34 6 = fast04Blocks34 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell34Block7 : fourCells 0 12102 34 7 = fast04Blocks34 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell34Block8 : fourCells 0 12102 34 8 = fast04Blocks34 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell34Block9 : fourCells 0 12102 34 9 = fast04Blocks34 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell34Block10 : fourCells 0 12102 34 10 = fast04Blocks34 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell34Block11 : fourCells 0 12102 34 11 = fast04Blocks34 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell34 : weightedShellBall 0 12102 34 = fast04Shells 34 := by
  apply shell_from_blocks 0 12102 34 fast04Blocks34 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast04Shell34Block0
  · exact fast04Shell34Block1
  · exact fast04Shell34Block2
  · exact fast04Shell34Block3
  · exact fast04Shell34Block4
  · exact fast04Shell34Block5
  · exact fast04Shell34Block6
  · exact fast04Shell34Block7
  · exact fast04Shell34Block8
  · exact fast04Shell34Block9
  · exact fast04Shell34Block10
  · exact fast04Shell34Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell35 : weightedShellBall 0 12102 35 = fast04Shells 35 := by decide +kernel

private def fast04Blocks36 : Fin 12 → Ball := ![⟨1138675440524080,122390369121332,869⟩,⟨0,0,704⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell36Block0 : fourCells 0 12102 36 0 = fast04Blocks36 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell36Block1 : fourCells 0 12102 36 1 = fast04Blocks36 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell36Block2 : fourCells 0 12102 36 2 = fast04Blocks36 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell36Block3 : fourCells 0 12102 36 3 = fast04Blocks36 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell36Block4 : fourCells 0 12102 36 4 = fast04Blocks36 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell36Block5 : fourCells 0 12102 36 5 = fast04Blocks36 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell36Block6 : fourCells 0 12102 36 6 = fast04Blocks36 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell36Block7 : fourCells 0 12102 36 7 = fast04Blocks36 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell36Block8 : fourCells 0 12102 36 8 = fast04Blocks36 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell36Block9 : fourCells 0 12102 36 9 = fast04Blocks36 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell36Block10 : fourCells 0 12102 36 10 = fast04Blocks36 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell36Block11 : fourCells 0 12102 36 11 = fast04Blocks36 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell36 : weightedShellBall 0 12102 36 = fast04Shells 36 := by
  apply shell_from_blocks 0 12102 36 fast04Blocks36 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast04Shell36Block0
  · exact fast04Shell36Block1
  · exact fast04Shell36Block2
  · exact fast04Shell36Block3
  · exact fast04Shell36Block4
  · exact fast04Shell36Block5
  · exact fast04Shell36Block6
  · exact fast04Shell36Block7
  · exact fast04Shell36Block8
  · exact fast04Shell36Block9
  · exact fast04Shell36Block10
  · exact fast04Shell36Block11

private def fast04Blocks37 : Fin 12 → Ball := ![⟨47888556189934,5007542016598,1027⟩,⟨0,0,520⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell37Block0 : fourCells 0 12102 37 0 = fast04Blocks37 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell37Block1 : fourCells 0 12102 37 1 = fast04Blocks37 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell37Block2 : fourCells 0 12102 37 2 = fast04Blocks37 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell37Block3 : fourCells 0 12102 37 3 = fast04Blocks37 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell37Block4 : fourCells 0 12102 37 4 = fast04Blocks37 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell37Block5 : fourCells 0 12102 37 5 = fast04Blocks37 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell37Block6 : fourCells 0 12102 37 6 = fast04Blocks37 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell37Block7 : fourCells 0 12102 37 7 = fast04Blocks37 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell37Block8 : fourCells 0 12102 37 8 = fast04Blocks37 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell37Block9 : fourCells 0 12102 37 9 = fast04Blocks37 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell37Block10 : fourCells 0 12102 37 10 = fast04Blocks37 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell37Block11 : fourCells 0 12102 37 11 = fast04Blocks37 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell37 : weightedShellBall 0 12102 37 = fast04Shells 37 := by
  apply shell_from_blocks 0 12102 37 fast04Blocks37 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast04Shell37Block0
  · exact fast04Shell37Block1
  · exact fast04Shell37Block2
  · exact fast04Shell37Block3
  · exact fast04Shell37Block4
  · exact fast04Shell37Block5
  · exact fast04Shell37Block6
  · exact fast04Shell37Block7
  · exact fast04Shell37Block8
  · exact fast04Shell37Block9
  · exact fast04Shell37Block10
  · exact fast04Shell37Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell38 : weightedShellBall 0 12102 38 = fast04Shells 38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell39 : weightedShellBall 0 12102 39 = fast04Shells 39 := by decide +kernel

private def fast04Blocks40 : Fin 12 → Ball := ![⟨3576835538,345848390,1708⟩,⟨0,0,481⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell40Block0 : fourCells 0 12102 40 0 = fast04Blocks40 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell40Block1 : fourCells 0 12102 40 1 = fast04Blocks40 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell40Block2 : fourCells 0 12102 40 2 = fast04Blocks40 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell40Block3 : fourCells 0 12102 40 3 = fast04Blocks40 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell40Block4 : fourCells 0 12102 40 4 = fast04Blocks40 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell40Block5 : fourCells 0 12102 40 5 = fast04Blocks40 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell40Block6 : fourCells 0 12102 40 6 = fast04Blocks40 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell40Block7 : fourCells 0 12102 40 7 = fast04Blocks40 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell40Block8 : fourCells 0 12102 40 8 = fast04Blocks40 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell40Block9 : fourCells 0 12102 40 9 = fast04Blocks40 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell40Block10 : fourCells 0 12102 40 10 = fast04Blocks40 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell40Block11 : fourCells 0 12102 40 11 = fast04Blocks40 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell40 : weightedShellBall 0 12102 40 = fast04Shells 40 := by
  apply shell_from_blocks 0 12102 40 fast04Blocks40 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast04Shell40Block0
  · exact fast04Shell40Block1
  · exact fast04Shell40Block2
  · exact fast04Shell40Block3
  · exact fast04Shell40Block4
  · exact fast04Shell40Block5
  · exact fast04Shell40Block6
  · exact fast04Shell40Block7
  · exact fast04Shell40Block8
  · exact fast04Shell40Block9
  · exact fast04Shell40Block10
  · exact fast04Shell40Block11

private def fast04Blocks41 : Fin 12 → Ball := ![⟨150822161,14226014,2031⟩,⟨0,0,800⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell41Block0 : fourCells 0 12102 41 0 = fast04Blocks41 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell41Block1 : fourCells 0 12102 41 1 = fast04Blocks41 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell41Block2 : fourCells 0 12102 41 2 = fast04Blocks41 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell41Block3 : fourCells 0 12102 41 3 = fast04Blocks41 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell41Block4 : fourCells 0 12102 41 4 = fast04Blocks41 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell41Block5 : fourCells 0 12102 41 5 = fast04Blocks41 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell41Block6 : fourCells 0 12102 41 6 = fast04Blocks41 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell41Block7 : fourCells 0 12102 41 7 = fast04Blocks41 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell41Block8 : fourCells 0 12102 41 8 = fast04Blocks41 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell41Block9 : fourCells 0 12102 41 9 = fast04Blocks41 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell41Block10 : fourCells 0 12102 41 10 = fast04Blocks41 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell41Block11 : fourCells 0 12102 41 11 = fast04Blocks41 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell41 : weightedShellBall 0 12102 41 = fast04Shells 41 := by
  apply shell_from_blocks 0 12102 41 fast04Blocks41 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast04Shell41Block0
  · exact fast04Shell41Block1
  · exact fast04Shell41Block2
  · exact fast04Shell41Block3
  · exact fast04Shell41Block4
  · exact fast04Shell41Block5
  · exact fast04Shell41Block6
  · exact fast04Shell41Block7
  · exact fast04Shell41Block8
  · exact fast04Shell41Block9
  · exact fast04Shell41Block10
  · exact fast04Shell41Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell42 : weightedShellBall 0 12102 42 = fast04Shells 42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell43 : weightedShellBall 0 12102 43 = fast04Shells 43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell44 : weightedShellBall 0 12102 44 = fast04Shells 44 := by decide +kernel

private def fast04Blocks45 : Fin 12 → Ball := ![⟨413,24,4149⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell45Block0 : fourCells 0 12102 45 0 = fast04Blocks45 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell45Block1 : fourCells 0 12102 45 1 = fast04Blocks45 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell45Block2 : fourCells 0 12102 45 2 = fast04Blocks45 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell45Block3 : fourCells 0 12102 45 3 = fast04Blocks45 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell45Block4 : fourCells 0 12102 45 4 = fast04Blocks45 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell45Block5 : fourCells 0 12102 45 5 = fast04Blocks45 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell45Block6 : fourCells 0 12102 45 6 = fast04Blocks45 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell45Block7 : fourCells 0 12102 45 7 = fast04Blocks45 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell45Block8 : fourCells 0 12102 45 8 = fast04Blocks45 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell45Block9 : fourCells 0 12102 45 9 = fast04Blocks45 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell45Block10 : fourCells 0 12102 45 10 = fast04Blocks45 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell45Block11 : fourCells 0 12102 45 11 = fast04Blocks45 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell45 : weightedShellBall 0 12102 45 = fast04Shells 45 := by
  apply shell_from_blocks 0 12102 45 fast04Blocks45 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast04Shell45Block0
  · exact fast04Shell45Block1
  · exact fast04Shell45Block2
  · exact fast04Shell45Block3
  · exact fast04Shell45Block4
  · exact fast04Shell45Block5
  · exact fast04Shell45Block6
  · exact fast04Shell45Block7
  · exact fast04Shell45Block8
  · exact fast04Shell45Block9
  · exact fast04Shell45Block10
  · exact fast04Shell45Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell46 : weightedShellBall 0 12102 46 = fast04Shells 46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell47 : weightedShellBall 0 12102 47 = fast04Shells 47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell48 : weightedShellBall 0 12102 48 = fast04Shells 48 := by decide +kernel

private def fast04Blocks49 : Fin 12 → Ball := ![⟨0,0,6718⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell49Block0 : fourCells 0 12102 49 0 = fast04Blocks49 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell49Block1 : fourCells 0 12102 49 1 = fast04Blocks49 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell49Block2 : fourCells 0 12102 49 2 = fast04Blocks49 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell49Block3 : fourCells 0 12102 49 3 = fast04Blocks49 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell49Block4 : fourCells 0 12102 49 4 = fast04Blocks49 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell49Block5 : fourCells 0 12102 49 5 = fast04Blocks49 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell49Block6 : fourCells 0 12102 49 6 = fast04Blocks49 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell49Block7 : fourCells 0 12102 49 7 = fast04Blocks49 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell49Block8 : fourCells 0 12102 49 8 = fast04Blocks49 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell49Block9 : fourCells 0 12102 49 9 = fast04Blocks49 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell49Block10 : fourCells 0 12102 49 10 = fast04Blocks49 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell49Block11 : fourCells 0 12102 49 11 = fast04Blocks49 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell49 : weightedShellBall 0 12102 49 = fast04Shells 49 := by
  apply shell_from_blocks 0 12102 49 fast04Blocks49 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast04Shell49Block0
  · exact fast04Shell49Block1
  · exact fast04Shell49Block2
  · exact fast04Shell49Block3
  · exact fast04Shell49Block4
  · exact fast04Shell49Block5
  · exact fast04Shell49Block6
  · exact fast04Shell49Block7
  · exact fast04Shell49Block8
  · exact fast04Shell49Block9
  · exact fast04Shell49Block10
  · exact fast04Shell49Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast04Blocks50 : Fin 12 → Ball := ![⟨0,0,7822⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell50Block0 : fourCells 0 12102 50 0 = fast04Blocks50 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell50Block1 : fourCells 0 12102 50 1 = fast04Blocks50 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell50Block2 : fourCells 0 12102 50 2 = fast04Blocks50 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell50Block3 : fourCells 0 12102 50 3 = fast04Blocks50 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell50Block4 : fourCells 0 12102 50 4 = fast04Blocks50 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell50Block5 : fourCells 0 12102 50 5 = fast04Blocks50 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell50Block6 : fourCells 0 12102 50 6 = fast04Blocks50 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell50Block7 : fourCells 0 12102 50 7 = fast04Blocks50 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell50Block8 : fourCells 0 12102 50 8 = fast04Blocks50 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell50Block9 : fourCells 0 12102 50 9 = fast04Blocks50 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell50Block10 : fourCells 0 12102 50 10 = fast04Blocks50 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell50Block11 : fourCells 0 12102 50 11 = fast04Blocks50 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell50 : weightedShellBall 0 12102 50 = fast04Shells 50 := by
  apply shell_from_blocks 0 12102 50 fast04Blocks50 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast04Shell50Block0
  · exact fast04Shell50Block1
  · exact fast04Shell50Block2
  · exact fast04Shell50Block3
  · exact fast04Shell50Block4
  · exact fast04Shell50Block5
  · exact fast04Shell50Block6
  · exact fast04Shell50Block7
  · exact fast04Shell50Block8
  · exact fast04Shell50Block9
  · exact fast04Shell50Block10
  · exact fast04Shell50Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell51 : weightedShellBall 0 12102 51 = fast04Shells 51 := by decide +kernel

private def fast04Blocks52 : Fin 12 → Ball := ![⟨0,0,7773⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell52Block0 : fourCells 0 12102 52 0 = fast04Blocks52 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell52Block1 : fourCells 0 12102 52 1 = fast04Blocks52 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell52Block2 : fourCells 0 12102 52 2 = fast04Blocks52 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell52Block3 : fourCells 0 12102 52 3 = fast04Blocks52 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell52Block4 : fourCells 0 12102 52 4 = fast04Blocks52 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell52Block5 : fourCells 0 12102 52 5 = fast04Blocks52 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell52Block6 : fourCells 0 12102 52 6 = fast04Blocks52 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell52Block7 : fourCells 0 12102 52 7 = fast04Blocks52 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell52Block8 : fourCells 0 12102 52 8 = fast04Blocks52 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell52Block9 : fourCells 0 12102 52 9 = fast04Blocks52 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell52Block10 : fourCells 0 12102 52 10 = fast04Blocks52 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell52Block11 : fourCells 0 12102 52 11 = fast04Blocks52 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell52 : weightedShellBall 0 12102 52 = fast04Shells 52 := by
  apply shell_from_blocks 0 12102 52 fast04Blocks52 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast04Shell52Block0
  · exact fast04Shell52Block1
  · exact fast04Shell52Block2
  · exact fast04Shell52Block3
  · exact fast04Shell52Block4
  · exact fast04Shell52Block5
  · exact fast04Shell52Block6
  · exact fast04Shell52Block7
  · exact fast04Shell52Block8
  · exact fast04Shell52Block9
  · exact fast04Shell52Block10
  · exact fast04Shell52Block11

private def fast04Blocks53 : Fin 12 → Ball := ![⟨0,0,9376⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell53Block0 : fourCells 0 12102 53 0 = fast04Blocks53 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell53Block1 : fourCells 0 12102 53 1 = fast04Blocks53 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell53Block2 : fourCells 0 12102 53 2 = fast04Blocks53 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell53Block3 : fourCells 0 12102 53 3 = fast04Blocks53 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell53Block4 : fourCells 0 12102 53 4 = fast04Blocks53 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell53Block5 : fourCells 0 12102 53 5 = fast04Blocks53 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell53Block6 : fourCells 0 12102 53 6 = fast04Blocks53 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell53Block7 : fourCells 0 12102 53 7 = fast04Blocks53 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell53Block8 : fourCells 0 12102 53 8 = fast04Blocks53 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell53Block9 : fourCells 0 12102 53 9 = fast04Blocks53 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell53Block10 : fourCells 0 12102 53 10 = fast04Blocks53 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell53Block11 : fourCells 0 12102 53 11 = fast04Blocks53 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell53 : weightedShellBall 0 12102 53 = fast04Shells 53 := by
  apply shell_from_blocks 0 12102 53 fast04Blocks53 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast04Shell53Block0
  · exact fast04Shell53Block1
  · exact fast04Shell53Block2
  · exact fast04Shell53Block3
  · exact fast04Shell53Block4
  · exact fast04Shell53Block5
  · exact fast04Shell53Block6
  · exact fast04Shell53Block7
  · exact fast04Shell53Block8
  · exact fast04Shell53Block9
  · exact fast04Shell53Block10
  · exact fast04Shell53Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell54 : weightedShellBall 0 12102 54 = fast04Shells 54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell55 : weightedShellBall 0 12102 55 = fast04Shells 55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell56 : weightedShellBall 0 12102 56 = fast04Shells 56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell57 : weightedShellBall 0 12102 57 = fast04Shells 57 := by decide +kernel

private def fast04Blocks58 : Fin 12 → Ball := ![⟨0,0,12088⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell58Block0 : fourCells 0 12102 58 0 = fast04Blocks58 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell58Block1 : fourCells 0 12102 58 1 = fast04Blocks58 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell58Block2 : fourCells 0 12102 58 2 = fast04Blocks58 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell58Block3 : fourCells 0 12102 58 3 = fast04Blocks58 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell58Block4 : fourCells 0 12102 58 4 = fast04Blocks58 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell58Block5 : fourCells 0 12102 58 5 = fast04Blocks58 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell58Block6 : fourCells 0 12102 58 6 = fast04Blocks58 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell58Block7 : fourCells 0 12102 58 7 = fast04Blocks58 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell58Block8 : fourCells 0 12102 58 8 = fast04Blocks58 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell58Block9 : fourCells 0 12102 58 9 = fast04Blocks58 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell58Block10 : fourCells 0 12102 58 10 = fast04Blocks58 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell58Block11 : fourCells 0 12102 58 11 = fast04Blocks58 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell58 : weightedShellBall 0 12102 58 = fast04Shells 58 := by
  apply shell_from_blocks 0 12102 58 fast04Blocks58 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast04Shell58Block0
  · exact fast04Shell58Block1
  · exact fast04Shell58Block2
  · exact fast04Shell58Block3
  · exact fast04Shell58Block4
  · exact fast04Shell58Block5
  · exact fast04Shell58Block6
  · exact fast04Shell58Block7
  · exact fast04Shell58Block8
  · exact fast04Shell58Block9
  · exact fast04Shell58Block10
  · exact fast04Shell58Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell59 : weightedShellBall 0 12102 59 = fast04Shells 59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shell60 : weightedShellBall 0 12102 60 = fast04Shells 60 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast04Shells_correct : ∀ n : Fin 61, weightedShellBall 0 12102 n.val = fast04Shells n := by
  intro n
  fin_cases n
  · exact fast04Shell0
  · exact fast04Shell1
  · exact fast04Shell2
  · exact fast04Shell3
  · exact fast04Shell4
  · exact fast04Shell5
  · exact fast04Shell6
  · exact fast04Shell7
  · exact fast04Shell8
  · exact fast04Shell9
  · exact fast04Shell10
  · exact fast04Shell11
  · exact fast04Shell12
  · exact fast04Shell13
  · exact fast04Shell14
  · exact fast04Shell15
  · exact fast04Shell16
  · exact fast04Shell17
  · exact fast04Shell18
  · exact fast04Shell19
  · exact fast04Shell20
  · exact fast04Shell21
  · exact fast04Shell22
  · exact fast04Shell23
  · exact fast04Shell24
  · exact fast04Shell25
  · exact fast04Shell26
  · exact fast04Shell27
  · exact fast04Shell28
  · exact fast04Shell29
  · exact fast04Shell30
  · exact fast04Shell31
  · exact fast04Shell32
  · exact fast04Shell33
  · exact fast04Shell34
  · exact fast04Shell35
  · exact fast04Shell36
  · exact fast04Shell37
  · exact fast04Shell38
  · exact fast04Shell39
  · exact fast04Shell40
  · exact fast04Shell41
  · exact fast04Shell42
  · exact fast04Shell43
  · exact fast04Shell44
  · exact fast04Shell45
  · exact fast04Shell46
  · exact fast04Shell47
  · exact fast04Shell48
  · exact fast04Shell49
  · exact fast04Shell50
  · exact fast04Shell51
  · exact fast04Shell52
  · exact fast04Shell53
  · exact fast04Shell54
  · exact fast04Shell55
  · exact fast04Shell56
  · exact fast04Shell57
  · exact fast04Shell58
  · exact fast04Shell59
  · exact fast04Shell60

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private def endpointCert04 : endpointGuard 0 2 false := by
  have h := endpointSum_eq_table 0 12102 fast04Shells fast04Shells_correct
  unfold endpointGuard
  rw [show endpointMilli 0 2 false = 12102 by decide, h]
  decide +kernel

end A263979EndpointRuntime
namespace A263979EndpointRuntime

def fast05Shells : Fin 61 → Ball := ![⟨0,0,0⟩,⟨1310494117568402322289919010474651958278251026882117669893639764,24548040001210095006422756102040479876038445573626852489976435120,12705412⟩,⟨-1326200550137463269036358056396674191474864763622876960316109776,-3901347797868435199299465688077023752786372987047195974741322080,9272624⟩,⟨0,0,0⟩,⟨16311878917125652262620777714745617274394029214807172489120000,17613131659551018716549795725461494427143388757119872447286336,6633088⟩,⟨-605478813458986378790614748134064895669426211162194906501080,-502518913328172778308544411583734231433403857905252504373672,13886936⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-178974411499781453379849014725079818671001383730077928704,-88960761358518000017674447874412418981702381182895647488,4978944⟩,⟨9016158693215422162036677100055139494661172849072730388,3961269469295992883598464436732511409328366098835569880,10527408⟩,⟨248726563680756247045680831575639754329165851806363104,97956411086656389672370823941222040546242402898298016,9650368⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-68604292630958975651240806047273159699426005688024,-20637110265501765054972078211302966013365415441112,126914928⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨4942632663405169534516582166739289033267277824,1203655066272789152385121394128123213868650496,4251648⟩,⟨254014417372311849033104099885120962043474304,58171205167638362735014372492674143933203520,7376376⟩,⟨-10470965225732851086345710755612268345782080,-2263079738862484145633079126575347089181392,8723376⟩,⟨0,0,0⟩,⟨-12237215893642617288506654297099408087936,-2377550068404093002542897033070392609280,8296064⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-2848960933292455732259082106313352,-441951696368339243968961939838264,57595824⟩,⟨262967082050473045814228213813280,39213224342937783308571577739584,121303840⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1642635315632303663649731864,219449621999604947238459992,15384840⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-1502549028731282124304384,-181812331887402032599040,3964928⟩,⟨0,0,0⟩,⟨-3324245852828449928288,-378460894396071962272,6769728⟩,⟨0,0,0⟩,⟨5902882434105951744,634522933122022656,8154432⟩,⟨414139499633547800,43308726204274552,13378456⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨12819359089152,1239621171712,7845376⟩,⟨-1832788251336,-172888679208,34402312⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-1873368,-108864,18819864⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,64519672⟩,⟨0,0,53690208⟩,⟨0,0,0⟩,⟨0,0,118398336⟩,⟨0,0,93084928⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,15860768⟩,⟨0,0,0⟩,⟨0,0,0⟩]

end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell0 : weightedShellBall 0 12103 0 = fast05Shells 0 := by decide +kernel

private def fast05Blocks1 : Fin 12 → Ball := ![⟨-3176478394270315499908391568070610967150603911758357169126375130,6122231490702667742142248831553498035066447245386124059544006678,1247⟩,⟨4929702366648103574912825074952669923618501853150469252597986383,314909638189904874015113699370277785826203592904428230831639707,626⟩,⟨-1400429623897300094869244558634796366690692068762879139088494135,-453806426651521924362075293858672399687605316249081668152941525,433⟩,⟨-28984146668448391258122380318228452573106651203236056713615903,165056575798750973726944486282215884034154274550035799887767775,172⟩,⟨3858164986363505216990033513383709131113082673741324320935176,-11367919503873581670592984115621847489784177621884164952527450,359⟩,⟨-44961699108308169460130829639225280308262356987352540346021,-13425495778244293479512803360892156536666151780139330213854,416⟩,⟨124292319572242929098632694123359897118143057332896617758,67263175472481000797267468508070873132008663174537968444,1466⟩,⟨486226085229132194942167814294926490029939467833065,-801563945447573420617339044599768761241693545363065,1918⟩,⟨-3680274948890504898820945769631259816932993532,3511976575143674089675867724182947231669995540,17812⟩,⟨68752976162136892599906314295939196,91258144716605450229444930761991242,24736⟩,⟨-724452623955211704076916,-2014097070942638758214712,1314736⟩,⟨0,0,1812432⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell1Block0 : fourCells 0 12103 1 0 = fast05Blocks1 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell1Block1 : fourCells 0 12103 1 1 = fast05Blocks1 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell1Block2 : fourCells 0 12103 1 2 = fast05Blocks1 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell1Block3 : fourCells 0 12103 1 3 = fast05Blocks1 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell1Block4 : fourCells 0 12103 1 4 = fast05Blocks1 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell1Block5 : fourCells 0 12103 1 5 = fast05Blocks1 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell1Block6 : fourCells 0 12103 1 6 = fast05Blocks1 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell1Block7 : fourCells 0 12103 1 7 = fast05Blocks1 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell1Block8 : fourCells 0 12103 1 8 = fast05Blocks1 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell1Block9 : fourCells 0 12103 1 9 = fast05Blocks1 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell1Block10 : fourCells 0 12103 1 10 = fast05Blocks1 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell1Block11 : fourCells 0 12103 1 11 = fast05Blocks1 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell1 : weightedShellBall 0 12103 1 = fast05Shells 1 := by
  apply shell_from_blocks 0 12103 1 fast05Blocks1 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast05Shell1Block0
  · exact fast05Shell1Block1
  · exact fast05Shell1Block2
  · exact fast05Shell1Block3
  · exact fast05Shell1Block4
  · exact fast05Shell1Block5
  · exact fast05Shell1Block6
  · exact fast05Shell1Block7
  · exact fast05Shell1Block8
  · exact fast05Shell1Block9
  · exact fast05Shell1Block10
  · exact fast05Shell1Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast05Blocks2 : Fin 12 → Ball := ![⟨57250490423070282210260215350420155359268207549176660124969479,253861404574519420859562313100093875752615305784014130660637658,100⟩,⟨27711464778276898076144138682858760989216745686181642935514421,-10473396368091928980947881446568814879977637412593745329663763,73⟩,⟨-2076431898396659330662155890928423154756179676991037120901375,438206900006212074778976542297355477175697460253650830981530,147⟩,⟨2012058410095025261654467641899462768385077845982037603753,8047224277152578995780062906545546496743527615581337157136,156⟩,⟨-977603441445546924658436459800070438557262209151152127,-24963931986750338663661764573330124363795089582311765783,413⟩,⟨-165721086509259133910052504046237906894612141860360,-1670068831184371321141110706854832116928485354113,503⟩,⟨865824709699468041013482106426777491049244701,242997265297852664250643435384847932364013788,3482⟩,⟨7678215601557408232298187073921119,-18681927157265755511484142043184959,4627⟩,⟨-240949104702294787582750,291741085002851398511136,245528⟩,⟨0,0,324510⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell2Block0 : fourCells 0 12103 2 0 = fast05Blocks2 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell2Block1 : fourCells 0 12103 2 1 = fast05Blocks2 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell2Block2 : fourCells 0 12103 2 2 = fast05Blocks2 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell2Block3 : fourCells 0 12103 2 3 = fast05Blocks2 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell2Block4 : fourCells 0 12103 2 4 = fast05Blocks2 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell2Block5 : fourCells 0 12103 2 5 = fast05Blocks2 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell2Block6 : fourCells 0 12103 2 6 = fast05Blocks2 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell2Block7 : fourCells 0 12103 2 7 = fast05Blocks2 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell2Block8 : fourCells 0 12103 2 8 = fast05Blocks2 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell2Block9 : fourCells 0 12103 2 9 = fast05Blocks2 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell2Block10 : fourCells 0 12103 2 10 = fast05Blocks2 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell2Block11 : fourCells 0 12103 2 11 = fast05Blocks2 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell2 : weightedShellBall 0 12103 2 = fast05Shells 2 := by
  apply shell_from_blocks 0 12103 2 fast05Blocks2 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast05Shell2Block0
  · exact fast05Shell2Block1
  · exact fast05Shell2Block2
  · exact fast05Shell2Block3
  · exact fast05Shell2Block4
  · exact fast05Shell2Block5
  · exact fast05Shell2Block6
  · exact fast05Shell2Block7
  · exact fast05Shell2Block8
  · exact fast05Shell2Block9
  · exact fast05Shell2Block10
  · exact fast05Shell2Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell3 : weightedShellBall 0 12103 3 = fast05Shells 3 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast05Blocks4 : Fin 12 → Ball := ![⟨253834557837074687019622411272507958654020042434625504566994,276234234155160997347048414049785790713405133845419564413895,72⟩,⟨1042258091270791827427405590356308000419020725750552951871,-1031451281723446104807845080931420338917484079100202039968,72⟩,⟨-3707862943787177535574425552150693137225600509398366142,2399281697265736065912292324685580127865309371603632506,158⟩,⟨14686666042521099663712287640466610234129580988895,25350004031980009177974213268449033477662729374688,174⟩,⟨-41108585686775131696463114053196097357298407,-153564195932745545682457998692865587150611372,777⟩,⟨-3532992437292332455970190392224216,516728263648713004530613748115626,1009⟩,⟨66084767853653579523505,10336589111617714103474,44263⟩,⟨0,0,57117⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell4Block0 : fourCells 0 12103 4 0 = fast05Blocks4 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell4Block1 : fourCells 0 12103 4 1 = fast05Blocks4 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell4Block2 : fourCells 0 12103 4 2 = fast05Blocks4 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell4Block3 : fourCells 0 12103 4 3 = fast05Blocks4 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell4Block4 : fourCells 0 12103 4 4 = fast05Blocks4 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell4Block5 : fourCells 0 12103 4 5 = fast05Blocks4 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell4Block6 : fourCells 0 12103 4 6 = fast05Blocks4 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell4Block7 : fourCells 0 12103 4 7 = fast05Blocks4 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell4Block8 : fourCells 0 12103 4 8 = fast05Blocks4 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell4Block9 : fourCells 0 12103 4 9 = fast05Blocks4 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell4Block10 : fourCells 0 12103 4 10 = fast05Blocks4 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell4Block11 : fourCells 0 12103 4 11 = fast05Blocks4 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell4 : weightedShellBall 0 12103 4 = fast05Shells 4 := by
  apply shell_from_blocks 0 12103 4 fast05Blocks4 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast05Shell4Block0
  · exact fast05Shell4Block1
  · exact fast05Shell4Block2
  · exact fast05Shell4Block3
  · exact fast05Shell4Block4
  · exact fast05Shell4Block5
  · exact fast05Shell4Block6
  · exact fast05Shell4Block7
  · exact fast05Shell4Block8
  · exact fast05Shell4Block9
  · exact fast05Shell4Block10
  · exact fast05Shell4Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast05Blocks5 : Fin 12 → Ball := ![⟨10805207396788156445902464827000381989458265378232240513877,8982032654010615934832447806147833603564543345817149858796,72⟩,⟨6919603433306858391314957051788848715184092223437918409,-8484771710095844596828722189921278976725683039667345409,73⟩,⟨-5331312048018857266910846276568154030774784942434940,4141415261369325031620104898676405862863618930801445,171⟩,⟨1055764531091599935991947749832708187480720296,1589582087548252892789173679825748491579387460,188⟩,⟨-135198256462137616979859748452021499941,-424191607246063606223029761670677457344,1254⟩,⟨-18320978209313869053437281,3278574592377862846887757,1659⟩,⟨644910121385,85061159682,185433⟩,⟨0,0,59131⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell5Block0 : fourCells 0 12103 5 0 = fast05Blocks5 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell5Block1 : fourCells 0 12103 5 1 = fast05Blocks5 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell5Block2 : fourCells 0 12103 5 2 = fast05Blocks5 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell5Block3 : fourCells 0 12103 5 3 = fast05Blocks5 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell5Block4 : fourCells 0 12103 5 4 = fast05Blocks5 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell5Block5 : fourCells 0 12103 5 5 = fast05Blocks5 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell5Block6 : fourCells 0 12103 5 6 = fast05Blocks5 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell5Block7 : fourCells 0 12103 5 7 = fast05Blocks5 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell5Block8 : fourCells 0 12103 5 8 = fast05Blocks5 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell5Block9 : fourCells 0 12103 5 9 = fast05Blocks5 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell5Block10 : fourCells 0 12103 5 10 = fast05Blocks5 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell5Block11 : fourCells 0 12103 5 11 = fast05Blocks5 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell5 : weightedShellBall 0 12103 5 = fast05Shells 5 := by
  apply shell_from_blocks 0 12103 5 fast05Blocks5 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast05Shell5Block0
  · exact fast05Shell5Block1
  · exact fast05Shell5Block2
  · exact fast05Shell5Block3
  · exact fast05Shell5Block4
  · exact fast05Shell5Block5
  · exact fast05Shell5Block6
  · exact fast05Shell5Block7
  · exact fast05Shell5Block8
  · exact fast05Shell5Block9
  · exact fast05Shell5Block10
  · exact fast05Shell5Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell6 : weightedShellBall 0 12103 6 = fast05Shells 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell7 : weightedShellBall 0 12103 7 = fast05Shells 7 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast05Blocks8 : Fin 12 → Ball := ![⟨699116264314969981959871442901301620873672550156567388,347507492715690331301836585439833050640532838120090552,76⟩,⟨2530625696037993870020874659269443660184946603642,-4518679074946903493128146991697546568810836136425,77⟩,⟨-19644717689103340958782673065969526269375832,20095553170206715959770639077176574231082371,238⟩,⟨397090952669210541968354624024179,490638756822500179296609335437649,274⟩,⟨-4386109732408262202468,-10980703162284354788024,8061⟩,⟨0,0,10723⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell8Block0 : fourCells 0 12103 8 0 = fast05Blocks8 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell8Block1 : fourCells 0 12103 8 1 = fast05Blocks8 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell8Block2 : fourCells 0 12103 8 2 = fast05Blocks8 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell8Block3 : fourCells 0 12103 8 3 = fast05Blocks8 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell8Block4 : fourCells 0 12103 8 4 = fast05Blocks8 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell8Block5 : fourCells 0 12103 8 5 = fast05Blocks8 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell8Block6 : fourCells 0 12103 8 6 = fast05Blocks8 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell8Block7 : fourCells 0 12103 8 7 = fast05Blocks8 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell8Block8 : fourCells 0 12103 8 8 = fast05Blocks8 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell8Block9 : fourCells 0 12103 8 9 = fast05Blocks8 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell8Block10 : fourCells 0 12103 8 10 = fast05Blocks8 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell8Block11 : fourCells 0 12103 8 11 = fast05Blocks8 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell8 : weightedShellBall 0 12103 8 = fast05Shells 8 := by
  apply shell_from_blocks 0 12103 8 fast05Blocks8 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast05Shell8Block0
  · exact fast05Shell8Block1
  · exact fast05Shell8Block2
  · exact fast05Shell8Block3
  · exact fast05Shell8Block4
  · exact fast05Shell8Block5
  · exact fast05Shell8Block6
  · exact fast05Shell8Block7
  · exact fast05Shell8Block8
  · exact fast05Shell8Block9
  · exact fast05Shell8Block10
  · exact fast05Shell8Block11

private def fast05Blocks9 : Fin 12 → Ball := ![⟨27827631210401954013052328491322564836909676117191445,12226177277891921515799153880511189211308072607979166,76⟩,⟨19077331772023802936129157927773036697701998282,-36940592886187651598999902168175933786251518451,80⟩,⟨-31805783655673054952030454033854323961334,34276040983473495677339637184359481849564,280⟩,⟨29113654067162643899645320344,34700048551118476279652345443,328⟩,⟨-14046626396497100,-33848610370792852,16203⟩,⟨0,0,15525⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell9Block0 : fourCells 0 12103 9 0 = fast05Blocks9 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell9Block1 : fourCells 0 12103 9 1 = fast05Blocks9 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell9Block2 : fourCells 0 12103 9 2 = fast05Blocks9 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell9Block3 : fourCells 0 12103 9 3 = fast05Blocks9 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell9Block4 : fourCells 0 12103 9 4 = fast05Blocks9 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell9Block5 : fourCells 0 12103 9 5 = fast05Blocks9 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell9Block6 : fourCells 0 12103 9 6 = fast05Blocks9 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell9Block7 : fourCells 0 12103 9 7 = fast05Blocks9 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell9Block8 : fourCells 0 12103 9 8 = fast05Blocks9 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell9Block9 : fourCells 0 12103 9 9 = fast05Blocks9 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell9Block10 : fourCells 0 12103 9 10 = fast05Blocks9 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell9Block11 : fourCells 0 12103 9 11 = fast05Blocks9 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell9 : weightedShellBall 0 12103 9 = fast05Shells 9 := by
  apply shell_from_blocks 0 12103 9 fast05Blocks9 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast05Shell9Block0
  · exact fast05Shell9Block1
  · exact fast05Shell9Block2
  · exact fast05Shell9Block3
  · exact fast05Shell9Block4
  · exact fast05Shell9Block5
  · exact fast05Shell9Block6
  · exact fast05Shell9Block7
  · exact fast05Shell9Block8
  · exact fast05Shell9Block9
  · exact fast05Shell9Block10
  · exact fast05Shell9Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast05Blocks10 : Fin 12 → Ball := ![⟨1110386298475278009247317335878223870691568041101380,437305710484726404484556837301532141612959501112663,76⟩,⟨146528150407105916233861741076346671076149541,-303847926323249782267618523573446088201991300,79⟩,⟨-52313470729859498985148013434628057383,58801231166606135723091994451639442276,339⟩,⟨2150269104230445414019887,2490295306563079236257408,404⟩,⟨-45207649304,-105733310788,33173⟩,⟨0,0,9011⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell10Block0 : fourCells 0 12103 10 0 = fast05Blocks10 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell10Block1 : fourCells 0 12103 10 1 = fast05Blocks10 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell10Block2 : fourCells 0 12103 10 2 = fast05Blocks10 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell10Block3 : fourCells 0 12103 10 3 = fast05Blocks10 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell10Block4 : fourCells 0 12103 10 4 = fast05Blocks10 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell10Block5 : fourCells 0 12103 10 5 = fast05Blocks10 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell10Block6 : fourCells 0 12103 10 6 = fast05Blocks10 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell10Block7 : fourCells 0 12103 10 7 = fast05Blocks10 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell10Block8 : fourCells 0 12103 10 8 = fast05Blocks10 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell10Block9 : fourCells 0 12103 10 9 = fast05Blocks10 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell10Block10 : fourCells 0 12103 10 10 = fast05Blocks10 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell10Block11 : fourCells 0 12103 10 11 = fast05Blocks10 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell10 : weightedShellBall 0 12103 10 = fast05Shells 10 := by
  apply shell_from_blocks 0 12103 10 fast05Blocks10 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast05Shell10Block0
  · exact fast05Shell10Block1
  · exact fast05Shell10Block2
  · exact fast05Shell10Block3
  · exact fast05Shell10Block4
  · exact fast05Shell10Block5
  · exact fast05Shell10Block6
  · exact fast05Shell10Block7
  · exact fast05Shell10Block8
  · exact fast05Shell10Block9
  · exact fast05Shell10Block10
  · exact fast05Shell10Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell11 : weightedShellBall 0 12103 11 = fast05Shells 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell12 : weightedShellBall 0 12103 12 = fast05Shells 12 := by decide +kernel

private def fast05Blocks13 : Fin 12 → Ball := ![⟨72063332523352791173236886289099123400842575762,21677637008291868306090371273926587661135076371,84⟩,⟨72192351566894913967658663720441618938,-174781611201719068578952024878519946703,87⟩,⟨-249332634240714553041197869815,306313653409335274486455525066,711⟩,⟨898302336552,980262764847,866⟩,⟨0,0,131566⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell13Block0 : fourCells 0 12103 13 0 = fast05Blocks13 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell13Block1 : fourCells 0 12103 13 1 = fast05Blocks13 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell13Block2 : fourCells 0 12103 13 2 = fast05Blocks13 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell13Block3 : fourCells 0 12103 13 3 = fast05Blocks13 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell13Block4 : fourCells 0 12103 13 4 = fast05Blocks13 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell13Block5 : fourCells 0 12103 13 5 = fast05Blocks13 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell13Block6 : fourCells 0 12103 13 6 = fast05Blocks13 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell13Block7 : fourCells 0 12103 13 7 = fast05Blocks13 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell13Block8 : fourCells 0 12103 13 8 = fast05Blocks13 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell13Block9 : fourCells 0 12103 13 9 = fast05Blocks13 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell13Block10 : fourCells 0 12103 13 10 = fast05Blocks13 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell13Block11 : fourCells 0 12103 13 11 = fast05Blocks13 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell13 : weightedShellBall 0 12103 13 = fast05Shells 13 := by
  apply shell_from_blocks 0 12103 13 fast05Blocks13 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast05Shell13Block0
  · exact fast05Shell13Block1
  · exact fast05Shell13Block2
  · exact fast05Shell13Block3
  · exact fast05Shell13Block4
  · exact fast05Shell13Block5
  · exact fast05Shell13Block6
  · exact fast05Shell13Block7
  · exact fast05Shell13Block8
  · exact fast05Shell13Block9
  · exact fast05Shell13Block10
  · exact fast05Shell13Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell14 : weightedShellBall 0 12103 14 = fast05Shells 14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell15 : weightedShellBall 0 12103 15 = fast05Shells 15 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast05Blocks16 : Fin 12 → Ball := ![⟨4826789710317804478357211254676389439482860,1175444400761635672953666090636558653006051,94⟩,⟨38806395195412805436001859140557,-104615016329227895475352583277645,99⟩,⟨-1274287906054352073341,1656916292039256315198,1779⟩,⟨0,0,2180⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell16Block0 : fourCells 0 12103 16 0 = fast05Blocks16 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell16Block1 : fourCells 0 12103 16 1 = fast05Blocks16 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell16Block2 : fourCells 0 12103 16 2 = fast05Blocks16 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell16Block3 : fourCells 0 12103 16 3 = fast05Blocks16 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell16Block4 : fourCells 0 12103 16 4 = fast05Blocks16 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell16Block5 : fourCells 0 12103 16 5 = fast05Blocks16 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell16Block6 : fourCells 0 12103 16 6 = fast05Blocks16 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell16Block7 : fourCells 0 12103 16 7 = fast05Blocks16 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell16Block8 : fourCells 0 12103 16 8 = fast05Blocks16 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell16Block9 : fourCells 0 12103 16 9 = fast05Blocks16 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell16Block10 : fourCells 0 12103 16 10 = fast05Blocks16 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell16Block11 : fourCells 0 12103 16 11 = fast05Blocks16 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell16 : weightedShellBall 0 12103 16 = fast05Shells 16 := by
  apply shell_from_blocks 0 12103 16 fast05Blocks16 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast05Shell16Block0
  · exact fast05Shell16Block1
  · exact fast05Shell16Block2
  · exact fast05Shell16Block3
  · exact fast05Shell16Block4
  · exact fast05Shell16Block5
  · exact fast05Shell16Block6
  · exact fast05Shell16Block7
  · exact fast05Shell16Block8
  · exact fast05Shell16Block9
  · exact fast05Shell16Block10
  · exact fast05Shell16Block11

private def fast05Blocks17 : Fin 12 → Ball := ![⟨197216162555822840276971048857360661879580,45163979168308843931987743190451965916150,99⟩,⟨319899655565409106370755452716,-887754852010568040301321340679,103⟩,⟨-2218922488434379288,2927716832386428569,2483⟩,⟨0,0,3042⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell17Block0 : fourCells 0 12103 17 0 = fast05Blocks17 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell17Block1 : fourCells 0 12103 17 1 = fast05Blocks17 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell17Block2 : fourCells 0 12103 17 2 = fast05Blocks17 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell17Block3 : fourCells 0 12103 17 3 = fast05Blocks17 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell17Block4 : fourCells 0 12103 17 4 = fast05Blocks17 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell17Block5 : fourCells 0 12103 17 5 = fast05Blocks17 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell17Block6 : fourCells 0 12103 17 6 = fast05Blocks17 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell17Block7 : fourCells 0 12103 17 7 = fast05Blocks17 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell17Block8 : fourCells 0 12103 17 8 = fast05Blocks17 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell17Block9 : fourCells 0 12103 17 9 = fast05Blocks17 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell17Block10 : fourCells 0 12103 17 10 = fast05Blocks17 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell17Block11 : fourCells 0 12103 17 11 = fast05Blocks17 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell17 : weightedShellBall 0 12103 17 = fast05Shells 17 := by
  apply shell_from_blocks 0 12103 17 fast05Blocks17 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast05Shell17Block0
  · exact fast05Shell17Block1
  · exact fast05Shell17Block2
  · exact fast05Shell17Block3
  · exact fast05Shell17Block4
  · exact fast05Shell17Block5
  · exact fast05Shell17Block6
  · exact fast05Shell17Block7
  · exact fast05Shell17Block8
  · exact fast05Shell17Block9
  · exact fast05Shell17Block10
  · exact fast05Shell17Block11

private def fast05Blocks18 : Fin 12 → Ball := ![⟨8079448476643066711357218677843128349400,1746203502216262294829567483377727164072,104⟩,⟨2651719465092884577503228736,-7555392334912851037859046204,111⟩,⟨-3880621041805156,5187548516981809,3491⟩,⟨0,0,3025⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell18Block0 : fourCells 0 12103 18 0 = fast05Blocks18 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell18Block1 : fourCells 0 12103 18 1 = fast05Blocks18 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell18Block2 : fourCells 0 12103 18 2 = fast05Blocks18 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell18Block3 : fourCells 0 12103 18 3 = fast05Blocks18 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell18Block4 : fourCells 0 12103 18 4 = fast05Blocks18 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell18Block5 : fourCells 0 12103 18 5 = fast05Blocks18 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell18Block6 : fourCells 0 12103 18 6 = fast05Blocks18 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell18Block7 : fourCells 0 12103 18 7 = fast05Blocks18 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell18Block8 : fourCells 0 12103 18 8 = fast05Blocks18 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell18Block9 : fourCells 0 12103 18 9 = fast05Blocks18 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell18Block10 : fourCells 0 12103 18 10 = fast05Blocks18 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell18Block11 : fourCells 0 12103 18 11 = fast05Blocks18 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell18 : weightedShellBall 0 12103 18 = fast05Shells 18 := by
  apply shell_from_blocks 0 12103 18 fast05Blocks18 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast05Shell18Block0
  · exact fast05Shell18Block1
  · exact fast05Shell18Block2
  · exact fast05Shell18Block3
  · exact fast05Shell18Block4
  · exact fast05Shell18Block5
  · exact fast05Shell18Block6
  · exact fast05Shell18Block7
  · exact fast05Shell18Block8
  · exact fast05Shell18Block9
  · exact fast05Shell18Block10
  · exact fast05Shell18Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell19 : weightedShellBall 0 12103 19 = fast05Shells 19 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast05Blocks20 : Fin 12 → Ball := ![⟨13657607024154521980467190889147915083,2653515701344405279016790084485249272,119⟩,⟨184814741128650866850335,-551481535878233625837717,126⟩,⟨-12002033177,16406651625,7057⟩,⟨0,0,1957⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell20Block0 : fourCells 0 12103 20 0 = fast05Blocks20 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell20Block1 : fourCells 0 12103 20 1 = fast05Blocks20 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell20Block2 : fourCells 0 12103 20 2 = fast05Blocks20 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell20Block3 : fourCells 0 12103 20 3 = fast05Blocks20 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell20Block4 : fourCells 0 12103 20 4 = fast05Blocks20 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell20Block5 : fourCells 0 12103 20 5 = fast05Blocks20 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell20Block6 : fourCells 0 12103 20 6 = fast05Blocks20 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell20Block7 : fourCells 0 12103 20 7 = fast05Blocks20 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell20Block8 : fourCells 0 12103 20 8 = fast05Blocks20 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell20Block9 : fourCells 0 12103 20 9 = fast05Blocks20 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell20Block10 : fourCells 0 12103 20 10 = fast05Blocks20 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell20Block11 : fourCells 0 12103 20 11 = fast05Blocks20 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell20 : weightedShellBall 0 12103 20 = fast05Shells 20 := by
  apply shell_from_blocks 0 12103 20 fast05Blocks20 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast05Shell20Block0
  · exact fast05Shell20Block1
  · exact fast05Shell20Block2
  · exact fast05Shell20Block3
  · exact fast05Shell20Block4
  · exact fast05Shell20Block5
  · exact fast05Shell20Block6
  · exact fast05Shell20Block7
  · exact fast05Shell20Block8
  · exact fast05Shell20Block9
  · exact fast05Shell20Block10
  · exact fast05Shell20Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell21 : weightedShellBall 0 12103 21 = fast05Shells 21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell22 : weightedShellBall 0 12103 22 = fast05Shells 22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell23 : weightedShellBall 0 12103 23 = fast05Shells 23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell24 : weightedShellBall 0 12103 24 = fast05Shells 24 := by decide +kernel

private def fast05Blocks25 : Fin 12 → Ball := ![⟨1660233644109822679812528580946,257547608606258326697484868163,188⟩,⟨7984139313176,-26016271616509,201⟩,⟨0,0,33175⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell25Block0 : fourCells 0 12103 25 0 = fast05Blocks25 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell25Block1 : fourCells 0 12103 25 1 = fast05Blocks25 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell25Block2 : fourCells 0 12103 25 2 = fast05Blocks25 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell25Block3 : fourCells 0 12103 25 3 = fast05Blocks25 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell25Block4 : fourCells 0 12103 25 4 = fast05Blocks25 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell25Block5 : fourCells 0 12103 25 5 = fast05Blocks25 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell25Block6 : fourCells 0 12103 25 6 = fast05Blocks25 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell25Block7 : fourCells 0 12103 25 7 = fast05Blocks25 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell25Block8 : fourCells 0 12103 25 8 = fast05Blocks25 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell25Block9 : fourCells 0 12103 25 9 = fast05Blocks25 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell25Block10 : fourCells 0 12103 25 10 = fast05Blocks25 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell25Block11 : fourCells 0 12103 25 11 = fast05Blocks25 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell25 : weightedShellBall 0 12103 25 = fast05Shells 25 := by
  apply shell_from_blocks 0 12103 25 fast05Blocks25 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast05Shell25Block0
  · exact fast05Shell25Block1
  · exact fast05Shell25Block2
  · exact fast05Shell25Block3
  · exact fast05Shell25Block4
  · exact fast05Shell25Block5
  · exact fast05Shell25Block6
  · exact fast05Shell25Block7
  · exact fast05Shell25Block8
  · exact fast05Shell25Block9
  · exact fast05Shell25Block10
  · exact fast05Shell25Block11

private def fast05Blocks26 : Fin 12 → Ball := ![⟨69056481630901535072219531163,10297590426191645001381635013,211⟩,⟨68071491372,-224971031615,226⟩,⟨0,0,31418⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell26Block0 : fourCells 0 12103 26 0 = fast05Blocks26 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell26Block1 : fourCells 0 12103 26 1 = fast05Blocks26 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell26Block2 : fourCells 0 12103 26 2 = fast05Blocks26 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell26Block3 : fourCells 0 12103 26 3 = fast05Blocks26 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell26Block4 : fourCells 0 12103 26 4 = fast05Blocks26 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell26Block5 : fourCells 0 12103 26 5 = fast05Blocks26 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell26Block6 : fourCells 0 12103 26 6 = fast05Blocks26 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell26Block7 : fourCells 0 12103 26 7 = fast05Blocks26 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell26Block8 : fourCells 0 12103 26 8 = fast05Blocks26 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell26Block9 : fourCells 0 12103 26 9 = fast05Blocks26 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell26Block10 : fourCells 0 12103 26 10 = fast05Blocks26 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell26Block11 : fourCells 0 12103 26 11 = fast05Blocks26 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell26 : weightedShellBall 0 12103 26 = fast05Shells 26 := by
  apply shell_from_blocks 0 12103 26 fast05Blocks26 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast05Shell26Block0
  · exact fast05Shell26Block1
  · exact fast05Shell26Block2
  · exact fast05Shell26Block3
  · exact fast05Shell26Block4
  · exact fast05Shell26Block5
  · exact fast05Shell26Block6
  · exact fast05Shell26Block7
  · exact fast05Shell26Block8
  · exact fast05Shell26Block9
  · exact fast05Shell26Block10
  · exact fast05Shell26Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell27 : weightedShellBall 0 12103 27 = fast05Shells 27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell28 : weightedShellBall 0 12103 28 = fast05Shells 28 := by decide +kernel

private def fast05Blocks29 : Fin 12 → Ball := ![⟨5008034498878974584255233,669053725608551668556558,305⟩,⟨42730,-146619,329⟩,⟨0,0,46271⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell29Block0 : fourCells 0 12103 29 0 = fast05Blocks29 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell29Block1 : fourCells 0 12103 29 1 = fast05Blocks29 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell29Block2 : fourCells 0 12103 29 2 = fast05Blocks29 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell29Block3 : fourCells 0 12103 29 3 = fast05Blocks29 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell29Block4 : fourCells 0 12103 29 4 = fast05Blocks29 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell29Block5 : fourCells 0 12103 29 5 = fast05Blocks29 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell29Block6 : fourCells 0 12103 29 6 = fast05Blocks29 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell29Block7 : fourCells 0 12103 29 7 = fast05Blocks29 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell29Block8 : fourCells 0 12103 29 8 = fast05Blocks29 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell29Block9 : fourCells 0 12103 29 9 = fast05Blocks29 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell29Block10 : fourCells 0 12103 29 10 = fast05Blocks29 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell29Block11 : fourCells 0 12103 29 11 = fast05Blocks29 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell29 : weightedShellBall 0 12103 29 = fast05Shells 29 := by
  apply shell_from_blocks 0 12103 29 fast05Blocks29 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast05Shell29Block0
  · exact fast05Shell29Block1
  · exact fast05Shell29Block2
  · exact fast05Shell29Block3
  · exact fast05Shell29Block4
  · exact fast05Shell29Block5
  · exact fast05Shell29Block6
  · exact fast05Shell29Block7
  · exact fast05Shell29Block8
  · exact fast05Shell29Block9
  · exact fast05Shell29Block10
  · exact fast05Shell29Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell30 : weightedShellBall 0 12103 30 = fast05Shells 30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell31 : weightedShellBall 0 12103 31 = fast05Shells 31 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast05Blocks32 : Fin 12 → Ball := ![⟨366833258967598174879,44387776339697761865,464⟩,⟨0,0,504⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell32Block0 : fourCells 0 12103 32 0 = fast05Blocks32 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell32Block1 : fourCells 0 12103 32 1 = fast05Blocks32 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell32Block2 : fourCells 0 12103 32 2 = fast05Blocks32 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell32Block3 : fourCells 0 12103 32 3 = fast05Blocks32 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell32Block4 : fourCells 0 12103 32 4 = fast05Blocks32 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell32Block5 : fourCells 0 12103 32 5 = fast05Blocks32 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell32Block6 : fourCells 0 12103 32 6 = fast05Blocks32 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell32Block7 : fourCells 0 12103 32 7 = fast05Blocks32 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell32Block8 : fourCells 0 12103 32 8 = fast05Blocks32 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell32Block9 : fourCells 0 12103 32 9 = fast05Blocks32 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell32Block10 : fourCells 0 12103 32 10 = fast05Blocks32 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell32Block11 : fourCells 0 12103 32 11 = fast05Blocks32 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell32 : weightedShellBall 0 12103 32 = fast05Shells 32 := by
  apply shell_from_blocks 0 12103 32 fast05Blocks32 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast05Shell32Block0
  · exact fast05Shell32Block1
  · exact fast05Shell32Block2
  · exact fast05Shell32Block3
  · exact fast05Shell32Block4
  · exact fast05Shell32Block5
  · exact fast05Shell32Block6
  · exact fast05Shell32Block7
  · exact fast05Shell32Block8
  · exact fast05Shell32Block9
  · exact fast05Shell32Block10
  · exact fast05Shell32Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell33 : weightedShellBall 0 12103 33 = fast05Shells 33 := by decide +kernel

private def fast05Blocks34 : Fin 12 → Ball := ![⟨645234055285025219,73459024533399061,631⟩,⟨0,0,683⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell34Block0 : fourCells 0 12103 34 0 = fast05Blocks34 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell34Block1 : fourCells 0 12103 34 1 = fast05Blocks34 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell34Block2 : fourCells 0 12103 34 2 = fast05Blocks34 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell34Block3 : fourCells 0 12103 34 3 = fast05Blocks34 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell34Block4 : fourCells 0 12103 34 4 = fast05Blocks34 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell34Block5 : fourCells 0 12103 34 5 = fast05Blocks34 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell34Block6 : fourCells 0 12103 34 6 = fast05Blocks34 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell34Block7 : fourCells 0 12103 34 7 = fast05Blocks34 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell34Block8 : fourCells 0 12103 34 8 = fast05Blocks34 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell34Block9 : fourCells 0 12103 34 9 = fast05Blocks34 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell34Block10 : fourCells 0 12103 34 10 = fast05Blocks34 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell34Block11 : fourCells 0 12103 34 11 = fast05Blocks34 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell34 : weightedShellBall 0 12103 34 = fast05Shells 34 := by
  apply shell_from_blocks 0 12103 34 fast05Blocks34 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast05Shell34Block0
  · exact fast05Shell34Block1
  · exact fast05Shell34Block2
  · exact fast05Shell34Block3
  · exact fast05Shell34Block4
  · exact fast05Shell34Block5
  · exact fast05Shell34Block6
  · exact fast05Shell34Block7
  · exact fast05Shell34Block8
  · exact fast05Shell34Block9
  · exact fast05Shell34Block10
  · exact fast05Shell34Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell35 : weightedShellBall 0 12103 35 = fast05Shells 35 := by decide +kernel

private def fast05Blocks36 : Fin 12 → Ball := ![⟨1138673309048216,122400257160884,869⟩,⟨0,0,704⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell36Block0 : fourCells 0 12103 36 0 = fast05Blocks36 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell36Block1 : fourCells 0 12103 36 1 = fast05Blocks36 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell36Block2 : fourCells 0 12103 36 2 = fast05Blocks36 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell36Block3 : fourCells 0 12103 36 3 = fast05Blocks36 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell36Block4 : fourCells 0 12103 36 4 = fast05Blocks36 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell36Block5 : fourCells 0 12103 36 5 = fast05Blocks36 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell36Block6 : fourCells 0 12103 36 6 = fast05Blocks36 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell36Block7 : fourCells 0 12103 36 7 = fast05Blocks36 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell36Block8 : fourCells 0 12103 36 8 = fast05Blocks36 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell36Block9 : fourCells 0 12103 36 9 = fast05Blocks36 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell36Block10 : fourCells 0 12103 36 10 = fast05Blocks36 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell36Block11 : fourCells 0 12103 36 11 = fast05Blocks36 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell36 : weightedShellBall 0 12103 36 = fast05Shells 36 := by
  apply shell_from_blocks 0 12103 36 fast05Blocks36 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast05Shell36Block0
  · exact fast05Shell36Block1
  · exact fast05Shell36Block2
  · exact fast05Shell36Block3
  · exact fast05Shell36Block4
  · exact fast05Shell36Block5
  · exact fast05Shell36Block6
  · exact fast05Shell36Block7
  · exact fast05Shell36Block8
  · exact fast05Shell36Block9
  · exact fast05Shell36Block10
  · exact fast05Shell36Block11

private def fast05Blocks37 : Fin 12 → Ball := ![⟨47888471280475,5007947063399,1027⟩,⟨0,0,520⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell37Block0 : fourCells 0 12103 37 0 = fast05Blocks37 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell37Block1 : fourCells 0 12103 37 1 = fast05Blocks37 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell37Block2 : fourCells 0 12103 37 2 = fast05Blocks37 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell37Block3 : fourCells 0 12103 37 3 = fast05Blocks37 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell37Block4 : fourCells 0 12103 37 4 = fast05Blocks37 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell37Block5 : fourCells 0 12103 37 5 = fast05Blocks37 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell37Block6 : fourCells 0 12103 37 6 = fast05Blocks37 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell37Block7 : fourCells 0 12103 37 7 = fast05Blocks37 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell37Block8 : fourCells 0 12103 37 8 = fast05Blocks37 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell37Block9 : fourCells 0 12103 37 9 = fast05Blocks37 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell37Block10 : fourCells 0 12103 37 10 = fast05Blocks37 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell37Block11 : fourCells 0 12103 37 11 = fast05Blocks37 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell37 : weightedShellBall 0 12103 37 = fast05Shells 37 := by
  apply shell_from_blocks 0 12103 37 fast05Blocks37 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast05Shell37Block0
  · exact fast05Shell37Block1
  · exact fast05Shell37Block2
  · exact fast05Shell37Block3
  · exact fast05Shell37Block4
  · exact fast05Shell37Block5
  · exact fast05Shell37Block6
  · exact fast05Shell37Block7
  · exact fast05Shell37Block8
  · exact fast05Shell37Block9
  · exact fast05Shell37Block10
  · exact fast05Shell37Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell38 : weightedShellBall 0 12103 38 = fast05Shells 38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell39 : weightedShellBall 0 12103 39 = fast05Shells 39 := by decide +kernel

private def fast05Blocks40 : Fin 12 → Ball := ![⟨3576830103,345876443,1708⟩,⟨0,0,481⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell40Block0 : fourCells 0 12103 40 0 = fast05Blocks40 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell40Block1 : fourCells 0 12103 40 1 = fast05Blocks40 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell40Block2 : fourCells 0 12103 40 2 = fast05Blocks40 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell40Block3 : fourCells 0 12103 40 3 = fast05Blocks40 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell40Block4 : fourCells 0 12103 40 4 = fast05Blocks40 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell40Block5 : fourCells 0 12103 40 5 = fast05Blocks40 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell40Block6 : fourCells 0 12103 40 6 = fast05Blocks40 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell40Block7 : fourCells 0 12103 40 7 = fast05Blocks40 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell40Block8 : fourCells 0 12103 40 8 = fast05Blocks40 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell40Block9 : fourCells 0 12103 40 9 = fast05Blocks40 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell40Block10 : fourCells 0 12103 40 10 = fast05Blocks40 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell40Block11 : fourCells 0 12103 40 11 = fast05Blocks40 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell40 : weightedShellBall 0 12103 40 = fast05Shells 40 := by
  apply shell_from_blocks 0 12103 40 fast05Blocks40 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast05Shell40Block0
  · exact fast05Shell40Block1
  · exact fast05Shell40Block2
  · exact fast05Shell40Block3
  · exact fast05Shell40Block4
  · exact fast05Shell40Block5
  · exact fast05Shell40Block6
  · exact fast05Shell40Block7
  · exact fast05Shell40Block8
  · exact fast05Shell40Block9
  · exact fast05Shell40Block10
  · exact fast05Shell40Block11

private def fast05Blocks41 : Fin 12 → Ball := ![⟨150821943,14227179,2031⟩,⟨0,0,800⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell41Block0 : fourCells 0 12103 41 0 = fast05Blocks41 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell41Block1 : fourCells 0 12103 41 1 = fast05Blocks41 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell41Block2 : fourCells 0 12103 41 2 = fast05Blocks41 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell41Block3 : fourCells 0 12103 41 3 = fast05Blocks41 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell41Block4 : fourCells 0 12103 41 4 = fast05Blocks41 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell41Block5 : fourCells 0 12103 41 5 = fast05Blocks41 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell41Block6 : fourCells 0 12103 41 6 = fast05Blocks41 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell41Block7 : fourCells 0 12103 41 7 = fast05Blocks41 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell41Block8 : fourCells 0 12103 41 8 = fast05Blocks41 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell41Block9 : fourCells 0 12103 41 9 = fast05Blocks41 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell41Block10 : fourCells 0 12103 41 10 = fast05Blocks41 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell41Block11 : fourCells 0 12103 41 11 = fast05Blocks41 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell41 : weightedShellBall 0 12103 41 = fast05Shells 41 := by
  apply shell_from_blocks 0 12103 41 fast05Blocks41 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast05Shell41Block0
  · exact fast05Shell41Block1
  · exact fast05Shell41Block2
  · exact fast05Shell41Block3
  · exact fast05Shell41Block4
  · exact fast05Shell41Block5
  · exact fast05Shell41Block6
  · exact fast05Shell41Block7
  · exact fast05Shell41Block8
  · exact fast05Shell41Block9
  · exact fast05Shell41Block10
  · exact fast05Shell41Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell42 : weightedShellBall 0 12103 42 = fast05Shells 42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell43 : weightedShellBall 0 12103 43 = fast05Shells 43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell44 : weightedShellBall 0 12103 44 = fast05Shells 44 := by decide +kernel

private def fast05Blocks45 : Fin 12 → Ball := ![⟨413,24,4149⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell45Block0 : fourCells 0 12103 45 0 = fast05Blocks45 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell45Block1 : fourCells 0 12103 45 1 = fast05Blocks45 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell45Block2 : fourCells 0 12103 45 2 = fast05Blocks45 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell45Block3 : fourCells 0 12103 45 3 = fast05Blocks45 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell45Block4 : fourCells 0 12103 45 4 = fast05Blocks45 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell45Block5 : fourCells 0 12103 45 5 = fast05Blocks45 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell45Block6 : fourCells 0 12103 45 6 = fast05Blocks45 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell45Block7 : fourCells 0 12103 45 7 = fast05Blocks45 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell45Block8 : fourCells 0 12103 45 8 = fast05Blocks45 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell45Block9 : fourCells 0 12103 45 9 = fast05Blocks45 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell45Block10 : fourCells 0 12103 45 10 = fast05Blocks45 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell45Block11 : fourCells 0 12103 45 11 = fast05Blocks45 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell45 : weightedShellBall 0 12103 45 = fast05Shells 45 := by
  apply shell_from_blocks 0 12103 45 fast05Blocks45 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast05Shell45Block0
  · exact fast05Shell45Block1
  · exact fast05Shell45Block2
  · exact fast05Shell45Block3
  · exact fast05Shell45Block4
  · exact fast05Shell45Block5
  · exact fast05Shell45Block6
  · exact fast05Shell45Block7
  · exact fast05Shell45Block8
  · exact fast05Shell45Block9
  · exact fast05Shell45Block10
  · exact fast05Shell45Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell46 : weightedShellBall 0 12103 46 = fast05Shells 46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell47 : weightedShellBall 0 12103 47 = fast05Shells 47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell48 : weightedShellBall 0 12103 48 = fast05Shells 48 := by decide +kernel

private def fast05Blocks49 : Fin 12 → Ball := ![⟨0,0,6718⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell49Block0 : fourCells 0 12103 49 0 = fast05Blocks49 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell49Block1 : fourCells 0 12103 49 1 = fast05Blocks49 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell49Block2 : fourCells 0 12103 49 2 = fast05Blocks49 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell49Block3 : fourCells 0 12103 49 3 = fast05Blocks49 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell49Block4 : fourCells 0 12103 49 4 = fast05Blocks49 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell49Block5 : fourCells 0 12103 49 5 = fast05Blocks49 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell49Block6 : fourCells 0 12103 49 6 = fast05Blocks49 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell49Block7 : fourCells 0 12103 49 7 = fast05Blocks49 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell49Block8 : fourCells 0 12103 49 8 = fast05Blocks49 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell49Block9 : fourCells 0 12103 49 9 = fast05Blocks49 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell49Block10 : fourCells 0 12103 49 10 = fast05Blocks49 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell49Block11 : fourCells 0 12103 49 11 = fast05Blocks49 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell49 : weightedShellBall 0 12103 49 = fast05Shells 49 := by
  apply shell_from_blocks 0 12103 49 fast05Blocks49 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast05Shell49Block0
  · exact fast05Shell49Block1
  · exact fast05Shell49Block2
  · exact fast05Shell49Block3
  · exact fast05Shell49Block4
  · exact fast05Shell49Block5
  · exact fast05Shell49Block6
  · exact fast05Shell49Block7
  · exact fast05Shell49Block8
  · exact fast05Shell49Block9
  · exact fast05Shell49Block10
  · exact fast05Shell49Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast05Blocks50 : Fin 12 → Ball := ![⟨0,0,7822⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell50Block0 : fourCells 0 12103 50 0 = fast05Blocks50 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell50Block1 : fourCells 0 12103 50 1 = fast05Blocks50 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell50Block2 : fourCells 0 12103 50 2 = fast05Blocks50 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell50Block3 : fourCells 0 12103 50 3 = fast05Blocks50 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell50Block4 : fourCells 0 12103 50 4 = fast05Blocks50 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell50Block5 : fourCells 0 12103 50 5 = fast05Blocks50 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell50Block6 : fourCells 0 12103 50 6 = fast05Blocks50 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell50Block7 : fourCells 0 12103 50 7 = fast05Blocks50 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell50Block8 : fourCells 0 12103 50 8 = fast05Blocks50 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell50Block9 : fourCells 0 12103 50 9 = fast05Blocks50 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell50Block10 : fourCells 0 12103 50 10 = fast05Blocks50 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell50Block11 : fourCells 0 12103 50 11 = fast05Blocks50 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell50 : weightedShellBall 0 12103 50 = fast05Shells 50 := by
  apply shell_from_blocks 0 12103 50 fast05Blocks50 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast05Shell50Block0
  · exact fast05Shell50Block1
  · exact fast05Shell50Block2
  · exact fast05Shell50Block3
  · exact fast05Shell50Block4
  · exact fast05Shell50Block5
  · exact fast05Shell50Block6
  · exact fast05Shell50Block7
  · exact fast05Shell50Block8
  · exact fast05Shell50Block9
  · exact fast05Shell50Block10
  · exact fast05Shell50Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell51 : weightedShellBall 0 12103 51 = fast05Shells 51 := by decide +kernel

private def fast05Blocks52 : Fin 12 → Ball := ![⟨0,0,7773⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell52Block0 : fourCells 0 12103 52 0 = fast05Blocks52 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell52Block1 : fourCells 0 12103 52 1 = fast05Blocks52 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell52Block2 : fourCells 0 12103 52 2 = fast05Blocks52 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell52Block3 : fourCells 0 12103 52 3 = fast05Blocks52 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell52Block4 : fourCells 0 12103 52 4 = fast05Blocks52 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell52Block5 : fourCells 0 12103 52 5 = fast05Blocks52 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell52Block6 : fourCells 0 12103 52 6 = fast05Blocks52 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell52Block7 : fourCells 0 12103 52 7 = fast05Blocks52 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell52Block8 : fourCells 0 12103 52 8 = fast05Blocks52 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell52Block9 : fourCells 0 12103 52 9 = fast05Blocks52 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell52Block10 : fourCells 0 12103 52 10 = fast05Blocks52 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell52Block11 : fourCells 0 12103 52 11 = fast05Blocks52 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell52 : weightedShellBall 0 12103 52 = fast05Shells 52 := by
  apply shell_from_blocks 0 12103 52 fast05Blocks52 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast05Shell52Block0
  · exact fast05Shell52Block1
  · exact fast05Shell52Block2
  · exact fast05Shell52Block3
  · exact fast05Shell52Block4
  · exact fast05Shell52Block5
  · exact fast05Shell52Block6
  · exact fast05Shell52Block7
  · exact fast05Shell52Block8
  · exact fast05Shell52Block9
  · exact fast05Shell52Block10
  · exact fast05Shell52Block11

private def fast05Blocks53 : Fin 12 → Ball := ![⟨0,0,9376⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell53Block0 : fourCells 0 12103 53 0 = fast05Blocks53 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell53Block1 : fourCells 0 12103 53 1 = fast05Blocks53 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell53Block2 : fourCells 0 12103 53 2 = fast05Blocks53 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell53Block3 : fourCells 0 12103 53 3 = fast05Blocks53 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell53Block4 : fourCells 0 12103 53 4 = fast05Blocks53 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell53Block5 : fourCells 0 12103 53 5 = fast05Blocks53 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell53Block6 : fourCells 0 12103 53 6 = fast05Blocks53 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell53Block7 : fourCells 0 12103 53 7 = fast05Blocks53 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell53Block8 : fourCells 0 12103 53 8 = fast05Blocks53 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell53Block9 : fourCells 0 12103 53 9 = fast05Blocks53 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell53Block10 : fourCells 0 12103 53 10 = fast05Blocks53 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell53Block11 : fourCells 0 12103 53 11 = fast05Blocks53 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell53 : weightedShellBall 0 12103 53 = fast05Shells 53 := by
  apply shell_from_blocks 0 12103 53 fast05Blocks53 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast05Shell53Block0
  · exact fast05Shell53Block1
  · exact fast05Shell53Block2
  · exact fast05Shell53Block3
  · exact fast05Shell53Block4
  · exact fast05Shell53Block5
  · exact fast05Shell53Block6
  · exact fast05Shell53Block7
  · exact fast05Shell53Block8
  · exact fast05Shell53Block9
  · exact fast05Shell53Block10
  · exact fast05Shell53Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell54 : weightedShellBall 0 12103 54 = fast05Shells 54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell55 : weightedShellBall 0 12103 55 = fast05Shells 55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell56 : weightedShellBall 0 12103 56 = fast05Shells 56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell57 : weightedShellBall 0 12103 57 = fast05Shells 57 := by decide +kernel

private def fast05Blocks58 : Fin 12 → Ball := ![⟨0,0,12089⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell58Block0 : fourCells 0 12103 58 0 = fast05Blocks58 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell58Block1 : fourCells 0 12103 58 1 = fast05Blocks58 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell58Block2 : fourCells 0 12103 58 2 = fast05Blocks58 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell58Block3 : fourCells 0 12103 58 3 = fast05Blocks58 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell58Block4 : fourCells 0 12103 58 4 = fast05Blocks58 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell58Block5 : fourCells 0 12103 58 5 = fast05Blocks58 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell58Block6 : fourCells 0 12103 58 6 = fast05Blocks58 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell58Block7 : fourCells 0 12103 58 7 = fast05Blocks58 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell58Block8 : fourCells 0 12103 58 8 = fast05Blocks58 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell58Block9 : fourCells 0 12103 58 9 = fast05Blocks58 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell58Block10 : fourCells 0 12103 58 10 = fast05Blocks58 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell58Block11 : fourCells 0 12103 58 11 = fast05Blocks58 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell58 : weightedShellBall 0 12103 58 = fast05Shells 58 := by
  apply shell_from_blocks 0 12103 58 fast05Blocks58 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast05Shell58Block0
  · exact fast05Shell58Block1
  · exact fast05Shell58Block2
  · exact fast05Shell58Block3
  · exact fast05Shell58Block4
  · exact fast05Shell58Block5
  · exact fast05Shell58Block6
  · exact fast05Shell58Block7
  · exact fast05Shell58Block8
  · exact fast05Shell58Block9
  · exact fast05Shell58Block10
  · exact fast05Shell58Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell59 : weightedShellBall 0 12103 59 = fast05Shells 59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shell60 : weightedShellBall 0 12103 60 = fast05Shells 60 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast05Shells_correct : ∀ n : Fin 61, weightedShellBall 0 12103 n.val = fast05Shells n := by
  intro n
  fin_cases n
  · exact fast05Shell0
  · exact fast05Shell1
  · exact fast05Shell2
  · exact fast05Shell3
  · exact fast05Shell4
  · exact fast05Shell5
  · exact fast05Shell6
  · exact fast05Shell7
  · exact fast05Shell8
  · exact fast05Shell9
  · exact fast05Shell10
  · exact fast05Shell11
  · exact fast05Shell12
  · exact fast05Shell13
  · exact fast05Shell14
  · exact fast05Shell15
  · exact fast05Shell16
  · exact fast05Shell17
  · exact fast05Shell18
  · exact fast05Shell19
  · exact fast05Shell20
  · exact fast05Shell21
  · exact fast05Shell22
  · exact fast05Shell23
  · exact fast05Shell24
  · exact fast05Shell25
  · exact fast05Shell26
  · exact fast05Shell27
  · exact fast05Shell28
  · exact fast05Shell29
  · exact fast05Shell30
  · exact fast05Shell31
  · exact fast05Shell32
  · exact fast05Shell33
  · exact fast05Shell34
  · exact fast05Shell35
  · exact fast05Shell36
  · exact fast05Shell37
  · exact fast05Shell38
  · exact fast05Shell39
  · exact fast05Shell40
  · exact fast05Shell41
  · exact fast05Shell42
  · exact fast05Shell43
  · exact fast05Shell44
  · exact fast05Shell45
  · exact fast05Shell46
  · exact fast05Shell47
  · exact fast05Shell48
  · exact fast05Shell49
  · exact fast05Shell50
  · exact fast05Shell51
  · exact fast05Shell52
  · exact fast05Shell53
  · exact fast05Shell54
  · exact fast05Shell55
  · exact fast05Shell56
  · exact fast05Shell57
  · exact fast05Shell58
  · exact fast05Shell59
  · exact fast05Shell60

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private def endpointCert05 : endpointGuard 0 2 true := by
  have h := endpointSum_eq_table 0 12103 fast05Shells fast05Shells_correct
  unfold endpointGuard
  rw [show endpointMilli 0 2 true = 12103 by decide, h]
  decide +kernel

end A263979EndpointRuntime
namespace A263979EndpointRuntime

def fast06Shells : Fin 61 → Ball := ![⟨0,0,0⟩,⟨823620699184200515165252977709360161341291794796152723148679828,19406548967884374223027766171126243952069014821997019725833743600,13735764⟩,⟨-835344596326909257374831847713986006943605014674250883649424528,-3189447429203783502893044784878204284528107244837159217852377168,10599120⟩,⟨0,0,0⟩,⟨12209923937351628893570916947341993998506527692999502986789632,16986313156068307453966746868416497403005085503219040908079744,7657344⟩,⟨-485883873111793563169610235790213957172331904730241999519520,-515491784782852042295319002973728108980602011220840567144312,16158856⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-160616792946223298010569640070602381738307177257806602752,-100901923074791163050707757725628165216868756731591863552,5340416⟩,⟨8250368670332481403950361044179115450121416413863150068,4573710373522494774719262272816271462526234312300730124,11321532⟩,⟨230996113518154498818091719775328390138257832656932832,114654536027747407225785728519460307560105035270612096,10333792⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-65510721896716268199770040456430594933764311870488,-24788386511611904583062828169574102102654511577064,143630144⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨4790124056311506024613657266516908714652640256,1466084701543942571663436669943608700372067328,4684800⟩,⟨247013726607768741009597656924099954756754440,71082696865408303026598780446726711135852168,8132432⟩,⟨-10211732255250120678088898640207230784047952,-2772967644791482703817373040479821811221312,9967536⟩,⟨0,0,0⟩,⟨-11989028425684576869246537907712390935040,-2925990196523571555392452162691172222464,9347968⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-2811311776282469124119027912582100,-547665696712136940499093980383364,68351712⟩,⟨259746193920556760986699908299872,48638898217234988367603882232480,146984992⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1626365823545925997816172704,272823420690024245946921832,19415632⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-1490271920898730478215168,-226416137014173015924736,4513792⟩,⟨0,0,0⟩,⟨-3300128440312340666176,-471731473539749052448,7738304⟩,⟨0,0,0⟩,⟨5864606819620596864,791497308028162752,9279360⟩,⟨411595071904926872,54040897232371752,15575048⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨12751815734784,1548136507904,9128448⟩,⟨-1823590852160,-215970241256,40624136⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-1723680,-235872,22738968⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,80001320⟩,⟨0,0,64652016⟩,⟨0,0,0⟩,⟨0,0,139190016⟩,⟨0,0,109476056⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,18790464⟩,⟨0,0,0⟩,⟨0,0,0⟩]

end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell0 : weightedShellBall 0 15194 0 = fast06Shells 0 := by decide +kernel

private def fast06Blocks1 : Fin 12 → Ball := ![⟨-539231761829703571980182564142452141631177388236864385240389347,2180118190801282488059533544197850144411911843344556817246755783,1403⟩,⟨-131184396512688258195665748101970135060188446872764646946911467,3440191841354205878112273915363878284882981811147961030472907834,729⟩,⟨810789668158473391883735004774022276914027097840500734768823459,-656392271824838185589528872451766023195721693286046531848006236,455⟩,⟨75989271424200552435465852523876335210087405702507300514436406,-112073789659225626179335321221680589313275987476945923007276116,176⟩,⟨-10416951407400031787768520018832965337327982165233040436469256,-221097030500463695837780584620888930566000140408111227014088,352⟩,⟨-40754082341547762278702646210600217442335173941650570255105,14277889784915413216702863466426145132469726341164941749038,429⟩,⟨99044685702546605265018590095045825949547642046134671425,90439990233055317228043283713395984161502527625728386356,1602⟩,⟨823891590173419567878228117264687172480250108248002,394321590388251548078299885017920937932855974418351,2071⟩,⟨61229237475762367025590673195858209231104500,-5009086124865902491675233894872823834438301106,21270⟩,⟨-23323419729574789891278603859132392,-111025887590176916515893062451138700,26286⟩,⟨-1761922419868032916956268,1199991132052900065954784,1410136⟩,⟨0,0,1969032⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell1Block0 : fourCells 0 15194 1 0 = fast06Blocks1 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell1Block1 : fourCells 0 15194 1 1 = fast06Blocks1 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell1Block2 : fourCells 0 15194 1 2 = fast06Blocks1 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell1Block3 : fourCells 0 15194 1 3 = fast06Blocks1 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell1Block4 : fourCells 0 15194 1 4 = fast06Blocks1 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell1Block5 : fourCells 0 15194 1 5 = fast06Blocks1 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell1Block6 : fourCells 0 15194 1 6 = fast06Blocks1 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell1Block7 : fourCells 0 15194 1 7 = fast06Blocks1 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell1Block8 : fourCells 0 15194 1 8 = fast06Blocks1 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell1Block9 : fourCells 0 15194 1 9 = fast06Blocks1 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell1Block10 : fourCells 0 15194 1 10 = fast06Blocks1 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell1Block11 : fourCells 0 15194 1 11 = fast06Blocks1 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell1 : weightedShellBall 0 15194 1 = fast06Shells 1 := by
  apply shell_from_blocks 0 15194 1 fast06Blocks1 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast06Shell1Block0
  · exact fast06Shell1Block1
  · exact fast06Shell1Block2
  · exact fast06Shell1Block3
  · exact fast06Shell1Block4
  · exact fast06Shell1Block5
  · exact fast06Shell1Block6
  · exact fast06Shell1Block7
  · exact fast06Shell1Block8
  · exact fast06Shell1Block9
  · exact fast06Shell1Block10
  · exact fast06Shell1Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast06Blocks2 : Fin 12 → Ball := ![⟨39641440973196416415727445764179367451130590524049302610251369,180099321343295041362607229964156644111934641134097115613617114,105⟩,⟨11707756569313216600553560900215582673482952485645915326630726,20878078856631896336992512254443762111853744437214735085142600,75⟩,⟨858895618520412350620002523921184183636616563306140228665830,-1629372067014963317950881132321692523989266350436256365225123,149⟩,⟨966241630701988553153106778401302528245519219096257592525,-7572312707668548342329088362716615567916579810035854897922,156⟩,⟨-22132101412876608907773226759448049958605934080270729929,8504933099523821129511281293216671379068273377039744027,407⟩,⟨-127506679982922140211385401168024830161521401887884,99063167807883417020390077049971740817018094842818,525⟩,⟨787064658081070387186925967819093916599058037,405879754123575657972592723741180604136414475,3963⟩,⟨19397347485539274228266374460118437,5094429432834890154480327816929254,5159⟩,⟨-50350286344463581610078,-373464543494434450793670,301388⟩,⟨0,0,350518⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell2Block0 : fourCells 0 15194 2 0 = fast06Blocks2 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell2Block1 : fourCells 0 15194 2 1 = fast06Blocks2 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell2Block2 : fourCells 0 15194 2 2 = fast06Blocks2 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell2Block3 : fourCells 0 15194 2 3 = fast06Blocks2 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell2Block4 : fourCells 0 15194 2 4 = fast06Blocks2 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell2Block5 : fourCells 0 15194 2 5 = fast06Blocks2 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell2Block6 : fourCells 0 15194 2 6 = fast06Blocks2 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell2Block7 : fourCells 0 15194 2 7 = fast06Blocks2 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell2Block8 : fourCells 0 15194 2 8 = fast06Blocks2 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell2Block9 : fourCells 0 15194 2 9 = fast06Blocks2 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell2Block10 : fourCells 0 15194 2 10 = fast06Blocks2 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell2Block11 : fourCells 0 15194 2 11 = fast06Blocks2 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell2 : weightedShellBall 0 15194 2 = fast06Shells 2 := by
  apply shell_from_blocks 0 15194 2 fast06Blocks2 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast06Shell2Block0
  · exact fast06Shell2Block1
  · exact fast06Shell2Block2
  · exact fast06Shell2Block3
  · exact fast06Shell2Block4
  · exact fast06Shell2Block5
  · exact fast06Shell2Block6
  · exact fast06Shell2Block7
  · exact fast06Shell2Block8
  · exact fast06Shell2Block9
  · exact fast06Shell2Block10
  · exact fast06Shell2Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell3 : weightedShellBall 0 15194 3 = fast06Shells 3 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast06Blocks4 : Fin 12 → Ball := ![⟨189658942584846466826392653631262674857727362294275175214084,264663616230897717152327849555037038022845584731460306388868,72⟩,⟨1120712957273433592916477740973377541604135882662179556791,751698526430354849289622050930861328226095639338746500674,73⟩,⟨405984575447532074307886108411032181850191980910213530,-4171665767266973323993108043586467213546033640996088952,163⟩,⟨-5576020068249798246513941869584247389882676506659,-27993593386898034277422196714496615875330035528371,175⟩,⟨-126421088061369955109887064869784197722952259,92326834972934846863032793310095812593287912,775⟩,⟨-2339656755511224845988446774780952,2663658792698220089962742558896239,1089⟩,⟨63025109996726143424053,21579542467414340732376,52064⟩,⟨0,0,65235⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell4Block0 : fourCells 0 15194 4 0 = fast06Blocks4 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell4Block1 : fourCells 0 15194 4 1 = fast06Blocks4 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell4Block2 : fourCells 0 15194 4 2 = fast06Blocks4 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell4Block3 : fourCells 0 15194 4 3 = fast06Blocks4 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell4Block4 : fourCells 0 15194 4 4 = fast06Blocks4 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell4Block5 : fourCells 0 15194 4 5 = fast06Blocks4 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell4Block6 : fourCells 0 15194 4 6 = fast06Blocks4 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell4Block7 : fourCells 0 15194 4 7 = fast06Blocks4 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell4Block8 : fourCells 0 15194 4 8 = fast06Blocks4 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell4Block9 : fourCells 0 15194 4 9 = fast06Blocks4 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell4Block10 : fourCells 0 15194 4 10 = fast06Blocks4 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell4Block11 : fourCells 0 15194 4 11 = fast06Blocks4 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell4 : weightedShellBall 0 15194 4 = fast06Shells 4 := by
  apply shell_from_blocks 0 15194 4 fast06Blocks4 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast06Shell4Block0
  · exact fast06Shell4Block1
  · exact fast06Shell4Block2
  · exact fast06Shell4Block3
  · exact fast06Shell4Block4
  · exact fast06Shell4Block5
  · exact fast06Shell4Block6
  · exact fast06Shell4Block7
  · exact fast06Shell4Block8
  · exact fast06Shell4Block9
  · exact fast06Shell4Block10
  · exact fast06Shell4Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast06Blocks5 : Fin 12 → Ball := ![⟨8667292347505040656269622317984390883340740656956024219105,9200533922695350191847887791801518874012241178934668149970,72⟩,⟨9205407305152520786756606453111782295127023233857829057,4683032411990210987808908359181424525003001115202549217,73⟩,⟨-20670521211785427810919134990641574175188064478304,-6512554603839408616543828797519972397808724586894315,177⟩,⟨-501194044685652006684764486053165806324296562,-1807237004968123845163174901995822301515789260,190⟩,⟨-340368393829279151855234450369804709146,280013020615533664798849826455099729513,1256⟩,⟨-11666289936162119769212777,14391906192681844459151462,1818⟩,⟨619830640047,191683230990,219214⟩,⟨0,0,65751⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell5Block0 : fourCells 0 15194 5 0 = fast06Blocks5 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell5Block1 : fourCells 0 15194 5 1 = fast06Blocks5 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell5Block2 : fourCells 0 15194 5 2 = fast06Blocks5 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell5Block3 : fourCells 0 15194 5 3 = fast06Blocks5 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell5Block4 : fourCells 0 15194 5 4 = fast06Blocks5 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell5Block5 : fourCells 0 15194 5 5 = fast06Blocks5 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell5Block6 : fourCells 0 15194 5 6 = fast06Blocks5 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell5Block7 : fourCells 0 15194 5 7 = fast06Blocks5 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell5Block8 : fourCells 0 15194 5 8 = fast06Blocks5 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell5Block9 : fourCells 0 15194 5 9 = fast06Blocks5 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell5Block10 : fourCells 0 15194 5 10 = fast06Blocks5 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell5Block11 : fourCells 0 15194 5 11 = fast06Blocks5 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell5 : weightedShellBall 0 15194 5 = fast06Shells 5 := by
  apply shell_from_blocks 0 15194 5 fast06Blocks5 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast06Shell5Block0
  · exact fast06Shell5Block1
  · exact fast06Shell5Block2
  · exact fast06Shell5Block3
  · exact fast06Shell5Block4
  · exact fast06Shell5Block5
  · exact fast06Shell5Block6
  · exact fast06Shell5Block7
  · exact fast06Shell5Block8
  · exact fast06Shell5Block9
  · exact fast06Shell5Block10
  · exact fast06Shell5Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell6 : weightedShellBall 0 15194 6 = fast06Shells 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell7 : weightedShellBall 0 15194 7 = fast06Shells 7 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast06Blocks8 : Fin 12 → Ball := ![⟨627404480782842646981371153052989145061430813404322315,394146804387497156158071837719518135747121449852891969,76⟩,⟨4866667939021741987207213870044034374986524536324,1332650694973622033146693066412794355372373942928,78⟩,⟨-4596910869334652630243788150715689025778770,-27289149112697234207921446471673600862299669,256⟩,⟨-236051110816450630689390525568810,-580571588936338738034990462189665,281⟩,⟨-8396649138309214204017,8257046625350080435154,8168⟩,⟨0,0,12002⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell8Block0 : fourCells 0 15194 8 0 = fast06Blocks8 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell8Block1 : fourCells 0 15194 8 1 = fast06Blocks8 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell8Block2 : fourCells 0 15194 8 2 = fast06Blocks8 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell8Block3 : fourCells 0 15194 8 3 = fast06Blocks8 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell8Block4 : fourCells 0 15194 8 4 = fast06Blocks8 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell8Block5 : fourCells 0 15194 8 5 = fast06Blocks8 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell8Block6 : fourCells 0 15194 8 6 = fast06Blocks8 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell8Block7 : fourCells 0 15194 8 7 = fast06Blocks8 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell8Block8 : fourCells 0 15194 8 8 = fast06Blocks8 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell8Block9 : fourCells 0 15194 8 9 = fast06Blocks8 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell8Block10 : fourCells 0 15194 8 10 = fast06Blocks8 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell8Block11 : fourCells 0 15194 8 11 = fast06Blocks8 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell8 : weightedShellBall 0 15194 8 = fast06Shells 8 := by
  apply shell_from_blocks 0 15194 8 fast06Blocks8 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast06Shell8Block0
  · exact fast06Shell8Block1
  · exact fast06Shell8Block2
  · exact fast06Shell8Block3
  · exact fast06Shell8Block4
  · exact fast06Shell8Block5
  · exact fast06Shell8Block6
  · exact fast06Shell8Block7
  · exact fast06Shell8Block8
  · exact fast06Shell8Block9
  · exact fast06Shell8Block10
  · exact fast06Shell8Block11

private def fast06Blocks9 : Fin 12 → Ball := ![⟨25464061164972363473259195017841391352165575095691026,14116380896972607145058792035515937131086880923141847,77⟩,⟨39669396266024943790247263832845880794837664383,9144808765549540801904064242116868434373850068,80⟩,⟨-9118992183334538131826731446405150703045,-45277710898125830228722034437247699717525,306⟩,⟨-17874568720125793948804645835,-41341400002108306538160136324,337⟩,⟨-25616459145095572,26042280168728385,16437⟩,⟨0,0,17706⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell9Block0 : fourCells 0 15194 9 0 = fast06Blocks9 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell9Block1 : fourCells 0 15194 9 1 = fast06Blocks9 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell9Block2 : fourCells 0 15194 9 2 = fast06Blocks9 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell9Block3 : fourCells 0 15194 9 3 = fast06Blocks9 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell9Block4 : fourCells 0 15194 9 4 = fast06Blocks9 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell9Block5 : fourCells 0 15194 9 5 = fast06Blocks9 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell9Block6 : fourCells 0 15194 9 6 = fast06Blocks9 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell9Block7 : fourCells 0 15194 9 7 = fast06Blocks9 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell9Block8 : fourCells 0 15194 9 8 = fast06Blocks9 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell9Block9 : fourCells 0 15194 9 9 = fast06Blocks9 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell9Block10 : fourCells 0 15194 9 10 = fast06Blocks9 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell9Block11 : fourCells 0 15194 9 11 = fast06Blocks9 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell9 : weightedShellBall 0 15194 9 = fast06Shells 9 := by
  apply shell_from_blocks 0 15194 9 fast06Blocks9 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast06Shell9Block0
  · exact fast06Shell9Block1
  · exact fast06Shell9Block2
  · exact fast06Shell9Block3
  · exact fast06Shell9Block4
  · exact fast06Shell9Block5
  · exact fast06Shell9Block6
  · exact fast06Shell9Block7
  · exact fast06Shell9Block8
  · exact fast06Shell9Block9
  · exact fast06Shell9Block10
  · exact fast06Shell9Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast06Blocks10 : Fin 12 → Ball := ![⟨1031232324278323546773242196807677520576466471749461,511850543557085766645401586707772105010609928505265,80⟩,⟨325356312098114795530831177178352674577677170,63709719688151212240912056953402584054214224,81⟩,⟨-17346592985405860763474368516779978537,-75958252927536603805545140065128842909,375⟩,⟨-1352518054300465329098841,-2982718568808457062367641,417⟩,⟨-79330273660,82830234865,33719⟩,⟨0,0,11461⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell10Block0 : fourCells 0 15194 10 0 = fast06Blocks10 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell10Block1 : fourCells 0 15194 10 1 = fast06Blocks10 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell10Block2 : fourCells 0 15194 10 2 = fast06Blocks10 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell10Block3 : fourCells 0 15194 10 3 = fast06Blocks10 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell10Block4 : fourCells 0 15194 10 4 = fast06Blocks10 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell10Block5 : fourCells 0 15194 10 5 = fast06Blocks10 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell10Block6 : fourCells 0 15194 10 6 = fast06Blocks10 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell10Block7 : fourCells 0 15194 10 7 = fast06Blocks10 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell10Block8 : fourCells 0 15194 10 8 = fast06Blocks10 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell10Block9 : fourCells 0 15194 10 9 = fast06Blocks10 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell10Block10 : fourCells 0 15194 10 10 = fast06Blocks10 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell10Block11 : fourCells 0 15194 10 11 = fast06Blocks10 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell10 : weightedShellBall 0 15194 10 = fast06Shells 10 := by
  apply shell_from_blocks 0 15194 10 fast06Blocks10 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast06Shell10Block0
  · exact fast06Shell10Block1
  · exact fast06Shell10Block2
  · exact fast06Shell10Block3
  · exact fast06Shell10Block4
  · exact fast06Shell10Block5
  · exact fast06Shell10Block6
  · exact fast06Shell10Block7
  · exact fast06Shell10Block8
  · exact fast06Shell10Block9
  · exact fast06Shell10Block10
  · exact fast06Shell10Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell11 : weightedShellBall 0 15194 11 = fast06Shells 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell12 : weightedShellBall 0 15194 12 = fast06Shells 12 := by decide +kernel

private def fast06Blocks13 : Fin 12 → Ball := ![⟨68813783319250413233241064526875972716986696671,26038221102723385382466905351054541162373280247,87⟩,⟨185703650109840169452229681727999106614,22919371909922869867864604227129699207,90⟩,⟨-108028670474451667578341424183,-377407812855921137792533709916,811⟩,⟨-591681866633,-1186617891831,905⟩,⟨0,0,148979⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell13Block0 : fourCells 0 15194 13 0 = fast06Blocks13 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell13Block1 : fourCells 0 15194 13 1 = fast06Blocks13 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell13Block2 : fourCells 0 15194 13 2 = fast06Blocks13 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell13Block3 : fourCells 0 15194 13 3 = fast06Blocks13 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell13Block4 : fourCells 0 15194 13 4 = fast06Blocks13 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell13Block5 : fourCells 0 15194 13 5 = fast06Blocks13 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell13Block6 : fourCells 0 15194 13 6 = fast06Blocks13 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell13Block7 : fourCells 0 15194 13 7 = fast06Blocks13 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell13Block8 : fourCells 0 15194 13 8 = fast06Blocks13 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell13Block9 : fourCells 0 15194 13 9 = fast06Blocks13 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell13Block10 : fourCells 0 15194 13 10 = fast06Blocks13 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell13Block11 : fourCells 0 15194 13 11 = fast06Blocks13 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell13 : weightedShellBall 0 15194 13 = fast06Shells 13 := by
  apply shell_from_blocks 0 15194 13 fast06Blocks13 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast06Shell13Block0
  · exact fast06Shell13Block1
  · exact fast06Shell13Block2
  · exact fast06Shell13Block3
  · exact fast06Shell13Block4
  · exact fast06Shell13Block5
  · exact fast06Shell13Block6
  · exact fast06Shell13Block7
  · exact fast06Shell13Block8
  · exact fast06Shell13Block9
  · exact fast06Shell13Block10
  · exact fast06Shell13Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell14 : weightedShellBall 0 15194 14 = fast06Shells 14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell15 : weightedShellBall 0 15194 15 = fast06Shells 15 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast06Blocks16 : Fin 12 → Ball := ![⟨4677855523631249328660358902475966311634272,1431723341342903721844119766861381808157188,100⟩,⟨110455773502057020175310577078432,8602695797935669140178949861666,103⟩,⟨-641248318358222059735,-1980563009755386561757,2076⟩,⟨0,0,2296⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell16Block0 : fourCells 0 15194 16 0 = fast06Blocks16 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell16Block1 : fourCells 0 15194 16 1 = fast06Blocks16 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell16Block2 : fourCells 0 15194 16 2 = fast06Blocks16 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell16Block3 : fourCells 0 15194 16 3 = fast06Blocks16 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell16Block4 : fourCells 0 15194 16 4 = fast06Blocks16 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell16Block5 : fourCells 0 15194 16 5 = fast06Blocks16 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell16Block6 : fourCells 0 15194 16 6 = fast06Blocks16 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell16Block7 : fourCells 0 15194 16 7 = fast06Blocks16 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell16Block8 : fourCells 0 15194 16 8 = fast06Blocks16 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell16Block9 : fourCells 0 15194 16 9 = fast06Blocks16 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell16Block10 : fourCells 0 15194 16 10 = fast06Blocks16 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell16Block11 : fourCells 0 15194 16 11 = fast06Blocks16 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell16 : weightedShellBall 0 15194 16 = fast06Shells 16 := by
  apply shell_from_blocks 0 15194 16 fast06Blocks16 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast06Shell16Block0
  · exact fast06Shell16Block1
  · exact fast06Shell16Block2
  · exact fast06Shell16Block3
  · exact fast06Shell16Block4
  · exact fast06Shell16Block5
  · exact fast06Shell16Block6
  · exact fast06Shell16Block7
  · exact fast06Shell16Block8
  · exact fast06Shell16Block9
  · exact fast06Shell16Block10
  · exact fast06Shell16Block11

private def fast06Blocks17 : Fin 12 → Ball := ![⟨191780843638636366960469625266148369614535,55188429243267457328126460907478806556005,105⟩,⟨935636928970707436710430666002,61970487559294367741287468469,107⟩,⟨-1158072346413047032,-3472319686933204713,2907⟩,⟨0,0,3195⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell17Block0 : fourCells 0 15194 17 0 = fast06Blocks17 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell17Block1 : fourCells 0 15194 17 1 = fast06Blocks17 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell17Block2 : fourCells 0 15194 17 2 = fast06Blocks17 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell17Block3 : fourCells 0 15194 17 3 = fast06Blocks17 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell17Block4 : fourCells 0 15194 17 4 = fast06Blocks17 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell17Block5 : fourCells 0 15194 17 5 = fast06Blocks17 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell17Block6 : fourCells 0 15194 17 6 = fast06Blocks17 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell17Block7 : fourCells 0 15194 17 7 = fast06Blocks17 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell17Block8 : fourCells 0 15194 17 8 = fast06Blocks17 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell17Block9 : fourCells 0 15194 17 9 = fast06Blocks17 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell17Block10 : fourCells 0 15194 17 10 = fast06Blocks17 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell17Block11 : fourCells 0 15194 17 11 = fast06Blocks17 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell17 : weightedShellBall 0 15194 17 = fast06Shells 17 := by
  apply shell_from_blocks 0 15194 17 fast06Blocks17 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast06Shell17Block0
  · exact fast06Shell17Block1
  · exact fast06Shell17Block2
  · exact fast06Shell17Block3
  · exact fast06Shell17Block4
  · exact fast06Shell17Block5
  · exact fast06Shell17Block6
  · exact fast06Shell17Block7
  · exact fast06Shell17Block8
  · exact fast06Shell17Block9
  · exact fast06Shell17Block10
  · exact fast06Shell17Block11

private def fast06Blocks18 : Fin 12 → Ball := ![⟨7879423036450476801197904029135014402109,2139635528388045658583148068096506807350,113⟩,⟨7949647944766765698037470898,444082016682918477401393704,116⟩,⟨-2090969447872970,-6109660465445482,4101⟩,⟨0,0,3361⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell18Block0 : fourCells 0 15194 18 0 = fast06Blocks18 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell18Block1 : fourCells 0 15194 18 1 = fast06Blocks18 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell18Block2 : fourCells 0 15194 18 2 = fast06Blocks18 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell18Block3 : fourCells 0 15194 18 3 = fast06Blocks18 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell18Block4 : fourCells 0 15194 18 4 = fast06Blocks18 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell18Block5 : fourCells 0 15194 18 5 = fast06Blocks18 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell18Block6 : fourCells 0 15194 18 6 = fast06Blocks18 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell18Block7 : fourCells 0 15194 18 7 = fast06Blocks18 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell18Block8 : fourCells 0 15194 18 8 = fast06Blocks18 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell18Block9 : fourCells 0 15194 18 9 = fast06Blocks18 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell18Block10 : fourCells 0 15194 18 10 = fast06Blocks18 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell18Block11 : fourCells 0 15194 18 11 = fast06Blocks18 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell18 : weightedShellBall 0 15194 18 = fast06Shells 18 := by
  apply shell_from_blocks 0 15194 18 fast06Blocks18 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast06Shell18Block0
  · exact fast06Shell18Block1
  · exact fast06Shell18Block2
  · exact fast06Shell18Block3
  · exact fast06Shell18Block4
  · exact fast06Shell18Block5
  · exact fast06Shell18Block6
  · exact fast06Shell18Block7
  · exact fast06Shell18Block8
  · exact fast06Shell18Block9
  · exact fast06Shell18Block10
  · exact fast06Shell18Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell19 : weightedShellBall 0 15194 19 = fast06Shells 19 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast06Blocks20 : Fin 12 → Ball := ![⟨13380612082236672440456971784606146055,3265614058620035443057123916856537828,130⟩,⟨578529684253565643120148,22096443380748097362948,134⟩,⟨-6820258463,-19093217492,8323⟩,⟨0,0,1846⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell20Block0 : fourCells 0 15194 20 0 = fast06Blocks20 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell20Block1 : fourCells 0 15194 20 1 = fast06Blocks20 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell20Block2 : fourCells 0 15194 20 2 = fast06Blocks20 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell20Block3 : fourCells 0 15194 20 3 = fast06Blocks20 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell20Block4 : fourCells 0 15194 20 4 = fast06Blocks20 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell20Block5 : fourCells 0 15194 20 5 = fast06Blocks20 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell20Block6 : fourCells 0 15194 20 6 = fast06Blocks20 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell20Block7 : fourCells 0 15194 20 7 = fast06Blocks20 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell20Block8 : fourCells 0 15194 20 8 = fast06Blocks20 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell20Block9 : fourCells 0 15194 20 9 = fast06Blocks20 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell20Block10 : fourCells 0 15194 20 10 = fast06Blocks20 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell20Block11 : fourCells 0 15194 20 11 = fast06Blocks20 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell20 : weightedShellBall 0 15194 20 = fast06Shells 20 := by
  apply shell_from_blocks 0 15194 20 fast06Blocks20 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast06Shell20Block0
  · exact fast06Shell20Block1
  · exact fast06Shell20Block2
  · exact fast06Shell20Block3
  · exact fast06Shell20Block4
  · exact fast06Shell20Block5
  · exact fast06Shell20Block6
  · exact fast06Shell20Block7
  · exact fast06Shell20Block8
  · exact fast06Shell20Block9
  · exact fast06Shell20Block10
  · exact fast06Shell20Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell21 : weightedShellBall 0 15194 21 = fast06Shells 21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell22 : weightedShellBall 0 15194 22 = fast06Shells 22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell23 : weightedShellBall 0 15194 23 = fast06Shells 23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell24 : weightedShellBall 0 15194 24 = fast06Shells 24 := by decide +kernel

private def fast06Blocks25 : Fin 12 → Ball := ![⟨1638293575922184777132723697693,319152503911501713407397916634,211⟩,⟨27132444083532,170162677995,217⟩,⟨0,0,39404⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell25Block0 : fourCells 0 15194 25 0 = fast06Blocks25 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell25Block1 : fourCells 0 15194 25 1 = fast06Blocks25 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell25Block2 : fourCells 0 15194 25 2 = fast06Blocks25 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell25Block3 : fourCells 0 15194 25 3 = fast06Blocks25 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell25Block4 : fourCells 0 15194 25 4 = fast06Blocks25 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell25Block5 : fourCells 0 15194 25 5 = fast06Blocks25 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell25Block6 : fourCells 0 15194 25 6 = fast06Blocks25 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell25Block7 : fourCells 0 15194 25 7 = fast06Blocks25 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell25Block8 : fourCells 0 15194 25 8 = fast06Blocks25 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell25Block9 : fourCells 0 15194 25 9 = fast06Blocks25 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell25Block10 : fourCells 0 15194 25 10 = fast06Blocks25 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell25Block11 : fourCells 0 15194 25 11 = fast06Blocks25 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell25 : weightedShellBall 0 15194 25 = fast06Shells 25 := by
  apply shell_from_blocks 0 15194 25 fast06Blocks25 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast06Shell25Block0
  · exact fast06Shell25Block1
  · exact fast06Shell25Block2
  · exact fast06Shell25Block3
  · exact fast06Shell25Block4
  · exact fast06Shell25Block5
  · exact fast06Shell25Block6
  · exact fast06Shell25Block7
  · exact fast06Shell25Block8
  · exact fast06Shell25Block9
  · exact fast06Shell25Block10
  · exact fast06Shell25Block11

private def fast06Blocks26 : Fin 12 → Ball := ![⟨68210660168213434898664700615,12772819909988179718067880311,237⟩,⟨234397250094,315492124,244⟩,⟨0,0,38118⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell26Block0 : fourCells 0 15194 26 0 = fast06Blocks26 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell26Block1 : fourCells 0 15194 26 1 = fast06Blocks26 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell26Block2 : fourCells 0 15194 26 2 = fast06Blocks26 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell26Block3 : fourCells 0 15194 26 3 = fast06Blocks26 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell26Block4 : fourCells 0 15194 26 4 = fast06Blocks26 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell26Block5 : fourCells 0 15194 26 5 = fast06Blocks26 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell26Block6 : fourCells 0 15194 26 6 = fast06Blocks26 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell26Block7 : fourCells 0 15194 26 7 = fast06Blocks26 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell26Block8 : fourCells 0 15194 26 8 = fast06Blocks26 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell26Block9 : fourCells 0 15194 26 9 = fast06Blocks26 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell26Block10 : fourCells 0 15194 26 10 = fast06Blocks26 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell26Block11 : fourCells 0 15194 26 11 = fast06Blocks26 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell26 : weightedShellBall 0 15194 26 = fast06Shells 26 := by
  apply shell_from_blocks 0 15194 26 fast06Blocks26 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast06Shell26Block0
  · exact fast06Shell26Block1
  · exact fast06Shell26Block2
  · exact fast06Shell26Block3
  · exact fast06Shell26Block4
  · exact fast06Shell26Block5
  · exact fast06Shell26Block6
  · exact fast06Shell26Block7
  · exact fast06Shell26Block8
  · exact fast06Shell26Block9
  · exact fast06Shell26Block10
  · exact fast06Shell26Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell27 : weightedShellBall 0 15194 27 = fast06Shells 27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell28 : weightedShellBall 0 15194 28 = fast06Shells 28 := by decide +kernel

private def fast06Blocks29 : Fin 12 → Ball := ![⟨4958432388859530480994504,831778721615927579108213,352⟩,⟨152364,-1744,359⟩,⟨0,0,58483⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell29Block0 : fourCells 0 15194 29 0 = fast06Blocks29 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell29Block1 : fourCells 0 15194 29 1 = fast06Blocks29 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell29Block2 : fourCells 0 15194 29 2 = fast06Blocks29 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell29Block3 : fourCells 0 15194 29 3 = fast06Blocks29 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell29Block4 : fourCells 0 15194 29 4 = fast06Blocks29 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell29Block5 : fourCells 0 15194 29 5 = fast06Blocks29 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell29Block6 : fourCells 0 15194 29 6 = fast06Blocks29 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell29Block7 : fourCells 0 15194 29 7 = fast06Blocks29 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell29Block8 : fourCells 0 15194 29 8 = fast06Blocks29 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell29Block9 : fourCells 0 15194 29 9 = fast06Blocks29 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell29Block10 : fourCells 0 15194 29 10 = fast06Blocks29 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell29Block11 : fourCells 0 15194 29 11 = fast06Blocks29 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell29 : weightedShellBall 0 15194 29 = fast06Shells 29 := by
  apply shell_from_blocks 0 15194 29 fast06Blocks29 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast06Shell29Block0
  · exact fast06Shell29Block1
  · exact fast06Shell29Block2
  · exact fast06Shell29Block3
  · exact fast06Shell29Block4
  · exact fast06Shell29Block5
  · exact fast06Shell29Block6
  · exact fast06Shell29Block7
  · exact fast06Shell29Block8
  · exact fast06Shell29Block9
  · exact fast06Shell29Block10
  · exact fast06Shell29Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell30 : weightedShellBall 0 15194 30 = fast06Shells 30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell31 : weightedShellBall 0 15194 31 = fast06Shells 31 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast06Blocks32 : Fin 12 → Ball := ![⟨363835918188166620658,55277377200725833966,546⟩,⟨0,0,556⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell32Block0 : fourCells 0 15194 32 0 = fast06Blocks32 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell32Block1 : fourCells 0 15194 32 1 = fast06Blocks32 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell32Block2 : fourCells 0 15194 32 2 = fast06Blocks32 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell32Block3 : fourCells 0 15194 32 3 = fast06Blocks32 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell32Block4 : fourCells 0 15194 32 4 = fast06Blocks32 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell32Block5 : fourCells 0 15194 32 5 = fast06Blocks32 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell32Block6 : fourCells 0 15194 32 6 = fast06Blocks32 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell32Block7 : fourCells 0 15194 32 7 = fast06Blocks32 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell32Block8 : fourCells 0 15194 32 8 = fast06Blocks32 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell32Block9 : fourCells 0 15194 32 9 = fast06Blocks32 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell32Block10 : fourCells 0 15194 32 10 = fast06Blocks32 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell32Block11 : fourCells 0 15194 32 11 = fast06Blocks32 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell32 : weightedShellBall 0 15194 32 = fast06Shells 32 := by
  apply shell_from_blocks 0 15194 32 fast06Blocks32 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast06Shell32Block0
  · exact fast06Shell32Block1
  · exact fast06Shell32Block2
  · exact fast06Shell32Block3
  · exact fast06Shell32Block4
  · exact fast06Shell32Block5
  · exact fast06Shell32Block6
  · exact fast06Shell32Block7
  · exact fast06Shell32Block8
  · exact fast06Shell32Block9
  · exact fast06Shell32Block10
  · exact fast06Shell32Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell33 : weightedShellBall 0 15194 33 = fast06Shells 33 := by decide +kernel

private def fast06Blocks34 : Fin 12 → Ball := ![⟨640552880495407738,91562786013150049,747⟩,⟨0,0,755⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell34Block0 : fourCells 0 15194 34 0 = fast06Blocks34 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell34Block1 : fourCells 0 15194 34 1 = fast06Blocks34 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell34Block2 : fourCells 0 15194 34 2 = fast06Blocks34 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell34Block3 : fourCells 0 15194 34 3 = fast06Blocks34 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell34Block4 : fourCells 0 15194 34 4 = fast06Blocks34 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell34Block5 : fourCells 0 15194 34 5 = fast06Blocks34 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell34Block6 : fourCells 0 15194 34 6 = fast06Blocks34 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell34Block7 : fourCells 0 15194 34 7 = fast06Blocks34 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell34Block8 : fourCells 0 15194 34 8 = fast06Blocks34 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell34Block9 : fourCells 0 15194 34 9 = fast06Blocks34 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell34Block10 : fourCells 0 15194 34 10 = fast06Blocks34 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell34Block11 : fourCells 0 15194 34 11 = fast06Blocks34 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell34 : weightedShellBall 0 15194 34 = fast06Shells 34 := by
  apply shell_from_blocks 0 15194 34 fast06Blocks34 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast06Shell34Block0
  · exact fast06Shell34Block1
  · exact fast06Shell34Block2
  · exact fast06Shell34Block3
  · exact fast06Shell34Block4
  · exact fast06Shell34Block5
  · exact fast06Shell34Block6
  · exact fast06Shell34Block7
  · exact fast06Shell34Block8
  · exact fast06Shell34Block9
  · exact fast06Shell34Block10
  · exact fast06Shell34Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell35 : weightedShellBall 0 15194 35 = fast06Shells 35 := by decide +kernel

private def fast06Blocks36 : Fin 12 → Ball := ![⟨1131289895760146,152680807875803,1039⟩,⟨0,0,751⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell36Block0 : fourCells 0 15194 36 0 = fast06Blocks36 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell36Block1 : fourCells 0 15194 36 1 = fast06Blocks36 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell36Block2 : fourCells 0 15194 36 2 = fast06Blocks36 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell36Block3 : fourCells 0 15194 36 3 = fast06Blocks36 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell36Block4 : fourCells 0 15194 36 4 = fast06Blocks36 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell36Block5 : fourCells 0 15194 36 5 = fast06Blocks36 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell36Block6 : fourCells 0 15194 36 6 = fast06Blocks36 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell36Block7 : fourCells 0 15194 36 7 = fast06Blocks36 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell36Block8 : fourCells 0 15194 36 8 = fast06Blocks36 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell36Block9 : fourCells 0 15194 36 9 = fast06Blocks36 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell36Block10 : fourCells 0 15194 36 10 = fast06Blocks36 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell36Block11 : fourCells 0 15194 36 11 = fast06Blocks36 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell36 : weightedShellBall 0 15194 36 = fast06Shells 36 := by
  apply shell_from_blocks 0 15194 36 fast06Blocks36 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast06Shell36Block0
  · exact fast06Shell36Block1
  · exact fast06Shell36Block2
  · exact fast06Shell36Block3
  · exact fast06Shell36Block4
  · exact fast06Shell36Block5
  · exact fast06Shell36Block6
  · exact fast06Shell36Block7
  · exact fast06Shell36Block8
  · exact fast06Shell36Block9
  · exact fast06Shell36Block10
  · exact fast06Shell36Block11

private def fast06Blocks37 : Fin 12 → Ball := ![⟨47594249757739,6248947413549,1226⟩,⟨0,0,575⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell37Block0 : fourCells 0 15194 37 0 = fast06Blocks37 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell37Block1 : fourCells 0 15194 37 1 = fast06Blocks37 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell37Block2 : fourCells 0 15194 37 2 = fast06Blocks37 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell37Block3 : fourCells 0 15194 37 3 = fast06Blocks37 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell37Block4 : fourCells 0 15194 37 4 = fast06Blocks37 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell37Block5 : fourCells 0 15194 37 5 = fast06Blocks37 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell37Block6 : fourCells 0 15194 37 6 = fast06Blocks37 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell37Block7 : fourCells 0 15194 37 7 = fast06Blocks37 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell37Block8 : fourCells 0 15194 37 8 = fast06Blocks37 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell37Block9 : fourCells 0 15194 37 9 = fast06Blocks37 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell37Block10 : fourCells 0 15194 37 10 = fast06Blocks37 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell37Block11 : fourCells 0 15194 37 11 = fast06Blocks37 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell37 : weightedShellBall 0 15194 37 = fast06Shells 37 := by
  apply shell_from_blocks 0 15194 37 fast06Blocks37 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast06Shell37Block0
  · exact fast06Shell37Block1
  · exact fast06Shell37Block2
  · exact fast06Shell37Block3
  · exact fast06Shell37Block4
  · exact fast06Shell37Block5
  · exact fast06Shell37Block6
  · exact fast06Shell37Block7
  · exact fast06Shell37Block8
  · exact fast06Shell37Block9
  · exact fast06Shell37Block10
  · exact fast06Shell37Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell38 : weightedShellBall 0 15194 38 = fast06Shells 38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell39 : weightedShellBall 0 15194 39 = fast06Shells 39 := by decide +kernel

private def fast06Blocks40 : Fin 12 → Ball := ![⟨3557984301,431957731,2054⟩,⟨0,0,493⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell40Block0 : fourCells 0 15194 40 0 = fast06Blocks40 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell40Block1 : fourCells 0 15194 40 1 = fast06Blocks40 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell40Block2 : fourCells 0 15194 40 2 = fast06Blocks40 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell40Block3 : fourCells 0 15194 40 3 = fast06Blocks40 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell40Block4 : fourCells 0 15194 40 4 = fast06Blocks40 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell40Block5 : fourCells 0 15194 40 5 = fast06Blocks40 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell40Block6 : fourCells 0 15194 40 6 = fast06Blocks40 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell40Block7 : fourCells 0 15194 40 7 = fast06Blocks40 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell40Block8 : fourCells 0 15194 40 8 = fast06Blocks40 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell40Block9 : fourCells 0 15194 40 9 = fast06Blocks40 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell40Block10 : fourCells 0 15194 40 10 = fast06Blocks40 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell40Block11 : fourCells 0 15194 40 11 = fast06Blocks40 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell40 : weightedShellBall 0 15194 40 = fast06Shells 40 := by
  apply shell_from_blocks 0 15194 40 fast06Blocks40 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast06Shell40Block0
  · exact fast06Shell40Block1
  · exact fast06Shell40Block2
  · exact fast06Shell40Block3
  · exact fast06Shell40Block4
  · exact fast06Shell40Block5
  · exact fast06Shell40Block6
  · exact fast06Shell40Block7
  · exact fast06Shell40Block8
  · exact fast06Shell40Block9
  · exact fast06Shell40Block10
  · exact fast06Shell40Block11

private def fast06Blocks41 : Fin 12 → Ball := ![⟨150065080,17772403,2451⟩,⟨0,0,892⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell41Block0 : fourCells 0 15194 41 0 = fast06Blocks41 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell41Block1 : fourCells 0 15194 41 1 = fast06Blocks41 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell41Block2 : fourCells 0 15194 41 2 = fast06Blocks41 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell41Block3 : fourCells 0 15194 41 3 = fast06Blocks41 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell41Block4 : fourCells 0 15194 41 4 = fast06Blocks41 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell41Block5 : fourCells 0 15194 41 5 = fast06Blocks41 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell41Block6 : fourCells 0 15194 41 6 = fast06Blocks41 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell41Block7 : fourCells 0 15194 41 7 = fast06Blocks41 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell41Block8 : fourCells 0 15194 41 8 = fast06Blocks41 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell41Block9 : fourCells 0 15194 41 9 = fast06Blocks41 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell41Block10 : fourCells 0 15194 41 10 = fast06Blocks41 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell41Block11 : fourCells 0 15194 41 11 = fast06Blocks41 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell41 : weightedShellBall 0 15194 41 = fast06Shells 41 := by
  apply shell_from_blocks 0 15194 41 fast06Blocks41 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast06Shell41Block0
  · exact fast06Shell41Block1
  · exact fast06Shell41Block2
  · exact fast06Shell41Block3
  · exact fast06Shell41Block4
  · exact fast06Shell41Block5
  · exact fast06Shell41Block6
  · exact fast06Shell41Block7
  · exact fast06Shell41Block8
  · exact fast06Shell41Block9
  · exact fast06Shell41Block10
  · exact fast06Shell41Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell42 : weightedShellBall 0 15194 42 = fast06Shells 42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell43 : weightedShellBall 0 15194 43 = fast06Shells 43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell44 : weightedShellBall 0 15194 44 = fast06Shells 44 := by decide +kernel

private def fast06Blocks45 : Fin 12 → Ball := ![⟨380,52,5013⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell45Block0 : fourCells 0 15194 45 0 = fast06Blocks45 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell45Block1 : fourCells 0 15194 45 1 = fast06Blocks45 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell45Block2 : fourCells 0 15194 45 2 = fast06Blocks45 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell45Block3 : fourCells 0 15194 45 3 = fast06Blocks45 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell45Block4 : fourCells 0 15194 45 4 = fast06Blocks45 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell45Block5 : fourCells 0 15194 45 5 = fast06Blocks45 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell45Block6 : fourCells 0 15194 45 6 = fast06Blocks45 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell45Block7 : fourCells 0 15194 45 7 = fast06Blocks45 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell45Block8 : fourCells 0 15194 45 8 = fast06Blocks45 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell45Block9 : fourCells 0 15194 45 9 = fast06Blocks45 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell45Block10 : fourCells 0 15194 45 10 = fast06Blocks45 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell45Block11 : fourCells 0 15194 45 11 = fast06Blocks45 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell45 : weightedShellBall 0 15194 45 = fast06Shells 45 := by
  apply shell_from_blocks 0 15194 45 fast06Blocks45 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast06Shell45Block0
  · exact fast06Shell45Block1
  · exact fast06Shell45Block2
  · exact fast06Shell45Block3
  · exact fast06Shell45Block4
  · exact fast06Shell45Block5
  · exact fast06Shell45Block6
  · exact fast06Shell45Block7
  · exact fast06Shell45Block8
  · exact fast06Shell45Block9
  · exact fast06Shell45Block10
  · exact fast06Shell45Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell46 : weightedShellBall 0 15194 46 = fast06Shells 46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell47 : weightedShellBall 0 15194 47 = fast06Shells 47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell48 : weightedShellBall 0 15194 48 = fast06Shells 48 := by decide +kernel

private def fast06Blocks49 : Fin 12 → Ball := ![⟨0,0,8330⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell49Block0 : fourCells 0 15194 49 0 = fast06Blocks49 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell49Block1 : fourCells 0 15194 49 1 = fast06Blocks49 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell49Block2 : fourCells 0 15194 49 2 = fast06Blocks49 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell49Block3 : fourCells 0 15194 49 3 = fast06Blocks49 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell49Block4 : fourCells 0 15194 49 4 = fast06Blocks49 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell49Block5 : fourCells 0 15194 49 5 = fast06Blocks49 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell49Block6 : fourCells 0 15194 49 6 = fast06Blocks49 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell49Block7 : fourCells 0 15194 49 7 = fast06Blocks49 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell49Block8 : fourCells 0 15194 49 8 = fast06Blocks49 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell49Block9 : fourCells 0 15194 49 9 = fast06Blocks49 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell49Block10 : fourCells 0 15194 49 10 = fast06Blocks49 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell49Block11 : fourCells 0 15194 49 11 = fast06Blocks49 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell49 : weightedShellBall 0 15194 49 = fast06Shells 49 := by
  apply shell_from_blocks 0 15194 49 fast06Blocks49 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast06Shell49Block0
  · exact fast06Shell49Block1
  · exact fast06Shell49Block2
  · exact fast06Shell49Block3
  · exact fast06Shell49Block4
  · exact fast06Shell49Block5
  · exact fast06Shell49Block6
  · exact fast06Shell49Block7
  · exact fast06Shell49Block8
  · exact fast06Shell49Block9
  · exact fast06Shell49Block10
  · exact fast06Shell49Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast06Blocks50 : Fin 12 → Ball := ![⟨0,0,9419⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell50Block0 : fourCells 0 15194 50 0 = fast06Blocks50 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell50Block1 : fourCells 0 15194 50 1 = fast06Blocks50 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell50Block2 : fourCells 0 15194 50 2 = fast06Blocks50 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell50Block3 : fourCells 0 15194 50 3 = fast06Blocks50 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell50Block4 : fourCells 0 15194 50 4 = fast06Blocks50 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell50Block5 : fourCells 0 15194 50 5 = fast06Blocks50 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell50Block6 : fourCells 0 15194 50 6 = fast06Blocks50 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell50Block7 : fourCells 0 15194 50 7 = fast06Blocks50 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell50Block8 : fourCells 0 15194 50 8 = fast06Blocks50 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell50Block9 : fourCells 0 15194 50 9 = fast06Blocks50 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell50Block10 : fourCells 0 15194 50 10 = fast06Blocks50 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell50Block11 : fourCells 0 15194 50 11 = fast06Blocks50 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell50 : weightedShellBall 0 15194 50 = fast06Shells 50 := by
  apply shell_from_blocks 0 15194 50 fast06Blocks50 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast06Shell50Block0
  · exact fast06Shell50Block1
  · exact fast06Shell50Block2
  · exact fast06Shell50Block3
  · exact fast06Shell50Block4
  · exact fast06Shell50Block5
  · exact fast06Shell50Block6
  · exact fast06Shell50Block7
  · exact fast06Shell50Block8
  · exact fast06Shell50Block9
  · exact fast06Shell50Block10
  · exact fast06Shell50Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell51 : weightedShellBall 0 15194 51 = fast06Shells 51 := by decide +kernel

private def fast06Blocks52 : Fin 12 → Ball := ![⟨0,0,9138⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell52Block0 : fourCells 0 15194 52 0 = fast06Blocks52 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell52Block1 : fourCells 0 15194 52 1 = fast06Blocks52 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell52Block2 : fourCells 0 15194 52 2 = fast06Blocks52 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell52Block3 : fourCells 0 15194 52 3 = fast06Blocks52 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell52Block4 : fourCells 0 15194 52 4 = fast06Blocks52 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell52Block5 : fourCells 0 15194 52 5 = fast06Blocks52 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell52Block6 : fourCells 0 15194 52 6 = fast06Blocks52 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell52Block7 : fourCells 0 15194 52 7 = fast06Blocks52 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell52Block8 : fourCells 0 15194 52 8 = fast06Blocks52 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell52Block9 : fourCells 0 15194 52 9 = fast06Blocks52 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell52Block10 : fourCells 0 15194 52 10 = fast06Blocks52 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell52Block11 : fourCells 0 15194 52 11 = fast06Blocks52 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell52 : weightedShellBall 0 15194 52 = fast06Shells 52 := by
  apply shell_from_blocks 0 15194 52 fast06Blocks52 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast06Shell52Block0
  · exact fast06Shell52Block1
  · exact fast06Shell52Block2
  · exact fast06Shell52Block3
  · exact fast06Shell52Block4
  · exact fast06Shell52Block5
  · exact fast06Shell52Block6
  · exact fast06Shell52Block7
  · exact fast06Shell52Block8
  · exact fast06Shell52Block9
  · exact fast06Shell52Block10
  · exact fast06Shell52Block11

private def fast06Blocks53 : Fin 12 → Ball := ![⟨0,0,11027⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell53Block0 : fourCells 0 15194 53 0 = fast06Blocks53 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell53Block1 : fourCells 0 15194 53 1 = fast06Blocks53 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell53Block2 : fourCells 0 15194 53 2 = fast06Blocks53 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell53Block3 : fourCells 0 15194 53 3 = fast06Blocks53 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell53Block4 : fourCells 0 15194 53 4 = fast06Blocks53 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell53Block5 : fourCells 0 15194 53 5 = fast06Blocks53 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell53Block6 : fourCells 0 15194 53 6 = fast06Blocks53 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell53Block7 : fourCells 0 15194 53 7 = fast06Blocks53 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell53Block8 : fourCells 0 15194 53 8 = fast06Blocks53 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell53Block9 : fourCells 0 15194 53 9 = fast06Blocks53 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell53Block10 : fourCells 0 15194 53 10 = fast06Blocks53 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell53Block11 : fourCells 0 15194 53 11 = fast06Blocks53 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell53 : weightedShellBall 0 15194 53 = fast06Shells 53 := by
  apply shell_from_blocks 0 15194 53 fast06Blocks53 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast06Shell53Block0
  · exact fast06Shell53Block1
  · exact fast06Shell53Block2
  · exact fast06Shell53Block3
  · exact fast06Shell53Block4
  · exact fast06Shell53Block5
  · exact fast06Shell53Block6
  · exact fast06Shell53Block7
  · exact fast06Shell53Block8
  · exact fast06Shell53Block9
  · exact fast06Shell53Block10
  · exact fast06Shell53Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell54 : weightedShellBall 0 15194 54 = fast06Shells 54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell55 : weightedShellBall 0 15194 55 = fast06Shells 55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell56 : weightedShellBall 0 15194 56 = fast06Shells 56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell57 : weightedShellBall 0 15194 57 = fast06Shells 57 := by decide +kernel

private def fast06Blocks58 : Fin 12 → Ball := ![⟨0,0,14322⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell58Block0 : fourCells 0 15194 58 0 = fast06Blocks58 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell58Block1 : fourCells 0 15194 58 1 = fast06Blocks58 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell58Block2 : fourCells 0 15194 58 2 = fast06Blocks58 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell58Block3 : fourCells 0 15194 58 3 = fast06Blocks58 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell58Block4 : fourCells 0 15194 58 4 = fast06Blocks58 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell58Block5 : fourCells 0 15194 58 5 = fast06Blocks58 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell58Block6 : fourCells 0 15194 58 6 = fast06Blocks58 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell58Block7 : fourCells 0 15194 58 7 = fast06Blocks58 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell58Block8 : fourCells 0 15194 58 8 = fast06Blocks58 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell58Block9 : fourCells 0 15194 58 9 = fast06Blocks58 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell58Block10 : fourCells 0 15194 58 10 = fast06Blocks58 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell58Block11 : fourCells 0 15194 58 11 = fast06Blocks58 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell58 : weightedShellBall 0 15194 58 = fast06Shells 58 := by
  apply shell_from_blocks 0 15194 58 fast06Blocks58 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast06Shell58Block0
  · exact fast06Shell58Block1
  · exact fast06Shell58Block2
  · exact fast06Shell58Block3
  · exact fast06Shell58Block4
  · exact fast06Shell58Block5
  · exact fast06Shell58Block6
  · exact fast06Shell58Block7
  · exact fast06Shell58Block8
  · exact fast06Shell58Block9
  · exact fast06Shell58Block10
  · exact fast06Shell58Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell59 : weightedShellBall 0 15194 59 = fast06Shells 59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shell60 : weightedShellBall 0 15194 60 = fast06Shells 60 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast06Shells_correct : ∀ n : Fin 61, weightedShellBall 0 15194 n.val = fast06Shells n := by
  intro n
  fin_cases n
  · exact fast06Shell0
  · exact fast06Shell1
  · exact fast06Shell2
  · exact fast06Shell3
  · exact fast06Shell4
  · exact fast06Shell5
  · exact fast06Shell6
  · exact fast06Shell7
  · exact fast06Shell8
  · exact fast06Shell9
  · exact fast06Shell10
  · exact fast06Shell11
  · exact fast06Shell12
  · exact fast06Shell13
  · exact fast06Shell14
  · exact fast06Shell15
  · exact fast06Shell16
  · exact fast06Shell17
  · exact fast06Shell18
  · exact fast06Shell19
  · exact fast06Shell20
  · exact fast06Shell21
  · exact fast06Shell22
  · exact fast06Shell23
  · exact fast06Shell24
  · exact fast06Shell25
  · exact fast06Shell26
  · exact fast06Shell27
  · exact fast06Shell28
  · exact fast06Shell29
  · exact fast06Shell30
  · exact fast06Shell31
  · exact fast06Shell32
  · exact fast06Shell33
  · exact fast06Shell34
  · exact fast06Shell35
  · exact fast06Shell36
  · exact fast06Shell37
  · exact fast06Shell38
  · exact fast06Shell39
  · exact fast06Shell40
  · exact fast06Shell41
  · exact fast06Shell42
  · exact fast06Shell43
  · exact fast06Shell44
  · exact fast06Shell45
  · exact fast06Shell46
  · exact fast06Shell47
  · exact fast06Shell48
  · exact fast06Shell49
  · exact fast06Shell50
  · exact fast06Shell51
  · exact fast06Shell52
  · exact fast06Shell53
  · exact fast06Shell54
  · exact fast06Shell55
  · exact fast06Shell56
  · exact fast06Shell57
  · exact fast06Shell58
  · exact fast06Shell59
  · exact fast06Shell60

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private def endpointCert06 : endpointGuard 0 3 false := by
  have h := endpointSum_eq_table 0 15194 fast06Shells fast06Shells_correct
  unfold endpointGuard
  rw [show endpointMilli 0 3 false = 15194 by decide, h]
  decide +kernel

end A263979EndpointRuntime
namespace A263979EndpointRuntime

def fast07Shells : Fin 61 → Ball := ![⟨0,0,0⟩,⟨823510496699152950747165708972279197939824898696700284722565172,19405239159180769868620810132912020582577023804414209613049282704,13740064⟩,⟨-835233282670187776339405879659878896213858693970794878236038736,-3189255170678685756285622169879414278202842303208627732832189904,10605184⟩,⟨0,0,0⟩,⟨12208794027611272445939415294799723912866934179305368387794624,16985985375351515062043332840235227104365047876256550673115200,7657408⟩,⟨-485848624922564374555527449889732138894842499856615728824880,-515491167397106696175502109231508951623376775621852266610728,16159192⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-160610800112004655712567271198991560842158409475438000128,-100905024982654780892908647083878544474065306231308229632,5340672⟩,⟨8250114293690748662163947590160964392689187215047034488,4573878198269745849814345177693619837656660734893200656,11321856⟩,⟨230990145494940183658480717504227026339221374017252960,114659272360522584733317292575672451297169670930317376,10334464⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-65509654312338850539993162712831008827197996977776,-24789631027266477672593170436130893565023015940872,143639664⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨4790070715430507574978403883130644847519898624,1466165446182570544626943032150457070844632064,4684800⟩,⟨247011270469768225097163040433681908233048096,71086692222055031873255892119818074986119768,8132432⟩,⟨-10211641065249374328354565294509715806514656,-2773126180596117404380835854234179927351360,9967536⟩,⟨0,0,0⟩,⟨-11988940752425504549253888356360904675840,-2926162000154590610169458550923158215936,9348864⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-2811298387488293161499911070725668,-547699195640364851926939179314088,68353428⟩,⟨259745047457886975669682561120032,48641889673210646330140802842880,146996416⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1626360019572875558979963048,272840423336009986314617544,19415960⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-1490267533923894897213440,-226430384832979569459200,4513792⟩,⟨0,0,0⟩,⟨-3300119814899641510112,-471761309908012992448,7738304⟩,⟨0,0,0⟩,⟨5864593120527120768,791547583305258432,9279360⟩,⟨411594160940363528,54044336329576872,15575048⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨12751791517696,1548235501568,9128448⟩,⟨-1823587656184,-215983900104,40624136⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-1723680,-235872,22738968⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,80001320⟩,⟨0,0,64652016⟩,⟨0,0,0⟩,⟨0,0,139205248⟩,⟨0,0,109476056⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,18791776⟩,⟨0,0,0⟩,⟨0,0,0⟩]

end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell0 : weightedShellBall 0 15195 0 = fast07Shells 0 := by decide +kernel

private def fast07Blocks1 : Fin 12 → Ball := ![⟨-538098291402899772751784765776205571853629370873285433090639587,2179660693144953562403016883780829535007401594088388027589813468,1404⟩,⟨-132834783960714069398034098567756596744912957314359153649486219,3439648702573036134771585319703389089481404060096025178343789819,729⟩,⟨811156049962006420798032584534488446595308797373653032609463171,-655799318004112235113876408360937000213200698532846498116647581,455⟩,⟨76111488985550109621260774165784244405706126756154011510485510,-111978708889380646649875060138787350646520749361996794536390352,176⟩,⟨-10416159319076871290867342407914118177693201402706678311174608,-235872693790719628909905344269553410730778515370498047876515,352⟩,⟨-40778942744227432604723699995013930600955120653490308010547,14203016944285358575297428960501077278873552630238213493237,429⟩,⟨98851843755714357457616996662775464644027163564557696216,90647145707715745106159352337620215062735058415109075841,1602⟩,⟨822892351222022083381747307466182902894515377177645,396383307809645505485442471777398725048139513611435,2071⟩,⟨75209519317258968621226394367778268906527890,-5008868345394918393184609378847872161467678232,21288⟩,⟨-22968969511613356255733969929308350,-111099462559953291399409218216032280,26298⟩,⟨-1766079786729596492089828,1193858563897574877161836,1413308⟩,⟨0,0,1966904⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell1Block0 : fourCells 0 15195 1 0 = fast07Blocks1 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell1Block1 : fourCells 0 15195 1 1 = fast07Blocks1 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell1Block2 : fourCells 0 15195 1 2 = fast07Blocks1 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell1Block3 : fourCells 0 15195 1 3 = fast07Blocks1 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell1Block4 : fourCells 0 15195 1 4 = fast07Blocks1 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell1Block5 : fourCells 0 15195 1 5 = fast07Blocks1 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell1Block6 : fourCells 0 15195 1 6 = fast07Blocks1 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell1Block7 : fourCells 0 15195 1 7 = fast07Blocks1 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell1Block8 : fourCells 0 15195 1 8 = fast07Blocks1 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell1Block9 : fourCells 0 15195 1 9 = fast07Blocks1 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell1Block10 : fourCells 0 15195 1 10 = fast07Blocks1 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell1Block11 : fourCells 0 15195 1 11 = fast07Blocks1 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell1 : weightedShellBall 0 15195 1 = fast07Shells 1 := by
  apply shell_from_blocks 0 15195 1 fast07Blocks1 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast07Shell1Block0
  · exact fast07Shell1Block1
  · exact fast07Shell1Block2
  · exact fast07Shell1Block3
  · exact fast07Shell1Block4
  · exact fast07Shell1Block5
  · exact fast07Shell1Block6
  · exact fast07Shell1Block7
  · exact fast07Shell1Block8
  · exact fast07Shell1Block9
  · exact fast07Shell1Block10
  · exact fast07Shell1Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast07Blocks2 : Fin 12 → Ball := ![⟨39643552448943457972204413258141992536825011358330764569527224,180082908237767979371809975739959484429941688531353199505565433,105⟩,⟨11697534854409322333734019878235914951642418181607227947520967,20881777123462144316087197728014936424251297671355009177349515,75⟩,⟨860040210014348836187383679068280069127818286019439869454507,-1628674668990280896905557779918513716105040714736197649356162,149⟩,⟨974797377721321897680861623337608179465036008566272768510,-7570998332396957739684427037889475539071123557379452936167,156⟩,⟨-22143730430112915463710975012543003204514763039369177393,8473411582878921547986876333661677656502273581424096580,407⟩,⟨-127685116102273138301418852378899116188036413770596,98830648150035050699933357336906936708625199342385,525⟩,⟨786207106631564824241438883623056230310933576,407527871313726257318384159164350399857880518,3963⟩,⟨19384513001583986423205656121230584,5142850388103649629131433994004617,5160⟩,⟨-49310904102129418734958,-373602646339438753934850,301590⟩,⟨0,0,350694⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell2Block0 : fourCells 0 15195 2 0 = fast07Blocks2 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell2Block1 : fourCells 0 15195 2 1 = fast07Blocks2 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell2Block2 : fourCells 0 15195 2 2 = fast07Blocks2 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell2Block3 : fourCells 0 15195 2 3 = fast07Blocks2 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell2Block4 : fourCells 0 15195 2 4 = fast07Blocks2 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell2Block5 : fourCells 0 15195 2 5 = fast07Blocks2 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell2Block6 : fourCells 0 15195 2 6 = fast07Blocks2 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell2Block7 : fourCells 0 15195 2 7 = fast07Blocks2 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell2Block8 : fourCells 0 15195 2 8 = fast07Blocks2 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell2Block9 : fourCells 0 15195 2 9 = fast07Blocks2 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell2Block10 : fourCells 0 15195 2 10 = fast07Blocks2 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell2Block11 : fourCells 0 15195 2 11 = fast07Blocks2 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell2 : weightedShellBall 0 15195 2 = fast07Shells 2 := by
  apply shell_from_blocks 0 15195 2 fast07Blocks2 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast07Shell2Block0
  · exact fast07Shell2Block1
  · exact fast07Shell2Block2
  · exact fast07Shell2Block3
  · exact fast07Shell2Block4
  · exact fast07Shell2Block5
  · exact fast07Shell2Block6
  · exact fast07Shell2Block7
  · exact fast07Shell2Block8
  · exact fast07Shell2Block9
  · exact fast07Shell2Block10
  · exact fast07Shell2Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell3 : weightedShellBall 0 15195 3 = fast07Shells 3 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast07Blocks4 : Fin 12 → Ball := ![⟨189641647621387432963532317588125110331574006312791481278654,264658022021484293109951941517491573614869881516407215559135,72⟩,⟨1120350069049712752136627216971578873594717849510836220830,752170791894608623937721994902567433785944143872831480702,73⟩,⟨408996533668386941915927328154341878014607059485579026,-4171295511995820599610108021071432751751683517896301436,163⟩,⟨-5544555584832840776043843488940113572182271023681,-27999575217504061836792462749487879246496451893538,175⟩,⟨-126549974653630681453473390365735888707300287,92148641081401669305973899618899943649944586,775⟩,⟨-2344453860509150209108632050081068,2659425510643676922260669272193596,1089⟩,⟨62979796198987606385817,21711137175629983284380,52064⟩,⟨0,0,65236⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell4Block0 : fourCells 0 15195 4 0 = fast07Blocks4 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell4Block1 : fourCells 0 15195 4 1 = fast07Blocks4 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell4Block2 : fourCells 0 15195 4 2 = fast07Blocks4 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell4Block3 : fourCells 0 15195 4 3 = fast07Blocks4 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell4Block4 : fourCells 0 15195 4 4 = fast07Blocks4 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell4Block5 : fourCells 0 15195 4 5 = fast07Blocks4 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell4Block6 : fourCells 0 15195 4 6 = fast07Blocks4 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell4Block7 : fourCells 0 15195 4 7 = fast07Blocks4 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell4Block8 : fourCells 0 15195 4 8 = fast07Blocks4 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell4Block9 : fourCells 0 15195 4 9 = fast07Blocks4 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell4Block10 : fourCells 0 15195 4 10 = fast07Blocks4 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell4Block11 : fourCells 0 15195 4 11 = fast07Blocks4 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell4 : weightedShellBall 0 15195 4 = fast07Shells 4 := by
  apply shell_from_blocks 0 15195 4 fast07Blocks4 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast07Shell4Block0
  · exact fast07Shell4Block1
  · exact fast07Shell4Block2
  · exact fast07Shell4Block3
  · exact fast07Shell4Block4
  · exact fast07Shell4Block5
  · exact fast07Shell4Block6
  · exact fast07Shell4Block7
  · exact fast07Shell4Block8
  · exact fast07Shell4Block9
  · exact fast07Shell4Block10
  · exact fast07Shell4Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast07Blocks5 : Fin 12 → Ball := ![⟨8666665144329479931504908679679550582880731125406057253622,9200518967599372188727502542087600196524077454293575452945,72⟩,⟨9203173841678676752371005980136512043807261065893932826,4686962693889152538316563969099230118875710279373533824,73⟩,⟨-15982009892450897247920281837085681865343571074595,-6512485976838943126452716041337510050662517048565674,177⟩,⟨-499169831204418135314361622690815126073748132,-1807785182546843115662979154672929251758194217,190⟩,⟨-340759271573148152334277460018752184977,279534711766221798176162106014014048787,1256⟩,⟨-11692188272177734844766655,14370834479314236229212838,1818⟩,⟨619428602641,192976415260,219220⟩,⟨0,0,65751⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell5Block0 : fourCells 0 15195 5 0 = fast07Blocks5 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell5Block1 : fourCells 0 15195 5 1 = fast07Blocks5 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell5Block2 : fourCells 0 15195 5 2 = fast07Blocks5 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell5Block3 : fourCells 0 15195 5 3 = fast07Blocks5 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell5Block4 : fourCells 0 15195 5 4 = fast07Blocks5 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell5Block5 : fourCells 0 15195 5 5 = fast07Blocks5 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell5Block6 : fourCells 0 15195 5 6 = fast07Blocks5 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell5Block7 : fourCells 0 15195 5 7 = fast07Blocks5 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell5Block8 : fourCells 0 15195 5 8 = fast07Blocks5 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell5Block9 : fourCells 0 15195 5 9 = fast07Blocks5 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell5Block10 : fourCells 0 15195 5 10 = fast07Blocks5 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell5Block11 : fourCells 0 15195 5 11 = fast07Blocks5 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell5 : weightedShellBall 0 15195 5 = fast07Shells 5 := by
  apply shell_from_blocks 0 15195 5 fast07Blocks5 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast07Shell5Block0
  · exact fast07Shell5Block1
  · exact fast07Shell5Block2
  · exact fast07Shell5Block3
  · exact fast07Shell5Block4
  · exact fast07Shell5Block5
  · exact fast07Shell5Block6
  · exact fast07Shell5Block7
  · exact fast07Shell5Block8
  · exact fast07Shell5Block9
  · exact fast07Shell5Block10
  · exact fast07Shell5Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell6 : weightedShellBall 0 15195 6 = fast07Shells 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell7 : weightedShellBall 0 15195 7 = fast07Shells 7 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast07Blocks8 : Fin 12 → Ball := ![⟨627381071890855106384057892198561979983777073202707540,394158919140167584568723189427399796413197028668719522,76⟩,⟨4866051240543647499214575593612296645341178688699,1334725619917872997728741748594856579071614929910,78⟩,⟨-4577463654105798573972103318410451586967328,-27292264578215683381575200723580432957932698,256⟩,⟨-235405079114296266166142102743190,-580832116180871498579425272856445,281⟩,⟨-8408156164533678256033,8245304201360413187483,8168⟩,⟨0,0,12003⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell8Block0 : fourCells 0 15195 8 0 = fast07Blocks8 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell8Block1 : fourCells 0 15195 8 1 = fast07Blocks8 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell8Block2 : fourCells 0 15195 8 2 = fast07Blocks8 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell8Block3 : fourCells 0 15195 8 3 = fast07Blocks8 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell8Block4 : fourCells 0 15195 8 4 = fast07Blocks8 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell8Block5 : fourCells 0 15195 8 5 = fast07Blocks8 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell8Block6 : fourCells 0 15195 8 6 = fast07Blocks8 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell8Block7 : fourCells 0 15195 8 7 = fast07Blocks8 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell8Block8 : fourCells 0 15195 8 8 = fast07Blocks8 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell8Block9 : fourCells 0 15195 8 9 = fast07Blocks8 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell8Block10 : fourCells 0 15195 8 10 = fast07Blocks8 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell8Block11 : fourCells 0 15195 8 11 = fast07Blocks8 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell8 : weightedShellBall 0 15195 8 = fast07Shells 8 := by
  apply shell_from_blocks 0 15195 8 fast07Blocks8 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast07Shell8Block0
  · exact fast07Shell8Block1
  · exact fast07Shell8Block2
  · exact fast07Shell8Block3
  · exact fast07Shell8Block4
  · exact fast07Shell8Block5
  · exact fast07Shell8Block6
  · exact fast07Shell8Block7
  · exact fast07Shell8Block8
  · exact fast07Shell8Block9
  · exact fast07Shell8Block10
  · exact fast07Shell8Block11

private def fast07Blocks9 : Fin 12 → Ball := ![⟨25463276056082745024154788269218111747128851125782554,14116898857724933908480742804778256203987252719086379,77⟩,⟨39665194084569264055682356090361130526053547018,9161671417503143486584918536057480991001851478,80⟩,⟨-9086808962197758252180090668171003419025,-45283973925591801113774910432687189970738,306⟩,⟨-17828627687446601474504212079,-41361133573433657290349242647,337⟩,⟨-25652734094392806,26006489172884172,16438⟩,⟨0,0,17706⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell9Block0 : fourCells 0 15195 9 0 = fast07Blocks9 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell9Block1 : fourCells 0 15195 9 1 = fast07Blocks9 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell9Block2 : fourCells 0 15195 9 2 = fast07Blocks9 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell9Block3 : fourCells 0 15195 9 3 = fast07Blocks9 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell9Block4 : fourCells 0 15195 9 4 = fast07Blocks9 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell9Block5 : fourCells 0 15195 9 5 = fast07Blocks9 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell9Block6 : fourCells 0 15195 9 6 = fast07Blocks9 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell9Block7 : fourCells 0 15195 9 7 = fast07Blocks9 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell9Block8 : fourCells 0 15195 9 8 = fast07Blocks9 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell9Block9 : fourCells 0 15195 9 9 = fast07Blocks9 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell9Block10 : fourCells 0 15195 9 10 = fast07Blocks9 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell9Block11 : fourCells 0 15195 9 11 = fast07Blocks9 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell9 : weightedShellBall 0 15195 9 = fast07Shells 9 := by
  apply shell_from_blocks 0 15195 9 fast07Blocks9 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast07Shell9Block0
  · exact fast07Shell9Block1
  · exact fast07Shell9Block2
  · exact fast07Shell9Block3
  · exact fast07Shell9Block4
  · exact fast07Shell9Block5
  · exact fast07Shell9Block6
  · exact fast07Shell9Block7
  · exact fast07Shell9Block8
  · exact fast07Shell9Block9
  · exact fast07Shell9Block10
  · exact fast07Shell9Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast07Blocks10 : Fin 12 → Ball := ![⟨1031205681346655272365335396889984486660813344986624,511871687761941120950528947938478949541188506339163,80⟩,⟨325327202125973756068592004175325061514650860,63847610673999657049284182386422620945731782,81⟩,⟨-17292720873975274625195076352962229994,-75970247876652382768978236674165057725,375⟩,⟨-1349207099323632746372013,-2984211771579139118407951,417⟩,⟨-79445601312,82719476505,33722⟩,⟨0,0,11461⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell10Block0 : fourCells 0 15195 10 0 = fast07Blocks10 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell10Block1 : fourCells 0 15195 10 1 = fast07Blocks10 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell10Block2 : fourCells 0 15195 10 2 = fast07Blocks10 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell10Block3 : fourCells 0 15195 10 3 = fast07Blocks10 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell10Block4 : fourCells 0 15195 10 4 = fast07Blocks10 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell10Block5 : fourCells 0 15195 10 5 = fast07Blocks10 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell10Block6 : fourCells 0 15195 10 6 = fast07Blocks10 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell10Block7 : fourCells 0 15195 10 7 = fast07Blocks10 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell10Block8 : fourCells 0 15195 10 8 = fast07Blocks10 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell10Block9 : fourCells 0 15195 10 9 = fast07Blocks10 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell10Block10 : fourCells 0 15195 10 10 = fast07Blocks10 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell10Block11 : fourCells 0 15195 10 11 = fast07Blocks10 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell10 : weightedShellBall 0 15195 10 = fast07Shells 10 := by
  apply shell_from_blocks 0 15195 10 fast07Blocks10 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast07Shell10Block0
  · exact fast07Shell10Block1
  · exact fast07Shell10Block2
  · exact fast07Shell10Block3
  · exact fast07Shell10Block4
  · exact fast07Shell10Block5
  · exact fast07Shell10Block6
  · exact fast07Shell10Block7
  · exact fast07Shell10Block8
  · exact fast07Shell10Block9
  · exact fast07Shell10Block10
  · exact fast07Shell10Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell11 : weightedShellBall 0 15195 11 = fast07Shells 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell12 : weightedShellBall 0 15195 12 = fast07Shells 12 := by decide +kernel

private def fast07Blocks13 : Fin 12 → Ball := ![⟨68812661907099627765393525822496858157085260463,26039528366988327073822074760889695078762900279,87⟩,⟨185693282573454037947105589865093163137,22997469178233647173406226610634597810,90⟩,⟨-107762308819149707067106939637,-377483063913150023900211768499,811⟩,⟨-590367705625,-1187270796879,905⟩,⟨0,0,148989⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell13Block0 : fourCells 0 15195 13 0 = fast07Blocks13 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell13Block1 : fourCells 0 15195 13 1 = fast07Blocks13 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell13Block2 : fourCells 0 15195 13 2 = fast07Blocks13 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell13Block3 : fourCells 0 15195 13 3 = fast07Blocks13 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell13Block4 : fourCells 0 15195 13 4 = fast07Blocks13 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell13Block5 : fourCells 0 15195 13 5 = fast07Blocks13 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell13Block6 : fourCells 0 15195 13 6 = fast07Blocks13 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell13Block7 : fourCells 0 15195 13 7 = fast07Blocks13 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell13Block8 : fourCells 0 15195 13 8 = fast07Blocks13 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell13Block9 : fourCells 0 15195 13 9 = fast07Blocks13 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell13Block10 : fourCells 0 15195 13 10 = fast07Blocks13 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell13Block11 : fourCells 0 15195 13 11 = fast07Blocks13 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell13 : weightedShellBall 0 15195 13 = fast07Shells 13 := by
  apply shell_from_blocks 0 15195 13 fast07Blocks13 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast07Shell13Block0
  · exact fast07Shell13Block1
  · exact fast07Shell13Block2
  · exact fast07Shell13Block3
  · exact fast07Shell13Block4
  · exact fast07Shell13Block5
  · exact fast07Shell13Block6
  · exact fast07Shell13Block7
  · exact fast07Shell13Block8
  · exact fast07Shell13Block9
  · exact fast07Shell13Block10
  · exact fast07Shell13Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell14 : weightedShellBall 0 15195 14 = fast07Shells 14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell15 : weightedShellBall 0 15195 15 = fast07Shells 15 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast07Blocks16 : Fin 12 → Ball := ![⟨4677803432927153169516692932888918937554370,1431802193529017668409698224526248854154808,100⟩,⟨110451884173794464262741668302260,8648879079531840693388036729377,103⟩,⟨-639855031890246950479,-1981010385206157637474,2076⟩,⟨0,0,2296⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell16Block0 : fourCells 0 15195 16 0 = fast07Blocks16 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell16Block1 : fourCells 0 15195 16 1 = fast07Blocks16 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell16Block2 : fourCells 0 15195 16 2 = fast07Blocks16 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell16Block3 : fourCells 0 15195 16 3 = fast07Blocks16 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell16Block4 : fourCells 0 15195 16 4 = fast07Blocks16 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell16Block5 : fourCells 0 15195 16 5 = fast07Blocks16 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell16Block6 : fourCells 0 15195 16 6 = fast07Blocks16 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell16Block7 : fourCells 0 15195 16 7 = fast07Blocks16 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell16Block8 : fourCells 0 15195 16 8 = fast07Blocks16 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell16Block9 : fourCells 0 15195 16 9 = fast07Blocks16 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell16Block10 : fourCells 0 15195 16 10 = fast07Blocks16 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell16Block11 : fourCells 0 15195 16 11 = fast07Blocks16 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell16 : weightedShellBall 0 15195 16 = fast07Shells 16 := by
  apply shell_from_blocks 0 15195 16 fast07Blocks16 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast07Shell16Block0
  · exact fast07Shell16Block1
  · exact fast07Shell16Block2
  · exact fast07Shell16Block3
  · exact fast07Shell16Block4
  · exact fast07Shell16Block5
  · exact fast07Shell16Block6
  · exact fast07Shell16Block7
  · exact fast07Shell16Block8
  · exact fast07Shell16Block9
  · exact fast07Shell16Block10
  · exact fast07Shell16Block11

private def fast07Blocks17 : Fin 12 → Ball := ![⟨191778936699195000697724349805334027429594,55191531228241235101934254960827217738869,105⟩,⟨935608849763638461212322897304,62361072957333166763894181761,107⟩,⟨-1155631700148282606,-3473127732358049419,2907⟩,⟨0,0,3195⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell17Block0 : fourCells 0 15195 17 0 = fast07Blocks17 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell17Block1 : fourCells 0 15195 17 1 = fast07Blocks17 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell17Block2 : fourCells 0 15195 17 2 = fast07Blocks17 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell17Block3 : fourCells 0 15195 17 3 = fast07Blocks17 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell17Block4 : fourCells 0 15195 17 4 = fast07Blocks17 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell17Block5 : fourCells 0 15195 17 5 = fast07Blocks17 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell17Block6 : fourCells 0 15195 17 6 = fast07Blocks17 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell17Block7 : fourCells 0 15195 17 7 = fast07Blocks17 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell17Block8 : fourCells 0 15195 17 8 = fast07Blocks17 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell17Block9 : fourCells 0 15195 17 9 = fast07Blocks17 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell17Block10 : fourCells 0 15195 17 10 = fast07Blocks17 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell17Block11 : fourCells 0 15195 17 11 = fast07Blocks17 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell17 : weightedShellBall 0 15195 17 = fast07Shells 17 := by
  apply shell_from_blocks 0 15195 17 fast07Blocks17 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast07Shell17Block0
  · exact fast07Shell17Block1
  · exact fast07Shell17Block2
  · exact fast07Shell17Block3
  · exact fast07Shell17Block4
  · exact fast07Shell17Block5
  · exact fast07Shell17Block6
  · exact fast07Shell17Block7
  · exact fast07Shell17Block8
  · exact fast07Shell17Block9
  · exact fast07Shell17Block10
  · exact fast07Shell17Block11

private def fast07Blocks18 : Fin 12 → Ball := ![⟨7879352673795580128380037606605027293896,2139757855397791342096194285589648835025,113⟩,⟨7949445967622886330761998806,447395851987638982137052280,116⟩,⟨-2086678292528416,-6111119486560645,4101⟩,⟨0,0,3361⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell18Block0 : fourCells 0 15195 18 0 = fast07Blocks18 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell18Block1 : fourCells 0 15195 18 1 = fast07Blocks18 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell18Block2 : fourCells 0 15195 18 2 = fast07Blocks18 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell18Block3 : fourCells 0 15195 18 3 = fast07Blocks18 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell18Block4 : fourCells 0 15195 18 4 = fast07Blocks18 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell18Block5 : fourCells 0 15195 18 5 = fast07Blocks18 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell18Block6 : fourCells 0 15195 18 6 = fast07Blocks18 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell18Block7 : fourCells 0 15195 18 7 = fast07Blocks18 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell18Block8 : fourCells 0 15195 18 8 = fast07Blocks18 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell18Block9 : fourCells 0 15195 18 9 = fast07Blocks18 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell18Block10 : fourCells 0 15195 18 10 = fast07Blocks18 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell18Block11 : fourCells 0 15195 18 11 = fast07Blocks18 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell18 : weightedShellBall 0 15195 18 = fast07Shells 18 := by
  apply shell_from_blocks 0 15195 18 fast07Blocks18 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast07Shell18Block0
  · exact fast07Shell18Block1
  · exact fast07Shell18Block2
  · exact fast07Shell18Block3
  · exact fast07Shell18Block4
  · exact fast07Shell18Block5
  · exact fast07Shell18Block6
  · exact fast07Shell18Block7
  · exact fast07Shell18Block8
  · exact fast07Shell18Block9
  · exact fast07Shell18Block10
  · exact fast07Shell18Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell19 : weightedShellBall 0 15195 19 = fast07Shells 19 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast07Blocks20 : Fin 12 → Ball := ![⟨13380514232617172093517774205776689220,3265805803743940397564903332962533938,130⟩,⟨578519488797627325828911,22336999224533147895421,134⟩,⟨-6806865591,-19097975993,8324⟩,⟨0,0,1846⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell20Block0 : fourCells 0 15195 20 0 = fast07Blocks20 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell20Block1 : fourCells 0 15195 20 1 = fast07Blocks20 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell20Block2 : fourCells 0 15195 20 2 = fast07Blocks20 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell20Block3 : fourCells 0 15195 20 3 = fast07Blocks20 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell20Block4 : fourCells 0 15195 20 4 = fast07Blocks20 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell20Block5 : fourCells 0 15195 20 5 = fast07Blocks20 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell20Block6 : fourCells 0 15195 20 6 = fast07Blocks20 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell20Block7 : fourCells 0 15195 20 7 = fast07Blocks20 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell20Block8 : fourCells 0 15195 20 8 = fast07Blocks20 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell20Block9 : fourCells 0 15195 20 9 = fast07Blocks20 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell20Block10 : fourCells 0 15195 20 10 = fast07Blocks20 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell20Block11 : fourCells 0 15195 20 11 = fast07Blocks20 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell20 : weightedShellBall 0 15195 20 = fast07Shells 20 := by
  apply shell_from_blocks 0 15195 20 fast07Blocks20 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast07Shell20Block0
  · exact fast07Shell20Block1
  · exact fast07Shell20Block2
  · exact fast07Shell20Block3
  · exact fast07Shell20Block4
  · exact fast07Shell20Block5
  · exact fast07Shell20Block6
  · exact fast07Shell20Block7
  · exact fast07Shell20Block8
  · exact fast07Shell20Block9
  · exact fast07Shell20Block10
  · exact fast07Shell20Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell21 : weightedShellBall 0 15195 21 = fast07Shells 21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell22 : weightedShellBall 0 15195 22 = fast07Shells 22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell23 : weightedShellBall 0 15195 23 = fast07Shells 23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell24 : weightedShellBall 0 15195 24 = fast07Shells 24 := by decide +kernel

private def fast07Blocks25 : Fin 12 → Ball := ![⟨1638285773594576407308165277092,319172025431448048727081363099,212⟩,⟨27132342339881,181391352119,217⟩,⟨0,0,39404⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell25Block0 : fourCells 0 15195 25 0 = fast07Blocks25 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell25Block1 : fourCells 0 15195 25 1 = fast07Blocks25 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell25Block2 : fourCells 0 15195 25 2 = fast07Blocks25 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell25Block3 : fourCells 0 15195 25 3 = fast07Blocks25 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell25Block4 : fourCells 0 15195 25 4 = fast07Blocks25 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell25Block5 : fourCells 0 15195 25 5 = fast07Blocks25 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell25Block6 : fourCells 0 15195 25 6 = fast07Blocks25 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell25Block7 : fourCells 0 15195 25 7 = fast07Blocks25 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell25Block8 : fourCells 0 15195 25 8 = fast07Blocks25 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell25Block9 : fourCells 0 15195 25 9 = fast07Blocks25 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell25Block10 : fourCells 0 15195 25 10 = fast07Blocks25 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell25Block11 : fourCells 0 15195 25 11 = fast07Blocks25 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell25 : weightedShellBall 0 15195 25 = fast07Shells 25 := by
  apply shell_from_blocks 0 15195 25 fast07Blocks25 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast07Shell25Block0
  · exact fast07Shell25Block1
  · exact fast07Shell25Block2
  · exact fast07Shell25Block3
  · exact fast07Shell25Block4
  · exact fast07Shell25Block5
  · exact fast07Shell25Block6
  · exact fast07Shell25Block7
  · exact fast07Shell25Block8
  · exact fast07Shell25Block9
  · exact fast07Shell25Block10
  · exact fast07Shell25Block11

private def fast07Blocks26 : Fin 12 → Ball := ![⟨68210359101335865225078594843,12773605481410358804771610049,237⟩,⟨234396867636,412424311,244⟩,⟨0,0,38121⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell26Block0 : fourCells 0 15195 26 0 = fast07Blocks26 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell26Block1 : fourCells 0 15195 26 1 = fast07Blocks26 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell26Block2 : fourCells 0 15195 26 2 = fast07Blocks26 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell26Block3 : fourCells 0 15195 26 3 = fast07Blocks26 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell26Block4 : fourCells 0 15195 26 4 = fast07Blocks26 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell26Block5 : fourCells 0 15195 26 5 = fast07Blocks26 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell26Block6 : fourCells 0 15195 26 6 = fast07Blocks26 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell26Block7 : fourCells 0 15195 26 7 = fast07Blocks26 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell26Block8 : fourCells 0 15195 26 8 = fast07Blocks26 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell26Block9 : fourCells 0 15195 26 9 = fast07Blocks26 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell26Block10 : fourCells 0 15195 26 10 = fast07Blocks26 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell26Block11 : fourCells 0 15195 26 11 = fast07Blocks26 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell26 : weightedShellBall 0 15195 26 = fast07Shells 26 := by
  apply shell_from_blocks 0 15195 26 fast07Blocks26 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast07Shell26Block0
  · exact fast07Shell26Block1
  · exact fast07Shell26Block2
  · exact fast07Shell26Block3
  · exact fast07Shell26Block4
  · exact fast07Shell26Block5
  · exact fast07Shell26Block6
  · exact fast07Shell26Block7
  · exact fast07Shell26Block8
  · exact fast07Shell26Block9
  · exact fast07Shell26Block10
  · exact fast07Shell26Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell27 : weightedShellBall 0 15195 27 = fast07Shells 27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell28 : weightedShellBall 0 15195 28 = fast07Shells 28 := by decide +kernel

private def fast07Blocks29 : Fin 12 → Ball := ![⟨4958414693819742557713377,831830558951249958277952,352⟩,⟨152364,-1679,359⟩,⟨0,0,58484⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell29Block0 : fourCells 0 15195 29 0 = fast07Blocks29 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell29Block1 : fourCells 0 15195 29 1 = fast07Blocks29 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell29Block2 : fourCells 0 15195 29 2 = fast07Blocks29 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell29Block3 : fourCells 0 15195 29 3 = fast07Blocks29 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell29Block4 : fourCells 0 15195 29 4 = fast07Blocks29 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell29Block5 : fourCells 0 15195 29 5 = fast07Blocks29 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell29Block6 : fourCells 0 15195 29 6 = fast07Blocks29 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell29Block7 : fourCells 0 15195 29 7 = fast07Blocks29 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell29Block8 : fourCells 0 15195 29 8 = fast07Blocks29 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell29Block9 : fourCells 0 15195 29 9 = fast07Blocks29 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell29Block10 : fourCells 0 15195 29 10 = fast07Blocks29 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell29Block11 : fourCells 0 15195 29 11 = fast07Blocks29 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell29 : weightedShellBall 0 15195 29 = fast07Shells 29 := by
  apply shell_from_blocks 0 15195 29 fast07Blocks29 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast07Shell29Block0
  · exact fast07Shell29Block1
  · exact fast07Shell29Block2
  · exact fast07Shell29Block3
  · exact fast07Shell29Block4
  · exact fast07Shell29Block5
  · exact fast07Shell29Block6
  · exact fast07Shell29Block7
  · exact fast07Shell29Block8
  · exact fast07Shell29Block9
  · exact fast07Shell29Block10
  · exact fast07Shell29Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell30 : weightedShellBall 0 15195 30 = fast07Shells 30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell31 : weightedShellBall 0 15195 31 = fast07Shells 31 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast07Blocks32 : Fin 12 → Ball := ![⟨363834847149388402640,55280855672114152700,546⟩,⟨0,0,556⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell32Block0 : fourCells 0 15195 32 0 = fast07Blocks32 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell32Block1 : fourCells 0 15195 32 1 = fast07Blocks32 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell32Block2 : fourCells 0 15195 32 2 = fast07Blocks32 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell32Block3 : fourCells 0 15195 32 3 = fast07Blocks32 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell32Block4 : fourCells 0 15195 32 4 = fast07Blocks32 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell32Block5 : fourCells 0 15195 32 5 = fast07Blocks32 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell32Block6 : fourCells 0 15195 32 6 = fast07Blocks32 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell32Block7 : fourCells 0 15195 32 7 = fast07Blocks32 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell32Block8 : fourCells 0 15195 32 8 = fast07Blocks32 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell32Block9 : fourCells 0 15195 32 9 = fast07Blocks32 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell32Block10 : fourCells 0 15195 32 10 = fast07Blocks32 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell32Block11 : fourCells 0 15195 32 11 = fast07Blocks32 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell32 : weightedShellBall 0 15195 32 = fast07Shells 32 := by
  apply shell_from_blocks 0 15195 32 fast07Blocks32 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast07Shell32Block0
  · exact fast07Shell32Block1
  · exact fast07Shell32Block2
  · exact fast07Shell32Block3
  · exact fast07Shell32Block4
  · exact fast07Shell32Block5
  · exact fast07Shell32Block6
  · exact fast07Shell32Block7
  · exact fast07Shell32Block8
  · exact fast07Shell32Block9
  · exact fast07Shell32Block10
  · exact fast07Shell32Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell33 : weightedShellBall 0 15195 33 = fast07Shells 33 := by decide +kernel

private def fast07Blocks34 : Fin 12 → Ball := ![⟨640551206308160231,91568577233698174,747⟩,⟨0,0,755⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell34Block0 : fourCells 0 15195 34 0 = fast07Blocks34 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell34Block1 : fourCells 0 15195 34 1 = fast07Blocks34 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell34Block2 : fourCells 0 15195 34 2 = fast07Blocks34 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell34Block3 : fourCells 0 15195 34 3 = fast07Blocks34 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell34Block4 : fourCells 0 15195 34 4 = fast07Blocks34 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell34Block5 : fourCells 0 15195 34 5 = fast07Blocks34 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell34Block6 : fourCells 0 15195 34 6 = fast07Blocks34 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell34Block7 : fourCells 0 15195 34 7 = fast07Blocks34 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell34Block8 : fourCells 0 15195 34 8 = fast07Blocks34 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell34Block9 : fourCells 0 15195 34 9 = fast07Blocks34 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell34Block10 : fourCells 0 15195 34 10 = fast07Blocks34 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell34Block11 : fourCells 0 15195 34 11 = fast07Blocks34 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell34 : weightedShellBall 0 15195 34 = fast07Shells 34 := by
  apply shell_from_blocks 0 15195 34 fast07Blocks34 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast07Shell34Block0
  · exact fast07Shell34Block1
  · exact fast07Shell34Block2
  · exact fast07Shell34Block3
  · exact fast07Shell34Block4
  · exact fast07Shell34Block5
  · exact fast07Shell34Block6
  · exact fast07Shell34Block7
  · exact fast07Shell34Block8
  · exact fast07Shell34Block9
  · exact fast07Shell34Block10
  · exact fast07Shell34Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell35 : weightedShellBall 0 15195 35 = fast07Shells 35 := by decide +kernel

private def fast07Blocks36 : Fin 12 → Ball := ![⟨1131287253188102,152690506038823,1039⟩,⟨0,0,751⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell36Block0 : fourCells 0 15195 36 0 = fast07Blocks36 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell36Block1 : fourCells 0 15195 36 1 = fast07Blocks36 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell36Block2 : fourCells 0 15195 36 2 = fast07Blocks36 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell36Block3 : fourCells 0 15195 36 3 = fast07Blocks36 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell36Block4 : fourCells 0 15195 36 4 = fast07Blocks36 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell36Block5 : fourCells 0 15195 36 5 = fast07Blocks36 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell36Block6 : fourCells 0 15195 36 6 = fast07Blocks36 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell36Block7 : fourCells 0 15195 36 7 = fast07Blocks36 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell36Block8 : fourCells 0 15195 36 8 = fast07Blocks36 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell36Block9 : fourCells 0 15195 36 9 = fast07Blocks36 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell36Block10 : fourCells 0 15195 36 10 = fast07Blocks36 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell36Block11 : fourCells 0 15195 36 11 = fast07Blocks36 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell36 : weightedShellBall 0 15195 36 = fast07Shells 36 := by
  apply shell_from_blocks 0 15195 36 fast07Blocks36 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast07Shell36Block0
  · exact fast07Shell36Block1
  · exact fast07Shell36Block2
  · exact fast07Shell36Block3
  · exact fast07Shell36Block4
  · exact fast07Shell36Block5
  · exact fast07Shell36Block6
  · exact fast07Shell36Block7
  · exact fast07Shell36Block8
  · exact fast07Shell36Block9
  · exact fast07Shell36Block10
  · exact fast07Shell36Block11

private def fast07Blocks37 : Fin 12 → Ball := ![⟨47594144419561,6249345088989,1226⟩,⟨0,0,575⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell37Block0 : fourCells 0 15195 37 0 = fast07Blocks37 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell37Block1 : fourCells 0 15195 37 1 = fast07Blocks37 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell37Block2 : fourCells 0 15195 37 2 = fast07Blocks37 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell37Block3 : fourCells 0 15195 37 3 = fast07Blocks37 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell37Block4 : fourCells 0 15195 37 4 = fast07Blocks37 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell37Block5 : fourCells 0 15195 37 5 = fast07Blocks37 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell37Block6 : fourCells 0 15195 37 6 = fast07Blocks37 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell37Block7 : fourCells 0 15195 37 7 = fast07Blocks37 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell37Block8 : fourCells 0 15195 37 8 = fast07Blocks37 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell37Block9 : fourCells 0 15195 37 9 = fast07Blocks37 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell37Block10 : fourCells 0 15195 37 10 = fast07Blocks37 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell37Block11 : fourCells 0 15195 37 11 = fast07Blocks37 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell37 : weightedShellBall 0 15195 37 = fast07Shells 37 := by
  apply shell_from_blocks 0 15195 37 fast07Blocks37 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast07Shell37Block0
  · exact fast07Shell37Block1
  · exact fast07Shell37Block2
  · exact fast07Shell37Block3
  · exact fast07Shell37Block4
  · exact fast07Shell37Block5
  · exact fast07Shell37Block6
  · exact fast07Shell37Block7
  · exact fast07Shell37Block8
  · exact fast07Shell37Block9
  · exact fast07Shell37Block10
  · exact fast07Shell37Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell38 : weightedShellBall 0 15195 38 = fast07Shells 38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell39 : weightedShellBall 0 15195 39 = fast07Shells 39 := by decide +kernel

private def fast07Blocks40 : Fin 12 → Ball := ![⟨3557977544,431985352,2054⟩,⟨0,0,493⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell40Block0 : fourCells 0 15195 40 0 = fast07Blocks40 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell40Block1 : fourCells 0 15195 40 1 = fast07Blocks40 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell40Block2 : fourCells 0 15195 40 2 = fast07Blocks40 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell40Block3 : fourCells 0 15195 40 3 = fast07Blocks40 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell40Block4 : fourCells 0 15195 40 4 = fast07Blocks40 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell40Block5 : fourCells 0 15195 40 5 = fast07Blocks40 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell40Block6 : fourCells 0 15195 40 6 = fast07Blocks40 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell40Block7 : fourCells 0 15195 40 7 = fast07Blocks40 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell40Block8 : fourCells 0 15195 40 8 = fast07Blocks40 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell40Block9 : fourCells 0 15195 40 9 = fast07Blocks40 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell40Block10 : fourCells 0 15195 40 10 = fast07Blocks40 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell40Block11 : fourCells 0 15195 40 11 = fast07Blocks40 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell40 : weightedShellBall 0 15195 40 = fast07Shells 40 := by
  apply shell_from_blocks 0 15195 40 fast07Blocks40 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast07Shell40Block0
  · exact fast07Shell40Block1
  · exact fast07Shell40Block2
  · exact fast07Shell40Block3
  · exact fast07Shell40Block4
  · exact fast07Shell40Block5
  · exact fast07Shell40Block6
  · exact fast07Shell40Block7
  · exact fast07Shell40Block8
  · exact fast07Shell40Block9
  · exact fast07Shell40Block10
  · exact fast07Shell40Block11

private def fast07Blocks41 : Fin 12 → Ball := ![⟨150064817,17773527,2451⟩,⟨0,0,892⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell41Block0 : fourCells 0 15195 41 0 = fast07Blocks41 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell41Block1 : fourCells 0 15195 41 1 = fast07Blocks41 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell41Block2 : fourCells 0 15195 41 2 = fast07Blocks41 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell41Block3 : fourCells 0 15195 41 3 = fast07Blocks41 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell41Block4 : fourCells 0 15195 41 4 = fast07Blocks41 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell41Block5 : fourCells 0 15195 41 5 = fast07Blocks41 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell41Block6 : fourCells 0 15195 41 6 = fast07Blocks41 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell41Block7 : fourCells 0 15195 41 7 = fast07Blocks41 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell41Block8 : fourCells 0 15195 41 8 = fast07Blocks41 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell41Block9 : fourCells 0 15195 41 9 = fast07Blocks41 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell41Block10 : fourCells 0 15195 41 10 = fast07Blocks41 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell41Block11 : fourCells 0 15195 41 11 = fast07Blocks41 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell41 : weightedShellBall 0 15195 41 = fast07Shells 41 := by
  apply shell_from_blocks 0 15195 41 fast07Blocks41 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast07Shell41Block0
  · exact fast07Shell41Block1
  · exact fast07Shell41Block2
  · exact fast07Shell41Block3
  · exact fast07Shell41Block4
  · exact fast07Shell41Block5
  · exact fast07Shell41Block6
  · exact fast07Shell41Block7
  · exact fast07Shell41Block8
  · exact fast07Shell41Block9
  · exact fast07Shell41Block10
  · exact fast07Shell41Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell42 : weightedShellBall 0 15195 42 = fast07Shells 42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell43 : weightedShellBall 0 15195 43 = fast07Shells 43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell44 : weightedShellBall 0 15195 44 = fast07Shells 44 := by decide +kernel

private def fast07Blocks45 : Fin 12 → Ball := ![⟨380,52,5013⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell45Block0 : fourCells 0 15195 45 0 = fast07Blocks45 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell45Block1 : fourCells 0 15195 45 1 = fast07Blocks45 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell45Block2 : fourCells 0 15195 45 2 = fast07Blocks45 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell45Block3 : fourCells 0 15195 45 3 = fast07Blocks45 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell45Block4 : fourCells 0 15195 45 4 = fast07Blocks45 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell45Block5 : fourCells 0 15195 45 5 = fast07Blocks45 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell45Block6 : fourCells 0 15195 45 6 = fast07Blocks45 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell45Block7 : fourCells 0 15195 45 7 = fast07Blocks45 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell45Block8 : fourCells 0 15195 45 8 = fast07Blocks45 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell45Block9 : fourCells 0 15195 45 9 = fast07Blocks45 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell45Block10 : fourCells 0 15195 45 10 = fast07Blocks45 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell45Block11 : fourCells 0 15195 45 11 = fast07Blocks45 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell45 : weightedShellBall 0 15195 45 = fast07Shells 45 := by
  apply shell_from_blocks 0 15195 45 fast07Blocks45 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast07Shell45Block0
  · exact fast07Shell45Block1
  · exact fast07Shell45Block2
  · exact fast07Shell45Block3
  · exact fast07Shell45Block4
  · exact fast07Shell45Block5
  · exact fast07Shell45Block6
  · exact fast07Shell45Block7
  · exact fast07Shell45Block8
  · exact fast07Shell45Block9
  · exact fast07Shell45Block10
  · exact fast07Shell45Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell46 : weightedShellBall 0 15195 46 = fast07Shells 46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell47 : weightedShellBall 0 15195 47 = fast07Shells 47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell48 : weightedShellBall 0 15195 48 = fast07Shells 48 := by decide +kernel

private def fast07Blocks49 : Fin 12 → Ball := ![⟨0,0,8330⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell49Block0 : fourCells 0 15195 49 0 = fast07Blocks49 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell49Block1 : fourCells 0 15195 49 1 = fast07Blocks49 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell49Block2 : fourCells 0 15195 49 2 = fast07Blocks49 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell49Block3 : fourCells 0 15195 49 3 = fast07Blocks49 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell49Block4 : fourCells 0 15195 49 4 = fast07Blocks49 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell49Block5 : fourCells 0 15195 49 5 = fast07Blocks49 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell49Block6 : fourCells 0 15195 49 6 = fast07Blocks49 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell49Block7 : fourCells 0 15195 49 7 = fast07Blocks49 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell49Block8 : fourCells 0 15195 49 8 = fast07Blocks49 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell49Block9 : fourCells 0 15195 49 9 = fast07Blocks49 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell49Block10 : fourCells 0 15195 49 10 = fast07Blocks49 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell49Block11 : fourCells 0 15195 49 11 = fast07Blocks49 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell49 : weightedShellBall 0 15195 49 = fast07Shells 49 := by
  apply shell_from_blocks 0 15195 49 fast07Blocks49 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast07Shell49Block0
  · exact fast07Shell49Block1
  · exact fast07Shell49Block2
  · exact fast07Shell49Block3
  · exact fast07Shell49Block4
  · exact fast07Shell49Block5
  · exact fast07Shell49Block6
  · exact fast07Shell49Block7
  · exact fast07Shell49Block8
  · exact fast07Shell49Block9
  · exact fast07Shell49Block10
  · exact fast07Shell49Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast07Blocks50 : Fin 12 → Ball := ![⟨0,0,9419⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell50Block0 : fourCells 0 15195 50 0 = fast07Blocks50 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell50Block1 : fourCells 0 15195 50 1 = fast07Blocks50 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell50Block2 : fourCells 0 15195 50 2 = fast07Blocks50 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell50Block3 : fourCells 0 15195 50 3 = fast07Blocks50 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell50Block4 : fourCells 0 15195 50 4 = fast07Blocks50 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell50Block5 : fourCells 0 15195 50 5 = fast07Blocks50 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell50Block6 : fourCells 0 15195 50 6 = fast07Blocks50 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell50Block7 : fourCells 0 15195 50 7 = fast07Blocks50 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell50Block8 : fourCells 0 15195 50 8 = fast07Blocks50 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell50Block9 : fourCells 0 15195 50 9 = fast07Blocks50 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell50Block10 : fourCells 0 15195 50 10 = fast07Blocks50 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell50Block11 : fourCells 0 15195 50 11 = fast07Blocks50 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell50 : weightedShellBall 0 15195 50 = fast07Shells 50 := by
  apply shell_from_blocks 0 15195 50 fast07Blocks50 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast07Shell50Block0
  · exact fast07Shell50Block1
  · exact fast07Shell50Block2
  · exact fast07Shell50Block3
  · exact fast07Shell50Block4
  · exact fast07Shell50Block5
  · exact fast07Shell50Block6
  · exact fast07Shell50Block7
  · exact fast07Shell50Block8
  · exact fast07Shell50Block9
  · exact fast07Shell50Block10
  · exact fast07Shell50Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell51 : weightedShellBall 0 15195 51 = fast07Shells 51 := by decide +kernel

private def fast07Blocks52 : Fin 12 → Ball := ![⟨0,0,9139⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell52Block0 : fourCells 0 15195 52 0 = fast07Blocks52 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell52Block1 : fourCells 0 15195 52 1 = fast07Blocks52 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell52Block2 : fourCells 0 15195 52 2 = fast07Blocks52 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell52Block3 : fourCells 0 15195 52 3 = fast07Blocks52 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell52Block4 : fourCells 0 15195 52 4 = fast07Blocks52 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell52Block5 : fourCells 0 15195 52 5 = fast07Blocks52 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell52Block6 : fourCells 0 15195 52 6 = fast07Blocks52 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell52Block7 : fourCells 0 15195 52 7 = fast07Blocks52 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell52Block8 : fourCells 0 15195 52 8 = fast07Blocks52 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell52Block9 : fourCells 0 15195 52 9 = fast07Blocks52 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell52Block10 : fourCells 0 15195 52 10 = fast07Blocks52 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell52Block11 : fourCells 0 15195 52 11 = fast07Blocks52 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell52 : weightedShellBall 0 15195 52 = fast07Shells 52 := by
  apply shell_from_blocks 0 15195 52 fast07Blocks52 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast07Shell52Block0
  · exact fast07Shell52Block1
  · exact fast07Shell52Block2
  · exact fast07Shell52Block3
  · exact fast07Shell52Block4
  · exact fast07Shell52Block5
  · exact fast07Shell52Block6
  · exact fast07Shell52Block7
  · exact fast07Shell52Block8
  · exact fast07Shell52Block9
  · exact fast07Shell52Block10
  · exact fast07Shell52Block11

private def fast07Blocks53 : Fin 12 → Ball := ![⟨0,0,11027⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell53Block0 : fourCells 0 15195 53 0 = fast07Blocks53 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell53Block1 : fourCells 0 15195 53 1 = fast07Blocks53 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell53Block2 : fourCells 0 15195 53 2 = fast07Blocks53 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell53Block3 : fourCells 0 15195 53 3 = fast07Blocks53 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell53Block4 : fourCells 0 15195 53 4 = fast07Blocks53 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell53Block5 : fourCells 0 15195 53 5 = fast07Blocks53 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell53Block6 : fourCells 0 15195 53 6 = fast07Blocks53 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell53Block7 : fourCells 0 15195 53 7 = fast07Blocks53 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell53Block8 : fourCells 0 15195 53 8 = fast07Blocks53 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell53Block9 : fourCells 0 15195 53 9 = fast07Blocks53 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell53Block10 : fourCells 0 15195 53 10 = fast07Blocks53 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell53Block11 : fourCells 0 15195 53 11 = fast07Blocks53 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell53 : weightedShellBall 0 15195 53 = fast07Shells 53 := by
  apply shell_from_blocks 0 15195 53 fast07Blocks53 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast07Shell53Block0
  · exact fast07Shell53Block1
  · exact fast07Shell53Block2
  · exact fast07Shell53Block3
  · exact fast07Shell53Block4
  · exact fast07Shell53Block5
  · exact fast07Shell53Block6
  · exact fast07Shell53Block7
  · exact fast07Shell53Block8
  · exact fast07Shell53Block9
  · exact fast07Shell53Block10
  · exact fast07Shell53Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell54 : weightedShellBall 0 15195 54 = fast07Shells 54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell55 : weightedShellBall 0 15195 55 = fast07Shells 55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell56 : weightedShellBall 0 15195 56 = fast07Shells 56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell57 : weightedShellBall 0 15195 57 = fast07Shells 57 := by decide +kernel

private def fast07Blocks58 : Fin 12 → Ball := ![⟨0,0,14323⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell58Block0 : fourCells 0 15195 58 0 = fast07Blocks58 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell58Block1 : fourCells 0 15195 58 1 = fast07Blocks58 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell58Block2 : fourCells 0 15195 58 2 = fast07Blocks58 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell58Block3 : fourCells 0 15195 58 3 = fast07Blocks58 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell58Block4 : fourCells 0 15195 58 4 = fast07Blocks58 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell58Block5 : fourCells 0 15195 58 5 = fast07Blocks58 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell58Block6 : fourCells 0 15195 58 6 = fast07Blocks58 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell58Block7 : fourCells 0 15195 58 7 = fast07Blocks58 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell58Block8 : fourCells 0 15195 58 8 = fast07Blocks58 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell58Block9 : fourCells 0 15195 58 9 = fast07Blocks58 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell58Block10 : fourCells 0 15195 58 10 = fast07Blocks58 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell58Block11 : fourCells 0 15195 58 11 = fast07Blocks58 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell58 : weightedShellBall 0 15195 58 = fast07Shells 58 := by
  apply shell_from_blocks 0 15195 58 fast07Blocks58 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast07Shell58Block0
  · exact fast07Shell58Block1
  · exact fast07Shell58Block2
  · exact fast07Shell58Block3
  · exact fast07Shell58Block4
  · exact fast07Shell58Block5
  · exact fast07Shell58Block6
  · exact fast07Shell58Block7
  · exact fast07Shell58Block8
  · exact fast07Shell58Block9
  · exact fast07Shell58Block10
  · exact fast07Shell58Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell59 : weightedShellBall 0 15195 59 = fast07Shells 59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shell60 : weightedShellBall 0 15195 60 = fast07Shells 60 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast07Shells_correct : ∀ n : Fin 61, weightedShellBall 0 15195 n.val = fast07Shells n := by
  intro n
  fin_cases n
  · exact fast07Shell0
  · exact fast07Shell1
  · exact fast07Shell2
  · exact fast07Shell3
  · exact fast07Shell4
  · exact fast07Shell5
  · exact fast07Shell6
  · exact fast07Shell7
  · exact fast07Shell8
  · exact fast07Shell9
  · exact fast07Shell10
  · exact fast07Shell11
  · exact fast07Shell12
  · exact fast07Shell13
  · exact fast07Shell14
  · exact fast07Shell15
  · exact fast07Shell16
  · exact fast07Shell17
  · exact fast07Shell18
  · exact fast07Shell19
  · exact fast07Shell20
  · exact fast07Shell21
  · exact fast07Shell22
  · exact fast07Shell23
  · exact fast07Shell24
  · exact fast07Shell25
  · exact fast07Shell26
  · exact fast07Shell27
  · exact fast07Shell28
  · exact fast07Shell29
  · exact fast07Shell30
  · exact fast07Shell31
  · exact fast07Shell32
  · exact fast07Shell33
  · exact fast07Shell34
  · exact fast07Shell35
  · exact fast07Shell36
  · exact fast07Shell37
  · exact fast07Shell38
  · exact fast07Shell39
  · exact fast07Shell40
  · exact fast07Shell41
  · exact fast07Shell42
  · exact fast07Shell43
  · exact fast07Shell44
  · exact fast07Shell45
  · exact fast07Shell46
  · exact fast07Shell47
  · exact fast07Shell48
  · exact fast07Shell49
  · exact fast07Shell50
  · exact fast07Shell51
  · exact fast07Shell52
  · exact fast07Shell53
  · exact fast07Shell54
  · exact fast07Shell55
  · exact fast07Shell56
  · exact fast07Shell57
  · exact fast07Shell58
  · exact fast07Shell59
  · exact fast07Shell60

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private def endpointCert07 : endpointGuard 0 3 true := by
  have h := endpointSum_eq_table 0 15195 fast07Shells fast07Shells_correct
  unfold endpointGuard
  rw [show endpointMilli 0 3 true = 15195 by decide, h]
  decide +kernel

end A263979EndpointRuntime
theorem OMA.solution : OMA.R_oeis_a263979_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro i hlo hhi
  have h (b : Bool) : A263979Quadrature.endpointGuard 0 i b := by
    apply (A263979EndpointRuntime.endpointGuard_agrees 0 i b).mp
    have ih : i=2 ∨ i=3 := by
      have e : i.val = 2 ∨ i.val = 3 := by omega
      rcases e with e|e
      · exact Or.inl (Fin.ext e)
      · exact Or.inr (Fin.ext e)
    rcases ih with rfl|rfl <;> cases b
    · exact A263979EndpointRuntime.endpointCert04
    · exact A263979EndpointRuntime.endpointCert05
    · exact A263979EndpointRuntime.endpointCert06
    · exact A263979EndpointRuntime.endpointCert07
  simpa [A263979Hecke.thetaUpper,A263979Hecke.harmonicTheta,
    A263979Hecke.thetaGeneratorTerm,A263979Known.left,A263979Known.right,
    A263979Known.upperMillis] using A263979Quadrature.sign_at 0 i h
