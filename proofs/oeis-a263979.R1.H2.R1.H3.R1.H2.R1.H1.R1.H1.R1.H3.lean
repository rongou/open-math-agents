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

def fast08Shells : Fin 61 → Ball := ![⟨0,0,0⟩,⟨674708872060953124559608195994526386744507450170264206500574200,17551390978078036941302982414377058643397318540918867266877882956,15077064⟩,⟨-684856430560177770429983178969335435965776083740416270017588592,-2912445488410181932082108528709821327117053691913959089684116096,11204928⟩,⟨0,0,0⟩,⟨10581260092362528337188790925195585136393023264538455701412416,16416715665732418115629289801592855155436634699711019065357888,7454656⟩,⟨-433557443604387335434775596948737730312246989441528414919392,-511696110672441164183370282500122263016445207305362713794272,14368928⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-151261959919522232124602214454268980622573241521475464960,-105202375456873710315026778248188601907548828978347506432,6170112⟩,⟨7849611800541003123767700568487465567543228262900875964,4813689255186826312681375329199589773602734171208536844,13486176⟩,⟨221526476853166935782691982286527803061935035200629568,121559750191547195811717130089062762195113813137163360,13281184⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-63793260691155139788874601102777917725836547264168,-26659166505976584859130957993568522775489596529776,202127688⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨4703659542301914771798452337443226449235539968,1589209799822051984610972147037283040530612224,4875264⟩,⟨243025319019397150478536531640332874980685496,77194302781127256255245360584664698117520480,8482768⟩,⟨-10063429015400539731857143956479081585737968,-3016116421176729451137699058881755543874000,10078992⟩,⟨0,0,0⟩,⟨-11846097966240204188251549724142391473152,-3190581041989542349395230082728906017664,9852416⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-2789399839479104325453539142691680,-599586920883413554217277893026428,67828332⟩,⟨257868904159741597026815324424128,53279457474821437184658631046560,140469504⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1616849660897261304170653448,299253922912387201758265608,17204256⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-1483072093871535960432640,-248598099042999094276096,4599808⟩,⟨0,0,0⟩,⟨-3285965289694629788736,-518220066156191949088,7918624⟩,⟨0,0,0⟩,⟨5842102798982776896,869885009370952128,9735552⟩,⟨410098308762011704,59404630063010248,16154464⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨12712030191616,1702655266816,9171456⟩,⟨-1818171242440,-237560626744,40283880⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-1909656,-217728,22607424⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,77802004⟩,⟨0,0,64851072⟩,⟨0,0,0⟩,⟨0,0,142145024⟩,⟨0,0,112017624⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,20564288⟩,⟨0,0,0⟩,⟨0,0,0⟩]

end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell0 : weightedShellBall 0 16762 0 = fast08Shells 0 := by decide +kernel

private def fast08Blocks1 : Fin 12 → Ball := ![⟨1095715914187751788565871359946275067438382896736515312532392696,2056066991239948326867717324538455665411859551716802570856795069,1391⟩,⟨-1904589946386368220378685671629979450171728119793693412627968304,1927658946288913640656391293535782417779854744015704758446503257,795⟩,⟨887918254479447349908676042850998664930537603790753031789096037,325131079218106983460003846421162768737859994887291899322587537,436⟩,⟨83542759009613284452348546024387553679896813942309689296842744,86624659998719758885436571472244661546608305851345602539040527,174⟩,⟨6056642490872473147145313206702918268411444543012525228942944,-7609954843842092031265796419783560373909248537013598678261819,389⟩,⟨33674628593619456091634731309314428830549906291985864146395,-23874861330403495813070337789648275997384352095567078173606,431⟩,⟨-80394377506840615473717558450218511416615207151106404832,-102520156696789026512173107187528533998326602895964822436,1466⟩,⟨-294502464271241626632498783874491341144312096056634,-850283808004040029368512485165201914649016367990946,2082⟩,⟨-4706658460674291971713840665007606830080790946,1580305986596126459872678203962921222199542242,22366⟩,⟨-112579551171682509796965443993113070,-9458403838031380218424784669778022,27480⟩,⟨-295243821699343181943480,2106048144436626114028936,1616208⟩,⟨0,0,2096048⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell1Block0 : fourCells 0 16762 1 0 = fast08Blocks1 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell1Block1 : fourCells 0 16762 1 1 = fast08Blocks1 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell1Block2 : fourCells 0 16762 1 2 = fast08Blocks1 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell1Block3 : fourCells 0 16762 1 3 = fast08Blocks1 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell1Block4 : fourCells 0 16762 1 4 = fast08Blocks1 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell1Block5 : fourCells 0 16762 1 5 = fast08Blocks1 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell1Block6 : fourCells 0 16762 1 6 = fast08Blocks1 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell1Block7 : fourCells 0 16762 1 7 = fast08Blocks1 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell1Block8 : fourCells 0 16762 1 8 = fast08Blocks1 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell1Block9 : fourCells 0 16762 1 9 = fast08Blocks1 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell1Block10 : fourCells 0 16762 1 10 = fast08Blocks1 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell1Block11 : fourCells 0 16762 1 11 = fast08Blocks1 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell1 : weightedShellBall 0 16762 1 = fast08Shells 1 := by
  apply shell_from_blocks 0 16762 1 fast08Blocks1 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast08Shell1Block0
  · exact fast08Shell1Block1
  · exact fast08Shell1Block2
  · exact fast08Shell1Block3
  · exact fast08Shell1Block4
  · exact fast08Shell1Block5
  · exact fast08Shell1Block6
  · exact fast08Shell1Block7
  · exact fast08Shell1Block8
  · exact fast08Shell1Block9
  · exact fast08Shell1Block10
  · exact fast08Shell1Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast08Blocks2 : Fin 12 → Ball := ![⟨44899610334736586352081024214036537717034679088237654463455109,161012212759681066640858714499216548594359450290090855623039656,105⟩,⟨-3820227874639395176455211769432966806683132587183129707283316,20928607656729865262045246612560787373708116477516261191339054,76⟩,⟨1717237145953520106004511456095047461541622402129915509940448,84672474385627751036706469083122914695856773538387918985317,150⟩,⟨6900876800989464138783713101848471529863944966420545956794,2372251004757287230360225460736834572920889287977036608732,158⟩,⟨6427067709798622715346392678590406701068744145813615631,-22116034966712939076915050510443046600212284922633988848,462⟩,⟨91700819805695686566499332474215975174315763385761,-129978960354949334742302097161756488455999351605873,532⟩,⟨-712323569950922814791265998512904585834830474,-512745218495025952716591948459507408259260809,3604⟩,⟨-10253365226844129300851461171183396,-17138597515895010407496039041056809,5237⟩,⟨-332816844537258506957270,174826881933330621196836,320140⟩,⟨0,0,369844⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell2Block0 : fourCells 0 16762 2 0 = fast08Blocks2 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell2Block1 : fourCells 0 16762 2 1 = fast08Blocks2 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell2Block2 : fourCells 0 16762 2 2 = fast08Blocks2 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell2Block3 : fourCells 0 16762 2 3 = fast08Blocks2 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell2Block4 : fourCells 0 16762 2 4 = fast08Blocks2 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell2Block5 : fourCells 0 16762 2 5 = fast08Blocks2 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell2Block6 : fourCells 0 16762 2 6 = fast08Blocks2 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell2Block7 : fourCells 0 16762 2 7 = fast08Blocks2 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell2Block8 : fourCells 0 16762 2 8 = fast08Blocks2 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell2Block9 : fourCells 0 16762 2 9 = fast08Blocks2 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell2Block10 : fourCells 0 16762 2 10 = fast08Blocks2 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell2Block11 : fourCells 0 16762 2 11 = fast08Blocks2 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell2 : weightedShellBall 0 16762 2 = fast08Shells 2 := by
  apply shell_from_blocks 0 16762 2 fast08Blocks2 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast08Shell2Block0
  · exact fast08Shell2Block1
  · exact fast08Shell2Block2
  · exact fast08Shell2Block3
  · exact fast08Shell2Block4
  · exact fast08Shell2Block5
  · exact fast08Shell2Block6
  · exact fast08Shell2Block7
  · exact fast08Shell2Block8
  · exact fast08Shell2Block9
  · exact fast08Shell2Block10
  · exact fast08Shell2Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell3 : weightedShellBall 0 16762 3 = fast08Shells 3 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast08Blocks4 : Fin 12 → Ball := ![⟨164957187841967571879556240098979592658750985349582987258471,255277109303412825784470935983753669743450136340582879502644,72⟩,⟨371162989769296370160436000799895628749513121077476437628,1235431257861286891247329755891798395623198441357422788421,72⟩,⟨3838083308625397725878019897592556226402787297522662361,-1358283964567531819995421877916867757214779921544213518,164⟩,⟨28119011474330957685392776971731158912013287214112,-240356934862463411165416622537154947843982283642,178⟩,⟨146801344998038016798256322743786831940742,-155152328150516983038241658097956233730012915,953⟩,⟨1403073143201852839618005741247899,-3239730734573672285353751874571995,1118⟩,⟨-59426234023350476426644,-29751164561204498312778,47234⟩,⟨0,0,66688⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell4Block0 : fourCells 0 16762 4 0 = fast08Blocks4 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell4Block1 : fourCells 0 16762 4 1 = fast08Blocks4 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell4Block2 : fourCells 0 16762 4 2 = fast08Blocks4 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell4Block3 : fourCells 0 16762 4 3 = fast08Blocks4 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell4Block4 : fourCells 0 16762 4 4 = fast08Blocks4 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell4Block5 : fourCells 0 16762 4 5 = fast08Blocks4 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell4Block6 : fourCells 0 16762 4 6 = fast08Blocks4 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell4Block7 : fourCells 0 16762 4 7 = fast08Blocks4 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell4Block8 : fourCells 0 16762 4 8 = fast08Blocks4 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell4Block9 : fourCells 0 16762 4 9 = fast08Blocks4 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell4Block10 : fourCells 0 16762 4 10 = fast08Blocks4 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell4Block11 : fourCells 0 16762 4 11 = fast08Blocks4 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell4 : weightedShellBall 0 16762 4 = fast08Shells 4 := by
  apply shell_from_blocks 0 16762 4 fast08Blocks4 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast08Shell4Block0
  · exact fast08Shell4Block1
  · exact fast08Shell4Block2
  · exact fast08Shell4Block3
  · exact fast08Shell4Block4
  · exact fast08Shell4Block5
  · exact fast08Shell4Block6
  · exact fast08Shell4Block7
  · exact fast08Shell4Block8
  · exact fast08Shell4Block9
  · exact fast08Shell4Block10
  · exact fast08Shell4Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast08Blocks5 : Fin 12 → Ball := ![⟨7738049305821187993269723917678149879888161953149065502339,9128286687365462820525309441438162971071869019886241821950,72⟩,⟨4042144212134782864807135692936720928169707396585623677,9146612797634710445762492702597540175330523365061422157,74⟩,⟨5757186030190798432453755096778194911124210455178148,-2752440770171177983747633542851590249143584820998780,178⟩,⟨1849451572226542071528996942960015865431095967,-163713224160435166332090584185076457117801981,193⟩,⟨-27054389398830935638196247943866734491,-437315563838685044168701311474823520033,1597⟩,⟨6600974118259366679068153,-17256753256738153725674573,1879⟩,⟨-588485181661,-270766788128,199088⟩,⟨0,0,53507⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell5Block0 : fourCells 0 16762 5 0 = fast08Blocks5 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell5Block1 : fourCells 0 16762 5 1 = fast08Blocks5 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell5Block2 : fourCells 0 16762 5 2 = fast08Blocks5 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell5Block3 : fourCells 0 16762 5 3 = fast08Blocks5 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell5Block4 : fourCells 0 16762 5 4 = fast08Blocks5 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell5Block5 : fourCells 0 16762 5 5 = fast08Blocks5 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell5Block6 : fourCells 0 16762 5 6 = fast08Blocks5 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell5Block7 : fourCells 0 16762 5 7 = fast08Blocks5 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell5Block8 : fourCells 0 16762 5 8 = fast08Blocks5 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell5Block9 : fourCells 0 16762 5 9 = fast08Blocks5 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell5Block10 : fourCells 0 16762 5 10 = fast08Blocks5 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell5Block11 : fourCells 0 16762 5 11 = fast08Blocks5 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell5 : weightedShellBall 0 16762 5 = fast08Shells 5 := by
  apply shell_from_blocks 0 16762 5 fast08Blocks5 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast08Shell5Block0
  · exact fast08Shell5Block1
  · exact fast08Shell5Block2
  · exact fast08Shell5Block3
  · exact fast08Shell5Block4
  · exact fast08Shell5Block5
  · exact fast08Shell5Block6
  · exact fast08Shell5Block7
  · exact fast08Shell5Block8
  · exact fast08Shell5Block9
  · exact fast08Shell5Block10
  · exact fast08Shell5Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell6 : weightedShellBall 0 16762 6 = fast08Shells 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell7 : weightedShellBall 0 16762 7 = fast08Shells 7 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast08Blocks8 : Fin 12 → Ball := ![⟨590864096246532773383919715143938737010048063712470522,410942766882093852265626466052190827801364510559198787,76⟩,⟨2934666810552487020836289812210319644720507015291,4012262300214130446656326265091609875570199427841,78⟩,⟨22290393365177008792398649068917324382703912,-15981135477867067688039911542450106321570245,259⟩,⟨609839985840466922771526124830974,-132702158417681333592848897721940,290⟩,⟨-1857764454910033757164,-11600333834512342664496,10895⟩,⟨0,0,12504⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell8Block0 : fourCells 0 16762 8 0 = fast08Blocks8 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell8Block1 : fourCells 0 16762 8 1 = fast08Blocks8 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell8Block2 : fourCells 0 16762 8 2 = fast08Blocks8 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell8Block3 : fourCells 0 16762 8 3 = fast08Blocks8 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell8Block4 : fourCells 0 16762 8 4 = fast08Blocks8 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell8Block5 : fourCells 0 16762 8 5 = fast08Blocks8 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell8Block6 : fourCells 0 16762 8 6 = fast08Blocks8 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell8Block7 : fourCells 0 16762 8 7 = fast08Blocks8 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell8Block8 : fourCells 0 16762 8 8 = fast08Blocks8 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell8Block9 : fourCells 0 16762 8 9 = fast08Blocks8 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell8Block10 : fourCells 0 16762 8 10 = fast08Blocks8 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell8Block11 : fourCells 0 16762 8 11 = fast08Blocks8 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell8 : weightedShellBall 0 16762 8 = fast08Shells 8 := by
  apply shell_from_blocks 0 16762 8 fast08Blocks8 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast08Shell8Block0
  · exact fast08Shell8Block1
  · exact fast08Shell8Block2
  · exact fast08Shell8Block3
  · exact fast08Shell8Block4
  · exact fast08Shell8Block5
  · exact fast08Shell8Block6
  · exact fast08Shell8Block7
  · exact fast08Shell8Block8
  · exact fast08Shell8Block9
  · exact fast08Shell8Block10
  · exact fast08Shell8Block11

private def fast08Blocks9 : Fin 12 → Ball := ![⟨24227171772097009638687302088687071294490128564403938,14857034212595499633157623103478732141288588880609803,76⟩,⟨25143116680160370564355592076014777441337169556,31389860969980129951076871612726537718861557960,81⟩,⟨36319842200425021722620412678904384446513,-27993339579615038001190423285327434529230,308⟩,⟨43621922508727510298395858166,-10595436840292593276057835982,351⟩,⟨-6422117549468062,-35889882733726820,22078⟩,⟨0,0,18730⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell9Block0 : fourCells 0 16762 9 0 = fast08Blocks9 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell9Block1 : fourCells 0 16762 9 1 = fast08Blocks9 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell9Block2 : fourCells 0 16762 9 2 = fast08Blocks9 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell9Block3 : fourCells 0 16762 9 3 = fast08Blocks9 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell9Block4 : fourCells 0 16762 9 4 = fast08Blocks9 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell9Block5 : fourCells 0 16762 9 5 = fast08Blocks9 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell9Block6 : fourCells 0 16762 9 6 = fast08Blocks9 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell9Block7 : fourCells 0 16762 9 7 = fast08Blocks9 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell9Block8 : fourCells 0 16762 9 8 = fast08Blocks9 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell9Block9 : fourCells 0 16762 9 9 = fast08Blocks9 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell9Block10 : fourCells 0 16762 9 10 = fast08Blocks9 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell9Block11 : fourCells 0 16762 9 11 = fast08Blocks9 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell9 : weightedShellBall 0 16762 9 = fast08Shells 9 := by
  apply shell_from_blocks 0 16762 9 fast08Blocks9 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast08Shell9Block0
  · exact fast08Shell9Block1
  · exact fast08Shell9Block2
  · exact fast08Shell9Block3
  · exact fast08Shell9Block4
  · exact fast08Shell9Block5
  · exact fast08Shell9Block6
  · exact fast08Shell9Block7
  · exact fast08Shell9Block8
  · exact fast08Shell9Block9
  · exact fast08Shell9Block10
  · exact fast08Shell9Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast08Blocks10 : Fin 12 → Ball := ![⟨988957271697177112033857223360476223103994495329393,542677207571332706997333419739699677393265119981874,80⟩,⟨214254400999006137772564176888602473662852288,248640980548389019991592666771988680447976519,82⟩,⟨59995132737064696117173673488435297573,-48988369759079745485862572977043268182,380⟩,⟨3158371692575132349512873,-832136112723526586276317,436⟩,⟨-21821560745,-112415480129,45451⟩,⟨0,0,12862⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell10Block0 : fourCells 0 16762 10 0 = fast08Blocks10 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell10Block1 : fourCells 0 16762 10 1 = fast08Blocks10 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell10Block2 : fourCells 0 16762 10 2 = fast08Blocks10 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell10Block3 : fourCells 0 16762 10 3 = fast08Blocks10 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell10Block4 : fourCells 0 16762 10 4 = fast08Blocks10 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell10Block5 : fourCells 0 16762 10 5 = fast08Blocks10 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell10Block6 : fourCells 0 16762 10 6 = fast08Blocks10 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell10Block7 : fourCells 0 16762 10 7 = fast08Blocks10 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell10Block8 : fourCells 0 16762 10 8 = fast08Blocks10 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell10Block9 : fourCells 0 16762 10 9 = fast08Blocks10 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell10Block10 : fourCells 0 16762 10 10 = fast08Blocks10 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell10Block11 : fourCells 0 16762 10 11 = fast08Blocks10 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell10 : weightedShellBall 0 16762 10 = fast08Shells 10 := by
  apply shell_from_blocks 0 16762 10 fast08Blocks10 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast08Shell10Block0
  · exact fast08Shell10Block1
  · exact fast08Shell10Block2
  · exact fast08Shell10Block3
  · exact fast08Shell10Block4
  · exact fast08Shell10Block5
  · exact fast08Shell10Block6
  · exact fast08Shell10Block7
  · exact fast08Shell10Block8
  · exact fast08Shell10Block9
  · exact fast08Shell10Block10
  · exact fast08Shell10Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell11 : weightedShellBall 0 16762 11 = fast08Shells 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell12 : weightedShellBall 0 16762 12 = fast08Shells 12 := by decide +kernel

private def fast08Blocks13 : Fin 12 → Ball := ![⟨67009727484930336566368864074703713183810602485,28003326030586932279449628644334598838495231708,87⟩,⟨131829263764418654776475765701805033722,131153178131630101588026328329509595013,90⟩,⟨287778238609721693930728287491,-264933765953402394452030125778,826⟩,⟨1265417155361,-388779746605,953⟩,⟨0,0,210363⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell13Block0 : fourCells 0 16762 13 0 = fast08Blocks13 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell13Block1 : fourCells 0 16762 13 1 = fast08Blocks13 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell13Block2 : fourCells 0 16762 13 2 = fast08Blocks13 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell13Block3 : fourCells 0 16762 13 3 = fast08Blocks13 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell13Block4 : fourCells 0 16762 13 4 = fast08Blocks13 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell13Block5 : fourCells 0 16762 13 5 = fast08Blocks13 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell13Block6 : fourCells 0 16762 13 6 = fast08Blocks13 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell13Block7 : fourCells 0 16762 13 7 = fast08Blocks13 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell13Block8 : fourCells 0 16762 13 8 = fast08Blocks13 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell13Block9 : fourCells 0 16762 13 9 = fast08Blocks13 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell13Block10 : fourCells 0 16762 13 10 = fast08Blocks13 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell13Block11 : fourCells 0 16762 13 11 = fast08Blocks13 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell13 : weightedShellBall 0 16762 13 = fast08Shells 13 := by
  apply shell_from_blocks 0 16762 13 fast08Blocks13 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast08Shell13Block0
  · exact fast08Shell13Block1
  · exact fast08Shell13Block2
  · exact fast08Shell13Block3
  · exact fast08Shell13Block4
  · exact fast08Shell13Block5
  · exact fast08Shell13Block6
  · exact fast08Shell13Block7
  · exact fast08Shell13Block8
  · exact fast08Shell13Block9
  · exact fast08Shell13Block10
  · exact fast08Shell13Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell14 : weightedShellBall 0 16762 14 = fast08Shells 14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell15 : weightedShellBall 0 16762 15 = fast08Shells 15 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast08Blocks16 : Fin 12 → Ball := ![⟨4593417521697263454885099780868658770419374,1551962695064854516001253393505931401228904,99⟩,⟨81950189447852474980372509106291,73868125221862256996624478106218,103⟩,⟨1473854935369549805917,-1463163161459160066946,2118⟩,⟨0,0,2441⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell16Block0 : fourCells 0 16762 16 0 = fast08Blocks16 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell16Block1 : fourCells 0 16762 16 1 = fast08Blocks16 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell16Block2 : fourCells 0 16762 16 2 = fast08Blocks16 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell16Block3 : fourCells 0 16762 16 3 = fast08Blocks16 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell16Block4 : fourCells 0 16762 16 4 = fast08Blocks16 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell16Block5 : fourCells 0 16762 16 5 = fast08Blocks16 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell16Block6 : fourCells 0 16762 16 6 = fast08Blocks16 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell16Block7 : fourCells 0 16762 16 7 = fast08Blocks16 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell16Block8 : fourCells 0 16762 16 8 = fast08Blocks16 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell16Block9 : fourCells 0 16762 16 9 = fast08Blocks16 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell16Block10 : fourCells 0 16762 16 10 = fast08Blocks16 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell16Block11 : fourCells 0 16762 16 11 = fast08Blocks16 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell16 : weightedShellBall 0 16762 16 = fast08Shells 16 := by
  apply shell_from_blocks 0 16762 16 fast08Blocks16 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast08Shell16Block0
  · exact fast08Shell16Block1
  · exact fast08Shell16Block2
  · exact fast08Shell16Block3
  · exact fast08Shell16Block4
  · exact fast08Shell16Block5
  · exact fast08Shell16Block6
  · exact fast08Shell16Block7
  · exact fast08Shell16Block8
  · exact fast08Shell16Block9
  · exact fast08Shell16Block10
  · exact fast08Shell16Block11

private def fast08Blocks17 : Fin 12 → Ball := ![⟨188684253896345681094896292341248213869921,59933464891562925668618083979535504014054,106⟩,⟨701795984710248924835329488686,616621113407309755003099089515,111⟩,⟨2567150323968272360,-2598249550483447109,2966⟩,⟨0,0,3403⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell17Block0 : fourCells 0 16762 17 0 = fast08Blocks17 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell17Block1 : fourCells 0 16762 17 1 = fast08Blocks17 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell17Block2 : fourCells 0 16762 17 2 = fast08Blocks17 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell17Block3 : fourCells 0 16762 17 3 = fast08Blocks17 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell17Block4 : fourCells 0 16762 17 4 = fast08Blocks17 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell17Block5 : fourCells 0 16762 17 5 = fast08Blocks17 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell17Block6 : fourCells 0 16762 17 6 = fast08Blocks17 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell17Block7 : fourCells 0 16762 17 7 = fast08Blocks17 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell17Block8 : fourCells 0 16762 17 8 = fast08Blocks17 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell17Block9 : fourCells 0 16762 17 9 = fast08Blocks17 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell17Block10 : fourCells 0 16762 17 10 = fast08Blocks17 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell17Block11 : fourCells 0 16762 17 11 = fast08Blocks17 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell17 : weightedShellBall 0 16762 17 = fast08Shells 17 := by
  apply shell_from_blocks 0 16762 17 fast08Blocks17 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast08Shell17Block0
  · exact fast08Shell17Block1
  · exact fast08Shell17Block2
  · exact fast08Shell17Block3
  · exact fast08Shell17Block4
  · exact fast08Shell17Block5
  · exact fast08Shell17Block6
  · exact fast08Shell17Block7
  · exact fast08Shell17Block8
  · exact fast08Shell17Block9
  · exact fast08Shell17Block10
  · exact fast08Shell17Block11

private def fast08Blocks18 : Fin 12 → Ball := ![⟨7764991524222791223353819640528846068344,2327250324976874320712405511669589132778,111⟩,⟨6020298140885712084330149506,5170008869157027795397158128,117⟩,⟨4490349078092133,-4623661162568781,4181⟩,⟨0,0,3368⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell18Block0 : fourCells 0 16762 18 0 = fast08Blocks18 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell18Block1 : fourCells 0 16762 18 1 = fast08Blocks18 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell18Block2 : fourCells 0 16762 18 2 = fast08Blocks18 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell18Block3 : fourCells 0 16762 18 3 = fast08Blocks18 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell18Block4 : fourCells 0 16762 18 4 = fast08Blocks18 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell18Block5 : fourCells 0 16762 18 5 = fast08Blocks18 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell18Block6 : fourCells 0 16762 18 6 = fast08Blocks18 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell18Block7 : fourCells 0 16762 18 7 = fast08Blocks18 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell18Block8 : fourCells 0 16762 18 8 = fast08Blocks18 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell18Block9 : fourCells 0 16762 18 9 = fast08Blocks18 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell18Block10 : fourCells 0 16762 18 10 = fast08Blocks18 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell18Block11 : fourCells 0 16762 18 11 = fast08Blocks18 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell18 : weightedShellBall 0 16762 18 = fast08Shells 18 := by
  apply shell_from_blocks 0 16762 18 fast08Blocks18 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast08Shell18Block0
  · exact fast08Shell18Block1
  · exact fast08Shell18Block2
  · exact fast08Shell18Block3
  · exact fast08Shell18Block4
  · exact fast08Shell18Block5
  · exact fast08Shell18Block6
  · exact fast08Shell18Block7
  · exact fast08Shell18Block8
  · exact fast08Shell18Block9
  · exact fast08Shell18Block10
  · exact fast08Shell18Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell19 : weightedShellBall 0 16762 19 = fast08Shells 19 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast08Blocks20 : Fin 12 → Ball := ![⟨13221091480178354096889554433799881006,3560916341505818035166895205853350722,129⟩,⟨445220355478726577314509,367622640281240491046169,136⟩,⟨13888866397,-14727314282,8513⟩,⟨0,0,2218⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell20Block0 : fourCells 0 16762 20 0 = fast08Blocks20 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell20Block1 : fourCells 0 16762 20 1 = fast08Blocks20 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell20Block2 : fourCells 0 16762 20 2 = fast08Blocks20 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell20Block3 : fourCells 0 16762 20 3 = fast08Blocks20 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell20Block4 : fourCells 0 16762 20 4 = fast08Blocks20 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell20Block5 : fourCells 0 16762 20 5 = fast08Blocks20 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell20Block6 : fourCells 0 16762 20 6 = fast08Blocks20 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell20Block7 : fourCells 0 16762 20 7 = fast08Blocks20 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell20Block8 : fourCells 0 16762 20 8 = fast08Blocks20 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell20Block9 : fourCells 0 16762 20 9 = fast08Blocks20 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell20Block10 : fourCells 0 16762 20 10 = fast08Blocks20 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell20Block11 : fourCells 0 16762 20 11 = fast08Blocks20 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell20 : weightedShellBall 0 16762 20 = fast08Shells 20 := by
  apply shell_from_blocks 0 16762 20 fast08Blocks20 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast08Shell20Block0
  · exact fast08Shell20Block1
  · exact fast08Shell20Block2
  · exact fast08Shell20Block3
  · exact fast08Shell20Block4
  · exact fast08Shell20Block5
  · exact fast08Shell20Block6
  · exact fast08Shell20Block7
  · exact fast08Shell20Block8
  · exact fast08Shell20Block9
  · exact fast08Shell20Block10
  · exact fast08Shell20Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell21 : weightedShellBall 0 16762 21 = fast08Shells 21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell22 : weightedShellBall 0 16762 22 = fast08Shells 22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell23 : weightedShellBall 0 16762 23 = fast08Shells 23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell24 : weightedShellBall 0 16762 24 = fast08Shells 24 := by decide +kernel

private def fast08Blocks25 : Fin 12 → Ball := ![⟨1625524381980830005011006274830,349409627554436786653949355913,209⟩,⟨21477070148650,16502972493170,224⟩,⟨0,0,39094⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell25Block0 : fourCells 0 16762 25 0 = fast08Blocks25 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell25Block1 : fourCells 0 16762 25 1 = fast08Blocks25 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell25Block2 : fourCells 0 16762 25 2 = fast08Blocks25 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell25Block3 : fourCells 0 16762 25 3 = fast08Blocks25 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell25Block4 : fourCells 0 16762 25 4 = fast08Blocks25 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell25Block5 : fourCells 0 16762 25 5 = fast08Blocks25 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell25Block6 : fourCells 0 16762 25 6 = fast08Blocks25 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell25Block7 : fourCells 0 16762 25 7 = fast08Blocks25 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell25Block8 : fourCells 0 16762 25 8 = fast08Blocks25 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell25Block9 : fourCells 0 16762 25 9 = fast08Blocks25 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell25Block10 : fourCells 0 16762 25 10 = fast08Blocks25 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell25Block11 : fourCells 0 16762 25 11 = fast08Blocks25 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell25 : weightedShellBall 0 16762 25 = fast08Shells 25 := by
  apply shell_from_blocks 0 16762 25 fast08Blocks25 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast08Shell25Block0
  · exact fast08Shell25Block1
  · exact fast08Shell25Block2
  · exact fast08Shell25Block3
  · exact fast08Shell25Block4
  · exact fast08Shell25Block5
  · exact fast08Shell25Block6
  · exact fast08Shell25Block7
  · exact fast08Shell25Block8
  · exact fast08Shell25Block9
  · exact fast08Shell25Block10
  · exact fast08Shell25Block11

private def fast08Blocks26 : Fin 12 → Ball := ![⟨67717674411696847772391821955,13991454168808150379603398958,236⟩,⟨186330689711,141577964237,254⟩,⟨0,0,36398⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell26Block0 : fourCells 0 16762 26 0 = fast08Blocks26 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell26Block1 : fourCells 0 16762 26 1 = fast08Blocks26 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell26Block2 : fourCells 0 16762 26 2 = fast08Blocks26 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell26Block3 : fourCells 0 16762 26 3 = fast08Blocks26 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell26Block4 : fourCells 0 16762 26 4 = fast08Blocks26 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell26Block5 : fourCells 0 16762 26 5 = fast08Blocks26 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell26Block6 : fourCells 0 16762 26 6 = fast08Blocks26 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell26Block7 : fourCells 0 16762 26 7 = fast08Blocks26 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell26Block8 : fourCells 0 16762 26 8 = fast08Blocks26 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell26Block9 : fourCells 0 16762 26 9 = fast08Blocks26 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell26Block10 : fourCells 0 16762 26 10 = fast08Blocks26 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell26Block11 : fourCells 0 16762 26 11 = fast08Blocks26 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell26 : weightedShellBall 0 16762 26 = fast08Shells 26 := by
  apply shell_from_blocks 0 16762 26 fast08Blocks26 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast08Shell26Block0
  · exact fast08Shell26Block1
  · exact fast08Shell26Block2
  · exact fast08Shell26Block3
  · exact fast08Shell26Block4
  · exact fast08Shell26Block5
  · exact fast08Shell26Block6
  · exact fast08Shell26Block7
  · exact fast08Shell26Block8
  · exact fast08Shell26Block9
  · exact fast08Shell26Block10
  · exact fast08Shell26Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell27 : weightedShellBall 0 16762 27 = fast08Shells 27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell28 : weightedShellBall 0 16762 28 = fast08Shells 28 := by decide +kernel

private def fast08Blocks29 : Fin 12 → Ball := ![⟨4929419697857503976007595,912359521074351224782408,350⟩,⟨122446,90353,375⟩,⟨0,0,51727⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell29Block0 : fourCells 0 16762 29 0 = fast08Blocks29 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell29Block1 : fourCells 0 16762 29 1 = fast08Blocks29 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell29Block2 : fourCells 0 16762 29 2 = fast08Blocks29 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell29Block3 : fourCells 0 16762 29 3 = fast08Blocks29 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell29Block4 : fourCells 0 16762 29 4 = fast08Blocks29 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell29Block5 : fourCells 0 16762 29 5 = fast08Blocks29 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell29Block6 : fourCells 0 16762 29 6 = fast08Blocks29 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell29Block7 : fourCells 0 16762 29 7 = fast08Blocks29 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell29Block8 : fourCells 0 16762 29 8 = fast08Blocks29 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell29Block9 : fourCells 0 16762 29 9 = fast08Blocks29 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell29Block10 : fourCells 0 16762 29 10 = fast08Blocks29 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell29Block11 : fourCells 0 16762 29 11 = fast08Blocks29 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell29 : weightedShellBall 0 16762 29 = fast08Shells 29 := by
  apply shell_from_blocks 0 16762 29 fast08Blocks29 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast08Shell29Block0
  · exact fast08Shell29Block1
  · exact fast08Shell29Block2
  · exact fast08Shell29Block3
  · exact fast08Shell29Block4
  · exact fast08Shell29Block5
  · exact fast08Shell29Block6
  · exact fast08Shell29Block7
  · exact fast08Shell29Block8
  · exact fast08Shell29Block9
  · exact fast08Shell29Block10
  · exact fast08Shell29Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell30 : weightedShellBall 0 16762 30 = fast08Shells 30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell31 : weightedShellBall 0 16762 31 = fast08Shells 31 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast08Blocks32 : Fin 12 → Ball := ![⟨362078147917855459090,60692895274169700751,542⟩,⟨0,0,581⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell32Block0 : fourCells 0 16762 32 0 = fast08Blocks32 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell32Block1 : fourCells 0 16762 32 1 = fast08Blocks32 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell32Block2 : fourCells 0 16762 32 2 = fast08Blocks32 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell32Block3 : fourCells 0 16762 32 3 = fast08Blocks32 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell32Block4 : fourCells 0 16762 32 4 = fast08Blocks32 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell32Block5 : fourCells 0 16762 32 5 = fast08Blocks32 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell32Block6 : fourCells 0 16762 32 6 = fast08Blocks32 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell32Block7 : fourCells 0 16762 32 7 = fast08Blocks32 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell32Block8 : fourCells 0 16762 32 8 = fast08Blocks32 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell32Block9 : fourCells 0 16762 32 9 = fast08Blocks32 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell32Block10 : fourCells 0 16762 32 10 = fast08Blocks32 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell32Block11 : fourCells 0 16762 32 11 = fast08Blocks32 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell32 : weightedShellBall 0 16762 32 = fast08Shells 32 := by
  apply shell_from_blocks 0 16762 32 fast08Blocks32 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast08Shell32Block0
  · exact fast08Shell32Block1
  · exact fast08Shell32Block2
  · exact fast08Shell32Block3
  · exact fast08Shell32Block4
  · exact fast08Shell32Block5
  · exact fast08Shell32Block6
  · exact fast08Shell32Block7
  · exact fast08Shell32Block8
  · exact fast08Shell32Block9
  · exact fast08Shell32Block10
  · exact fast08Shell32Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell33 : weightedShellBall 0 16762 33 = fast08Shells 33 := by decide +kernel

private def fast08Blocks34 : Fin 12 → Ball := ![⟨637803821757498018,100586192965099369,745⟩,⟨0,0,792⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell34Block0 : fourCells 0 16762 34 0 = fast08Blocks34 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell34Block1 : fourCells 0 16762 34 1 = fast08Blocks34 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell34Block2 : fourCells 0 16762 34 2 = fast08Blocks34 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell34Block3 : fourCells 0 16762 34 3 = fast08Blocks34 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell34Block4 : fourCells 0 16762 34 4 = fast08Blocks34 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell34Block5 : fourCells 0 16762 34 5 = fast08Blocks34 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell34Block6 : fourCells 0 16762 34 6 = fast08Blocks34 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell34Block7 : fourCells 0 16762 34 7 = fast08Blocks34 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell34Block8 : fourCells 0 16762 34 8 = fast08Blocks34 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell34Block9 : fourCells 0 16762 34 9 = fast08Blocks34 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell34Block10 : fourCells 0 16762 34 10 = fast08Blocks34 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell34Block11 : fourCells 0 16762 34 11 = fast08Blocks34 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell34 : weightedShellBall 0 16762 34 = fast08Shells 34 := by
  apply shell_from_blocks 0 16762 34 fast08Blocks34 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast08Shell34Block0
  · exact fast08Shell34Block1
  · exact fast08Shell34Block2
  · exact fast08Shell34Block3
  · exact fast08Shell34Block4
  · exact fast08Shell34Block5
  · exact fast08Shell34Block6
  · exact fast08Shell34Block7
  · exact fast08Shell34Block8
  · exact fast08Shell34Block9
  · exact fast08Shell34Block10
  · exact fast08Shell34Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell35 : weightedShellBall 0 16762 35 = fast08Shells 35 := by decide +kernel

private def fast08Blocks36 : Fin 12 → Ball := ![⟨1126948842396369,167801892239767,1029⟩,⟨0,0,849⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell36Block0 : fourCells 0 16762 36 0 = fast08Blocks36 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell36Block1 : fourCells 0 16762 36 1 = fast08Blocks36 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell36Block2 : fourCells 0 16762 36 2 = fast08Blocks36 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell36Block3 : fourCells 0 16762 36 3 = fast08Blocks36 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell36Block4 : fourCells 0 16762 36 4 = fast08Blocks36 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell36Block5 : fourCells 0 16762 36 5 = fast08Blocks36 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell36Block6 : fourCells 0 16762 36 6 = fast08Blocks36 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell36Block7 : fourCells 0 16762 36 7 = fast08Blocks36 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell36Block8 : fourCells 0 16762 36 8 = fast08Blocks36 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell36Block9 : fourCells 0 16762 36 9 = fast08Blocks36 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell36Block10 : fourCells 0 16762 36 10 = fast08Blocks36 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell36Block11 : fourCells 0 16762 36 11 = fast08Blocks36 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell36 : weightedShellBall 0 16762 36 = fast08Shells 36 := by
  apply shell_from_blocks 0 16762 36 fast08Blocks36 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast08Shell36Block0
  · exact fast08Shell36Block1
  · exact fast08Shell36Block2
  · exact fast08Shell36Block3
  · exact fast08Shell36Block4
  · exact fast08Shell36Block5
  · exact fast08Shell36Block6
  · exact fast08Shell36Block7
  · exact fast08Shell36Block8
  · exact fast08Shell36Block9
  · exact fast08Shell36Block10
  · exact fast08Shell36Block11

private def fast08Blocks37 : Fin 12 → Ball := ![⟨47421173538623,6869175539201,1217⟩,⟨0,0,651⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell37Block0 : fourCells 0 16762 37 0 = fast08Blocks37 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell37Block1 : fourCells 0 16762 37 1 = fast08Blocks37 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell37Block2 : fourCells 0 16762 37 2 = fast08Blocks37 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell37Block3 : fourCells 0 16762 37 3 = fast08Blocks37 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell37Block4 : fourCells 0 16762 37 4 = fast08Blocks37 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell37Block5 : fourCells 0 16762 37 5 = fast08Blocks37 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell37Block6 : fourCells 0 16762 37 6 = fast08Blocks37 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell37Block7 : fourCells 0 16762 37 7 = fast08Blocks37 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell37Block8 : fourCells 0 16762 37 8 = fast08Blocks37 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell37Block9 : fourCells 0 16762 37 9 = fast08Blocks37 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell37Block10 : fourCells 0 16762 37 10 = fast08Blocks37 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell37Block11 : fourCells 0 16762 37 11 = fast08Blocks37 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell37 : weightedShellBall 0 16762 37 = fast08Shells 37 := by
  apply shell_from_blocks 0 16762 37 fast08Blocks37 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast08Shell37Block0
  · exact fast08Shell37Block1
  · exact fast08Shell37Block2
  · exact fast08Shell37Block3
  · exact fast08Shell37Block4
  · exact fast08Shell37Block5
  · exact fast08Shell37Block6
  · exact fast08Shell37Block7
  · exact fast08Shell37Block8
  · exact fast08Shell37Block9
  · exact fast08Shell37Block10
  · exact fast08Shell37Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell38 : weightedShellBall 0 16762 38 = fast08Shells 38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell39 : weightedShellBall 0 16762 39 = fast08Shells 39 := by decide +kernel

private def fast08Blocks40 : Fin 12 → Ball := ![⟨3546883424,475071224,2043⟩,⟨0,0,516⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell40Block0 : fourCells 0 16762 40 0 = fast08Blocks40 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell40Block1 : fourCells 0 16762 40 1 = fast08Blocks40 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell40Block2 : fourCells 0 16762 40 2 = fast08Blocks40 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell40Block3 : fourCells 0 16762 40 3 = fast08Blocks40 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell40Block4 : fourCells 0 16762 40 4 = fast08Blocks40 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell40Block5 : fourCells 0 16762 40 5 = fast08Blocks40 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell40Block6 : fourCells 0 16762 40 6 = fast08Blocks40 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell40Block7 : fourCells 0 16762 40 7 = fast08Blocks40 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell40Block8 : fourCells 0 16762 40 8 = fast08Blocks40 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell40Block9 : fourCells 0 16762 40 9 = fast08Blocks40 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell40Block10 : fourCells 0 16762 40 10 = fast08Blocks40 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell40Block11 : fourCells 0 16762 40 11 = fast08Blocks40 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell40 : weightedShellBall 0 16762 40 = fast08Shells 40 := by
  apply shell_from_blocks 0 16762 40 fast08Blocks40 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast08Shell40Block0
  · exact fast08Shell40Block1
  · exact fast08Shell40Block2
  · exact fast08Shell40Block3
  · exact fast08Shell40Block4
  · exact fast08Shell40Block5
  · exact fast08Shell40Block6
  · exact fast08Shell40Block7
  · exact fast08Shell40Block8
  · exact fast08Shell40Block9
  · exact fast08Shell40Block10
  · exact fast08Shell40Block11

private def fast08Blocks41 : Fin 12 → Ball := ![⟨149619095,19549097,2429⟩,⟨0,0,886⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell41Block0 : fourCells 0 16762 41 0 = fast08Blocks41 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell41Block1 : fourCells 0 16762 41 1 = fast08Blocks41 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell41Block2 : fourCells 0 16762 41 2 = fast08Blocks41 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell41Block3 : fourCells 0 16762 41 3 = fast08Blocks41 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell41Block4 : fourCells 0 16762 41 4 = fast08Blocks41 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell41Block5 : fourCells 0 16762 41 5 = fast08Blocks41 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell41Block6 : fourCells 0 16762 41 6 = fast08Blocks41 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell41Block7 : fourCells 0 16762 41 7 = fast08Blocks41 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell41Block8 : fourCells 0 16762 41 8 = fast08Blocks41 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell41Block9 : fourCells 0 16762 41 9 = fast08Blocks41 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell41Block10 : fourCells 0 16762 41 10 = fast08Blocks41 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell41Block11 : fourCells 0 16762 41 11 = fast08Blocks41 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell41 : weightedShellBall 0 16762 41 = fast08Shells 41 := by
  apply shell_from_blocks 0 16762 41 fast08Blocks41 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast08Shell41Block0
  · exact fast08Shell41Block1
  · exact fast08Shell41Block2
  · exact fast08Shell41Block3
  · exact fast08Shell41Block4
  · exact fast08Shell41Block5
  · exact fast08Shell41Block6
  · exact fast08Shell41Block7
  · exact fast08Shell41Block8
  · exact fast08Shell41Block9
  · exact fast08Shell41Block10
  · exact fast08Shell41Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell42 : weightedShellBall 0 16762 42 = fast08Shells 42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell43 : weightedShellBall 0 16762 43 = fast08Shells 43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell44 : weightedShellBall 0 16762 44 = fast08Shells 44 := by decide +kernel

private def fast08Blocks45 : Fin 12 → Ball := ![⟨421,48,4984⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell45Block0 : fourCells 0 16762 45 0 = fast08Blocks45 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell45Block1 : fourCells 0 16762 45 1 = fast08Blocks45 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell45Block2 : fourCells 0 16762 45 2 = fast08Blocks45 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell45Block3 : fourCells 0 16762 45 3 = fast08Blocks45 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell45Block4 : fourCells 0 16762 45 4 = fast08Blocks45 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell45Block5 : fourCells 0 16762 45 5 = fast08Blocks45 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell45Block6 : fourCells 0 16762 45 6 = fast08Blocks45 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell45Block7 : fourCells 0 16762 45 7 = fast08Blocks45 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell45Block8 : fourCells 0 16762 45 8 = fast08Blocks45 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell45Block9 : fourCells 0 16762 45 9 = fast08Blocks45 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell45Block10 : fourCells 0 16762 45 10 = fast08Blocks45 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell45Block11 : fourCells 0 16762 45 11 = fast08Blocks45 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell45 : weightedShellBall 0 16762 45 = fast08Shells 45 := by
  apply shell_from_blocks 0 16762 45 fast08Blocks45 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast08Shell45Block0
  · exact fast08Shell45Block1
  · exact fast08Shell45Block2
  · exact fast08Shell45Block3
  · exact fast08Shell45Block4
  · exact fast08Shell45Block5
  · exact fast08Shell45Block6
  · exact fast08Shell45Block7
  · exact fast08Shell45Block8
  · exact fast08Shell45Block9
  · exact fast08Shell45Block10
  · exact fast08Shell45Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell46 : weightedShellBall 0 16762 46 = fast08Shells 46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell47 : weightedShellBall 0 16762 47 = fast08Shells 47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell48 : weightedShellBall 0 16762 48 = fast08Shells 48 := by decide +kernel

private def fast08Blocks49 : Fin 12 → Ball := ![⟨0,0,8101⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell49Block0 : fourCells 0 16762 49 0 = fast08Blocks49 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell49Block1 : fourCells 0 16762 49 1 = fast08Blocks49 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell49Block2 : fourCells 0 16762 49 2 = fast08Blocks49 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell49Block3 : fourCells 0 16762 49 3 = fast08Blocks49 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell49Block4 : fourCells 0 16762 49 4 = fast08Blocks49 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell49Block5 : fourCells 0 16762 49 5 = fast08Blocks49 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell49Block6 : fourCells 0 16762 49 6 = fast08Blocks49 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell49Block7 : fourCells 0 16762 49 7 = fast08Blocks49 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell49Block8 : fourCells 0 16762 49 8 = fast08Blocks49 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell49Block9 : fourCells 0 16762 49 9 = fast08Blocks49 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell49Block10 : fourCells 0 16762 49 10 = fast08Blocks49 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell49Block11 : fourCells 0 16762 49 11 = fast08Blocks49 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell49 : weightedShellBall 0 16762 49 = fast08Shells 49 := by
  apply shell_from_blocks 0 16762 49 fast08Blocks49 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast08Shell49Block0
  · exact fast08Shell49Block1
  · exact fast08Shell49Block2
  · exact fast08Shell49Block3
  · exact fast08Shell49Block4
  · exact fast08Shell49Block5
  · exact fast08Shell49Block6
  · exact fast08Shell49Block7
  · exact fast08Shell49Block8
  · exact fast08Shell49Block9
  · exact fast08Shell49Block10
  · exact fast08Shell49Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast08Blocks50 : Fin 12 → Ball := ![⟨0,0,9448⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell50Block0 : fourCells 0 16762 50 0 = fast08Blocks50 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell50Block1 : fourCells 0 16762 50 1 = fast08Blocks50 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell50Block2 : fourCells 0 16762 50 2 = fast08Blocks50 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell50Block3 : fourCells 0 16762 50 3 = fast08Blocks50 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell50Block4 : fourCells 0 16762 50 4 = fast08Blocks50 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell50Block5 : fourCells 0 16762 50 5 = fast08Blocks50 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell50Block6 : fourCells 0 16762 50 6 = fast08Blocks50 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell50Block7 : fourCells 0 16762 50 7 = fast08Blocks50 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell50Block8 : fourCells 0 16762 50 8 = fast08Blocks50 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell50Block9 : fourCells 0 16762 50 9 = fast08Blocks50 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell50Block10 : fourCells 0 16762 50 10 = fast08Blocks50 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell50Block11 : fourCells 0 16762 50 11 = fast08Blocks50 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell50 : weightedShellBall 0 16762 50 = fast08Shells 50 := by
  apply shell_from_blocks 0 16762 50 fast08Blocks50 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast08Shell50Block0
  · exact fast08Shell50Block1
  · exact fast08Shell50Block2
  · exact fast08Shell50Block3
  · exact fast08Shell50Block4
  · exact fast08Shell50Block5
  · exact fast08Shell50Block6
  · exact fast08Shell50Block7
  · exact fast08Shell50Block8
  · exact fast08Shell50Block9
  · exact fast08Shell50Block10
  · exact fast08Shell50Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell51 : weightedShellBall 0 16762 51 = fast08Shells 51 := by decide +kernel

private def fast08Blocks52 : Fin 12 → Ball := ![⟨0,0,9332⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell52Block0 : fourCells 0 16762 52 0 = fast08Blocks52 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell52Block1 : fourCells 0 16762 52 1 = fast08Blocks52 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell52Block2 : fourCells 0 16762 52 2 = fast08Blocks52 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell52Block3 : fourCells 0 16762 52 3 = fast08Blocks52 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell52Block4 : fourCells 0 16762 52 4 = fast08Blocks52 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell52Block5 : fourCells 0 16762 52 5 = fast08Blocks52 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell52Block6 : fourCells 0 16762 52 6 = fast08Blocks52 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell52Block7 : fourCells 0 16762 52 7 = fast08Blocks52 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell52Block8 : fourCells 0 16762 52 8 = fast08Blocks52 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell52Block9 : fourCells 0 16762 52 9 = fast08Blocks52 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell52Block10 : fourCells 0 16762 52 10 = fast08Blocks52 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell52Block11 : fourCells 0 16762 52 11 = fast08Blocks52 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell52 : weightedShellBall 0 16762 52 = fast08Shells 52 := by
  apply shell_from_blocks 0 16762 52 fast08Blocks52 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast08Shell52Block0
  · exact fast08Shell52Block1
  · exact fast08Shell52Block2
  · exact fast08Shell52Block3
  · exact fast08Shell52Block4
  · exact fast08Shell52Block5
  · exact fast08Shell52Block6
  · exact fast08Shell52Block7
  · exact fast08Shell52Block8
  · exact fast08Shell52Block9
  · exact fast08Shell52Block10
  · exact fast08Shell52Block11

private def fast08Blocks53 : Fin 12 → Ball := ![⟨0,0,11283⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell53Block0 : fourCells 0 16762 53 0 = fast08Blocks53 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell53Block1 : fourCells 0 16762 53 1 = fast08Blocks53 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell53Block2 : fourCells 0 16762 53 2 = fast08Blocks53 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell53Block3 : fourCells 0 16762 53 3 = fast08Blocks53 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell53Block4 : fourCells 0 16762 53 4 = fast08Blocks53 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell53Block5 : fourCells 0 16762 53 5 = fast08Blocks53 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell53Block6 : fourCells 0 16762 53 6 = fast08Blocks53 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell53Block7 : fourCells 0 16762 53 7 = fast08Blocks53 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell53Block8 : fourCells 0 16762 53 8 = fast08Blocks53 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell53Block9 : fourCells 0 16762 53 9 = fast08Blocks53 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell53Block10 : fourCells 0 16762 53 10 = fast08Blocks53 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell53Block11 : fourCells 0 16762 53 11 = fast08Blocks53 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell53 : weightedShellBall 0 16762 53 = fast08Shells 53 := by
  apply shell_from_blocks 0 16762 53 fast08Blocks53 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast08Shell53Block0
  · exact fast08Shell53Block1
  · exact fast08Shell53Block2
  · exact fast08Shell53Block3
  · exact fast08Shell53Block4
  · exact fast08Shell53Block5
  · exact fast08Shell53Block6
  · exact fast08Shell53Block7
  · exact fast08Shell53Block8
  · exact fast08Shell53Block9
  · exact fast08Shell53Block10
  · exact fast08Shell53Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell54 : weightedShellBall 0 16762 54 = fast08Shells 54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell55 : weightedShellBall 0 16762 55 = fast08Shells 55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell56 : weightedShellBall 0 16762 56 = fast08Shells 56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell57 : weightedShellBall 0 16762 57 = fast08Shells 57 := by decide +kernel

private def fast08Blocks58 : Fin 12 → Ball := ![⟨0,0,15674⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell58Block0 : fourCells 0 16762 58 0 = fast08Blocks58 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell58Block1 : fourCells 0 16762 58 1 = fast08Blocks58 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell58Block2 : fourCells 0 16762 58 2 = fast08Blocks58 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell58Block3 : fourCells 0 16762 58 3 = fast08Blocks58 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell58Block4 : fourCells 0 16762 58 4 = fast08Blocks58 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell58Block5 : fourCells 0 16762 58 5 = fast08Blocks58 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell58Block6 : fourCells 0 16762 58 6 = fast08Blocks58 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell58Block7 : fourCells 0 16762 58 7 = fast08Blocks58 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell58Block8 : fourCells 0 16762 58 8 = fast08Blocks58 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell58Block9 : fourCells 0 16762 58 9 = fast08Blocks58 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell58Block10 : fourCells 0 16762 58 10 = fast08Blocks58 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell58Block11 : fourCells 0 16762 58 11 = fast08Blocks58 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell58 : weightedShellBall 0 16762 58 = fast08Shells 58 := by
  apply shell_from_blocks 0 16762 58 fast08Blocks58 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast08Shell58Block0
  · exact fast08Shell58Block1
  · exact fast08Shell58Block2
  · exact fast08Shell58Block3
  · exact fast08Shell58Block4
  · exact fast08Shell58Block5
  · exact fast08Shell58Block6
  · exact fast08Shell58Block7
  · exact fast08Shell58Block8
  · exact fast08Shell58Block9
  · exact fast08Shell58Block10
  · exact fast08Shell58Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell59 : weightedShellBall 0 16762 59 = fast08Shells 59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shell60 : weightedShellBall 0 16762 60 = fast08Shells 60 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast08Shells_correct : ∀ n : Fin 61, weightedShellBall 0 16762 n.val = fast08Shells n := by
  intro n
  fin_cases n
  · exact fast08Shell0
  · exact fast08Shell1
  · exact fast08Shell2
  · exact fast08Shell3
  · exact fast08Shell4
  · exact fast08Shell5
  · exact fast08Shell6
  · exact fast08Shell7
  · exact fast08Shell8
  · exact fast08Shell9
  · exact fast08Shell10
  · exact fast08Shell11
  · exact fast08Shell12
  · exact fast08Shell13
  · exact fast08Shell14
  · exact fast08Shell15
  · exact fast08Shell16
  · exact fast08Shell17
  · exact fast08Shell18
  · exact fast08Shell19
  · exact fast08Shell20
  · exact fast08Shell21
  · exact fast08Shell22
  · exact fast08Shell23
  · exact fast08Shell24
  · exact fast08Shell25
  · exact fast08Shell26
  · exact fast08Shell27
  · exact fast08Shell28
  · exact fast08Shell29
  · exact fast08Shell30
  · exact fast08Shell31
  · exact fast08Shell32
  · exact fast08Shell33
  · exact fast08Shell34
  · exact fast08Shell35
  · exact fast08Shell36
  · exact fast08Shell37
  · exact fast08Shell38
  · exact fast08Shell39
  · exact fast08Shell40
  · exact fast08Shell41
  · exact fast08Shell42
  · exact fast08Shell43
  · exact fast08Shell44
  · exact fast08Shell45
  · exact fast08Shell46
  · exact fast08Shell47
  · exact fast08Shell48
  · exact fast08Shell49
  · exact fast08Shell50
  · exact fast08Shell51
  · exact fast08Shell52
  · exact fast08Shell53
  · exact fast08Shell54
  · exact fast08Shell55
  · exact fast08Shell56
  · exact fast08Shell57
  · exact fast08Shell58
  · exact fast08Shell59
  · exact fast08Shell60

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private def endpointCert08 : endpointGuard 0 4 false := by
  have h := endpointSum_eq_table 0 16762 fast08Shells fast08Shells_correct
  unfold endpointGuard
  rw [show endpointMilli 0 4 false = 16762 by decide, h]
  decide +kernel

end A263979EndpointRuntime
namespace A263979EndpointRuntime

def fast09Shells : Fin 61 → Ball := ![⟨0,0,0⟩,⟨674627253389244444875431319635283077084513485811032883702561208,17550322262943270444365103724281234330242413800620880556915718116,15068032⟩,⟨-684773893370698895286485793229982795574845367984142496565835856,-2912283314358692095668323315724909657943160817224547423777530240,11202672⟩,⟨0,0,0⟩,⟨10580308768573451569989217998076091802884361591660377250064896,16416324067021281005883803867744435190971989176211165269001792,7459904⟩,⟨-433525954450364192607981532942456714857568911559468176101184,-511692076074172386081794236814848061426734311450607596994872,14368760⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-151256036254947007158337738833797021875495047282615547136,-105204769085413741662813524384722769098346660216800659712,6170368⟩,⟨7849355661531483840078766959981542877977252285877737364,4813827782549079095206657207274930878478664615923568360,13486500⟩,⟨221520380729939424211381166589118167851857692423042496,121563824501517271905587682030618689131157760217873344,13281856⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-63792139632490309889455316728857632698270335944128,-26660307835441790289538474522144353976283348150664,202138160⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨4703602671827224683217768523043824225302777856,1589286068242691386395926965582351210436847616,4875264⟩,⟨243022691050356160764871272893794679393013120,77198101140008423680745674813417887779247248,8482768⟩,⟨-10063331149787770145998406076066165399471888,-3016267957892060135154340800266390900829120,10080288⟩,⟨0,0,0⟩,⟨-11846003416241460023896478969081268280832,-3190746659919081318155838168310336389632,9853312⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-2789385288134200542347094849131388,-599619637912882461514418374721268,67830048⟩,⟨257867656815747489966552618285184,53282384245648270881287552476288,140477120⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1616843329742500126570420960,299270628509617120971379120,17204584⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-1483067299139747931377664,-248612141579117587456000,4599808⟩,⟨0,0,0⟩,⟨-3285955852876900466368,-518249520844278859552,7918624⟩,⟨0,0,0⟩,⟨5842087798183230528,869934709809751680,9735552⟩,⟨410097310853457216,59408031900566808,16154464⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨12712003662848,1702753299968,9171456⟩,⟨-1818167596840,-237574370656,40283880⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-1909656,-217728,22607424⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,77802004⟩,⟨0,0,64851072⟩,⟨0,0,0⟩,⟨0,0,142145024⟩,⟨0,0,112027552⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,20564288⟩,⟨0,0,0⟩,⟨0,0,0⟩]

end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell0 : weightedShellBall 0 16763 0 = fast09Shells 0 := by decide +kernel

private def fast09Blocks1 : Fin 12 → Ball := ![⟨1096604160387437977088919405593354572319392945392643931307963018,2056325160716315918825579474838452331308611049983140145074718589,1391⟩,⟨-1905154661042302595522619920110482303281527991401381779165986269,1926465905430619860704635191631892777418037083418059336870936094,795⟩,⟨887667770644159643846182642935595708394640355819206740178151413,325702283558537515987703266423437494976388809020072473384018797,436⟩,⟨83438764051657326898462813607314859406338577941332693160638101,86712184832448252075814318357512882414989636312429029560205952,174⟩,⟨6067142355055057132680308039624514779403705037944196331340895,-7601053393587254356284466458628744011801426395917152727307665,389⟩,⟨33717128113785944755026413425890703376337162919456686620593,-23812720177053619956379860057300763241517006557984412042071,431⟩,⟨-80176517713055838167317186118762043210195481555469206738,-102687488618841240362883261381171809463231996780294903536,1470⟩,⟨-292366402661780015448212191303841684394409377716645,-851011252130276497032104231980109029762558620363757,2082⟩,⟨-4711022499124829657388572186672321614175945694,1567155165527810174109717028336152070599066154,22366⟩,⟨-112548484708273758895145949672898436,-9817547490412647195973919402497856,27474⟩,⟨-302561052563488877319936,2105005945575479197098828,1613092⟩,⟨0,0,2096908⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell1Block0 : fourCells 0 16763 1 0 = fast09Blocks1 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell1Block1 : fourCells 0 16763 1 1 = fast09Blocks1 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell1Block2 : fourCells 0 16763 1 2 = fast09Blocks1 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell1Block3 : fourCells 0 16763 1 3 = fast09Blocks1 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell1Block4 : fourCells 0 16763 1 4 = fast09Blocks1 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell1Block5 : fourCells 0 16763 1 5 = fast09Blocks1 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell1Block6 : fourCells 0 16763 1 6 = fast09Blocks1 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell1Block7 : fourCells 0 16763 1 7 = fast09Blocks1 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell1Block8 : fourCells 0 16763 1 8 = fast09Blocks1 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell1Block9 : fourCells 0 16763 1 9 = fast09Blocks1 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell1Block10 : fourCells 0 16763 1 10 = fast09Blocks1 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell1Block11 : fourCells 0 16763 1 11 = fast09Blocks1 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell1 : weightedShellBall 0 16763 1 = fast09Shells 1 := by
  apply shell_from_blocks 0 16763 1 fast09Blocks1 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast09Shell1Block0
  · exact fast09Shell1Block1
  · exact fast09Shell1Block2
  · exact fast09Shell1Block3
  · exact fast09Shell1Block4
  · exact fast09Shell1Block5
  · exact fast09Shell1Block6
  · exact fast09Shell1Block7
  · exact fast09Shell1Block8
  · exact fast09Shell1Block9
  · exact fast09Shell1Block10
  · exact fast09Shell1Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast09Blocks2 : Fin 12 → Ball := ![⟨44903378127024520798758010537439380108000534625477355621132859,161004078054391313093591710134666416819453928219240962949579888,105⟩,⟨-3829016304182438033758730198622393106882835303414412407121843,20925363376055275313990812729959440791111494547344044486372602,76⟩,⟨1717102064632269852088287675038568381124534260470615044200009,85907842520054992711428874727973407468708966679865818459826,150⟩,⟨6897989862528503799143169166954204518896464615163564669608,2379981078434756369486636306944962538441947606119590460434,158⟩,⟨6458239864932082824921539345410226828267269273249993557,-22106497010593875750353730904418484484840023380790553209,462⟩,⟨91935613678042643979001109161157302699788338671215,-129811069282229533141616490724605893685689513016838,532⟩,⟨-711242216661456432937231039554613043009387491,-514235251238817295792405021246359891405869516,3611⟩,⟨-10210498445156939116043002247848267,-17164105657684810547487282232792385,5235⟩,⟨-333301447452832118944906,173899923219465083454838,320148⟩,⟨0,0,369690⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell2Block0 : fourCells 0 16763 2 0 = fast09Blocks2 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell2Block1 : fourCells 0 16763 2 1 = fast09Blocks2 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell2Block2 : fourCells 0 16763 2 2 = fast09Blocks2 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell2Block3 : fourCells 0 16763 2 3 = fast09Blocks2 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell2Block4 : fourCells 0 16763 2 4 = fast09Blocks2 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell2Block5 : fourCells 0 16763 2 5 = fast09Blocks2 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell2Block6 : fourCells 0 16763 2 6 = fast09Blocks2 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell2Block7 : fourCells 0 16763 2 7 = fast09Blocks2 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell2Block8 : fourCells 0 16763 2 8 = fast09Blocks2 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell2Block9 : fourCells 0 16763 2 9 = fast09Blocks2 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell2Block10 : fourCells 0 16763 2 10 = fast09Blocks2 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell2Block11 : fourCells 0 16763 2 11 = fast09Blocks2 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell2 : weightedShellBall 0 16763 2 = fast09Shells 2 := by
  apply shell_from_blocks 0 16763 2 fast09Blocks2 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast09Shell2Block0
  · exact fast09Shell2Block1
  · exact fast09Shell2Block2
  · exact fast09Shell2Block3
  · exact fast09Shell2Block4
  · exact fast09Shell2Block5
  · exact fast09Shell2Block6
  · exact fast09Shell2Block7
  · exact fast09Shell2Block8
  · exact fast09Shell2Block9
  · exact fast09Shell2Block10
  · exact fast09Shell2Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell3 : weightedShellBall 0 16763 3 = fast09Shells 3 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast09Blocks4 : Fin 12 → Ball := ![⟨164942873552003517710527062618305264681884842540564511358971,255270861575987513828687924175755558271457602945602283602344,72⟩,⟨370611938468494266572348548331120137177171728145066397149,1235557457578884123839363029387494962715617788930656277579,72⟩,⟨3838990369182772841704006584996994508546812392573236865,-1355486149904980722907282344001558758640571981158041395,164⟩,⟨28118985666427780945094801996659729424005256988588,-208822103821776851797282568607080544834044258974,178⟩,⟨364712633692709680113832941412198646923719,-155151048164400310388856806745191741278599948,953⟩,⟨1408913070555368771812173466807279,-3237184580361188219820790340454704,1118⟩,⟨-59363853859786127180307,-29875203726886661196749,47331⟩,⟨0,0,66673⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell4Block0 : fourCells 0 16763 4 0 = fast09Blocks4 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell4Block1 : fourCells 0 16763 4 1 = fast09Blocks4 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell4Block2 : fourCells 0 16763 4 2 = fast09Blocks4 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell4Block3 : fourCells 0 16763 4 3 = fast09Blocks4 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell4Block4 : fourCells 0 16763 4 4 = fast09Blocks4 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell4Block5 : fourCells 0 16763 4 5 = fast09Blocks4 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell4Block6 : fourCells 0 16763 4 6 = fast09Blocks4 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell4Block7 : fourCells 0 16763 4 7 = fast09Blocks4 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell4Block8 : fourCells 0 16763 4 8 = fast09Blocks4 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell4Block9 : fourCells 0 16763 4 9 = fast09Blocks4 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell4Block10 : fourCells 0 16763 4 10 = fast09Blocks4 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell4Block11 : fourCells 0 16763 4 11 = fast09Blocks4 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell4 : weightedShellBall 0 16763 4 = fast09Shells 4 := by
  apply shell_from_blocks 0 16763 4 fast09Blocks4 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast09Shell4Block0
  · exact fast09Shell4Block1
  · exact fast09Shell4Block2
  · exact fast09Shell4Block3
  · exact fast09Shell4Block4
  · exact fast09Shell4Block5
  · exact fast09Shell4Block6
  · exact fast09Shell4Block7
  · exact fast09Shell4Block8
  · exact fast09Shell4Block9
  · exact fast09Shell4Block10
  · exact fast09Shell4Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast09Blocks5 : Fin 12 → Ball := ![⟨7737491064475085818249634109509780660003906473874435161089,9128213070609738337718394707499203176202042182674320292695,72⟩,⟨4038077336316587167796094022002970127881924756335948406,9148178979404415922904449230007987280447813947146573363,74⟩,⟨5759086108555810747515425752691156781716928668356224,-2748264474214198081082626762188956427702525108028114,178⟩,⟨1849621083648231831230398413904073238278142509,-161644688112517710087312032414432758831530061,193⟩,⟨-26441433959189157867281351210879433602,-437351327555771892217991647193120282065,1597⟩,⟨6632049966297991583090997,-17244798257795111562821145,1879⟩,⟨-587918120959,-271994258336,199470⟩,⟨0,0,53122⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell5Block0 : fourCells 0 16763 5 0 = fast09Blocks5 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell5Block1 : fourCells 0 16763 5 1 = fast09Blocks5 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell5Block2 : fourCells 0 16763 5 2 = fast09Blocks5 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell5Block3 : fourCells 0 16763 5 3 = fast09Blocks5 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell5Block4 : fourCells 0 16763 5 4 = fast09Blocks5 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell5Block5 : fourCells 0 16763 5 5 = fast09Blocks5 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell5Block6 : fourCells 0 16763 5 6 = fast09Blocks5 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell5Block7 : fourCells 0 16763 5 7 = fast09Blocks5 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell5Block8 : fourCells 0 16763 5 8 = fast09Blocks5 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell5Block9 : fourCells 0 16763 5 9 = fast09Blocks5 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell5Block10 : fourCells 0 16763 5 10 = fast09Blocks5 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell5Block11 : fourCells 0 16763 5 11 = fast09Blocks5 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell5 : weightedShellBall 0 16763 5 = fast09Shells 5 := by
  apply shell_from_blocks 0 16763 5 fast09Blocks5 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast09Shell5Block0
  · exact fast09Shell5Block1
  · exact fast09Shell5Block2
  · exact fast09Shell5Block3
  · exact fast09Shell5Block4
  · exact fast09Shell5Block5
  · exact fast09Shell5Block6
  · exact fast09Shell5Block7
  · exact fast09Shell5Block8
  · exact fast09Shell5Block9
  · exact fast09Shell5Block10
  · exact fast09Shell5Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell6 : weightedShellBall 0 16763 6 = fast09Shells 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell7 : weightedShellBall 0 16763 7 = fast09Shells 7 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast09Blocks8 : Fin 12 → Ball := ![⟨590840958679262657054900560687539160230768336267534467,410952115776786136744041998002591211088721098634729111,76⟩,⟨2932919322465830313734944594765453867665741682860,4013479076471660237826618633804312399070970666202,78⟩,⟨22301623826432511296329205184425058737727695,-15965180033782471040312039106302607882827656,259⟩,⟨609985391058327397364693640291531,-132023953078056606947816980157785,290⟩,⟨-1841565273225939519572,-11602897453103270532295,10896⟩,⟨0,0,12504⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell8Block0 : fourCells 0 16763 8 0 = fast09Blocks8 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell8Block1 : fourCells 0 16763 8 1 = fast09Blocks8 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell8Block2 : fourCells 0 16763 8 2 = fast09Blocks8 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell8Block3 : fourCells 0 16763 8 3 = fast09Blocks8 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell8Block4 : fourCells 0 16763 8 4 = fast09Blocks8 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell8Block5 : fourCells 0 16763 8 5 = fast09Blocks8 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell8Block6 : fourCells 0 16763 8 6 = fast09Blocks8 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell8Block7 : fourCells 0 16763 8 7 = fast09Blocks8 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell8Block8 : fourCells 0 16763 8 8 = fast09Blocks8 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell8Block9 : fourCells 0 16763 8 9 = fast09Blocks8 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell8Block10 : fourCells 0 16763 8 10 = fast09Blocks8 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell8Block11 : fourCells 0 16763 8 11 = fast09Blocks8 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell8 : weightedShellBall 0 16763 8 = fast09Shells 8 := by
  apply shell_from_blocks 0 16763 8 fast09Blocks8 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast09Shell8Block0
  · exact fast09Shell8Block1
  · exact fast09Shell8Block2
  · exact fast09Shell8Block3
  · exact fast09Shell8Block4
  · exact fast09Shell8Block5
  · exact fast09Shell8Block6
  · exact fast09Shell8Block7
  · exact fast09Shell8Block8
  · exact fast09Shell8Block9
  · exact fast09Shell8Block10
  · exact fast09Shell8Block11

private def fast09Blocks9 : Fin 12 → Ball := ![⟨24226381233185672238809828109326799916045458376310622,14857461755718629555614713963478416388237560651695896,76⟩,⟨25129529481570335214018933899163464058971836266,31400325014088983416124562069501361331584357784,81⟩,⟨36339524431355472690177870726890460665147,-27967424824486185269124087630345727538689,308⟩,⟨43633560057864707395643240157,-10546984538067061561467195422,351⟩,⟨-6372037137614731,-35898760918098679,22079⟩,⟨0,0,18730⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell9Block0 : fourCells 0 16763 9 0 = fast09Blocks9 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell9Block1 : fourCells 0 16763 9 1 = fast09Blocks9 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell9Block2 : fourCells 0 16763 9 2 = fast09Blocks9 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell9Block3 : fourCells 0 16763 9 3 = fast09Blocks9 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell9Block4 : fourCells 0 16763 9 4 = fast09Blocks9 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell9Block5 : fourCells 0 16763 9 5 = fast09Blocks9 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell9Block6 : fourCells 0 16763 9 6 = fast09Blocks9 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell9Block7 : fourCells 0 16763 9 7 = fast09Blocks9 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell9Block8 : fourCells 0 16763 9 8 = fast09Blocks9 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell9Block9 : fourCells 0 16763 9 9 = fast09Blocks9 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell9Block10 : fourCells 0 16763 9 10 = fast09Blocks9 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell9Block11 : fourCells 0 16763 9 11 = fast09Blocks9 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell9 : weightedShellBall 0 16763 9 = fast09Shells 9 := by
  apply shell_from_blocks 0 16763 9 fast09Blocks9 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast09Shell9Block0
  · exact fast09Shell9Block1
  · exact fast09Shell9Block2
  · exact fast09Shell9Block3
  · exact fast09Shell9Block4
  · exact fast09Shell9Block5
  · exact fast09Shell9Block6
  · exact fast09Shell9Block7
  · exact fast09Shell9Block8
  · exact fast09Shell9Block9
  · exact fast09Shell9Block10
  · exact fast09Shell9Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast09Blocks10 : Fin 12 → Ball := ![⟨988930056968378810988531222925779363495919832918527,542695396365820582908099191093873410744759024184903,80⟩,⟨214147362160380491568910107462876326301903180,248730287612347743589537162038182332559488497,82⟩,⟨60029574643127277675308005025788928242,-48945677326342165713299368064129056388,380⟩,⟨3159286829247114439360459,-828631573080532150824510,436⟩,⟨-21664793254,-112445676996,45454⟩,⟨0,0,12862⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell10Block0 : fourCells 0 16763 10 0 = fast09Blocks10 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell10Block1 : fourCells 0 16763 10 1 = fast09Blocks10 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell10Block2 : fourCells 0 16763 10 2 = fast09Blocks10 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell10Block3 : fourCells 0 16763 10 3 = fast09Blocks10 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell10Block4 : fourCells 0 16763 10 4 = fast09Blocks10 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell10Block5 : fourCells 0 16763 10 5 = fast09Blocks10 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell10Block6 : fourCells 0 16763 10 6 = fast09Blocks10 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell10Block7 : fourCells 0 16763 10 7 = fast09Blocks10 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell10Block8 : fourCells 0 16763 10 8 = fast09Blocks10 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell10Block9 : fourCells 0 16763 10 9 = fast09Blocks10 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell10Block10 : fourCells 0 16763 10 10 = fast09Blocks10 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell10Block11 : fourCells 0 16763 10 11 = fast09Blocks10 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell10 : weightedShellBall 0 16763 10 = fast09Shells 10 := by
  apply shell_from_blocks 0 16763 10 fast09Blocks10 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast09Shell10Block0
  · exact fast09Shell10Block1
  · exact fast09Shell10Block2
  · exact fast09Shell10Block3
  · exact fast09Shell10Block4
  · exact fast09Shell10Block5
  · exact fast09Shell10Block6
  · exact fast09Shell10Block7
  · exact fast09Shell10Block8
  · exact fast09Shell10Block9
  · exact fast09Shell10Block10
  · exact fast09Shell10Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell11 : weightedShellBall 0 16763 11 = fast09Shells 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell12 : weightedShellBall 0 16763 12 = fast09Shells 12 := by decide +kernel

private def fast09Blocks13 : Fin 12 → Ball := ![⟨67008549902354962633682937306557623098220984923,28004524906020666119119911319569252633245054870,87⟩,⟨131773513852990745699621077788659595122,131208105458150689494634874805265760252,90⟩,⟨287964254734217970849658976249,-264730186400186948504615994532,826⟩,⟨1265845250370,-387378698583,953⟩,⟨0,0,210374⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell13Block0 : fourCells 0 16763 13 0 = fast09Blocks13 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell13Block1 : fourCells 0 16763 13 1 = fast09Blocks13 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell13Block2 : fourCells 0 16763 13 2 = fast09Blocks13 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell13Block3 : fourCells 0 16763 13 3 = fast09Blocks13 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell13Block4 : fourCells 0 16763 13 4 = fast09Blocks13 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell13Block5 : fourCells 0 16763 13 5 = fast09Blocks13 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell13Block6 : fourCells 0 16763 13 6 = fast09Blocks13 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell13Block7 : fourCells 0 16763 13 7 = fast09Blocks13 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell13Block8 : fourCells 0 16763 13 8 = fast09Blocks13 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell13Block9 : fourCells 0 16763 13 9 = fast09Blocks13 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell13Block10 : fourCells 0 16763 13 10 = fast09Blocks13 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell13Block11 : fourCells 0 16763 13 11 = fast09Blocks13 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell13 : weightedShellBall 0 16763 13 = fast09Shells 13 := by
  apply shell_from_blocks 0 16763 13 fast09Blocks13 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast09Shell13Block0
  · exact fast09Shell13Block1
  · exact fast09Shell13Block2
  · exact fast09Shell13Block3
  · exact fast09Shell13Block4
  · exact fast09Shell13Block5
  · exact fast09Shell13Block6
  · exact fast09Shell13Block7
  · exact fast09Shell13Block8
  · exact fast09Shell13Block9
  · exact fast09Shell13Block10
  · exact fast09Shell13Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell14 : weightedShellBall 0 16763 14 = fast09Shells 14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell15 : weightedShellBall 0 16763 15 = fast09Shells 15 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast09Blocks16 : Fin 12 → Ball := ![⟨4593361984124355043664814653826153809752202,1552037175944351120930134858564119462320912,99⟩,⟨81919061038562538814509709700608,73902186098599693272771983773107,103⟩,⟨1474880644321075569434,-1462124510376592151785,2118⟩,⟨0,0,2441⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell16Block0 : fourCells 0 16763 16 0 = fast09Blocks16 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell16Block1 : fourCells 0 16763 16 1 = fast09Blocks16 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell16Block2 : fourCells 0 16763 16 2 = fast09Blocks16 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell16Block3 : fourCells 0 16763 16 3 = fast09Blocks16 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell16Block4 : fourCells 0 16763 16 4 = fast09Blocks16 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell16Block5 : fourCells 0 16763 16 5 = fast09Blocks16 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell16Block6 : fourCells 0 16763 16 6 = fast09Blocks16 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell16Block7 : fourCells 0 16763 16 7 = fast09Blocks16 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell16Block8 : fourCells 0 16763 16 8 = fast09Blocks16 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell16Block9 : fourCells 0 16763 16 9 = fast09Blocks16 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell16Block10 : fourCells 0 16763 16 10 = fast09Blocks16 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell16Block11 : fourCells 0 16763 16 11 = fast09Blocks16 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell16 : weightedShellBall 0 16763 16 = fast09Shells 16 := by
  apply shell_from_blocks 0 16763 16 fast09Blocks16 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast09Shell16Block0
  · exact fast09Shell16Block1
  · exact fast09Shell16Block2
  · exact fast09Shell16Block3
  · exact fast09Shell16Block4
  · exact fast09Shell16Block5
  · exact fast09Shell16Block6
  · exact fast09Shell16Block7
  · exact fast09Shell16Block8
  · exact fast09Shell16Block9
  · exact fast09Shell16Block10
  · exact fast09Shell16Block11

private def fast09Blocks17 : Fin 12 → Ball := ![⟨188682213547711631566841703258567177098909,59936413927961056149817347743299714714061,106⟩,⟨701536728863237781264830632441,616912546416362684488366505579,111⟩,⟨2568970878147076890,-2596442215186981094,2966⟩,⟨0,0,3403⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell17Block0 : fourCells 0 16763 17 0 = fast09Blocks17 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell17Block1 : fourCells 0 16763 17 1 = fast09Blocks17 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell17Block2 : fourCells 0 16763 17 2 = fast09Blocks17 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell17Block3 : fourCells 0 16763 17 3 = fast09Blocks17 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell17Block4 : fourCells 0 16763 17 4 = fast09Blocks17 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell17Block5 : fourCells 0 16763 17 5 = fast09Blocks17 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell17Block6 : fourCells 0 16763 17 6 = fast09Blocks17 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell17Block7 : fourCells 0 16763 17 7 = fast09Blocks17 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell17Block8 : fourCells 0 16763 17 8 = fast09Blocks17 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell17Block9 : fourCells 0 16763 17 9 = fast09Blocks17 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell17Block10 : fourCells 0 16763 17 10 = fast09Blocks17 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell17Block11 : fourCells 0 16763 17 11 = fast09Blocks17 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell17 : weightedShellBall 0 16763 17 = fast09Shells 17 := by
  apply shell_from_blocks 0 16763 17 fast09Blocks17 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast09Shell17Block0
  · exact fast09Shell17Block1
  · exact fast09Shell17Block2
  · exact fast09Shell17Block3
  · exact fast09Shell17Block4
  · exact fast09Shell17Block5
  · exact fast09Shell17Block6
  · exact fast09Shell17Block7
  · exact fast09Shell17Block8
  · exact fast09Shell17Block9
  · exact fast09Shell17Block10
  · exact fast09Shell17Block11

private def fast09Blocks18 : Fin 12 → Ball := ![⟨7764916010632693403536751915265719380223,2327367251454750437015347356835326667707,111⟩,⟨6018128869421118975770347512,5172506776586893502470420284,117⟩,⟨4493587341599018,-4620502618923771,4182⟩,⟨0,0,3368⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell18Block0 : fourCells 0 16763 18 0 = fast09Blocks18 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell18Block1 : fourCells 0 16763 18 1 = fast09Blocks18 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell18Block2 : fourCells 0 16763 18 2 = fast09Blocks18 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell18Block3 : fourCells 0 16763 18 3 = fast09Blocks18 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell18Block4 : fourCells 0 16763 18 4 = fast09Blocks18 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell18Block5 : fourCells 0 16763 18 5 = fast09Blocks18 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell18Block6 : fourCells 0 16763 18 6 = fast09Blocks18 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell18Block7 : fourCells 0 16763 18 7 = fast09Blocks18 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell18Block8 : fourCells 0 16763 18 8 = fast09Blocks18 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell18Block9 : fourCells 0 16763 18 9 = fast09Blocks18 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell18Block10 : fourCells 0 16763 18 10 = fast09Blocks18 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell18Block11 : fourCells 0 16763 18 11 = fast09Blocks18 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell18 : weightedShellBall 0 16763 18 = fast09Shells 18 := by
  apply shell_from_blocks 0 16763 18 fast09Blocks18 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast09Shell18Block0
  · exact fast09Shell18Block1
  · exact fast09Shell18Block2
  · exact fast09Shell18Block3
  · exact fast09Shell18Block4
  · exact fast09Shell18Block5
  · exact fast09Shell18Block6
  · exact fast09Shell18Block7
  · exact fast09Shell18Block8
  · exact fast09Shell18Block9
  · exact fast09Shell18Block10
  · exact fast09Shell18Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell19 : weightedShellBall 0 16763 19 = fast09Shells 19 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast09Blocks20 : Fin 12 → Ball := ![⟨13220985955626184424310556462035474783,3561101182945035449798301637958155703,129⟩,⟨445066645335230629268248,367807072053475320046894,136⟩,⟨13899172461,-14717559305,8514⟩,⟨0,0,2218⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell20Block0 : fourCells 0 16763 20 0 = fast09Blocks20 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell20Block1 : fourCells 0 16763 20 1 = fast09Blocks20 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell20Block2 : fourCells 0 16763 20 2 = fast09Blocks20 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell20Block3 : fourCells 0 16763 20 3 = fast09Blocks20 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell20Block4 : fourCells 0 16763 20 4 = fast09Blocks20 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell20Block5 : fourCells 0 16763 20 5 = fast09Blocks20 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell20Block6 : fourCells 0 16763 20 6 = fast09Blocks20 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell20Block7 : fourCells 0 16763 20 7 = fast09Blocks20 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell20Block8 : fourCells 0 16763 20 8 = fast09Blocks20 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell20Block9 : fourCells 0 16763 20 9 = fast09Blocks20 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell20Block10 : fourCells 0 16763 20 10 = fast09Blocks20 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell20Block11 : fourCells 0 16763 20 11 = fast09Blocks20 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell20 : weightedShellBall 0 16763 20 = fast09Shells 20 := by
  apply shell_from_blocks 0 16763 20 fast09Blocks20 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast09Shell20Block0
  · exact fast09Shell20Block1
  · exact fast09Shell20Block2
  · exact fast09Shell20Block3
  · exact fast09Shell20Block4
  · exact fast09Shell20Block5
  · exact fast09Shell20Block6
  · exact fast09Shell20Block7
  · exact fast09Shell20Block8
  · exact fast09Shell20Block9
  · exact fast09Shell20Block10
  · exact fast09Shell20Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell21 : weightedShellBall 0 16763 21 = fast09Shells 21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell22 : weightedShellBall 0 16763 22 = fast09Shells 22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell23 : weightedShellBall 0 16763 23 = fast09Shells 23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell24 : weightedShellBall 0 16763 24 = fast09Shells 24 := by decide +kernel

private def fast09Blocks25 : Fin 12 → Ball := ![⟨1625515902176107520690097962262,349428693422425660361364736915,209⟩,⟨21470213721381,16511839444158,224⟩,⟨0,0,39095⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell25Block0 : fourCells 0 16763 25 0 = fast09Blocks25 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell25Block1 : fourCells 0 16763 25 1 = fast09Blocks25 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell25Block2 : fourCells 0 16763 25 2 = fast09Blocks25 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell25Block3 : fourCells 0 16763 25 3 = fast09Blocks25 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell25Block4 : fourCells 0 16763 25 4 = fast09Blocks25 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell25Block5 : fourCells 0 16763 25 5 = fast09Blocks25 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell25Block6 : fourCells 0 16763 25 6 = fast09Blocks25 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell25Block7 : fourCells 0 16763 25 7 = fast09Blocks25 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell25Block8 : fourCells 0 16763 25 8 = fast09Blocks25 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell25Block9 : fourCells 0 16763 25 9 = fast09Blocks25 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell25Block10 : fourCells 0 16763 25 10 = fast09Blocks25 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell25Block11 : fourCells 0 16763 25 11 = fast09Blocks25 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell25 : weightedShellBall 0 16763 25 = fast09Shells 25 := by
  apply shell_from_blocks 0 16763 25 fast09Blocks25 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast09Shell25Block0
  · exact fast09Shell25Block1
  · exact fast09Shell25Block2
  · exact fast09Shell25Block3
  · exact fast09Shell25Block4
  · exact fast09Shell25Block5
  · exact fast09Shell25Block6
  · exact fast09Shell25Block7
  · exact fast09Shell25Block8
  · exact fast09Shell25Block9
  · exact fast09Shell25Block10
  · exact fast09Shell25Block11

private def fast09Blocks26 : Fin 12 → Ball := ![⟨67717346852874865876373193829,13992222753584104606582429035,236⟩,⟨186271926519,141654848401,254⟩,⟨0,0,36400⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell26Block0 : fourCells 0 16763 26 0 = fast09Blocks26 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell26Block1 : fourCells 0 16763 26 1 = fast09Blocks26 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell26Block2 : fourCells 0 16763 26 2 = fast09Blocks26 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell26Block3 : fourCells 0 16763 26 3 = fast09Blocks26 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell26Block4 : fourCells 0 16763 26 4 = fast09Blocks26 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell26Block5 : fourCells 0 16763 26 5 = fast09Blocks26 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell26Block6 : fourCells 0 16763 26 6 = fast09Blocks26 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell26Block7 : fourCells 0 16763 26 7 = fast09Blocks26 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell26Block8 : fourCells 0 16763 26 8 = fast09Blocks26 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell26Block9 : fourCells 0 16763 26 9 = fast09Blocks26 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell26Block10 : fourCells 0 16763 26 10 = fast09Blocks26 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell26Block11 : fourCells 0 16763 26 11 = fast09Blocks26 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell26 : weightedShellBall 0 16763 26 = fast09Shells 26 := by
  apply shell_from_blocks 0 16763 26 fast09Blocks26 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast09Shell26Block0
  · exact fast09Shell26Block1
  · exact fast09Shell26Block2
  · exact fast09Shell26Block3
  · exact fast09Shell26Block4
  · exact fast09Shell26Block5
  · exact fast09Shell26Block6
  · exact fast09Shell26Block7
  · exact fast09Shell26Block8
  · exact fast09Shell26Block9
  · exact fast09Shell26Block10
  · exact fast09Shell26Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell27 : weightedShellBall 0 16763 27 = fast09Shells 27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell28 : weightedShellBall 0 16763 28 = fast09Shells 28 := by decide +kernel

private def fast09Blocks29 : Fin 12 → Ball := ![⟨4929400395556402824787410,912410452773222929700387,350⟩,⟨122410,90403,375⟩,⟨0,0,51728⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell29Block0 : fourCells 0 16763 29 0 = fast09Blocks29 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell29Block1 : fourCells 0 16763 29 1 = fast09Blocks29 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell29Block2 : fourCells 0 16763 29 2 = fast09Blocks29 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell29Block3 : fourCells 0 16763 29 3 = fast09Blocks29 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell29Block4 : fourCells 0 16763 29 4 = fast09Blocks29 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell29Block5 : fourCells 0 16763 29 5 = fast09Blocks29 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell29Block6 : fourCells 0 16763 29 6 = fast09Blocks29 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell29Block7 : fourCells 0 16763 29 7 = fast09Blocks29 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell29Block8 : fourCells 0 16763 29 8 = fast09Blocks29 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell29Block9 : fourCells 0 16763 29 9 = fast09Blocks29 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell29Block10 : fourCells 0 16763 29 10 = fast09Blocks29 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell29Block11 : fourCells 0 16763 29 11 = fast09Blocks29 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell29 : weightedShellBall 0 16763 29 = fast09Shells 29 := by
  apply shell_from_blocks 0 16763 29 fast09Blocks29 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast09Shell29Block0
  · exact fast09Shell29Block1
  · exact fast09Shell29Block2
  · exact fast09Shell29Block3
  · exact fast09Shell29Block4
  · exact fast09Shell29Block5
  · exact fast09Shell29Block6
  · exact fast09Shell29Block7
  · exact fast09Shell29Block8
  · exact fast09Shell29Block9
  · exact fast09Shell29Block10
  · exact fast09Shell29Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell30 : weightedShellBall 0 16763 30 = fast09Shells 30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell31 : weightedShellBall 0 16763 31 = fast09Shells 31 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast09Blocks32 : Fin 12 → Ball := ![⟨362076977329040022309,60696323627714254750,542⟩,⟨0,0,581⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell32Block0 : fourCells 0 16763 32 0 = fast09Blocks32 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell32Block1 : fourCells 0 16763 32 1 = fast09Blocks32 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell32Block2 : fourCells 0 16763 32 2 = fast09Blocks32 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell32Block3 : fourCells 0 16763 32 3 = fast09Blocks32 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell32Block4 : fourCells 0 16763 32 4 = fast09Blocks32 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell32Block5 : fourCells 0 16763 32 5 = fast09Blocks32 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell32Block6 : fourCells 0 16763 32 6 = fast09Blocks32 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell32Block7 : fourCells 0 16763 32 7 = fast09Blocks32 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell32Block8 : fourCells 0 16763 32 8 = fast09Blocks32 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell32Block9 : fourCells 0 16763 32 9 = fast09Blocks32 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell32Block10 : fourCells 0 16763 32 10 = fast09Blocks32 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell32Block11 : fourCells 0 16763 32 11 = fast09Blocks32 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell32 : weightedShellBall 0 16763 32 = fast09Shells 32 := by
  apply shell_from_blocks 0 16763 32 fast09Blocks32 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast09Shell32Block0
  · exact fast09Shell32Block1
  · exact fast09Shell32Block2
  · exact fast09Shell32Block3
  · exact fast09Shell32Block4
  · exact fast09Shell32Block5
  · exact fast09Shell32Block6
  · exact fast09Shell32Block7
  · exact fast09Shell32Block8
  · exact fast09Shell32Block9
  · exact fast09Shell32Block10
  · exact fast09Shell32Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell33 : weightedShellBall 0 16763 33 = fast09Shells 33 := by decide +kernel

private def fast09Blocks34 : Fin 12 → Ball := ![⟨637801990077038134,100591910101762201,745⟩,⟨0,0,792⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell34Block0 : fourCells 0 16763 34 0 = fast09Blocks34 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell34Block1 : fourCells 0 16763 34 1 = fast09Blocks34 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell34Block2 : fourCells 0 16763 34 2 = fast09Blocks34 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell34Block3 : fourCells 0 16763 34 3 = fast09Blocks34 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell34Block4 : fourCells 0 16763 34 4 = fast09Blocks34 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell34Block5 : fourCells 0 16763 34 5 = fast09Blocks34 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell34Block6 : fourCells 0 16763 34 6 = fast09Blocks34 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell34Block7 : fourCells 0 16763 34 7 = fast09Blocks34 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell34Block8 : fourCells 0 16763 34 8 = fast09Blocks34 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell34Block9 : fourCells 0 16763 34 9 = fast09Blocks34 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell34Block10 : fourCells 0 16763 34 10 = fast09Blocks34 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell34Block11 : fourCells 0 16763 34 11 = fast09Blocks34 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell34 : weightedShellBall 0 16763 34 = fast09Shells 34 := by
  apply shell_from_blocks 0 16763 34 fast09Blocks34 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast09Shell34Block0
  · exact fast09Shell34Block1
  · exact fast09Shell34Block2
  · exact fast09Shell34Block3
  · exact fast09Shell34Block4
  · exact fast09Shell34Block5
  · exact fast09Shell34Block6
  · exact fast09Shell34Block7
  · exact fast09Shell34Block8
  · exact fast09Shell34Block9
  · exact fast09Shell34Block10
  · exact fast09Shell34Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell35 : weightedShellBall 0 16763 35 = fast09Shells 35 := by decide +kernel

private def fast09Blocks36 : Fin 12 → Ball := ![⟨1126945948723617,167811479515770,1029⟩,⟨0,0,849⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell36Block0 : fourCells 0 16763 36 0 = fast09Blocks36 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell36Block1 : fourCells 0 16763 36 1 = fast09Blocks36 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell36Block2 : fourCells 0 16763 36 2 = fast09Blocks36 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell36Block3 : fourCells 0 16763 36 3 = fast09Blocks36 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell36Block4 : fourCells 0 16763 36 4 = fast09Blocks36 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell36Block5 : fourCells 0 16763 36 5 = fast09Blocks36 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell36Block6 : fourCells 0 16763 36 6 = fast09Blocks36 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell36Block7 : fourCells 0 16763 36 7 = fast09Blocks36 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell36Block8 : fourCells 0 16763 36 8 = fast09Blocks36 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell36Block9 : fourCells 0 16763 36 9 = fast09Blocks36 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell36Block10 : fourCells 0 16763 36 10 = fast09Blocks36 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell36Block11 : fourCells 0 16763 36 11 = fast09Blocks36 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell36 : weightedShellBall 0 16763 36 = fast09Shells 36 := by
  apply shell_from_blocks 0 16763 36 fast09Blocks36 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast09Shell36Block0
  · exact fast09Shell36Block1
  · exact fast09Shell36Block2
  · exact fast09Shell36Block3
  · exact fast09Shell36Block4
  · exact fast09Shell36Block5
  · exact fast09Shell36Block6
  · exact fast09Shell36Block7
  · exact fast09Shell36Block8
  · exact fast09Shell36Block9
  · exact fast09Shell36Block10
  · exact fast09Shell36Block11

private def fast09Blocks37 : Fin 12 → Ball := ![⟨47421058146792,6869568906171,1217⟩,⟨0,0,651⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell37Block0 : fourCells 0 16763 37 0 = fast09Blocks37 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell37Block1 : fourCells 0 16763 37 1 = fast09Blocks37 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell37Block2 : fourCells 0 16763 37 2 = fast09Blocks37 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell37Block3 : fourCells 0 16763 37 3 = fast09Blocks37 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell37Block4 : fourCells 0 16763 37 4 = fast09Blocks37 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell37Block5 : fourCells 0 16763 37 5 = fast09Blocks37 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell37Block6 : fourCells 0 16763 37 6 = fast09Blocks37 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell37Block7 : fourCells 0 16763 37 7 = fast09Blocks37 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell37Block8 : fourCells 0 16763 37 8 = fast09Blocks37 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell37Block9 : fourCells 0 16763 37 9 = fast09Blocks37 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell37Block10 : fourCells 0 16763 37 10 = fast09Blocks37 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell37Block11 : fourCells 0 16763 37 11 = fast09Blocks37 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell37 : weightedShellBall 0 16763 37 = fast09Shells 37 := by
  apply shell_from_blocks 0 16763 37 fast09Blocks37 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast09Shell37Block0
  · exact fast09Shell37Block1
  · exact fast09Shell37Block2
  · exact fast09Shell37Block3
  · exact fast09Shell37Block4
  · exact fast09Shell37Block5
  · exact fast09Shell37Block6
  · exact fast09Shell37Block7
  · exact fast09Shell37Block8
  · exact fast09Shell37Block9
  · exact fast09Shell37Block10
  · exact fast09Shell37Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell38 : weightedShellBall 0 16763 38 = fast09Shells 38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell39 : weightedShellBall 0 16763 39 = fast09Shells 39 := by decide +kernel

private def fast09Blocks40 : Fin 12 → Ball := ![⟨3546876022,475098577,2043⟩,⟨0,0,516⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell40Block0 : fourCells 0 16763 40 0 = fast09Blocks40 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell40Block1 : fourCells 0 16763 40 1 = fast09Blocks40 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell40Block2 : fourCells 0 16763 40 2 = fast09Blocks40 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell40Block3 : fourCells 0 16763 40 3 = fast09Blocks40 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell40Block4 : fourCells 0 16763 40 4 = fast09Blocks40 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell40Block5 : fourCells 0 16763 40 5 = fast09Blocks40 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell40Block6 : fourCells 0 16763 40 6 = fast09Blocks40 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell40Block7 : fourCells 0 16763 40 7 = fast09Blocks40 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell40Block8 : fourCells 0 16763 40 8 = fast09Blocks40 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell40Block9 : fourCells 0 16763 40 9 = fast09Blocks40 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell40Block10 : fourCells 0 16763 40 10 = fast09Blocks40 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell40Block11 : fourCells 0 16763 40 11 = fast09Blocks40 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell40 : weightedShellBall 0 16763 40 = fast09Shells 40 := by
  apply shell_from_blocks 0 16763 40 fast09Blocks40 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast09Shell40Block0
  · exact fast09Shell40Block1
  · exact fast09Shell40Block2
  · exact fast09Shell40Block3
  · exact fast09Shell40Block4
  · exact fast09Shell40Block5
  · exact fast09Shell40Block6
  · exact fast09Shell40Block7
  · exact fast09Shell40Block8
  · exact fast09Shell40Block9
  · exact fast09Shell40Block10
  · exact fast09Shell40Block11

private def fast09Blocks41 : Fin 12 → Ball := ![⟨149618795,19550228,2429⟩,⟨0,0,886⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell41Block0 : fourCells 0 16763 41 0 = fast09Blocks41 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell41Block1 : fourCells 0 16763 41 1 = fast09Blocks41 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell41Block2 : fourCells 0 16763 41 2 = fast09Blocks41 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell41Block3 : fourCells 0 16763 41 3 = fast09Blocks41 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell41Block4 : fourCells 0 16763 41 4 = fast09Blocks41 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell41Block5 : fourCells 0 16763 41 5 = fast09Blocks41 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell41Block6 : fourCells 0 16763 41 6 = fast09Blocks41 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell41Block7 : fourCells 0 16763 41 7 = fast09Blocks41 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell41Block8 : fourCells 0 16763 41 8 = fast09Blocks41 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell41Block9 : fourCells 0 16763 41 9 = fast09Blocks41 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell41Block10 : fourCells 0 16763 41 10 = fast09Blocks41 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell41Block11 : fourCells 0 16763 41 11 = fast09Blocks41 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell41 : weightedShellBall 0 16763 41 = fast09Shells 41 := by
  apply shell_from_blocks 0 16763 41 fast09Blocks41 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast09Shell41Block0
  · exact fast09Shell41Block1
  · exact fast09Shell41Block2
  · exact fast09Shell41Block3
  · exact fast09Shell41Block4
  · exact fast09Shell41Block5
  · exact fast09Shell41Block6
  · exact fast09Shell41Block7
  · exact fast09Shell41Block8
  · exact fast09Shell41Block9
  · exact fast09Shell41Block10
  · exact fast09Shell41Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell42 : weightedShellBall 0 16763 42 = fast09Shells 42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell43 : weightedShellBall 0 16763 43 = fast09Shells 43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell44 : weightedShellBall 0 16763 44 = fast09Shells 44 := by decide +kernel

private def fast09Blocks45 : Fin 12 → Ball := ![⟨421,48,4984⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell45Block0 : fourCells 0 16763 45 0 = fast09Blocks45 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell45Block1 : fourCells 0 16763 45 1 = fast09Blocks45 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell45Block2 : fourCells 0 16763 45 2 = fast09Blocks45 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell45Block3 : fourCells 0 16763 45 3 = fast09Blocks45 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell45Block4 : fourCells 0 16763 45 4 = fast09Blocks45 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell45Block5 : fourCells 0 16763 45 5 = fast09Blocks45 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell45Block6 : fourCells 0 16763 45 6 = fast09Blocks45 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell45Block7 : fourCells 0 16763 45 7 = fast09Blocks45 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell45Block8 : fourCells 0 16763 45 8 = fast09Blocks45 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell45Block9 : fourCells 0 16763 45 9 = fast09Blocks45 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell45Block10 : fourCells 0 16763 45 10 = fast09Blocks45 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell45Block11 : fourCells 0 16763 45 11 = fast09Blocks45 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell45 : weightedShellBall 0 16763 45 = fast09Shells 45 := by
  apply shell_from_blocks 0 16763 45 fast09Blocks45 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast09Shell45Block0
  · exact fast09Shell45Block1
  · exact fast09Shell45Block2
  · exact fast09Shell45Block3
  · exact fast09Shell45Block4
  · exact fast09Shell45Block5
  · exact fast09Shell45Block6
  · exact fast09Shell45Block7
  · exact fast09Shell45Block8
  · exact fast09Shell45Block9
  · exact fast09Shell45Block10
  · exact fast09Shell45Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell46 : weightedShellBall 0 16763 46 = fast09Shells 46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell47 : weightedShellBall 0 16763 47 = fast09Shells 47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell48 : weightedShellBall 0 16763 48 = fast09Shells 48 := by decide +kernel

private def fast09Blocks49 : Fin 12 → Ball := ![⟨0,0,8101⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell49Block0 : fourCells 0 16763 49 0 = fast09Blocks49 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell49Block1 : fourCells 0 16763 49 1 = fast09Blocks49 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell49Block2 : fourCells 0 16763 49 2 = fast09Blocks49 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell49Block3 : fourCells 0 16763 49 3 = fast09Blocks49 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell49Block4 : fourCells 0 16763 49 4 = fast09Blocks49 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell49Block5 : fourCells 0 16763 49 5 = fast09Blocks49 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell49Block6 : fourCells 0 16763 49 6 = fast09Blocks49 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell49Block7 : fourCells 0 16763 49 7 = fast09Blocks49 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell49Block8 : fourCells 0 16763 49 8 = fast09Blocks49 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell49Block9 : fourCells 0 16763 49 9 = fast09Blocks49 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell49Block10 : fourCells 0 16763 49 10 = fast09Blocks49 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell49Block11 : fourCells 0 16763 49 11 = fast09Blocks49 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell49 : weightedShellBall 0 16763 49 = fast09Shells 49 := by
  apply shell_from_blocks 0 16763 49 fast09Blocks49 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast09Shell49Block0
  · exact fast09Shell49Block1
  · exact fast09Shell49Block2
  · exact fast09Shell49Block3
  · exact fast09Shell49Block4
  · exact fast09Shell49Block5
  · exact fast09Shell49Block6
  · exact fast09Shell49Block7
  · exact fast09Shell49Block8
  · exact fast09Shell49Block9
  · exact fast09Shell49Block10
  · exact fast09Shell49Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast09Blocks50 : Fin 12 → Ball := ![⟨0,0,9448⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell50Block0 : fourCells 0 16763 50 0 = fast09Blocks50 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell50Block1 : fourCells 0 16763 50 1 = fast09Blocks50 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell50Block2 : fourCells 0 16763 50 2 = fast09Blocks50 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell50Block3 : fourCells 0 16763 50 3 = fast09Blocks50 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell50Block4 : fourCells 0 16763 50 4 = fast09Blocks50 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell50Block5 : fourCells 0 16763 50 5 = fast09Blocks50 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell50Block6 : fourCells 0 16763 50 6 = fast09Blocks50 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell50Block7 : fourCells 0 16763 50 7 = fast09Blocks50 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell50Block8 : fourCells 0 16763 50 8 = fast09Blocks50 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell50Block9 : fourCells 0 16763 50 9 = fast09Blocks50 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell50Block10 : fourCells 0 16763 50 10 = fast09Blocks50 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell50Block11 : fourCells 0 16763 50 11 = fast09Blocks50 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell50 : weightedShellBall 0 16763 50 = fast09Shells 50 := by
  apply shell_from_blocks 0 16763 50 fast09Blocks50 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast09Shell50Block0
  · exact fast09Shell50Block1
  · exact fast09Shell50Block2
  · exact fast09Shell50Block3
  · exact fast09Shell50Block4
  · exact fast09Shell50Block5
  · exact fast09Shell50Block6
  · exact fast09Shell50Block7
  · exact fast09Shell50Block8
  · exact fast09Shell50Block9
  · exact fast09Shell50Block10
  · exact fast09Shell50Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell51 : weightedShellBall 0 16763 51 = fast09Shells 51 := by decide +kernel

private def fast09Blocks52 : Fin 12 → Ball := ![⟨0,0,9332⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell52Block0 : fourCells 0 16763 52 0 = fast09Blocks52 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell52Block1 : fourCells 0 16763 52 1 = fast09Blocks52 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell52Block2 : fourCells 0 16763 52 2 = fast09Blocks52 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell52Block3 : fourCells 0 16763 52 3 = fast09Blocks52 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell52Block4 : fourCells 0 16763 52 4 = fast09Blocks52 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell52Block5 : fourCells 0 16763 52 5 = fast09Blocks52 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell52Block6 : fourCells 0 16763 52 6 = fast09Blocks52 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell52Block7 : fourCells 0 16763 52 7 = fast09Blocks52 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell52Block8 : fourCells 0 16763 52 8 = fast09Blocks52 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell52Block9 : fourCells 0 16763 52 9 = fast09Blocks52 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell52Block10 : fourCells 0 16763 52 10 = fast09Blocks52 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell52Block11 : fourCells 0 16763 52 11 = fast09Blocks52 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell52 : weightedShellBall 0 16763 52 = fast09Shells 52 := by
  apply shell_from_blocks 0 16763 52 fast09Blocks52 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast09Shell52Block0
  · exact fast09Shell52Block1
  · exact fast09Shell52Block2
  · exact fast09Shell52Block3
  · exact fast09Shell52Block4
  · exact fast09Shell52Block5
  · exact fast09Shell52Block6
  · exact fast09Shell52Block7
  · exact fast09Shell52Block8
  · exact fast09Shell52Block9
  · exact fast09Shell52Block10
  · exact fast09Shell52Block11

private def fast09Blocks53 : Fin 12 → Ball := ![⟨0,0,11284⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell53Block0 : fourCells 0 16763 53 0 = fast09Blocks53 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell53Block1 : fourCells 0 16763 53 1 = fast09Blocks53 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell53Block2 : fourCells 0 16763 53 2 = fast09Blocks53 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell53Block3 : fourCells 0 16763 53 3 = fast09Blocks53 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell53Block4 : fourCells 0 16763 53 4 = fast09Blocks53 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell53Block5 : fourCells 0 16763 53 5 = fast09Blocks53 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell53Block6 : fourCells 0 16763 53 6 = fast09Blocks53 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell53Block7 : fourCells 0 16763 53 7 = fast09Blocks53 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell53Block8 : fourCells 0 16763 53 8 = fast09Blocks53 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell53Block9 : fourCells 0 16763 53 9 = fast09Blocks53 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell53Block10 : fourCells 0 16763 53 10 = fast09Blocks53 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell53Block11 : fourCells 0 16763 53 11 = fast09Blocks53 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell53 : weightedShellBall 0 16763 53 = fast09Shells 53 := by
  apply shell_from_blocks 0 16763 53 fast09Blocks53 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast09Shell53Block0
  · exact fast09Shell53Block1
  · exact fast09Shell53Block2
  · exact fast09Shell53Block3
  · exact fast09Shell53Block4
  · exact fast09Shell53Block5
  · exact fast09Shell53Block6
  · exact fast09Shell53Block7
  · exact fast09Shell53Block8
  · exact fast09Shell53Block9
  · exact fast09Shell53Block10
  · exact fast09Shell53Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell54 : weightedShellBall 0 16763 54 = fast09Shells 54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell55 : weightedShellBall 0 16763 55 = fast09Shells 55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell56 : weightedShellBall 0 16763 56 = fast09Shells 56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell57 : weightedShellBall 0 16763 57 = fast09Shells 57 := by decide +kernel

private def fast09Blocks58 : Fin 12 → Ball := ![⟨0,0,15674⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell58Block0 : fourCells 0 16763 58 0 = fast09Blocks58 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell58Block1 : fourCells 0 16763 58 1 = fast09Blocks58 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell58Block2 : fourCells 0 16763 58 2 = fast09Blocks58 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell58Block3 : fourCells 0 16763 58 3 = fast09Blocks58 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell58Block4 : fourCells 0 16763 58 4 = fast09Blocks58 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell58Block5 : fourCells 0 16763 58 5 = fast09Blocks58 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell58Block6 : fourCells 0 16763 58 6 = fast09Blocks58 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell58Block7 : fourCells 0 16763 58 7 = fast09Blocks58 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell58Block8 : fourCells 0 16763 58 8 = fast09Blocks58 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell58Block9 : fourCells 0 16763 58 9 = fast09Blocks58 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell58Block10 : fourCells 0 16763 58 10 = fast09Blocks58 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell58Block11 : fourCells 0 16763 58 11 = fast09Blocks58 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell58 : weightedShellBall 0 16763 58 = fast09Shells 58 := by
  apply shell_from_blocks 0 16763 58 fast09Blocks58 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast09Shell58Block0
  · exact fast09Shell58Block1
  · exact fast09Shell58Block2
  · exact fast09Shell58Block3
  · exact fast09Shell58Block4
  · exact fast09Shell58Block5
  · exact fast09Shell58Block6
  · exact fast09Shell58Block7
  · exact fast09Shell58Block8
  · exact fast09Shell58Block9
  · exact fast09Shell58Block10
  · exact fast09Shell58Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell59 : weightedShellBall 0 16763 59 = fast09Shells 59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shell60 : weightedShellBall 0 16763 60 = fast09Shells 60 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast09Shells_correct : ∀ n : Fin 61, weightedShellBall 0 16763 n.val = fast09Shells n := by
  intro n
  fin_cases n
  · exact fast09Shell0
  · exact fast09Shell1
  · exact fast09Shell2
  · exact fast09Shell3
  · exact fast09Shell4
  · exact fast09Shell5
  · exact fast09Shell6
  · exact fast09Shell7
  · exact fast09Shell8
  · exact fast09Shell9
  · exact fast09Shell10
  · exact fast09Shell11
  · exact fast09Shell12
  · exact fast09Shell13
  · exact fast09Shell14
  · exact fast09Shell15
  · exact fast09Shell16
  · exact fast09Shell17
  · exact fast09Shell18
  · exact fast09Shell19
  · exact fast09Shell20
  · exact fast09Shell21
  · exact fast09Shell22
  · exact fast09Shell23
  · exact fast09Shell24
  · exact fast09Shell25
  · exact fast09Shell26
  · exact fast09Shell27
  · exact fast09Shell28
  · exact fast09Shell29
  · exact fast09Shell30
  · exact fast09Shell31
  · exact fast09Shell32
  · exact fast09Shell33
  · exact fast09Shell34
  · exact fast09Shell35
  · exact fast09Shell36
  · exact fast09Shell37
  · exact fast09Shell38
  · exact fast09Shell39
  · exact fast09Shell40
  · exact fast09Shell41
  · exact fast09Shell42
  · exact fast09Shell43
  · exact fast09Shell44
  · exact fast09Shell45
  · exact fast09Shell46
  · exact fast09Shell47
  · exact fast09Shell48
  · exact fast09Shell49
  · exact fast09Shell50
  · exact fast09Shell51
  · exact fast09Shell52
  · exact fast09Shell53
  · exact fast09Shell54
  · exact fast09Shell55
  · exact fast09Shell56
  · exact fast09Shell57
  · exact fast09Shell58
  · exact fast09Shell59
  · exact fast09Shell60

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private def endpointCert09 : endpointGuard 0 4 true := by
  have h := endpointSum_eq_table 0 16763 fast09Shells fast09Shells_correct
  unfold endpointGuard
  rw [show endpointMilli 0 4 true = 16763 by decide, h]
  decide +kernel

end A263979EndpointRuntime
namespace A263979EndpointRuntime

def fast10Shells : Fin 61 → Ball := ![⟨0,0,0⟩,⟨549255730531802191533263033281526391861499868755972508364666340,15826252519928553337310654344946788817619414722228572350302390084,15458296⟩,⟨-557911445192129737424502001577761012501411283761797103955238544,-2647066149916513355181443258599766180532539408757750131244846912,10985392⟩,⟨0,0,0⟩,⟨9036749962528084605072578118499922544964246396369763968768832,15682568549003473612366072683036925829325432023346129600369536,8680256⟩,⟨-380902179761357157935692159804711092376532710302696292457272,-501919704090791036868934672275238683610347468909007560479200,17896312⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-140793954938293850401171891155913709477808905856683308544,-108828488149306100716203898301243600545169844151145783040,6619904⟩,⟨7392108450557453423977607483315105866380277051706574936,5033625511789384340922437891571020589470335938011209344,14460444⟩,⟨210546035093498180814993211069739880158030519396379040,128206301784042370097843507402252611878278609237370720,13827744⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-61740424545717002352539780972111343535955925559512,-28597905399267450544582964896921848690886734242848,199943800⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨4598554814822846153130477253252429532964525056,1721154097432614665912215070883171782424692736,5219328⟩,⟨238157895135938375807501842067298485498304616,83791738565955840621627735325284856329552720,9101008⟩,⟨-9881828588871885608097878162085010047620640,-3280202902242729354626407693209601141427664,11430720⟩,⟨0,0,0⟩,⟨-11670123572159975926185908897728128980352,-3480720632319270586575239285133608467072,11114880⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-2762186742619950532932903698295312,-657365739363466342242840145396200,75773412⟩,⟨255534638910973588267600194469312,58453791079352245879884594004832,159018272⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1604982358583066759835371520,328865616119059815670801752,20509840⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-1474073821689832881270784,-273537254866071973683200,4792320⟩,⟨0,0,0⟩,⟨-3268243822145288683872,-570583754090216012384,8248352⟩,⟨0,0,0⟩,⟨5813917379424784512,958316159510270784,9968832⟩,⟨408222859206889344,65459732161665480,17105744⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨12662123152896,1877397598720,9916928⟩,⟨-1811370764504,-261988966008,43504160⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-1796256,-199584,24562440⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,87943828⟩,⟨0,0,70788432⟩,⟨0,0,0⟩,⟨0,0,155747200⟩,⟨0,0,122610800⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,22538848⟩,⟨0,0,0⟩,⟨0,0,0⟩]

end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell0 : weightedShellBall 0 18554 0 = fast10Shells 0 := by decide +kernel

private def fast10Blocks1 : Fin 12 → Ball := ![⟨2173117262024365514955315884624978577593103484162559812362828817,2967422620447203864678254842080335388588894853317695580764286755,1471⟩,⟨-1953120555384813056257692180791632197384405681523384481028881446,36280810145066954186245541618816648133219068313597987878233310,776⟩,⟨17393625898152866110894876456804391951958762500396398139803032,909281538388048572443766898390168494633130699011121431153901966,539⟩,⟨-99481280372023904401760416501016655723697861190809550102903568,34547807504495416232717929472982352802460946805599533950079211,177⟩,⟨-560634166596707574014714089649477548450970589302258024598133,9011669623849755889215487573750150161176056809599503876832873,391⟩,⟨-34489129632187100104731634069683798594932610762831801821142,18558099371219329809909015077837840357625985986525250552725,445⟩,⟨3764249953783128738147342774914660069653836513773341797,125773638717305633767300875005382378580215640755853580561,1694⟩,⟨-751931806856152987380524343624983371066576027444780,463829355017998426732892265297067610278889364412108,2227⟩,⟨174404455194610105495896675514492701338701376,4907001212305906145595777584979442483774094960,20734⟩,⟨-99605713191291507692954847471818280,52052289000048446385329266356812640,27684⟩,⟨-178087664011754066041088,2112751122851129352810412,1728340⟩,⟨0,0,2080096⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell1Block0 : fourCells 0 18554 1 0 = fast10Blocks1 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell1Block1 : fourCells 0 18554 1 1 = fast10Blocks1 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell1Block2 : fourCells 0 18554 1 2 = fast10Blocks1 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell1Block3 : fourCells 0 18554 1 3 = fast10Blocks1 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell1Block4 : fourCells 0 18554 1 4 = fast10Blocks1 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell1Block5 : fourCells 0 18554 1 5 = fast10Blocks1 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell1Block6 : fourCells 0 18554 1 6 = fast10Blocks1 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell1Block7 : fourCells 0 18554 1 7 = fast10Blocks1 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell1Block8 : fourCells 0 18554 1 8 = fast10Blocks1 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell1Block9 : fourCells 0 18554 1 9 = fast10Blocks1 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell1Block10 : fourCells 0 18554 1 10 = fast10Blocks1 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell1Block11 : fourCells 0 18554 1 11 = fast10Blocks1 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell1 : weightedShellBall 0 18554 1 = fast10Shells 1 := by
  apply shell_from_blocks 0 18554 1 fast10Blocks1 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast10Shell1Block0
  · exact fast10Shell1Block1
  · exact fast10Shell1Block2
  · exact fast10Shell1Block3
  · exact fast10Shell1Block4
  · exact fast10Shell1Block5
  · exact fast10Shell1Block6
  · exact fast10Shell1Block7
  · exact fast10Shell1Block8
  · exact fast10Shell1Block9
  · exact fast10Shell1Block10
  · exact fast10Shell1Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast10Blocks2 : Fin 12 → Ball := ![⟨49565654587367463001987110803104685369702312180614119779907032,152937826685965560422729605934039209050517107907840483205306482,107⟩,⟨-15058536417393890735974208982493484154334380757521920037676507,10945563511558006541955958134002153181017404569849998198275546,75⟩,⟨367223283004096852155001345120132205397391096515678022380651,1553315063939884522961039316959277593861546083979134581260071,151⟩,⟨-4883214184721593404232036295649268379714271252550619286016,4908023183695434950370509389842478823595653455432996137609,158⟩,⟨7085818587812556075049783744274566047961534011241204290,21085017912611997432439352060721584693308976121993934242,468⟩,⟨-103427029398163904762474088831811563894962090658737,117024343035735283351913703272824903962933566317379,557⟩,⟨281109792838335161208126487189657795340596091,821210062031477627146394767168399867124463447,4362⟩,⟨-14182052264986328709122858714519509,13913302407445212819399604004836078,5713⟩,⟨78202108583006075255114,366560631495807532272078,300152⟩,⟨0,0,374844⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell2Block0 : fourCells 0 18554 2 0 = fast10Blocks2 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell2Block1 : fourCells 0 18554 2 1 = fast10Blocks2 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell2Block2 : fourCells 0 18554 2 2 = fast10Blocks2 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell2Block3 : fourCells 0 18554 2 3 = fast10Blocks2 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell2Block4 : fourCells 0 18554 2 4 = fast10Blocks2 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell2Block5 : fourCells 0 18554 2 5 = fast10Blocks2 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell2Block6 : fourCells 0 18554 2 6 = fast10Blocks2 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell2Block7 : fourCells 0 18554 2 7 = fast10Blocks2 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell2Block8 : fourCells 0 18554 2 8 = fast10Blocks2 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell2Block9 : fourCells 0 18554 2 9 = fast10Blocks2 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell2Block10 : fourCells 0 18554 2 10 = fast10Blocks2 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell2Block11 : fourCells 0 18554 2 11 = fast10Blocks2 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell2 : weightedShellBall 0 18554 2 = fast10Shells 2 := by
  apply shell_from_blocks 0 18554 2 fast10Blocks2 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast10Shell2Block0
  · exact fast10Shell2Block1
  · exact fast10Shell2Block2
  · exact fast10Shell2Block3
  · exact fast10Shell2Block4
  · exact fast10Shell2Block5
  · exact fast10Shell2Block6
  · exact fast10Shell2Block7
  · exact fast10Shell2Block8
  · exact fast10Shell2Block9
  · exact fast10Shell2Block10
  · exact fast10Shell2Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell3 : weightedShellBall 0 18554 3 = fast10Shells 3 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast10Blocks4 : Fin 12 → Ball := ![⟨141771409708846880238863332696261739327464508702703316588014,243956219426265306867206193693819635887941482938650094563260,72⟩,⟨-574471417517783753932634084596172971020820843581691989892,1080710345677229657695873367644581259091029177368759803106,72⟩,⟨2279884669251237190141824363427209319332049408509093294,3203781135587001485749510975842984582204570493928888447,169⟩,⟨-11497115432441348043452631868036132217709965931954,25101027150630405992506951368174253511074292389443,178⟩,⟨89664579542394865342120970488186408944680902,124516201660026512715465588533313569691269452,978⟩,⟨-1685880414085656288366192968921170,3080992239059828463454572374738492,1205⟩,⟨32025262432241418492819,58003908399054133353574,59133⟩,⟨0,0,73822⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell4Block0 : fourCells 0 18554 4 0 = fast10Blocks4 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell4Block1 : fourCells 0 18554 4 1 = fast10Blocks4 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell4Block2 : fourCells 0 18554 4 2 = fast10Blocks4 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell4Block3 : fourCells 0 18554 4 3 = fast10Blocks4 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell4Block4 : fourCells 0 18554 4 4 = fast10Blocks4 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell4Block5 : fourCells 0 18554 4 5 = fast10Blocks4 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell4Block6 : fourCells 0 18554 4 6 = fast10Blocks4 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell4Block7 : fourCells 0 18554 4 7 = fast10Blocks4 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell4Block8 : fourCells 0 18554 4 8 = fast10Blocks4 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell4Block9 : fourCells 0 18554 4 9 = fast10Blocks4 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell4Block10 : fourCells 0 18554 4 10 = fast10Blocks4 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell4Block11 : fourCells 0 18554 4 11 = fast10Blocks4 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell4 : weightedShellBall 0 18554 4 = fast10Shells 4 := by
  apply shell_from_blocks 0 18554 4 fast10Blocks4 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast10Shell4Block0
  · exact fast10Shell4Block1
  · exact fast10Shell4Block2
  · exact fast10Shell4Block3
  · exact fast10Shell4Block4
  · exact fast10Shell4Block5
  · exact fast10Shell4Block6
  · exact fast10Shell4Block7
  · exact fast10Shell4Block8
  · exact fast10Shell4Block9
  · exact fast10Shell4Block10
  · exact fast10Shell4Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast10Blocks5 : Fin 12 → Ball := ![⟨6805228058237625957955396524953215511696024500611485458421,8953847903613730280996593083718451872674749524796572528995,72⟩,⟨-3407569049853243996910955752452888828386819103282978100,8999314401278696790831657730552770150363487231667957087,74⟩,⟨4149408508650791535366621817647058804729374639343284,4640747390191884127174098349403273598488329107799998,183⟩,⟨-617830461736254228696716976572986324222437010,1726488367498553672481234128794160999900099356,195⟩,⟨277646743490251156709468949027183270741,334782964266553228858870795532864249272,1648⟩,⟨-8060078397118513331300352,16555384114058787885526505,2042⟩,⟨332819579753,554279704487,250483⟩,⟨0,0,64880⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell5Block0 : fourCells 0 18554 5 0 = fast10Blocks5 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell5Block1 : fourCells 0 18554 5 1 = fast10Blocks5 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell5Block2 : fourCells 0 18554 5 2 = fast10Blocks5 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell5Block3 : fourCells 0 18554 5 3 = fast10Blocks5 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell5Block4 : fourCells 0 18554 5 4 = fast10Blocks5 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell5Block5 : fourCells 0 18554 5 5 = fast10Blocks5 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell5Block6 : fourCells 0 18554 5 6 = fast10Blocks5 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell5Block7 : fourCells 0 18554 5 7 = fast10Blocks5 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell5Block8 : fourCells 0 18554 5 8 = fast10Blocks5 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell5Block9 : fourCells 0 18554 5 9 = fast10Blocks5 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell5Block10 : fourCells 0 18554 5 10 = fast10Blocks5 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell5Block11 : fourCells 0 18554 5 11 = fast10Blocks5 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell5 : weightedShellBall 0 18554 5 = fast10Shells 5 := by
  apply shell_from_blocks 0 18554 5 fast10Blocks5 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast10Shell5Block0
  · exact fast10Shell5Block1
  · exact fast10Shell5Block2
  · exact fast10Shell5Block3
  · exact fast10Shell5Block4
  · exact fast10Shell5Block5
  · exact fast10Shell5Block6
  · exact fast10Shell5Block7
  · exact fast10Shell5Block8
  · exact fast10Shell5Block9
  · exact fast10Shell5Block10
  · exact fast10Shell5Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell6 : weightedShellBall 0 18554 6 = fast10Shells 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell7 : weightedShellBall 0 18554 7 = fast10Shells 7 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast10Blocks8 : Fin 12 → Ball := ![⟨549977044460406053441908031007850815128915893691903234,425106445785973460592798098505673273738198945060653375,76⟩,⟨-658004249419028134149877079786658528921346976353,4836030785712383446545510431807398989059667467261,78⟩,⟨21553718715931054520616860009098726122224003,16467782945819157323991111765660964074596787,272⟩,⟨-127235823608352902474204593510633,607676399128450872240241701837818,297⟩,⟨8392070679544629028923,8170854480493210857974,11354⟩,⟨0,0,13782⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell8Block0 : fourCells 0 18554 8 0 = fast10Blocks8 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell8Block1 : fourCells 0 18554 8 1 = fast10Blocks8 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell8Block2 : fourCells 0 18554 8 2 = fast10Blocks8 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell8Block3 : fourCells 0 18554 8 3 = fast10Blocks8 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell8Block4 : fourCells 0 18554 8 4 = fast10Blocks8 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell8Block5 : fourCells 0 18554 8 5 = fast10Blocks8 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell8Block6 : fourCells 0 18554 8 6 = fast10Blocks8 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell8Block7 : fourCells 0 18554 8 7 = fast10Blocks8 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell8Block8 : fourCells 0 18554 8 8 = fast10Blocks8 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell8Block9 : fourCells 0 18554 8 9 = fast10Blocks8 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell8Block10 : fourCells 0 18554 8 10 = fast10Blocks8 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell8Block11 : fourCells 0 18554 8 11 = fast10Blocks8 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell8 : weightedShellBall 0 18554 8 = fast10Shells 8 := by
  apply shell_from_blocks 0 18554 8 fast10Blocks8 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast10Shell8Block0
  · exact fast10Shell8Block1
  · exact fast10Shell8Block2
  · exact fast10Shell8Block3
  · exact fast10Shell8Block4
  · exact fast10Shell8Block5
  · exact fast10Shell8Block6
  · exact fast10Shell8Block7
  · exact fast10Shell8Block8
  · exact fast10Shell8Block9
  · exact fast10Shell8Block10
  · exact fast10Shell8Block11

private def fast10Blocks9 : Fin 12 → Ball := ![⟨22815153026209385369413457501060904137800350856627259,15535841743227244608463566225321429655079717300112185,78⟩,⟨-3487488938720064544295769171921634088357005663,39465973037374955504423948996538575334539466049,80⟩,⟨37125646878278390426574404057338983045632,26212895971125776428656971606941993179827,327⟩,⟨-8005239584836973569199378188,43980384313690975052095274129,361⟩,⟨26565637629385574,24844237831261666,23003⟩,⟨0,0,20782⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell9Block0 : fourCells 0 18554 9 0 = fast10Blocks9 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell9Block1 : fourCells 0 18554 9 1 = fast10Blocks9 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell9Block2 : fourCells 0 18554 9 2 = fast10Blocks9 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell9Block3 : fourCells 0 18554 9 3 = fast10Blocks9 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell9Block4 : fourCells 0 18554 9 4 = fast10Blocks9 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell9Block5 : fourCells 0 18554 9 5 = fast10Blocks9 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell9Block6 : fourCells 0 18554 9 6 = fast10Blocks9 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell9Block7 : fourCells 0 18554 9 7 = fast10Blocks9 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell9Block8 : fourCells 0 18554 9 8 = fast10Blocks9 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell9Block9 : fourCells 0 18554 9 9 = fast10Blocks9 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell9Block10 : fourCells 0 18554 9 10 = fast10Blocks9 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell9Block11 : fourCells 0 18554 9 11 = fast10Blocks9 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell9 : weightedShellBall 0 18554 9 = fast10Shells 9 := by
  apply shell_from_blocks 0 18554 9 fast10Blocks9 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast10Shell9Block0
  · exact fast10Shell9Block1
  · exact fast10Shell9Block2
  · exact fast10Shell9Block3
  · exact fast10Shell9Block4
  · exact fast10Shell9Block5
  · exact fast10Shell9Block6
  · exact fast10Shell9Block7
  · exact fast10Shell9Block8
  · exact fast10Shell9Block9
  · exact fast10Shell9Block10
  · exact fast10Shell9Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast10Blocks10 : Fin 12 → Ball := ![⟨939937672665141739719748019044753183689882441264629,572349237774432095418517448088798120930460512806757,80⟩,⟨-15997803284149849641058348276398380534407313,323761428941110251054608804263312162338472021,81⟩,⟨64137354178457661072920004159435958019,42401408032866419812125008331739978997,409⟩,⟨-514710505161681250028269,3214070365205569636557358,446⟩,⟨84725946769,76706280272,47408⟩,⟨0,0,13307⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell10Block0 : fourCells 0 18554 10 0 = fast10Blocks10 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell10Block1 : fourCells 0 18554 10 1 = fast10Blocks10 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell10Block2 : fourCells 0 18554 10 2 = fast10Blocks10 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell10Block3 : fourCells 0 18554 10 3 = fast10Blocks10 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell10Block4 : fourCells 0 18554 10 4 = fast10Blocks10 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell10Block5 : fourCells 0 18554 10 5 = fast10Blocks10 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell10Block6 : fourCells 0 18554 10 6 = fast10Blocks10 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell10Block7 : fourCells 0 18554 10 7 = fast10Blocks10 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell10Block8 : fourCells 0 18554 10 8 = fast10Blocks10 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell10Block9 : fourCells 0 18554 10 9 = fast10Blocks10 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell10Block10 : fourCells 0 18554 10 10 = fast10Blocks10 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell10Block11 : fourCells 0 18554 10 11 = fast10Blocks10 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell10 : weightedShellBall 0 18554 10 = fast10Shells 10 := by
  apply shell_from_blocks 0 18554 10 fast10Blocks10 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast10Shell10Block0
  · exact fast10Shell10Block1
  · exact fast10Shell10Block2
  · exact fast10Shell10Block3
  · exact fast10Shell10Block4
  · exact fast10Shell10Block5
  · exact fast10Shell10Block6
  · exact fast10Shell10Block7
  · exact fast10Shell10Block8
  · exact fast10Shell10Block9
  · exact fast10Shell10Block10
  · exact fast10Shell10Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell11 : weightedShellBall 0 18554 11 = fast10Shells 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell12 : weightedShellBall 0 18554 12 = fast10Shells 12 := by decide +kernel

private def fast10Blocks13 : Fin 12 → Ball := ![⟨64853387121578964952273848714077285623569624558,30039816411449843555662485297288442144878339135,88⟩,⟨6275028777423969491105075169034134937,184419326991239921303963046363968091125,90⟩,⟨338096069370564848954571224615,193205749803078183173310378249,903⟩,⟨-150582625329,1312472114015,995⟩,⟨0,0,207949⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell13Block0 : fourCells 0 18554 13 0 = fast10Blocks13 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell13Block1 : fourCells 0 18554 13 1 = fast10Blocks13 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell13Block2 : fourCells 0 18554 13 2 = fast10Blocks13 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell13Block3 : fourCells 0 18554 13 3 = fast10Blocks13 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell13Block4 : fourCells 0 18554 13 4 = fast10Blocks13 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell13Block5 : fourCells 0 18554 13 5 = fast10Blocks13 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell13Block6 : fourCells 0 18554 13 6 = fast10Blocks13 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell13Block7 : fourCells 0 18554 13 7 = fast10Blocks13 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell13Block8 : fourCells 0 18554 13 8 = fast10Blocks13 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell13Block9 : fourCells 0 18554 13 9 = fast10Blocks13 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell13Block10 : fourCells 0 18554 13 10 = fast10Blocks13 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell13Block11 : fourCells 0 18554 13 11 = fast10Blocks13 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell13 : weightedShellBall 0 18554 13 = fast10Shells 13 := by
  apply shell_from_blocks 0 18554 13 fast10Blocks13 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast10Shell13Block0
  · exact fast10Shell13Block1
  · exact fast10Shell13Block2
  · exact fast10Shell13Block3
  · exact fast10Shell13Block4
  · exact fast10Shell13Block5
  · exact fast10Shell13Block6
  · exact fast10Shell13Block7
  · exact fast10Shell13Block8
  · exact fast10Shell13Block9
  · exact fast10Shell13Block10
  · exact fast10Shell13Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell14 : weightedShellBall 0 18554 14 = fast10Shells 14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell15 : weightedShellBall 0 18554 15 = fast10Shells 15 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast10Blocks16 : Fin 12 → Ball := ![⟨4490776186340802726751471400161957972002235,1680814548164708819445525735129031813248566,102⟩,⟨9632969663171588372098796554744,109328940233419773082807540283751,104⟩,⟨1838704095268947228690,952021947508090241797,2338⟩,⟨0,0,2553⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell16Block0 : fourCells 0 18554 16 0 = fast10Blocks16 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell16Block1 : fourCells 0 18554 16 1 = fast10Blocks16 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell16Block2 : fourCells 0 18554 16 2 = fast10Blocks16 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell16Block3 : fourCells 0 18554 16 3 = fast10Blocks16 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell16Block4 : fourCells 0 18554 16 4 = fast10Blocks16 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell16Block5 : fourCells 0 18554 16 5 = fast10Blocks16 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell16Block6 : fourCells 0 18554 16 6 = fast10Blocks16 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell16Block7 : fourCells 0 18554 16 7 = fast10Blocks16 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell16Block8 : fourCells 0 18554 16 8 = fast10Blocks16 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell16Block9 : fourCells 0 18554 16 9 = fast10Blocks16 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell16Block10 : fourCells 0 18554 16 10 = fast10Blocks16 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell16Block11 : fourCells 0 18554 16 11 = fast10Blocks16 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell16 : weightedShellBall 0 18554 16 = fast10Shells 16 := by
  apply shell_from_blocks 0 18554 16 fast10Blocks16 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast10Shell16Block0
  · exact fast10Shell16Block1
  · exact fast10Shell16Block2
  · exact fast10Shell16Block3
  · exact fast10Shell16Block4
  · exact fast10Shell16Block5
  · exact fast10Shell16Block6
  · exact fast10Shell16Block7
  · exact fast10Shell16Block8
  · exact fast10Shell16Block9
  · exact fast10Shell16Block10
  · exact fast10Shell16Block11

private def fast10Blocks17 : Fin 12 → Ball := ![⟨184905198086814177829144818132875280072678,65055697643450607686332211003956130302520,108⟩,⟨94499040030378156722565120414,925044970209421343932170088120,112⟩,⟨3252520416506901865,1640420190004213050,3281⟩,⟨0,0,3565⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell17Block0 : fourCells 0 18554 17 0 = fast10Blocks17 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell17Block1 : fourCells 0 18554 17 1 = fast10Blocks17 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell17Block2 : fourCells 0 18554 17 2 = fast10Blocks17 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell17Block3 : fourCells 0 18554 17 3 = fast10Blocks17 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell17Block4 : fourCells 0 18554 17 4 = fast10Blocks17 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell17Block5 : fourCells 0 18554 17 5 = fast10Blocks17 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell17Block6 : fourCells 0 18554 17 6 = fast10Blocks17 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell17Block7 : fourCells 0 18554 17 7 = fast10Blocks17 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell17Block8 : fourCells 0 18554 17 8 = fast10Blocks17 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell17Block9 : fourCells 0 18554 17 9 = fast10Blocks17 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell17Block10 : fourCells 0 18554 17 10 = fast10Blocks17 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell17Block11 : fourCells 0 18554 17 11 = fast10Blocks17 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell17 : weightedShellBall 0 18554 17 = fast10Shells 17 := by
  apply shell_from_blocks 0 18554 17 fast10Blocks17 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast10Shell17Block0
  · exact fast10Shell17Block1
  · exact fast10Shell17Block2
  · exact fast10Shell17Block3
  · exact fast10Shell17Block4
  · exact fast10Shell17Block5
  · exact fast10Shell17Block6
  · exact fast10Shell17Block7
  · exact fast10Shell17Block8
  · exact fast10Shell17Block9
  · exact fast10Shell17Block10
  · exact fast10Shell17Block11

private def fast10Blocks18 : Fin 12 → Ball := ![⟨7624867738326171455494829084087663721402,2531020757895489608944604729244793157623,114⟩,⟨900772975750149343291540390,7850942464657625197654133256,118⟩,⟨5768177848787298,2840935331367630,4645⟩,⟨0,0,3943⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell18Block0 : fourCells 0 18554 18 0 = fast10Blocks18 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell18Block1 : fourCells 0 18554 18 1 = fast10Blocks18 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell18Block2 : fourCells 0 18554 18 2 = fast10Blocks18 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell18Block3 : fourCells 0 18554 18 3 = fast10Blocks18 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell18Block4 : fourCells 0 18554 18 4 = fast10Blocks18 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell18Block5 : fourCells 0 18554 18 5 = fast10Blocks18 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell18Block6 : fourCells 0 18554 18 6 = fast10Blocks18 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell18Block7 : fourCells 0 18554 18 7 = fast10Blocks18 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell18Block8 : fourCells 0 18554 18 8 = fast10Blocks18 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell18Block9 : fourCells 0 18554 18 9 = fast10Blocks18 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell18Block10 : fourCells 0 18554 18 10 = fast10Blocks18 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell18Block11 : fourCells 0 18554 18 11 = fast10Blocks18 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell18 : weightedShellBall 0 18554 18 = fast10Shells 18 := by
  apply shell_from_blocks 0 18554 18 fast10Blocks18 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast10Shell18Block0
  · exact fast10Shell18Block1
  · exact fast10Shell18Block2
  · exact fast10Shell18Block3
  · exact fast10Shell18Block4
  · exact fast10Shell18Block5
  · exact fast10Shell18Block6
  · exact fast10Shell18Block7
  · exact fast10Shell18Block8
  · exact fast10Shell18Block9
  · exact fast10Shell18Block10
  · exact fast10Shell18Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell19 : weightedShellBall 0 18554 19 = fast10Shells 19 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast10Blocks20 : Fin 12 → Ball := ![⟨13024691486785609694702186603142865710,3884732848570044355038079503765146245,134⟩,⟨77722916015273376212508,570138907500046903093931,138⟩,⟨18266780019,8632662131,9478⟩,⟨0,0,2655⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell20Block0 : fourCells 0 18554 20 0 = fast10Blocks20 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell20Block1 : fourCells 0 18554 20 1 = fast10Blocks20 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell20Block2 : fourCells 0 18554 20 2 = fast10Blocks20 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell20Block3 : fourCells 0 18554 20 3 = fast10Blocks20 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell20Block4 : fourCells 0 18554 20 4 = fast10Blocks20 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell20Block5 : fourCells 0 18554 20 5 = fast10Blocks20 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell20Block6 : fourCells 0 18554 20 6 = fast10Blocks20 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell20Block7 : fourCells 0 18554 20 7 = fast10Blocks20 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell20Block8 : fourCells 0 18554 20 8 = fast10Blocks20 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell20Block9 : fourCells 0 18554 20 9 = fast10Blocks20 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell20Block10 : fourCells 0 18554 20 10 = fast10Blocks20 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell20Block11 : fourCells 0 18554 20 11 = fast10Blocks20 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell20 : weightedShellBall 0 18554 20 = fast10Shells 20 := by
  apply shell_from_blocks 0 18554 20 fast10Blocks20 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast10Shell20Block0
  · exact fast10Shell20Block1
  · exact fast10Shell20Block2
  · exact fast10Shell20Block3
  · exact fast10Shell20Block4
  · exact fast10Shell20Block5
  · exact fast10Shell20Block6
  · exact fast10Shell20Block7
  · exact fast10Shell20Block8
  · exact fast10Shell20Block9
  · exact fast10Shell20Block10
  · exact fast10Shell20Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell21 : weightedShellBall 0 18554 21 = fast10Shells 21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell22 : weightedShellBall 0 18554 22 = fast10Shells 22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell23 : weightedShellBall 0 18554 23 = fast10Shells 23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell24 : weightedShellBall 0 18554 24 = fast10Shells 24 := by decide +kernel

private def fast10Blocks25 : Fin 12 → Ball := ![⟨1609665933927710096095933201393,383080267694327678652777102844,220⟩,⟨4680817205539,26616943261606,225⟩,⟨0,0,43712⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell25Block0 : fourCells 0 18554 25 0 = fast10Blocks25 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell25Block1 : fourCells 0 18554 25 1 = fast10Blocks25 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell25Block2 : fourCells 0 18554 25 2 = fast10Blocks25 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell25Block3 : fourCells 0 18554 25 3 = fast10Blocks25 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell25Block4 : fourCells 0 18554 25 4 = fast10Blocks25 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell25Block5 : fourCells 0 18554 25 5 = fast10Blocks25 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell25Block6 : fourCells 0 18554 25 6 = fast10Blocks25 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell25Block7 : fourCells 0 18554 25 7 = fast10Blocks25 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell25Block8 : fourCells 0 18554 25 8 = fast10Blocks25 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell25Block9 : fourCells 0 18554 25 9 = fast10Blocks25 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell25Block10 : fourCells 0 18554 25 10 = fast10Blocks25 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell25Block11 : fourCells 0 18554 25 11 = fast10Blocks25 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell25 : weightedShellBall 0 18554 25 = fast10Shells 25 := by
  apply shell_from_blocks 0 18554 25 fast10Blocks25 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast10Shell25Block0
  · exact fast10Shell25Block1
  · exact fast10Shell25Block2
  · exact fast10Shell25Block3
  · exact fast10Shell25Block4
  · exact fast10Shell25Block5
  · exact fast10Shell25Block6
  · exact fast10Shell25Block7
  · exact fast10Shell25Block8
  · exact fast10Shell25Block9
  · exact fast10Shell25Block10
  · exact fast10Shell25Block11

private def fast10Blocks26 : Fin 12 → Ball := ![⟨67104684587965753179712320022,15350260262434938289115873699,250⟩,⟨41821344492,229761383130,255⟩,⟨0,0,41254⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell26Block0 : fourCells 0 18554 26 0 = fast10Blocks26 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell26Block1 : fourCells 0 18554 26 1 = fast10Blocks26 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell26Block2 : fourCells 0 18554 26 2 = fast10Blocks26 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell26Block3 : fourCells 0 18554 26 3 = fast10Blocks26 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell26Block4 : fourCells 0 18554 26 4 = fast10Blocks26 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell26Block5 : fourCells 0 18554 26 5 = fast10Blocks26 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell26Block6 : fourCells 0 18554 26 6 = fast10Blocks26 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell26Block7 : fourCells 0 18554 26 7 = fast10Blocks26 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell26Block8 : fourCells 0 18554 26 8 = fast10Blocks26 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell26Block9 : fourCells 0 18554 26 9 = fast10Blocks26 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell26Block10 : fourCells 0 18554 26 10 = fast10Blocks26 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell26Block11 : fourCells 0 18554 26 11 = fast10Blocks26 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell26 : weightedShellBall 0 18554 26 = fast10Shells 26 := by
  apply shell_from_blocks 0 18554 26 fast10Blocks26 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast10Shell26Block0
  · exact fast10Shell26Block1
  · exact fast10Shell26Block2
  · exact fast10Shell26Block3
  · exact fast10Shell26Block4
  · exact fast10Shell26Block5
  · exact fast10Shell26Block6
  · exact fast10Shell26Block7
  · exact fast10Shell26Block8
  · exact fast10Shell26Block9
  · exact fast10Shell26Block10
  · exact fast10Shell26Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell27 : weightedShellBall 0 18554 27 = fast10Shells 27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell28 : weightedShellBall 0 18554 28 = fast10Shells 28 := by decide +kernel

private def fast10Blocks29 : Fin 12 → Ball := ![⟨4893238898119105975078324,1002639073533718950066831,371⟩,⟨29516,149028,379⟩,⟨0,0,61780⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell29Block0 : fourCells 0 18554 29 0 = fast10Blocks29 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell29Block1 : fourCells 0 18554 29 1 = fast10Blocks29 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell29Block2 : fourCells 0 18554 29 2 = fast10Blocks29 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell29Block3 : fourCells 0 18554 29 3 = fast10Blocks29 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell29Block4 : fourCells 0 18554 29 4 = fast10Blocks29 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell29Block5 : fourCells 0 18554 29 5 = fast10Blocks29 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell29Block6 : fourCells 0 18554 29 6 = fast10Blocks29 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell29Block7 : fourCells 0 18554 29 7 = fast10Blocks29 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell29Block8 : fourCells 0 18554 29 8 = fast10Blocks29 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell29Block9 : fourCells 0 18554 29 9 = fast10Blocks29 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell29Block10 : fourCells 0 18554 29 10 = fast10Blocks29 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell29Block11 : fourCells 0 18554 29 11 = fast10Blocks29 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell29 : weightedShellBall 0 18554 29 = fast10Shells 29 := by
  apply shell_from_blocks 0 18554 29 fast10Blocks29 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast10Shell29Block0
  · exact fast10Shell29Block1
  · exact fast10Shell29Block2
  · exact fast10Shell29Block3
  · exact fast10Shell29Block4
  · exact fast10Shell29Block5
  · exact fast10Shell29Block6
  · exact fast10Shell29Block7
  · exact fast10Shell29Block8
  · exact fast10Shell29Block9
  · exact fast10Shell29Block10
  · exact fast10Shell29Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell30 : weightedShellBall 0 18554 30 = fast10Shells 30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell31 : weightedShellBall 0 18554 31 = fast10Shells 31 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast10Blocks32 : Fin 12 → Ball := ![⟨359881304123494355779,66781556363787102950,582⟩,⟨0,0,588⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell32Block0 : fourCells 0 18554 32 0 = fast10Blocks32 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell32Block1 : fourCells 0 18554 32 1 = fast10Blocks32 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell32Block2 : fourCells 0 18554 32 2 = fast10Blocks32 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell32Block3 : fourCells 0 18554 32 3 = fast10Blocks32 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell32Block4 : fourCells 0 18554 32 4 = fast10Blocks32 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell32Block5 : fourCells 0 18554 32 5 = fast10Blocks32 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell32Block6 : fourCells 0 18554 32 6 = fast10Blocks32 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell32Block7 : fourCells 0 18554 32 7 = fast10Blocks32 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell32Block8 : fourCells 0 18554 32 8 = fast10Blocks32 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell32Block9 : fourCells 0 18554 32 9 = fast10Blocks32 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell32Block10 : fourCells 0 18554 32 10 = fast10Blocks32 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell32Block11 : fourCells 0 18554 32 11 = fast10Blocks32 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell32 : weightedShellBall 0 18554 32 = fast10Shells 32 := by
  apply shell_from_blocks 0 18554 32 fast10Blocks32 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast10Shell32Block0
  · exact fast10Shell32Block1
  · exact fast10Shell32Block2
  · exact fast10Shell32Block3
  · exact fast10Shell32Block4
  · exact fast10Shell32Block5
  · exact fast10Shell32Block6
  · exact fast10Shell32Block7
  · exact fast10Shell32Block8
  · exact fast10Shell32Block9
  · exact fast10Shell32Block10
  · exact fast10Shell32Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell33 : weightedShellBall 0 18554 33 = fast10Shells 33 := by decide +kernel

private def fast10Blocks34 : Fin 12 → Ball := ![⟨634364095913293611,110749952269063667,797⟩,⟨0,0,804⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell34Block0 : fourCells 0 18554 34 0 = fast10Blocks34 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell34Block1 : fourCells 0 18554 34 1 = fast10Blocks34 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell34Block2 : fourCells 0 18554 34 2 = fast10Blocks34 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell34Block3 : fourCells 0 18554 34 3 = fast10Blocks34 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell34Block4 : fourCells 0 18554 34 4 = fast10Blocks34 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell34Block5 : fourCells 0 18554 34 5 = fast10Blocks34 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell34Block6 : fourCells 0 18554 34 6 = fast10Blocks34 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell34Block7 : fourCells 0 18554 34 7 = fast10Blocks34 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell34Block8 : fourCells 0 18554 34 8 = fast10Blocks34 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell34Block9 : fourCells 0 18554 34 9 = fast10Blocks34 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell34Block10 : fourCells 0 18554 34 10 = fast10Blocks34 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell34Block11 : fourCells 0 18554 34 11 = fast10Blocks34 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell34 : weightedShellBall 0 18554 34 = fast10Shells 34 := by
  apply shell_from_blocks 0 18554 34 fast10Blocks34 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast10Shell34Block0
  · exact fast10Shell34Block1
  · exact fast10Shell34Block2
  · exact fast10Shell34Block3
  · exact fast10Shell34Block4
  · exact fast10Shell34Block5
  · exact fast10Shell34Block6
  · exact fast10Shell34Block7
  · exact fast10Shell34Block8
  · exact fast10Shell34Block9
  · exact fast10Shell34Block10
  · exact fast10Shell34Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell35 : weightedShellBall 0 18554 35 = fast10Shells 35 := by decide +kernel

private def fast10Blocks36 : Fin 12 → Ball := ![⟨1121511840166818,184860370275901,1111⟩,⟨0,0,812⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell36Block0 : fourCells 0 18554 36 0 = fast10Blocks36 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell36Block1 : fourCells 0 18554 36 1 = fast10Blocks36 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell36Block2 : fourCells 0 18554 36 2 = fast10Blocks36 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell36Block3 : fourCells 0 18554 36 3 = fast10Blocks36 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell36Block4 : fourCells 0 18554 36 4 = fast10Blocks36 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell36Block5 : fourCells 0 18554 36 5 = fast10Blocks36 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell36Block6 : fourCells 0 18554 36 6 = fast10Blocks36 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell36Block7 : fourCells 0 18554 36 7 = fast10Blocks36 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell36Block8 : fourCells 0 18554 36 8 = fast10Blocks36 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell36Block9 : fourCells 0 18554 36 9 = fast10Blocks36 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell36Block10 : fourCells 0 18554 36 10 = fast10Blocks36 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell36Block11 : fourCells 0 18554 36 11 = fast10Blocks36 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell36 : weightedShellBall 0 18554 36 = fast10Shells 36 := by
  apply shell_from_blocks 0 18554 36 fast10Blocks36 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast10Shell36Block0
  · exact fast10Shell36Block1
  · exact fast10Shell36Block2
  · exact fast10Shell36Block3
  · exact fast10Shell36Block4
  · exact fast10Shell36Block5
  · exact fast10Shell36Block6
  · exact fast10Shell36Block7
  · exact fast10Shell36Block8
  · exact fast10Shell36Block9
  · exact fast10Shell36Block10
  · exact fast10Shell36Block11

private def fast10Blocks37 : Fin 12 → Ball := ![⟨47204308418928,7569349232385,1314⟩,⟨0,0,664⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell37Block0 : fourCells 0 18554 37 0 = fast10Blocks37 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell37Block1 : fourCells 0 18554 37 1 = fast10Blocks37 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell37Block2 : fourCells 0 18554 37 2 = fast10Blocks37 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell37Block3 : fourCells 0 18554 37 3 = fast10Blocks37 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell37Block4 : fourCells 0 18554 37 4 = fast10Blocks37 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell37Block5 : fourCells 0 18554 37 5 = fast10Blocks37 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell37Block6 : fourCells 0 18554 37 6 = fast10Blocks37 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell37Block7 : fourCells 0 18554 37 7 = fast10Blocks37 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell37Block8 : fourCells 0 18554 37 8 = fast10Blocks37 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell37Block9 : fourCells 0 18554 37 9 = fast10Blocks37 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell37Block10 : fourCells 0 18554 37 10 = fast10Blocks37 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell37Block11 : fourCells 0 18554 37 11 = fast10Blocks37 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell37 : weightedShellBall 0 18554 37 = fast10Shells 37 := by
  apply shell_from_blocks 0 18554 37 fast10Blocks37 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast10Shell37Block0
  · exact fast10Shell37Block1
  · exact fast10Shell37Block2
  · exact fast10Shell37Block3
  · exact fast10Shell37Block4
  · exact fast10Shell37Block5
  · exact fast10Shell37Block6
  · exact fast10Shell37Block7
  · exact fast10Shell37Block8
  · exact fast10Shell37Block9
  · exact fast10Shell37Block10
  · exact fast10Shell37Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell38 : weightedShellBall 0 18554 38 = fast10Shells 38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell39 : weightedShellBall 0 18554 39 = fast10Shells 39 := by decide +kernel

private def fast10Blocks40 : Fin 12 → Ball := ![⟨3532958469,523827455,2216⟩,⟨0,0,551⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell40Block0 : fourCells 0 18554 40 0 = fast10Blocks40 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell40Block1 : fourCells 0 18554 40 1 = fast10Blocks40 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell40Block2 : fourCells 0 18554 40 2 = fast10Blocks40 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell40Block3 : fourCells 0 18554 40 3 = fast10Blocks40 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell40Block4 : fourCells 0 18554 40 4 = fast10Blocks40 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell40Block5 : fourCells 0 18554 40 5 = fast10Blocks40 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell40Block6 : fourCells 0 18554 40 6 = fast10Blocks40 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell40Block7 : fourCells 0 18554 40 7 = fast10Blocks40 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell40Block8 : fourCells 0 18554 40 8 = fast10Blocks40 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell40Block9 : fourCells 0 18554 40 9 = fast10Blocks40 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell40Block10 : fourCells 0 18554 40 10 = fast10Blocks40 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell40Block11 : fourCells 0 18554 40 11 = fast10Blocks40 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell40 : weightedShellBall 0 18554 40 = fast10Shells 40 := by
  apply shell_from_blocks 0 18554 40 fast10Blocks40 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast10Shell40Block0
  · exact fast10Shell40Block1
  · exact fast10Shell40Block2
  · exact fast10Shell40Block3
  · exact fast10Shell40Block4
  · exact fast10Shell40Block5
  · exact fast10Shell40Block6
  · exact fast10Shell40Block7
  · exact fast10Shell40Block8
  · exact fast10Shell40Block9
  · exact fast10Shell40Block10
  · exact fast10Shell40Block11

private def fast10Blocks41 : Fin 12 → Ball := ![⟨149059477,21559329,2636⟩,⟨0,0,944⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell41Block0 : fourCells 0 18554 41 0 = fast10Blocks41 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell41Block1 : fourCells 0 18554 41 1 = fast10Blocks41 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell41Block2 : fourCells 0 18554 41 2 = fast10Blocks41 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell41Block3 : fourCells 0 18554 41 3 = fast10Blocks41 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell41Block4 : fourCells 0 18554 41 4 = fast10Blocks41 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell41Block5 : fourCells 0 18554 41 5 = fast10Blocks41 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell41Block6 : fourCells 0 18554 41 6 = fast10Blocks41 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell41Block7 : fourCells 0 18554 41 7 = fast10Blocks41 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell41Block8 : fourCells 0 18554 41 8 = fast10Blocks41 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell41Block9 : fourCells 0 18554 41 9 = fast10Blocks41 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell41Block10 : fourCells 0 18554 41 10 = fast10Blocks41 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell41Block11 : fourCells 0 18554 41 11 = fast10Blocks41 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell41 : weightedShellBall 0 18554 41 = fast10Shells 41 := by
  apply shell_from_blocks 0 18554 41 fast10Blocks41 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast10Shell41Block0
  · exact fast10Shell41Block1
  · exact fast10Shell41Block2
  · exact fast10Shell41Block3
  · exact fast10Shell41Block4
  · exact fast10Shell41Block5
  · exact fast10Shell41Block6
  · exact fast10Shell41Block7
  · exact fast10Shell41Block8
  · exact fast10Shell41Block9
  · exact fast10Shell41Block10
  · exact fast10Shell41Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell42 : weightedShellBall 0 18554 42 = fast10Shells 42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell43 : weightedShellBall 0 18554 43 = fast10Shells 43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell44 : weightedShellBall 0 18554 44 = fast10Shells 44 := by decide +kernel

private def fast10Blocks45 : Fin 12 → Ball := ![⟨396,44,5415⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell45Block0 : fourCells 0 18554 45 0 = fast10Blocks45 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell45Block1 : fourCells 0 18554 45 1 = fast10Blocks45 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell45Block2 : fourCells 0 18554 45 2 = fast10Blocks45 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell45Block3 : fourCells 0 18554 45 3 = fast10Blocks45 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell45Block4 : fourCells 0 18554 45 4 = fast10Blocks45 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell45Block5 : fourCells 0 18554 45 5 = fast10Blocks45 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell45Block6 : fourCells 0 18554 45 6 = fast10Blocks45 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell45Block7 : fourCells 0 18554 45 7 = fast10Blocks45 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell45Block8 : fourCells 0 18554 45 8 = fast10Blocks45 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell45Block9 : fourCells 0 18554 45 9 = fast10Blocks45 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell45Block10 : fourCells 0 18554 45 10 = fast10Blocks45 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell45Block11 : fourCells 0 18554 45 11 = fast10Blocks45 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell45 : weightedShellBall 0 18554 45 = fast10Shells 45 := by
  apply shell_from_blocks 0 18554 45 fast10Blocks45 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast10Shell45Block0
  · exact fast10Shell45Block1
  · exact fast10Shell45Block2
  · exact fast10Shell45Block3
  · exact fast10Shell45Block4
  · exact fast10Shell45Block5
  · exact fast10Shell45Block6
  · exact fast10Shell45Block7
  · exact fast10Shell45Block8
  · exact fast10Shell45Block9
  · exact fast10Shell45Block10
  · exact fast10Shell45Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell46 : weightedShellBall 0 18554 46 = fast10Shells 46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell47 : weightedShellBall 0 18554 47 = fast10Shells 47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell48 : weightedShellBall 0 18554 48 = fast10Shells 48 := by decide +kernel

private def fast10Blocks49 : Fin 12 → Ball := ![⟨0,0,9157⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell49Block0 : fourCells 0 18554 49 0 = fast10Blocks49 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell49Block1 : fourCells 0 18554 49 1 = fast10Blocks49 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell49Block2 : fourCells 0 18554 49 2 = fast10Blocks49 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell49Block3 : fourCells 0 18554 49 3 = fast10Blocks49 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell49Block4 : fourCells 0 18554 49 4 = fast10Blocks49 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell49Block5 : fourCells 0 18554 49 5 = fast10Blocks49 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell49Block6 : fourCells 0 18554 49 6 = fast10Blocks49 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell49Block7 : fourCells 0 18554 49 7 = fast10Blocks49 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell49Block8 : fourCells 0 18554 49 8 = fast10Blocks49 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell49Block9 : fourCells 0 18554 49 9 = fast10Blocks49 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell49Block10 : fourCells 0 18554 49 10 = fast10Blocks49 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell49Block11 : fourCells 0 18554 49 11 = fast10Blocks49 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell49 : weightedShellBall 0 18554 49 = fast10Shells 49 := by
  apply shell_from_blocks 0 18554 49 fast10Blocks49 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast10Shell49Block0
  · exact fast10Shell49Block1
  · exact fast10Shell49Block2
  · exact fast10Shell49Block3
  · exact fast10Shell49Block4
  · exact fast10Shell49Block5
  · exact fast10Shell49Block6
  · exact fast10Shell49Block7
  · exact fast10Shell49Block8
  · exact fast10Shell49Block9
  · exact fast10Shell49Block10
  · exact fast10Shell49Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast10Blocks50 : Fin 12 → Ball := ![⟨0,0,10313⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell50Block0 : fourCells 0 18554 50 0 = fast10Blocks50 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell50Block1 : fourCells 0 18554 50 1 = fast10Blocks50 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell50Block2 : fourCells 0 18554 50 2 = fast10Blocks50 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell50Block3 : fourCells 0 18554 50 3 = fast10Blocks50 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell50Block4 : fourCells 0 18554 50 4 = fast10Blocks50 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell50Block5 : fourCells 0 18554 50 5 = fast10Blocks50 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell50Block6 : fourCells 0 18554 50 6 = fast10Blocks50 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell50Block7 : fourCells 0 18554 50 7 = fast10Blocks50 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell50Block8 : fourCells 0 18554 50 8 = fast10Blocks50 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell50Block9 : fourCells 0 18554 50 9 = fast10Blocks50 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell50Block10 : fourCells 0 18554 50 10 = fast10Blocks50 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell50Block11 : fourCells 0 18554 50 11 = fast10Blocks50 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell50 : weightedShellBall 0 18554 50 = fast10Shells 50 := by
  apply shell_from_blocks 0 18554 50 fast10Blocks50 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast10Shell50Block0
  · exact fast10Shell50Block1
  · exact fast10Shell50Block2
  · exact fast10Shell50Block3
  · exact fast10Shell50Block4
  · exact fast10Shell50Block5
  · exact fast10Shell50Block6
  · exact fast10Shell50Block7
  · exact fast10Shell50Block8
  · exact fast10Shell50Block9
  · exact fast10Shell50Block10
  · exact fast10Shell50Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell51 : weightedShellBall 0 18554 51 = fast10Shells 51 := by decide +kernel

private def fast10Blocks52 : Fin 12 → Ball := ![⟨0,0,10225⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell52Block0 : fourCells 0 18554 52 0 = fast10Blocks52 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell52Block1 : fourCells 0 18554 52 1 = fast10Blocks52 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell52Block2 : fourCells 0 18554 52 2 = fast10Blocks52 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell52Block3 : fourCells 0 18554 52 3 = fast10Blocks52 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell52Block4 : fourCells 0 18554 52 4 = fast10Blocks52 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell52Block5 : fourCells 0 18554 52 5 = fast10Blocks52 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell52Block6 : fourCells 0 18554 52 6 = fast10Blocks52 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell52Block7 : fourCells 0 18554 52 7 = fast10Blocks52 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell52Block8 : fourCells 0 18554 52 8 = fast10Blocks52 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell52Block9 : fourCells 0 18554 52 9 = fast10Blocks52 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell52Block10 : fourCells 0 18554 52 10 = fast10Blocks52 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell52Block11 : fourCells 0 18554 52 11 = fast10Blocks52 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell52 : weightedShellBall 0 18554 52 = fast10Shells 52 := by
  apply shell_from_blocks 0 18554 52 fast10Blocks52 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast10Shell52Block0
  · exact fast10Shell52Block1
  · exact fast10Shell52Block2
  · exact fast10Shell52Block3
  · exact fast10Shell52Block4
  · exact fast10Shell52Block5
  · exact fast10Shell52Block6
  · exact fast10Shell52Block7
  · exact fast10Shell52Block8
  · exact fast10Shell52Block9
  · exact fast10Shell52Block10
  · exact fast10Shell52Block11

private def fast10Blocks53 : Fin 12 → Ball := ![⟨0,0,12350⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell53Block0 : fourCells 0 18554 53 0 = fast10Blocks53 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell53Block1 : fourCells 0 18554 53 1 = fast10Blocks53 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell53Block2 : fourCells 0 18554 53 2 = fast10Blocks53 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell53Block3 : fourCells 0 18554 53 3 = fast10Blocks53 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell53Block4 : fourCells 0 18554 53 4 = fast10Blocks53 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell53Block5 : fourCells 0 18554 53 5 = fast10Blocks53 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell53Block6 : fourCells 0 18554 53 6 = fast10Blocks53 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell53Block7 : fourCells 0 18554 53 7 = fast10Blocks53 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell53Block8 : fourCells 0 18554 53 8 = fast10Blocks53 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell53Block9 : fourCells 0 18554 53 9 = fast10Blocks53 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell53Block10 : fourCells 0 18554 53 10 = fast10Blocks53 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell53Block11 : fourCells 0 18554 53 11 = fast10Blocks53 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell53 : weightedShellBall 0 18554 53 = fast10Shells 53 := by
  apply shell_from_blocks 0 18554 53 fast10Blocks53 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast10Shell53Block0
  · exact fast10Shell53Block1
  · exact fast10Shell53Block2
  · exact fast10Shell53Block3
  · exact fast10Shell53Block4
  · exact fast10Shell53Block5
  · exact fast10Shell53Block6
  · exact fast10Shell53Block7
  · exact fast10Shell53Block8
  · exact fast10Shell53Block9
  · exact fast10Shell53Block10
  · exact fast10Shell53Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell54 : weightedShellBall 0 18554 54 = fast10Shells 54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell55 : weightedShellBall 0 18554 55 = fast10Shells 55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell56 : weightedShellBall 0 18554 56 = fast10Shells 56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell57 : weightedShellBall 0 18554 57 = fast10Shells 57 := by decide +kernel

private def fast10Blocks58 : Fin 12 → Ball := ![⟨0,0,17179⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell58Block0 : fourCells 0 18554 58 0 = fast10Blocks58 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell58Block1 : fourCells 0 18554 58 1 = fast10Blocks58 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell58Block2 : fourCells 0 18554 58 2 = fast10Blocks58 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell58Block3 : fourCells 0 18554 58 3 = fast10Blocks58 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell58Block4 : fourCells 0 18554 58 4 = fast10Blocks58 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell58Block5 : fourCells 0 18554 58 5 = fast10Blocks58 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell58Block6 : fourCells 0 18554 58 6 = fast10Blocks58 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell58Block7 : fourCells 0 18554 58 7 = fast10Blocks58 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell58Block8 : fourCells 0 18554 58 8 = fast10Blocks58 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell58Block9 : fourCells 0 18554 58 9 = fast10Blocks58 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell58Block10 : fourCells 0 18554 58 10 = fast10Blocks58 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell58Block11 : fourCells 0 18554 58 11 = fast10Blocks58 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell58 : weightedShellBall 0 18554 58 = fast10Shells 58 := by
  apply shell_from_blocks 0 18554 58 fast10Blocks58 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast10Shell58Block0
  · exact fast10Shell58Block1
  · exact fast10Shell58Block2
  · exact fast10Shell58Block3
  · exact fast10Shell58Block4
  · exact fast10Shell58Block5
  · exact fast10Shell58Block6
  · exact fast10Shell58Block7
  · exact fast10Shell58Block8
  · exact fast10Shell58Block9
  · exact fast10Shell58Block10
  · exact fast10Shell58Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell59 : weightedShellBall 0 18554 59 = fast10Shells 59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shell60 : weightedShellBall 0 18554 60 = fast10Shells 60 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast10Shells_correct : ∀ n : Fin 61, weightedShellBall 0 18554 n.val = fast10Shells n := by
  intro n
  fin_cases n
  · exact fast10Shell0
  · exact fast10Shell1
  · exact fast10Shell2
  · exact fast10Shell3
  · exact fast10Shell4
  · exact fast10Shell5
  · exact fast10Shell6
  · exact fast10Shell7
  · exact fast10Shell8
  · exact fast10Shell9
  · exact fast10Shell10
  · exact fast10Shell11
  · exact fast10Shell12
  · exact fast10Shell13
  · exact fast10Shell14
  · exact fast10Shell15
  · exact fast10Shell16
  · exact fast10Shell17
  · exact fast10Shell18
  · exact fast10Shell19
  · exact fast10Shell20
  · exact fast10Shell21
  · exact fast10Shell22
  · exact fast10Shell23
  · exact fast10Shell24
  · exact fast10Shell25
  · exact fast10Shell26
  · exact fast10Shell27
  · exact fast10Shell28
  · exact fast10Shell29
  · exact fast10Shell30
  · exact fast10Shell31
  · exact fast10Shell32
  · exact fast10Shell33
  · exact fast10Shell34
  · exact fast10Shell35
  · exact fast10Shell36
  · exact fast10Shell37
  · exact fast10Shell38
  · exact fast10Shell39
  · exact fast10Shell40
  · exact fast10Shell41
  · exact fast10Shell42
  · exact fast10Shell43
  · exact fast10Shell44
  · exact fast10Shell45
  · exact fast10Shell46
  · exact fast10Shell47
  · exact fast10Shell48
  · exact fast10Shell49
  · exact fast10Shell50
  · exact fast10Shell51
  · exact fast10Shell52
  · exact fast10Shell53
  · exact fast10Shell54
  · exact fast10Shell55
  · exact fast10Shell56
  · exact fast10Shell57
  · exact fast10Shell58
  · exact fast10Shell59
  · exact fast10Shell60

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private def endpointCert10 : endpointGuard 0 5 false := by
  have h := endpointSum_eq_table 0 18554 fast10Shells fast10Shells_correct
  unfold endpointGuard
  rw [show endpointMilli 0 5 false = 18554 by decide, h]
  decide +kernel

end A263979EndpointRuntime
namespace A263979EndpointRuntime

def fast11Shells : Fin 61 → Ball := ![⟨0,0,0⟩,⟨549195848001303828804589882094802932178887951036319430752169288,15825385341484271759559780630132220418542996456153369918670321364,15460032⟩,⟨-557850811972987104233512626401678570123211758089552849215870832,-2646931013409502416919645253490028688194927108926900951136355840,10978528⟩,⟨0,0,0⟩,⟨9035972034501233904744984646427289904928445932593989631291520,15682146794454952187522725189226215374964352017975524035360128,8685888⟩,⟨-380874859670284590409341411960187877771630049780842038724528,-501913024910667037005837952456946703599196970421956943699224,17896872⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-140788211242283761971427912017377113386342863337619598080,-108830156998651570199247722788711793645772569741009917184,6619904⟩,⟨7391854694655197379327274598369556580663165277653545132,5033732895648091318754705930165710092642934844619789732,14461416⟩,⟨210539892909366270131007159739812477082923662650725120,128209652104387057509250066155829611449104216970769376,13827968⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-61739257015291625687163044546687486436265951168216,-28598927770520450060443589155433754920550831508200,199951416⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨4598494480422492124733445905575527118658942976,1721225057448959805735900543087512620472326144,5219328⟩,⟨238155094935946244947491147652149259545101464,83795301766612030530212447980061426950443584,9101008⟩,⟨-9881723920041686324314995568483558591489680,-3280346037282224867325507494561268967405968,11430720⟩,⟨0,0,0⟩,⟨-11670021840723356367257864410705252455424,-3480878758199442613419451887831970388352,11114880⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-2762170934666637758217802775358432,-657397495766220721222812684650496,75776844⟩,⟨255533282042969864181566574784864,58456638222614019653678316632288,159022080⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1604975449095521476261905288,328881954291369517768642792,20510496⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-1474068576278156245983232,-273551042576126306881536,4792320⟩,⟨0,0,0⟩,⟨-3268233485017448259872,-570612734083396103904,8248352⟩,⟨0,0,0⟩,⟨5813900929608850944,958365143877805632,9968832⟩,⟨408221764377189352,65463087552128536,17105744⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨12662093950464,1877494535168,9916928⟩,⟨-1811366693584,-262002734224,43504160⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-1796256,-199584,24562440⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,87943828⟩,⟨0,0,70795296⟩,⟨0,0,0⟩,⟨0,0,155747200⟩,⟨0,0,122620728⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,22540160⟩,⟨0,0,0⟩,⟨0,0,0⟩]

end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell0 : weightedShellBall 0 18555 0 = fast11Shells 0 := by decide +kernel

private def fast11Blocks1 : Fin 12 → Ball := ![⟨2173398614875322738182418440106965596375930138204712038577625642,2968099143273776005113708685905357683066209724636087979203108123,1471⟩,⟨-1952749805403418998587950958075755000147941879785347171346647445,35496979451048660135439863759764223303547516117829402385742634,776⟩,⟨16770375611846085369369054622224249615831273176394196451949399,909286150406489220048168519760054794011141947369857802553439931,539⟩,⟨-99512379496968997410483559622706908824994613536555457031806753,34434934051097842712255057823569781034098472260777337833004873,177⟩,⟨-573325252080736415120139957810730061371286954913529789824358,9010507658357460350847209876018032464134314507767869269341949,391⟩,⟨-34521832838828619832350331997568151058848303215522578771540,18494751037768819856543655981599421153540215251082673643260,445⟩,⟨3499217778772243558583907355125851258516804386715584544,125778799039827248102177628818441424663042904804664714031,1694⟩,⟨-753084250206684994164741348569733088517516896432467,461937974984018038894006272887359557623659828873204,2229⟩,⟨160710110292809463951216806672696683058552002,4907437156484052110101048050523687186576168310,20714⟩,⟨-99770983489985698206148217273309534,51734056517991410092320815790652162,27676⟩,⟨-185428936830032198877168,2112115714234538888891864,1729180⟩,⟨0,0,2079716⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell1Block0 : fourCells 0 18555 1 0 = fast11Blocks1 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell1Block1 : fourCells 0 18555 1 1 = fast11Blocks1 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell1Block2 : fourCells 0 18555 1 2 = fast11Blocks1 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell1Block3 : fourCells 0 18555 1 3 = fast11Blocks1 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell1Block4 : fourCells 0 18555 1 4 = fast11Blocks1 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell1Block5 : fourCells 0 18555 1 5 = fast11Blocks1 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell1Block6 : fourCells 0 18555 1 6 = fast11Blocks1 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell1Block7 : fourCells 0 18555 1 7 = fast11Blocks1 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell1Block8 : fourCells 0 18555 1 8 = fast11Blocks1 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell1Block9 : fourCells 0 18555 1 9 = fast11Blocks1 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell1Block10 : fourCells 0 18555 1 10 = fast11Blocks1 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell1Block11 : fourCells 0 18555 1 11 = fast11Blocks1 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell1 : weightedShellBall 0 18555 1 = fast11Shells 1 := by
  apply shell_from_blocks 0 18555 1 fast11Blocks1 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast11Shell1Block0
  · exact fast11Shell1Block1
  · exact fast11Shell1Block2
  · exact fast11Shell1Block3
  · exact fast11Shell1Block4
  · exact fast11Shell1Block5
  · exact fast11Shell1Block6
  · exact fast11Shell1Block7
  · exact fast11Shell1Block8
  · exact fast11Shell1Block9
  · exact fast11Shell1Block10
  · exact fast11Shell1Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast11Blocks2 : Fin 12 → Ball := ![⟨49566470571599772179975726902087282410520705618978489714280790,152936243728147058753948490341484118995360134658543052090341001,107⟩,⟨-15062006845692186402819628870500376122734420543897848025071863,10938505309831138271893045230978919317213411408038133750201342,75⟩,⟨366093564728839722103032507415533005504385188175738212488310,1553515832772996619031014900027439299782020785988230791190778,151⟩,⟨-4888598090234205062323551640035919495123688000977184280982,4902372631218187695355664302295217921031640664480510716263,158⟩,⟨7055869140458107362822625940971715104451987149444870719,21094594653082868195963639683152192682137316793236984348,468⟩,⟨-103638017094696069078887237193010653989680504479112,116835320249197830947654897270107407164995057208240,557⟩,⟨279385065423412167055562824620731067829614070,821792528397868885618613065468370581797391148,4362⟩,⟨-14216713531256911914252950456555767,13877796513463714656363706419149782,5718⟩,⟨77181800866064045125762,366776145481335792839338,299864⟩,⟨0,0,374698⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell2Block0 : fourCells 0 18555 2 0 = fast11Blocks2 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell2Block1 : fourCells 0 18555 2 1 = fast11Blocks2 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell2Block2 : fourCells 0 18555 2 2 = fast11Blocks2 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell2Block3 : fourCells 0 18555 2 3 = fast11Blocks2 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell2Block4 : fourCells 0 18555 2 4 = fast11Blocks2 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell2Block5 : fourCells 0 18555 2 5 = fast11Blocks2 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell2Block6 : fourCells 0 18555 2 6 = fast11Blocks2 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell2Block7 : fourCells 0 18555 2 7 = fast11Blocks2 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell2Block8 : fourCells 0 18555 2 8 = fast11Blocks2 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell2Block9 : fourCells 0 18555 2 9 = fast11Blocks2 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell2Block10 : fourCells 0 18555 2 10 = fast11Blocks2 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell2Block11 : fourCells 0 18555 2 11 = fast11Blocks2 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell2 : weightedShellBall 0 18555 2 = fast11Shells 2 := by
  apply shell_from_blocks 0 18555 2 fast11Blocks2 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast11Shell2Block0
  · exact fast11Shell2Block1
  · exact fast11Shell2Block2
  · exact fast11Shell2Block3
  · exact fast11Shell2Block4
  · exact fast11Shell2Block5
  · exact fast11Shell2Block6
  · exact fast11Shell2Block7
  · exact fast11Shell2Block8
  · exact fast11Shell2Block9
  · exact fast11Shell2Block10
  · exact fast11Shell2Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell3 : weightedShellBall 0 18555 3 = fast11Shells 3 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast11Blocks4 : Fin 12 → Ball := ![⟨141759708742281008846462361906604297008977828665568806561174,243949909054474451392546683815877712041517136861293368510575,72⟩,⟨-574923222956794466245883984469225058121183116071546121881,1080429224742962945551088333142289825102205012247693547125,72⟩,⟨2277531282590884109969015483695752199068086088632846877,3205359053227202811650429671459884206661769474012036108,169⟩,⟨-11525114991763001590608055424121859072969202054754,25087861747955923843112320424803223692590897523508,178⟩,⟨89489076941444847496069895422753923312665783,124641177231581919987452474014976899062022864,978⟩,⟨-1691431803616226268796026275907215,3077935845547644173837064589995491,1205⟩,⟨31903959176267359998946,58070584131297939416831,59135⟩,⟨0,0,73908⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell4Block0 : fourCells 0 18555 4 0 = fast11Blocks4 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell4Block1 : fourCells 0 18555 4 1 = fast11Blocks4 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell4Block2 : fourCells 0 18555 4 2 = fast11Blocks4 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell4Block3 : fourCells 0 18555 4 3 = fast11Blocks4 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell4Block4 : fourCells 0 18555 4 4 = fast11Blocks4 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell4Block5 : fourCells 0 18555 4 5 = fast11Blocks4 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell4Block6 : fourCells 0 18555 4 6 = fast11Blocks4 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell4Block7 : fourCells 0 18555 4 7 = fast11Blocks4 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell4Block8 : fourCells 0 18555 4 8 = fast11Blocks4 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell4Block9 : fourCells 0 18555 4 9 = fast11Blocks4 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell4Block10 : fourCells 0 18555 4 10 = fast11Blocks4 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell4Block11 : fourCells 0 18555 4 11 = fast11Blocks4 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell4 : weightedShellBall 0 18555 4 = fast11Shells 4 := by
  apply shell_from_blocks 0 18555 4 fast11Blocks4 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast11Shell4Block0
  · exact fast11Shell4Block1
  · exact fast11Shell4Block2
  · exact fast11Shell4Block3
  · exact fast11Shell4Block4
  · exact fast11Shell4Block5
  · exact fast11Shell4Block6
  · exact fast11Shell4Block7
  · exact fast11Shell4Block8
  · exact fast11Shell4Block9
  · exact fast11Shell4Block10
  · exact fast11Shell4Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast11Blocks5 : Fin 12 → Ball := ![⟨6804744025796533248190834623183434679057257910015738046629,8953730302550734950869232818048237570384184757267602277483,72⟩,⟨-3411391987183681956362764727556838898214898032600833307,8997641479735814794205318667079624060685475671864552625,74⟩,⟨4146017780731247177490277910282667076826689653099592,4643658286253200934373259627060788928797962366990253,183⟩,⟨-619754734871771978040360830256560528471115946,1725784476134998395326919927863913864251598517,195⟩,⟨277176208247615288094513355977066530498,335170214075189134024385493055282502986,1648⟩,⟨-8089882697174080868012215,16540799611747730033527124,2042⟩,⟨331661547687,554972545641,250490⟩,⟨0,0,64883⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell5Block0 : fourCells 0 18555 5 0 = fast11Blocks5 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell5Block1 : fourCells 0 18555 5 1 = fast11Blocks5 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell5Block2 : fourCells 0 18555 5 2 = fast11Blocks5 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell5Block3 : fourCells 0 18555 5 3 = fast11Blocks5 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell5Block4 : fourCells 0 18555 5 4 = fast11Blocks5 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell5Block5 : fourCells 0 18555 5 5 = fast11Blocks5 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell5Block6 : fourCells 0 18555 5 6 = fast11Blocks5 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell5Block7 : fourCells 0 18555 5 7 = fast11Blocks5 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell5Block8 : fourCells 0 18555 5 8 = fast11Blocks5 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell5Block9 : fourCells 0 18555 5 9 = fast11Blocks5 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell5Block10 : fourCells 0 18555 5 10 = fast11Blocks5 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell5Block11 : fourCells 0 18555 5 11 = fast11Blocks5 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell5 : weightedShellBall 0 18555 5 = fast11Shells 5 := by
  apply shell_from_blocks 0 18555 5 fast11Blocks5 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast11Shell5Block0
  · exact fast11Shell5Block1
  · exact fast11Shell5Block2
  · exact fast11Shell5Block3
  · exact fast11Shell5Block4
  · exact fast11Shell5Block5
  · exact fast11Shell5Block6
  · exact fast11Shell5Block7
  · exact fast11Shell5Block8
  · exact fast11Shell5Block9
  · exact fast11Shell5Block10
  · exact fast11Shell5Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell6 : weightedShellBall 0 18555 6 = fast11Shells 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell7 : weightedShellBall 0 18555 7 = fast11Shells 7 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast11Blocks8 : Fin 12 → Ball := ![⟨549954610208124024701794816056401201003883952254741465,425112965061649794430247146153477717756580428079063417,76⟩,⟨-660064494945573051387549045161466508839699547068,4835697849904597187660179847102177586355993086518,78⟩,⟨21541866072274763438990110319984089708505946,16482997062769078030824836166247343608188423,272⟩,⟨-127910628475181333389357049682158,607532779247605281168270840659975,297⟩,⟨8380641431964698558370,8182547216702029821656,11354⟩,⟨0,0,13782⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell8Block0 : fourCells 0 18555 8 0 = fast11Blocks8 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell8Block1 : fourCells 0 18555 8 1 = fast11Blocks8 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell8Block2 : fourCells 0 18555 8 2 = fast11Blocks8 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell8Block3 : fourCells 0 18555 8 3 = fast11Blocks8 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell8Block4 : fourCells 0 18555 8 4 = fast11Blocks8 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell8Block5 : fourCells 0 18555 8 5 = fast11Blocks8 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell8Block6 : fourCells 0 18555 8 6 = fast11Blocks8 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell8Block7 : fourCells 0 18555 8 7 = fast11Blocks8 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell8Block8 : fourCells 0 18555 8 8 = fast11Blocks8 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell8Block9 : fourCells 0 18555 8 9 = fast11Blocks8 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell8Block10 : fourCells 0 18555 8 10 = fast11Blocks8 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell8Block11 : fourCells 0 18555 8 11 = fast11Blocks8 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell8 : weightedShellBall 0 18555 8 = fast11Shells 8 := by
  apply shell_from_blocks 0 18555 8 fast11Blocks8 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast11Shell8Block0
  · exact fast11Shell8Block1
  · exact fast11Shell8Block2
  · exact fast11Shell8Block3
  · exact fast11Shell8Block4
  · exact fast11Shell8Block5
  · exact fast11Shell8Block6
  · exact fast11Shell8Block7
  · exact fast11Shell8Block8
  · exact fast11Shell8Block9
  · exact fast11Shell8Block10
  · exact fast11Shell8Block11

private def fast11Blocks9 : Fin 12 → Ball := ![⟨22814369845752487087764189161788643590680274895795431,15536173176720705112667257424212234931900249003003931,78⟩,⟨-3504261206964336910283191375391578005810271293,39464142226536058405847091356444246681252782069,80⟩,⟨37106849805058182747386763212675822253638,26239088171533282534815395067178450342019,327⟩,⟨-8054031208752231155353049900,43971364402131814947511901276,361⟩,⟨26530918092350967,24881236512278698,23005⟩,⟨0,0,20783⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell9Block0 : fourCells 0 18555 9 0 = fast11Blocks9 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell9Block1 : fourCells 0 18555 9 1 = fast11Blocks9 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell9Block2 : fourCells 0 18555 9 2 = fast11Blocks9 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell9Block3 : fourCells 0 18555 9 3 = fast11Blocks9 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell9Block4 : fourCells 0 18555 9 4 = fast11Blocks9 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell9Block5 : fourCells 0 18555 9 5 = fast11Blocks9 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell9Block6 : fourCells 0 18555 9 6 = fast11Blocks9 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell9Block7 : fourCells 0 18555 9 7 = fast11Blocks9 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell9Block8 : fourCells 0 18555 9 8 = fast11Blocks9 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell9Block9 : fourCells 0 18555 9 9 = fast11Blocks9 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell9Block10 : fourCells 0 18555 9 10 = fast11Blocks9 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell9Block11 : fourCells 0 18555 9 11 = fast11Blocks9 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell9 : weightedShellBall 0 18555 9 = fast11Shells 9 := by
  apply shell_from_blocks 0 18555 9 fast11Blocks9 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast11Shell9Block0
  · exact fast11Shell9Block1
  · exact fast11Shell9Block2
  · exact fast11Shell9Block3
  · exact fast11Shell9Block4
  · exact fast11Shell9Block5
  · exact fast11Shell9Block6
  · exact fast11Shell9Block7
  · exact fast11Shell9Block8
  · exact fast11Shell9Block9
  · exact fast11Shell9Block10
  · exact fast11Shell9Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast11Blocks10 : Fin 12 → Ball := ![⟨939910252337497921399830532604792434217881743407427,572364194570839400308989786739250594427414787909250,80⟩,⟨-16135034036787141198986428549754751285752691,323752274659805782160781322619038445231735408,81⟩,⟨64107043592630024072188849967558691186,42446622951558890174907764006412906251,409⟩,⟨-518273229192987712628114,3213491215596414854689831,446⟩,⟨84618830072,76824235909,47408⟩,⟨0,0,13308⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell10Block0 : fourCells 0 18555 10 0 = fast11Blocks10 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell10Block1 : fourCells 0 18555 10 1 = fast11Blocks10 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell10Block2 : fourCells 0 18555 10 2 = fast11Blocks10 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell10Block3 : fourCells 0 18555 10 3 = fast11Blocks10 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell10Block4 : fourCells 0 18555 10 4 = fast11Blocks10 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell10Block5 : fourCells 0 18555 10 5 = fast11Blocks10 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell10Block6 : fourCells 0 18555 10 6 = fast11Blocks10 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell10Block7 : fourCells 0 18555 10 7 = fast11Blocks10 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell10Block8 : fourCells 0 18555 10 8 = fast11Blocks10 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell10Block9 : fourCells 0 18555 10 9 = fast11Blocks10 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell10Block10 : fourCells 0 18555 10 10 = fast11Blocks10 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell10Block11 : fourCells 0 18555 10 11 = fast11Blocks10 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell10 : weightedShellBall 0 18555 10 = fast11Shells 10 := by
  apply shell_from_blocks 0 18555 10 fast11Blocks10 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast11Shell10Block0
  · exact fast11Shell10Block1
  · exact fast11Shell10Block2
  · exact fast11Shell10Block3
  · exact fast11Shell10Block4
  · exact fast11Shell10Block5
  · exact fast11Shell10Block6
  · exact fast11Shell10Block7
  · exact fast11Shell10Block8
  · exact fast11Shell10Block9
  · exact fast11Shell10Block10
  · exact fast11Shell10Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell11 : weightedShellBall 0 18555 11 = fast11Shells 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell12 : weightedShellBall 0 18555 12 = fast11Shells 12 := by decide +kernel

private def fast11Blocks13 : Fin 12 → Ball := ![⟨64852160724150916285915847659147279584471486433,30040890330831453076794647008591475880906428235,88⟩,⟨6197429686170457234580104937201023148,184421120322664768241464923834341319989,90⟩,⟨337958909966238462727280277355,193443514535063089435212633883,903⟩,⟨-152034771003,1312303096368,995⟩,⟨0,0,207957⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell13Block0 : fourCells 0 18555 13 0 = fast11Blocks13 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell13Block1 : fourCells 0 18555 13 1 = fast11Blocks13 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell13Block2 : fourCells 0 18555 13 2 = fast11Blocks13 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell13Block3 : fourCells 0 18555 13 3 = fast11Blocks13 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell13Block4 : fourCells 0 18555 13 4 = fast11Blocks13 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell13Block5 : fourCells 0 18555 13 5 = fast11Blocks13 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell13Block6 : fourCells 0 18555 13 6 = fast11Blocks13 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell13Block7 : fourCells 0 18555 13 7 = fast11Blocks13 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell13Block8 : fourCells 0 18555 13 8 = fast11Blocks13 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell13Block9 : fourCells 0 18555 13 9 = fast11Blocks13 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell13Block10 : fourCells 0 18555 13 10 = fast11Blocks13 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell13Block11 : fourCells 0 18555 13 11 = fast11Blocks13 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell13 : weightedShellBall 0 18555 13 = fast11Shells 13 := by
  apply shell_from_blocks 0 18555 13 fast11Blocks13 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast11Shell13Block0
  · exact fast11Shell13Block1
  · exact fast11Shell13Block2
  · exact fast11Shell13Block3
  · exact fast11Shell13Block4
  · exact fast11Shell13Block5
  · exact fast11Shell13Block6
  · exact fast11Shell13Block7
  · exact fast11Shell13Block8
  · exact fast11Shell13Block9
  · exact fast11Shell13Block10
  · exact fast11Shell13Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell14 : weightedShellBall 0 18555 14 = fast11Shells 14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell15 : weightedShellBall 0 18555 15 = fast11Shells 15 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast11Blocks16 : Fin 12 → Ball := ![⟨4490717266028002735628193998098363872481452,1680883845055667186004093856926412525708560,102⟩,⟨9587229929973737770084165678191,109332624283918204857911320028017,104⟩,⟨1838031295152663655731,953312324575197693429,2338⟩,⟨0,0,2553⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell16Block0 : fourCells 0 18555 16 0 = fast11Blocks16 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell16Block1 : fourCells 0 18555 16 1 = fast11Blocks16 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell16Block2 : fourCells 0 18555 16 2 = fast11Blocks16 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell16Block3 : fourCells 0 18555 16 3 = fast11Blocks16 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell16Block4 : fourCells 0 18555 16 4 = fast11Blocks16 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell16Block5 : fourCells 0 18555 16 5 = fast11Blocks16 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell16Block6 : fourCells 0 18555 16 6 = fast11Blocks16 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell16Block7 : fourCells 0 18555 16 7 = fast11Blocks16 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell16Block8 : fourCells 0 18555 16 8 = fast11Blocks16 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell16Block9 : fourCells 0 18555 16 9 = fast11Blocks16 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell16Block10 : fourCells 0 18555 16 10 = fast11Blocks16 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell16Block11 : fourCells 0 18555 16 11 = fast11Blocks16 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell16 : weightedShellBall 0 18555 16 = fast11Shells 16 := by
  apply shell_from_blocks 0 18555 16 fast11Blocks16 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast11Shell16Block0
  · exact fast11Shell16Block1
  · exact fast11Shell16Block2
  · exact fast11Shell16Block3
  · exact fast11Shell16Block4
  · exact fast11Shell16Block5
  · exact fast11Shell16Block6
  · exact fast11Shell16Block7
  · exact fast11Shell16Block8
  · exact fast11Shell16Block9
  · exact fast11Shell16Block10
  · exact fast11Shell16Block11

private def fast11Blocks17 : Fin 12 → Ball := ![⟨184903024018497692437702153997304051052694,65058464103587364247184011651789789450735,108⟩,⟨94112645750454618600473145920,925081816643886003983826145435,112⟩,⟨3251362472230106589,1642701416933278398,3281⟩,⟨0,0,3565⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell17Block0 : fourCells 0 18555 17 0 = fast11Blocks17 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell17Block1 : fourCells 0 18555 17 1 = fast11Blocks17 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell17Block2 : fourCells 0 18555 17 2 = fast11Blocks17 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell17Block3 : fourCells 0 18555 17 3 = fast11Blocks17 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell17Block4 : fourCells 0 18555 17 4 = fast11Blocks17 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell17Block5 : fourCells 0 18555 17 5 = fast11Blocks17 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell17Block6 : fourCells 0 18555 17 6 = fast11Blocks17 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell17Block7 : fourCells 0 18555 17 7 = fast11Blocks17 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell17Block8 : fourCells 0 18555 17 8 = fast11Blocks17 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell17Block9 : fourCells 0 18555 17 9 = fast11Blocks17 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell17Block10 : fourCells 0 18555 17 10 = fast11Blocks17 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell17Block11 : fourCells 0 18555 17 11 = fast11Blocks17 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell17 : weightedShellBall 0 18555 17 = fast11Shells 17 := by
  apply shell_from_blocks 0 18555 17 fast11Blocks17 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast11Shell17Block0
  · exact fast11Shell17Block1
  · exact fast11Shell17Block2
  · exact fast11Shell17Block3
  · exact fast11Shell17Block4
  · exact fast11Shell17Block5
  · exact fast11Shell17Block6
  · exact fast11Shell17Block7
  · exact fast11Shell17Block8
  · exact fast11Shell17Block9
  · exact fast11Shell17Block10
  · exact fast11Shell17Block11

private def fast11Blocks18 : Fin 12 → Ball := ![⟨7624786975339909850633717475320733012234,2531131201598803692159922898379455881135,114⟩,⟨897498374760993445721937465,7851298060373249358802497623,118⟩,⟨5766174562482006,2844978770145475,4645⟩,⟨0,0,3943⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell18Block0 : fourCells 0 18555 18 0 = fast11Blocks18 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell18Block1 : fourCells 0 18555 18 1 = fast11Blocks18 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell18Block2 : fourCells 0 18555 18 2 = fast11Blocks18 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell18Block3 : fourCells 0 18555 18 3 = fast11Blocks18 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell18Block4 : fourCells 0 18555 18 4 = fast11Blocks18 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell18Block5 : fourCells 0 18555 18 5 = fast11Blocks18 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell18Block6 : fourCells 0 18555 18 6 = fast11Blocks18 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell18Block7 : fourCells 0 18555 18 7 = fast11Blocks18 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell18Block8 : fourCells 0 18555 18 8 = fast11Blocks18 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell18Block9 : fourCells 0 18555 18 9 = fast11Blocks18 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell18Block10 : fourCells 0 18555 18 10 = fast11Blocks18 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell18Block11 : fourCells 0 18555 18 11 = fast11Blocks18 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell18 : weightedShellBall 0 18555 18 = fast11Shells 18 := by
  apply shell_from_blocks 0 18555 18 fast11Blocks18 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast11Shell18Block0
  · exact fast11Shell18Block1
  · exact fast11Shell18Block2
  · exact fast11Shell18Block3
  · exact fast11Shell18Block4
  · exact fast11Shell18Block5
  · exact fast11Shell18Block6
  · exact fast11Shell18Block7
  · exact fast11Shell18Block8
  · exact fast11Shell18Block9
  · exact fast11Shell18Block10
  · exact fast11Shell18Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell19 : weightedShellBall 0 18555 19 = fast11Shells 19 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast11Blocks20 : Fin 12 → Ball := ![⟨13024577947235811317024040832140991403,3884909328347022032443231124081289550,134⟩,⟨77485719111393688988726,570170033835706371437053,138⟩,⟨18260703415,8645454634,9478⟩,⟨0,0,2655⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell20Block0 : fourCells 0 18555 20 0 = fast11Blocks20 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell20Block1 : fourCells 0 18555 20 1 = fast11Blocks20 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell20Block2 : fourCells 0 18555 20 2 = fast11Blocks20 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell20Block3 : fourCells 0 18555 20 3 = fast11Blocks20 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell20Block4 : fourCells 0 18555 20 4 = fast11Blocks20 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell20Block5 : fourCells 0 18555 20 5 = fast11Blocks20 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell20Block6 : fourCells 0 18555 20 6 = fast11Blocks20 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell20Block7 : fourCells 0 18555 20 7 = fast11Blocks20 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell20Block8 : fourCells 0 18555 20 8 = fast11Blocks20 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell20Block9 : fourCells 0 18555 20 9 = fast11Blocks20 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell20Block10 : fourCells 0 18555 20 10 = fast11Blocks20 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell20Block11 : fourCells 0 18555 20 11 = fast11Blocks20 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell20 : weightedShellBall 0 18555 20 = fast11Shells 20 := by
  apply shell_from_blocks 0 18555 20 fast11Blocks20 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast11Shell20Block0
  · exact fast11Shell20Block1
  · exact fast11Shell20Block2
  · exact fast11Shell20Block3
  · exact fast11Shell20Block4
  · exact fast11Shell20Block5
  · exact fast11Shell20Block6
  · exact fast11Shell20Block7
  · exact fast11Shell20Block8
  · exact fast11Shell20Block9
  · exact fast11Shell20Block10
  · exact fast11Shell20Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell21 : weightedShellBall 0 18555 21 = fast11Shells 21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell22 : weightedShellBall 0 18555 22 = fast11Shells 22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell23 : weightedShellBall 0 18555 23 = fast11Shells 23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell24 : weightedShellBall 0 18555 24 = fast11Shells 24 := by decide +kernel

private def fast11Blocks25 : Fin 12 → Ball := ![⟨1609656721833704982636614946261,383098773756538855212632546526,220⟩,⟨4669796927491,26618843376930,225⟩,⟨0,0,43714⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell25Block0 : fourCells 0 18555 25 0 = fast11Blocks25 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell25Block1 : fourCells 0 18555 25 1 = fast11Blocks25 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell25Block2 : fourCells 0 18555 25 2 = fast11Blocks25 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell25Block3 : fourCells 0 18555 25 3 = fast11Blocks25 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell25Block4 : fourCells 0 18555 25 4 = fast11Blocks25 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell25Block5 : fourCells 0 18555 25 5 = fast11Blocks25 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell25Block6 : fourCells 0 18555 25 6 = fast11Blocks25 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell25Block7 : fourCells 0 18555 25 7 = fast11Blocks25 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell25Block8 : fourCells 0 18555 25 8 = fast11Blocks25 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell25Block9 : fourCells 0 18555 25 9 = fast11Blocks25 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell25Block10 : fourCells 0 18555 25 10 = fast11Blocks25 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell25Block11 : fourCells 0 18555 25 11 = fast11Blocks25 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell25 : weightedShellBall 0 18555 25 = fast11Shells 25 := by
  apply shell_from_blocks 0 18555 25 fast11Blocks25 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast11Shell25Block0
  · exact fast11Shell25Block1
  · exact fast11Shell25Block2
  · exact fast11Shell25Block3
  · exact fast11Shell25Block4
  · exact fast11Shell25Block5
  · exact fast11Shell25Block6
  · exact fast11Shell25Block7
  · exact fast11Shell25Block8
  · exact fast11Shell25Block9
  · exact fast11Shell25Block10
  · exact fast11Shell25Block11

private def fast11Blocks26 : Fin 12 → Ball := ![⟨67104328267586623955533841402,15351007936610824259107732421,250⟩,⟨41726288531,229778380140,255⟩,⟨0,0,41255⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell26Block0 : fourCells 0 18555 26 0 = fast11Blocks26 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell26Block1 : fourCells 0 18555 26 1 = fast11Blocks26 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell26Block2 : fourCells 0 18555 26 2 = fast11Blocks26 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell26Block3 : fourCells 0 18555 26 3 = fast11Blocks26 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell26Block4 : fourCells 0 18555 26 4 = fast11Blocks26 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell26Block5 : fourCells 0 18555 26 5 = fast11Blocks26 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell26Block6 : fourCells 0 18555 26 6 = fast11Blocks26 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell26Block7 : fourCells 0 18555 26 7 = fast11Blocks26 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell26Block8 : fourCells 0 18555 26 8 = fast11Blocks26 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell26Block9 : fourCells 0 18555 26 9 = fast11Blocks26 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell26Block10 : fourCells 0 18555 26 10 = fast11Blocks26 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell26Block11 : fourCells 0 18555 26 11 = fast11Blocks26 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell26 : weightedShellBall 0 18555 26 = fast11Shells 26 := by
  apply shell_from_blocks 0 18555 26 fast11Blocks26 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast11Shell26Block0
  · exact fast11Shell26Block1
  · exact fast11Shell26Block2
  · exact fast11Shell26Block3
  · exact fast11Shell26Block4
  · exact fast11Shell26Block5
  · exact fast11Shell26Block6
  · exact fast11Shell26Block7
  · exact fast11Shell26Block8
  · exact fast11Shell26Block9
  · exact fast11Shell26Block10
  · exact fast11Shell26Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell27 : weightedShellBall 0 18555 27 = fast11Shells 27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell28 : weightedShellBall 0 18555 28 = fast11Shells 28 := by decide +kernel

private def fast11Blocks29 : Fin 12 → Ball := ![⟨4893217832608297183695866,1002688885034663163779749,371⟩,⟨29455,149040,379⟩,⟨0,0,61782⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell29Block0 : fourCells 0 18555 29 0 = fast11Blocks29 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell29Block1 : fourCells 0 18555 29 1 = fast11Blocks29 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell29Block2 : fourCells 0 18555 29 2 = fast11Blocks29 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell29Block3 : fourCells 0 18555 29 3 = fast11Blocks29 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell29Block4 : fourCells 0 18555 29 4 = fast11Blocks29 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell29Block5 : fourCells 0 18555 29 5 = fast11Blocks29 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell29Block6 : fourCells 0 18555 29 6 = fast11Blocks29 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell29Block7 : fourCells 0 18555 29 7 = fast11Blocks29 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell29Block8 : fourCells 0 18555 29 8 = fast11Blocks29 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell29Block9 : fourCells 0 18555 29 9 = fast11Blocks29 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell29Block10 : fourCells 0 18555 29 10 = fast11Blocks29 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell29Block11 : fourCells 0 18555 29 11 = fast11Blocks29 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell29 : weightedShellBall 0 18555 29 = fast11Shells 29 := by
  apply shell_from_blocks 0 18555 29 fast11Blocks29 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast11Shell29Block0
  · exact fast11Shell29Block1
  · exact fast11Shell29Block2
  · exact fast11Shell29Block3
  · exact fast11Shell29Block4
  · exact fast11Shell29Block5
  · exact fast11Shell29Block6
  · exact fast11Shell29Block7
  · exact fast11Shell29Block8
  · exact fast11Shell29Block9
  · exact fast11Shell29Block10
  · exact fast11Shell29Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell30 : weightedShellBall 0 18555 30 = fast11Shells 30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell31 : weightedShellBall 0 18555 31 = fast11Shells 31 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast11Blocks32 : Fin 12 → Ball := ![⟨359880023505409239742,66784922503937086641,582⟩,⟨0,0,588⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell32Block0 : fourCells 0 18555 32 0 = fast11Blocks32 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell32Block1 : fourCells 0 18555 32 1 = fast11Blocks32 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell32Block2 : fourCells 0 18555 32 2 = fast11Blocks32 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell32Block3 : fourCells 0 18555 32 3 = fast11Blocks32 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell32Block4 : fourCells 0 18555 32 4 = fast11Blocks32 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell32Block5 : fourCells 0 18555 32 5 = fast11Blocks32 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell32Block6 : fourCells 0 18555 32 6 = fast11Blocks32 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell32Block7 : fourCells 0 18555 32 7 = fast11Blocks32 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell32Block8 : fourCells 0 18555 32 8 = fast11Blocks32 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell32Block9 : fourCells 0 18555 32 9 = fast11Blocks32 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell32Block10 : fourCells 0 18555 32 10 = fast11Blocks32 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell32Block11 : fourCells 0 18555 32 11 = fast11Blocks32 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell32 : weightedShellBall 0 18555 32 = fast11Shells 32 := by
  apply shell_from_blocks 0 18555 32 fast11Blocks32 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast11Shell32Block0
  · exact fast11Shell32Block1
  · exact fast11Shell32Block2
  · exact fast11Shell32Block3
  · exact fast11Shell32Block4
  · exact fast11Shell32Block5
  · exact fast11Shell32Block6
  · exact fast11Shell32Block7
  · exact fast11Shell32Block8
  · exact fast11Shell32Block9
  · exact fast11Shell32Block10
  · exact fast11Shell32Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell33 : weightedShellBall 0 18555 33 = fast11Shells 33 := by decide +kernel

private def fast11Blocks34 : Fin 12 → Ball := ![⟨634362089483200361,110755577267739927,797⟩,⟨0,0,804⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell34Block0 : fourCells 0 18555 34 0 = fast11Blocks34 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell34Block1 : fourCells 0 18555 34 1 = fast11Blocks34 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell34Block2 : fourCells 0 18555 34 2 = fast11Blocks34 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell34Block3 : fourCells 0 18555 34 3 = fast11Blocks34 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell34Block4 : fourCells 0 18555 34 4 = fast11Blocks34 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell34Block5 : fourCells 0 18555 34 5 = fast11Blocks34 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell34Block6 : fourCells 0 18555 34 6 = fast11Blocks34 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell34Block7 : fourCells 0 18555 34 7 = fast11Blocks34 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell34Block8 : fourCells 0 18555 34 8 = fast11Blocks34 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell34Block9 : fourCells 0 18555 34 9 = fast11Blocks34 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell34Block10 : fourCells 0 18555 34 10 = fast11Blocks34 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell34Block11 : fourCells 0 18555 34 11 = fast11Blocks34 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell34 : weightedShellBall 0 18555 34 = fast11Shells 34 := by
  apply shell_from_blocks 0 18555 34 fast11Blocks34 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast11Shell34Block0
  · exact fast11Shell34Block1
  · exact fast11Shell34Block2
  · exact fast11Shell34Block3
  · exact fast11Shell34Block4
  · exact fast11Shell34Block5
  · exact fast11Shell34Block6
  · exact fast11Shell34Block7
  · exact fast11Shell34Block8
  · exact fast11Shell34Block9
  · exact fast11Shell34Block10
  · exact fast11Shell34Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell35 : weightedShellBall 0 18555 35 = fast11Shells 35 := by decide +kernel

private def fast11Blocks36 : Fin 12 → Ball := ![⟨1121508666977016,184869819420873,1111⟩,⟨0,0,812⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell36Block0 : fourCells 0 18555 36 0 = fast11Blocks36 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell36Block1 : fourCells 0 18555 36 1 = fast11Blocks36 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell36Block2 : fourCells 0 18555 36 2 = fast11Blocks36 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell36Block3 : fourCells 0 18555 36 3 = fast11Blocks36 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell36Block4 : fourCells 0 18555 36 4 = fast11Blocks36 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell36Block5 : fourCells 0 18555 36 5 = fast11Blocks36 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell36Block6 : fourCells 0 18555 36 6 = fast11Blocks36 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell36Block7 : fourCells 0 18555 36 7 = fast11Blocks36 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell36Block8 : fourCells 0 18555 36 8 = fast11Blocks36 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell36Block9 : fourCells 0 18555 36 9 = fast11Blocks36 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell36Block10 : fourCells 0 18555 36 10 = fast11Blocks36 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell36Block11 : fourCells 0 18555 36 11 = fast11Blocks36 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell36 : weightedShellBall 0 18555 36 = fast11Shells 36 := by
  apply shell_from_blocks 0 18555 36 fast11Blocks36 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast11Shell36Block0
  · exact fast11Shell36Block1
  · exact fast11Shell36Block2
  · exact fast11Shell36Block3
  · exact fast11Shell36Block4
  · exact fast11Shell36Block5
  · exact fast11Shell36Block6
  · exact fast11Shell36Block7
  · exact fast11Shell36Block8
  · exact fast11Shell36Block9
  · exact fast11Shell36Block10
  · exact fast11Shell36Block11

private def fast11Blocks37 : Fin 12 → Ball := ![⟨47204181819749,7569737228507,1314⟩,⟨0,0,664⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell37Block0 : fourCells 0 18555 37 0 = fast11Blocks37 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell37Block1 : fourCells 0 18555 37 1 = fast11Blocks37 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell37Block2 : fourCells 0 18555 37 2 = fast11Blocks37 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell37Block3 : fourCells 0 18555 37 3 = fast11Blocks37 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell37Block4 : fourCells 0 18555 37 4 = fast11Blocks37 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell37Block5 : fourCells 0 18555 37 5 = fast11Blocks37 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell37Block6 : fourCells 0 18555 37 6 = fast11Blocks37 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell37Block7 : fourCells 0 18555 37 7 = fast11Blocks37 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell37Block8 : fourCells 0 18555 37 8 = fast11Blocks37 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell37Block9 : fourCells 0 18555 37 9 = fast11Blocks37 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell37Block10 : fourCells 0 18555 37 10 = fast11Blocks37 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell37Block11 : fourCells 0 18555 37 11 = fast11Blocks37 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell37 : weightedShellBall 0 18555 37 = fast11Shells 37 := by
  apply shell_from_blocks 0 18555 37 fast11Blocks37 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast11Shell37Block0
  · exact fast11Shell37Block1
  · exact fast11Shell37Block2
  · exact fast11Shell37Block3
  · exact fast11Shell37Block4
  · exact fast11Shell37Block5
  · exact fast11Shell37Block6
  · exact fast11Shell37Block7
  · exact fast11Shell37Block8
  · exact fast11Shell37Block9
  · exact fast11Shell37Block10
  · exact fast11Shell37Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell38 : weightedShellBall 0 18555 38 = fast11Shells 38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell39 : weightedShellBall 0 18555 39 = fast11Shells 39 := by decide +kernel

private def fast11Blocks40 : Fin 12 → Ball := ![⟨3532950321,523854502,2216⟩,⟨0,0,551⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell40Block0 : fourCells 0 18555 40 0 = fast11Blocks40 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell40Block1 : fourCells 0 18555 40 1 = fast11Blocks40 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell40Block2 : fourCells 0 18555 40 2 = fast11Blocks40 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell40Block3 : fourCells 0 18555 40 3 = fast11Blocks40 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell40Block4 : fourCells 0 18555 40 4 = fast11Blocks40 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell40Block5 : fourCells 0 18555 40 5 = fast11Blocks40 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell40Block6 : fourCells 0 18555 40 6 = fast11Blocks40 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell40Block7 : fourCells 0 18555 40 7 = fast11Blocks40 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell40Block8 : fourCells 0 18555 40 8 = fast11Blocks40 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell40Block9 : fourCells 0 18555 40 9 = fast11Blocks40 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell40Block10 : fourCells 0 18555 40 10 = fast11Blocks40 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell40Block11 : fourCells 0 18555 40 11 = fast11Blocks40 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell40 : weightedShellBall 0 18555 40 = fast11Shells 40 := by
  apply shell_from_blocks 0 18555 40 fast11Blocks40 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast11Shell40Block0
  · exact fast11Shell40Block1
  · exact fast11Shell40Block2
  · exact fast11Shell40Block3
  · exact fast11Shell40Block4
  · exact fast11Shell40Block5
  · exact fast11Shell40Block6
  · exact fast11Shell40Block7
  · exact fast11Shell40Block8
  · exact fast11Shell40Block9
  · exact fast11Shell40Block10
  · exact fast11Shell40Block11

private def fast11Blocks41 : Fin 12 → Ball := ![⟨149059142,21560462,2636⟩,⟨0,0,944⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell41Block0 : fourCells 0 18555 41 0 = fast11Blocks41 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell41Block1 : fourCells 0 18555 41 1 = fast11Blocks41 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell41Block2 : fourCells 0 18555 41 2 = fast11Blocks41 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell41Block3 : fourCells 0 18555 41 3 = fast11Blocks41 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell41Block4 : fourCells 0 18555 41 4 = fast11Blocks41 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell41Block5 : fourCells 0 18555 41 5 = fast11Blocks41 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell41Block6 : fourCells 0 18555 41 6 = fast11Blocks41 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell41Block7 : fourCells 0 18555 41 7 = fast11Blocks41 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell41Block8 : fourCells 0 18555 41 8 = fast11Blocks41 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell41Block9 : fourCells 0 18555 41 9 = fast11Blocks41 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell41Block10 : fourCells 0 18555 41 10 = fast11Blocks41 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell41Block11 : fourCells 0 18555 41 11 = fast11Blocks41 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell41 : weightedShellBall 0 18555 41 = fast11Shells 41 := by
  apply shell_from_blocks 0 18555 41 fast11Blocks41 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast11Shell41Block0
  · exact fast11Shell41Block1
  · exact fast11Shell41Block2
  · exact fast11Shell41Block3
  · exact fast11Shell41Block4
  · exact fast11Shell41Block5
  · exact fast11Shell41Block6
  · exact fast11Shell41Block7
  · exact fast11Shell41Block8
  · exact fast11Shell41Block9
  · exact fast11Shell41Block10
  · exact fast11Shell41Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell42 : weightedShellBall 0 18555 42 = fast11Shells 42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell43 : weightedShellBall 0 18555 43 = fast11Shells 43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell44 : weightedShellBall 0 18555 44 = fast11Shells 44 := by decide +kernel

private def fast11Blocks45 : Fin 12 → Ball := ![⟨396,44,5415⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell45Block0 : fourCells 0 18555 45 0 = fast11Blocks45 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell45Block1 : fourCells 0 18555 45 1 = fast11Blocks45 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell45Block2 : fourCells 0 18555 45 2 = fast11Blocks45 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell45Block3 : fourCells 0 18555 45 3 = fast11Blocks45 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell45Block4 : fourCells 0 18555 45 4 = fast11Blocks45 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell45Block5 : fourCells 0 18555 45 5 = fast11Blocks45 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell45Block6 : fourCells 0 18555 45 6 = fast11Blocks45 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell45Block7 : fourCells 0 18555 45 7 = fast11Blocks45 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell45Block8 : fourCells 0 18555 45 8 = fast11Blocks45 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell45Block9 : fourCells 0 18555 45 9 = fast11Blocks45 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell45Block10 : fourCells 0 18555 45 10 = fast11Blocks45 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell45Block11 : fourCells 0 18555 45 11 = fast11Blocks45 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell45 : weightedShellBall 0 18555 45 = fast11Shells 45 := by
  apply shell_from_blocks 0 18555 45 fast11Blocks45 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast11Shell45Block0
  · exact fast11Shell45Block1
  · exact fast11Shell45Block2
  · exact fast11Shell45Block3
  · exact fast11Shell45Block4
  · exact fast11Shell45Block5
  · exact fast11Shell45Block6
  · exact fast11Shell45Block7
  · exact fast11Shell45Block8
  · exact fast11Shell45Block9
  · exact fast11Shell45Block10
  · exact fast11Shell45Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell46 : weightedShellBall 0 18555 46 = fast11Shells 46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell47 : weightedShellBall 0 18555 47 = fast11Shells 47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell48 : weightedShellBall 0 18555 48 = fast11Shells 48 := by decide +kernel

private def fast11Blocks49 : Fin 12 → Ball := ![⟨0,0,9157⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell49Block0 : fourCells 0 18555 49 0 = fast11Blocks49 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell49Block1 : fourCells 0 18555 49 1 = fast11Blocks49 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell49Block2 : fourCells 0 18555 49 2 = fast11Blocks49 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell49Block3 : fourCells 0 18555 49 3 = fast11Blocks49 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell49Block4 : fourCells 0 18555 49 4 = fast11Blocks49 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell49Block5 : fourCells 0 18555 49 5 = fast11Blocks49 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell49Block6 : fourCells 0 18555 49 6 = fast11Blocks49 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell49Block7 : fourCells 0 18555 49 7 = fast11Blocks49 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell49Block8 : fourCells 0 18555 49 8 = fast11Blocks49 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell49Block9 : fourCells 0 18555 49 9 = fast11Blocks49 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell49Block10 : fourCells 0 18555 49 10 = fast11Blocks49 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell49Block11 : fourCells 0 18555 49 11 = fast11Blocks49 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell49 : weightedShellBall 0 18555 49 = fast11Shells 49 := by
  apply shell_from_blocks 0 18555 49 fast11Blocks49 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast11Shell49Block0
  · exact fast11Shell49Block1
  · exact fast11Shell49Block2
  · exact fast11Shell49Block3
  · exact fast11Shell49Block4
  · exact fast11Shell49Block5
  · exact fast11Shell49Block6
  · exact fast11Shell49Block7
  · exact fast11Shell49Block8
  · exact fast11Shell49Block9
  · exact fast11Shell49Block10
  · exact fast11Shell49Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast11Blocks50 : Fin 12 → Ball := ![⟨0,0,10314⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell50Block0 : fourCells 0 18555 50 0 = fast11Blocks50 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell50Block1 : fourCells 0 18555 50 1 = fast11Blocks50 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell50Block2 : fourCells 0 18555 50 2 = fast11Blocks50 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell50Block3 : fourCells 0 18555 50 3 = fast11Blocks50 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell50Block4 : fourCells 0 18555 50 4 = fast11Blocks50 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell50Block5 : fourCells 0 18555 50 5 = fast11Blocks50 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell50Block6 : fourCells 0 18555 50 6 = fast11Blocks50 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell50Block7 : fourCells 0 18555 50 7 = fast11Blocks50 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell50Block8 : fourCells 0 18555 50 8 = fast11Blocks50 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell50Block9 : fourCells 0 18555 50 9 = fast11Blocks50 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell50Block10 : fourCells 0 18555 50 10 = fast11Blocks50 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell50Block11 : fourCells 0 18555 50 11 = fast11Blocks50 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell50 : weightedShellBall 0 18555 50 = fast11Shells 50 := by
  apply shell_from_blocks 0 18555 50 fast11Blocks50 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast11Shell50Block0
  · exact fast11Shell50Block1
  · exact fast11Shell50Block2
  · exact fast11Shell50Block3
  · exact fast11Shell50Block4
  · exact fast11Shell50Block5
  · exact fast11Shell50Block6
  · exact fast11Shell50Block7
  · exact fast11Shell50Block8
  · exact fast11Shell50Block9
  · exact fast11Shell50Block10
  · exact fast11Shell50Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell51 : weightedShellBall 0 18555 51 = fast11Shells 51 := by decide +kernel

private def fast11Blocks52 : Fin 12 → Ball := ![⟨0,0,10225⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell52Block0 : fourCells 0 18555 52 0 = fast11Blocks52 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell52Block1 : fourCells 0 18555 52 1 = fast11Blocks52 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell52Block2 : fourCells 0 18555 52 2 = fast11Blocks52 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell52Block3 : fourCells 0 18555 52 3 = fast11Blocks52 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell52Block4 : fourCells 0 18555 52 4 = fast11Blocks52 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell52Block5 : fourCells 0 18555 52 5 = fast11Blocks52 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell52Block6 : fourCells 0 18555 52 6 = fast11Blocks52 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell52Block7 : fourCells 0 18555 52 7 = fast11Blocks52 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell52Block8 : fourCells 0 18555 52 8 = fast11Blocks52 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell52Block9 : fourCells 0 18555 52 9 = fast11Blocks52 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell52Block10 : fourCells 0 18555 52 10 = fast11Blocks52 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell52Block11 : fourCells 0 18555 52 11 = fast11Blocks52 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell52 : weightedShellBall 0 18555 52 = fast11Shells 52 := by
  apply shell_from_blocks 0 18555 52 fast11Blocks52 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast11Shell52Block0
  · exact fast11Shell52Block1
  · exact fast11Shell52Block2
  · exact fast11Shell52Block3
  · exact fast11Shell52Block4
  · exact fast11Shell52Block5
  · exact fast11Shell52Block6
  · exact fast11Shell52Block7
  · exact fast11Shell52Block8
  · exact fast11Shell52Block9
  · exact fast11Shell52Block10
  · exact fast11Shell52Block11

private def fast11Blocks53 : Fin 12 → Ball := ![⟨0,0,12351⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell53Block0 : fourCells 0 18555 53 0 = fast11Blocks53 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell53Block1 : fourCells 0 18555 53 1 = fast11Blocks53 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell53Block2 : fourCells 0 18555 53 2 = fast11Blocks53 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell53Block3 : fourCells 0 18555 53 3 = fast11Blocks53 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell53Block4 : fourCells 0 18555 53 4 = fast11Blocks53 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell53Block5 : fourCells 0 18555 53 5 = fast11Blocks53 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell53Block6 : fourCells 0 18555 53 6 = fast11Blocks53 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell53Block7 : fourCells 0 18555 53 7 = fast11Blocks53 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell53Block8 : fourCells 0 18555 53 8 = fast11Blocks53 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell53Block9 : fourCells 0 18555 53 9 = fast11Blocks53 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell53Block10 : fourCells 0 18555 53 10 = fast11Blocks53 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell53Block11 : fourCells 0 18555 53 11 = fast11Blocks53 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell53 : weightedShellBall 0 18555 53 = fast11Shells 53 := by
  apply shell_from_blocks 0 18555 53 fast11Blocks53 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast11Shell53Block0
  · exact fast11Shell53Block1
  · exact fast11Shell53Block2
  · exact fast11Shell53Block3
  · exact fast11Shell53Block4
  · exact fast11Shell53Block5
  · exact fast11Shell53Block6
  · exact fast11Shell53Block7
  · exact fast11Shell53Block8
  · exact fast11Shell53Block9
  · exact fast11Shell53Block10
  · exact fast11Shell53Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell54 : weightedShellBall 0 18555 54 = fast11Shells 54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell55 : weightedShellBall 0 18555 55 = fast11Shells 55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell56 : weightedShellBall 0 18555 56 = fast11Shells 56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell57 : weightedShellBall 0 18555 57 = fast11Shells 57 := by decide +kernel

private def fast11Blocks58 : Fin 12 → Ball := ![⟨0,0,17180⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell58Block0 : fourCells 0 18555 58 0 = fast11Blocks58 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell58Block1 : fourCells 0 18555 58 1 = fast11Blocks58 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell58Block2 : fourCells 0 18555 58 2 = fast11Blocks58 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell58Block3 : fourCells 0 18555 58 3 = fast11Blocks58 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell58Block4 : fourCells 0 18555 58 4 = fast11Blocks58 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell58Block5 : fourCells 0 18555 58 5 = fast11Blocks58 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell58Block6 : fourCells 0 18555 58 6 = fast11Blocks58 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell58Block7 : fourCells 0 18555 58 7 = fast11Blocks58 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell58Block8 : fourCells 0 18555 58 8 = fast11Blocks58 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell58Block9 : fourCells 0 18555 58 9 = fast11Blocks58 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell58Block10 : fourCells 0 18555 58 10 = fast11Blocks58 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell58Block11 : fourCells 0 18555 58 11 = fast11Blocks58 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell58 : weightedShellBall 0 18555 58 = fast11Shells 58 := by
  apply shell_from_blocks 0 18555 58 fast11Blocks58 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast11Shell58Block0
  · exact fast11Shell58Block1
  · exact fast11Shell58Block2
  · exact fast11Shell58Block3
  · exact fast11Shell58Block4
  · exact fast11Shell58Block5
  · exact fast11Shell58Block6
  · exact fast11Shell58Block7
  · exact fast11Shell58Block8
  · exact fast11Shell58Block9
  · exact fast11Shell58Block10
  · exact fast11Shell58Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell59 : weightedShellBall 0 18555 59 = fast11Shells 59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shell60 : weightedShellBall 0 18555 60 = fast11Shells 60 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast11Shells_correct : ∀ n : Fin 61, weightedShellBall 0 18555 n.val = fast11Shells n := by
  intro n
  fin_cases n
  · exact fast11Shell0
  · exact fast11Shell1
  · exact fast11Shell2
  · exact fast11Shell3
  · exact fast11Shell4
  · exact fast11Shell5
  · exact fast11Shell6
  · exact fast11Shell7
  · exact fast11Shell8
  · exact fast11Shell9
  · exact fast11Shell10
  · exact fast11Shell11
  · exact fast11Shell12
  · exact fast11Shell13
  · exact fast11Shell14
  · exact fast11Shell15
  · exact fast11Shell16
  · exact fast11Shell17
  · exact fast11Shell18
  · exact fast11Shell19
  · exact fast11Shell20
  · exact fast11Shell21
  · exact fast11Shell22
  · exact fast11Shell23
  · exact fast11Shell24
  · exact fast11Shell25
  · exact fast11Shell26
  · exact fast11Shell27
  · exact fast11Shell28
  · exact fast11Shell29
  · exact fast11Shell30
  · exact fast11Shell31
  · exact fast11Shell32
  · exact fast11Shell33
  · exact fast11Shell34
  · exact fast11Shell35
  · exact fast11Shell36
  · exact fast11Shell37
  · exact fast11Shell38
  · exact fast11Shell39
  · exact fast11Shell40
  · exact fast11Shell41
  · exact fast11Shell42
  · exact fast11Shell43
  · exact fast11Shell44
  · exact fast11Shell45
  · exact fast11Shell46
  · exact fast11Shell47
  · exact fast11Shell48
  · exact fast11Shell49
  · exact fast11Shell50
  · exact fast11Shell51
  · exact fast11Shell52
  · exact fast11Shell53
  · exact fast11Shell54
  · exact fast11Shell55
  · exact fast11Shell56
  · exact fast11Shell57
  · exact fast11Shell58
  · exact fast11Shell59
  · exact fast11Shell60

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private def endpointCert11 : endpointGuard 0 5 true := by
  have h := endpointSum_eq_table 0 18555 fast11Shells fast11Shells_correct
  unfold endpointGuard
  rw [show endpointMilli 0 5 true = 18555 by decide, h]
  decide +kernel

end A263979EndpointRuntime
theorem OMA.solution : OMA.R_oeis_a263979_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro i hlo hhi
  have h (b : Bool) : A263979Quadrature.endpointGuard 0 i b := by
    apply (A263979EndpointRuntime.endpointGuard_agrees 0 i b).mp
    have ih : i=4 ∨ i=5 := by
      have e : i.val = 4 ∨ i.val = 5 := by omega
      rcases e with e|e
      · exact Or.inl (Fin.ext e)
      · exact Or.inr (Fin.ext e)
    rcases ih with rfl|rfl <;> cases b
    · exact A263979EndpointRuntime.endpointCert08
    · exact A263979EndpointRuntime.endpointCert09
    · exact A263979EndpointRuntime.endpointCert10
    · exact A263979EndpointRuntime.endpointCert11
  simpa [A263979Hecke.thetaUpper,A263979Hecke.harmonicTheta,
    A263979Hecke.thetaGeneratorTerm,A263979Known.left,A263979Known.right,
    A263979Known.upperMillis] using A263979Quadrature.sign_at 0 i h
