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

def fast12Shells : Fin 61 → Ball := ![⟨0,0,0⟩,⟨481378335562001307271485751820323437941405064950296650232501192,14811486276423425268310371666474894977888055628822721982555442200,16832556⟩,⟨-489158529839730694024199450295857212826120013805390577691321024,-2487812360608881133679873125495737254293456900858372729988550128,12947440⟩,⟨0,0,0⟩,⟨8128758982573300003730004923202959367993486082563622569943680,15151580130634085743654713261381386497095860675398311202033280,8864960⟩,⟨-348438254552402865015684956713018799451877467712878730033840,-492757558947824336356809365312110545907143375365416177953664,18473112⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-133713880005478709515768290832753260260306367834890987008,-110631046062651330716933001797532267146782702843340389376,6133504⟩,⟨7076962161276970585066193600173334478590691353676259380,5155313121895525397645872579898478125819084866113190452,13151484⟩,⟨202872352801499819218505163391432526974505823886146464,132096473301018860679859765475582360563006319038109120,13241984⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-60264359303239007602719967029645487513339926781480,-29825209338934488003202111654007060173181201602472,225590680⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨4521759080713230899843253387267716162052106240,1807564048336264077833734175788659184825759744,5452800⟩,⟨234587989294631321628956391400397193931211000,88144139913759436054529943138818538754840200,9537640⟩,⟨-9748205291352233678835893576599616458248576,-3455490130757545480146198146183059856749392,11845440⟩,⟨0,0,0⟩,⟨-11539961395448953277645316457923287805696,-3675144928441069840070251809107395043584,11503744⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-2741888399048855323048172023841208,-696652989258878500905724606224000,80293356⟩,⟨253791472552720294464803126694336,61979034412912830546807172012608,177616544⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1596094945828727084692085528,349135420625031333560153392,26730688⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-1467320712776647475314688,-290667947694221236482048,5382144⟩,⟨0,0,0⟩,⟨-3254929041550293099104,-606618063634658146624,9304512⟩,⟨0,0,0⟩,⟨5792720462270028288,1019263802272108992,11352960⟩,⟨406811827225006176,69635791013067640,19068840⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨12624533691392,1998122484736,11031552⟩,⟨-1806246995224,-278874267224,48377112⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-1886976,-358344,27315792⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,96539408⟩,⟨0,0,77988768⟩,⟨0,0,0⟩,⟨0,0,167338752⟩,⟨0,0,131009888⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,24302176⟩,⟨0,0,0⟩,⟨0,0,0⟩]

end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell0 : weightedShellBall 0 19805 0 = fast12Shells 0 := by decide +kernel

private def fast12Blocks1 : Fin 12 → Ball := ![⟨2234779064283627899425210241783627037683499273558081877879618621,3835967889930485552512622674489394694695326019906556692155577053,1600⟩,⟨-1376383354440069166381441914319776096874200124938847936643772231,-641860840611126588660720649245811938617437503494427091222706899,785⟩,⟨-681374745318176374018491513114737654402704919018722216983484805,594611396596867642963567602278641585383631356892296414721695363,580⟩,⟨-48367266718255688870764834372320191046089505607255627713314409,-83639978153097065232974559652809777853318739909812955341740046,175⟩,⟨-8316958798882141632206127445567777832871333788894011451844561,-2169880727727186523388895604254460614539662135444910210458524,383⟩,⟨7907654026490029519850376713551412886260396872636735238695,-36912482783006855754927981252572118362297959900128867276193,416⟩,⟨-62772509857571164759804042430133872595015019756480634424,-105446301150059608622937687859548649354979907386517616084,1721⟩,⟨739164335283451912946758928544009389160435091854104,-461876433892357543388084674918674479279497631207076,2233⟩,⟨1501927042833801028780344172936935853398081048,-4632257347224415682910073967977748298113909318,24152⟩,⟨104436632967783321928418615637257192,40307840730942513354123482659134274,32462⟩,⟨2032706396844293089126068,-585782010775825992632000,1898500⟩,⟨0,0,2245132⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell1Block0 : fourCells 0 19805 1 0 = fast12Blocks1 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell1Block1 : fourCells 0 19805 1 1 = fast12Blocks1 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell1Block2 : fourCells 0 19805 1 2 = fast12Blocks1 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell1Block3 : fourCells 0 19805 1 3 = fast12Blocks1 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell1Block4 : fourCells 0 19805 1 4 = fast12Blocks1 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell1Block5 : fourCells 0 19805 1 5 = fast12Blocks1 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell1Block6 : fourCells 0 19805 1 6 = fast12Blocks1 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell1Block7 : fourCells 0 19805 1 7 = fast12Blocks1 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell1Block8 : fourCells 0 19805 1 8 = fast12Blocks1 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell1Block9 : fourCells 0 19805 1 9 = fast12Blocks1 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell1Block10 : fourCells 0 19805 1 10 = fast12Blocks1 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell1Block11 : fourCells 0 19805 1 11 = fast12Blocks1 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell1 : weightedShellBall 0 19805 1 = fast12Shells 1 := by
  apply shell_from_blocks 0 19805 1 fast12Blocks1 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast12Shell1Block0
  · exact fast12Shell1Block1
  · exact fast12Shell1Block2
  · exact fast12Shell1Block3
  · exact fast12Shell1Block4
  · exact fast12Shell1Block5
  · exact fast12Shell1Block6
  · exact fast12Shell1Block7
  · exact fast12Shell1Block8
  · exact fast12Shell1Block9
  · exact fast12Shell1Block10
  · exact fast12Shell1Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast12Blocks2 : Fin 12 → Ball := ![⟨48482147807153913835573385290478382846249329874902851425432514,152337788681155057644916179263513113395369442113469542604114576,111⟩,⟨-16967175167751633186162933128110472897967726871288920235027723,1958294647966005287291693852433023364390266694843671999153805,77⟩,⟨-937113381692099773995658406650815544684096718580036565167201,1196066186899005315144187941831228604628347023895146953329397,152⟩,⟨-5429625593405437075922497157803740640610992836159439658628,-3879737775861978669457186845792997233083758554303924269455,159⟩,⟨-21517110716121969243137619546685068703715749940845656859,2759963234654942267549264293454876808932349004802710672,457⟩,⟨-22890294333545822997888425016872977848345632161345,-152369499116303736265598841414911332826617363596539,515⟩,⟨-645523616668336182429217697214375439873995566,-569516497326346609587643475183539736065852937,4475⟩,⟨13885402677930842718371506109934644,-14100078999261477915417381023529322,5765⟩,⟨48036760241396162007728,-370860270571032357775814,352668⟩,⟨0,0,444836⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell2Block0 : fourCells 0 19805 2 0 = fast12Blocks2 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell2Block1 : fourCells 0 19805 2 1 = fast12Blocks2 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell2Block2 : fourCells 0 19805 2 2 = fast12Blocks2 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell2Block3 : fourCells 0 19805 2 3 = fast12Blocks2 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell2Block4 : fourCells 0 19805 2 4 = fast12Blocks2 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell2Block5 : fourCells 0 19805 2 5 = fast12Blocks2 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell2Block6 : fourCells 0 19805 2 6 = fast12Blocks2 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell2Block7 : fourCells 0 19805 2 7 = fast12Blocks2 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell2Block8 : fourCells 0 19805 2 8 = fast12Blocks2 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell2Block9 : fourCells 0 19805 2 9 = fast12Blocks2 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell2Block10 : fourCells 0 19805 2 10 = fast12Blocks2 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell2Block11 : fourCells 0 19805 2 11 = fast12Blocks2 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell2 : weightedShellBall 0 19805 2 = fast12Shells 2 := by
  apply shell_from_blocks 0 19805 2 fast12Blocks2 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast12Shell2Block0
  · exact fast12Shell2Block1
  · exact fast12Shell2Block2
  · exact fast12Shell2Block3
  · exact fast12Shell2Block4
  · exact fast12Shell2Block5
  · exact fast12Shell2Block6
  · exact fast12Shell2Block7
  · exact fast12Shell2Block8
  · exact fast12Shell2Block9
  · exact fast12Shell2Block10
  · exact fast12Shell2Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell3 : weightedShellBall 0 19805 3 = fast12Shells 3 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast12Blocks4 : Fin 12 → Ball := ![⟨128024155877634424552284117444865282394142404452565333379572,236132239828643383358463741167292518882016334791837933339214,72⟩,⟨-1011230267252132298610744723130401678449877973313343732410,607516110511575048220502699837373278108441387169819945754,74⟩,⟨-1066481354084788392929748097238466182231394674978425525,3683609012024421438162279335715212744429974260437868906,170⟩,⟨-26320257126661561594055122550268992937557731768779,-7009457692992210816666676397060069093719616200257,182⟩,⟨-137780337553144996670251928144907913430410730,64609474702623222018112416801599914424263491,954⟩,⟨-1309539609265653118644707540639472,-3243936785037217304986616970060953,1083⟩,⟨-56761818554341705747286,-33885810619747416624385,61070⟩,⟨0,0,74910⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell4Block0 : fourCells 0 19805 4 0 = fast12Blocks4 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell4Block1 : fourCells 0 19805 4 1 = fast12Blocks4 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell4Block2 : fourCells 0 19805 4 2 = fast12Blocks4 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell4Block3 : fourCells 0 19805 4 3 = fast12Blocks4 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell4Block4 : fourCells 0 19805 4 4 = fast12Blocks4 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell4Block5 : fourCells 0 19805 4 5 = fast12Blocks4 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell4Block6 : fourCells 0 19805 4 6 = fast12Blocks4 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell4Block7 : fourCells 0 19805 4 7 = fast12Blocks4 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell4Block8 : fourCells 0 19805 4 8 = fast12Blocks4 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell4Block9 : fourCells 0 19805 4 9 = fast12Blocks4 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell4Block10 : fourCells 0 19805 4 10 = fast12Blocks4 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell4Block11 : fourCells 0 19805 4 11 = fast12Blocks4 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell4 : weightedShellBall 0 19805 4 = fast12Shells 4 := by
  apply shell_from_blocks 0 19805 4 fast12Blocks4 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast12Shell4Block0
  · exact fast12Shell4Block1
  · exact fast12Shell4Block2
  · exact fast12Shell4Block3
  · exact fast12Shell4Block4
  · exact fast12Shell4Block5
  · exact fast12Shell4Block6
  · exact fast12Shell4Block7
  · exact fast12Shell4Block8
  · exact fast12Shell4Block9
  · exact fast12Shell4Block10
  · exact fast12Shell4Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast12Blocks5 : Fin 12 → Ball := ![⟨6229462456470468361724710679315064719129419195597514106288,8793437709228870281639878399433717687837671639707194795653,72⟩,⟨-7349747075279466066855035339107417119386435997472780675,5798387041769914351819091702647965703461995926876822215,76⟩,⟨-1020957632993636292166090973028091519548574980319929,6027797959775214973322609767598395180296622488678928,185⟩,⟨-1790454935505846179429501518839701441089067702,-308250760688669559649363963680859905200678345,198⟩,⟨-377397690401639913276253186490197145607,211327950672649664937313709146789555729,1607⟩,⟨-7726054179827654275443758,-16661710957935377865301740,1817⟩,⟨-566664883727,-309280694696,258852⟩,⟨0,0,67070⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell5Block0 : fourCells 0 19805 5 0 = fast12Blocks5 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell5Block1 : fourCells 0 19805 5 1 = fast12Blocks5 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell5Block2 : fourCells 0 19805 5 2 = fast12Blocks5 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell5Block3 : fourCells 0 19805 5 3 = fast12Blocks5 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell5Block4 : fourCells 0 19805 5 4 = fast12Blocks5 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell5Block5 : fourCells 0 19805 5 5 = fast12Blocks5 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell5Block6 : fourCells 0 19805 5 6 = fast12Blocks5 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell5Block7 : fourCells 0 19805 5 7 = fast12Blocks5 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell5Block8 : fourCells 0 19805 5 8 = fast12Blocks5 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell5Block9 : fourCells 0 19805 5 9 = fast12Blocks5 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell5Block10 : fourCells 0 19805 5 10 = fast12Blocks5 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell5Block11 : fourCells 0 19805 5 11 = fast12Blocks5 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell5 : weightedShellBall 0 19805 5 = fast12Shells 5 := by
  apply shell_from_blocks 0 19805 5 fast12Blocks5 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast12Shell5Block0
  · exact fast12Shell5Block1
  · exact fast12Shell5Block2
  · exact fast12Shell5Block3
  · exact fast12Shell5Block4
  · exact fast12Shell5Block5
  · exact fast12Shell5Block6
  · exact fast12Shell5Block7
  · exact fast12Shell5Block8
  · exact fast12Shell5Block9
  · exact fast12Shell5Block10
  · exact fast12Shell5Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell6 : weightedShellBall 0 19805 6 = fast12Shells 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell7 : weightedShellBall 0 19805 7 = fast12Shells 7 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast12Blocks8 : Fin 12 → Ball := ![⟨522322832522309464436720796463958402675380390421123309,432148748555761492817999112102443637181097427647211173,77⟩,⟨-2988751690917948900432300380609422407243238047743,3775099580327938384779256970016918703140293639380,80⟩,⟨782662558767733419136661540312591783015375,26889939856651541576309818482535818878852364,277⟩,⟨-618211517262542611078589442035068,-15894664119874643155259583408224,307⟩,⟨-9489290385400169012955,6820602938805745503703,11077⟩,⟨0,0,12141⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell8Block0 : fourCells 0 19805 8 0 = fast12Blocks8 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell8Block1 : fourCells 0 19805 8 1 = fast12Blocks8 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell8Block2 : fourCells 0 19805 8 2 = fast12Blocks8 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell8Block3 : fourCells 0 19805 8 3 = fast12Blocks8 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell8Block4 : fourCells 0 19805 8 4 = fast12Blocks8 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell8Block5 : fourCells 0 19805 8 5 = fast12Blocks8 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell8Block6 : fourCells 0 19805 8 6 = fast12Blocks8 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell8Block7 : fourCells 0 19805 8 7 = fast12Blocks8 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell8Block8 : fourCells 0 19805 8 8 = fast12Blocks8 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell8Block9 : fourCells 0 19805 8 9 = fast12Blocks8 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell8Block10 : fourCells 0 19805 8 10 = fast12Blocks8 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell8Block11 : fourCells 0 19805 8 11 = fast12Blocks8 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell8 : weightedShellBall 0 19805 8 = fast12Shells 8 := by
  apply shell_from_blocks 0 19805 8 fast12Blocks8 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast12Shell8Block0
  · exact fast12Shell8Block1
  · exact fast12Shell8Block2
  · exact fast12Shell8Block3
  · exact fast12Shell8Block4
  · exact fast12Shell8Block5
  · exact fast12Shell8Block6
  · exact fast12Shell8Block7
  · exact fast12Shell8Block8
  · exact fast12Shell8Block9
  · exact fast12Shell8Block10
  · exact fast12Shell8Block11

private def fast12Blocks9 : Fin 12 → Ball := ![⟨21842498588448814564717903883038558594893111732075115,15911428374741876080322789769627917048590046677288574,80⟩,⟨-22782041511877947532636807093387677401775952053,31877977054125122462972523656823005423235897852,82⟩,⟨3100353557431341357606354959606873304945,45037071239539071379843021648583227964854,336⟩,⟨-44562362730549849210970670626,99735490880677820216012555,371⟩,⟨-29021502915312136,21816042896271938,22495⟩,⟨0,0,17227⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell9Block0 : fourCells 0 19805 9 0 = fast12Blocks9 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell9Block1 : fourCells 0 19805 9 1 = fast12Blocks9 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell9Block2 : fourCells 0 19805 9 2 = fast12Blocks9 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell9Block3 : fourCells 0 19805 9 3 = fast12Blocks9 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell9Block4 : fourCells 0 19805 9 4 = fast12Blocks9 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell9Block5 : fourCells 0 19805 9 5 = fast12Blocks9 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell9Block6 : fourCells 0 19805 9 6 = fast12Blocks9 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell9Block7 : fourCells 0 19805 9 7 = fast12Blocks9 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell9Block8 : fourCells 0 19805 9 8 = fast12Blocks9 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell9Block9 : fourCells 0 19805 9 9 = fast12Blocks9 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell9Block10 : fourCells 0 19805 9 10 = fast12Blocks9 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell9Block11 : fourCells 0 19805 9 11 = fast12Blocks9 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell9 : weightedShellBall 0 19805 9 = fast12Shells 9 := by
  apply shell_from_blocks 0 19805 9 fast12Blocks9 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast12Shell9Block0
  · exact fast12Shell9Block1
  · exact fast12Shell9Block2
  · exact fast12Shell9Block3
  · exact fast12Shell9Block4
  · exact fast12Shell9Block5
  · exact fast12Shell9Block6
  · exact fast12Shell9Block7
  · exact fast12Shell9Block8
  · exact fast12Shell9Block9
  · exact fast12Shell9Block10
  · exact fast12Shell9Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast12Blocks10 : Fin 12 → Ball := ![⟨905680322410064425684294946005064830986084124426923,589716129999549783463146494333986815218435432148356,81⟩,⟨-175974805090633705359652743709381564148255654,268665636915131144499123176046768091347341017,84⟩,⟨7715032022753462230203746009815976343,76072297940102335456885261395273651651,418⟩,⟨-3245656115642824477649012,80515790979714595617673,465⟩,⟨-90029292589,70132661433,46391⟩,⟨0,0,11677⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell10Block0 : fourCells 0 19805 10 0 = fast12Blocks10 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell10Block1 : fourCells 0 19805 10 1 = fast12Blocks10 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell10Block2 : fourCells 0 19805 10 2 = fast12Blocks10 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell10Block3 : fourCells 0 19805 10 3 = fast12Blocks10 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell10Block4 : fourCells 0 19805 10 4 = fast12Blocks10 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell10Block5 : fourCells 0 19805 10 5 = fast12Blocks10 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell10Block6 : fourCells 0 19805 10 6 = fast12Blocks10 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell10Block7 : fourCells 0 19805 10 7 = fast12Blocks10 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell10Block8 : fourCells 0 19805 10 8 = fast12Blocks10 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell10Block9 : fourCells 0 19805 10 9 = fast12Blocks10 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell10Block10 : fourCells 0 19805 10 10 = fast12Blocks10 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell10Block11 : fourCells 0 19805 10 11 = fast12Blocks10 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell10 : weightedShellBall 0 19805 10 = fast12Shells 10 := by
  apply shell_from_blocks 0 19805 10 fast12Blocks10 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast12Shell10Block0
  · exact fast12Shell10Block1
  · exact fast12Shell10Block2
  · exact fast12Shell10Block3
  · exact fast12Shell10Block4
  · exact fast12Shell10Block5
  · exact fast12Shell10Block6
  · exact fast12Shell10Block7
  · exact fast12Shell10Block8
  · exact fast12Shell10Block9
  · exact fast12Shell10Block10
  · exact fast12Shell10Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell11 : weightedShellBall 0 19805 11 = fast12Shells 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell12 : weightedShellBall 0 19805 12 = fast12Shells 12 := by decide +kernel

private def fast12Blocks13 : Fin 12 → Ball := ![⟨63302898514450317878791524586758175269545656746,31329001244750097973260476380871236242174747383,91⟩,⟨-86678251134817510386481808475007350182,161693691563563350436717253170143307605,94⟩,⟨65605783099771415522470822387,382506122398805481262698415675,930⟩,⟨-1315601642836,95131850348,1041⟩,⟨0,0,234809⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell13Block0 : fourCells 0 19805 13 0 = fast12Blocks13 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell13Block1 : fourCells 0 19805 13 1 = fast12Blocks13 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell13Block2 : fourCells 0 19805 13 2 = fast12Blocks13 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell13Block3 : fourCells 0 19805 13 3 = fast12Blocks13 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell13Block4 : fourCells 0 19805 13 4 = fast12Blocks13 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell13Block5 : fourCells 0 19805 13 5 = fast12Blocks13 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell13Block6 : fourCells 0 19805 13 6 = fast12Blocks13 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell13Block7 : fourCells 0 19805 13 7 = fast12Blocks13 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell13Block8 : fourCells 0 19805 13 8 = fast12Blocks13 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell13Block9 : fourCells 0 19805 13 9 = fast12Blocks13 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell13Block10 : fourCells 0 19805 13 10 = fast12Blocks13 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell13Block11 : fourCells 0 19805 13 11 = fast12Blocks13 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell13 : weightedShellBall 0 19805 13 = fast12Shells 13 := by
  apply shell_from_blocks 0 19805 13 fast12Blocks13 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast12Shell13Block0
  · exact fast12Shell13Block1
  · exact fast12Shell13Block2
  · exact fast12Shell13Block3
  · exact fast12Shell13Block4
  · exact fast12Shell13Block5
  · exact fast12Shell13Block6
  · exact fast12Shell13Block7
  · exact fast12Shell13Block8
  · exact fast12Shell13Block9
  · exact fast12Shell13Block10
  · exact fast12Shell13Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell14 : weightedShellBall 0 19805 14 = fast12Shells 14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell15 : weightedShellBall 0 19805 15 = fast12Shells 15 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast12Blocks16 : Fin 12 → Ball := ![⟨4415780352305092899060530786430111870778809,1765199265854246734310636341765772754590956,105⟩,⟨-46078348432792020910589470563414,99136154196850888127833367116583,110⟩,⟨438370484106664288615,2018801150006363473867,2424⟩,⟨0,0,2686⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell16Block0 : fourCells 0 19805 16 0 = fast12Blocks16 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell16Block1 : fourCells 0 19805 16 1 = fast12Blocks16 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell16Block2 : fourCells 0 19805 16 2 = fast12Blocks16 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell16Block3 : fourCells 0 19805 16 3 = fast12Blocks16 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell16Block4 : fourCells 0 19805 16 4 = fast12Blocks16 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell16Block5 : fourCells 0 19805 16 5 = fast12Blocks16 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell16Block6 : fourCells 0 19805 16 6 = fast12Blocks16 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell16Block7 : fourCells 0 19805 16 7 = fast12Blocks16 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell16Block8 : fourCells 0 19805 16 8 = fast12Blocks16 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell16Block9 : fourCells 0 19805 16 9 = fast12Blocks16 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell16Block10 : fourCells 0 19805 16 10 = fast12Blocks16 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell16Block11 : fourCells 0 19805 16 11 = fast12Blocks16 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell16 : weightedShellBall 0 19805 16 = fast12Shells 16 := by
  apply shell_from_blocks 0 19805 16 fast12Blocks16 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast12Shell16Block0
  · exact fast12Shell16Block1
  · exact fast12Shell16Block2
  · exact fast12Shell16Block3
  · exact fast12Shell16Block4
  · exact fast12Shell16Block5
  · exact fast12Shell16Block6
  · exact fast12Shell16Block7
  · exact fast12Shell16Block8
  · exact fast12Shell16Block9
  · exact fast12Shell16Block10
  · exact fast12Shell16Block11

private def fast12Blocks17 : Fin 12 → Ball := ![⟨182133532061427279024067877533515906956592,68434891236544923767604892400520771434239,112⟩,⟨-378116268667764086300738700684,845942734355805485344384251443,118⟩,⟨811553093212125467,3543681540542105343,3419⟩,⟨0,0,3756⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell17Block0 : fourCells 0 19805 17 0 = fast12Blocks17 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell17Block1 : fourCells 0 19805 17 1 = fast12Blocks17 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell17Block2 : fourCells 0 19805 17 2 = fast12Blocks17 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell17Block3 : fourCells 0 19805 17 3 = fast12Blocks17 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell17Block4 : fourCells 0 19805 17 4 = fast12Blocks17 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell17Block5 : fourCells 0 19805 17 5 = fast12Blocks17 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell17Block6 : fourCells 0 19805 17 6 = fast12Blocks17 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell17Block7 : fourCells 0 19805 17 7 = fast12Blocks17 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell17Block8 : fourCells 0 19805 17 8 = fast12Blocks17 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell17Block9 : fourCells 0 19805 17 9 = fast12Blocks17 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell17Block10 : fourCells 0 19805 17 10 = fast12Blocks17 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell17Block11 : fourCells 0 19805 17 11 = fast12Blocks17 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell17 : weightedShellBall 0 19805 17 = fast12Shells 17 := by
  apply shell_from_blocks 0 19805 17 fast12Blocks17 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast12Shell17Block0
  · exact fast12Shell17Block1
  · exact fast12Shell17Block2
  · exact fast12Shell17Block3
  · exact fast12Shell17Block4
  · exact fast12Shell17Block5
  · exact fast12Shell17Block6
  · exact fast12Shell17Block7
  · exact fast12Shell17Block8
  · exact fast12Shell17Block9
  · exact fast12Shell17Block10
  · exact fast12Shell17Block11

private def fast12Blocks18 : Fin 12 → Ball := ![⟨7521763342095892376991179267737547801969,2666273249034082316282329050300159630439,120⟩,⟨-3119476654843127241765751776,7233640620595376574457860196,126⟩,⟨1495769354105863,6241476508942042,4840⟩,⟨0,0,4054⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell18Block0 : fourCells 0 19805 18 0 = fast12Blocks18 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell18Block1 : fourCells 0 19805 18 1 = fast12Blocks18 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell18Block2 : fourCells 0 19805 18 2 = fast12Blocks18 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell18Block3 : fourCells 0 19805 18 3 = fast12Blocks18 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell18Block4 : fourCells 0 19805 18 4 = fast12Blocks18 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell18Block5 : fourCells 0 19805 18 5 = fast12Blocks18 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell18Block6 : fourCells 0 19805 18 6 = fast12Blocks18 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell18Block7 : fourCells 0 19805 18 7 = fast12Blocks18 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell18Block8 : fourCells 0 19805 18 8 = fast12Blocks18 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell18Block9 : fourCells 0 19805 18 9 = fast12Blocks18 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell18Block10 : fourCells 0 19805 18 10 = fast12Blocks18 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell18Block11 : fourCells 0 19805 18 11 = fast12Blocks18 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell18 : weightedShellBall 0 19805 18 = fast12Shells 18 := by
  apply shell_from_blocks 0 19805 18 fast12Blocks18 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast12Shell18Block0
  · exact fast12Shell18Block1
  · exact fast12Shell18Block2
  · exact fast12Shell18Block3
  · exact fast12Shell18Block4
  · exact fast12Shell18Block5
  · exact fast12Shell18Block6
  · exact fast12Shell18Block7
  · exact fast12Shell18Block8
  · exact fast12Shell18Block9
  · exact fast12Shell18Block10
  · exact fast12Shell18Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell19 : weightedShellBall 0 19805 19 = fast12Shells 19 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast12Blocks20 : Fin 12 → Ball := ![⟨12879421200278064965131812992660400544,4101724250491733436980072665566563122,142⟩,⟨-215324902665165195105619,532009526904780420229112,149⟩,⟨5038374501,19534854020,9872⟩,⟨0,0,2676⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell20Block0 : fourCells 0 19805 20 0 = fast12Blocks20 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell20Block1 : fourCells 0 19805 20 1 = fast12Blocks20 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell20Block2 : fourCells 0 19805 20 2 = fast12Blocks20 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell20Block3 : fourCells 0 19805 20 3 = fast12Blocks20 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell20Block4 : fourCells 0 19805 20 4 = fast12Blocks20 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell20Block5 : fourCells 0 19805 20 5 = fast12Blocks20 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell20Block6 : fourCells 0 19805 20 6 = fast12Blocks20 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell20Block7 : fourCells 0 19805 20 7 = fast12Blocks20 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell20Block8 : fourCells 0 19805 20 8 = fast12Blocks20 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell20Block9 : fourCells 0 19805 20 9 = fast12Blocks20 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell20Block10 : fourCells 0 19805 20 10 = fast12Blocks20 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell20Block11 : fourCells 0 19805 20 11 = fast12Blocks20 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell20 : weightedShellBall 0 19805 20 = fast12Shells 20 := by
  apply shell_from_blocks 0 19805 20 fast12Blocks20 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast12Shell20Block0
  · exact fast12Shell20Block1
  · exact fast12Shell20Block2
  · exact fast12Shell20Block3
  · exact fast12Shell20Block4
  · exact fast12Shell20Block5
  · exact fast12Shell20Block6
  · exact fast12Shell20Block7
  · exact fast12Shell20Block8
  · exact fast12Shell20Block9
  · exact fast12Shell20Block10
  · exact fast12Shell20Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell21 : weightedShellBall 0 19805 21 = fast12Shells 21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell22 : weightedShellBall 0 19805 22 = fast12Shells 22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell23 : weightedShellBall 0 19805 23 = fast12Shells 23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell24 : weightedShellBall 0 19805 24 = fast12Shells 24 := by decide +kernel

private def fast12Blocks25 : Fin 12 → Ball := ![⟨1597837062382782831377099564965,405974935465546886546144842401,238⟩,⟨-9087955028927,25403578121599,254⟩,⟨0,0,46299⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell25Block0 : fourCells 0 19805 25 0 = fast12Blocks25 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell25Block1 : fourCells 0 19805 25 1 = fast12Blocks25 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell25Block2 : fourCells 0 19805 25 2 = fast12Blocks25 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell25Block3 : fourCells 0 19805 25 3 = fast12Blocks25 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell25Block4 : fourCells 0 19805 25 4 = fast12Blocks25 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell25Block5 : fourCells 0 19805 25 5 = fast12Blocks25 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell25Block6 : fourCells 0 19805 25 6 = fast12Blocks25 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell25Block7 : fourCells 0 19805 25 7 = fast12Blocks25 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell25Block8 : fourCells 0 19805 25 8 = fast12Blocks25 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell25Block9 : fourCells 0 19805 25 9 = fast12Blocks25 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell25Block10 : fourCells 0 19805 25 10 = fast12Blocks25 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell25Block11 : fourCells 0 19805 25 11 = fast12Blocks25 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell25 : weightedShellBall 0 19805 25 = fast12Shells 25 := by
  apply shell_from_blocks 0 19805 25 fast12Blocks25 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast12Shell25Block0
  · exact fast12Shell25Block1
  · exact fast12Shell25Block2
  · exact fast12Shell25Block3
  · exact fast12Shell25Block4
  · exact fast12Shell25Block5
  · exact fast12Shell25Block6
  · exact fast12Shell25Block7
  · exact fast12Shell25Block8
  · exact fast12Shell25Block9
  · exact fast12Shell25Block10
  · exact fast12Shell25Block11

private def fast12Blocks26 : Fin 12 → Ball := ![⟨66646920313214363119373198031,16276006936164083431954211714,268⟩,⟨-77145486189,220043470012,286⟩,⟨0,0,46089⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell26Block0 : fourCells 0 19805 26 0 = fast12Blocks26 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell26Block1 : fourCells 0 19805 26 1 = fast12Blocks26 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell26Block2 : fourCells 0 19805 26 2 = fast12Blocks26 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell26Block3 : fourCells 0 19805 26 3 = fast12Blocks26 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell26Block4 : fourCells 0 19805 26 4 = fast12Blocks26 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell26Block5 : fourCells 0 19805 26 5 = fast12Blocks26 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell26Block6 : fourCells 0 19805 26 6 = fast12Blocks26 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell26Block7 : fourCells 0 19805 26 7 = fast12Blocks26 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell26Block8 : fourCells 0 19805 26 8 = fast12Blocks26 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell26Block9 : fourCells 0 19805 26 9 = fast12Blocks26 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell26Block10 : fourCells 0 19805 26 10 = fast12Blocks26 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell26Block11 : fourCells 0 19805 26 11 = fast12Blocks26 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell26 : weightedShellBall 0 19805 26 = fast12Shells 26 := by
  apply shell_from_blocks 0 19805 26 fast12Blocks26 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast12Shell26Block0
  · exact fast12Shell26Block1
  · exact fast12Shell26Block2
  · exact fast12Shell26Block3
  · exact fast12Shell26Block4
  · exact fast12Shell26Block5
  · exact fast12Shell26Block6
  · exact fast12Shell26Block7
  · exact fast12Shell26Block8
  · exact fast12Shell26Block9
  · exact fast12Shell26Block10
  · exact fast12Shell26Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell27 : weightedShellBall 0 19805 27 = fast12Shells 27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell28 : weightedShellBall 0 19805 28 = fast12Shells 28 := by decide +kernel

private def fast12Blocks29 : Fin 12 → Ball := ![⟨4866143127526606965572488,1064437258003144309490617,404⟩,⟨-47837,143997,431⟩,⟨0,0,80661⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell29Block0 : fourCells 0 19805 29 0 = fast12Blocks29 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell29Block1 : fourCells 0 19805 29 1 = fast12Blocks29 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell29Block2 : fourCells 0 19805 29 2 = fast12Blocks29 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell29Block3 : fourCells 0 19805 29 3 = fast12Blocks29 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell29Block4 : fourCells 0 19805 29 4 = fast12Blocks29 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell29Block5 : fourCells 0 19805 29 5 = fast12Blocks29 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell29Block6 : fourCells 0 19805 29 6 = fast12Blocks29 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell29Block7 : fourCells 0 19805 29 7 = fast12Blocks29 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell29Block8 : fourCells 0 19805 29 8 = fast12Blocks29 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell29Block9 : fourCells 0 19805 29 9 = fast12Blocks29 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell29Block10 : fourCells 0 19805 29 10 = fast12Blocks29 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell29Block11 : fourCells 0 19805 29 11 = fast12Blocks29 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell29 : weightedShellBall 0 19805 29 = fast12Shells 29 := by
  apply shell_from_blocks 0 19805 29 fast12Blocks29 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast12Shell29Block0
  · exact fast12Shell29Block1
  · exact fast12Shell29Block2
  · exact fast12Shell29Block3
  · exact fast12Shell29Block4
  · exact fast12Shell29Block5
  · exact fast12Shell29Block6
  · exact fast12Shell29Block7
  · exact fast12Shell29Block8
  · exact fast12Shell29Block9
  · exact fast12Shell29Block10
  · exact fast12Shell29Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell30 : weightedShellBall 0 19805 30 = fast12Shells 30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell31 : weightedShellBall 0 19805 31 = fast12Shells 31 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast12Blocks32 : Fin 12 → Ball := ![⟨358232595892736200028,70963854417534481563,638⟩,⟨0,0,676⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell32Block0 : fourCells 0 19805 32 0 = fast12Blocks32 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell32Block1 : fourCells 0 19805 32 1 = fast12Blocks32 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell32Block2 : fourCells 0 19805 32 2 = fast12Blocks32 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell32Block3 : fourCells 0 19805 32 3 = fast12Blocks32 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell32Block4 : fourCells 0 19805 32 4 = fast12Blocks32 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell32Block5 : fourCells 0 19805 32 5 = fast12Blocks32 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell32Block6 : fourCells 0 19805 32 6 = fast12Blocks32 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell32Block7 : fourCells 0 19805 32 7 = fast12Blocks32 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell32Block8 : fourCells 0 19805 32 8 = fast12Blocks32 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell32Block9 : fourCells 0 19805 32 9 = fast12Blocks32 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell32Block10 : fourCells 0 19805 32 10 = fast12Blocks32 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell32Block11 : fourCells 0 19805 32 11 = fast12Blocks32 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell32 : weightedShellBall 0 19805 32 = fast12Shells 32 := by
  apply shell_from_blocks 0 19805 32 fast12Blocks32 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast12Shell32Block0
  · exact fast12Shell32Block1
  · exact fast12Shell32Block2
  · exact fast12Shell32Block3
  · exact fast12Shell32Block4
  · exact fast12Shell32Block5
  · exact fast12Shell32Block6
  · exact fast12Shell32Block7
  · exact fast12Shell32Block8
  · exact fast12Shell32Block9
  · exact fast12Shell32Block10
  · exact fast12Shell32Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell33 : weightedShellBall 0 19805 33 = fast12Shells 33 := by decide +kernel

private def fast12Blocks34 : Fin 12 → Ball := ![⟨631779705269855027,117744189370081162,878⟩,⟨0,0,928⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell34Block0 : fourCells 0 19805 34 0 = fast12Blocks34 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell34Block1 : fourCells 0 19805 34 1 = fast12Blocks34 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell34Block2 : fourCells 0 19805 34 2 = fast12Blocks34 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell34Block3 : fourCells 0 19805 34 3 = fast12Blocks34 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell34Block4 : fourCells 0 19805 34 4 = fast12Blocks34 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell34Block5 : fourCells 0 19805 34 5 = fast12Blocks34 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell34Block6 : fourCells 0 19805 34 6 = fast12Blocks34 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell34Block7 : fourCells 0 19805 34 7 = fast12Blocks34 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell34Block8 : fourCells 0 19805 34 8 = fast12Blocks34 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell34Block9 : fourCells 0 19805 34 9 = fast12Blocks34 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell34Block10 : fourCells 0 19805 34 10 = fast12Blocks34 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell34Block11 : fourCells 0 19805 34 11 = fast12Blocks34 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell34 : weightedShellBall 0 19805 34 = fast12Shells 34 := by
  apply shell_from_blocks 0 19805 34 fast12Blocks34 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast12Shell34Block0
  · exact fast12Shell34Block1
  · exact fast12Shell34Block2
  · exact fast12Shell34Block3
  · exact fast12Shell34Block4
  · exact fast12Shell34Block5
  · exact fast12Shell34Block6
  · exact fast12Shell34Block7
  · exact fast12Shell34Block8
  · exact fast12Shell34Block9
  · exact fast12Shell34Block10
  · exact fast12Shell34Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell35 : weightedShellBall 0 19805 35 = fast12Shells 35 := by decide +kernel

private def fast12Blocks36 : Fin 12 → Ball := ![⟨1117422928678632,196617245808663,1232⟩,⟨0,0,958⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell36Block0 : fourCells 0 19805 36 0 = fast12Blocks36 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell36Block1 : fourCells 0 19805 36 1 = fast12Blocks36 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell36Block2 : fourCells 0 19805 36 2 = fast12Blocks36 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell36Block3 : fourCells 0 19805 36 3 = fast12Blocks36 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell36Block4 : fourCells 0 19805 36 4 = fast12Blocks36 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell36Block5 : fourCells 0 19805 36 5 = fast12Blocks36 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell36Block6 : fourCells 0 19805 36 6 = fast12Blocks36 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell36Block7 : fourCells 0 19805 36 7 = fast12Blocks36 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell36Block8 : fourCells 0 19805 36 8 = fast12Blocks36 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell36Block9 : fourCells 0 19805 36 9 = fast12Blocks36 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell36Block10 : fourCells 0 19805 36 10 = fast12Blocks36 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell36Block11 : fourCells 0 19805 36 11 = fast12Blocks36 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell36 : weightedShellBall 0 19805 36 = fast12Shells 36 := by
  apply shell_from_blocks 0 19805 36 fast12Blocks36 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast12Shell36Block0
  · exact fast12Shell36Block1
  · exact fast12Shell36Block2
  · exact fast12Shell36Block3
  · exact fast12Shell36Block4
  · exact fast12Shell36Block5
  · exact fast12Shell36Block6
  · exact fast12Shell36Block7
  · exact fast12Shell36Block8
  · exact fast12Shell36Block9
  · exact fast12Shell36Block10
  · exact fast12Shell36Block11

private def fast12Blocks37 : Fin 12 → Ball := ![⟨47041145608812,8052242254055,1456⟩,⟨0,0,749⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell37Block0 : fourCells 0 19805 37 0 = fast12Blocks37 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell37Block1 : fourCells 0 19805 37 1 = fast12Blocks37 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell37Block2 : fourCells 0 19805 37 2 = fast12Blocks37 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell37Block3 : fourCells 0 19805 37 3 = fast12Blocks37 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell37Block4 : fourCells 0 19805 37 4 = fast12Blocks37 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell37Block5 : fourCells 0 19805 37 5 = fast12Blocks37 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell37Block6 : fourCells 0 19805 37 6 = fast12Blocks37 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell37Block7 : fourCells 0 19805 37 7 = fast12Blocks37 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell37Block8 : fourCells 0 19805 37 8 = fast12Blocks37 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell37Block9 : fourCells 0 19805 37 9 = fast12Blocks37 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell37Block10 : fourCells 0 19805 37 10 = fast12Blocks37 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell37Block11 : fourCells 0 19805 37 11 = fast12Blocks37 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell37 : weightedShellBall 0 19805 37 = fast12Shells 37 := by
  apply shell_from_blocks 0 19805 37 fast12Blocks37 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast12Shell37Block0
  · exact fast12Shell37Block1
  · exact fast12Shell37Block2
  · exact fast12Shell37Block3
  · exact fast12Shell37Block4
  · exact fast12Shell37Block5
  · exact fast12Shell37Block6
  · exact fast12Shell37Block7
  · exact fast12Shell37Block8
  · exact fast12Shell37Block9
  · exact fast12Shell37Block10
  · exact fast12Shell37Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell38 : weightedShellBall 0 19805 38 = fast12Shells 38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell39 : weightedShellBall 0 19805 39 = fast12Shells 39 := by decide +kernel

private def fast12Blocks40 : Fin 12 → Ball := ![⟨3522470338,557511854,2453⟩,⟨0,0,625⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell40Block0 : fourCells 0 19805 40 0 = fast12Blocks40 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell40Block1 : fourCells 0 19805 40 1 = fast12Blocks40 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell40Block2 : fourCells 0 19805 40 2 = fast12Blocks40 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell40Block3 : fourCells 0 19805 40 3 = fast12Blocks40 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell40Block4 : fourCells 0 19805 40 4 = fast12Blocks40 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell40Block5 : fourCells 0 19805 40 5 = fast12Blocks40 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell40Block6 : fourCells 0 19805 40 6 = fast12Blocks40 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell40Block7 : fourCells 0 19805 40 7 = fast12Blocks40 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell40Block8 : fourCells 0 19805 40 8 = fast12Blocks40 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell40Block9 : fourCells 0 19805 40 9 = fast12Blocks40 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell40Block10 : fourCells 0 19805 40 10 = fast12Blocks40 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell40Block11 : fourCells 0 19805 40 11 = fast12Blocks40 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell40 : weightedShellBall 0 19805 40 = fast12Shells 40 := by
  apply shell_from_blocks 0 19805 40 fast12Blocks40 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast12Shell40Block0
  · exact fast12Shell40Block1
  · exact fast12Shell40Block2
  · exact fast12Shell40Block3
  · exact fast12Shell40Block4
  · exact fast12Shell40Block5
  · exact fast12Shell40Block6
  · exact fast12Shell40Block7
  · exact fast12Shell40Block8
  · exact fast12Shell40Block9
  · exact fast12Shell40Block10
  · exact fast12Shell40Block11

private def fast12Blocks41 : Fin 12 → Ball := ![⟨148637837,22948837,2930⟩,⟨0,0,1051⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell41Block0 : fourCells 0 19805 41 0 = fast12Blocks41 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell41Block1 : fourCells 0 19805 41 1 = fast12Blocks41 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell41Block2 : fourCells 0 19805 41 2 = fast12Blocks41 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell41Block3 : fourCells 0 19805 41 3 = fast12Blocks41 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell41Block4 : fourCells 0 19805 41 4 = fast12Blocks41 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell41Block5 : fourCells 0 19805 41 5 = fast12Blocks41 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell41Block6 : fourCells 0 19805 41 6 = fast12Blocks41 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell41Block7 : fourCells 0 19805 41 7 = fast12Blocks41 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell41Block8 : fourCells 0 19805 41 8 = fast12Blocks41 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell41Block9 : fourCells 0 19805 41 9 = fast12Blocks41 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell41Block10 : fourCells 0 19805 41 10 = fast12Blocks41 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell41Block11 : fourCells 0 19805 41 11 = fast12Blocks41 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell41 : weightedShellBall 0 19805 41 = fast12Shells 41 := by
  apply shell_from_blocks 0 19805 41 fast12Blocks41 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast12Shell41Block0
  · exact fast12Shell41Block1
  · exact fast12Shell41Block2
  · exact fast12Shell41Block3
  · exact fast12Shell41Block4
  · exact fast12Shell41Block5
  · exact fast12Shell41Block6
  · exact fast12Shell41Block7
  · exact fast12Shell41Block8
  · exact fast12Shell41Block9
  · exact fast12Shell41Block10
  · exact fast12Shell41Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell42 : weightedShellBall 0 19805 42 = fast12Shells 42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell43 : weightedShellBall 0 19805 43 = fast12Shells 43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell44 : weightedShellBall 0 19805 44 = fast12Shells 44 := by decide +kernel

private def fast12Blocks45 : Fin 12 → Ball := ![⟨416,79,6022⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell45Block0 : fourCells 0 19805 45 0 = fast12Blocks45 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell45Block1 : fourCells 0 19805 45 1 = fast12Blocks45 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell45Block2 : fourCells 0 19805 45 2 = fast12Blocks45 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell45Block3 : fourCells 0 19805 45 3 = fast12Blocks45 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell45Block4 : fourCells 0 19805 45 4 = fast12Blocks45 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell45Block5 : fourCells 0 19805 45 5 = fast12Blocks45 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell45Block6 : fourCells 0 19805 45 6 = fast12Blocks45 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell45Block7 : fourCells 0 19805 45 7 = fast12Blocks45 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell45Block8 : fourCells 0 19805 45 8 = fast12Blocks45 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell45Block9 : fourCells 0 19805 45 9 = fast12Blocks45 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell45Block10 : fourCells 0 19805 45 10 = fast12Blocks45 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell45Block11 : fourCells 0 19805 45 11 = fast12Blocks45 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell45 : weightedShellBall 0 19805 45 = fast12Shells 45 := by
  apply shell_from_blocks 0 19805 45 fast12Blocks45 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast12Shell45Block0
  · exact fast12Shell45Block1
  · exact fast12Shell45Block2
  · exact fast12Shell45Block3
  · exact fast12Shell45Block4
  · exact fast12Shell45Block5
  · exact fast12Shell45Block6
  · exact fast12Shell45Block7
  · exact fast12Shell45Block8
  · exact fast12Shell45Block9
  · exact fast12Shell45Block10
  · exact fast12Shell45Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell46 : weightedShellBall 0 19805 46 = fast12Shells 46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell47 : weightedShellBall 0 19805 47 = fast12Shells 47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell48 : weightedShellBall 0 19805 48 = fast12Shells 48 := by decide +kernel

private def fast12Blocks49 : Fin 12 → Ball := ![⟨0,0,10052⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell49Block0 : fourCells 0 19805 49 0 = fast12Blocks49 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell49Block1 : fourCells 0 19805 49 1 = fast12Blocks49 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell49Block2 : fourCells 0 19805 49 2 = fast12Blocks49 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell49Block3 : fourCells 0 19805 49 3 = fast12Blocks49 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell49Block4 : fourCells 0 19805 49 4 = fast12Blocks49 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell49Block5 : fourCells 0 19805 49 5 = fast12Blocks49 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell49Block6 : fourCells 0 19805 49 6 = fast12Blocks49 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell49Block7 : fourCells 0 19805 49 7 = fast12Blocks49 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell49Block8 : fourCells 0 19805 49 8 = fast12Blocks49 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell49Block9 : fourCells 0 19805 49 9 = fast12Blocks49 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell49Block10 : fourCells 0 19805 49 10 = fast12Blocks49 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell49Block11 : fourCells 0 19805 49 11 = fast12Blocks49 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell49 : weightedShellBall 0 19805 49 = fast12Shells 49 := by
  apply shell_from_blocks 0 19805 49 fast12Blocks49 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast12Shell49Block0
  · exact fast12Shell49Block1
  · exact fast12Shell49Block2
  · exact fast12Shell49Block3
  · exact fast12Shell49Block4
  · exact fast12Shell49Block5
  · exact fast12Shell49Block6
  · exact fast12Shell49Block7
  · exact fast12Shell49Block8
  · exact fast12Shell49Block9
  · exact fast12Shell49Block10
  · exact fast12Shell49Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast12Blocks50 : Fin 12 → Ball := ![⟨0,0,11362⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell50Block0 : fourCells 0 19805 50 0 = fast12Blocks50 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell50Block1 : fourCells 0 19805 50 1 = fast12Blocks50 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell50Block2 : fourCells 0 19805 50 2 = fast12Blocks50 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell50Block3 : fourCells 0 19805 50 3 = fast12Blocks50 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell50Block4 : fourCells 0 19805 50 4 = fast12Blocks50 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell50Block5 : fourCells 0 19805 50 5 = fast12Blocks50 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell50Block6 : fourCells 0 19805 50 6 = fast12Blocks50 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell50Block7 : fourCells 0 19805 50 7 = fast12Blocks50 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell50Block8 : fourCells 0 19805 50 8 = fast12Blocks50 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell50Block9 : fourCells 0 19805 50 9 = fast12Blocks50 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell50Block10 : fourCells 0 19805 50 10 = fast12Blocks50 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell50Block11 : fourCells 0 19805 50 11 = fast12Blocks50 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell50 : weightedShellBall 0 19805 50 = fast12Shells 50 := by
  apply shell_from_blocks 0 19805 50 fast12Blocks50 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast12Shell50Block0
  · exact fast12Shell50Block1
  · exact fast12Shell50Block2
  · exact fast12Shell50Block3
  · exact fast12Shell50Block4
  · exact fast12Shell50Block5
  · exact fast12Shell50Block6
  · exact fast12Shell50Block7
  · exact fast12Shell50Block8
  · exact fast12Shell50Block9
  · exact fast12Shell50Block10
  · exact fast12Shell50Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell51 : weightedShellBall 0 19805 51 = fast12Shells 51 := by decide +kernel

private def fast12Blocks52 : Fin 12 → Ball := ![⟨0,0,10986⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell52Block0 : fourCells 0 19805 52 0 = fast12Blocks52 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell52Block1 : fourCells 0 19805 52 1 = fast12Blocks52 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell52Block2 : fourCells 0 19805 52 2 = fast12Blocks52 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell52Block3 : fourCells 0 19805 52 3 = fast12Blocks52 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell52Block4 : fourCells 0 19805 52 4 = fast12Blocks52 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell52Block5 : fourCells 0 19805 52 5 = fast12Blocks52 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell52Block6 : fourCells 0 19805 52 6 = fast12Blocks52 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell52Block7 : fourCells 0 19805 52 7 = fast12Blocks52 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell52Block8 : fourCells 0 19805 52 8 = fast12Blocks52 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell52Block9 : fourCells 0 19805 52 9 = fast12Blocks52 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell52Block10 : fourCells 0 19805 52 10 = fast12Blocks52 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell52Block11 : fourCells 0 19805 52 11 = fast12Blocks52 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell52 : weightedShellBall 0 19805 52 = fast12Shells 52 := by
  apply shell_from_blocks 0 19805 52 fast12Blocks52 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast12Shell52Block0
  · exact fast12Shell52Block1
  · exact fast12Shell52Block2
  · exact fast12Shell52Block3
  · exact fast12Shell52Block4
  · exact fast12Shell52Block5
  · exact fast12Shell52Block6
  · exact fast12Shell52Block7
  · exact fast12Shell52Block8
  · exact fast12Shell52Block9
  · exact fast12Shell52Block10
  · exact fast12Shell52Block11

private def fast12Blocks53 : Fin 12 → Ball := ![⟨0,0,13196⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell53Block0 : fourCells 0 19805 53 0 = fast12Blocks53 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell53Block1 : fourCells 0 19805 53 1 = fast12Blocks53 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell53Block2 : fourCells 0 19805 53 2 = fast12Blocks53 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell53Block3 : fourCells 0 19805 53 3 = fast12Blocks53 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell53Block4 : fourCells 0 19805 53 4 = fast12Blocks53 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell53Block5 : fourCells 0 19805 53 5 = fast12Blocks53 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell53Block6 : fourCells 0 19805 53 6 = fast12Blocks53 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell53Block7 : fourCells 0 19805 53 7 = fast12Blocks53 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell53Block8 : fourCells 0 19805 53 8 = fast12Blocks53 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell53Block9 : fourCells 0 19805 53 9 = fast12Blocks53 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell53Block10 : fourCells 0 19805 53 10 = fast12Blocks53 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell53Block11 : fourCells 0 19805 53 11 = fast12Blocks53 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell53 : weightedShellBall 0 19805 53 = fast12Shells 53 := by
  apply shell_from_blocks 0 19805 53 fast12Blocks53 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast12Shell53Block0
  · exact fast12Shell53Block1
  · exact fast12Shell53Block2
  · exact fast12Shell53Block3
  · exact fast12Shell53Block4
  · exact fast12Shell53Block5
  · exact fast12Shell53Block6
  · exact fast12Shell53Block7
  · exact fast12Shell53Block8
  · exact fast12Shell53Block9
  · exact fast12Shell53Block10
  · exact fast12Shell53Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell54 : weightedShellBall 0 19805 54 = fast12Shells 54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell55 : weightedShellBall 0 19805 55 = fast12Shells 55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell56 : weightedShellBall 0 19805 56 = fast12Shells 56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell57 : weightedShellBall 0 19805 57 = fast12Shells 57 := by decide +kernel

private def fast12Blocks58 : Fin 12 → Ball := ![⟨0,0,18523⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell58Block0 : fourCells 0 19805 58 0 = fast12Blocks58 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell58Block1 : fourCells 0 19805 58 1 = fast12Blocks58 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell58Block2 : fourCells 0 19805 58 2 = fast12Blocks58 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell58Block3 : fourCells 0 19805 58 3 = fast12Blocks58 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell58Block4 : fourCells 0 19805 58 4 = fast12Blocks58 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell58Block5 : fourCells 0 19805 58 5 = fast12Blocks58 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell58Block6 : fourCells 0 19805 58 6 = fast12Blocks58 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell58Block7 : fourCells 0 19805 58 7 = fast12Blocks58 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell58Block8 : fourCells 0 19805 58 8 = fast12Blocks58 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell58Block9 : fourCells 0 19805 58 9 = fast12Blocks58 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell58Block10 : fourCells 0 19805 58 10 = fast12Blocks58 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell58Block11 : fourCells 0 19805 58 11 = fast12Blocks58 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell58 : weightedShellBall 0 19805 58 = fast12Shells 58 := by
  apply shell_from_blocks 0 19805 58 fast12Blocks58 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast12Shell58Block0
  · exact fast12Shell58Block1
  · exact fast12Shell58Block2
  · exact fast12Shell58Block3
  · exact fast12Shell58Block4
  · exact fast12Shell58Block5
  · exact fast12Shell58Block6
  · exact fast12Shell58Block7
  · exact fast12Shell58Block8
  · exact fast12Shell58Block9
  · exact fast12Shell58Block10
  · exact fast12Shell58Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell59 : weightedShellBall 0 19805 59 = fast12Shells 59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shell60 : weightedShellBall 0 19805 60 = fast12Shells 60 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast12Shells_correct : ∀ n : Fin 61, weightedShellBall 0 19805 n.val = fast12Shells n := by
  intro n
  fin_cases n
  · exact fast12Shell0
  · exact fast12Shell1
  · exact fast12Shell2
  · exact fast12Shell3
  · exact fast12Shell4
  · exact fast12Shell5
  · exact fast12Shell6
  · exact fast12Shell7
  · exact fast12Shell8
  · exact fast12Shell9
  · exact fast12Shell10
  · exact fast12Shell11
  · exact fast12Shell12
  · exact fast12Shell13
  · exact fast12Shell14
  · exact fast12Shell15
  · exact fast12Shell16
  · exact fast12Shell17
  · exact fast12Shell18
  · exact fast12Shell19
  · exact fast12Shell20
  · exact fast12Shell21
  · exact fast12Shell22
  · exact fast12Shell23
  · exact fast12Shell24
  · exact fast12Shell25
  · exact fast12Shell26
  · exact fast12Shell27
  · exact fast12Shell28
  · exact fast12Shell29
  · exact fast12Shell30
  · exact fast12Shell31
  · exact fast12Shell32
  · exact fast12Shell33
  · exact fast12Shell34
  · exact fast12Shell35
  · exact fast12Shell36
  · exact fast12Shell37
  · exact fast12Shell38
  · exact fast12Shell39
  · exact fast12Shell40
  · exact fast12Shell41
  · exact fast12Shell42
  · exact fast12Shell43
  · exact fast12Shell44
  · exact fast12Shell45
  · exact fast12Shell46
  · exact fast12Shell47
  · exact fast12Shell48
  · exact fast12Shell49
  · exact fast12Shell50
  · exact fast12Shell51
  · exact fast12Shell52
  · exact fast12Shell53
  · exact fast12Shell54
  · exact fast12Shell55
  · exact fast12Shell56
  · exact fast12Shell57
  · exact fast12Shell58
  · exact fast12Shell59
  · exact fast12Shell60

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private def endpointCert12 : endpointGuard 0 6 false := by
  have h := endpointSum_eq_table 0 19805 fast12Shells fast12Shells_correct
  unfold endpointGuard
  rw [show endpointMilli 0 6 false = 19805 by decide, h]
  decide +kernel

end A263979EndpointRuntime
namespace A263979EndpointRuntime

def fast13Shells : Fin 61 → Ball := ![⟨0,0,0⟩,⟨481329233347958391437570537454232203696866300541256781395677472,14810727560715485138504527249072944651323243967472055292441362052,16854316⟩,⟨-489108776118253317677423522966518344631012742703585735395018880,-2487692474074907812563555257929370236391524835001287080529978288,12953952⟩,⟨0,0,0⟩,⟨8128082841759774160196557801252085830333851999057665903191552,15151154825815878350563464891234370973066115265013041561779008,8852608⟩,⟨-348413642767173695786112725223687941393410586868964051841440,-492749664390665213729639880141289103134203933752357448208208,18448864⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-133708310355281302137073336238851128027898463642628850688,-110632266684290846781146783508206547493764431609468966144,6145024⟩,⟨7076712370187833616898637231782079028712636560601219132,5155400521691160520357773889126401146906670521984258724,13185504⟩,⟨202866233927101252901868177213754718222529853296378272,132099346156658506539141029944452736369712618843924224,13290368⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-60263168173211641862633131191045832797888951853864,-29826149162843984491959210631674958339606405542176,225597344⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨4521696687419972238483112595400347689102668800,1807631222679311844206190647394715436749132800,5453824⟩,⟨234585084230932216207861968388453268342976472,88147534344150990516743913620613584921783728,9537640⟩,⟨-9748096403317193155441198549631230619590032,-3455627203280647111784176069163989063022160,11845440⟩,⟨0,0,0⟩,⟨-11539855091229745969026964096353859937408,-3675297601011487548440399045477717847296,11504640⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-2741871761642187679503216831141672,-696684036677779297226737117085340,80295072⟩,⟨253790043064299904100973980963808,61981822674834015029060141569664,177624160⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1596087648791234665727928000,349151485828890045054979664,26731344⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-1467315163064658988503040,-290681545427380999442432,5382144⟩,⟨0,0,0⟩,⟨-3254918094148301128128,-606646689079416762560,9304512⟩,⟨0,0,0⟩,⟨5792703027042433536,1019312250970381632,11352960⟩,⟨406810666389895880,69639111633814296,19068840⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨12624502736384,1998218535936,11031552⟩,⟨-1806242620504,-278887780248,48389264⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-1886976,-358344,27320328⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,96539408⟩,⟨0,0,77988768⟩,⟨0,0,0⟩,⟨0,0,167338752⟩,⟨0,0,131009888⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,24303488⟩,⟨0,0,0⟩,⟨0,0,0⟩]

end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell0 : weightedShellBall 0 19806 0 = fast13Shells 0 := by decide +kernel

private def fast13Blocks1 : Fin 12 → Ball := ![⟨2234603812549720273360754357710703821638313054718998118693615058,3836641163854657668484012188989875314061945643816178533908825796,1600⟩,⟨-1375899811580157415372776134873397765618794023550220018448547131,-642179106597045665530016834084366499154284968098096529842485332,785⟩,⟨-681793793498704728551927939033480237296543875982884675700210500,594125953588532346109195728577589233676433736602797887919021782,580⟩,⟨-48272238995824585665666758339688190740630897993390533791690929,-83687604162737617535697709842789737971124543325080470815581859,175⟩,⟨-8313572096689758027066468804728702346099674515120941532276293,-2181513963217832294787508828058637934861130654413623830887707,383⟩,⟨7974507012245784529486391325469962855269466975617483811264,-36896964770970175760772219759488022709299547870207104549446,416⟩,⟨-62549106746651071210805076153805928698040043809154945336,-105576086622510798296759645543846643438115001614696888490,1719⟩,⟨740311467781677937846791021328077319765060082629471,-460017291997632479493630555164464170980313119291941,2231⟩,⟨1514835624075745859719643468817214139490371542,-4628017351125755565017454615944000008793622922,24168⟩,⟨104307158388039148776312799343339854,40640717595252784293048923521204084,32470⟩,⟨2034726117708438882822368,-578712988568754035403452,1899316⟩,⟨0,0,2249736⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell1Block0 : fourCells 0 19806 1 0 = fast13Blocks1 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell1Block1 : fourCells 0 19806 1 1 = fast13Blocks1 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell1Block2 : fourCells 0 19806 1 2 = fast13Blocks1 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell1Block3 : fourCells 0 19806 1 3 = fast13Blocks1 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell1Block4 : fourCells 0 19806 1 4 = fast13Blocks1 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell1Block5 : fourCells 0 19806 1 5 = fast13Blocks1 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell1Block6 : fourCells 0 19806 1 6 = fast13Blocks1 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell1Block7 : fourCells 0 19806 1 7 = fast13Blocks1 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell1Block8 : fourCells 0 19806 1 8 = fast13Blocks1 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell1Block9 : fourCells 0 19806 1 9 = fast13Blocks1 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell1Block10 : fourCells 0 19806 1 10 = fast13Blocks1 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell1Block11 : fourCells 0 19806 1 11 = fast13Blocks1 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell1 : weightedShellBall 0 19806 1 = fast13Shells 1 := by
  apply shell_from_blocks 0 19806 1 fast13Blocks1 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast13Shell1Block0
  · exact fast13Shell1Block1
  · exact fast13Shell1Block2
  · exact fast13Shell1Block3
  · exact fast13Shell1Block4
  · exact fast13Shell1Block5
  · exact fast13Shell1Block6
  · exact fast13Shell1Block7
  · exact fast13Shell1Block8
  · exact fast13Shell1Block9
  · exact fast13Shell1Block10
  · exact fast13Shell1Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast13Blocks2 : Fin 12 → Ball := ![⟨48479541914501894542964622848411003923442056862171019462805412,152338019926613264860339171066259087570205036780953959175031338,111⟩,⟨-16966863492068637091378124538838161644380436607100779171954717,1951293896826354305667427228006484008504836819152868695337979,77⟩,⟨-937933294867791777325222194576532146300311513353407981981327,1195348804725571095338736531726617086104853273872128350030395,152⟩,⟨-5425099600803687691456753797570668902752158553296515908874,-3885727850424554043642126817687151802132032966088409951591,159⟩,⟨-21520551215258942957093586987561760312404234967355753564,2729519382219564659135291605841314020537332213327796385,457⟩,⟨-22613728464340158092162360551531350425875665331043,-152409070779105488737911019179174701427767648325096,517⟩,⟨-644323551938032721382207475938115891205938782,-570865042711077244968606223869657441754765127,4468⟩,⟨13920528380049991230110581753813425,-14065311591700190127808688554911192,5759⟩,⟨49068298476725142438150,-370724491870740647119448,352926⟩,⟨0,0,444996⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell2Block0 : fourCells 0 19806 2 0 = fast13Blocks2 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell2Block1 : fourCells 0 19806 2 1 = fast13Blocks2 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell2Block2 : fourCells 0 19806 2 2 = fast13Blocks2 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell2Block3 : fourCells 0 19806 2 3 = fast13Blocks2 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell2Block4 : fourCells 0 19806 2 4 = fast13Blocks2 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell2Block5 : fourCells 0 19806 2 5 = fast13Blocks2 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell2Block6 : fourCells 0 19806 2 6 = fast13Blocks2 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell2Block7 : fourCells 0 19806 2 7 = fast13Blocks2 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell2Block8 : fourCells 0 19806 2 8 = fast13Blocks2 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell2Block9 : fourCells 0 19806 2 9 = fast13Blocks2 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell2Block10 : fourCells 0 19806 2 10 = fast13Blocks2 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell2Block11 : fourCells 0 19806 2 11 = fast13Blocks2 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell2 : weightedShellBall 0 19806 2 = fast13Shells 2 := by
  apply shell_from_blocks 0 19806 2 fast13Blocks2 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast13Shell2Block0
  · exact fast13Shell2Block1
  · exact fast13Shell2Block2
  · exact fast13Shell2Block3
  · exact fast13Shell2Block4
  · exact fast13Shell2Block5
  · exact fast13Shell2Block6
  · exact fast13Shell2Block7
  · exact fast13Shell2Block8
  · exact fast13Shell2Block9
  · exact fast13Shell2Block10
  · exact fast13Shell2Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell3 : weightedShellBall 0 19806 3 = fast13Shells 3 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast13Blocks4 : Fin 12 → Ball := ![⟨128013826193298737170578952818578744448210986740250126546769,236126049513791494853180880676613797364701484040175208118524,72⟩,⟨-1011462656444483451390560178894644608148475437030779795176,607061879928386085744766253976242891899493386527021298034,74⟩,⟨-1069108045545580068932596196931295113506419887000585787,3682766692009920468748243344314288900798652406235502015,170⟩,⟨-26312099016078196131461778327722095487952125804146,-7038856047390604688523425969025915892028158411945,182⟩,⟨-137869970046963781297167050846462521564073206,64415550351686409907578152775852443906001368,954⟩,⟨-1303680251894518827037141958662863,-3246283789666466332161462930446465,1086⟩,⟨-56690798410440667888223,-34004252862232507658734,60966⟩,⟨0,0,74818⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell4Block0 : fourCells 0 19806 4 0 = fast13Blocks4 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell4Block1 : fourCells 0 19806 4 1 = fast13Blocks4 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell4Block2 : fourCells 0 19806 4 2 = fast13Blocks4 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell4Block3 : fourCells 0 19806 4 3 = fast13Blocks4 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell4Block4 : fourCells 0 19806 4 4 = fast13Blocks4 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell4Block5 : fourCells 0 19806 4 5 = fast13Blocks4 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell4Block6 : fourCells 0 19806 4 6 = fast13Blocks4 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell4Block7 : fourCells 0 19806 4 7 = fast13Blocks4 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell4Block8 : fourCells 0 19806 4 8 = fast13Blocks4 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell4Block9 : fourCells 0 19806 4 9 = fast13Blocks4 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell4Block10 : fourCells 0 19806 4 10 = fast13Blocks4 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell4Block11 : fourCells 0 19806 4 11 = fast13Blocks4 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell4 : weightedShellBall 0 19806 4 = fast13Shells 4 := by
  apply shell_from_blocks 0 19806 4 fast13Blocks4 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast13Shell4Block0
  · exact fast13Shell4Block1
  · exact fast13Shell4Block2
  · exact fast13Shell4Block3
  · exact fast13Shell4Block4
  · exact fast13Shell4Block5
  · exact fast13Shell4Block6
  · exact fast13Shell4Block7
  · exact fast13Shell4Block8
  · exact fast13Shell4Block9
  · exact fast13Shell4Block10
  · exact fast13Shell4Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast13Blocks5 : Fin 12 → Ball := ![⟨6229025303654648901771221207175729628493871758393895003725,8793300037100616496901219543105402698956719148746313195234,72⟩,⟨-7352086118375983929849935686378600411687821064552128231,5795085757128437966875531199407952813787680252661972686,76⟩,⟨-1025263523968231469371043191695692472804859581266747,6026975872701191472569401381079795246720361900025127,185⟩,⟨-1790095908768708624303454702929710961615172569,-310248241082133885681717001737042715170711963,198⟩,⟨-377691669970277799660558789299384528184,210798064131097788403334899187328812777,1608⟩,⟨-7696001033580411243564896,-16675570852588516187879859,1823⟩,⟨-566017417358,-310462410284,258407⟩,⟨0,0,67075⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell5Block0 : fourCells 0 19806 5 0 = fast13Blocks5 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell5Block1 : fourCells 0 19806 5 1 = fast13Blocks5 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell5Block2 : fourCells 0 19806 5 2 = fast13Blocks5 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell5Block3 : fourCells 0 19806 5 3 = fast13Blocks5 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell5Block4 : fourCells 0 19806 5 4 = fast13Blocks5 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell5Block5 : fourCells 0 19806 5 5 = fast13Blocks5 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell5Block6 : fourCells 0 19806 5 6 = fast13Blocks5 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell5Block7 : fourCells 0 19806 5 7 = fast13Blocks5 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell5Block8 : fourCells 0 19806 5 8 = fast13Blocks5 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell5Block9 : fourCells 0 19806 5 9 = fast13Blocks5 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell5Block10 : fourCells 0 19806 5 10 = fast13Blocks5 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell5Block11 : fourCells 0 19806 5 11 = fast13Blocks5 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell5 : weightedShellBall 0 19806 5 = fast13Shells 5 := by
  apply shell_from_blocks 0 19806 5 fast13Blocks5 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast13Shell5Block0
  · exact fast13Shell5Block1
  · exact fast13Shell5Block2
  · exact fast13Shell5Block3
  · exact fast13Shell5Block4
  · exact fast13Shell5Block5
  · exact fast13Shell5Block6
  · exact fast13Shell5Block7
  · exact fast13Shell5Block8
  · exact fast13Shell5Block9
  · exact fast13Shell5Block10
  · exact fast13Shell5Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell6 : weightedShellBall 0 19806 6 = fast13Shells 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell7 : weightedShellBall 0 19806 7 = fast13Shells 7 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast13Blocks8 : Fin 12 → Ball := ![⟨522301077654622737017117111701628177437523657053188515,432153517927014222534803444541869602316580839389385439,77⟩,⟨-2990330068696724472631773364464922127241410432742,3773781606590621862939571111414549857697431096879,80⟩,⟨763546180916431228461328683510436811526021,26890307082204820489101803740860530513127868,277⟩,⟨-618191473703323555481174110576765,-16581523157801796921491141180367,307⟩,⟨-9498784447304739686081,6807337139734782058330,11077⟩,⟨0,0,12186⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell8Block0 : fourCells 0 19806 8 0 = fast13Blocks8 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell8Block1 : fourCells 0 19806 8 1 = fast13Blocks8 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell8Block2 : fourCells 0 19806 8 2 = fast13Blocks8 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell8Block3 : fourCells 0 19806 8 3 = fast13Blocks8 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell8Block4 : fourCells 0 19806 8 4 = fast13Blocks8 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell8Block5 : fourCells 0 19806 8 5 = fast13Blocks8 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell8Block6 : fourCells 0 19806 8 6 = fast13Blocks8 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell8Block7 : fourCells 0 19806 8 7 = fast13Blocks8 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell8Block8 : fourCells 0 19806 8 8 = fast13Blocks8 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell8Block9 : fourCells 0 19806 8 9 = fast13Blocks8 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell8Block10 : fourCells 0 19806 8 10 = fast13Blocks8 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell8Block11 : fourCells 0 19806 8 11 = fast13Blocks8 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell8 : weightedShellBall 0 19806 8 = fast13Shells 8 := by
  apply shell_from_blocks 0 19806 8 fast13Blocks8 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast13Shell8Block0
  · exact fast13Shell8Block1
  · exact fast13Shell8Block2
  · exact fast13Shell8Block3
  · exact fast13Shell8Block4
  · exact fast13Shell8Block5
  · exact fast13Shell8Block6
  · exact fast13Shell8Block7
  · exact fast13Shell8Block8
  · exact fast13Shell8Block9
  · exact fast13Shell8Block10
  · exact fast13Shell8Block11

private def fast13Blocks9 : Fin 12 → Ball := ![⟨21841727641646948412342640708657478577192904719089102,15911698137179931222073864602201130445504027559928882,80⟩,⟨-22795391271078762161084795857750359620382864038,31867994661002541714606934529737470991478245948,82⟩,⟨3068397588198369895049168547126458635558,45039011056562373694361511692638095341485,336⟩,⟨-44562330500124622879424100140,50276154662898412048559130,371⟩,⟨-29051862973843139,21775506503061156,22496⟩,⟨0,0,17331⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell9Block0 : fourCells 0 19806 9 0 = fast13Blocks9 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell9Block1 : fourCells 0 19806 9 1 = fast13Blocks9 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell9Block2 : fourCells 0 19806 9 2 = fast13Blocks9 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell9Block3 : fourCells 0 19806 9 3 = fast13Blocks9 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell9Block4 : fourCells 0 19806 9 4 = fast13Blocks9 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell9Block5 : fourCells 0 19806 9 5 = fast13Blocks9 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell9Block6 : fourCells 0 19806 9 6 = fast13Blocks9 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell9Block7 : fourCells 0 19806 9 7 = fast13Blocks9 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell9Block8 : fourCells 0 19806 9 8 = fast13Blocks9 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell9Block9 : fourCells 0 19806 9 9 = fast13Blocks9 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell9Block10 : fourCells 0 19806 9 10 = fast13Blocks9 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell9Block11 : fourCells 0 19806 9 11 = fast13Blocks9 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell9 : weightedShellBall 0 19806 9 = fast13Shells 9 := by
  apply shell_from_blocks 0 19806 9 fast13Blocks9 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast13Shell9Block0
  · exact fast13Shell9Block1
  · exact fast13Shell9Block2
  · exact fast13Shell9Block3
  · exact fast13Shell9Block4
  · exact fast13Shell9Block5
  · exact fast13Shell9Block6
  · exact fast13Shell9Block7
  · exact fast13Shell9Block8
  · exact fast13Shell9Block9
  · exact fast13Shell9Block10
  · exact fast13Shell9Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast13Blocks10 : Fin 12 → Ball := ![⟨905653006119035895779571362293921962545538221192204,589728955324598618719854087822982932650551453131995,81⟩,⟨-176087341535045879160663143808086807046542534,268588979350935375339345837061582135746802027,84⟩,⟨7661149647878462077642813182756142156,76077394507313577713078189732248561715,418⟩,⟨-3245736519492672673137296,76916643513727592915916,465⟩,⟨-90126867127,70006998723,46393⟩,⟨0,0,11891⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell10Block0 : fourCells 0 19806 10 0 = fast13Blocks10 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell10Block1 : fourCells 0 19806 10 1 = fast13Blocks10 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell10Block2 : fourCells 0 19806 10 2 = fast13Blocks10 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell10Block3 : fourCells 0 19806 10 3 = fast13Blocks10 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell10Block4 : fourCells 0 19806 10 4 = fast13Blocks10 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell10Block5 : fourCells 0 19806 10 5 = fast13Blocks10 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell10Block6 : fourCells 0 19806 10 6 = fast13Blocks10 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell10Block7 : fourCells 0 19806 10 7 = fast13Blocks10 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell10Block8 : fourCells 0 19806 10 8 = fast13Blocks10 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell10Block9 : fourCells 0 19806 10 9 = fast13Blocks10 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell10Block10 : fourCells 0 19806 10 10 = fast13Blocks10 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell10Block11 : fourCells 0 19806 10 11 = fast13Blocks10 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell10 : weightedShellBall 0 19806 10 = fast13Shells 10 := by
  apply shell_from_blocks 0 19806 10 fast13Blocks10 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast13Shell10Block0
  · exact fast13Shell10Block1
  · exact fast13Shell10Block2
  · exact fast13Shell10Block3
  · exact fast13Shell10Block4
  · exact fast13Shell10Block5
  · exact fast13Shell10Block6
  · exact fast13Shell10Block7
  · exact fast13Shell10Block8
  · exact fast13Shell10Block9
  · exact fast13Shell10Block10
  · exact fast13Shell10Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell11 : weightedShellBall 0 19806 11 = fast13Shells 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell12 : weightedShellBall 0 19806 12 = fast13Shells 12 := by decide +kernel

private def fast13Blocks13 : Fin 12 → Ball := ![⟨63301647327514347404905857804540124572870792966,31329988454776291842626727181490710111537958818,91⟩,⟨-86745816101929734733384372557185392928,161656464594106955521334062813239549177,94⟩,⟨65335989524480628289398181344,382551202414480855489536593227,930⟩,⟨-1315704430275,93675820566,1041⟩,⟨0,0,234816⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell13Block0 : fourCells 0 19806 13 0 = fast13Blocks13 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell13Block1 : fourCells 0 19806 13 1 = fast13Blocks13 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell13Block2 : fourCells 0 19806 13 2 = fast13Blocks13 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell13Block3 : fourCells 0 19806 13 3 = fast13Blocks13 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell13Block4 : fourCells 0 19806 13 4 = fast13Blocks13 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell13Block5 : fourCells 0 19806 13 5 = fast13Blocks13 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell13Block6 : fourCells 0 19806 13 6 = fast13Blocks13 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell13Block7 : fourCells 0 19806 13 7 = fast13Blocks13 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell13Block8 : fourCells 0 19806 13 8 = fast13Blocks13 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell13Block9 : fourCells 0 19806 13 9 = fast13Blocks13 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell13Block10 : fourCells 0 19806 13 10 = fast13Blocks13 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell13Block11 : fourCells 0 19806 13 11 = fast13Blocks13 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell13 : weightedShellBall 0 19806 13 = fast13Shells 13 := by
  apply shell_from_blocks 0 19806 13 fast13Blocks13 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast13Shell13Block0
  · exact fast13Shell13Block1
  · exact fast13Shell13Block2
  · exact fast13Shell13Block3
  · exact fast13Shell13Block4
  · exact fast13Shell13Block5
  · exact fast13Shell13Block6
  · exact fast13Shell13Block7
  · exact fast13Shell13Block8
  · exact fast13Shell13Block9
  · exact fast13Shell13Block10
  · exact fast13Shell13Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell14 : weightedShellBall 0 19806 14 = fast13Shells 14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell15 : weightedShellBall 0 19806 15 = fast13Shells 15 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast13Blocks16 : Fin 12 → Ball := ![⟨4415719421354686272991706820677939302839172,1765264865798648908739842085493096077914673,105⟩,⟨-46119633848479127506168381015698,99116564115746863653172171227071,110⟩,⟨436950773881118315851,2019104950133544558581,2424⟩,⟨0,0,2687⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell16Block0 : fourCells 0 19806 16 0 = fast13Blocks16 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell16Block1 : fourCells 0 19806 16 1 = fast13Blocks16 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell16Block2 : fourCells 0 19806 16 2 = fast13Blocks16 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell16Block3 : fourCells 0 19806 16 3 = fast13Blocks16 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell16Block4 : fourCells 0 19806 16 4 = fast13Blocks16 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell16Block5 : fourCells 0 19806 16 5 = fast13Blocks16 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell16Block6 : fourCells 0 19806 16 6 = fast13Blocks16 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell16Block7 : fourCells 0 19806 16 7 = fast13Blocks16 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell16Block8 : fourCells 0 19806 16 8 = fast13Blocks16 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell16Block9 : fourCells 0 19806 16 9 = fast13Blocks16 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell16Block10 : fourCells 0 19806 16 10 = fast13Blocks16 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell16Block11 : fourCells 0 19806 16 11 = fast13Blocks16 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell16 : weightedShellBall 0 19806 16 = fast13Shells 16 := by
  apply shell_from_blocks 0 19806 16 fast13Blocks16 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast13Shell16Block0
  · exact fast13Shell16Block1
  · exact fast13Shell16Block2
  · exact fast13Shell16Block3
  · exact fast13Shell16Block4
  · exact fast13Shell16Block5
  · exact fast13Shell16Block6
  · exact fast13Shell16Block7
  · exact fast13Shell16Block8
  · exact fast13Shell16Block9
  · exact fast13Shell16Block10
  · exact fast13Shell16Block11

private def fast13Blocks17 : Fin 12 → Ball := ![⟨182131276577189195055787807085423165607139,68437526663867719537448022449652187258266,112⟩,⟨-378468186330566157374747320420,845782416542155060806988042349,118⟩,⟨809062986727942300,3544244675595601391,3419⟩,⟨0,0,3756⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell17Block0 : fourCells 0 19806 17 0 = fast13Blocks17 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell17Block1 : fourCells 0 19806 17 1 = fast13Blocks17 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell17Block2 : fourCells 0 19806 17 2 = fast13Blocks17 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell17Block3 : fourCells 0 19806 17 3 = fast13Blocks17 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell17Block4 : fourCells 0 19806 17 4 = fast13Blocks17 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell17Block5 : fourCells 0 19806 17 5 = fast13Blocks17 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell17Block6 : fourCells 0 19806 17 6 = fast13Blocks17 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell17Block7 : fourCells 0 19806 17 7 = fast13Blocks17 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell17Block8 : fourCells 0 19806 17 8 = fast13Blocks17 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell17Block9 : fourCells 0 19806 17 9 = fast13Blocks17 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell17Block10 : fourCells 0 19806 17 10 = fast13Blocks17 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell17Block11 : fourCells 0 19806 17 11 = fast13Blocks17 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell17 : weightedShellBall 0 19806 17 = fast13Shells 17 := by
  apply shell_from_blocks 0 19806 17 fast13Blocks17 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast13Shell17Block0
  · exact fast13Shell17Block1
  · exact fast13Shell17Block2
  · exact fast13Shell17Block3
  · exact fast13Shell17Block4
  · exact fast13Shell17Block5
  · exact fast13Shell17Block6
  · exact fast13Shell17Block7
  · exact fast13Shell17Block8
  · exact fast13Shell17Block9
  · exact fast13Shell17Block10
  · exact fast13Shell17Block11

private def fast13Blocks18 : Fin 12 → Ball := ![⟨7521679323550339423759970430360511326444,2666379014869810203281969337522395023317,120⟩,⟨-3122482833121189007022814767,7232321242851633823358187907,126⟩,⟨1491386658571340,6242515349460861,4840⟩,⟨0,0,4054⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell18Block0 : fourCells 0 19806 18 0 = fast13Blocks18 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell18Block1 : fourCells 0 19806 18 1 = fast13Blocks18 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell18Block2 : fourCells 0 19806 18 2 = fast13Blocks18 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell18Block3 : fourCells 0 19806 18 3 = fast13Blocks18 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell18Block4 : fourCells 0 19806 18 4 = fast13Blocks18 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell18Block5 : fourCells 0 19806 18 5 = fast13Blocks18 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell18Block6 : fourCells 0 19806 18 6 = fast13Blocks18 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell18Block7 : fourCells 0 19806 18 7 = fast13Blocks18 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell18Block8 : fourCells 0 19806 18 8 = fast13Blocks18 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell18Block9 : fourCells 0 19806 18 9 = fast13Blocks18 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell18Block10 : fourCells 0 19806 18 10 = fast13Blocks18 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell18Block11 : fourCells 0 19806 18 11 = fast13Blocks18 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell18 : weightedShellBall 0 19806 18 = fast13Shells 18 := by
  apply shell_from_blocks 0 19806 18 fast13Blocks18 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast13Shell18Block0
  · exact fast13Shell18Block1
  · exact fast13Shell18Block2
  · exact fast13Shell18Block3
  · exact fast13Shell18Block4
  · exact fast13Shell18Block5
  · exact fast13Shell18Block6
  · exact fast13Shell18Block7
  · exact fast13Shell18Block8
  · exact fast13Shell18Block9
  · exact fast13Shell18Block10
  · exact fast13Shell18Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell19 : weightedShellBall 0 19806 19 = fast13Shells 19 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast13Blocks20 : Fin 12 → Ball := ![⟨12879302557176271314586637128954364921,4101894643985503291470091546898619318,142⟩,⟨-215545583328990726963300,531918842853796819405103,149⟩,⟨5024674202,19538357105,9873⟩,⟨0,0,2676⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell20Block0 : fourCells 0 19806 20 0 = fast13Blocks20 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell20Block1 : fourCells 0 19806 20 1 = fast13Blocks20 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell20Block2 : fourCells 0 19806 20 2 = fast13Blocks20 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell20Block3 : fourCells 0 19806 20 3 = fast13Blocks20 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell20Block4 : fourCells 0 19806 20 4 = fast13Blocks20 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell20Block5 : fourCells 0 19806 20 5 = fast13Blocks20 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell20Block6 : fourCells 0 19806 20 6 = fast13Blocks20 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell20Block7 : fourCells 0 19806 20 7 = fast13Blocks20 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell20Block8 : fourCells 0 19806 20 8 = fast13Blocks20 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell20Block9 : fourCells 0 19806 20 9 = fast13Blocks20 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell20Block10 : fourCells 0 19806 20 10 = fast13Blocks20 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell20Block11 : fourCells 0 19806 20 11 = fast13Blocks20 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell20 : weightedShellBall 0 19806 20 = fast13Shells 20 := by
  apply shell_from_blocks 0 19806 20 fast13Blocks20 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast13Shell20Block0
  · exact fast13Shell20Block1
  · exact fast13Shell20Block2
  · exact fast13Shell20Block3
  · exact fast13Shell20Block4
  · exact fast13Shell20Block5
  · exact fast13Shell20Block6
  · exact fast13Shell20Block7
  · exact fast13Shell20Block8
  · exact fast13Shell20Block9
  · exact fast13Shell20Block10
  · exact fast13Shell20Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell21 : weightedShellBall 0 19806 21 = fast13Shells 21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell22 : weightedShellBall 0 19806 22 = fast13Shells 22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell23 : weightedShellBall 0 19806 23 = fast13Shells 23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell24 : weightedShellBall 0 19806 24 = fast13Shells 24 := by decide +kernel

private def fast13Blocks25 : Fin 12 → Ball := ![⟨1597827366924351803680746965432,405993028367004227063352843271,238⟩,⟨-9098452774790,25399780674844,254⟩,⟨0,0,46300⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell25Block0 : fourCells 0 19806 25 0 = fast13Blocks25 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell25Block1 : fourCells 0 19806 25 1 = fast13Blocks25 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell25Block2 : fourCells 0 19806 25 2 = fast13Blocks25 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell25Block3 : fourCells 0 19806 25 3 = fast13Blocks25 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell25Block4 : fourCells 0 19806 25 4 = fast13Blocks25 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell25Block5 : fourCells 0 19806 25 5 = fast13Blocks25 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell25Block6 : fourCells 0 19806 25 6 = fast13Blocks25 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell25Block7 : fourCells 0 19806 25 7 = fast13Blocks25 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell25Block8 : fourCells 0 19806 25 8 = fast13Blocks25 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell25Block9 : fourCells 0 19806 25 9 = fast13Blocks25 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell25Block10 : fourCells 0 19806 25 10 = fast13Blocks25 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell25Block11 : fourCells 0 19806 25 11 = fast13Blocks25 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell25 : weightedShellBall 0 19806 25 = fast13Shells 25 := by
  apply shell_from_blocks 0 19806 25 fast13Blocks25 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast13Shell25Block0
  · exact fast13Shell25Block1
  · exact fast13Shell25Block2
  · exact fast13Shell25Block3
  · exact fast13Shell25Block4
  · exact fast13Shell25Block5
  · exact fast13Shell25Block6
  · exact fast13Shell25Block7
  · exact fast13Shell25Block8
  · exact fast13Shell25Block9
  · exact fast13Shell25Block10
  · exact fast13Shell25Block11

private def fast13Blocks26 : Fin 12 → Ball := ![⟨66646544922347663969298854777,16276739147803049945183091160,268⟩,⟨-77236359776,220011273748,286⟩,⟨0,0,46091⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell26Block0 : fourCells 0 19806 26 0 = fast13Blocks26 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell26Block1 : fourCells 0 19806 26 1 = fast13Blocks26 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell26Block2 : fourCells 0 19806 26 2 = fast13Blocks26 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell26Block3 : fourCells 0 19806 26 3 = fast13Blocks26 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell26Block4 : fourCells 0 19806 26 4 = fast13Blocks26 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell26Block5 : fourCells 0 19806 26 5 = fast13Blocks26 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell26Block6 : fourCells 0 19806 26 6 = fast13Blocks26 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell26Block7 : fourCells 0 19806 26 7 = fast13Blocks26 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell26Block8 : fourCells 0 19806 26 8 = fast13Blocks26 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell26Block9 : fourCells 0 19806 26 9 = fast13Blocks26 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell26Block10 : fourCells 0 19806 26 10 = fast13Blocks26 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell26Block11 : fourCells 0 19806 26 11 = fast13Blocks26 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell26 : weightedShellBall 0 19806 26 = fast13Shells 26 := by
  apply shell_from_blocks 0 19806 26 fast13Blocks26 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast13Shell26Block0
  · exact fast13Shell26Block1
  · exact fast13Shell26Block2
  · exact fast13Shell26Block3
  · exact fast13Shell26Block4
  · exact fast13Shell26Block5
  · exact fast13Shell26Block6
  · exact fast13Shell26Block7
  · exact fast13Shell26Block8
  · exact fast13Shell26Block9
  · exact fast13Shell26Block10
  · exact fast13Shell26Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell27 : weightedShellBall 0 19806 27 = fast13Shells 27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell28 : weightedShellBall 0 19806 28 = fast13Shells 28 := by decide +kernel

private def fast13Blocks29 : Fin 12 → Ball := ![⟨4866120880461081297998896,1064486237283201356730961,404⟩,⟨-47896,143977,431⟩,⟨0,0,80663⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell29Block0 : fourCells 0 19806 29 0 = fast13Blocks29 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell29Block1 : fourCells 0 19806 29 1 = fast13Blocks29 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell29Block2 : fourCells 0 19806 29 2 = fast13Blocks29 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell29Block3 : fourCells 0 19806 29 3 = fast13Blocks29 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell29Block4 : fourCells 0 19806 29 4 = fast13Blocks29 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell29Block5 : fourCells 0 19806 29 5 = fast13Blocks29 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell29Block6 : fourCells 0 19806 29 6 = fast13Blocks29 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell29Block7 : fourCells 0 19806 29 7 = fast13Blocks29 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell29Block8 : fourCells 0 19806 29 8 = fast13Blocks29 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell29Block9 : fourCells 0 19806 29 9 = fast13Blocks29 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell29Block10 : fourCells 0 19806 29 10 = fast13Blocks29 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell29Block11 : fourCells 0 19806 29 11 = fast13Blocks29 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell29 : weightedShellBall 0 19806 29 = fast13Shells 29 := by
  apply shell_from_blocks 0 19806 29 fast13Blocks29 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast13Shell29Block0
  · exact fast13Shell29Block1
  · exact fast13Shell29Block2
  · exact fast13Shell29Block3
  · exact fast13Shell29Block4
  · exact fast13Shell29Block5
  · exact fast13Shell29Block6
  · exact fast13Shell29Block7
  · exact fast13Shell29Block8
  · exact fast13Shell29Block9
  · exact fast13Shell29Block10
  · exact fast13Shell29Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell30 : weightedShellBall 0 19806 30 = fast13Shells 30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell31 : weightedShellBall 0 19806 31 = fast13Shells 31 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast13Blocks32 : Fin 12 → Ball := ![⟨358231240982582760865,70967174176606689317,638⟩,⟨0,0,676⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell32Block0 : fourCells 0 19806 32 0 = fast13Blocks32 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell32Block1 : fourCells 0 19806 32 1 = fast13Blocks32 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell32Block2 : fourCells 0 19806 32 2 = fast13Blocks32 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell32Block3 : fourCells 0 19806 32 3 = fast13Blocks32 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell32Block4 : fourCells 0 19806 32 4 = fast13Blocks32 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell32Block5 : fourCells 0 19806 32 5 = fast13Blocks32 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell32Block6 : fourCells 0 19806 32 6 = fast13Blocks32 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell32Block7 : fourCells 0 19806 32 7 = fast13Blocks32 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell32Block8 : fourCells 0 19806 32 8 = fast13Blocks32 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell32Block9 : fourCells 0 19806 32 9 = fast13Blocks32 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell32Block10 : fourCells 0 19806 32 10 = fast13Blocks32 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell32Block11 : fourCells 0 19806 32 11 = fast13Blocks32 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell32 : weightedShellBall 0 19806 32 = fast13Shells 32 := by
  apply shell_from_blocks 0 19806 32 fast13Blocks32 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast13Shell32Block0
  · exact fast13Shell32Block1
  · exact fast13Shell32Block2
  · exact fast13Shell32Block3
  · exact fast13Shell32Block4
  · exact fast13Shell32Block5
  · exact fast13Shell32Block6
  · exact fast13Shell32Block7
  · exact fast13Shell32Block8
  · exact fast13Shell32Block9
  · exact fast13Shell32Block10
  · exact fast13Shell32Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell33 : weightedShellBall 0 19806 33 = fast13Shells 33 := by decide +kernel

private def fast13Blocks34 : Fin 12 → Ball := ![⟨631777580385928014,117749745551129030,878⟩,⟨0,0,928⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell34Block0 : fourCells 0 19806 34 0 = fast13Blocks34 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell34Block1 : fourCells 0 19806 34 1 = fast13Blocks34 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell34Block2 : fourCells 0 19806 34 2 = fast13Blocks34 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell34Block3 : fourCells 0 19806 34 3 = fast13Blocks34 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell34Block4 : fourCells 0 19806 34 4 = fast13Blocks34 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell34Block5 : fourCells 0 19806 34 5 = fast13Blocks34 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell34Block6 : fourCells 0 19806 34 6 = fast13Blocks34 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell34Block7 : fourCells 0 19806 34 7 = fast13Blocks34 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell34Block8 : fourCells 0 19806 34 8 = fast13Blocks34 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell34Block9 : fourCells 0 19806 34 9 = fast13Blocks34 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell34Block10 : fourCells 0 19806 34 10 = fast13Blocks34 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell34Block11 : fourCells 0 19806 34 11 = fast13Blocks34 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell34 : weightedShellBall 0 19806 34 = fast13Shells 34 := by
  apply shell_from_blocks 0 19806 34 fast13Blocks34 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast13Shell34Block0
  · exact fast13Shell34Block1
  · exact fast13Shell34Block2
  · exact fast13Shell34Block3
  · exact fast13Shell34Block4
  · exact fast13Shell34Block5
  · exact fast13Shell34Block6
  · exact fast13Shell34Block7
  · exact fast13Shell34Block8
  · exact fast13Shell34Block9
  · exact fast13Shell34Block10
  · exact fast13Shell34Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell35 : weightedShellBall 0 19806 35 = fast13Shells 35 := by decide +kernel

private def fast13Blocks36 : Fin 12 → Ball := ![⟨1117419565401704,196626591622373,1232⟩,⟨0,0,958⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell36Block0 : fourCells 0 19806 36 0 = fast13Blocks36 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell36Block1 : fourCells 0 19806 36 1 = fast13Blocks36 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell36Block2 : fourCells 0 19806 36 2 = fast13Blocks36 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell36Block3 : fourCells 0 19806 36 3 = fast13Blocks36 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell36Block4 : fourCells 0 19806 36 4 = fast13Blocks36 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell36Block5 : fourCells 0 19806 36 5 = fast13Blocks36 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell36Block6 : fourCells 0 19806 36 6 = fast13Blocks36 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell36Block7 : fourCells 0 19806 36 7 = fast13Blocks36 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell36Block8 : fourCells 0 19806 36 8 = fast13Blocks36 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell36Block9 : fourCells 0 19806 36 9 = fast13Blocks36 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell36Block10 : fourCells 0 19806 36 10 = fast13Blocks36 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell36Block11 : fourCells 0 19806 36 11 = fast13Blocks36 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell36 : weightedShellBall 0 19806 36 = fast13Shells 36 := by
  apply shell_from_blocks 0 19806 36 fast13Blocks36 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast13Shell36Block0
  · exact fast13Shell36Block1
  · exact fast13Shell36Block2
  · exact fast13Shell36Block3
  · exact fast13Shell36Block4
  · exact fast13Shell36Block5
  · exact fast13Shell36Block6
  · exact fast13Shell36Block7
  · exact fast13Shell36Block8
  · exact fast13Shell36Block9
  · exact fast13Shell36Block10
  · exact fast13Shell36Block11

private def fast13Blocks37 : Fin 12 → Ball := ![⟨47041011377185,8052626229627,1456⟩,⟨0,0,749⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell37Block0 : fourCells 0 19806 37 0 = fast13Blocks37 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell37Block1 : fourCells 0 19806 37 1 = fast13Blocks37 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell37Block2 : fourCells 0 19806 37 2 = fast13Blocks37 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell37Block3 : fourCells 0 19806 37 3 = fast13Blocks37 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell37Block4 : fourCells 0 19806 37 4 = fast13Blocks37 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell37Block5 : fourCells 0 19806 37 5 = fast13Blocks37 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell37Block6 : fourCells 0 19806 37 6 = fast13Blocks37 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell37Block7 : fourCells 0 19806 37 7 = fast13Blocks37 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell37Block8 : fourCells 0 19806 37 8 = fast13Blocks37 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell37Block9 : fourCells 0 19806 37 9 = fast13Blocks37 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell37Block10 : fourCells 0 19806 37 10 = fast13Blocks37 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell37Block11 : fourCells 0 19806 37 11 = fast13Blocks37 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell37 : weightedShellBall 0 19806 37 = fast13Shells 37 := by
  apply shell_from_blocks 0 19806 37 fast13Blocks37 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast13Shell37Block0
  · exact fast13Shell37Block1
  · exact fast13Shell37Block2
  · exact fast13Shell37Block3
  · exact fast13Shell37Block4
  · exact fast13Shell37Block5
  · exact fast13Shell37Block6
  · exact fast13Shell37Block7
  · exact fast13Shell37Block8
  · exact fast13Shell37Block9
  · exact fast13Shell37Block10
  · exact fast13Shell37Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell38 : weightedShellBall 0 19806 38 = fast13Shells 38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell39 : weightedShellBall 0 19806 39 = fast13Shells 39 := by decide +kernel

private def fast13Blocks40 : Fin 12 → Ball := ![⟨3522461701,557538654,2453⟩,⟨0,0,625⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell40Block0 : fourCells 0 19806 40 0 = fast13Blocks40 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell40Block1 : fourCells 0 19806 40 1 = fast13Blocks40 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell40Block2 : fourCells 0 19806 40 2 = fast13Blocks40 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell40Block3 : fourCells 0 19806 40 3 = fast13Blocks40 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell40Block4 : fourCells 0 19806 40 4 = fast13Blocks40 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell40Block5 : fourCells 0 19806 40 5 = fast13Blocks40 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell40Block6 : fourCells 0 19806 40 6 = fast13Blocks40 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell40Block7 : fourCells 0 19806 40 7 = fast13Blocks40 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell40Block8 : fourCells 0 19806 40 8 = fast13Blocks40 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell40Block9 : fourCells 0 19806 40 9 = fast13Blocks40 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell40Block10 : fourCells 0 19806 40 10 = fast13Blocks40 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell40Block11 : fourCells 0 19806 40 11 = fast13Blocks40 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell40 : weightedShellBall 0 19806 40 = fast13Shells 40 := by
  apply shell_from_blocks 0 19806 40 fast13Blocks40 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast13Shell40Block0
  · exact fast13Shell40Block1
  · exact fast13Shell40Block2
  · exact fast13Shell40Block3
  · exact fast13Shell40Block4
  · exact fast13Shell40Block5
  · exact fast13Shell40Block6
  · exact fast13Shell40Block7
  · exact fast13Shell40Block8
  · exact fast13Shell40Block9
  · exact fast13Shell40Block10
  · exact fast13Shell40Block11

private def fast13Blocks41 : Fin 12 → Ball := ![⟨148637477,22949949,2931⟩,⟨0,0,1051⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell41Block0 : fourCells 0 19806 41 0 = fast13Blocks41 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell41Block1 : fourCells 0 19806 41 1 = fast13Blocks41 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell41Block2 : fourCells 0 19806 41 2 = fast13Blocks41 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell41Block3 : fourCells 0 19806 41 3 = fast13Blocks41 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell41Block4 : fourCells 0 19806 41 4 = fast13Blocks41 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell41Block5 : fourCells 0 19806 41 5 = fast13Blocks41 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell41Block6 : fourCells 0 19806 41 6 = fast13Blocks41 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell41Block7 : fourCells 0 19806 41 7 = fast13Blocks41 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell41Block8 : fourCells 0 19806 41 8 = fast13Blocks41 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell41Block9 : fourCells 0 19806 41 9 = fast13Blocks41 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell41Block10 : fourCells 0 19806 41 10 = fast13Blocks41 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell41Block11 : fourCells 0 19806 41 11 = fast13Blocks41 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell41 : weightedShellBall 0 19806 41 = fast13Shells 41 := by
  apply shell_from_blocks 0 19806 41 fast13Blocks41 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast13Shell41Block0
  · exact fast13Shell41Block1
  · exact fast13Shell41Block2
  · exact fast13Shell41Block3
  · exact fast13Shell41Block4
  · exact fast13Shell41Block5
  · exact fast13Shell41Block6
  · exact fast13Shell41Block7
  · exact fast13Shell41Block8
  · exact fast13Shell41Block9
  · exact fast13Shell41Block10
  · exact fast13Shell41Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell42 : weightedShellBall 0 19806 42 = fast13Shells 42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell43 : weightedShellBall 0 19806 43 = fast13Shells 43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell44 : weightedShellBall 0 19806 44 = fast13Shells 44 := by decide +kernel

private def fast13Blocks45 : Fin 12 → Ball := ![⟨416,79,6023⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell45Block0 : fourCells 0 19806 45 0 = fast13Blocks45 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell45Block1 : fourCells 0 19806 45 1 = fast13Blocks45 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell45Block2 : fourCells 0 19806 45 2 = fast13Blocks45 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell45Block3 : fourCells 0 19806 45 3 = fast13Blocks45 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell45Block4 : fourCells 0 19806 45 4 = fast13Blocks45 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell45Block5 : fourCells 0 19806 45 5 = fast13Blocks45 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell45Block6 : fourCells 0 19806 45 6 = fast13Blocks45 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell45Block7 : fourCells 0 19806 45 7 = fast13Blocks45 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell45Block8 : fourCells 0 19806 45 8 = fast13Blocks45 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell45Block9 : fourCells 0 19806 45 9 = fast13Blocks45 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell45Block10 : fourCells 0 19806 45 10 = fast13Blocks45 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell45Block11 : fourCells 0 19806 45 11 = fast13Blocks45 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell45 : weightedShellBall 0 19806 45 = fast13Shells 45 := by
  apply shell_from_blocks 0 19806 45 fast13Blocks45 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast13Shell45Block0
  · exact fast13Shell45Block1
  · exact fast13Shell45Block2
  · exact fast13Shell45Block3
  · exact fast13Shell45Block4
  · exact fast13Shell45Block5
  · exact fast13Shell45Block6
  · exact fast13Shell45Block7
  · exact fast13Shell45Block8
  · exact fast13Shell45Block9
  · exact fast13Shell45Block10
  · exact fast13Shell45Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell46 : weightedShellBall 0 19806 46 = fast13Shells 46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell47 : weightedShellBall 0 19806 47 = fast13Shells 47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell48 : weightedShellBall 0 19806 48 = fast13Shells 48 := by decide +kernel

private def fast13Blocks49 : Fin 12 → Ball := ![⟨0,0,10052⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell49Block0 : fourCells 0 19806 49 0 = fast13Blocks49 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell49Block1 : fourCells 0 19806 49 1 = fast13Blocks49 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell49Block2 : fourCells 0 19806 49 2 = fast13Blocks49 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell49Block3 : fourCells 0 19806 49 3 = fast13Blocks49 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell49Block4 : fourCells 0 19806 49 4 = fast13Blocks49 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell49Block5 : fourCells 0 19806 49 5 = fast13Blocks49 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell49Block6 : fourCells 0 19806 49 6 = fast13Blocks49 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell49Block7 : fourCells 0 19806 49 7 = fast13Blocks49 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell49Block8 : fourCells 0 19806 49 8 = fast13Blocks49 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell49Block9 : fourCells 0 19806 49 9 = fast13Blocks49 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell49Block10 : fourCells 0 19806 49 10 = fast13Blocks49 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell49Block11 : fourCells 0 19806 49 11 = fast13Blocks49 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell49 : weightedShellBall 0 19806 49 = fast13Shells 49 := by
  apply shell_from_blocks 0 19806 49 fast13Blocks49 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast13Shell49Block0
  · exact fast13Shell49Block1
  · exact fast13Shell49Block2
  · exact fast13Shell49Block3
  · exact fast13Shell49Block4
  · exact fast13Shell49Block5
  · exact fast13Shell49Block6
  · exact fast13Shell49Block7
  · exact fast13Shell49Block8
  · exact fast13Shell49Block9
  · exact fast13Shell49Block10
  · exact fast13Shell49Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast13Blocks50 : Fin 12 → Ball := ![⟨0,0,11362⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell50Block0 : fourCells 0 19806 50 0 = fast13Blocks50 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell50Block1 : fourCells 0 19806 50 1 = fast13Blocks50 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell50Block2 : fourCells 0 19806 50 2 = fast13Blocks50 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell50Block3 : fourCells 0 19806 50 3 = fast13Blocks50 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell50Block4 : fourCells 0 19806 50 4 = fast13Blocks50 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell50Block5 : fourCells 0 19806 50 5 = fast13Blocks50 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell50Block6 : fourCells 0 19806 50 6 = fast13Blocks50 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell50Block7 : fourCells 0 19806 50 7 = fast13Blocks50 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell50Block8 : fourCells 0 19806 50 8 = fast13Blocks50 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell50Block9 : fourCells 0 19806 50 9 = fast13Blocks50 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell50Block10 : fourCells 0 19806 50 10 = fast13Blocks50 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell50Block11 : fourCells 0 19806 50 11 = fast13Blocks50 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell50 : weightedShellBall 0 19806 50 = fast13Shells 50 := by
  apply shell_from_blocks 0 19806 50 fast13Blocks50 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast13Shell50Block0
  · exact fast13Shell50Block1
  · exact fast13Shell50Block2
  · exact fast13Shell50Block3
  · exact fast13Shell50Block4
  · exact fast13Shell50Block5
  · exact fast13Shell50Block6
  · exact fast13Shell50Block7
  · exact fast13Shell50Block8
  · exact fast13Shell50Block9
  · exact fast13Shell50Block10
  · exact fast13Shell50Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell51 : weightedShellBall 0 19806 51 = fast13Shells 51 := by decide +kernel

private def fast13Blocks52 : Fin 12 → Ball := ![⟨0,0,10986⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell52Block0 : fourCells 0 19806 52 0 = fast13Blocks52 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell52Block1 : fourCells 0 19806 52 1 = fast13Blocks52 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell52Block2 : fourCells 0 19806 52 2 = fast13Blocks52 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell52Block3 : fourCells 0 19806 52 3 = fast13Blocks52 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell52Block4 : fourCells 0 19806 52 4 = fast13Blocks52 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell52Block5 : fourCells 0 19806 52 5 = fast13Blocks52 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell52Block6 : fourCells 0 19806 52 6 = fast13Blocks52 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell52Block7 : fourCells 0 19806 52 7 = fast13Blocks52 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell52Block8 : fourCells 0 19806 52 8 = fast13Blocks52 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell52Block9 : fourCells 0 19806 52 9 = fast13Blocks52 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell52Block10 : fourCells 0 19806 52 10 = fast13Blocks52 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell52Block11 : fourCells 0 19806 52 11 = fast13Blocks52 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell52 : weightedShellBall 0 19806 52 = fast13Shells 52 := by
  apply shell_from_blocks 0 19806 52 fast13Blocks52 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast13Shell52Block0
  · exact fast13Shell52Block1
  · exact fast13Shell52Block2
  · exact fast13Shell52Block3
  · exact fast13Shell52Block4
  · exact fast13Shell52Block5
  · exact fast13Shell52Block6
  · exact fast13Shell52Block7
  · exact fast13Shell52Block8
  · exact fast13Shell52Block9
  · exact fast13Shell52Block10
  · exact fast13Shell52Block11

private def fast13Blocks53 : Fin 12 → Ball := ![⟨0,0,13196⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell53Block0 : fourCells 0 19806 53 0 = fast13Blocks53 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell53Block1 : fourCells 0 19806 53 1 = fast13Blocks53 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell53Block2 : fourCells 0 19806 53 2 = fast13Blocks53 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell53Block3 : fourCells 0 19806 53 3 = fast13Blocks53 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell53Block4 : fourCells 0 19806 53 4 = fast13Blocks53 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell53Block5 : fourCells 0 19806 53 5 = fast13Blocks53 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell53Block6 : fourCells 0 19806 53 6 = fast13Blocks53 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell53Block7 : fourCells 0 19806 53 7 = fast13Blocks53 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell53Block8 : fourCells 0 19806 53 8 = fast13Blocks53 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell53Block9 : fourCells 0 19806 53 9 = fast13Blocks53 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell53Block10 : fourCells 0 19806 53 10 = fast13Blocks53 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell53Block11 : fourCells 0 19806 53 11 = fast13Blocks53 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell53 : weightedShellBall 0 19806 53 = fast13Shells 53 := by
  apply shell_from_blocks 0 19806 53 fast13Blocks53 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast13Shell53Block0
  · exact fast13Shell53Block1
  · exact fast13Shell53Block2
  · exact fast13Shell53Block3
  · exact fast13Shell53Block4
  · exact fast13Shell53Block5
  · exact fast13Shell53Block6
  · exact fast13Shell53Block7
  · exact fast13Shell53Block8
  · exact fast13Shell53Block9
  · exact fast13Shell53Block10
  · exact fast13Shell53Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell54 : weightedShellBall 0 19806 54 = fast13Shells 54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell55 : weightedShellBall 0 19806 55 = fast13Shells 55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell56 : weightedShellBall 0 19806 56 = fast13Shells 56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell57 : weightedShellBall 0 19806 57 = fast13Shells 57 := by decide +kernel

private def fast13Blocks58 : Fin 12 → Ball := ![⟨0,0,18524⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell58Block0 : fourCells 0 19806 58 0 = fast13Blocks58 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell58Block1 : fourCells 0 19806 58 1 = fast13Blocks58 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell58Block2 : fourCells 0 19806 58 2 = fast13Blocks58 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell58Block3 : fourCells 0 19806 58 3 = fast13Blocks58 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell58Block4 : fourCells 0 19806 58 4 = fast13Blocks58 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell58Block5 : fourCells 0 19806 58 5 = fast13Blocks58 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell58Block6 : fourCells 0 19806 58 6 = fast13Blocks58 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell58Block7 : fourCells 0 19806 58 7 = fast13Blocks58 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell58Block8 : fourCells 0 19806 58 8 = fast13Blocks58 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell58Block9 : fourCells 0 19806 58 9 = fast13Blocks58 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell58Block10 : fourCells 0 19806 58 10 = fast13Blocks58 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell58Block11 : fourCells 0 19806 58 11 = fast13Blocks58 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell58 : weightedShellBall 0 19806 58 = fast13Shells 58 := by
  apply shell_from_blocks 0 19806 58 fast13Blocks58 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast13Shell58Block0
  · exact fast13Shell58Block1
  · exact fast13Shell58Block2
  · exact fast13Shell58Block3
  · exact fast13Shell58Block4
  · exact fast13Shell58Block5
  · exact fast13Shell58Block6
  · exact fast13Shell58Block7
  · exact fast13Shell58Block8
  · exact fast13Shell58Block9
  · exact fast13Shell58Block10
  · exact fast13Shell58Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell59 : weightedShellBall 0 19806 59 = fast13Shells 59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shell60 : weightedShellBall 0 19806 60 = fast13Shells 60 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast13Shells_correct : ∀ n : Fin 61, weightedShellBall 0 19806 n.val = fast13Shells n := by
  intro n
  fin_cases n
  · exact fast13Shell0
  · exact fast13Shell1
  · exact fast13Shell2
  · exact fast13Shell3
  · exact fast13Shell4
  · exact fast13Shell5
  · exact fast13Shell6
  · exact fast13Shell7
  · exact fast13Shell8
  · exact fast13Shell9
  · exact fast13Shell10
  · exact fast13Shell11
  · exact fast13Shell12
  · exact fast13Shell13
  · exact fast13Shell14
  · exact fast13Shell15
  · exact fast13Shell16
  · exact fast13Shell17
  · exact fast13Shell18
  · exact fast13Shell19
  · exact fast13Shell20
  · exact fast13Shell21
  · exact fast13Shell22
  · exact fast13Shell23
  · exact fast13Shell24
  · exact fast13Shell25
  · exact fast13Shell26
  · exact fast13Shell27
  · exact fast13Shell28
  · exact fast13Shell29
  · exact fast13Shell30
  · exact fast13Shell31
  · exact fast13Shell32
  · exact fast13Shell33
  · exact fast13Shell34
  · exact fast13Shell35
  · exact fast13Shell36
  · exact fast13Shell37
  · exact fast13Shell38
  · exact fast13Shell39
  · exact fast13Shell40
  · exact fast13Shell41
  · exact fast13Shell42
  · exact fast13Shell43
  · exact fast13Shell44
  · exact fast13Shell45
  · exact fast13Shell46
  · exact fast13Shell47
  · exact fast13Shell48
  · exact fast13Shell49
  · exact fast13Shell50
  · exact fast13Shell51
  · exact fast13Shell52
  · exact fast13Shell53
  · exact fast13Shell54
  · exact fast13Shell55
  · exact fast13Shell56
  · exact fast13Shell57
  · exact fast13Shell58
  · exact fast13Shell59
  · exact fast13Shell60

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private def endpointCert13 : endpointGuard 0 6 true := by
  have h := endpointSum_eq_table 0 19806 fast13Shells fast13Shells_correct
  unfold endpointGuard
  rw [show endpointMilli 0 6 true = 19806 by decide, h]
  decide +kernel

end A263979EndpointRuntime
namespace A263979EndpointRuntime

def fast14Shells : Fin 61 → Ball := ![⟨0,0,0⟩,⟨406960025694896117011337171061505605045843077516050510696128796,13614064688769319940735391873700712438275390552905501247703242064,19276292⟩,⟨-413721705167858222275709118872269924550244547936404688162358368,-2297169687341102041108425703513153940464217321743572934780653952,12198672⟩,⟨0,0,0⟩,⟨7070904316267851222696626874219801267853967059547033826152448,14427027754449075575166692260686470171366097529946893357968832,9920832⟩,⟨-309107307206394043579395187803196664588299448572304182981112,-478215681601663748068930596637981478401364895557689208112336,21103936⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-124383193164254077596715600017957747015634904198883017472,-112253983360406474703439928113868036567853154407658110720,6685952⟩,⟨6654224883961197124460617452395651641469076129431474904,5283678515831561595625265306277347488949149421345390448,14755608⟩,⟨192431879249586035933204824613841884601371543126464640,136499652489713041790024986021700999996047445500549120,14542976⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-58197912792671235889784607872318074863608961687720,-31343840355585089637462491269357227950697941715152,240434264⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨4412468354620504550985445930692031943728000000,1918466439085603496326453042663092694234983424,6073344⟩,⟨229487641843933436392273795063104947532286024,93773949320873094881963079031361628524156808,10635016⟩,⟨-9556654500182824725810343246673782959410832,-3683698036698483231972631870936492730803104,12953520⟩,⟨0,0,0⟩,⟨-11352354774188861225693615169213101869568,-3930837667354430034271463117803324457856,12673920⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-2712373389070186876525845709931004,-749124486865899683474825344434408,88277904⟩,⟨251253695738896162826140667577376,66697066664920909529663146141920,193225536⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1583117438896895808119050840,376399396132404802608280448,27635312⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-1457437615868710232702976,-313794286840636982624256,5206016⟩,⟨0,0,0⟩,⟨-3235419747590923069184,-655358126005797663904,9026304⟩,⟨0,0,0⟩,⟨5761630607874353280,1101835352052088704,11150784⟩,⟨404741318162930616,75297537491879584,19103432⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨12569312225792,2162097448448,11085312⟩,⟨-1798717178552,-301820900976,48814584⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-1828008,-371952,28390824⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,105413504⟩,⟨0,0,84887088⟩,⟨0,0,0⟩,⟨0,0,193065600⟩,⟨0,0,151928184⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,26512896⟩,⟨0,0,0⟩,⟨0,0,0⟩]

end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell0 : weightedShellBall 0 21523 0 = fast14Shells 0 := by decide +kernel

private def fast14Blocks1 : Fin 12 → Ball := ![⟨1501714531987587169707138411022391526543293261696702241249736886,4757635385073557657397316007721236211456659998796103270787807751,1715⟩,⟨-720393161096708409467381964213467369866482869877593238995993030,-885943554832149586427232955348832527110125192423681749403481074,754⟩,⟨-772142276612854388406755866426221492215592017494092270494962184,-445631533348870055084043944819932883819498083933915413972575011,578⟩,⟨85375613048597007644755490938657031762751733147397688211874122,-18951676885062950256078160314881896824529503407961992976319169,177⟩,⟨7192073634745874611390760362886239643895088845676699962875800,-3627829070616283324684210583014782344993495766194340139691414,395⟩,⟨-6782006822171919880838464905679803556293894585230331810443,35263017240808205793062254609096188262076106132433219844873,427⟩,⟨7469881951252331790939904205806090876221307926491052732,118238716698441386354987974282408945210890151341595109802,1839⟩,⟨-702999726473736636385009563884111416719125846221618,-486301920243450577407943199481168475588902112289614,2410⟩,⟨-4442289754858487321160823579272724710581398302,-1848364734847815995029268382011565561445749384,24222⟩,⟨101004270114020429567902916127874792,-46755452155945348821026342525092108,28480⟩,⟨1748251855739731881003444,-1178472726077431101754136,2115728⟩,⟨0,0,2642348⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell1Block0 : fourCells 0 21523 1 0 = fast14Blocks1 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell1Block1 : fourCells 0 21523 1 1 = fast14Blocks1 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell1Block2 : fourCells 0 21523 1 2 = fast14Blocks1 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell1Block3 : fourCells 0 21523 1 3 = fast14Blocks1 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell1Block4 : fourCells 0 21523 1 4 = fast14Blocks1 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell1Block5 : fourCells 0 21523 1 5 = fast14Blocks1 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell1Block6 : fourCells 0 21523 1 6 = fast14Blocks1 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell1Block7 : fourCells 0 21523 1 7 = fast14Blocks1 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell1Block8 : fourCells 0 21523 1 8 = fast14Blocks1 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell1Block9 : fourCells 0 21523 1 9 = fast14Blocks1 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell1Block10 : fourCells 0 21523 1 10 = fast14Blocks1 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell1Block11 : fourCells 0 21523 1 11 = fast14Blocks1 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell1 : weightedShellBall 0 21523 1 = fast14Shells 1 := by
  apply shell_from_blocks 0 21523 1 fast14Blocks1 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast14Shell1Block0
  · exact fast14Shell1Block1
  · exact fast14Shell1Block2
  · exact fast14Shell1Block3
  · exact fast14Shell1Block4
  · exact fast14Shell1Block5
  · exact fast14Shell1Block6
  · exact fast14Shell1Block7
  · exact fast14Shell1Block8
  · exact fast14Shell1Block9
  · exact fast14Shell1Block10
  · exact fast14Shell1Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast14Blocks2 : Fin 12 → Ball := ![⟨40210979791416392194842178223015911135011485820699860423146095,152382088245982476440917321639999880874252814266637933130504882,114⟩,⟨-13007943118821830161660321768397888486197776258423448259671972,-8354547164455306568246523422434432556292678564606619870306289,75⟩,⟨-1350713686803602121655339649297921290971764365537327343827799,-450880669295546624308499680465015413296487168230873566568033,154⟩,⟨5269678978342069620003346288854465011002249099112647915192,-3539294917196401464442333545311163646808713889513239263150,163⟩,⟨13908195338031993758710978528123692985936729191356585846,-15658644318826513352428741477275153895417006771103003192,476⟩,⟨26498557966012209632400275886325171033554215435192,148768761283001336789059890918275666026414800260787,534⟩,⟨321125528875739964828275036151560843924749935,787609101364823576205201566515940953727820684,4911⟩,⟨-18442978765951454673995920463517185,-6854159282896534026036255647351051,6358⟩,⟨-365555785140573490667906,-72669949861959808303766,357832⟩,⟨0,0,391800⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell2Block0 : fourCells 0 21523 2 0 = fast14Blocks2 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell2Block1 : fourCells 0 21523 2 1 = fast14Blocks2 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell2Block2 : fourCells 0 21523 2 2 = fast14Blocks2 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell2Block3 : fourCells 0 21523 2 3 = fast14Blocks2 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell2Block4 : fourCells 0 21523 2 4 = fast14Blocks2 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell2Block5 : fourCells 0 21523 2 5 = fast14Blocks2 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell2Block6 : fourCells 0 21523 2 6 = fast14Blocks2 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell2Block7 : fourCells 0 21523 2 7 = fast14Blocks2 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell2Block8 : fourCells 0 21523 2 8 = fast14Blocks2 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell2Block9 : fourCells 0 21523 2 9 = fast14Blocks2 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell2Block10 : fourCells 0 21523 2 10 = fast14Blocks2 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell2Block11 : fourCells 0 21523 2 11 = fast14Blocks2 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell2 : weightedShellBall 0 21523 2 = fast14Shells 2 := by
  apply shell_from_blocks 0 21523 2 fast14Blocks2 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast14Shell2Block0
  · exact fast14Shell2Block1
  · exact fast14Shell2Block2
  · exact fast14Shell2Block3
  · exact fast14Shell2Block4
  · exact fast14Shell2Block5
  · exact fast14Shell2Block6
  · exact fast14Shell2Block7
  · exact fast14Shell2Block8
  · exact fast14Shell2Block9
  · exact fast14Shell2Block10
  · exact fast14Shell2Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell3 : weightedShellBall 0 21523 3 = fast14Shells 3 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast14Blocks4 : Fin 12 → Ball := ![⟨111586833550701849136958784515435497843375357797432935347039,225642759423155583337744494161658200063407003743997376236289,72⟩,⟨-1100256932277906932115524185461393314562286993969676856439,-220654913046771063071199938106356148302659560251593156677,72⟩,⟨-3696692109202057905772281176742431878775433294131115329,204175005877037067469960993858190796888940025202855748,173⟩,⟨15370376349115779376821519903700970382270079548586,-21847745089829994143493837388131999180859211477873,190⟩,⟨58858581526047991219185713949622863614005232,-138359931206635677293739340713974223760327879,1018⟩,⟨1436074293587475407432458287369705,3167851525394244048965756400807513,1149⟩,⟨36393612497661295234838,54922704970975793781142,68365⟩,⟨0,0,83974⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell4Block0 : fourCells 0 21523 4 0 = fast14Blocks4 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell4Block1 : fourCells 0 21523 4 1 = fast14Blocks4 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell4Block2 : fourCells 0 21523 4 2 = fast14Blocks4 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell4Block3 : fourCells 0 21523 4 3 = fast14Blocks4 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell4Block4 : fourCells 0 21523 4 4 = fast14Blocks4 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell4Block5 : fourCells 0 21523 4 5 = fast14Blocks4 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell4Block6 : fourCells 0 21523 4 6 = fast14Blocks4 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell4Block7 : fourCells 0 21523 4 7 = fast14Blocks4 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell4Block8 : fourCells 0 21523 4 8 = fast14Blocks4 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell4Block9 : fourCells 0 21523 4 9 = fast14Blocks4 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell4Block10 : fourCells 0 21523 4 10 = fast14Blocks4 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell4Block11 : fourCells 0 21523 4 11 = fast14Blocks4 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell4 : weightedShellBall 0 21523 4 = fast14Shells 4 := by
  apply shell_from_blocks 0 21523 4 fast14Blocks4 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast14Shell4Block0
  · exact fast14Shell4Block1
  · exact fast14Shell4Block2
  · exact fast14Shell4Block3
  · exact fast14Shell4Block4
  · exact fast14Shell4Block5
  · exact fast14Shell4Block6
  · exact fast14Shell4Block7
  · exact fast14Shell4Block8
  · exact fast14Shell4Block9
  · exact fast14Shell4Block10
  · exact fast14Shell4Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast14Blocks5 : Fin 12 → Ball := ![⟨5528765330727145716252943671282026676470001494660086197421,8540211780177485959729206540171200913870081256474450023656,73⟩,⟨-8986117978023921650467320441015754378356752846928834915,-647059322903780371813210212215971435743308926268201778,75⟩,⟨-5869778687764422202894905869073018271349971662515468,1022033827505323364822764427270375231973807251381291,190⟩,⟨888176457467664601301115207236862861135130250,-1557040186171860369491463762750425804473842592,211⟩,⟨137172947377774739854468444397916476776,-406539923818553434854139547160439962694,1737⟩,⟨8449227411453598406363204,16228688836043189402599729,1946⟩,⟨377907593109,521671004394,290813⟩,⟨0,0,81811⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell5Block0 : fourCells 0 21523 5 0 = fast14Blocks5 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell5Block1 : fourCells 0 21523 5 1 = fast14Blocks5 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell5Block2 : fourCells 0 21523 5 2 = fast14Blocks5 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell5Block3 : fourCells 0 21523 5 3 = fast14Blocks5 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell5Block4 : fourCells 0 21523 5 4 = fast14Blocks5 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell5Block5 : fourCells 0 21523 5 5 = fast14Blocks5 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell5Block6 : fourCells 0 21523 5 6 = fast14Blocks5 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell5Block7 : fourCells 0 21523 5 7 = fast14Blocks5 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell5Block8 : fourCells 0 21523 5 8 = fast14Blocks5 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell5Block9 : fourCells 0 21523 5 9 = fast14Blocks5 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell5Block10 : fourCells 0 21523 5 10 = fast14Blocks5 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell5Block11 : fourCells 0 21523 5 11 = fast14Blocks5 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell5 : weightedShellBall 0 21523 5 = fast14Shells 5 := by
  apply shell_from_blocks 0 21523 5 fast14Blocks5 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast14Shell5Block0
  · exact fast14Shell5Block1
  · exact fast14Shell5Block2
  · exact fast14Shell5Block3
  · exact fast14Shell5Block4
  · exact fast14Shell5Block5
  · exact fast14Shell5Block6
  · exact fast14Shell5Block7
  · exact fast14Shell5Block8
  · exact fast14Shell5Block9
  · exact fast14Shell5Block10
  · exact fast14Shell5Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell6 : weightedShellBall 0 21523 6 = fast14Shells 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell7 : weightedShellBall 0 21523 7 = fast14Shells 7 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast14Blocks8 : Fin 12 → Ball := ![⟨485876503756234972979547905047663904985013477489928893,438491331242185304244528251614189410653294689879521365,78⟩,⟨-4655433676024864744232398165456369719378116976931,791249562478631088039360793742332669130856592578,79⟩,⟨-24691457502852108517939165758447637760147827,9840008935270557571107634728565632937129763,291⟩,⟨218748438585805122082427476471123,-574629351282364589119288534350467,330⟩,⟨2361300894955437611529,-11405282233780733978744,12177⟩,⟨0,0,13162⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell8Block0 : fourCells 0 21523 8 0 = fast14Blocks8 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell8Block1 : fourCells 0 21523 8 1 = fast14Blocks8 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell8Block2 : fourCells 0 21523 8 2 = fast14Blocks8 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell8Block3 : fourCells 0 21523 8 3 = fast14Blocks8 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell8Block4 : fourCells 0 21523 8 4 = fast14Blocks8 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell8Block5 : fourCells 0 21523 8 5 = fast14Blocks8 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell8Block6 : fourCells 0 21523 8 6 = fast14Blocks8 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell8Block7 : fourCells 0 21523 8 7 = fast14Blocks8 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell8Block8 : fourCells 0 21523 8 8 = fast14Blocks8 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell8Block9 : fourCells 0 21523 8 9 = fast14Blocks8 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell8Block10 : fourCells 0 21523 8 10 = fast14Blocks8 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell8Block11 : fourCells 0 21523 8 11 = fast14Blocks8 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell8 : weightedShellBall 0 21523 8 = fast14Shells 8 := by
  apply shell_from_blocks 0 21523 8 fast14Blocks8 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast14Shell8Block0
  · exact fast14Shell8Block1
  · exact fast14Shell8Block2
  · exact fast14Shell8Block3
  · exact fast14Shell8Block4
  · exact fast14Shell8Block5
  · exact fast14Shell8Block6
  · exact fast14Shell8Block7
  · exact fast14Shell8Block8
  · exact fast14Shell8Block9
  · exact fast14Shell8Block10
  · exact fast14Shell8Block11

private def fast14Blocks9 : Fin 12 → Ball := ![⟨20537768751369520427463232150480370362266200051974815,16307641322786198807784237215044002668540456749043941,80⟩,⟨-37627991699050341131421620917685027634510275735,8417416382289519767163637670667142957860246682,81⟩,⟨-40793215206629291918444708682653984414230,18288024996239094380648076617934802317453,357⟩,⟨14527243102029458592883929339,-41910477915546593031207990543,406⟩,⟨6519681143450857,-35618350853786081,24769⟩,⟨0,0,19849⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell9Block0 : fourCells 0 21523 9 0 = fast14Blocks9 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell9Block1 : fourCells 0 21523 9 1 = fast14Blocks9 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell9Block2 : fourCells 0 21523 9 2 = fast14Blocks9 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell9Block3 : fourCells 0 21523 9 3 = fast14Blocks9 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell9Block4 : fourCells 0 21523 9 4 = fast14Blocks9 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell9Block5 : fourCells 0 21523 9 5 = fast14Blocks9 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell9Block6 : fourCells 0 21523 9 6 = fast14Blocks9 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell9Block7 : fourCells 0 21523 9 7 = fast14Blocks9 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell9Block8 : fourCells 0 21523 9 8 = fast14Blocks9 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell9Block9 : fourCells 0 21523 9 9 = fast14Blocks9 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell9Block10 : fourCells 0 21523 9 10 = fast14Blocks9 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell9Block11 : fourCells 0 21523 9 11 = fast14Blocks9 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell9 : weightedShellBall 0 21523 9 = fast14Shells 9 := by
  apply shell_from_blocks 0 21523 9 fast14Blocks9 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast14Shell9Block0
  · exact fast14Shell9Block1
  · exact fast14Shell9Block2
  · exact fast14Shell9Block3
  · exact fast14Shell9Block4
  · exact fast14Shell9Block5
  · exact fast14Shell9Block6
  · exact fast14Shell9Block7
  · exact fast14Shell9Block8
  · exact fast14Shell9Block9
  · exact fast14Shell9Block10
  · exact fast14Shell9Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast14Blocks10 : Fin 12 → Ball := ![⟨859071195487782199162292450091949483744381055021782,609373366217316767347198443134955941260497223287458,82⟩,⟨-305980633584746564960913239634912701675022736,82397440196202740014658816834046633135527336,82⟩,⟨-68096856777380280122617397360682340070,33401584101661455401418290726959721244,446⟩,⟨984635467678928704481122,-3080866157901104561526238,513⟩,⟨18415388762,-112375310920,51152⟩,⟨0,0,12649⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell10Block0 : fourCells 0 21523 10 0 = fast14Blocks10 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell10Block1 : fourCells 0 21523 10 1 = fast14Blocks10 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell10Block2 : fourCells 0 21523 10 2 = fast14Blocks10 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell10Block3 : fourCells 0 21523 10 3 = fast14Blocks10 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell10Block4 : fourCells 0 21523 10 4 = fast14Blocks10 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell10Block5 : fourCells 0 21523 10 5 = fast14Blocks10 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell10Block6 : fourCells 0 21523 10 6 = fast14Blocks10 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell10Block7 : fourCells 0 21523 10 7 = fast14Blocks10 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell10Block8 : fourCells 0 21523 10 8 = fast14Blocks10 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell10Block9 : fourCells 0 21523 10 9 = fast14Blocks10 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell10Block10 : fourCells 0 21523 10 10 = fast14Blocks10 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell10Block11 : fourCells 0 21523 10 11 = fast14Blocks10 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell10 : weightedShellBall 0 21523 10 = fast14Shells 10 := by
  apply shell_from_blocks 0 21523 10 fast14Blocks10 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast14Shell10Block0
  · exact fast14Shell10Block1
  · exact fast14Shell10Block2
  · exact fast14Shell10Block3
  · exact fast14Shell10Block4
  · exact fast14Shell10Block5
  · exact fast14Shell10Block6
  · exact fast14Shell10Block7
  · exact fast14Shell10Block8
  · exact fast14Shell10Block9
  · exact fast14Shell10Block10
  · exact fast14Shell10Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell11 : weightedShellBall 0 21523 11 = fast14Shells 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell12 : weightedShellBall 0 21523 12 = fast14Shells 12 := by decide +kernel

private def fast14Blocks13 : Fin 12 → Ball := ![⟨61132261507312896034160436964875912857970693875,32924201990684699842880730229188246485551835337,91⟩,⟨-170473362203275621952398393467978312642,63501318488683088001305000391266074539,91⟩,⟨-333211907583571978902829034370,195182496128075271150540006847,1014⟩,⟨335955310372,-1272423103997,1171⟩,⟨0,0,250190⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell13Block0 : fourCells 0 21523 13 0 = fast14Blocks13 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell13Block1 : fourCells 0 21523 13 1 = fast14Blocks13 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell13Block2 : fourCells 0 21523 13 2 = fast14Blocks13 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell13Block3 : fourCells 0 21523 13 3 = fast14Blocks13 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell13Block4 : fourCells 0 21523 13 4 = fast14Blocks13 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell13Block5 : fourCells 0 21523 13 5 = fast14Blocks13 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell13Block6 : fourCells 0 21523 13 6 = fast14Blocks13 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell13Block7 : fourCells 0 21523 13 7 = fast14Blocks13 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell13Block8 : fourCells 0 21523 13 8 = fast14Blocks13 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell13Block9 : fourCells 0 21523 13 9 = fast14Blocks13 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell13Block10 : fourCells 0 21523 13 10 = fast14Blocks13 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell13Block11 : fourCells 0 21523 13 11 = fast14Blocks13 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell13 : weightedShellBall 0 21523 13 = fast14Shells 13 := by
  apply shell_from_blocks 0 21523 13 fast14Blocks13 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast14Shell13Block0
  · exact fast14Shell13Block1
  · exact fast14Shell13Block2
  · exact fast14Shell13Block3
  · exact fast14Shell13Block4
  · exact fast14Shell13Block5
  · exact fast14Shell13Block6
  · exact fast14Shell13Block7
  · exact fast14Shell13Block8
  · exact fast14Shell13Block9
  · exact fast14Shell13Block10
  · exact fast14Shell13Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell14 : weightedShellBall 0 21523 14 = fast14Shells 14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell15 : weightedShellBall 0 21523 15 = fast14Shells 15 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast14Blocks16 : Fin 12 → Ball := ![⟨4309051127658434009000443952151364406466547,1873502381875442454891839925481108368924540,106⟩,⟨-99347533426994126170651727317067,44092209488338196763519381145761,106⟩,⟨-1725284289275234102605,1123677231048709143550,2666⟩,⟨0,0,3053⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell16Block0 : fourCells 0 21523 16 0 = fast14Blocks16 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell16Block1 : fourCells 0 21523 16 1 = fast14Blocks16 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell16Block2 : fourCells 0 21523 16 2 = fast14Blocks16 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell16Block3 : fourCells 0 21523 16 3 = fast14Blocks16 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell16Block4 : fourCells 0 21523 16 4 = fast14Blocks16 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell16Block5 : fourCells 0 21523 16 5 = fast14Blocks16 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell16Block6 : fourCells 0 21523 16 6 = fast14Blocks16 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell16Block7 : fourCells 0 21523 16 7 = fast14Blocks16 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell16Block8 : fourCells 0 21523 16 8 = fast14Blocks16 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell16Block9 : fourCells 0 21523 16 9 = fast14Blocks16 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell16Block10 : fourCells 0 21523 16 10 = fast14Blocks16 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell16Block11 : fourCells 0 21523 16 11 = fast14Blocks16 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell16 : weightedShellBall 0 21523 16 = fast14Shells 16 := by
  apply shell_from_blocks 0 21523 16 fast14Blocks16 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast14Shell16Block0
  · exact fast14Shell16Block1
  · exact fast14Shell16Block2
  · exact fast14Shell16Block3
  · exact fast14Shell16Block4
  · exact fast14Shell16Block5
  · exact fast14Shell16Block6
  · exact fast14Shell16Block7
  · exact fast14Shell16Block8
  · exact fast14Shell16Block9
  · exact fast14Shell16Block10
  · exact fast14Shell16Block11

private def fast14Blocks17 : Fin 12 → Ball := ![⟨178173634972834552821723416321496898899029,72805861273582513634547566311192480702544,113⟩,⟨-836543200389817254905480499257,387280528465231506339804178488,113⟩,⟨-3012837472670315699,2015095015563352009,3750⟩,⟨0,0,4281⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell17Block0 : fourCells 0 21523 17 0 = fast14Blocks17 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell17Block1 : fourCells 0 21523 17 1 = fast14Blocks17 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell17Block2 : fourCells 0 21523 17 2 = fast14Blocks17 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell17Block3 : fourCells 0 21523 17 3 = fast14Blocks17 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell17Block4 : fourCells 0 21523 17 4 = fast14Blocks17 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell17Block5 : fourCells 0 21523 17 5 = fast14Blocks17 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell17Block6 : fourCells 0 21523 17 6 = fast14Blocks17 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell17Block7 : fourCells 0 21523 17 7 = fast14Blocks17 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell17Block8 : fourCells 0 21523 17 8 = fast14Blocks17 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell17Block9 : fourCells 0 21523 17 9 = fast14Blocks17 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell17Block10 : fourCells 0 21523 17 10 = fast14Blocks17 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell17Block11 : fourCells 0 21523 17 11 = fast14Blocks17 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell17 : weightedShellBall 0 21523 17 = fast14Shells 17 := by
  apply shell_from_blocks 0 21523 17 fast14Blocks17 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast14Shell17Block0
  · exact fast14Shell17Block1
  · exact fast14Shell17Block2
  · exact fast14Shell17Block3
  · exact fast14Shell17Block4
  · exact fast14Shell17Block5
  · exact fast14Shell17Block6
  · exact fast14Shell17Block7
  · exact fast14Shell17Block8
  · exact fast14Shell17Block9
  · exact fast14Shell17Block10
  · exact fast14Shell17Block11

private def fast14Blocks18 : Fin 12 → Ball := ![⟨7373961805703692225662863950160744354347,2842359596214570504102581919412808842373,121⟩,⟨-7068208833890114018013189581,3394952666420537384953448436,120⟩,⟨-5281610491226949,3616455704322465,5327⟩,⟨0,0,4427⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell18Block0 : fourCells 0 21523 18 0 = fast14Blocks18 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell18Block1 : fourCells 0 21523 18 1 = fast14Blocks18 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell18Block2 : fourCells 0 21523 18 2 = fast14Blocks18 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell18Block3 : fourCells 0 21523 18 3 = fast14Blocks18 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell18Block4 : fourCells 0 21523 18 4 = fast14Blocks18 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell18Block5 : fourCells 0 21523 18 5 = fast14Blocks18 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell18Block6 : fourCells 0 21523 18 6 = fast14Blocks18 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell18Block7 : fourCells 0 21523 18 7 = fast14Blocks18 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell18Block8 : fourCells 0 21523 18 8 = fast14Blocks18 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell18Block9 : fourCells 0 21523 18 9 = fast14Blocks18 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell18Block10 : fourCells 0 21523 18 10 = fast14Blocks18 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell18Block11 : fourCells 0 21523 18 11 = fast14Blocks18 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell18 : weightedShellBall 0 21523 18 = fast14Shells 18 := by
  apply shell_from_blocks 0 21523 18 fast14Blocks18 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast14Shell18Block0
  · exact fast14Shell18Block1
  · exact fast14Shell18Block2
  · exact fast14Shell18Block3
  · exact fast14Shell18Block4
  · exact fast14Shell18Block5
  · exact fast14Shell18Block6
  · exact fast14Shell18Block7
  · exact fast14Shell18Block8
  · exact fast14Shell18Block9
  · exact fast14Shell18Block10
  · exact fast14Shell18Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell19 : weightedShellBall 0 21523 19 = fast14Shells 19 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast14Blocks20 : Fin 12 → Ball := ![⟨12670038810479148981736540182058757655,4387095610886380648039029508468450354,142⟩,⟨-509220917773235738220789,260015210371280971147184,140⟩,⟨-16395199958,11680184223,10900⟩,⟨0,0,2963⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell20Block0 : fourCells 0 21523 20 0 = fast14Blocks20 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell20Block1 : fourCells 0 21523 20 1 = fast14Blocks20 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell20Block2 : fourCells 0 21523 20 2 = fast14Blocks20 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell20Block3 : fourCells 0 21523 20 3 = fast14Blocks20 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell20Block4 : fourCells 0 21523 20 4 = fast14Blocks20 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell20Block5 : fourCells 0 21523 20 5 = fast14Blocks20 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell20Block6 : fourCells 0 21523 20 6 = fast14Blocks20 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell20Block7 : fourCells 0 21523 20 7 = fast14Blocks20 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell20Block8 : fourCells 0 21523 20 8 = fast14Blocks20 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell20Block9 : fourCells 0 21523 20 9 = fast14Blocks20 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell20Block10 : fourCells 0 21523 20 10 = fast14Blocks20 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell20Block11 : fourCells 0 21523 20 11 = fast14Blocks20 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell20 : weightedShellBall 0 21523 20 = fast14Shells 20 := by
  apply shell_from_blocks 0 21523 20 fast14Blocks20 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast14Shell20Block0
  · exact fast14Shell20Block1
  · exact fast14Shell20Block2
  · exact fast14Shell20Block3
  · exact fast14Shell20Block4
  · exact fast14Shell20Block5
  · exact fast14Shell20Block6
  · exact fast14Shell20Block7
  · exact fast14Shell20Block8
  · exact fast14Shell20Block9
  · exact fast14Shell20Block10
  · exact fast14Shell20Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell21 : weightedShellBall 0 21523 21 = fast14Shells 21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell22 : weightedShellBall 0 21523 22 = fast14Shells 22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell23 : weightedShellBall 0 21523 23 = fast14Shells 23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell24 : weightedShellBall 0 21523 24 = fast14Shells 24 := by decide +kernel

private def fast14Blocks25 : Fin 12 → Ball := ![⟨1580637173117824543523882934779,436552731273834301089836208226,243⟩,⟨-23403926227360,13289432640512,235⟩,⟨0,0,50966⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell25Block0 : fourCells 0 21523 25 0 = fast14Blocks25 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell25Block1 : fourCells 0 21523 25 1 = fast14Blocks25 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell25Block2 : fourCells 0 21523 25 2 = fast14Blocks25 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell25Block3 : fourCells 0 21523 25 3 = fast14Blocks25 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell25Block4 : fourCells 0 21523 25 4 = fast14Blocks25 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell25Block5 : fourCells 0 21523 25 5 = fast14Blocks25 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell25Block6 : fourCells 0 21523 25 6 = fast14Blocks25 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell25Block7 : fourCells 0 21523 25 7 = fast14Blocks25 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell25Block8 : fourCells 0 21523 25 8 = fast14Blocks25 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell25Block9 : fourCells 0 21523 25 9 = fast14Blocks25 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell25Block10 : fourCells 0 21523 25 10 = fast14Blocks25 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell25Block11 : fourCells 0 21523 25 11 = fast14Blocks25 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell25 : weightedShellBall 0 21523 25 = fast14Shells 25 := by
  apply shell_from_blocks 0 21523 25 fast14Blocks25 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast14Shell25Block0
  · exact fast14Shell25Block1
  · exact fast14Shell25Block2
  · exact fast14Shell25Block3
  · exact fast14Shell25Block4
  · exact fast14Shell25Block5
  · exact fast14Shell25Block6
  · exact fast14Shell25Block7
  · exact fast14Shell25Block8
  · exact fast14Shell25Block9
  · exact fast14Shell25Block10
  · exact fast14Shell25Block11

private def fast14Blocks26 : Fin 12 → Ball := ![⟨65980487326390799262995602326,17514985993939314361065760696,274⟩,⟨-201509082479,116261746169,266⟩,⟨0,0,50202⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell26Block0 : fourCells 0 21523 26 0 = fast14Blocks26 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell26Block1 : fourCells 0 21523 26 1 = fast14Blocks26 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell26Block2 : fourCells 0 21523 26 2 = fast14Blocks26 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell26Block3 : fourCells 0 21523 26 3 = fast14Blocks26 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell26Block4 : fourCells 0 21523 26 4 = fast14Blocks26 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell26Block5 : fourCells 0 21523 26 5 = fast14Blocks26 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell26Block6 : fourCells 0 21523 26 6 = fast14Blocks26 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell26Block7 : fourCells 0 21523 26 7 = fast14Blocks26 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell26Block8 : fourCells 0 21523 26 8 = fast14Blocks26 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell26Block9 : fourCells 0 21523 26 9 = fast14Blocks26 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell26Block10 : fourCells 0 21523 26 10 = fast14Blocks26 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell26Block11 : fourCells 0 21523 26 11 = fast14Blocks26 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell26 : weightedShellBall 0 21523 26 = fast14Shells 26 := by
  apply shell_from_blocks 0 21523 26 fast14Blocks26 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast14Shell26Block0
  · exact fast14Shell26Block1
  · exact fast14Shell26Block2
  · exact fast14Shell26Block3
  · exact fast14Shell26Block4
  · exact fast14Shell26Block5
  · exact fast14Shell26Block6
  · exact fast14Shell26Block7
  · exact fast14Shell26Block8
  · exact fast14Shell26Block9
  · exact fast14Shell26Block10
  · exact fast14Shell26Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell27 : weightedShellBall 0 21523 27 = fast14Shells 27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell28 : weightedShellBall 0 21523 28 = fast14Shells 28 := by decide +kernel

private def fast14Blocks29 : Fin 12 → Ball := ![⟨4826577557612487220004975,1147559134550014642020398,416⟩,⟨-129820,78018,395⟩,⟨0,0,83443⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell29Block0 : fourCells 0 21523 29 0 = fast14Blocks29 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell29Block1 : fourCells 0 21523 29 1 = fast14Blocks29 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell29Block2 : fourCells 0 21523 29 2 = fast14Blocks29 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell29Block3 : fourCells 0 21523 29 3 = fast14Blocks29 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell29Block4 : fourCells 0 21523 29 4 = fast14Blocks29 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell29Block5 : fourCells 0 21523 29 5 = fast14Blocks29 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell29Block6 : fourCells 0 21523 29 6 = fast14Blocks29 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell29Block7 : fourCells 0 21523 29 7 = fast14Blocks29 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell29Block8 : fourCells 0 21523 29 8 = fast14Blocks29 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell29Block9 : fourCells 0 21523 29 9 = fast14Blocks29 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell29Block10 : fourCells 0 21523 29 10 = fast14Blocks29 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell29Block11 : fourCells 0 21523 29 11 = fast14Blocks29 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell29 : weightedShellBall 0 21523 29 = fast14Shells 29 := by
  apply shell_from_blocks 0 21523 29 fast14Blocks29 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast14Shell29Block0
  · exact fast14Shell29Block1
  · exact fast14Shell29Block2
  · exact fast14Shell29Block3
  · exact fast14Shell29Block4
  · exact fast14Shell29Block5
  · exact fast14Shell29Block6
  · exact fast14Shell29Block7
  · exact fast14Shell29Block8
  · exact fast14Shell29Block9
  · exact fast14Shell29Block10
  · exact fast14Shell29Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell30 : weightedShellBall 0 21523 30 = fast14Shells 30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell31 : weightedShellBall 0 21523 31 = fast14Shells 31 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast14Blocks32 : Fin 12 → Ball := ![⟨355819730436696834156,76609933310702388336,656⟩,⟨0,0,615⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell32Block0 : fourCells 0 21523 32 0 = fast14Blocks32 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell32Block1 : fourCells 0 21523 32 1 = fast14Blocks32 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell32Block2 : fourCells 0 21523 32 2 = fast14Blocks32 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell32Block3 : fourCells 0 21523 32 3 = fast14Blocks32 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell32Block4 : fourCells 0 21523 32 4 = fast14Blocks32 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell32Block5 : fourCells 0 21523 32 5 = fast14Blocks32 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell32Block6 : fourCells 0 21523 32 6 = fast14Blocks32 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell32Block7 : fourCells 0 21523 32 7 = fast14Blocks32 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell32Block8 : fourCells 0 21523 32 8 = fast14Blocks32 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell32Block9 : fourCells 0 21523 32 9 = fast14Blocks32 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell32Block10 : fourCells 0 21523 32 10 = fast14Blocks32 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell32Block11 : fourCells 0 21523 32 11 = fast14Blocks32 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell32 : weightedShellBall 0 21523 32 = fast14Shells 32 := by
  apply shell_from_blocks 0 21523 32 fast14Blocks32 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast14Shell32Block0
  · exact fast14Shell32Block1
  · exact fast14Shell32Block2
  · exact fast14Shell32Block3
  · exact fast14Shell32Block4
  · exact fast14Shell32Block5
  · exact fast14Shell32Block6
  · exact fast14Shell32Block7
  · exact fast14Shell32Block8
  · exact fast14Shell32Block9
  · exact fast14Shell32Block10
  · exact fast14Shell32Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell33 : weightedShellBall 0 21523 33 = fast14Shells 33 := by decide +kernel

private def fast14Blocks34 : Fin 12 → Ball := ![⟨627992963429915192,127204605202988677,907⟩,⟨0,0,845⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell34Block0 : fourCells 0 21523 34 0 = fast14Blocks34 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell34Block1 : fourCells 0 21523 34 1 = fast14Blocks34 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell34Block2 : fourCells 0 21523 34 2 = fast14Blocks34 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell34Block3 : fourCells 0 21523 34 3 = fast14Blocks34 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell34Block4 : fourCells 0 21523 34 4 = fast14Blocks34 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell34Block5 : fourCells 0 21523 34 5 = fast14Blocks34 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell34Block6 : fourCells 0 21523 34 6 = fast14Blocks34 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell34Block7 : fourCells 0 21523 34 7 = fast14Blocks34 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell34Block8 : fourCells 0 21523 34 8 = fast14Blocks34 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell34Block9 : fourCells 0 21523 34 9 = fast14Blocks34 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell34Block10 : fourCells 0 21523 34 10 = fast14Blocks34 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell34Block11 : fourCells 0 21523 34 11 = fast14Blocks34 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell34 : weightedShellBall 0 21523 34 = fast14Shells 34 := by
  apply shell_from_blocks 0 21523 34 fast14Blocks34 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast14Shell34Block0
  · exact fast14Shell34Block1
  · exact fast14Shell34Block2
  · exact fast14Shell34Block3
  · exact fast14Shell34Block4
  · exact fast14Shell34Block5
  · exact fast14Shell34Block6
  · exact fast14Shell34Block7
  · exact fast14Shell34Block8
  · exact fast14Shell34Block9
  · exact fast14Shell34Block10
  · exact fast14Shell34Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell35 : weightedShellBall 0 21523 35 = fast14Shells 35 := by decide +kernel

private def fast14Blocks36 : Fin 12 → Ball := ![⟨1111425657383170,212545399701406,1264⟩,⟨0,0,887⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell36Block0 : fourCells 0 21523 36 0 = fast14Blocks36 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell36Block1 : fourCells 0 21523 36 1 = fast14Blocks36 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell36Block2 : fourCells 0 21523 36 2 = fast14Blocks36 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell36Block3 : fourCells 0 21523 36 3 = fast14Blocks36 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell36Block4 : fourCells 0 21523 36 4 = fast14Blocks36 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell36Block5 : fourCells 0 21523 36 5 = fast14Blocks36 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell36Block6 : fourCells 0 21523 36 6 = fast14Blocks36 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell36Block7 : fourCells 0 21523 36 7 = fast14Blocks36 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell36Block8 : fourCells 0 21523 36 8 = fast14Blocks36 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell36Block9 : fourCells 0 21523 36 9 = fast14Blocks36 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell36Block10 : fourCells 0 21523 36 10 = fast14Blocks36 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell36Block11 : fourCells 0 21523 36 11 = fast14Blocks36 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell36 : weightedShellBall 0 21523 36 = fast14Shells 36 := by
  apply shell_from_blocks 0 21523 36 fast14Blocks36 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast14Shell36Block0
  · exact fast14Shell36Block1
  · exact fast14Shell36Block2
  · exact fast14Shell36Block3
  · exact fast14Shell36Block4
  · exact fast14Shell36Block5
  · exact fast14Shell36Block6
  · exact fast14Shell36Block7
  · exact fast14Shell36Block8
  · exact fast14Shell36Block9
  · exact fast14Shell36Block10
  · exact fast14Shell36Block11

private def fast14Blocks37 : Fin 12 → Ball := ![⟨46801725041967,8706930792308,1506⟩,⟨0,0,703⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell37Block0 : fourCells 0 21523 37 0 = fast14Blocks37 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell37Block1 : fourCells 0 21523 37 1 = fast14Blocks37 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell37Block2 : fourCells 0 21523 37 2 = fast14Blocks37 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell37Block3 : fourCells 0 21523 37 3 = fast14Blocks37 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell37Block4 : fourCells 0 21523 37 4 = fast14Blocks37 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell37Block5 : fourCells 0 21523 37 5 = fast14Blocks37 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell37Block6 : fourCells 0 21523 37 6 = fast14Blocks37 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell37Block7 : fourCells 0 21523 37 7 = fast14Blocks37 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell37Block8 : fourCells 0 21523 37 8 = fast14Blocks37 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell37Block9 : fourCells 0 21523 37 9 = fast14Blocks37 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell37Block10 : fourCells 0 21523 37 10 = fast14Blocks37 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell37Block11 : fourCells 0 21523 37 11 = fast14Blocks37 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell37 : weightedShellBall 0 21523 37 = fast14Shells 37 := by
  apply shell_from_blocks 0 21523 37 fast14Blocks37 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast14Shell37Block0
  · exact fast14Shell37Block1
  · exact fast14Shell37Block2
  · exact fast14Shell37Block3
  · exact fast14Shell37Block4
  · exact fast14Shell37Block5
  · exact fast14Shell37Block6
  · exact fast14Shell37Block7
  · exact fast14Shell37Block8
  · exact fast14Shell37Block9
  · exact fast14Shell37Block10
  · exact fast14Shell37Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell38 : weightedShellBall 0 21523 38 = fast14Shells 38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell39 : weightedShellBall 0 21523 39 = fast14Shells 39 := by decide +kernel

private def fast14Blocks40 : Fin 12 → Ball := ![⟨3507062563,603263797,2541⟩,⟨0,0,552⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell40Block0 : fourCells 0 21523 40 0 = fast14Blocks40 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell40Block1 : fourCells 0 21523 40 1 = fast14Blocks40 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell40Block2 : fourCells 0 21523 40 2 = fast14Blocks40 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell40Block3 : fourCells 0 21523 40 3 = fast14Blocks40 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell40Block4 : fourCells 0 21523 40 4 = fast14Blocks40 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell40Block5 : fourCells 0 21523 40 5 = fast14Blocks40 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell40Block6 : fourCells 0 21523 40 6 = fast14Blocks40 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell40Block7 : fourCells 0 21523 40 7 = fast14Blocks40 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell40Block8 : fourCells 0 21523 40 8 = fast14Blocks40 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell40Block9 : fourCells 0 21523 40 9 = fast14Blocks40 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell40Block10 : fourCells 0 21523 40 10 = fast14Blocks40 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell40Block11 : fourCells 0 21523 40 11 = fast14Blocks40 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell40 : weightedShellBall 0 21523 40 = fast14Shells 40 := by
  apply shell_from_blocks 0 21523 40 fast14Blocks40 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast14Shell40Block0
  · exact fast14Shell40Block1
  · exact fast14Shell40Block2
  · exact fast14Shell40Block3
  · exact fast14Shell40Block4
  · exact fast14Shell40Block5
  · exact fast14Shell40Block6
  · exact fast14Shell40Block7
  · exact fast14Shell40Block8
  · exact fast14Shell40Block9
  · exact fast14Shell40Block10
  · exact fast14Shell40Block11

private def fast14Blocks41 : Fin 12 → Ball := ![⟨148018201,24837138,3033⟩,⟨0,0,984⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell41Block0 : fourCells 0 21523 41 0 = fast14Blocks41 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell41Block1 : fourCells 0 21523 41 1 = fast14Blocks41 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell41Block2 : fourCells 0 21523 41 2 = fast14Blocks41 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell41Block3 : fourCells 0 21523 41 3 = fast14Blocks41 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell41Block4 : fourCells 0 21523 41 4 = fast14Blocks41 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell41Block5 : fourCells 0 21523 41 5 = fast14Blocks41 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell41Block6 : fourCells 0 21523 41 6 = fast14Blocks41 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell41Block7 : fourCells 0 21523 41 7 = fast14Blocks41 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell41Block8 : fourCells 0 21523 41 8 = fast14Blocks41 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell41Block9 : fourCells 0 21523 41 9 = fast14Blocks41 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell41Block10 : fourCells 0 21523 41 10 = fast14Blocks41 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell41Block11 : fourCells 0 21523 41 11 = fast14Blocks41 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell41 : weightedShellBall 0 21523 41 = fast14Shells 41 := by
  apply shell_from_blocks 0 21523 41 fast14Blocks41 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast14Shell41Block0
  · exact fast14Shell41Block1
  · exact fast14Shell41Block2
  · exact fast14Shell41Block3
  · exact fast14Shell41Block4
  · exact fast14Shell41Block5
  · exact fast14Shell41Block6
  · exact fast14Shell41Block7
  · exact fast14Shell41Block8
  · exact fast14Shell41Block9
  · exact fast14Shell41Block10
  · exact fast14Shell41Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell42 : weightedShellBall 0 21523 42 = fast14Shells 42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell43 : weightedShellBall 0 21523 43 = fast14Shells 43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell44 : weightedShellBall 0 21523 44 = fast14Shells 44 := by decide +kernel

private def fast14Blocks45 : Fin 12 → Ball := ![⟨403,82,6259⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell45Block0 : fourCells 0 21523 45 0 = fast14Blocks45 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell45Block1 : fourCells 0 21523 45 1 = fast14Blocks45 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell45Block2 : fourCells 0 21523 45 2 = fast14Blocks45 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell45Block3 : fourCells 0 21523 45 3 = fast14Blocks45 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell45Block4 : fourCells 0 21523 45 4 = fast14Blocks45 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell45Block5 : fourCells 0 21523 45 5 = fast14Blocks45 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell45Block6 : fourCells 0 21523 45 6 = fast14Blocks45 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell45Block7 : fourCells 0 21523 45 7 = fast14Blocks45 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell45Block8 : fourCells 0 21523 45 8 = fast14Blocks45 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell45Block9 : fourCells 0 21523 45 9 = fast14Blocks45 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell45Block10 : fourCells 0 21523 45 10 = fast14Blocks45 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell45Block11 : fourCells 0 21523 45 11 = fast14Blocks45 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell45 : weightedShellBall 0 21523 45 = fast14Shells 45 := by
  apply shell_from_blocks 0 21523 45 fast14Blocks45 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast14Shell45Block0
  · exact fast14Shell45Block1
  · exact fast14Shell45Block2
  · exact fast14Shell45Block3
  · exact fast14Shell45Block4
  · exact fast14Shell45Block5
  · exact fast14Shell45Block6
  · exact fast14Shell45Block7
  · exact fast14Shell45Block8
  · exact fast14Shell45Block9
  · exact fast14Shell45Block10
  · exact fast14Shell45Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell46 : weightedShellBall 0 21523 46 = fast14Shells 46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell47 : weightedShellBall 0 21523 47 = fast14Shells 47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell48 : weightedShellBall 0 21523 48 = fast14Shells 48 := by decide +kernel

private def fast14Blocks49 : Fin 12 → Ball := ![⟨0,0,10976⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell49Block0 : fourCells 0 21523 49 0 = fast14Blocks49 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell49Block1 : fourCells 0 21523 49 1 = fast14Blocks49 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell49Block2 : fourCells 0 21523 49 2 = fast14Blocks49 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell49Block3 : fourCells 0 21523 49 3 = fast14Blocks49 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell49Block4 : fourCells 0 21523 49 4 = fast14Blocks49 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell49Block5 : fourCells 0 21523 49 5 = fast14Blocks49 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell49Block6 : fourCells 0 21523 49 6 = fast14Blocks49 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell49Block7 : fourCells 0 21523 49 7 = fast14Blocks49 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell49Block8 : fourCells 0 21523 49 8 = fast14Blocks49 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell49Block9 : fourCells 0 21523 49 9 = fast14Blocks49 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell49Block10 : fourCells 0 21523 49 10 = fast14Blocks49 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell49Block11 : fourCells 0 21523 49 11 = fast14Blocks49 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell49 : weightedShellBall 0 21523 49 = fast14Shells 49 := by
  apply shell_from_blocks 0 21523 49 fast14Blocks49 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast14Shell49Block0
  · exact fast14Shell49Block1
  · exact fast14Shell49Block2
  · exact fast14Shell49Block3
  · exact fast14Shell49Block4
  · exact fast14Shell49Block5
  · exact fast14Shell49Block6
  · exact fast14Shell49Block7
  · exact fast14Shell49Block8
  · exact fast14Shell49Block9
  · exact fast14Shell49Block10
  · exact fast14Shell49Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast14Blocks50 : Fin 12 → Ball := ![⟨0,0,12367⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell50Block0 : fourCells 0 21523 50 0 = fast14Blocks50 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell50Block1 : fourCells 0 21523 50 1 = fast14Blocks50 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell50Block2 : fourCells 0 21523 50 2 = fast14Blocks50 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell50Block3 : fourCells 0 21523 50 3 = fast14Blocks50 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell50Block4 : fourCells 0 21523 50 4 = fast14Blocks50 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell50Block5 : fourCells 0 21523 50 5 = fast14Blocks50 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell50Block6 : fourCells 0 21523 50 6 = fast14Blocks50 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell50Block7 : fourCells 0 21523 50 7 = fast14Blocks50 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell50Block8 : fourCells 0 21523 50 8 = fast14Blocks50 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell50Block9 : fourCells 0 21523 50 9 = fast14Blocks50 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell50Block10 : fourCells 0 21523 50 10 = fast14Blocks50 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell50Block11 : fourCells 0 21523 50 11 = fast14Blocks50 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell50 : weightedShellBall 0 21523 50 = fast14Shells 50 := by
  apply shell_from_blocks 0 21523 50 fast14Blocks50 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast14Shell50Block0
  · exact fast14Shell50Block1
  · exact fast14Shell50Block2
  · exact fast14Shell50Block3
  · exact fast14Shell50Block4
  · exact fast14Shell50Block5
  · exact fast14Shell50Block6
  · exact fast14Shell50Block7
  · exact fast14Shell50Block8
  · exact fast14Shell50Block9
  · exact fast14Shell50Block10
  · exact fast14Shell50Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell51 : weightedShellBall 0 21523 51 = fast14Shells 51 := by decide +kernel

private def fast14Blocks52 : Fin 12 → Ball := ![⟨0,0,12675⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell52Block0 : fourCells 0 21523 52 0 = fast14Blocks52 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell52Block1 : fourCells 0 21523 52 1 = fast14Blocks52 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell52Block2 : fourCells 0 21523 52 2 = fast14Blocks52 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell52Block3 : fourCells 0 21523 52 3 = fast14Blocks52 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell52Block4 : fourCells 0 21523 52 4 = fast14Blocks52 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell52Block5 : fourCells 0 21523 52 5 = fast14Blocks52 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell52Block6 : fourCells 0 21523 52 6 = fast14Blocks52 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell52Block7 : fourCells 0 21523 52 7 = fast14Blocks52 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell52Block8 : fourCells 0 21523 52 8 = fast14Blocks52 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell52Block9 : fourCells 0 21523 52 9 = fast14Blocks52 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell52Block10 : fourCells 0 21523 52 10 = fast14Blocks52 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell52Block11 : fourCells 0 21523 52 11 = fast14Blocks52 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell52 : weightedShellBall 0 21523 52 = fast14Shells 52 := by
  apply shell_from_blocks 0 21523 52 fast14Blocks52 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast14Shell52Block0
  · exact fast14Shell52Block1
  · exact fast14Shell52Block2
  · exact fast14Shell52Block3
  · exact fast14Shell52Block4
  · exact fast14Shell52Block5
  · exact fast14Shell52Block6
  · exact fast14Shell52Block7
  · exact fast14Shell52Block8
  · exact fast14Shell52Block9
  · exact fast14Shell52Block10
  · exact fast14Shell52Block11

private def fast14Blocks53 : Fin 12 → Ball := ![⟨0,0,15303⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell53Block0 : fourCells 0 21523 53 0 = fast14Blocks53 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell53Block1 : fourCells 0 21523 53 1 = fast14Blocks53 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell53Block2 : fourCells 0 21523 53 2 = fast14Blocks53 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell53Block3 : fourCells 0 21523 53 3 = fast14Blocks53 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell53Block4 : fourCells 0 21523 53 4 = fast14Blocks53 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell53Block5 : fourCells 0 21523 53 5 = fast14Blocks53 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell53Block6 : fourCells 0 21523 53 6 = fast14Blocks53 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell53Block7 : fourCells 0 21523 53 7 = fast14Blocks53 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell53Block8 : fourCells 0 21523 53 8 = fast14Blocks53 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell53Block9 : fourCells 0 21523 53 9 = fast14Blocks53 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell53Block10 : fourCells 0 21523 53 10 = fast14Blocks53 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell53Block11 : fourCells 0 21523 53 11 = fast14Blocks53 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell53 : weightedShellBall 0 21523 53 = fast14Shells 53 := by
  apply shell_from_blocks 0 21523 53 fast14Blocks53 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast14Shell53Block0
  · exact fast14Shell53Block1
  · exact fast14Shell53Block2
  · exact fast14Shell53Block3
  · exact fast14Shell53Block4
  · exact fast14Shell53Block5
  · exact fast14Shell53Block6
  · exact fast14Shell53Block7
  · exact fast14Shell53Block8
  · exact fast14Shell53Block9
  · exact fast14Shell53Block10
  · exact fast14Shell53Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell54 : weightedShellBall 0 21523 54 = fast14Shells 54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell55 : weightedShellBall 0 21523 55 = fast14Shells 55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell56 : weightedShellBall 0 21523 56 = fast14Shells 56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell57 : weightedShellBall 0 21523 57 = fast14Shells 57 := by decide +kernel

private def fast14Blocks58 : Fin 12 → Ball := ![⟨0,0,20208⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell58Block0 : fourCells 0 21523 58 0 = fast14Blocks58 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell58Block1 : fourCells 0 21523 58 1 = fast14Blocks58 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell58Block2 : fourCells 0 21523 58 2 = fast14Blocks58 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell58Block3 : fourCells 0 21523 58 3 = fast14Blocks58 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell58Block4 : fourCells 0 21523 58 4 = fast14Blocks58 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell58Block5 : fourCells 0 21523 58 5 = fast14Blocks58 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell58Block6 : fourCells 0 21523 58 6 = fast14Blocks58 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell58Block7 : fourCells 0 21523 58 7 = fast14Blocks58 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell58Block8 : fourCells 0 21523 58 8 = fast14Blocks58 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell58Block9 : fourCells 0 21523 58 9 = fast14Blocks58 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell58Block10 : fourCells 0 21523 58 10 = fast14Blocks58 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell58Block11 : fourCells 0 21523 58 11 = fast14Blocks58 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell58 : weightedShellBall 0 21523 58 = fast14Shells 58 := by
  apply shell_from_blocks 0 21523 58 fast14Blocks58 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast14Shell58Block0
  · exact fast14Shell58Block1
  · exact fast14Shell58Block2
  · exact fast14Shell58Block3
  · exact fast14Shell58Block4
  · exact fast14Shell58Block5
  · exact fast14Shell58Block6
  · exact fast14Shell58Block7
  · exact fast14Shell58Block8
  · exact fast14Shell58Block9
  · exact fast14Shell58Block10
  · exact fast14Shell58Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell59 : weightedShellBall 0 21523 59 = fast14Shells 59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shell60 : weightedShellBall 0 21523 60 = fast14Shells 60 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast14Shells_correct : ∀ n : Fin 61, weightedShellBall 0 21523 n.val = fast14Shells n := by
  intro n
  fin_cases n
  · exact fast14Shell0
  · exact fast14Shell1
  · exact fast14Shell2
  · exact fast14Shell3
  · exact fast14Shell4
  · exact fast14Shell5
  · exact fast14Shell6
  · exact fast14Shell7
  · exact fast14Shell8
  · exact fast14Shell9
  · exact fast14Shell10
  · exact fast14Shell11
  · exact fast14Shell12
  · exact fast14Shell13
  · exact fast14Shell14
  · exact fast14Shell15
  · exact fast14Shell16
  · exact fast14Shell17
  · exact fast14Shell18
  · exact fast14Shell19
  · exact fast14Shell20
  · exact fast14Shell21
  · exact fast14Shell22
  · exact fast14Shell23
  · exact fast14Shell24
  · exact fast14Shell25
  · exact fast14Shell26
  · exact fast14Shell27
  · exact fast14Shell28
  · exact fast14Shell29
  · exact fast14Shell30
  · exact fast14Shell31
  · exact fast14Shell32
  · exact fast14Shell33
  · exact fast14Shell34
  · exact fast14Shell35
  · exact fast14Shell36
  · exact fast14Shell37
  · exact fast14Shell38
  · exact fast14Shell39
  · exact fast14Shell40
  · exact fast14Shell41
  · exact fast14Shell42
  · exact fast14Shell43
  · exact fast14Shell44
  · exact fast14Shell45
  · exact fast14Shell46
  · exact fast14Shell47
  · exact fast14Shell48
  · exact fast14Shell49
  · exact fast14Shell50
  · exact fast14Shell51
  · exact fast14Shell52
  · exact fast14Shell53
  · exact fast14Shell54
  · exact fast14Shell55
  · exact fast14Shell56
  · exact fast14Shell57
  · exact fast14Shell58
  · exact fast14Shell59
  · exact fast14Shell60

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private def endpointCert14 : endpointGuard 0 7 false := by
  have h := endpointSum_eq_table 0 21523 fast14Shells fast14Shells_correct
  unfold endpointGuard
  rw [show endpointMilli 0 7 false = 21523 by decide, h]
  decide +kernel

end A263979EndpointRuntime
namespace A263979EndpointRuntime

def fast15Shells : Fin 61 → Ball := ![⟨0,0,0⟩,⟨406921884507711632799603641043545787498073510067881372530361592,13613424440513694449292008357257398808831020477655065745486987748,19270580⟩,⟨-413683025782005860793828785801338718856450789011574669925810416,-2297067008261752373146651854680037970800080550519209141716577648,12210064⟩,⟨0,0,0⟩,⟨7070344870635889545246552321668775250030210781678209990497920,14426611686933613317373477347411483398092428191510916759602880,9920896⟩,⟨-309086062804387232238276621186161507815163067965395882409896,-478206752992013115559092138415989082654177985564068009708592,21104776⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-124377907942116470081626646092002970276590949180293232640,-112254666722600490364208404553791299493833724378480566528,6685952⟩,⟨6653982966865087957016775379269044591040511832631190008,5283741044250134743519654511860277447372439975978180336,14756904⟩,⟨192425855041680851188520354670987909951866241305708128,136501914289811219776209750847153678635574221716937376,14543200⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-58196700330187244653436062232452021202238082401248,-31344668877943939488331619461704214541551556895888,240446640⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨4412403606380441243725657931565684562318067712,1918528362542397963802515300055662161535237120,6073344⟩,⟨229484613208391970978858943869541537609873712,93777108107696249016193845983683024890068400,10635016⟩,⟨-9556540529287925971463217207303613369686048,-3683826596548989928951359520028063633748576,12953520⟩,⟨0,0,0⟩,⟨-11352242790061702439780703647617468158592,-3930982612760544933633413456429427221888,12674816⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-2712355679147385042199811588872524,-749154514928058162593010352266684,88283052⟩,⟨251252171885044615013978878608000,66699770097580731983034088284352,193233152⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1583109632428613711293410064,376415066129462126949879432,27636296⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-1457431662876236207030272,-313807608506978572115968,5206016⟩,⟨0,0,0⟩,⟨-3235407987999746011488,-655386235223083471072,9026304⟩,⟨0,0,0⟩,⟨5761611856618815168,1101883019512888512,11150784⟩,⟨404740069041962256,75300807366369792,19103432⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨12569278855168,2162192220160,11088896⟩,⟨-1798712670160,-301834231720,48814584⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-1828008,-371952,28390824⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,105423108⟩,⟨0,0,84893952⟩,⟨0,0,0⟩,⟨0,0,193065600⟩,⟨0,0,151928184⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,26514208⟩,⟨0,0,0⟩,⟨0,0,0⟩]

end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell0 : weightedShellBall 0 21524 0 = fast15Shells 0 := by decide +kernel

private def fast15Blocks1 : Fin 12 → Ball := ![⟨1501083434570561570493755969289160317469390030027878185498823493,4757986217505265524532991455236684118182350316888645848307140827,1715⟩,⟨-720131668511942058840864262779928925409586034373014856200557631,-885999396374660399185066042044948894761553813701402295525355318,755⟩,⟨-771803255502814702859954020900637399443742972096951301776814423,-446190646379956367742846729905942457091636707021335666115535268,579⟩,⟨85391894392501426779741171791023029684391099821872728882054306,-18857862270896437173783283697509424177225711101231352713812534,177⟩,⟨7196904760585131754287184919734162740857182635815597031937518,-3617570236974243065571130677095959938284147484934376015650640,395⟩,⟨-6845802250259107052562938174995707553730723306732751949241,35249634410653219618420439791251021453713128454574614738039,427⟩,⟨7220988575329791738213015495466648444381801513763467049,118251722939753534655461291790043853358211749307654112403,1839⟩,⟨-701770912720309682768160240605885236646055797150275,-488056155138234510734755963413296082848965459026984,2410⟩,⟨-4437083997751689652333628068402226846209590852,-1860737020940753160911760983146427845301382920,24208⟩,⟨101152574646595978175992769085570846,-46432804194855222747217033927584860,28556⟩,⟨1752333305755341606799608,-1172387529685759145895808,2115668⟩,⟨0,0,2640916⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell1Block0 : fourCells 0 21524 1 0 = fast15Blocks1 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell1Block1 : fourCells 0 21524 1 1 = fast15Blocks1 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell1Block2 : fourCells 0 21524 1 2 = fast15Blocks1 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell1Block3 : fourCells 0 21524 1 3 = fast15Blocks1 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell1Block4 : fourCells 0 21524 1 4 = fast15Blocks1 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell1Block5 : fourCells 0 21524 1 5 = fast15Blocks1 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell1Block6 : fourCells 0 21524 1 6 = fast15Blocks1 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell1Block7 : fourCells 0 21524 1 7 = fast15Blocks1 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell1Block8 : fourCells 0 21524 1 8 = fast15Blocks1 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell1Block9 : fourCells 0 21524 1 9 = fast15Blocks1 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell1Block10 : fourCells 0 21524 1 10 = fast15Blocks1 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell1Block11 : fourCells 0 21524 1 11 = fast15Blocks1 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell1 : weightedShellBall 0 21524 1 = fast15Shells 1 := by
  apply shell_from_blocks 0 21524 1 fast15Blocks1 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast15Shell1Block0
  · exact fast15Shell1Block1
  · exact fast15Shell1Block2
  · exact fast15Shell1Block3
  · exact fast15Shell1Block4
  · exact fast15Shell1Block5
  · exact fast15Shell1Block6
  · exact fast15Shell1Block7
  · exact fast15Shell1Block8
  · exact fast15Shell1Block9
  · exact fast15Shell1Block10
  · exact fast15Shell1Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast15Blocks2 : Fin 12 → Ball := ![⟨40204237338786430916470325694835955985899138835233731795213401,152381324286507807688787677536939330629315860816632983994922850,114⟩,⟨-13003994381747957554595367709589218389543007712603266888696801,-8359259015440561371345027063165403482840405670739160660912474,75⟩,⟨-1350341270169912469827573291921020372228227176001527263531546,-451828337245043085775236360182278682839958835300246712598867,154⟩,⟨5273494501323121804664017755651429787847719413969922664696,-3533278923141160017602431865294047549782067561247487849207,163⟩,⟨13929979253389594411776288470566138237376456945887898869,-15638688354356171642784161963921720255690333730401445262,476⟩,⟨26228576696626618286800844007537174351963428288430,148814817912610199802745387406149035417910117026271,534⟩,⟨319471212025352770110360150941108527891623177,788274961827035408821907213110925233390321829,4911⟩,⟨-18425740245528151392904422055683531,-6900171528600099736926690744301823,6358⟩,⟨-365351451832505847413544,-73686554664480137877214,357594⟩,⟨0,0,392750⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell2Block0 : fourCells 0 21524 2 0 = fast15Blocks2 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell2Block1 : fourCells 0 21524 2 1 = fast15Blocks2 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell2Block2 : fourCells 0 21524 2 2 = fast15Blocks2 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell2Block3 : fourCells 0 21524 2 3 = fast15Blocks2 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell2Block4 : fourCells 0 21524 2 4 = fast15Blocks2 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell2Block5 : fourCells 0 21524 2 5 = fast15Blocks2 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell2Block6 : fourCells 0 21524 2 6 = fast15Blocks2 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell2Block7 : fourCells 0 21524 2 7 = fast15Blocks2 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell2Block8 : fourCells 0 21524 2 8 = fast15Blocks2 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell2Block9 : fourCells 0 21524 2 9 = fast15Blocks2 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell2Block10 : fourCells 0 21524 2 10 = fast15Blocks2 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell2Block11 : fourCells 0 21524 2 11 = fast15Blocks2 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell2 : weightedShellBall 0 21524 2 = fast15Shells 2 := by
  apply shell_from_blocks 0 21524 2 fast15Blocks2 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast15Shell2Block0
  · exact fast15Shell2Block1
  · exact fast15Shell2Block2
  · exact fast15Shell2Block3
  · exact fast15Shell2Block4
  · exact fast15Shell2Block5
  · exact fast15Shell2Block6
  · exact fast15Shell2Block7
  · exact fast15Shell2Block8
  · exact fast15Shell2Block9
  · exact fast15Shell2Block10
  · exact fast15Shell2Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell3 : weightedShellBall 0 21524 3 = fast15Shells 3 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast15Blocks4 : Fin 12 → Ball := ![⟨111577965893598663113689179376514508438574541131493186059541,225636726366133628446306630208916509461486915455258926699944,72⟩,⟨-1100130544153157352100318459804765324664027691472521464010,-221120255070604153402556310344171907262962109279095887606,72⟩,⟨-3696761154432756819231916048066294577377578945480780498,201519105096419835691813270521027328214540961490725759,173⟩,⟨15394642087426969975891506757920683069238470475710,-21830274352586925557311713622340986715528807589549,190⟩,⟨59052280779619169741445437740532461299036384,-138276192259771652951353657838265235593373322,1018⟩,⟨1430351688222751758708231409345652,3170426234434642346864916380303742,1149⟩,⟨36278725292715668428751,54998500721264773489827,68365⟩,⟨0,0,83975⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell4Block0 : fourCells 0 21524 4 0 = fast15Blocks4 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell4Block1 : fourCells 0 21524 4 1 = fast15Blocks4 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell4Block2 : fourCells 0 21524 4 2 = fast15Blocks4 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell4Block3 : fourCells 0 21524 4 3 = fast15Blocks4 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell4Block4 : fourCells 0 21524 4 4 = fast15Blocks4 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell4Block5 : fourCells 0 21524 4 5 = fast15Blocks4 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell4Block6 : fourCells 0 21524 4 6 = fast15Blocks4 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell4Block7 : fourCells 0 21524 4 7 = fast15Blocks4 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell4Block8 : fourCells 0 21524 4 8 = fast15Blocks4 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell4Block9 : fourCells 0 21524 4 9 = fast15Blocks4 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell4Block10 : fourCells 0 21524 4 10 = fast15Blocks4 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell4Block11 : fourCells 0 21524 4 11 = fast15Blocks4 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell4 : weightedShellBall 0 21524 4 = fast15Shells 4 := by
  apply shell_from_blocks 0 21524 4 fast15Blocks4 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast15Shell4Block0
  · exact fast15Shell4Block1
  · exact fast15Shell4Block2
  · exact fast15Shell4Block3
  · exact fast15Shell4Block4
  · exact fast15Shell4Block5
  · exact fast15Shell4Block6
  · exact fast15Shell4Block7
  · exact fast15Shell4Block8
  · exact fast15Shell4Block9
  · exact fast15Shell4Block10
  · exact fast15Shell4Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast15Blocks5 : Fin 12 → Ball := ![⟨5528385486508820306217824173353220917750388592215981217379,8540056191361489693214627625679222833317604425762664938422,73⟩,⟨-8985637440942424715593487957306581874350389600845671372,-650905747906383154989518205382931729394939041412912219,75⟩,⟨-5870418995784692148243375247674737689130618218481526,1017816778360296008974312983979797215690763310874749,190⟩,⟨889907307115619998096307426766191916908727887,-1556034965513490180386561663898148734163801934,211⟩,⟨137741602019826965325426987189346729649,-406345405606648516175641506679644017781,1737⟩,⟨8419951655390759222226183,16243850149933908001424986,1946⟩,⟨376817437691,522457952859,290824⟩,⟨0,0,81815⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell5Block0 : fourCells 0 21524 5 0 = fast15Blocks5 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell5Block1 : fourCells 0 21524 5 1 = fast15Blocks5 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell5Block2 : fourCells 0 21524 5 2 = fast15Blocks5 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell5Block3 : fourCells 0 21524 5 3 = fast15Blocks5 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell5Block4 : fourCells 0 21524 5 4 = fast15Blocks5 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell5Block5 : fourCells 0 21524 5 5 = fast15Blocks5 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell5Block6 : fourCells 0 21524 5 6 = fast15Blocks5 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell5Block7 : fourCells 0 21524 5 7 = fast15Blocks5 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell5Block8 : fourCells 0 21524 5 8 = fast15Blocks5 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell5Block9 : fourCells 0 21524 5 9 = fast15Blocks5 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell5Block10 : fourCells 0 21524 5 10 = fast15Blocks5 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell5Block11 : fourCells 0 21524 5 11 = fast15Blocks5 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell5 : weightedShellBall 0 21524 5 = fast15Shells 5 := by
  apply shell_from_blocks 0 21524 5 fast15Blocks5 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast15Shell5Block0
  · exact fast15Shell5Block1
  · exact fast15Shell5Block2
  · exact fast15Shell5Block3
  · exact fast15Shell5Block4
  · exact fast15Shell5Block5
  · exact fast15Shell5Block6
  · exact fast15Shell5Block7
  · exact fast15Shell5Block8
  · exact fast15Shell5Block9
  · exact fast15Shell5Block10
  · exact fast15Shell5Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell6 : weightedShellBall 0 21524 6 = fast15Shells 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell7 : weightedShellBall 0 21524 7 = fast15Shells 7 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast15Blocks8 : Fin 12 → Ball := ![⟨485855858640031975622036589576351170600225463656013709,438494002618867900597099576529266938258866911040974312,78⟩,⟨-4655716441251639288529824173584432483891013260552,789256467867974713045694737540773926637940224277,79⟩,⟨-24698262726613359412611241864401145270929410,9822396913950842030871031881304248112286793,291⟩,⟨219385957317881125516606706022905,-574383966616845314319614422834797,330⟩,⟨2377214076361157673788,-11401951990196817210872,12177⟩,⟨0,0,13162⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell8Block0 : fourCells 0 21524 8 0 = fast15Blocks8 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell8Block1 : fourCells 0 21524 8 1 = fast15Blocks8 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell8Block2 : fourCells 0 21524 8 2 = fast15Blocks8 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell8Block3 : fourCells 0 21524 8 3 = fast15Blocks8 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell8Block4 : fourCells 0 21524 8 4 = fast15Blocks8 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell8Block5 : fourCells 0 21524 8 5 = fast15Blocks8 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell8Block6 : fourCells 0 21524 8 6 = fast15Blocks8 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell8Block7 : fourCells 0 21524 8 7 = fast15Blocks8 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell8Block8 : fourCells 0 21524 8 8 = fast15Blocks8 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell8Block9 : fourCells 0 21524 8 9 = fast15Blocks8 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell8Block10 : fourCells 0 21524 8 10 = fast15Blocks8 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell8Block11 : fourCells 0 21524 8 11 = fast15Blocks8 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell8 : weightedShellBall 0 21524 8 = fast15Shells 8 := by
  apply shell_from_blocks 0 21524 8 fast15Blocks8 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast15Shell8Block0
  · exact fast15Shell8Block1
  · exact fast15Shell8Block2
  · exact fast15Shell8Block3
  · exact fast15Shell8Block4
  · exact fast15Shell8Block5
  · exact fast15Shell8Block6
  · exact fast15Shell8Block7
  · exact fast15Shell8Block8
  · exact fast15Shell8Block9
  · exact fast15Shell8Block10
  · exact fast15Shell8Block11

private def fast15Blocks9 : Fin 12 → Ball := ![⟨20537022096876177242376399882997753698082740303831503,16307834327795936142887799988999245190870558756744215,80⟩,⟨-37631202383791549173128559358781845378001684421,8401352887402337111479673896074291362589569600,81⟩,⟨-40805929170527194597095563260168844349549,18258996502459165849346192523723177060798,357⟩,⟨14573705134563418001860545180,-41894212989127717097272387879,406⟩,⟨6569347374963429,-35609164609078770,24772⟩,⟨0,0,19850⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell9Block0 : fourCells 0 21524 9 0 = fast15Blocks9 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell9Block1 : fourCells 0 21524 9 1 = fast15Blocks9 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell9Block2 : fourCells 0 21524 9 2 = fast15Blocks9 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell9Block3 : fourCells 0 21524 9 3 = fast15Blocks9 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell9Block4 : fourCells 0 21524 9 4 = fast15Blocks9 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell9Block5 : fourCells 0 21524 9 5 = fast15Blocks9 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell9Block6 : fourCells 0 21524 9 6 = fast15Blocks9 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell9Block7 : fourCells 0 21524 9 7 = fast15Blocks9 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell9Block8 : fourCells 0 21524 9 8 = fast15Blocks9 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell9Block9 : fourCells 0 21524 9 9 = fast15Blocks9 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell9Block10 : fourCells 0 21524 9 10 = fast15Blocks9 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell9Block11 : fourCells 0 21524 9 11 = fast15Blocks9 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell9 : weightedShellBall 0 21524 9 = fast15Shells 9 := by
  apply shell_from_blocks 0 21524 9 fast15Blocks9 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast15Shell9Block0
  · exact fast15Shell9Block1
  · exact fast15Shell9Block2
  · exact fast15Shell9Block3
  · exact fast15Shell9Block4
  · exact fast15Shell9Block5
  · exact fast15Shell9Block6
  · exact fast15Shell9Block7
  · exact fast15Shell9Block8
  · exact fast15Shell9Block9
  · exact fast15Shell9Block10
  · exact fast15Shell9Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast15Blocks10 : Fin 12 → Ball := ![⟨859044301734890584114047451069174532189631933166543,609383463669417008458747028723325342639868590355715,82⟩,⟨-306013032949736057908524912525616414697425020,82267206869456629552991912498816485110628889,82⟩,⟨-68120143523674465400275263426589926695,33353228416951932177991864692119815868,446⟩,⟨988048580975307930866626,-3079765482269262838753903,513⟩,⟨18572004743,-112349381670,51153⟩,⟨0,0,12649⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell10Block0 : fourCells 0 21524 10 0 = fast15Blocks10 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell10Block1 : fourCells 0 21524 10 1 = fast15Blocks10 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell10Block2 : fourCells 0 21524 10 2 = fast15Blocks10 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell10Block3 : fourCells 0 21524 10 3 = fast15Blocks10 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell10Block4 : fourCells 0 21524 10 4 = fast15Blocks10 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell10Block5 : fourCells 0 21524 10 5 = fast15Blocks10 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell10Block6 : fourCells 0 21524 10 6 = fast15Blocks10 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell10Block7 : fourCells 0 21524 10 7 = fast15Blocks10 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell10Block8 : fourCells 0 21524 10 8 = fast15Blocks10 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell10Block9 : fourCells 0 21524 10 9 = fast15Blocks10 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell10Block10 : fourCells 0 21524 10 10 = fast15Blocks10 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell10Block11 : fourCells 0 21524 10 11 = fast15Blocks10 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell10 : weightedShellBall 0 21524 10 = fast15Shells 10 := by
  apply shell_from_blocks 0 21524 10 fast15Blocks10 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast15Shell10Block0
  · exact fast15Shell10Block1
  · exact fast15Shell10Block2
  · exact fast15Shell10Block3
  · exact fast15Shell10Block4
  · exact fast15Shell10Block5
  · exact fast15Shell10Block6
  · exact fast15Shell10Block7
  · exact fast15Shell10Block8
  · exact fast15Shell10Block9
  · exact fast15Shell10Block10
  · exact fast15Shell10Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell11 : weightedShellBall 0 21524 11 = fast15Shells 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell12 : weightedShellBall 0 21524 12 = fast15Shells 12 := by decide +kernel

private def fast15Blocks13 : Fin 12 → Ball := ![⟨61130987912292488529817643740213699233386011516,32925072287352094201540246095195950102736555587,91⟩,⟨-170499163980675089454059346045018410176,63429354645877852391498195226714565472,91⟩,⟨-333348371268872818649429758329,194947048006692635923219071055,1014⟩,⟨337362663713,-1272048808820,1171⟩,⟨0,0,250203⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell13Block0 : fourCells 0 21524 13 0 = fast15Blocks13 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell13Block1 : fourCells 0 21524 13 1 = fast15Blocks13 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell13Block2 : fourCells 0 21524 13 2 = fast15Blocks13 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell13Block3 : fourCells 0 21524 13 3 = fast15Blocks13 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell13Block4 : fourCells 0 21524 13 4 = fast15Blocks13 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell13Block5 : fourCells 0 21524 13 5 = fast15Blocks13 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell13Block6 : fourCells 0 21524 13 6 = fast15Blocks13 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell13Block7 : fourCells 0 21524 13 7 = fast15Blocks13 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell13Block8 : fourCells 0 21524 13 8 = fast15Blocks13 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell13Block9 : fourCells 0 21524 13 9 = fast15Blocks13 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell13Block10 : fourCells 0 21524 13 10 = fast15Blocks13 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell13Block11 : fourCells 0 21524 13 11 = fast15Blocks13 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell13 : weightedShellBall 0 21524 13 = fast15Shells 13 := by
  apply shell_from_blocks 0 21524 13 fast15Blocks13 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast15Shell13Block0
  · exact fast15Shell13Block1
  · exact fast15Shell13Block2
  · exact fast15Shell13Block3
  · exact fast15Shell13Block4
  · exact fast15Shell13Block5
  · exact fast15Shell13Block6
  · exact fast15Shell13Block7
  · exact fast15Shell13Block8
  · exact fast15Shell13Block9
  · exact fast15Shell13Block10
  · exact fast15Shell13Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell14 : weightedShellBall 0 21524 14 = fast15Shells 14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell15 : weightedShellBall 0 21524 15 = fast15Shells 15 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast15Blocks16 : Fin 12 → Ball := ![⟨4308987896955265255392130831623091975667639,1873562854001259972556512013372015862378622,106⟩,⟨-99365603314566937822627238362130,44050538968259372052637557697470,106⟩,⟨-1726070005850906916771,1122462285954159548163,2666⟩,⟨0,0,3053⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell16Block0 : fourCells 0 21524 16 0 = fast15Blocks16 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell16Block1 : fourCells 0 21524 16 1 = fast15Blocks16 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell16Block2 : fourCells 0 21524 16 2 = fast15Blocks16 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell16Block3 : fourCells 0 21524 16 3 = fast15Blocks16 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell16Block4 : fourCells 0 21524 16 4 = fast15Blocks16 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell16Block5 : fourCells 0 21524 16 5 = fast15Blocks16 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell16Block6 : fourCells 0 21524 16 6 = fast15Blocks16 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell16Block7 : fourCells 0 21524 16 7 = fast15Blocks16 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell16Block8 : fourCells 0 21524 16 8 = fast15Blocks16 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell16Block9 : fourCells 0 21524 16 9 = fast15Blocks16 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell16Block10 : fourCells 0 21524 16 10 = fast15Blocks16 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell16Block11 : fourCells 0 21524 16 11 = fast15Blocks16 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell16 : weightedShellBall 0 21524 16 = fast15Shells 16 := by
  apply shell_from_blocks 0 21524 16 fast15Blocks16 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast15Shell16Block0
  · exact fast15Shell16Block1
  · exact fast15Shell16Block2
  · exact fast15Shell16Block3
  · exact fast15Shell16Block4
  · exact fast15Shell16Block5
  · exact fast15Shell16Block6
  · exact fast15Shell16Block7
  · exact fast15Shell16Block8
  · exact fast15Shell16Block9
  · exact fast15Shell16Block10
  · exact fast15Shell16Block11

private def fast15Blocks17 : Fin 12 → Ball := ![⟨178171283547724878333924721363317412491572,72808313747824443190706640234725833293713,113⟩,⟨-836702108099545727620772998750,386930269069177522667902187000,113⟩,⟨-3014246301035758448,2012975279420489837,3750⟩,⟨0,0,4281⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell17Block0 : fourCells 0 21524 17 0 = fast15Blocks17 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell17Block1 : fourCells 0 21524 17 1 = fast15Blocks17 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell17Block2 : fourCells 0 21524 17 2 = fast15Blocks17 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell17Block3 : fourCells 0 21524 17 3 = fast15Blocks17 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell17Block4 : fourCells 0 21524 17 4 = fast15Blocks17 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell17Block5 : fourCells 0 21524 17 5 = fast15Blocks17 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell17Block6 : fourCells 0 21524 17 6 = fast15Blocks17 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell17Block7 : fourCells 0 21524 17 7 = fast15Blocks17 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell17Block8 : fourCells 0 21524 17 8 = fast15Blocks17 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell17Block9 : fourCells 0 21524 17 9 = fast15Blocks17 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell17Block10 : fourCells 0 21524 17 10 = fast15Blocks17 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell17Block11 : fourCells 0 21524 17 11 = fast15Blocks17 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell17 : weightedShellBall 0 21524 17 = fast15Shells 17 := by
  apply shell_from_blocks 0 21524 17 fast15Blocks17 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast15Shell17Block0
  · exact fast15Shell17Block1
  · exact fast15Shell17Block2
  · exact fast15Shell17Block3
  · exact fast15Shell17Block4
  · exact fast15Shell17Block5
  · exact fast15Shell17Block6
  · exact fast15Shell17Block7
  · exact fast15Shell17Block8
  · exact fast15Shell17Block9
  · exact fast15Shell17Block10
  · exact fast15Shell17Block11

private def fast15Blocks18 : Fin 12 → Ball := ![⟨7373873865198370506857304329924613460425,2842458793630087885443585463885372559185,121⟩,⟨-7069602950495645088943498326,3391998006534009813308023217,120⟩,⟨-5284138437423761,3612742726542404,5327⟩,⟨0,0,4427⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell18Block0 : fourCells 0 21524 18 0 = fast15Blocks18 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell18Block1 : fourCells 0 21524 18 1 = fast15Blocks18 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell18Block2 : fourCells 0 21524 18 2 = fast15Blocks18 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell18Block3 : fourCells 0 21524 18 3 = fast15Blocks18 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell18Block4 : fourCells 0 21524 18 4 = fast15Blocks18 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell18Block5 : fourCells 0 21524 18 5 = fast15Blocks18 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell18Block6 : fourCells 0 21524 18 6 = fast15Blocks18 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell18Block7 : fourCells 0 21524 18 7 = fast15Blocks18 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell18Block8 : fourCells 0 21524 18 8 = fast15Blocks18 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell18Block9 : fourCells 0 21524 18 9 = fast15Blocks18 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell18Block10 : fourCells 0 21524 18 10 = fast15Blocks18 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell18Block11 : fourCells 0 21524 18 11 = fast15Blocks18 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell18 : weightedShellBall 0 21524 18 = fast15Shells 18 := by
  apply shell_from_blocks 0 21524 18 fast15Blocks18 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast15Shell18Block0
  · exact fast15Shell18Block1
  · exact fast15Shell18Block2
  · exact fast15Shell18Block3
  · exact fast15Shell18Block4
  · exact fast15Shell18Block5
  · exact fast15Shell18Block6
  · exact fast15Shell18Block7
  · exact fast15Shell18Block8
  · exact fast15Shell18Block9
  · exact fast15Shell18Block10
  · exact fast15Shell18Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell19 : weightedShellBall 0 21524 19 = fast15Shells 19 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast15Blocks20 : Fin 12 → Ball := ![⟨12669913828194373657889914877503356787,4387257380312848381910221674821968431,142⟩,⟨-509327777522397241214177,259802948498688988628701,140⟩,⟨-16403361183,11668674321,10901⟩,⟨0,0,2963⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell20Block0 : fourCells 0 21524 20 0 = fast15Blocks20 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell20Block1 : fourCells 0 21524 20 1 = fast15Blocks20 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell20Block2 : fourCells 0 21524 20 2 = fast15Blocks20 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell20Block3 : fourCells 0 21524 20 3 = fast15Blocks20 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell20Block4 : fourCells 0 21524 20 4 = fast15Blocks20 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell20Block5 : fourCells 0 21524 20 5 = fast15Blocks20 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell20Block6 : fourCells 0 21524 20 6 = fast15Blocks20 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell20Block7 : fourCells 0 21524 20 7 = fast15Blocks20 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell20Block8 : fourCells 0 21524 20 8 = fast15Blocks20 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell20Block9 : fourCells 0 21524 20 9 = fast15Blocks20 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell20Block10 : fourCells 0 21524 20 10 = fast15Blocks20 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell20Block11 : fourCells 0 21524 20 11 = fast15Blocks20 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell20 : weightedShellBall 0 21524 20 = fast15Shells 20 := by
  apply shell_from_blocks 0 21524 20 fast15Blocks20 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast15Shell20Block0
  · exact fast15Shell20Block1
  · exact fast15Shell20Block2
  · exact fast15Shell20Block3
  · exact fast15Shell20Block4
  · exact fast15Shell20Block5
  · exact fast15Shell20Block6
  · exact fast15Shell20Block7
  · exact fast15Shell20Block8
  · exact fast15Shell20Block9
  · exact fast15Shell20Block10
  · exact fast15Shell20Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell21 : weightedShellBall 0 21524 21 = fast15Shells 21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell22 : weightedShellBall 0 21524 22 = fast15Shells 22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell23 : weightedShellBall 0 21524 23 = fast15Shells 23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell24 : weightedShellBall 0 21524 24 = fast15Shells 24 := by decide +kernel

private def fast15Blocks25 : Fin 12 → Ball := ![⟨1580626852649991306742611008321,436570230144556025527386644306,243⟩,⟨-23409387471682,13279728945593,235⟩,⟨0,0,50969⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell25Block0 : fourCells 0 21524 25 0 = fast15Blocks25 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell25Block1 : fourCells 0 21524 25 1 = fast15Blocks25 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell25Block2 : fourCells 0 21524 25 2 = fast15Blocks25 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell25Block3 : fourCells 0 21524 25 3 = fast15Blocks25 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell25Block4 : fourCells 0 21524 25 4 = fast15Blocks25 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell25Block5 : fourCells 0 21524 25 5 = fast15Blocks25 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell25Block6 : fourCells 0 21524 25 6 = fast15Blocks25 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell25Block7 : fourCells 0 21524 25 7 = fast15Blocks25 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell25Block8 : fourCells 0 21524 25 8 = fast15Blocks25 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell25Block9 : fourCells 0 21524 25 9 = fast15Blocks25 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell25Block10 : fourCells 0 21524 25 10 = fast15Blocks25 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell25Block11 : fourCells 0 21524 25 11 = fast15Blocks25 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell25 : weightedShellBall 0 21524 25 = fast15Shells 25 := by
  apply shell_from_blocks 0 21524 25 fast15Blocks25 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast15Shell25Block0
  · exact fast15Shell25Block1
  · exact fast15Shell25Block2
  · exact fast15Shell25Block3
  · exact fast15Shell25Block4
  · exact fast15Shell25Block5
  · exact fast15Shell25Block6
  · exact fast15Shell25Block7
  · exact fast15Shell25Block8
  · exact fast15Shell25Block9
  · exact fast15Shell25Block10
  · exact fast15Shell25Block11

private def fast15Blocks26 : Fin 12 → Ball := ![⟨65980087154686086077076515483,17515695928986536644072281232,274⟩,⟨-201556851983,116178267162,266⟩,⟨0,0,50204⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell26Block0 : fourCells 0 21524 26 0 = fast15Blocks26 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell26Block1 : fourCells 0 21524 26 1 = fast15Blocks26 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell26Block2 : fourCells 0 21524 26 2 = fast15Blocks26 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell26Block3 : fourCells 0 21524 26 3 = fast15Blocks26 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell26Block4 : fourCells 0 21524 26 4 = fast15Blocks26 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell26Block5 : fourCells 0 21524 26 5 = fast15Blocks26 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell26Block6 : fourCells 0 21524 26 6 = fast15Blocks26 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell26Block7 : fourCells 0 21524 26 7 = fast15Blocks26 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell26Block8 : fourCells 0 21524 26 8 = fast15Blocks26 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell26Block9 : fourCells 0 21524 26 9 = fast15Blocks26 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell26Block10 : fourCells 0 21524 26 10 = fast15Blocks26 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell26Block11 : fourCells 0 21524 26 11 = fast15Blocks26 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell26 : weightedShellBall 0 21524 26 = fast15Shells 26 := by
  apply shell_from_blocks 0 21524 26 fast15Blocks26 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast15Shell26Block0
  · exact fast15Shell26Block1
  · exact fast15Shell26Block2
  · exact fast15Shell26Block3
  · exact fast15Shell26Block4
  · exact fast15Shell26Block5
  · exact fast15Shell26Block6
  · exact fast15Shell26Block7
  · exact fast15Shell26Block8
  · exact fast15Shell26Block9
  · exact fast15Shell26Block10
  · exact fast15Shell26Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell27 : weightedShellBall 0 21524 27 = fast15Shells 27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell28 : weightedShellBall 0 21524 28 = fast15Shells 28 := by decide +kernel

private def fast15Blocks29 : Fin 12 → Ball := ![⟨4826553757404310095536589,1147606908931286972330203,416⟩,⟨-129851,77966,395⟩,⟨0,0,83446⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell29Block0 : fourCells 0 21524 29 0 = fast15Blocks29 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell29Block1 : fourCells 0 21524 29 1 = fast15Blocks29 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell29Block2 : fourCells 0 21524 29 2 = fast15Blocks29 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell29Block3 : fourCells 0 21524 29 3 = fast15Blocks29 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell29Block4 : fourCells 0 21524 29 4 = fast15Blocks29 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell29Block5 : fourCells 0 21524 29 5 = fast15Blocks29 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell29Block6 : fourCells 0 21524 29 6 = fast15Blocks29 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell29Block7 : fourCells 0 21524 29 7 = fast15Blocks29 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell29Block8 : fourCells 0 21524 29 8 = fast15Blocks29 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell29Block9 : fourCells 0 21524 29 9 = fast15Blocks29 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell29Block10 : fourCells 0 21524 29 10 = fast15Blocks29 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell29Block11 : fourCells 0 21524 29 11 = fast15Blocks29 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell29 : weightedShellBall 0 21524 29 = fast15Shells 29 := by
  apply shell_from_blocks 0 21524 29 fast15Blocks29 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast15Shell29Block0
  · exact fast15Shell29Block1
  · exact fast15Shell29Block2
  · exact fast15Shell29Block3
  · exact fast15Shell29Block4
  · exact fast15Shell29Block5
  · exact fast15Shell29Block6
  · exact fast15Shell29Block7
  · exact fast15Shell29Block8
  · exact fast15Shell29Block9
  · exact fast15Shell29Block10
  · exact fast15Shell29Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell30 : weightedShellBall 0 21524 30 = fast15Shells 30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell31 : weightedShellBall 0 21524 31 = fast15Shells 31 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast15Blocks32 : Fin 12 → Ball := ![⟨355818277069393605232,76613185670649065458,656⟩,⟨0,0,615⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell32Block0 : fourCells 0 21524 32 0 = fast15Blocks32 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell32Block1 : fourCells 0 21524 32 1 = fast15Blocks32 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell32Block2 : fourCells 0 21524 32 2 = fast15Blocks32 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell32Block3 : fourCells 0 21524 32 3 = fast15Blocks32 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell32Block4 : fourCells 0 21524 32 4 = fast15Blocks32 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell32Block5 : fourCells 0 21524 32 5 = fast15Blocks32 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell32Block6 : fourCells 0 21524 32 6 = fast15Blocks32 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell32Block7 : fourCells 0 21524 32 7 = fast15Blocks32 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell32Block8 : fourCells 0 21524 32 8 = fast15Blocks32 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell32Block9 : fourCells 0 21524 32 9 = fast15Blocks32 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell32Block10 : fourCells 0 21524 32 10 = fast15Blocks32 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell32Block11 : fourCells 0 21524 32 11 = fast15Blocks32 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell32 : weightedShellBall 0 21524 32 = fast15Shells 32 := by
  apply shell_from_blocks 0 21524 32 fast15Blocks32 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast15Shell32Block0
  · exact fast15Shell32Block1
  · exact fast15Shell32Block2
  · exact fast15Shell32Block3
  · exact fast15Shell32Block4
  · exact fast15Shell32Block5
  · exact fast15Shell32Block6
  · exact fast15Shell32Block7
  · exact fast15Shell32Block8
  · exact fast15Shell32Block9
  · exact fast15Shell32Block10
  · exact fast15Shell32Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell33 : weightedShellBall 0 21524 33 = fast15Shells 33 := by decide +kernel

private def fast15Blocks34 : Fin 12 → Ball := ![⟨627990680900571819,127210061184604711,907⟩,⟨0,0,845⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell34Block0 : fourCells 0 21524 34 0 = fast15Blocks34 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell34Block1 : fourCells 0 21524 34 1 = fast15Blocks34 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell34Block2 : fourCells 0 21524 34 2 = fast15Blocks34 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell34Block3 : fourCells 0 21524 34 3 = fast15Blocks34 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell34Block4 : fourCells 0 21524 34 4 = fast15Blocks34 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell34Block5 : fourCells 0 21524 34 5 = fast15Blocks34 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell34Block6 : fourCells 0 21524 34 6 = fast15Blocks34 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell34Block7 : fourCells 0 21524 34 7 = fast15Blocks34 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell34Block8 : fourCells 0 21524 34 8 = fast15Blocks34 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell34Block9 : fourCells 0 21524 34 9 = fast15Blocks34 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell34Block10 : fourCells 0 21524 34 10 = fast15Blocks34 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell34Block11 : fourCells 0 21524 34 11 = fast15Blocks34 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell34 : weightedShellBall 0 21524 34 = fast15Shells 34 := by
  apply shell_from_blocks 0 21524 34 fast15Blocks34 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast15Shell34Block0
  · exact fast15Shell34Block1
  · exact fast15Shell34Block2
  · exact fast15Shell34Block3
  · exact fast15Shell34Block4
  · exact fast15Shell34Block5
  · exact fast15Shell34Block6
  · exact fast15Shell34Block7
  · exact fast15Shell34Block8
  · exact fast15Shell34Block9
  · exact fast15Shell34Block10
  · exact fast15Shell34Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell35 : weightedShellBall 0 21524 35 = fast15Shells 35 := by decide +kernel

private def fast15Blocks36 : Fin 12 → Ball := ![⟨1111422040242827,212554594813443,1264⟩,⟨0,0,887⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell36Block0 : fourCells 0 21524 36 0 = fast15Blocks36 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell36Block1 : fourCells 0 21524 36 1 = fast15Blocks36 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell36Block2 : fourCells 0 21524 36 2 = fast15Blocks36 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell36Block3 : fourCells 0 21524 36 3 = fast15Blocks36 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell36Block4 : fourCells 0 21524 36 4 = fast15Blocks36 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell36Block5 : fourCells 0 21524 36 5 = fast15Blocks36 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell36Block6 : fourCells 0 21524 36 6 = fast15Blocks36 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell36Block7 : fourCells 0 21524 36 7 = fast15Blocks36 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell36Block8 : fourCells 0 21524 36 8 = fast15Blocks36 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell36Block9 : fourCells 0 21524 36 9 = fast15Blocks36 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell36Block10 : fourCells 0 21524 36 10 = fast15Blocks36 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell36Block11 : fourCells 0 21524 36 11 = fast15Blocks36 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell36 : weightedShellBall 0 21524 36 = fast15Shells 36 := by
  apply shell_from_blocks 0 21524 36 fast15Blocks36 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast15Shell36Block0
  · exact fast15Shell36Block1
  · exact fast15Shell36Block2
  · exact fast15Shell36Block3
  · exact fast15Shell36Block4
  · exact fast15Shell36Block5
  · exact fast15Shell36Block6
  · exact fast15Shell36Block7
  · exact fast15Shell36Block8
  · exact fast15Shell36Block9
  · exact fast15Shell36Block10
  · exact fast15Shell36Block11

private def fast15Blocks37 : Fin 12 → Ball := ![⟨46801580601522,8707308899904,1506⟩,⟨0,0,703⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell37Block0 : fourCells 0 21524 37 0 = fast15Blocks37 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell37Block1 : fourCells 0 21524 37 1 = fast15Blocks37 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell37Block2 : fourCells 0 21524 37 2 = fast15Blocks37 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell37Block3 : fourCells 0 21524 37 3 = fast15Blocks37 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell37Block4 : fourCells 0 21524 37 4 = fast15Blocks37 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell37Block5 : fourCells 0 21524 37 5 = fast15Blocks37 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell37Block6 : fourCells 0 21524 37 6 = fast15Blocks37 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell37Block7 : fourCells 0 21524 37 7 = fast15Blocks37 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell37Block8 : fourCells 0 21524 37 8 = fast15Blocks37 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell37Block9 : fourCells 0 21524 37 9 = fast15Blocks37 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell37Block10 : fourCells 0 21524 37 10 = fast15Blocks37 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell37Block11 : fourCells 0 21524 37 11 = fast15Blocks37 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell37 : weightedShellBall 0 21524 37 = fast15Shells 37 := by
  apply shell_from_blocks 0 21524 37 fast15Blocks37 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast15Shell37Block0
  · exact fast15Shell37Block1
  · exact fast15Shell37Block2
  · exact fast15Shell37Block3
  · exact fast15Shell37Block4
  · exact fast15Shell37Block5
  · exact fast15Shell37Block6
  · exact fast15Shell37Block7
  · exact fast15Shell37Block8
  · exact fast15Shell37Block9
  · exact fast15Shell37Block10
  · exact fast15Shell37Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell38 : weightedShellBall 0 21524 38 = fast15Shells 38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell39 : weightedShellBall 0 21524 39 = fast15Shells 39 := by decide +kernel

private def fast15Blocks40 : Fin 12 → Ball := ![⟨3507053252,603290240,2541⟩,⟨0,0,553⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell40Block0 : fourCells 0 21524 40 0 = fast15Blocks40 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell40Block1 : fourCells 0 21524 40 1 = fast15Blocks40 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell40Block2 : fourCells 0 21524 40 2 = fast15Blocks40 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell40Block3 : fourCells 0 21524 40 3 = fast15Blocks40 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell40Block4 : fourCells 0 21524 40 4 = fast15Blocks40 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell40Block5 : fourCells 0 21524 40 5 = fast15Blocks40 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell40Block6 : fourCells 0 21524 40 6 = fast15Blocks40 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell40Block7 : fourCells 0 21524 40 7 = fast15Blocks40 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell40Block8 : fourCells 0 21524 40 8 = fast15Blocks40 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell40Block9 : fourCells 0 21524 40 9 = fast15Blocks40 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell40Block10 : fourCells 0 21524 40 10 = fast15Blocks40 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell40Block11 : fourCells 0 21524 40 11 = fast15Blocks40 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell40 : weightedShellBall 0 21524 40 = fast15Shells 40 := by
  apply shell_from_blocks 0 21524 40 fast15Blocks40 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast15Shell40Block0
  · exact fast15Shell40Block1
  · exact fast15Shell40Block2
  · exact fast15Shell40Block3
  · exact fast15Shell40Block4
  · exact fast15Shell40Block5
  · exact fast15Shell40Block6
  · exact fast15Shell40Block7
  · exact fast15Shell40Block8
  · exact fast15Shell40Block9
  · exact fast15Shell40Block10
  · exact fast15Shell40Block11

private def fast15Blocks41 : Fin 12 → Ball := ![⟨148017830,24838235,3033⟩,⟨0,0,984⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell41Block0 : fourCells 0 21524 41 0 = fast15Blocks41 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell41Block1 : fourCells 0 21524 41 1 = fast15Blocks41 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell41Block2 : fourCells 0 21524 41 2 = fast15Blocks41 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell41Block3 : fourCells 0 21524 41 3 = fast15Blocks41 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell41Block4 : fourCells 0 21524 41 4 = fast15Blocks41 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell41Block5 : fourCells 0 21524 41 5 = fast15Blocks41 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell41Block6 : fourCells 0 21524 41 6 = fast15Blocks41 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell41Block7 : fourCells 0 21524 41 7 = fast15Blocks41 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell41Block8 : fourCells 0 21524 41 8 = fast15Blocks41 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell41Block9 : fourCells 0 21524 41 9 = fast15Blocks41 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell41Block10 : fourCells 0 21524 41 10 = fast15Blocks41 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell41Block11 : fourCells 0 21524 41 11 = fast15Blocks41 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell41 : weightedShellBall 0 21524 41 = fast15Shells 41 := by
  apply shell_from_blocks 0 21524 41 fast15Blocks41 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast15Shell41Block0
  · exact fast15Shell41Block1
  · exact fast15Shell41Block2
  · exact fast15Shell41Block3
  · exact fast15Shell41Block4
  · exact fast15Shell41Block5
  · exact fast15Shell41Block6
  · exact fast15Shell41Block7
  · exact fast15Shell41Block8
  · exact fast15Shell41Block9
  · exact fast15Shell41Block10
  · exact fast15Shell41Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell42 : weightedShellBall 0 21524 42 = fast15Shells 42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell43 : weightedShellBall 0 21524 43 = fast15Shells 43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell44 : weightedShellBall 0 21524 44 = fast15Shells 44 := by decide +kernel

private def fast15Blocks45 : Fin 12 → Ball := ![⟨403,82,6259⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell45Block0 : fourCells 0 21524 45 0 = fast15Blocks45 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell45Block1 : fourCells 0 21524 45 1 = fast15Blocks45 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell45Block2 : fourCells 0 21524 45 2 = fast15Blocks45 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell45Block3 : fourCells 0 21524 45 3 = fast15Blocks45 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell45Block4 : fourCells 0 21524 45 4 = fast15Blocks45 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell45Block5 : fourCells 0 21524 45 5 = fast15Blocks45 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell45Block6 : fourCells 0 21524 45 6 = fast15Blocks45 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell45Block7 : fourCells 0 21524 45 7 = fast15Blocks45 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell45Block8 : fourCells 0 21524 45 8 = fast15Blocks45 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell45Block9 : fourCells 0 21524 45 9 = fast15Blocks45 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell45Block10 : fourCells 0 21524 45 10 = fast15Blocks45 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell45Block11 : fourCells 0 21524 45 11 = fast15Blocks45 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell45 : weightedShellBall 0 21524 45 = fast15Shells 45 := by
  apply shell_from_blocks 0 21524 45 fast15Blocks45 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast15Shell45Block0
  · exact fast15Shell45Block1
  · exact fast15Shell45Block2
  · exact fast15Shell45Block3
  · exact fast15Shell45Block4
  · exact fast15Shell45Block5
  · exact fast15Shell45Block6
  · exact fast15Shell45Block7
  · exact fast15Shell45Block8
  · exact fast15Shell45Block9
  · exact fast15Shell45Block10
  · exact fast15Shell45Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell46 : weightedShellBall 0 21524 46 = fast15Shells 46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell47 : weightedShellBall 0 21524 47 = fast15Shells 47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell48 : weightedShellBall 0 21524 48 = fast15Shells 48 := by decide +kernel

private def fast15Blocks49 : Fin 12 → Ball := ![⟨0,0,10977⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell49Block0 : fourCells 0 21524 49 0 = fast15Blocks49 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell49Block1 : fourCells 0 21524 49 1 = fast15Blocks49 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell49Block2 : fourCells 0 21524 49 2 = fast15Blocks49 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell49Block3 : fourCells 0 21524 49 3 = fast15Blocks49 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell49Block4 : fourCells 0 21524 49 4 = fast15Blocks49 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell49Block5 : fourCells 0 21524 49 5 = fast15Blocks49 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell49Block6 : fourCells 0 21524 49 6 = fast15Blocks49 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell49Block7 : fourCells 0 21524 49 7 = fast15Blocks49 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell49Block8 : fourCells 0 21524 49 8 = fast15Blocks49 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell49Block9 : fourCells 0 21524 49 9 = fast15Blocks49 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell49Block10 : fourCells 0 21524 49 10 = fast15Blocks49 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell49Block11 : fourCells 0 21524 49 11 = fast15Blocks49 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell49 : weightedShellBall 0 21524 49 = fast15Shells 49 := by
  apply shell_from_blocks 0 21524 49 fast15Blocks49 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast15Shell49Block0
  · exact fast15Shell49Block1
  · exact fast15Shell49Block2
  · exact fast15Shell49Block3
  · exact fast15Shell49Block4
  · exact fast15Shell49Block5
  · exact fast15Shell49Block6
  · exact fast15Shell49Block7
  · exact fast15Shell49Block8
  · exact fast15Shell49Block9
  · exact fast15Shell49Block10
  · exact fast15Shell49Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast15Blocks50 : Fin 12 → Ball := ![⟨0,0,12368⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell50Block0 : fourCells 0 21524 50 0 = fast15Blocks50 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell50Block1 : fourCells 0 21524 50 1 = fast15Blocks50 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell50Block2 : fourCells 0 21524 50 2 = fast15Blocks50 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell50Block3 : fourCells 0 21524 50 3 = fast15Blocks50 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell50Block4 : fourCells 0 21524 50 4 = fast15Blocks50 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell50Block5 : fourCells 0 21524 50 5 = fast15Blocks50 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell50Block6 : fourCells 0 21524 50 6 = fast15Blocks50 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell50Block7 : fourCells 0 21524 50 7 = fast15Blocks50 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell50Block8 : fourCells 0 21524 50 8 = fast15Blocks50 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell50Block9 : fourCells 0 21524 50 9 = fast15Blocks50 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell50Block10 : fourCells 0 21524 50 10 = fast15Blocks50 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell50Block11 : fourCells 0 21524 50 11 = fast15Blocks50 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell50 : weightedShellBall 0 21524 50 = fast15Shells 50 := by
  apply shell_from_blocks 0 21524 50 fast15Blocks50 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast15Shell50Block0
  · exact fast15Shell50Block1
  · exact fast15Shell50Block2
  · exact fast15Shell50Block3
  · exact fast15Shell50Block4
  · exact fast15Shell50Block5
  · exact fast15Shell50Block6
  · exact fast15Shell50Block7
  · exact fast15Shell50Block8
  · exact fast15Shell50Block9
  · exact fast15Shell50Block10
  · exact fast15Shell50Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell51 : weightedShellBall 0 21524 51 = fast15Shells 51 := by decide +kernel

private def fast15Blocks52 : Fin 12 → Ball := ![⟨0,0,12675⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell52Block0 : fourCells 0 21524 52 0 = fast15Blocks52 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell52Block1 : fourCells 0 21524 52 1 = fast15Blocks52 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell52Block2 : fourCells 0 21524 52 2 = fast15Blocks52 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell52Block3 : fourCells 0 21524 52 3 = fast15Blocks52 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell52Block4 : fourCells 0 21524 52 4 = fast15Blocks52 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell52Block5 : fourCells 0 21524 52 5 = fast15Blocks52 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell52Block6 : fourCells 0 21524 52 6 = fast15Blocks52 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell52Block7 : fourCells 0 21524 52 7 = fast15Blocks52 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell52Block8 : fourCells 0 21524 52 8 = fast15Blocks52 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell52Block9 : fourCells 0 21524 52 9 = fast15Blocks52 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell52Block10 : fourCells 0 21524 52 10 = fast15Blocks52 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell52Block11 : fourCells 0 21524 52 11 = fast15Blocks52 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell52 : weightedShellBall 0 21524 52 = fast15Shells 52 := by
  apply shell_from_blocks 0 21524 52 fast15Blocks52 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast15Shell52Block0
  · exact fast15Shell52Block1
  · exact fast15Shell52Block2
  · exact fast15Shell52Block3
  · exact fast15Shell52Block4
  · exact fast15Shell52Block5
  · exact fast15Shell52Block6
  · exact fast15Shell52Block7
  · exact fast15Shell52Block8
  · exact fast15Shell52Block9
  · exact fast15Shell52Block10
  · exact fast15Shell52Block11

private def fast15Blocks53 : Fin 12 → Ball := ![⟨0,0,15303⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell53Block0 : fourCells 0 21524 53 0 = fast15Blocks53 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell53Block1 : fourCells 0 21524 53 1 = fast15Blocks53 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell53Block2 : fourCells 0 21524 53 2 = fast15Blocks53 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell53Block3 : fourCells 0 21524 53 3 = fast15Blocks53 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell53Block4 : fourCells 0 21524 53 4 = fast15Blocks53 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell53Block5 : fourCells 0 21524 53 5 = fast15Blocks53 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell53Block6 : fourCells 0 21524 53 6 = fast15Blocks53 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell53Block7 : fourCells 0 21524 53 7 = fast15Blocks53 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell53Block8 : fourCells 0 21524 53 8 = fast15Blocks53 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell53Block9 : fourCells 0 21524 53 9 = fast15Blocks53 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell53Block10 : fourCells 0 21524 53 10 = fast15Blocks53 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell53Block11 : fourCells 0 21524 53 11 = fast15Blocks53 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell53 : weightedShellBall 0 21524 53 = fast15Shells 53 := by
  apply shell_from_blocks 0 21524 53 fast15Blocks53 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast15Shell53Block0
  · exact fast15Shell53Block1
  · exact fast15Shell53Block2
  · exact fast15Shell53Block3
  · exact fast15Shell53Block4
  · exact fast15Shell53Block5
  · exact fast15Shell53Block6
  · exact fast15Shell53Block7
  · exact fast15Shell53Block8
  · exact fast15Shell53Block9
  · exact fast15Shell53Block10
  · exact fast15Shell53Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell54 : weightedShellBall 0 21524 54 = fast15Shells 54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell55 : weightedShellBall 0 21524 55 = fast15Shells 55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell56 : weightedShellBall 0 21524 56 = fast15Shells 56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell57 : weightedShellBall 0 21524 57 = fast15Shells 57 := by decide +kernel

private def fast15Blocks58 : Fin 12 → Ball := ![⟨0,0,20209⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell58Block0 : fourCells 0 21524 58 0 = fast15Blocks58 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell58Block1 : fourCells 0 21524 58 1 = fast15Blocks58 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell58Block2 : fourCells 0 21524 58 2 = fast15Blocks58 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell58Block3 : fourCells 0 21524 58 3 = fast15Blocks58 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell58Block4 : fourCells 0 21524 58 4 = fast15Blocks58 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell58Block5 : fourCells 0 21524 58 5 = fast15Blocks58 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell58Block6 : fourCells 0 21524 58 6 = fast15Blocks58 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell58Block7 : fourCells 0 21524 58 7 = fast15Blocks58 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell58Block8 : fourCells 0 21524 58 8 = fast15Blocks58 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell58Block9 : fourCells 0 21524 58 9 = fast15Blocks58 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell58Block10 : fourCells 0 21524 58 10 = fast15Blocks58 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell58Block11 : fourCells 0 21524 58 11 = fast15Blocks58 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell58 : weightedShellBall 0 21524 58 = fast15Shells 58 := by
  apply shell_from_blocks 0 21524 58 fast15Blocks58 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast15Shell58Block0
  · exact fast15Shell58Block1
  · exact fast15Shell58Block2
  · exact fast15Shell58Block3
  · exact fast15Shell58Block4
  · exact fast15Shell58Block5
  · exact fast15Shell58Block6
  · exact fast15Shell58Block7
  · exact fast15Shell58Block8
  · exact fast15Shell58Block9
  · exact fast15Shell58Block10
  · exact fast15Shell58Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell59 : weightedShellBall 0 21524 59 = fast15Shells 59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shell60 : weightedShellBall 0 21524 60 = fast15Shells 60 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast15Shells_correct : ∀ n : Fin 61, weightedShellBall 0 21524 n.val = fast15Shells n := by
  intro n
  fin_cases n
  · exact fast15Shell0
  · exact fast15Shell1
  · exact fast15Shell2
  · exact fast15Shell3
  · exact fast15Shell4
  · exact fast15Shell5
  · exact fast15Shell6
  · exact fast15Shell7
  · exact fast15Shell8
  · exact fast15Shell9
  · exact fast15Shell10
  · exact fast15Shell11
  · exact fast15Shell12
  · exact fast15Shell13
  · exact fast15Shell14
  · exact fast15Shell15
  · exact fast15Shell16
  · exact fast15Shell17
  · exact fast15Shell18
  · exact fast15Shell19
  · exact fast15Shell20
  · exact fast15Shell21
  · exact fast15Shell22
  · exact fast15Shell23
  · exact fast15Shell24
  · exact fast15Shell25
  · exact fast15Shell26
  · exact fast15Shell27
  · exact fast15Shell28
  · exact fast15Shell29
  · exact fast15Shell30
  · exact fast15Shell31
  · exact fast15Shell32
  · exact fast15Shell33
  · exact fast15Shell34
  · exact fast15Shell35
  · exact fast15Shell36
  · exact fast15Shell37
  · exact fast15Shell38
  · exact fast15Shell39
  · exact fast15Shell40
  · exact fast15Shell41
  · exact fast15Shell42
  · exact fast15Shell43
  · exact fast15Shell44
  · exact fast15Shell45
  · exact fast15Shell46
  · exact fast15Shell47
  · exact fast15Shell48
  · exact fast15Shell49
  · exact fast15Shell50
  · exact fast15Shell51
  · exact fast15Shell52
  · exact fast15Shell53
  · exact fast15Shell54
  · exact fast15Shell55
  · exact fast15Shell56
  · exact fast15Shell57
  · exact fast15Shell58
  · exact fast15Shell59
  · exact fast15Shell60

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private def endpointCert15 : endpointGuard 0 7 true := by
  have h := endpointSum_eq_table 0 21524 fast15Shells fast15Shells_correct
  unfold endpointGuard
  rw [show endpointMilli 0 7 true = 21524 by decide, h]
  decide +kernel

end A263979EndpointRuntime
theorem OMA.solution : OMA.R_oeis_a263979_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H4 := by
  intro i hlo hhi
  have h (b : Bool) : A263979Quadrature.endpointGuard 0 i b := by
    apply (A263979EndpointRuntime.endpointGuard_agrees 0 i b).mp
    have ih : i=6 ∨ i=7 := by
      have e : i.val = 6 ∨ i.val = 7 := by omega
      rcases e with e|e
      · exact Or.inl (Fin.ext e)
      · exact Or.inr (Fin.ext e)
    rcases ih with rfl|rfl <;> cases b
    · exact A263979EndpointRuntime.endpointCert12
    · exact A263979EndpointRuntime.endpointCert13
    · exact A263979EndpointRuntime.endpointCert14
    · exact A263979EndpointRuntime.endpointCert15
  simpa [A263979Hecke.thetaUpper,A263979Hecke.harmonicTheta,
    A263979Hecke.thetaGeneratorTerm,A263979Known.left,A263979Known.right,
    A263979Known.upperMillis] using A263979Quadrature.sign_at 0 i h
