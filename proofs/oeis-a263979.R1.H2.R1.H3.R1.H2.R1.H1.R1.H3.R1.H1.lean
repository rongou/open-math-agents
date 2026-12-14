import OMAReductions.R_oeis_a263979_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1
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

def fast40Shells : Fin 61 → Ball := ![⟨0,0,0⟩,⟨306714681227313416685452596806680870935428396637559465214213622796,836729611000779463118698943283211672512204414808975471746851478228,61490931103700⟩,⟨-320882220570522694435878677154513172585737999045865073962704225536,-171722185848583765732829909036561998873633652055204287189730013440,42617420994560⟩,⟨0,0,0⟩,⟨12216275026769963279688351256168526613153486748687393679498723328,2375617399108547716111307460053274010535817532953762765828653056,25761808646144⟩,⟨2202059312351785917616797063748895261598985110229547465804777624,320415483363277793721384894120716153587206839402609635536946304,179814270931904⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-1073859084528668937198548167778931368240614819318524960309248,-88081177698985699776005874362709380120123705271459312041984,19371549261824⟩,⟨81471424032277600241317196697358534894866440377302139338192,5825534097116480248499972497685210423421982607351645049372,49622025790836⟩,⟨-8785373415001753716621632804347925508273461858971193960960,-556598219208256274624703222652285003359840580850253559808,107496161894912⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨2400583402498515242650450964076143872439703670857148944,113233961033204970600375086738022689426399128868692824,815937935832880⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨372118238074407417930644738816502236832349678469120,13972044131736806757586492295215902639607154475008,15278943502336⟩,⟨-42379656950016240273626117268496393758274079031136,-1489818422538834662959211888703221202119819903272,60759746138448⟩,⟨-1236494539378673218533817436275720756954937735424,-40862195813990211731096358392187677420334391296,39741787206144⟩,⟨0,0,0⟩,⟨5823759782066274518824706719852888229340315648,171843829683602971464880199121029496175755264,82436199415808⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨2208645465719313924634315947365923948584,51397752253999209514935741240892312920,474129590230908⟩,⟨-131265189972732933951720025010726679552,-2930754078168150180120550428971699200,486028774206976⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-3697432719162256506566076920189752,-73592720323769677804241832318520,233671917158240⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-1664382845919223174205936762880,-29883239922673845122889678848,12086037970944⟩,⟨0,0,0⟩,⟨8219367208437333533597358080,138529325548009652906700288,47388871355392⟩,⟨0,0,0⟩,⟨10394723538513997287948288,165073464835907474128896,32555956617216⟩,⟨-411067815749546791326992,-6344712964991021689832,23961483687984⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-91896794573971652608,-1308219132281356288,76457560768512⟩,⟨-1435184833815825792,-19915137706031064,42118320254976⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨21886075359792,-149904625752,224956875045168⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,329256539937388⟩,⟨0,0,494452584215808⟩,⟨0,0,0⟩,⟨0,0,520651974836224⟩,⟨0,0,962261905506120⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,242782360766464⟩,⟨0,0,0⟩,⟨0,0,0⟩]

end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell0 : weightedShellBall 2 1726 0 = fast40Shells 0 := by decide +kernel

private def fast40Blocks1 : Fin 12 → Ball := ![⟨49966112187365887182955815886259021453709120266952563948193568575,21734972066061106204223090336650467936304024081480032960616523414,1530⟩,⟨41726754424677191405918614090253142952367809221576358165394867160,59653407024304046226023092925150820043560080710947678763273577546,2846⟩,⟨5176956820030867873787177650585171350248059679300322366144508521,98699106501424700192289997216552843790309703906437781374432704487,5436⟩,⟨-14908450688384226217823672778978355251467577778929813924034514738,25806560676401173814698617197118719790963379077828207212188767219,5947⟩,⟨-5191863821221548986145056834770698785280428389845002976855810708,3294391292865170493322051805928933522726272118248291798142295701,65770⟩,⟨-90181012432893673632301765229762401429169675722850146370260532,-5650072202123582342731055072847599716424626691728698125389386,380657⟩,⟨-657594915717362189413654184438573242656329547454064430970156,-384717403657002993226311625481519058583943957007608187095155,8457732⟩,⟨-8291247163548822824094644220957314722867839491876944211,-21255180461505074189298251010649984826569862670841503435,40725463⟩,⟨41112040780429281789278730316604349591678764999124,-370104041053780125214964122050845165101189980482794,1909235886⟩,⟨29002548989670895975523740675579880896328,-28324477071204049959006531174673155911080,11277767270⟩,⟨2260282964760383315168743066336,-658215352943783249331650616960,1949147678932⟩,⟨0,0,13410348448456⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell1Block0 : fourCells 2 1726 1 0 = fast40Blocks1 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell1Block1 : fourCells 2 1726 1 1 = fast40Blocks1 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell1Block2 : fourCells 2 1726 1 2 = fast40Blocks1 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell1Block3 : fourCells 2 1726 1 3 = fast40Blocks1 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell1Block4 : fourCells 2 1726 1 4 = fast40Blocks1 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell1Block5 : fourCells 2 1726 1 5 = fast40Blocks1 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell1Block6 : fourCells 2 1726 1 6 = fast40Blocks1 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell1Block7 : fourCells 2 1726 1 7 = fast40Blocks1 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell1Block8 : fourCells 2 1726 1 8 = fast40Blocks1 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell1Block9 : fourCells 2 1726 1 9 = fast40Blocks1 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell1Block10 : fourCells 2 1726 1 10 = fast40Blocks1 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell1Block11 : fourCells 2 1726 1 11 = fast40Blocks1 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell1 : weightedShellBall 2 1726 1 = fast40Shells 1 := by
  apply shell_from_blocks 2 1726 1 fast40Blocks1 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast40Shell1Block0
  · exact fast40Shell1Block1
  · exact fast40Shell1Block2
  · exact fast40Shell1Block3
  · exact fast40Shell1Block4
  · exact fast40Shell1Block5
  · exact fast40Shell1Block6
  · exact fast40Shell1Block7
  · exact fast40Shell1Block8
  · exact fast40Shell1Block9
  · exact fast40Shell1Block10
  · exact fast40Shell1Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast40Blocks2 : Fin 12 → Ball := ![⟨1035850351030284024301268490264312176737645825410042925825012282,345594060463810746585951571629039158861258073298485826759815215,105⟩,⟨205128037371958334142728155274447073318189422764557551153278530,257585482410917191127803313951516755231379988710528133002071215,124⟩,⟨12896908155737312117815753443425385046825373095096470704547740,66700530484648292396495938391274011667033756270152842370361162,813⟩,⟨-422508873649814138754515815652678852819148045652230349022151,904507598499689644124347730218069792232629316522654089823087,4906⟩,⟨-6613328649421765896574127248378593568660623244333657013129,5207513785937792635734606987621265458542299208748703978227,82186⟩,⟨-252072519834768442625061460247583719134359655404740227,-629604356568033037206905135913256347373634161213252,497110⟩,⟨-3639682241609711685133198695583991503369161695510,-1918296575628406964034950083584353026640028071129,21429689⟩,⟨-174067719906161955854611147273922248452,-412690794342728804578373274773952094374,102951405⟩,⟨2365001403909120359978694298,-25902430117480581409949787286,24700104448⟩,⟨0,0,141649229974⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell2Block0 : fourCells 2 1726 2 0 = fast40Blocks2 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell2Block1 : fourCells 2 1726 2 1 = fast40Blocks2 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell2Block2 : fourCells 2 1726 2 2 = fast40Blocks2 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell2Block3 : fourCells 2 1726 2 3 = fast40Blocks2 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell2Block4 : fourCells 2 1726 2 4 = fast40Blocks2 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell2Block5 : fourCells 2 1726 2 5 = fast40Blocks2 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell2Block6 : fourCells 2 1726 2 6 = fast40Blocks2 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell2Block7 : fourCells 2 1726 2 7 = fast40Blocks2 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell2Block8 : fourCells 2 1726 2 8 = fast40Blocks2 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell2Block9 : fourCells 2 1726 2 9 = fast40Blocks2 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell2Block10 : fourCells 2 1726 2 10 = fast40Blocks2 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell2Block11 : fourCells 2 1726 2 11 = fast40Blocks2 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell2 : weightedShellBall 2 1726 2 = fast40Shells 2 := by
  apply shell_from_blocks 2 1726 2 fast40Blocks2 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast40Shell2Block0
  · exact fast40Shell2Block1
  · exact fast40Shell2Block2
  · exact fast40Shell2Block3
  · exact fast40Shell2Block4
  · exact fast40Shell2Block5
  · exact fast40Shell2Block6
  · exact fast40Shell2Block7
  · exact fast40Shell2Block8
  · exact fast40Shell2Block9
  · exact fast40Shell2Block10
  · exact fast40Shell2Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell3 : weightedShellBall 2 1726 3 = fast40Shells 3 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast40Blocks4 : Fin 12 → Ball := ![⟨738001603160015511181850614962497943839678036130879706928286,136907447661969163898663413500264820844459234259026065740234,75⟩,⟨7593827151778597319553039171221488419255646034392756465922,7999680666020887801602075886040445154631275200106651038329,118⟩,⟨26825765181645182774611092108388873231116058782781938662,89048227250856434789541203922954910220475854628059787278,991⟩,⟨-1025063678659511588648928146406610735617511047161984,2589538236842797234502637721463379592112370947444130,6372⟩,⟨-34433442120759235470932638509740271918058532560,29675585581905795786304299834141173086109636694,207913⟩,⟨-4947116298687120762553100192504754311,122327490094872153377308030049910029,1256224⟩,⟨-256800175400295994079250548,-128987560326561925449118910,277438983⟩,⟨0,0,1293465340⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell4Block0 : fourCells 2 1726 4 0 = fast40Blocks4 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell4Block1 : fourCells 2 1726 4 1 = fast40Blocks4 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell4Block2 : fourCells 2 1726 4 2 = fast40Blocks4 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell4Block3 : fourCells 2 1726 4 3 = fast40Blocks4 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell4Block4 : fourCells 2 1726 4 4 = fast40Blocks4 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell4Block5 : fourCells 2 1726 4 5 = fast40Blocks4 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell4Block6 : fourCells 2 1726 4 6 = fast40Blocks4 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell4Block7 : fourCells 2 1726 4 7 = fast40Blocks4 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell4Block8 : fourCells 2 1726 4 8 = fast40Blocks4 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell4Block9 : fourCells 2 1726 4 9 = fast40Blocks4 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell4Block10 : fourCells 2 1726 4 10 = fast40Blocks4 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell4Block11 : fourCells 2 1726 4 11 = fast40Blocks4 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell4 : weightedShellBall 2 1726 4 = fast40Shells 4 := by
  apply shell_from_blocks 2 1726 4 fast40Blocks4 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast40Shell4Block0
  · exact fast40Shell4Block1
  · exact fast40Shell4Block2
  · exact fast40Shell4Block3
  · exact fast40Shell4Block4
  · exact fast40Shell4Block5
  · exact fast40Shell4Block6
  · exact fast40Shell4Block7
  · exact fast40Shell4Block8
  · exact fast40Shell4Block9
  · exact fast40Shell4Block10
  · exact fast40Shell4Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast40Blocks5 : Fin 12 → Ball := ![⟨23367462854647048331475603088777265058006640981618459096662,3354797352765078343025641687671591232868281333403801494002,75⟩,⟨52679884523349190253655221059457386726852076801120444087,52881876607672125910782284609735135346594536302615899056,121⟩,⟨40536989365159637685849346393748498438450474274167907,126047449916181191523769180938084392983890647155111842,1175⟩,⟨-62320258344370259763644119755173583693092642557,162760326426380248579221378647210715670931874267,7694⟩,⟨-93225957463708568443702185238945836557428,81658308082882926924501529685775486655605,373060⟩,⟨-25384383635444985296874575128,756919934786667266649191572,2241329⟩,⟨-2475169448450892,-1231744577396248,1143480360⟩,⟨0,0,766325682⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell5Block0 : fourCells 2 1726 5 0 = fast40Blocks5 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell5Block1 : fourCells 2 1726 5 1 = fast40Blocks5 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell5Block2 : fourCells 2 1726 5 2 = fast40Blocks5 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell5Block3 : fourCells 2 1726 5 3 = fast40Blocks5 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell5Block4 : fourCells 2 1726 5 4 = fast40Blocks5 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell5Block5 : fourCells 2 1726 5 5 = fast40Blocks5 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell5Block6 : fourCells 2 1726 5 6 = fast40Blocks5 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell5Block7 : fourCells 2 1726 5 7 = fast40Blocks5 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell5Block8 : fourCells 2 1726 5 8 = fast40Blocks5 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell5Block9 : fourCells 2 1726 5 9 = fast40Blocks5 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell5Block10 : fourCells 2 1726 5 10 = fast40Blocks5 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell5Block11 : fourCells 2 1726 5 11 = fast40Blocks5 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell5 : weightedShellBall 2 1726 5 = fast40Shells 5 := by
  apply shell_from_blocks 2 1726 5 fast40Blocks5 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast40Shell5Block0
  · exact fast40Shell5Block1
  · exact fast40Shell5Block2
  · exact fast40Shell5Block3
  · exact fast40Shell5Block4
  · exact fast40Shell5Block5
  · exact fast40Shell5Block6
  · exact fast40Shell5Block7
  · exact fast40Shell5Block8
  · exact fast40Shell5Block9
  · exact fast40Shell5Block10
  · exact fast40Shell5Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell6 : weightedShellBall 2 1726 6 = fast40Shells 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell7 : weightedShellBall 2 1726 7 = fast40Shells 7 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast40Blocks8 : Fin 12 → Ball := ![⟨1024089341891964381608284004057076641996036835069806418,83979751684716490123034641539875479593815631548925409,78⟩,⟨22486296539594252710327645396501349083218004323090,21004771624377494759891252103172702318865733688869,135⟩,⟨166015808320782497890566356787760001037990494,473996751898716252776732395177865239699071472,2334⟩,⟨-18732693754139612308365399765222046,51365910408010666220390405747087182,15928⟩,⟨-2364082846511324766090308,2119476758303515405171877,2691249⟩,⟨0,0,15764425⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell8Block0 : fourCells 2 1726 8 0 = fast40Blocks8 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell8Block1 : fourCells 2 1726 8 1 = fast40Blocks8 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell8Block2 : fourCells 2 1726 8 2 = fast40Blocks8 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell8Block3 : fourCells 2 1726 8 3 = fast40Blocks8 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell8Block4 : fourCells 2 1726 8 4 = fast40Blocks8 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell8Block5 : fourCells 2 1726 8 5 = fast40Blocks8 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell8Block6 : fourCells 2 1726 8 6 = fast40Blocks8 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell8Block7 : fourCells 2 1726 8 7 = fast40Blocks8 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell8Block8 : fourCells 2 1726 8 8 = fast40Blocks8 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell8Block9 : fourCells 2 1726 8 9 = fast40Blocks8 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell8Block10 : fourCells 2 1726 8 10 = fast40Blocks8 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell8Block11 : fourCells 2 1726 8 11 = fast40Blocks8 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell8 : weightedShellBall 2 1726 8 = fast40Shells 8 := by
  apply shell_from_blocks 2 1726 8 fast40Blocks8 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast40Shell8Block0
  · exact fast40Shell8Block1
  · exact fast40Shell8Block2
  · exact fast40Shell8Block3
  · exact fast40Shell8Block4
  · exact fast40Shell8Block5
  · exact fast40Shell8Block6
  · exact fast40Shell8Block7
  · exact fast40Shell8Block8
  · exact fast40Shell8Block9
  · exact fast40Shell8Block10
  · exact fast40Shell8Block11

private def fast40Blocks9 : Fin 12 → Ball := ![⟨38325536939061342233408466369297600076510073583607062,2740278817460481962302614303090752057883223687277451,80⟩,⟨177501343064148215051882209665461209894380947980,163722477078528907094936056408868228311928978869,149⟩,⟨275556324170731354142764963218660796975618,775557356534535827082569922618797564138741,3065⟩,⟨-1322122938614583018020601502899,3657569098177852271685949409450,21099⟩,⟨-7269140009571801533,6544256618521106712,5428247⟩,⟨0,0,17890509⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell9Block0 : fourCells 2 1726 9 0 = fast40Blocks9 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell9Block1 : fourCells 2 1726 9 1 = fast40Blocks9 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell9Block2 : fourCells 2 1726 9 2 = fast40Blocks9 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell9Block3 : fourCells 2 1726 9 3 = fast40Blocks9 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell9Block4 : fourCells 2 1726 9 4 = fast40Blocks9 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell9Block5 : fourCells 2 1726 9 5 = fast40Blocks9 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell9Block6 : fourCells 2 1726 9 6 = fast40Blocks9 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell9Block7 : fourCells 2 1726 9 7 = fast40Blocks9 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell9Block8 : fourCells 2 1726 9 8 = fast40Blocks9 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell9Block9 : fourCells 2 1726 9 9 = fast40Blocks9 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell9Block10 : fourCells 2 1726 9 10 = fast40Blocks9 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell9Block11 : fourCells 2 1726 9 11 = fast40Blocks9 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell9 : weightedShellBall 2 1726 9 = fast40Shells 9 := by
  apply shell_from_blocks 2 1726 9 fast40Blocks9 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast40Shell9Block0
  · exact fast40Shell9Block1
  · exact fast40Shell9Block2
  · exact fast40Shell9Block3
  · exact fast40Shell9Block4
  · exact fast40Shell9Block5
  · exact fast40Shell9Block6
  · exact fast40Shell9Block7
  · exact fast40Shell9Block8
  · exact fast40Shell9Block9
  · exact fast40Shell9Block10
  · exact fast40Shell9Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast40Blocks10 : Fin 12 → Ball := ![⟨1459960498609871866350947000344703758075161005549828,92494736253287599639747819443059325382161990715480,82⟩,⟨1421850424122026184191263315032935263616480210,1298535785861387019497289489192415984053481021,150⟩,⟨462986163550139547722246537868288494649,1288619835682302761445510857339104882284,4093⟩,⟨-94791234783093003070159680,264088303609985418892429897,28328⟩,⟨-22667940143522,20475064632146,11097094⟩,⟨0,0,6734070⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell10Block0 : fourCells 2 1726 10 0 = fast40Blocks10 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell10Block1 : fourCells 2 1726 10 1 = fast40Blocks10 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell10Block2 : fourCells 2 1726 10 2 = fast40Blocks10 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell10Block3 : fourCells 2 1726 10 3 = fast40Blocks10 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell10Block4 : fourCells 2 1726 10 4 = fast40Blocks10 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell10Block5 : fourCells 2 1726 10 5 = fast40Blocks10 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell10Block6 : fourCells 2 1726 10 6 = fast40Blocks10 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell10Block7 : fourCells 2 1726 10 7 = fast40Blocks10 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell10Block8 : fourCells 2 1726 10 8 = fast40Blocks10 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell10Block9 : fourCells 2 1726 10 9 = fast40Blocks10 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell10Block10 : fourCells 2 1726 10 10 = fast40Blocks10 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell10Block11 : fourCells 2 1726 10 11 = fast40Blocks10 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell10 : weightedShellBall 2 1726 10 = fast40Shells 10 := by
  apply shell_from_blocks 2 1726 10 fast40Blocks10 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast40Shell10Block0
  · exact fast40Shell10Block1
  · exact fast40Shell10Block2
  · exact fast40Shell10Block3
  · exact fast40Shell10Block4
  · exact fast40Shell10Block5
  · exact fast40Shell10Block6
  · exact fast40Shell10Block7
  · exact fast40Shell10Block8
  · exact fast40Shell10Block9
  · exact fast40Shell10Block10
  · exact fast40Shell10Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell11 : weightedShellBall 2 1726 11 = fast40Shells 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell12 : weightedShellBall 2 1726 12 = fast40Shells 12 := by decide +kernel

private def fast40Blocks13 : Fin 12 → Ball := ![⟨86835676108999241710319296625623920948642865525,4095981823202945605620324140731837972277615637,89⟩,⟨777666473080863064694828237542629014139,696147472895199462692568748503020415545,185⟩,⟨2316383607051122930757399769910,6304606148859166446911395877484,10468⟩,⟨-37310416790676,105467805123817,72773⟩,⟨0,0,29431195⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell13Block0 : fourCells 2 1726 13 0 = fast40Blocks13 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell13Block1 : fourCells 2 1726 13 1 = fast40Blocks13 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell13Block2 : fourCells 2 1726 13 2 = fast40Blocks13 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell13Block3 : fourCells 2 1726 13 3 = fast40Blocks13 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell13Block4 : fourCells 2 1726 13 4 = fast40Blocks13 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell13Block5 : fourCells 2 1726 13 5 = fast40Blocks13 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell13Block6 : fourCells 2 1726 13 6 = fast40Blocks13 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell13Block7 : fourCells 2 1726 13 7 = fast40Blocks13 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell13Block8 : fourCells 2 1726 13 8 = fast40Blocks13 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell13Block9 : fourCells 2 1726 13 9 = fast40Blocks13 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell13Block10 : fourCells 2 1726 13 10 = fast40Blocks13 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell13Block11 : fourCells 2 1726 13 11 = fast40Blocks13 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell13 : weightedShellBall 2 1726 13 = fast40Shells 13 := by
  apply shell_from_blocks 2 1726 13 fast40Blocks13 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast40Shell13Block0
  · exact fast40Shell13Block1
  · exact fast40Shell13Block2
  · exact fast40Shell13Block3
  · exact fast40Shell13Block4
  · exact fast40Shell13Block5
  · exact fast40Shell13Block6
  · exact fast40Shell13Block7
  · exact fast40Shell13Block8
  · exact fast40Shell13Block9
  · exact fast40Shell13Block10
  · exact fast40Shell13Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell14 : weightedShellBall 2 1726 14 = fast40Shells 14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell15 : weightedShellBall 2 1726 15 = fast40Shells 15 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast40Blocks16 : Fin 12 → Ball := ![⟨5544993848264819512916171367422698107755787,208199681414371170036369396262908798628174,100⟩,⟨452503699853801964218829565790343,400192205010186565169921974573036,244⟩,⟨12241828735829285325200,32874563500744359878187,28750⟩,⟨0,0,198580⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell16Block0 : fourCells 2 1726 16 0 = fast40Blocks16 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell16Block1 : fourCells 2 1726 16 1 = fast40Blocks16 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell16Block2 : fourCells 2 1726 16 2 = fast40Blocks16 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell16Block3 : fourCells 2 1726 16 3 = fast40Blocks16 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell16Block4 : fourCells 2 1726 16 4 = fast40Blocks16 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell16Block5 : fourCells 2 1726 16 5 = fast40Blocks16 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell16Block6 : fourCells 2 1726 16 6 = fast40Blocks16 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell16Block7 : fourCells 2 1726 16 7 = fast40Blocks16 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell16Block8 : fourCells 2 1726 16 8 = fast40Blocks16 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell16Block9 : fourCells 2 1726 16 9 = fast40Blocks16 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell16Block10 : fourCells 2 1726 16 10 = fast40Blocks16 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell16Block11 : fourCells 2 1726 16 11 = fast40Blocks16 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell16 : weightedShellBall 2 1726 16 = fast40Shells 16 := by
  apply shell_from_blocks 2 1726 16 fast40Blocks16 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast40Shell16Block0
  · exact fast40Shell16Block1
  · exact fast40Shell16Block2
  · exact fast40Shell16Block3
  · exact fast40Shell16Block4
  · exact fast40Shell16Block5
  · exact fast40Shell16Block6
  · exact fast40Shell16Block7
  · exact fast40Shell16Block8
  · exact fast40Shell16Block9
  · exact fast40Shell16Block10
  · exact fast40Shell16Block11

private def fast40Blocks17 : Fin 12 → Ball := ![⟨224017459026540580157669088714336553887665,7875130695014250850019956997979684388016,106⟩,⟨3813937548934975665017098387963,3362789585745850096788390654745,271⟩,⟨21508415917142084840,57565584957973608050,40692⟩,⟨0,0,280105⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell17Block0 : fourCells 2 1726 17 0 = fast40Blocks17 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell17Block1 : fourCells 2 1726 17 1 = fast40Blocks17 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell17Block2 : fourCells 2 1726 17 2 = fast40Blocks17 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell17Block3 : fourCells 2 1726 17 3 = fast40Blocks17 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell17Block4 : fourCells 2 1726 17 4 = fast40Blocks17 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell17Block5 : fourCells 2 1726 17 5 = fast40Blocks17 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell17Block6 : fourCells 2 1726 17 6 = fast40Blocks17 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell17Block7 : fourCells 2 1726 17 7 = fast40Blocks17 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell17Block8 : fourCells 2 1726 17 8 = fast40Blocks17 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell17Block9 : fourCells 2 1726 17 9 = fast40Blocks17 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell17Block10 : fourCells 2 1726 17 10 = fast40Blocks17 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell17Block11 : fourCells 2 1726 17 11 = fast40Blocks17 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell17 : weightedShellBall 2 1726 17 = fast40Shells 17 := by
  apply shell_from_blocks 2 1726 17 fast40Blocks17 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast40Shell17Block0
  · exact fast40Shell17Block1
  · exact fast40Shell17Block2
  · exact fast40Shell17Block3
  · exact fast40Shell17Block4
  · exact fast40Shell17Block5
  · exact fast40Shell17Block6
  · exact fast40Shell17Block7
  · exact fast40Shell17Block8
  · exact fast40Shell17Block9
  · exact fast40Shell17Block10
  · exact fast40Shell17Block11

private def fast40Blocks18 : Fin 12 → Ball := ![⟨9088603992598977907768222882585721365868,300349337712595585095719730028644007096,111⟩,⟨32268570952282700122613577548,28375218012323065979225385171,303⟩,⟨37921560312388753,101193577960671509,57834⟩,⟨0,0,233866⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell18Block0 : fourCells 2 1726 18 0 = fast40Blocks18 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell18Block1 : fourCells 2 1726 18 1 = fast40Blocks18 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell18Block2 : fourCells 2 1726 18 2 = fast40Blocks18 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell18Block3 : fourCells 2 1726 18 3 = fast40Blocks18 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell18Block4 : fourCells 2 1726 18 4 = fast40Blocks18 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell18Block5 : fourCells 2 1726 18 5 = fast40Blocks18 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell18Block6 : fourCells 2 1726 18 6 = fast40Blocks18 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell18Block7 : fourCells 2 1726 18 7 = fast40Blocks18 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell18Block8 : fourCells 2 1726 18 8 = fast40Blocks18 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell18Block9 : fourCells 2 1726 18 9 = fast40Blocks18 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell18Block10 : fourCells 2 1726 18 10 = fast40Blocks18 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell18Block11 : fourCells 2 1726 18 11 = fast40Blocks18 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell18 : weightedShellBall 2 1726 18 = fast40Shells 18 := by
  apply shell_from_blocks 2 1726 18 fast40Blocks18 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast40Shell18Block0
  · exact fast40Shell18Block1
  · exact fast40Shell18Block2
  · exact fast40Shell18Block3
  · exact fast40Shell18Block4
  · exact fast40Shell18Block5
  · exact fast40Shell18Block6
  · exact fast40Shell18Block7
  · exact fast40Shell18Block8
  · exact fast40Shell18Block9
  · exact fast40Shell18Block10
  · exact fast40Shell18Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell19 : weightedShellBall 2 1726 19 = fast40Shells 19 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast40Blocks20 : Fin 12 → Ball := ![⟨15121844986847025564938267229263741741,446205862132608643375007139693369668,127⟩,⟨2332603693551804626961986,2041889523965331884511287,384⟩,⟨118948827035,315833126786,118047⟩,⟨0,0,95494⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell20Block0 : fourCells 2 1726 20 0 = fast40Blocks20 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell20Block1 : fourCells 2 1726 20 1 = fast40Blocks20 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell20Block2 : fourCells 2 1726 20 2 = fast40Blocks20 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell20Block3 : fourCells 2 1726 20 3 = fast40Blocks20 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell20Block4 : fourCells 2 1726 20 4 = fast40Blocks20 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell20Block5 : fourCells 2 1726 20 5 = fast40Blocks20 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell20Block6 : fourCells 2 1726 20 6 = fast40Blocks20 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell20Block7 : fourCells 2 1726 20 7 = fast40Blocks20 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell20Block8 : fourCells 2 1726 20 8 = fast40Blocks20 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell20Block9 : fourCells 2 1726 20 9 = fast40Blocks20 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell20Block10 : fourCells 2 1726 20 10 = fast40Blocks20 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell20Block11 : fourCells 2 1726 20 11 = fast40Blocks20 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell20 : weightedShellBall 2 1726 20 = fast40Shells 20 := by
  apply shell_from_blocks 2 1726 20 fast40Blocks20 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast40Shell20Block0
  · exact fast40Shell20Block1
  · exact fast40Shell20Block2
  · exact fast40Shell20Block3
  · exact fast40Shell20Block4
  · exact fast40Shell20Block5
  · exact fast40Shell20Block6
  · exact fast40Shell20Block7
  · exact fast40Shell20Block8
  · exact fast40Shell20Block9
  · exact fast40Shell20Block10
  · exact fast40Shell20Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell21 : weightedShellBall 2 1726 21 = fast40Shells 21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell22 : weightedShellBall 2 1726 22 = fast40Shells 22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell23 : weightedShellBall 2 1726 23 = fast40Shells 23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell24 : weightedShellBall 2 1726 24 = fast40Shells 24 := by decide +kernel

private def fast40Blocks25 : Fin 12 → Ball := ![⟨1790456370491551879753269765332,41666004970221992958135380660,203⟩,⟨108244797362554,93994649226270,765⟩,⟨0,0,383389⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell25Block0 : fourCells 2 1726 25 0 = fast40Blocks25 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell25Block1 : fourCells 2 1726 25 1 = fast40Blocks25 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell25Block2 : fourCells 2 1726 25 2 = fast40Blocks25 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell25Block3 : fourCells 2 1726 25 3 = fast40Blocks25 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell25Block4 : fourCells 2 1726 25 4 = fast40Blocks25 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell25Block5 : fourCells 2 1726 25 5 = fast40Blocks25 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell25Block6 : fourCells 2 1726 25 6 = fast40Blocks25 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell25Block7 : fourCells 2 1726 25 7 = fast40Blocks25 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell25Block8 : fourCells 2 1726 25 8 = fast40Blocks25 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell25Block9 : fourCells 2 1726 25 9 = fast40Blocks25 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell25Block10 : fourCells 2 1726 25 10 = fast40Blocks25 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell25Block11 : fourCells 2 1726 25 11 = fast40Blocks25 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell25 : weightedShellBall 2 1726 25 = fast40Shells 25 := by
  apply shell_from_blocks 2 1726 25 fast40Blocks25 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast40Shell25Block0
  · exact fast40Shell25Block1
  · exact fast40Shell25Block2
  · exact fast40Shell25Block3
  · exact fast40Shell25Block4
  · exact fast40Shell25Block5
  · exact fast40Shell25Block6
  · exact fast40Shell25Block7
  · exact fast40Shell25Block8
  · exact fast40Shell25Block9
  · exact fast40Shell25Block10
  · exact fast40Shell25Block11

private def fast40Blocks26 : Fin 12 → Ball := ![⟨74190960277845415191475708396,1656459411993944255786112251,227⟩,⟨933767965310,809846559099,886⟩,⟨0,0,273590⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell26Block0 : fourCells 2 1726 26 0 = fast40Blocks26 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell26Block1 : fourCells 2 1726 26 1 = fast40Blocks26 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell26Block2 : fourCells 2 1726 26 2 = fast40Blocks26 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell26Block3 : fourCells 2 1726 26 3 = fast40Blocks26 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell26Block4 : fourCells 2 1726 26 4 = fast40Blocks26 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell26Block5 : fourCells 2 1726 26 5 = fast40Blocks26 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell26Block6 : fourCells 2 1726 26 6 = fast40Blocks26 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell26Block7 : fourCells 2 1726 26 7 = fast40Blocks26 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell26Block8 : fourCells 2 1726 26 8 = fast40Blocks26 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell26Block9 : fourCells 2 1726 26 9 = fast40Blocks26 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell26Block10 : fourCells 2 1726 26 10 = fast40Blocks26 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell26Block11 : fourCells 2 1726 26 11 = fast40Blocks26 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell26 : weightedShellBall 2 1726 26 = fast40Shells 26 := by
  apply shell_from_blocks 2 1726 26 fast40Blocks26 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast40Shell26Block0
  · exact fast40Shell26Block1
  · exact fast40Shell26Block2
  · exact fast40Shell26Block3
  · exact fast40Shell26Block4
  · exact fast40Shell26Block5
  · exact fast40Shell26Block6
  · exact fast40Shell26Block7
  · exact fast40Shell26Block8
  · exact fast40Shell26Block9
  · exact fast40Shell26Block10
  · exact fast40Shell26Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell27 : weightedShellBall 2 1726 27 = fast40Shells 27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell28 : weightedShellBall 2 1726 28 = fast40Shells 28 := by decide +kernel

private def fast40Blocks29 : Fin 12 → Ball := ![⟨5329563362228423580576131,106078215820287406999078,332⟩,⟨604830,522907,1415⟩,⟨0,0,335073⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell29Block0 : fourCells 2 1726 29 0 = fast40Blocks29 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell29Block1 : fourCells 2 1726 29 1 = fast40Blocks29 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell29Block2 : fourCells 2 1726 29 2 = fast40Blocks29 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell29Block3 : fourCells 2 1726 29 3 = fast40Blocks29 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell29Block4 : fourCells 2 1726 29 4 = fast40Blocks29 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell29Block5 : fourCells 2 1726 29 5 = fast40Blocks29 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell29Block6 : fourCells 2 1726 29 6 = fast40Blocks29 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell29Block7 : fourCells 2 1726 29 7 = fast40Blocks29 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell29Block8 : fourCells 2 1726 29 8 = fast40Blocks29 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell29Block9 : fourCells 2 1726 29 9 = fast40Blocks29 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell29Block10 : fourCells 2 1726 29 10 = fast40Blocks29 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell29Block11 : fourCells 2 1726 29 11 = fast40Blocks29 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell29 : weightedShellBall 2 1726 29 = fast40Shells 29 := by
  apply shell_from_blocks 2 1726 29 fast40Blocks29 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast40Shell29Block0
  · exact fast40Shell29Block1
  · exact fast40Shell29Block2
  · exact fast40Shell29Block3
  · exact fast40Shell29Block4
  · exact fast40Shell29Block5
  · exact fast40Shell29Block6
  · exact fast40Shell29Block7
  · exact fast40Shell29Block8
  · exact fast40Shell29Block9
  · exact fast40Shell29Block10
  · exact fast40Shell29Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell30 : weightedShellBall 2 1726 30 = fast40Shells 30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell31 : weightedShellBall 2 1726 31 = fast40Shells 31 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast40Blocks32 : Fin 12 → Ball := ![⟨387519329301832051530,6957733985659164638,509⟩,⟨0,0,2305⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell32Block0 : fourCells 2 1726 32 0 = fast40Blocks32 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell32Block1 : fourCells 2 1726 32 1 = fast40Blocks32 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell32Block2 : fourCells 2 1726 32 2 = fast40Blocks32 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell32Block3 : fourCells 2 1726 32 3 = fast40Blocks32 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell32Block4 : fourCells 2 1726 32 4 = fast40Blocks32 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell32Block5 : fourCells 2 1726 32 5 = fast40Blocks32 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell32Block6 : fourCells 2 1726 32 6 = fast40Blocks32 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell32Block7 : fourCells 2 1726 32 7 = fast40Blocks32 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell32Block8 : fourCells 2 1726 32 8 = fast40Blocks32 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell32Block9 : fourCells 2 1726 32 9 = fast40Blocks32 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell32Block10 : fourCells 2 1726 32 10 = fast40Blocks32 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell32Block11 : fourCells 2 1726 32 11 = fast40Blocks32 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell32 : weightedShellBall 2 1726 32 = fast40Shells 32 := by
  apply shell_from_blocks 2 1726 32 fast40Blocks32 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast40Shell32Block0
  · exact fast40Shell32Block1
  · exact fast40Shell32Block2
  · exact fast40Shell32Block3
  · exact fast40Shell32Block4
  · exact fast40Shell32Block5
  · exact fast40Shell32Block6
  · exact fast40Shell32Block7
  · exact fast40Shell32Block8
  · exact fast40Shell32Block9
  · exact fast40Shell32Block10
  · exact fast40Shell32Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell33 : weightedShellBall 2 1726 33 = fast40Shells 33 := by decide +kernel

private def fast40Blocks34 : Fin 12 → Ball := ![⟨678864094748339860,11441584589104521,690⟩,⟨0,0,3224⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell34Block0 : fourCells 2 1726 34 0 = fast40Blocks34 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell34Block1 : fourCells 2 1726 34 1 = fast40Blocks34 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell34Block2 : fourCells 2 1726 34 2 = fast40Blocks34 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell34Block3 : fourCells 2 1726 34 3 = fast40Blocks34 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell34Block4 : fourCells 2 1726 34 4 = fast40Blocks34 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell34Block5 : fourCells 2 1726 34 5 = fast40Blocks34 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell34Block6 : fourCells 2 1726 34 6 = fast40Blocks34 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell34Block7 : fourCells 2 1726 34 7 = fast40Blocks34 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell34Block8 : fourCells 2 1726 34 8 = fast40Blocks34 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell34Block9 : fourCells 2 1726 34 9 = fast40Blocks34 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell34Block10 : fourCells 2 1726 34 10 = fast40Blocks34 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell34Block11 : fourCells 2 1726 34 11 = fast40Blocks34 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell34 : weightedShellBall 2 1726 34 = fast40Shells 34 := by
  apply shell_from_blocks 2 1726 34 fast40Blocks34 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast40Shell34Block0
  · exact fast40Shell34Block1
  · exact fast40Shell34Block2
  · exact fast40Shell34Block3
  · exact fast40Shell34Block4
  · exact fast40Shell34Block5
  · exact fast40Shell34Block6
  · exact fast40Shell34Block7
  · exact fast40Shell34Block8
  · exact fast40Shell34Block9
  · exact fast40Shell34Block10
  · exact fast40Shell34Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell35 : weightedShellBall 2 1726 35 = fast40Shells 35 := by decide +kernel

private def fast40Blocks36 : Fin 12 → Ball := ![⟨1193817517558402,18958425712334,950⟩,⟨0,0,2789⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell36Block0 : fourCells 2 1726 36 0 = fast40Blocks36 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell36Block1 : fourCells 2 1726 36 1 = fast40Blocks36 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell36Block2 : fourCells 2 1726 36 2 = fast40Blocks36 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell36Block3 : fourCells 2 1726 36 3 = fast40Blocks36 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell36Block4 : fourCells 2 1726 36 4 = fast40Blocks36 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell36Block5 : fourCells 2 1726 36 5 = fast40Blocks36 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell36Block6 : fourCells 2 1726 36 6 = fast40Blocks36 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell36Block7 : fourCells 2 1726 36 7 = fast40Blocks36 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell36Block8 : fourCells 2 1726 36 8 = fast40Blocks36 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell36Block9 : fourCells 2 1726 36 9 = fast40Blocks36 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell36Block10 : fourCells 2 1726 36 10 = fast40Blocks36 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell36Block11 : fourCells 2 1726 36 11 = fast40Blocks36 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell36 : weightedShellBall 2 1726 36 = fast40Shells 36 := by
  apply shell_from_blocks 2 1726 36 fast40Blocks36 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast40Shell36Block0
  · exact fast40Shell36Block1
  · exact fast40Shell36Block2
  · exact fast40Shell36Block3
  · exact fast40Shell36Block4
  · exact fast40Shell36Block5
  · exact fast40Shell36Block6
  · exact fast40Shell36Block7
  · exact fast40Shell36Block8
  · exact fast40Shell36Block9
  · exact fast40Shell36Block10
  · exact fast40Shell36Block11

private def fast40Blocks37 : Fin 12 → Ball := ![⟨50127954231086,773710489931,1122⟩,⟨0,0,1800⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell37Block0 : fourCells 2 1726 37 0 = fast40Blocks37 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell37Block1 : fourCells 2 1726 37 1 = fast40Blocks37 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell37Block2 : fourCells 2 1726 37 2 = fast40Blocks37 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell37Block3 : fourCells 2 1726 37 3 = fast40Blocks37 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell37Block4 : fourCells 2 1726 37 4 = fast40Blocks37 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell37Block5 : fourCells 2 1726 37 5 = fast40Blocks37 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell37Block6 : fourCells 2 1726 37 6 = fast40Blocks37 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell37Block7 : fourCells 2 1726 37 7 = fast40Blocks37 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell37Block8 : fourCells 2 1726 37 8 = fast40Blocks37 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell37Block9 : fourCells 2 1726 37 9 = fast40Blocks37 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell37Block10 : fourCells 2 1726 37 10 = fast40Blocks37 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell37Block11 : fourCells 2 1726 37 11 = fast40Blocks37 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell37 : weightedShellBall 2 1726 37 = fast40Shells 37 := by
  apply shell_from_blocks 2 1726 37 fast40Blocks37 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast40Shell37Block0
  · exact fast40Shell37Block1
  · exact fast40Shell37Block2
  · exact fast40Shell37Block3
  · exact fast40Shell37Block4
  · exact fast40Shell37Block5
  · exact fast40Shell37Block6
  · exact fast40Shell37Block7
  · exact fast40Shell37Block8
  · exact fast40Shell37Block9
  · exact fast40Shell37Block10
  · exact fast40Shell37Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell38 : weightedShellBall 2 1726 38 = fast40Shells 38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell39 : weightedShellBall 2 1726 39 = fast40Shells 39 := by decide +kernel

private def fast40Blocks40 : Fin 12 → Ball := ![⟨3728393293,53076448,1863⟩,⟨0,0,1239⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell40Block0 : fourCells 2 1726 40 0 = fast40Blocks40 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell40Block1 : fourCells 2 1726 40 1 = fast40Blocks40 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell40Block2 : fourCells 2 1726 40 2 = fast40Blocks40 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell40Block3 : fourCells 2 1726 40 3 = fast40Blocks40 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell40Block4 : fourCells 2 1726 40 4 = fast40Blocks40 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell40Block5 : fourCells 2 1726 40 5 = fast40Blocks40 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell40Block6 : fourCells 2 1726 40 6 = fast40Blocks40 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell40Block7 : fourCells 2 1726 40 7 = fast40Blocks40 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell40Block8 : fourCells 2 1726 40 8 = fast40Blocks40 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell40Block9 : fourCells 2 1726 40 9 = fast40Blocks40 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell40Block10 : fourCells 2 1726 40 10 = fast40Blocks40 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell40Block11 : fourCells 2 1726 40 11 = fast40Blocks40 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell40 : weightedShellBall 2 1726 40 = fast40Shells 40 := by
  apply shell_from_blocks 2 1726 40 fast40Blocks40 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast40Shell40Block0
  · exact fast40Shell40Block1
  · exact fast40Shell40Block2
  · exact fast40Shell40Block3
  · exact fast40Shell40Block4
  · exact fast40Shell40Block5
  · exact fast40Shell40Block6
  · exact fast40Shell40Block7
  · exact fast40Shell40Block8
  · exact fast40Shell40Block9
  · exact fast40Shell40Block10
  · exact fast40Shell40Block11

private def fast40Blocks41 : Fin 12 → Ball := ![⟨157017936,2178837,2220⟩,⟨0,0,2388⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell41Block0 : fourCells 2 1726 41 0 = fast40Blocks41 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell41Block1 : fourCells 2 1726 41 1 = fast40Blocks41 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell41Block2 : fourCells 2 1726 41 2 = fast40Blocks41 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell41Block3 : fourCells 2 1726 41 3 = fast40Blocks41 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell41Block4 : fourCells 2 1726 41 4 = fast40Blocks41 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell41Block5 : fourCells 2 1726 41 5 = fast40Blocks41 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell41Block6 : fourCells 2 1726 41 6 = fast40Blocks41 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell41Block7 : fourCells 2 1726 41 7 = fast40Blocks41 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell41Block8 : fourCells 2 1726 41 8 = fast40Blocks41 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell41Block9 : fourCells 2 1726 41 9 = fast40Blocks41 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell41Block10 : fourCells 2 1726 41 10 = fast40Blocks41 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell41Block11 : fourCells 2 1726 41 11 = fast40Blocks41 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell41 : weightedShellBall 2 1726 41 = fast40Shells 41 := by
  apply shell_from_blocks 2 1726 41 fast40Blocks41 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast40Shell41Block0
  · exact fast40Shell41Block1
  · exact fast40Shell41Block2
  · exact fast40Shell41Block3
  · exact fast40Shell41Block4
  · exact fast40Shell41Block5
  · exact fast40Shell41Block6
  · exact fast40Shell41Block7
  · exact fast40Shell41Block8
  · exact fast40Shell41Block9
  · exact fast40Shell41Block10
  · exact fast40Shell41Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell42 : weightedShellBall 2 1726 42 = fast40Shells 42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell43 : weightedShellBall 2 1726 43 = fast40Shells 43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell44 : weightedShellBall 2 1726 44 = fast40Shells 44 := by decide +kernel

private def fast40Blocks45 : Fin 12 → Ball := ![⟨438,-3,4502⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell45Block0 : fourCells 2 1726 45 0 = fast40Blocks45 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell45Block1 : fourCells 2 1726 45 1 = fast40Blocks45 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell45Block2 : fourCells 2 1726 45 2 = fast40Blocks45 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell45Block3 : fourCells 2 1726 45 3 = fast40Blocks45 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell45Block4 : fourCells 2 1726 45 4 = fast40Blocks45 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell45Block5 : fourCells 2 1726 45 5 = fast40Blocks45 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell45Block6 : fourCells 2 1726 45 6 = fast40Blocks45 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell45Block7 : fourCells 2 1726 45 7 = fast40Blocks45 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell45Block8 : fourCells 2 1726 45 8 = fast40Blocks45 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell45Block9 : fourCells 2 1726 45 9 = fast40Blocks45 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell45Block10 : fourCells 2 1726 45 10 = fast40Blocks45 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell45Block11 : fourCells 2 1726 45 11 = fast40Blocks45 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell45 : weightedShellBall 2 1726 45 = fast40Shells 45 := by
  apply shell_from_blocks 2 1726 45 fast40Blocks45 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast40Shell45Block0
  · exact fast40Shell45Block1
  · exact fast40Shell45Block2
  · exact fast40Shell45Block3
  · exact fast40Shell45Block4
  · exact fast40Shell45Block5
  · exact fast40Shell45Block6
  · exact fast40Shell45Block7
  · exact fast40Shell45Block8
  · exact fast40Shell45Block9
  · exact fast40Shell45Block10
  · exact fast40Shell45Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell46 : weightedShellBall 2 1726 46 = fast40Shells 46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell47 : weightedShellBall 2 1726 47 = fast40Shells 47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell48 : weightedShellBall 2 1726 48 = fast40Shells 48 := by decide +kernel

private def fast40Blocks49 : Fin 12 → Ball := ![⟨0,0,5947⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell49Block0 : fourCells 2 1726 49 0 = fast40Blocks49 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell49Block1 : fourCells 2 1726 49 1 = fast40Blocks49 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell49Block2 : fourCells 2 1726 49 2 = fast40Blocks49 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell49Block3 : fourCells 2 1726 49 3 = fast40Blocks49 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell49Block4 : fourCells 2 1726 49 4 = fast40Blocks49 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell49Block5 : fourCells 2 1726 49 5 = fast40Blocks49 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell49Block6 : fourCells 2 1726 49 6 = fast40Blocks49 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell49Block7 : fourCells 2 1726 49 7 = fast40Blocks49 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell49Block8 : fourCells 2 1726 49 8 = fast40Blocks49 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell49Block9 : fourCells 2 1726 49 9 = fast40Blocks49 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell49Block10 : fourCells 2 1726 49 10 = fast40Blocks49 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell49Block11 : fourCells 2 1726 49 11 = fast40Blocks49 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell49 : weightedShellBall 2 1726 49 = fast40Shells 49 := by
  apply shell_from_blocks 2 1726 49 fast40Blocks49 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast40Shell49Block0
  · exact fast40Shell49Block1
  · exact fast40Shell49Block2
  · exact fast40Shell49Block3
  · exact fast40Shell49Block4
  · exact fast40Shell49Block5
  · exact fast40Shell49Block6
  · exact fast40Shell49Block7
  · exact fast40Shell49Block8
  · exact fast40Shell49Block9
  · exact fast40Shell49Block10
  · exact fast40Shell49Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast40Blocks50 : Fin 12 → Ball := ![⟨0,0,6263⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell50Block0 : fourCells 2 1726 50 0 = fast40Blocks50 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell50Block1 : fourCells 2 1726 50 1 = fast40Blocks50 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell50Block2 : fourCells 2 1726 50 2 = fast40Blocks50 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell50Block3 : fourCells 2 1726 50 3 = fast40Blocks50 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell50Block4 : fourCells 2 1726 50 4 = fast40Blocks50 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell50Block5 : fourCells 2 1726 50 5 = fast40Blocks50 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell50Block6 : fourCells 2 1726 50 6 = fast40Blocks50 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell50Block7 : fourCells 2 1726 50 7 = fast40Blocks50 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell50Block8 : fourCells 2 1726 50 8 = fast40Blocks50 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell50Block9 : fourCells 2 1726 50 9 = fast40Blocks50 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell50Block10 : fourCells 2 1726 50 10 = fast40Blocks50 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell50Block11 : fourCells 2 1726 50 11 = fast40Blocks50 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell50 : weightedShellBall 2 1726 50 = fast40Shells 50 := by
  apply shell_from_blocks 2 1726 50 fast40Blocks50 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast40Shell50Block0
  · exact fast40Shell50Block1
  · exact fast40Shell50Block2
  · exact fast40Shell50Block3
  · exact fast40Shell50Block4
  · exact fast40Shell50Block5
  · exact fast40Shell50Block6
  · exact fast40Shell50Block7
  · exact fast40Shell50Block8
  · exact fast40Shell50Block9
  · exact fast40Shell50Block10
  · exact fast40Shell50Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell51 : weightedShellBall 2 1726 51 = fast40Shells 51 := by decide +kernel

private def fast40Blocks52 : Fin 12 → Ball := ![⟨0,0,4598⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell52Block0 : fourCells 2 1726 52 0 = fast40Blocks52 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell52Block1 : fourCells 2 1726 52 1 = fast40Blocks52 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell52Block2 : fourCells 2 1726 52 2 = fast40Blocks52 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell52Block3 : fourCells 2 1726 52 3 = fast40Blocks52 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell52Block4 : fourCells 2 1726 52 4 = fast40Blocks52 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell52Block5 : fourCells 2 1726 52 5 = fast40Blocks52 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell52Block6 : fourCells 2 1726 52 6 = fast40Blocks52 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell52Block7 : fourCells 2 1726 52 7 = fast40Blocks52 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell52Block8 : fourCells 2 1726 52 8 = fast40Blocks52 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell52Block9 : fourCells 2 1726 52 9 = fast40Blocks52 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell52Block10 : fourCells 2 1726 52 10 = fast40Blocks52 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell52Block11 : fourCells 2 1726 52 11 = fast40Blocks52 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell52 : weightedShellBall 2 1726 52 = fast40Shells 52 := by
  apply shell_from_blocks 2 1726 52 fast40Blocks52 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast40Shell52Block0
  · exact fast40Shell52Block1
  · exact fast40Shell52Block2
  · exact fast40Shell52Block3
  · exact fast40Shell52Block4
  · exact fast40Shell52Block5
  · exact fast40Shell52Block6
  · exact fast40Shell52Block7
  · exact fast40Shell52Block8
  · exact fast40Shell52Block9
  · exact fast40Shell52Block10
  · exact fast40Shell52Block11

private def fast40Blocks53 : Fin 12 → Ball := ![⟨0,0,5535⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell53Block0 : fourCells 2 1726 53 0 = fast40Blocks53 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell53Block1 : fourCells 2 1726 53 1 = fast40Blocks53 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell53Block2 : fourCells 2 1726 53 2 = fast40Blocks53 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell53Block3 : fourCells 2 1726 53 3 = fast40Blocks53 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell53Block4 : fourCells 2 1726 53 4 = fast40Blocks53 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell53Block5 : fourCells 2 1726 53 5 = fast40Blocks53 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell53Block6 : fourCells 2 1726 53 6 = fast40Blocks53 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell53Block7 : fourCells 2 1726 53 7 = fast40Blocks53 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell53Block8 : fourCells 2 1726 53 8 = fast40Blocks53 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell53Block9 : fourCells 2 1726 53 9 = fast40Blocks53 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell53Block10 : fourCells 2 1726 53 10 = fast40Blocks53 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell53Block11 : fourCells 2 1726 53 11 = fast40Blocks53 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell53 : weightedShellBall 2 1726 53 = fast40Shells 53 := by
  apply shell_from_blocks 2 1726 53 fast40Blocks53 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast40Shell53Block0
  · exact fast40Shell53Block1
  · exact fast40Shell53Block2
  · exact fast40Shell53Block3
  · exact fast40Shell53Block4
  · exact fast40Shell53Block5
  · exact fast40Shell53Block6
  · exact fast40Shell53Block7
  · exact fast40Shell53Block8
  · exact fast40Shell53Block9
  · exact fast40Shell53Block10
  · exact fast40Shell53Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell54 : weightedShellBall 2 1726 54 = fast40Shells 54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell55 : weightedShellBall 2 1726 55 = fast40Shells 55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell56 : weightedShellBall 2 1726 56 = fast40Shells 56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell57 : weightedShellBall 2 1726 57 = fast40Shells 57 := by decide +kernel

private def fast40Blocks58 : Fin 12 → Ball := ![⟨0,0,5468⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell58Block0 : fourCells 2 1726 58 0 = fast40Blocks58 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell58Block1 : fourCells 2 1726 58 1 = fast40Blocks58 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell58Block2 : fourCells 2 1726 58 2 = fast40Blocks58 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell58Block3 : fourCells 2 1726 58 3 = fast40Blocks58 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell58Block4 : fourCells 2 1726 58 4 = fast40Blocks58 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell58Block5 : fourCells 2 1726 58 5 = fast40Blocks58 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell58Block6 : fourCells 2 1726 58 6 = fast40Blocks58 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell58Block7 : fourCells 2 1726 58 7 = fast40Blocks58 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell58Block8 : fourCells 2 1726 58 8 = fast40Blocks58 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell58Block9 : fourCells 2 1726 58 9 = fast40Blocks58 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell58Block10 : fourCells 2 1726 58 10 = fast40Blocks58 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell58Block11 : fourCells 2 1726 58 11 = fast40Blocks58 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell58 : weightedShellBall 2 1726 58 = fast40Shells 58 := by
  apply shell_from_blocks 2 1726 58 fast40Blocks58 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast40Shell58Block0
  · exact fast40Shell58Block1
  · exact fast40Shell58Block2
  · exact fast40Shell58Block3
  · exact fast40Shell58Block4
  · exact fast40Shell58Block5
  · exact fast40Shell58Block6
  · exact fast40Shell58Block7
  · exact fast40Shell58Block8
  · exact fast40Shell58Block9
  · exact fast40Shell58Block10
  · exact fast40Shell58Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell59 : weightedShellBall 2 1726 59 = fast40Shells 59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shell60 : weightedShellBall 2 1726 60 = fast40Shells 60 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast40Shells_correct : ∀ n : Fin 61, weightedShellBall 2 1726 n.val = fast40Shells n := by
  intro n
  fin_cases n
  · exact fast40Shell0
  · exact fast40Shell1
  · exact fast40Shell2
  · exact fast40Shell3
  · exact fast40Shell4
  · exact fast40Shell5
  · exact fast40Shell6
  · exact fast40Shell7
  · exact fast40Shell8
  · exact fast40Shell9
  · exact fast40Shell10
  · exact fast40Shell11
  · exact fast40Shell12
  · exact fast40Shell13
  · exact fast40Shell14
  · exact fast40Shell15
  · exact fast40Shell16
  · exact fast40Shell17
  · exact fast40Shell18
  · exact fast40Shell19
  · exact fast40Shell20
  · exact fast40Shell21
  · exact fast40Shell22
  · exact fast40Shell23
  · exact fast40Shell24
  · exact fast40Shell25
  · exact fast40Shell26
  · exact fast40Shell27
  · exact fast40Shell28
  · exact fast40Shell29
  · exact fast40Shell30
  · exact fast40Shell31
  · exact fast40Shell32
  · exact fast40Shell33
  · exact fast40Shell34
  · exact fast40Shell35
  · exact fast40Shell36
  · exact fast40Shell37
  · exact fast40Shell38
  · exact fast40Shell39
  · exact fast40Shell40
  · exact fast40Shell41
  · exact fast40Shell42
  · exact fast40Shell43
  · exact fast40Shell44
  · exact fast40Shell45
  · exact fast40Shell46
  · exact fast40Shell47
  · exact fast40Shell48
  · exact fast40Shell49
  · exact fast40Shell50
  · exact fast40Shell51
  · exact fast40Shell52
  · exact fast40Shell53
  · exact fast40Shell54
  · exact fast40Shell55
  · exact fast40Shell56
  · exact fast40Shell57
  · exact fast40Shell58
  · exact fast40Shell59
  · exact fast40Shell60

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private def endpointCert40 : endpointGuard 2 0 false := by
  have h := endpointSum_eq_table 2 1726 fast40Shells fast40Shells_correct
  unfold endpointGuard
  rw [show endpointMilli 2 0 false = 1726 by decide, h]
  decide +kernel

end A263979EndpointRuntime
namespace A263979EndpointRuntime

def fast41Shells : Fin 61 → Ball := ![⟨0,0,0⟩,⟨306063226589935531765505415316624890327225011960762209595636540080,836769103834212546242653535341586187144989767914942062978782356744,61514327311608⟩,⟨-320810912734900883456907377141642910021513742647176494387514835200,-171798468355451229493262090281400385035758606159918499072482929152,42584178333696⟩,⟨0,0,0⟩,⟨12215812215671475438480291728886597478924777504527449677602390016,2376921563946229300974663253300273851525116485888950595066855424,25758044766208⟩,⟨2202010740404406311794422652094679944570317845742203435828295360,320595155752640337819893340171267346090975047302654088299105184,179698987541360⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-1073851172807667353288389142901142493521719358950428315222016,-88131620857806858449669520195292341302748370935350386753536,19387821064192⟩,⟨81470964214780636072691085688331285350377731893515274812228,5828879056484010244399754192748689388049572936535848086532,49662668272752⟩,⟨-8785334250887939407195090761601782459592424187917125035008,-556918396186613308547365881548886781423461278419837079552,107507697511424⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨2400577400078908658066916726419782557080705632952556904,113299298083230703294017696581930366516691385473853304,815661180456472⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨372117644499877343127923366359684513397832798961664,13980117849004517478921491130520683528919904681984,15283104251904⟩,⟨-42379597593979697817303034977262333633596937880688,-1490679582650939901208020927221044091622063596760,60776393991824⟩,⟨-1236493006755421564416034901090509230265319925504,-40885821592301061813285348423574027448426969088,39758793318144⟩,⟨0,0,0⟩,⟨5823754013156283092479468170094375227877687296,171943227111679286585056074736879657584721920,82493582639104⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨2208644099254534333899862907276549678748,51427499835183751743681344213114550936,474532966196496⟩,⟨-131265115170444441851412250627363620864,-2932450454116892521047232447686602240,486057082818048⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-3697431042051828542016469226746304,-73635325427771137779074563495144,233685792338880⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-1664382230825834789786475298816,-29900542684311757348510105600,12086037970944⟩,⟨0,0,0⟩,⟨8219364529944927434554820096,138609541593472220776354304,47388871355392⟩,⟨0,0,0⟩,⟨10394720529275302036586496,165169057224020528775168,32555956617216⟩,⟨-411067703302338426087104,-6348387223073725930240,23961483687984⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-91896773007122628608,-1308976929736491008,76457560768512⟩,⟨-1435184459065146440,-19926681855007200,42118320254976⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨21886075359792,-149904625752,225056811462336⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,329256539937388⟩,⟨0,0,494452584215808⟩,⟨0,0,0⟩,⟨0,0,520651974836224⟩,⟨0,0,962261905506120⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,242826761344512⟩,⟨0,0,0⟩,⟨0,0,0⟩]

end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell0 : weightedShellBall 2 1727 0 = fast41Shells 0 := by decide +kernel

private def fast41Blocks1 : Fin 12 → Ball := ![⟨49959829796177506657982174820785111241135677792447732533858831674,21746395398581392244349220590843688321487556492301141823524567750,1530⟩,⟨41693062227152274714741761384980811319378966547017305531527543131,59675918993454678423350525936859821157841995944620295408383581825,2847⟩,⟨5090036429198177241295095295850054284018889771588609268214035367,98701392668196761845243847213213633050749536869287786665404763224,5437⟩,⟨-14939592259952072048460745269635066278999526678199715349220817286,25788174507061166612682727547533638642631943203015184856132163837,5948⟩,⟨-5196702901323019577847203215646142388128504933337221031437129662,3286597947738547811919605334351660933962091844180235064950036789,65709⟩,⟨-90169862565152762584339484849897894925092820921179685471596820,-5817421513029911486377594017816992709822583353288761658369697,381080⟩,⟨-656772966114874364433401289660775357003340688377787071155989,-386113690077794872270790592847440381659555905864606611961525,8454815⟩,⟨-8237758555419220067625725197653606830212747732325193499,-21275932683095833206870267345463239011294583674550773031,40720788⟩,⟨42146033234673780081980237394837452431958263781226,-369987428032964181149706324246184319191622828281118,1910616220⟩,⟨29092806654029542122661150813594854857390,-28231743813185192490855486116988823835156,11265880684⟩,⟨2262556935983892901097715979488,-650354224184310082419226303712,1951082131888⟩,⟨0,0,13414273560956⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell1Block0 : fourCells 2 1727 1 0 = fast41Blocks1 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell1Block1 : fourCells 2 1727 1 1 = fast41Blocks1 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell1Block2 : fourCells 2 1727 1 2 = fast41Blocks1 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell1Block3 : fourCells 2 1727 1 3 = fast41Blocks1 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell1Block4 : fourCells 2 1727 1 4 = fast41Blocks1 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell1Block5 : fourCells 2 1727 1 5 = fast41Blocks1 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell1Block6 : fourCells 2 1727 1 6 = fast41Blocks1 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell1Block7 : fourCells 2 1727 1 7 = fast41Blocks1 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell1Block8 : fourCells 2 1727 1 8 = fast41Blocks1 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell1Block9 : fourCells 2 1727 1 9 = fast41Blocks1 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell1Block10 : fourCells 2 1727 1 10 = fast41Blocks1 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell1Block11 : fourCells 2 1727 1 11 = fast41Blocks1 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell1 : weightedShellBall 2 1727 1 = fast41Shells 1 := by
  apply shell_from_blocks 2 1727 1 fast41Blocks1 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast41Shell1Block0
  · exact fast41Shell1Block1
  · exact fast41Shell1Block2
  · exact fast41Shell1Block3
  · exact fast41Shell1Block4
  · exact fast41Shell1Block5
  · exact fast41Shell1Block6
  · exact fast41Shell1Block7
  · exact fast41Shell1Block8
  · exact fast41Shell1Block9
  · exact fast41Shell1Block10
  · exact fast41Shell1Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast41Blocks2 : Fin 12 → Ball := ![⟨1035762551577474423853400022153330112288004266893309833933787461,345779255273038194986597710807229420852742116873788621664912557,105⟩,⟨204991798103575388796118627248194979775264637435425769831746540,257689390261533750043423098052859615218736878010149107333477882,124⟩,⟨12843457380481594302831478367398665147580537200424960569325079,66709912956278098940003382392743300235946689971009817352827582,814⟩,⟨-423558174750680966901144842664126312206906357144352866030312,904010513894935067314966723158734090798919201215699314826472,4907⟩,⟨-6620763999922382574584111279456294450640547353587081503682,5198009827079254700568527902461624981891062057804791992737,82108⟩,⟨-252070591958614653931528381104549039937409176316229296,-1088767145567475394421747796284654939860462413657509,497668⟩,⟨-3635640715129888093892319994919942395199487074044,-1925938416797823392218397071095008825892186569540,21422568⟩,⟨-173035815286345187734256398621141352795,-413124359285888175375202481861476986129,102940428⟩,⟨2437077856727073553758560874,-25895743314654871197378937610,24718306612⟩,⟨0,0,141501191282⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell2Block0 : fourCells 2 1727 2 0 = fast41Blocks2 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell2Block1 : fourCells 2 1727 2 1 = fast41Blocks2 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell2Block2 : fourCells 2 1727 2 2 = fast41Blocks2 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell2Block3 : fourCells 2 1727 2 3 = fast41Blocks2 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell2Block4 : fourCells 2 1727 2 4 = fast41Blocks2 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell2Block5 : fourCells 2 1727 2 5 = fast41Blocks2 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell2Block6 : fourCells 2 1727 2 6 = fast41Blocks2 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell2Block7 : fourCells 2 1727 2 7 = fast41Blocks2 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell2Block8 : fourCells 2 1727 2 8 = fast41Blocks2 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell2Block9 : fourCells 2 1727 2 9 = fast41Blocks2 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell2Block10 : fourCells 2 1727 2 10 = fast41Blocks2 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell2Block11 : fourCells 2 1727 2 11 = fast41Blocks2 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell2 : weightedShellBall 2 1727 2 = fast41Shells 2 := by
  apply shell_from_blocks 2 1727 2 fast41Blocks2 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast41Shell2Block0
  · exact fast41Shell2Block1
  · exact fast41Shell2Block2
  · exact fast41Shell2Block3
  · exact fast41Shell2Block4
  · exact fast41Shell2Block5
  · exact fast41Shell2Block6
  · exact fast41Shell2Block7
  · exact fast41Shell2Block8
  · exact fast41Shell2Block9
  · exact fast41Shell2Block10
  · exact fast41Shell2Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell3 : weightedShellBall 2 1727 3 = fast41Shells 3 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast41Blocks4 : Fin 12 → Ball := ![⟨737977223865548244435042505101915491946089929838056319500021,136983505721268095938238120851447310644811999910177289368253,75⟩,⟨7590024733156817565556863646687100962755558860652899381852,8003202985398821644959539990315967760491304689436447499408,118⟩,⟨26759733480233643477002779202727372152898779387939502259,89067754379761226632995280216961438149385593090047196201,992⟩,⟨-1027983618423449524968362033103325316099992235280247,2588376166123372989561442666749444983449358763489373,6372⟩,⟨-34475164940031013775001566468928916707518612800,29627050113089879283995998071357328770212621863,207721⟩,⟨-4947327491913424169797396790067148026,113393608769628581807554741875241757,1257646⟩,⟨-256530004468079289363856585,-129523926053009891615698419,277350384⟩,⟨0,0,1293322979⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell4Block0 : fourCells 2 1727 4 0 = fast41Blocks4 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell4Block1 : fourCells 2 1727 4 1 = fast41Blocks4 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell4Block2 : fourCells 2 1727 4 2 = fast41Blocks4 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell4Block3 : fourCells 2 1727 4 3 = fast41Blocks4 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell4Block4 : fourCells 2 1727 4 4 = fast41Blocks4 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell4Block5 : fourCells 2 1727 4 5 = fast41Blocks4 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell4Block6 : fourCells 2 1727 4 6 = fast41Blocks4 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell4Block7 : fourCells 2 1727 4 7 = fast41Blocks4 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell4Block8 : fourCells 2 1727 4 8 = fast41Blocks4 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell4Block9 : fourCells 2 1727 4 9 = fast41Blocks4 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell4Block10 : fourCells 2 1727 4 10 = fast41Blocks4 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell4Block11 : fourCells 2 1727 4 11 = fast41Blocks4 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell4 : weightedShellBall 2 1727 4 = fast41Shells 4 := by
  apply shell_from_blocks 2 1727 4 fast41Blocks4 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast41Shell4Block0
  · exact fast41Shell4Block1
  · exact fast41Shell4Block2
  · exact fast41Shell4Block3
  · exact fast41Shell4Block4
  · exact fast41Shell4Block5
  · exact fast41Shell4Block6
  · exact fast41Shell4Block7
  · exact fast41Shell4Block8
  · exact fast41Shell4Block9
  · exact fast41Shell4Block10
  · exact fast41Shell4Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast41Blocks5 : Fin 12 → Ball := ![⟨23366970675419864612609660867053228049767337788735037737839,3356684429372890219872787671266369091830513352435548005826,75⟩,⟨52655564879323956072557376926554738538836593530521256598,52905691225168140870697440410175983239986772471845551586,121⟩,⟨40444911854151920764199439388513729057893523455325092,126076727555849714011889148618896218772638858606820665,1177⟩,⟨-62502767286147672509616438058360678501753294924,162690160281517817402692709462940202446548710352,7695⟩,⟨-93340417557250629379116505890489620818898,81527356961011491577111000192819508648975,372713⟩,⟨-25385701716507987223709101912,711153467672185154510538084,2243873⟩,⟨-2472592272848155,-1236909127533772,1143120377⟩,⟨0,0,765457359⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell5Block0 : fourCells 2 1727 5 0 = fast41Blocks5 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell5Block1 : fourCells 2 1727 5 1 = fast41Blocks5 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell5Block2 : fourCells 2 1727 5 2 = fast41Blocks5 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell5Block3 : fourCells 2 1727 5 3 = fast41Blocks5 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell5Block4 : fourCells 2 1727 5 4 = fast41Blocks5 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell5Block5 : fourCells 2 1727 5 5 = fast41Blocks5 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell5Block6 : fourCells 2 1727 5 6 = fast41Blocks5 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell5Block7 : fourCells 2 1727 5 7 = fast41Blocks5 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell5Block8 : fourCells 2 1727 5 8 = fast41Blocks5 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell5Block9 : fourCells 2 1727 5 9 = fast41Blocks5 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell5Block10 : fourCells 2 1727 5 10 = fast41Blocks5 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell5Block11 : fourCells 2 1727 5 11 = fast41Blocks5 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell5 : weightedShellBall 2 1727 5 = fast41Shells 5 := by
  apply shell_from_blocks 2 1727 5 fast41Blocks5 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast41Shell5Block0
  · exact fast41Shell5Block1
  · exact fast41Shell5Block2
  · exact fast41Shell5Block3
  · exact fast41Shell5Block4
  · exact fast41Shell5Block5
  · exact fast41Shell5Block6
  · exact fast41Shell5Block7
  · exact fast41Shell5Block8
  · exact fast41Shell5Block9
  · exact fast41Shell5Block10
  · exact fast41Shell5Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell6 : weightedShellBall 2 1727 6 = fast41Shells 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell7 : weightedShellBall 2 1727 7 = fast41Shells 7 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast41Blocks8 : Fin 12 → Ball := ![⟨1024081805864359185891774796730623307167532403653718951,84027848274290420007874137842092651789569797901189236,78⟩,⟨22477119366026469248298612600908399699474919917316,21014526938398298858399447847393556831929724922750,135⟩,⟨165676789313716463382716462222109512750996616,474114941607503881026213315492425345960505997,2336⟩,⟨-18789829852092224991384125204908844,51345018025202319346444786584533138,15931⟩,⟨-2367040366507987335517348,2116172406002755054974965,2688779⟩,⟨0,0,15782408⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell8Block0 : fourCells 2 1727 8 0 = fast41Blocks8 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell8Block1 : fourCells 2 1727 8 1 = fast41Blocks8 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell8Block2 : fourCells 2 1727 8 2 = fast41Blocks8 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell8Block3 : fourCells 2 1727 8 3 = fast41Blocks8 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell8Block4 : fourCells 2 1727 8 4 = fast41Blocks8 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell8Block5 : fourCells 2 1727 8 5 = fast41Blocks8 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell8Block6 : fourCells 2 1727 8 6 = fast41Blocks8 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell8Block7 : fourCells 2 1727 8 7 = fast41Blocks8 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell8Block8 : fourCells 2 1727 8 8 = fast41Blocks8 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell8Block9 : fourCells 2 1727 8 9 = fast41Blocks8 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell8Block10 : fourCells 2 1727 8 10 = fast41Blocks8 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell8Block11 : fourCells 2 1727 8 11 = fast41Blocks8 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell8 : weightedShellBall 2 1727 8 = fast41Shells 8 := by
  apply shell_from_blocks 2 1727 8 fast41Blocks8 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast41Shell8Block0
  · exact fast41Shell8Block1
  · exact fast41Shell8Block2
  · exact fast41Shell8Block3
  · exact fast41Shell8Block4
  · exact fast41Shell8Block5
  · exact fast41Shell8Block6
  · exact fast41Shell8Block7
  · exact fast41Shell8Block8
  · exact fast41Shell8Block9
  · exact fast41Shell8Block10
  · exact fast41Shell8Block11

private def fast41Blocks9 : Fin 12 → Ball := ![⟨38325320703008137479439493599544987166821555858996463,2741852273839090256442613934465004712805586382056540,80⟩,⟨177430461073192438493949107138315254354319148865,163798892851072989138674074560997551488563182777,149⟩,⟨275003677736506273650236319821001380223364,775752960429201944010271177328453687655364,3067⟩,⟨-1326185475648760256321773942505,3656096961903596245800132665905,21102⟩,⟨-7278264348633708010,6534105279689816327,5423284⟩,⟨0,0,17914586⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell9Block0 : fourCells 2 1727 9 0 = fast41Blocks9 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell9Block1 : fourCells 2 1727 9 1 = fast41Blocks9 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell9Block2 : fourCells 2 1727 9 2 = fast41Blocks9 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell9Block3 : fourCells 2 1727 9 3 = fast41Blocks9 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell9Block4 : fourCells 2 1727 9 4 = fast41Blocks9 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell9Block5 : fourCells 2 1727 9 5 = fast41Blocks9 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell9Block6 : fourCells 2 1727 9 6 = fast41Blocks9 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell9Block7 : fourCells 2 1727 9 7 = fast41Blocks9 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell9Block8 : fourCells 2 1727 9 8 = fast41Blocks9 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell9Block9 : fourCells 2 1727 9 9 = fast41Blocks9 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell9Block10 : fourCells 2 1727 9 10 = fast41Blocks9 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell9Block11 : fourCells 2 1727 9 11 = fast41Blocks9 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell9 : weightedShellBall 2 1727 9 = fast41Shells 9 := by
  apply shell_from_blocks 2 1727 9 fast41Blocks9 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast41Shell9Block0
  · exact fast41Shell9Block1
  · exact fast41Shell9Block2
  · exact fast41Shell9Block3
  · exact fast41Shell9Block4
  · exact fast41Shell9Block5
  · exact fast41Shell9Block6
  · exact fast41Shell9Block7
  · exact fast41Shell9Block8
  · exact fast41Shell9Block9
  · exact fast41Shell9Block10
  · exact fast41Shell9Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast41Blocks10 : Fin 12 → Ball := ![⟨1459953990837428932641084796065076182685094184892994,92547942967375281733924235971797679126672253010118,82⟩,⟨1421292246549264505571259776787297885068901871,1299144156251986941789226483741706565603645674,150⟩,⟨462070606782027917075013459551199773472,1288947709966178052738231725492419656081,4097⟩,⟨-95084225152960253155039948,263982892497081993467816889,28334⟩,⟨-22696468780611,20443431010670,11086959⟩,⟨0,0,6746112⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell10Block0 : fourCells 2 1727 10 0 = fast41Blocks10 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell10Block1 : fourCells 2 1727 10 1 = fast41Blocks10 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell10Block2 : fourCells 2 1727 10 2 = fast41Blocks10 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell10Block3 : fourCells 2 1727 10 3 = fast41Blocks10 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell10Block4 : fourCells 2 1727 10 4 = fast41Blocks10 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell10Block5 : fourCells 2 1727 10 5 = fast41Blocks10 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell10Block6 : fourCells 2 1727 10 6 = fast41Blocks10 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell10Block7 : fourCells 2 1727 10 7 = fast41Blocks10 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell10Block8 : fourCells 2 1727 10 8 = fast41Blocks10 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell10Block9 : fourCells 2 1727 10 9 = fast41Blocks10 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell10Block10 : fourCells 2 1727 10 10 = fast41Blocks10 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell10Block11 : fourCells 2 1727 10 11 = fast41Blocks10 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell10 : weightedShellBall 2 1727 10 = fast41Shells 10 := by
  apply shell_from_blocks 2 1727 10 fast41Blocks10 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast41Shell10Block0
  · exact fast41Shell10Block1
  · exact fast41Shell10Block2
  · exact fast41Shell10Block3
  · exact fast41Shell10Block4
  · exact fast41Shell10Block5
  · exact fast41Shell10Block6
  · exact fast41Shell10Block7
  · exact fast41Shell10Block8
  · exact fast41Shell10Block9
  · exact fast41Shell10Block10
  · exact fast41Shell10Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell11 : weightedShellBall 2 1727 11 = fast41Shells 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell12 : weightedShellBall 2 1727 12 = fast41Shells 12 := by decide +kernel

private def fast41Blocks13 : Fin 12 → Ball := ![⟨86835458985336343464276743102792412883817051065,4098345242932564317812907925602246545168620017,89⟩,⟨777371522968944061863214478327857100519,696476018957954574057229983489274259682,185⟩,⟨2311930844410323852916516140515,6306238349083745846651972043631,10477⟩,⟨-37427150397006,105426422151813,72787⟩,⟨0,0,29421161⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell13Block0 : fourCells 2 1727 13 0 = fast41Blocks13 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell13Block1 : fourCells 2 1727 13 1 = fast41Blocks13 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell13Block2 : fourCells 2 1727 13 2 = fast41Blocks13 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell13Block3 : fourCells 2 1727 13 3 = fast41Blocks13 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell13Block4 : fourCells 2 1727 13 4 = fast41Blocks13 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell13Block5 : fourCells 2 1727 13 5 = fast41Blocks13 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell13Block6 : fourCells 2 1727 13 6 = fast41Blocks13 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell13Block7 : fourCells 2 1727 13 7 = fast41Blocks13 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell13Block8 : fourCells 2 1727 13 8 = fast41Blocks13 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell13Block9 : fourCells 2 1727 13 9 = fast41Blocks13 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell13Block10 : fourCells 2 1727 13 10 = fast41Blocks13 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell13Block11 : fourCells 2 1727 13 11 = fast41Blocks13 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell13 : weightedShellBall 2 1727 13 = fast41Shells 13 := by
  apply shell_from_blocks 2 1727 13 fast41Blocks13 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast41Shell13Block0
  · exact fast41Shell13Block1
  · exact fast41Shell13Block2
  · exact fast41Shell13Block3
  · exact fast41Shell13Block4
  · exact fast41Shell13Block5
  · exact fast41Shell13Block6
  · exact fast41Shell13Block7
  · exact fast41Shell13Block8
  · exact fast41Shell13Block9
  · exact fast41Shell13Block10
  · exact fast41Shell13Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell14 : weightedShellBall 2 1727 14 = fast41Shells 14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell15 : weightedShellBall 2 1727 15 = fast41Shells 15 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast41Blocks16 : Fin 12 → Ball := ![⟨5544985003315234390673034613453667611842570,208319989176621205701599183468516594677230,100⟩,⟨452335615088102747464212255166845,400381878074558009131343251830489,244⟩,⟨12218694694751474773286,32883162047190705993362,28773⟩,⟨0,0,198619⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell16Block0 : fourCells 2 1727 16 0 = fast41Blocks16 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell16Block1 : fourCells 2 1727 16 1 = fast41Blocks16 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell16Block2 : fourCells 2 1727 16 2 = fast41Blocks16 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell16Block3 : fourCells 2 1727 16 3 = fast41Blocks16 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell16Block4 : fourCells 2 1727 16 4 = fast41Blocks16 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell16Block5 : fourCells 2 1727 16 5 = fast41Blocks16 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell16Block6 : fourCells 2 1727 16 6 = fast41Blocks16 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell16Block7 : fourCells 2 1727 16 7 = fast41Blocks16 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell16Block8 : fourCells 2 1727 16 8 = fast41Blocks16 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell16Block9 : fourCells 2 1727 16 9 = fast41Blocks16 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell16Block10 : fourCells 2 1727 16 10 = fast41Blocks16 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell16Block11 : fourCells 2 1727 16 11 = fast41Blocks16 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell16 : weightedShellBall 2 1727 16 = fast41Shells 16 := by
  apply shell_from_blocks 2 1727 16 fast41Blocks16 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast41Shell16Block0
  · exact fast41Shell16Block1
  · exact fast41Shell16Block2
  · exact fast41Shell16Block3
  · exact fast41Shell16Block4
  · exact fast41Shell16Block5
  · exact fast41Shell16Block6
  · exact fast41Shell16Block7
  · exact fast41Shell16Block8
  · exact fast41Shell16Block9
  · exact fast41Shell16Block10
  · exact fast41Shell16Block11

private def fast41Blocks17 : Fin 12 → Ball := ![⟨224017145272504290767093556800904872804281,7879682758762478553342619892490772028396,106⟩,⟨3812528226153544873898628845462,3364385057577450651922013527940,271⟩,⟨21467943759515646051,57580679913559691669,40727⟩,⟨0,0,280158⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell17Block0 : fourCells 2 1727 17 0 = fast41Blocks17 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell17Block1 : fourCells 2 1727 17 1 = fast41Blocks17 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell17Block2 : fourCells 2 1727 17 2 = fast41Blocks17 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell17Block3 : fourCells 2 1727 17 3 = fast41Blocks17 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell17Block4 : fourCells 2 1727 17 4 = fast41Blocks17 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell17Block5 : fourCells 2 1727 17 5 = fast41Blocks17 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell17Block6 : fourCells 2 1727 17 6 = fast41Blocks17 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell17Block7 : fourCells 2 1727 17 7 = fast41Blocks17 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell17Block8 : fourCells 2 1727 17 8 = fast41Blocks17 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell17Block9 : fourCells 2 1727 17 9 = fast41Blocks17 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell17Block10 : fourCells 2 1727 17 10 = fast41Blocks17 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell17Block11 : fourCells 2 1727 17 11 = fast41Blocks17 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell17 : weightedShellBall 2 1727 17 = fast41Shells 17 := by
  apply shell_from_blocks 2 1727 17 fast41Blocks17 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast41Shell17Block0
  · exact fast41Shell17Block1
  · exact fast41Shell17Block2
  · exact fast41Shell17Block3
  · exact fast41Shell17Block4
  · exact fast41Shell17Block5
  · exact fast41Shell17Block6
  · exact fast41Shell17Block7
  · exact fast41Shell17Block8
  · exact fast41Shell17Block9
  · exact fast41Shell17Block10
  · exact fast41Shell17Block11

private def fast41Blocks18 : Fin 12 → Ball := ![⟨9088592727360559219234303073593683497207,300522994236122367987046928080122796551,111⟩,⟨32256702006467241628060391612,28388692898530397963361941623,303⟩,⟨37850472663732580,101220172531799354,57882⟩,⟨0,0,233943⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell18Block0 : fourCells 2 1727 18 0 = fast41Blocks18 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell18Block1 : fourCells 2 1727 18 1 = fast41Blocks18 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell18Block2 : fourCells 2 1727 18 2 = fast41Blocks18 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell18Block3 : fourCells 2 1727 18 3 = fast41Blocks18 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell18Block4 : fourCells 2 1727 18 4 = fast41Blocks18 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell18Block5 : fourCells 2 1727 18 5 = fast41Blocks18 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell18Block6 : fourCells 2 1727 18 6 = fast41Blocks18 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell18Block7 : fourCells 2 1727 18 7 = fast41Blocks18 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell18Block8 : fourCells 2 1727 18 8 = fast41Blocks18 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell18Block9 : fourCells 2 1727 18 9 = fast41Blocks18 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell18Block10 : fourCells 2 1727 18 10 = fast41Blocks18 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell18Block11 : fourCells 2 1727 18 11 = fast41Blocks18 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell18 : weightedShellBall 2 1727 18 = fast41Shells 18 := by
  apply shell_from_blocks 2 1727 18 fast41Blocks18 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast41Shell18Block0
  · exact fast41Shell18Block1
  · exact fast41Shell18Block2
  · exact fast41Shell18Block3
  · exact fast41Shell18Block4
  · exact fast41Shell18Block5
  · exact fast41Shell18Block6
  · exact fast41Shell18Block7
  · exact fast41Shell18Block8
  · exact fast41Shell18Block9
  · exact fast41Shell18Block10
  · exact fast41Shell18Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell19 : weightedShellBall 2 1727 19 = fast41Shells 19 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast41Blocks20 : Fin 12 → Ball := ![⟨15121830007423784737830317282102263169,446463955281313791114486049033241532,127⟩,⟨2331752372930266940907796,2042860659844718032411029,384⟩,⟨118727260809,315916442544,118144⟩,⟨0,0,95546⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell20Block0 : fourCells 2 1727 20 0 = fast41Blocks20 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell20Block1 : fourCells 2 1727 20 1 = fast41Blocks20 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell20Block2 : fourCells 2 1727 20 2 = fast41Blocks20 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell20Block3 : fourCells 2 1727 20 3 = fast41Blocks20 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell20Block4 : fourCells 2 1727 20 4 = fast41Blocks20 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell20Block5 : fourCells 2 1727 20 5 = fast41Blocks20 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell20Block6 : fourCells 2 1727 20 6 = fast41Blocks20 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell20Block7 : fourCells 2 1727 20 7 = fast41Blocks20 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell20Block8 : fourCells 2 1727 20 8 = fast41Blocks20 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell20Block9 : fourCells 2 1727 20 9 = fast41Blocks20 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell20Block10 : fourCells 2 1727 20 10 = fast41Blocks20 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell20Block11 : fourCells 2 1727 20 11 = fast41Blocks20 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell20 : weightedShellBall 2 1727 20 = fast41Shells 20 := by
  apply shell_from_blocks 2 1727 20 fast41Blocks20 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast41Shell20Block0
  · exact fast41Shell20Block1
  · exact fast41Shell20Block2
  · exact fast41Shell20Block3
  · exact fast41Shell20Block4
  · exact fast41Shell20Block5
  · exact fast41Shell20Block6
  · exact fast41Shell20Block7
  · exact fast41Shell20Block8
  · exact fast41Shell20Block9
  · exact fast41Shell20Block10
  · exact fast41Shell20Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell21 : weightedShellBall 2 1727 21 = fast41Shells 21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell22 : weightedShellBall 2 1727 22 = fast41Shells 22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell23 : weightedShellBall 2 1727 23 = fast41Shells 23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell24 : weightedShellBall 2 1727 24 = fast41Shells 24 := by decide +kernel

private def fast41Blocks25 : Fin 12 → Ball := ![⟨1790455262755789103689454063518,41690120088318247407203849587,203⟩,⟨108205833535199,94039472614607,765⟩,⟨0,0,383716⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell25Block0 : fourCells 2 1727 25 0 = fast41Blocks25 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell25Block1 : fourCells 2 1727 25 1 = fast41Blocks25 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell25Block2 : fourCells 2 1727 25 2 = fast41Blocks25 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell25Block3 : fourCells 2 1727 25 3 = fast41Blocks25 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell25Block4 : fourCells 2 1727 25 4 = fast41Blocks25 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell25Block5 : fourCells 2 1727 25 5 = fast41Blocks25 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell25Block6 : fourCells 2 1727 25 6 = fast41Blocks25 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell25Block7 : fourCells 2 1727 25 7 = fast41Blocks25 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell25Block8 : fourCells 2 1727 25 8 = fast41Blocks25 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell25Block9 : fourCells 2 1727 25 9 = fast41Blocks25 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell25Block10 : fourCells 2 1727 25 10 = fast41Blocks25 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell25Block11 : fourCells 2 1727 25 11 = fast41Blocks25 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell25 : weightedShellBall 2 1727 25 = fast41Shells 25 := by
  apply shell_from_blocks 2 1727 25 fast41Blocks25 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast41Shell25Block0
  · exact fast41Shell25Block1
  · exact fast41Shell25Block2
  · exact fast41Shell25Block3
  · exact fast41Shell25Block4
  · exact fast41Shell25Block5
  · exact fast41Shell25Block6
  · exact fast41Shell25Block7
  · exact fast41Shell25Block8
  · exact fast41Shell25Block9
  · exact fast41Shell25Block10
  · exact fast41Shell25Block11

private def fast41Blocks26 : Fin 12 → Ball := ![⟨74190917999663245477592075023,1657418202063539848409115942,227⟩,⟨933432551669,810232906153,886⟩,⟨0,0,273606⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell26Block0 : fourCells 2 1727 26 0 = fast41Blocks26 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell26Block1 : fourCells 2 1727 26 1 = fast41Blocks26 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell26Block2 : fourCells 2 1727 26 2 = fast41Blocks26 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell26Block3 : fourCells 2 1727 26 3 = fast41Blocks26 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell26Block4 : fourCells 2 1727 26 4 = fast41Blocks26 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell26Block5 : fourCells 2 1727 26 5 = fast41Blocks26 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell26Block6 : fourCells 2 1727 26 6 = fast41Blocks26 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell26Block7 : fourCells 2 1727 26 7 = fast41Blocks26 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell26Block8 : fourCells 2 1727 26 8 = fast41Blocks26 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell26Block9 : fourCells 2 1727 26 9 = fast41Blocks26 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell26Block10 : fourCells 2 1727 26 10 = fast41Blocks26 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell26Block11 : fourCells 2 1727 26 11 = fast41Blocks26 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell26 : weightedShellBall 2 1727 26 = fast41Shells 26 := by
  apply shell_from_blocks 2 1727 26 fast41Blocks26 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast41Shell26Block0
  · exact fast41Shell26Block1
  · exact fast41Shell26Block2
  · exact fast41Shell26Block3
  · exact fast41Shell26Block4
  · exact fast41Shell26Block5
  · exact fast41Shell26Block6
  · exact fast41Shell26Block7
  · exact fast41Shell26Block8
  · exact fast41Shell26Block9
  · exact fast41Shell26Block10
  · exact fast41Shell26Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell27 : weightedShellBall 2 1727 27 = fast41Shells 27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell28 : weightedShellBall 2 1727 28 = fast41Shells 28 := by decide +kernel

private def fast41Blocks29 : Fin 12 → Ball := ![⟨5329560944803423534523459,106139627783283601871909,332⟩,⟨604613,523158,1415⟩,⟨0,0,335093⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell29Block0 : fourCells 2 1727 29 0 = fast41Blocks29 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell29Block1 : fourCells 2 1727 29 1 = fast41Blocks29 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell29Block2 : fourCells 2 1727 29 2 = fast41Blocks29 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell29Block3 : fourCells 2 1727 29 3 = fast41Blocks29 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell29Block4 : fourCells 2 1727 29 4 = fast41Blocks29 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell29Block5 : fourCells 2 1727 29 5 = fast41Blocks29 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell29Block6 : fourCells 2 1727 29 6 = fast41Blocks29 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell29Block7 : fourCells 2 1727 29 7 = fast41Blocks29 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell29Block8 : fourCells 2 1727 29 8 = fast41Blocks29 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell29Block9 : fourCells 2 1727 29 9 = fast41Blocks29 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell29Block10 : fourCells 2 1727 29 10 = fast41Blocks29 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell29Block11 : fourCells 2 1727 29 11 = fast41Blocks29 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell29 : weightedShellBall 2 1727 29 = fast41Shells 29 := by
  apply shell_from_blocks 2 1727 29 fast41Blocks29 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast41Shell29Block0
  · exact fast41Shell29Block1
  · exact fast41Shell29Block2
  · exact fast41Shell29Block3
  · exact fast41Shell29Block4
  · exact fast41Shell29Block5
  · exact fast41Shell29Block6
  · exact fast41Shell29Block7
  · exact fast41Shell29Block8
  · exact fast41Shell29Block9
  · exact fast41Shell29Block10
  · exact fast41Shell29Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell30 : weightedShellBall 2 1727 30 = fast41Shells 30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell31 : weightedShellBall 2 1727 31 = fast41Shells 31 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast41Blocks32 : Fin 12 → Ball := ![⟨387519186089242526746,6961762598788309225,509⟩,⟨0,0,2305⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell32Block0 : fourCells 2 1727 32 0 = fast41Blocks32 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell32Block1 : fourCells 2 1727 32 1 = fast41Blocks32 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell32Block2 : fourCells 2 1727 32 2 = fast41Blocks32 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell32Block3 : fourCells 2 1727 32 3 = fast41Blocks32 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell32Block4 : fourCells 2 1727 32 4 = fast41Blocks32 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell32Block5 : fourCells 2 1727 32 5 = fast41Blocks32 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell32Block6 : fourCells 2 1727 32 6 = fast41Blocks32 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell32Block7 : fourCells 2 1727 32 7 = fast41Blocks32 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell32Block8 : fourCells 2 1727 32 8 = fast41Blocks32 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell32Block9 : fourCells 2 1727 32 9 = fast41Blocks32 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell32Block10 : fourCells 2 1727 32 10 = fast41Blocks32 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell32Block11 : fourCells 2 1727 32 11 = fast41Blocks32 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell32 : weightedShellBall 2 1727 32 = fast41Shells 32 := by
  apply shell_from_blocks 2 1727 32 fast41Blocks32 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast41Shell32Block0
  · exact fast41Shell32Block1
  · exact fast41Shell32Block2
  · exact fast41Shell32Block3
  · exact fast41Shell32Block4
  · exact fast41Shell32Block5
  · exact fast41Shell32Block6
  · exact fast41Shell32Block7
  · exact fast41Shell32Block8
  · exact fast41Shell32Block9
  · exact fast41Shell32Block10
  · exact fast41Shell32Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell33 : weightedShellBall 2 1727 33 = fast41Shells 33 := by decide +kernel

private def fast41Blocks34 : Fin 12 → Ball := ![⟨678863873522997757,11448209891479543,690⟩,⟨0,0,3224⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell34Block0 : fourCells 2 1727 34 0 = fast41Blocks34 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell34Block1 : fourCells 2 1727 34 1 = fast41Blocks34 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell34Block2 : fourCells 2 1727 34 2 = fast41Blocks34 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell34Block3 : fourCells 2 1727 34 3 = fast41Blocks34 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell34Block4 : fourCells 2 1727 34 4 = fast41Blocks34 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell34Block5 : fourCells 2 1727 34 5 = fast41Blocks34 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell34Block6 : fourCells 2 1727 34 6 = fast41Blocks34 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell34Block7 : fourCells 2 1727 34 7 = fast41Blocks34 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell34Block8 : fourCells 2 1727 34 8 = fast41Blocks34 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell34Block9 : fourCells 2 1727 34 9 = fast41Blocks34 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell34Block10 : fourCells 2 1727 34 10 = fast41Blocks34 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell34Block11 : fourCells 2 1727 34 11 = fast41Blocks34 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell34 : weightedShellBall 2 1727 34 = fast41Shells 34 := by
  apply shell_from_blocks 2 1727 34 fast41Blocks34 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast41Shell34Block0
  · exact fast41Shell34Block1
  · exact fast41Shell34Block2
  · exact fast41Shell34Block3
  · exact fast41Shell34Block4
  · exact fast41Shell34Block5
  · exact fast41Shell34Block6
  · exact fast41Shell34Block7
  · exact fast41Shell34Block8
  · exact fast41Shell34Block9
  · exact fast41Shell34Block10
  · exact fast41Shell34Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell35 : weightedShellBall 2 1727 35 = fast41Shells 35 := by decide +kernel

private def fast41Blocks36 : Fin 12 → Ball := ![⟨1193817171952109,18969404346547,950⟩,⟨0,0,2789⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell36Block0 : fourCells 2 1727 36 0 = fast41Blocks36 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell36Block1 : fourCells 2 1727 36 1 = fast41Blocks36 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell36Block2 : fourCells 2 1727 36 2 = fast41Blocks36 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell36Block3 : fourCells 2 1727 36 3 = fast41Blocks36 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell36Block4 : fourCells 2 1727 36 4 = fast41Blocks36 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell36Block5 : fourCells 2 1727 36 5 = fast41Blocks36 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell36Block6 : fourCells 2 1727 36 6 = fast41Blocks36 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell36Block7 : fourCells 2 1727 36 7 = fast41Blocks36 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell36Block8 : fourCells 2 1727 36 8 = fast41Blocks36 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell36Block9 : fourCells 2 1727 36 9 = fast41Blocks36 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell36Block10 : fourCells 2 1727 36 10 = fast41Blocks36 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell36Block11 : fourCells 2 1727 36 11 = fast41Blocks36 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell36 : weightedShellBall 2 1727 36 = fast41Shells 36 := by
  apply shell_from_blocks 2 1727 36 fast41Blocks36 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast41Shell36Block0
  · exact fast41Shell36Block1
  · exact fast41Shell36Block2
  · exact fast41Shell36Block3
  · exact fast41Shell36Block4
  · exact fast41Shell36Block5
  · exact fast41Shell36Block6
  · exact fast41Shell36Block7
  · exact fast41Shell36Block8
  · exact fast41Shell36Block9
  · exact fast41Shell36Block10
  · exact fast41Shell36Block11

private def fast41Blocks37 : Fin 12 → Ball := ![⟨50127940518632,774158549920,1122⟩,⟨0,0,1800⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell37Block0 : fourCells 2 1727 37 0 = fast41Blocks37 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell37Block1 : fourCells 2 1727 37 1 = fast41Blocks37 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell37Block2 : fourCells 2 1727 37 2 = fast41Blocks37 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell37Block3 : fourCells 2 1727 37 3 = fast41Blocks37 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell37Block4 : fourCells 2 1727 37 4 = fast41Blocks37 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell37Block5 : fourCells 2 1727 37 5 = fast41Blocks37 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell37Block6 : fourCells 2 1727 37 6 = fast41Blocks37 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell37Block7 : fourCells 2 1727 37 7 = fast41Blocks37 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell37Block8 : fourCells 2 1727 37 8 = fast41Blocks37 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell37Block9 : fourCells 2 1727 37 9 = fast41Blocks37 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell37Block10 : fourCells 2 1727 37 10 = fast41Blocks37 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell37Block11 : fourCells 2 1727 37 11 = fast41Blocks37 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell37 : weightedShellBall 2 1727 37 = fast41Shells 37 := by
  apply shell_from_blocks 2 1727 37 fast41Blocks37 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast41Shell37Block0
  · exact fast41Shell37Block1
  · exact fast41Shell37Block2
  · exact fast41Shell37Block3
  · exact fast41Shell37Block4
  · exact fast41Shell37Block5
  · exact fast41Shell37Block6
  · exact fast41Shell37Block7
  · exact fast41Shell37Block8
  · exact fast41Shell37Block9
  · exact fast41Shell37Block10
  · exact fast41Shell37Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell38 : weightedShellBall 2 1727 38 = fast41Shells 38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell39 : weightedShellBall 2 1727 39 = fast41Shells 39 := by decide +kernel

private def fast41Blocks40 : Fin 12 → Ball := ![⟨3728392418,53107193,1863⟩,⟨0,0,1239⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell40Block0 : fourCells 2 1727 40 0 = fast41Blocks40 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell40Block1 : fourCells 2 1727 40 1 = fast41Blocks40 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell40Block2 : fourCells 2 1727 40 2 = fast41Blocks40 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell40Block3 : fourCells 2 1727 40 3 = fast41Blocks40 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell40Block4 : fourCells 2 1727 40 4 = fast41Blocks40 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell40Block5 : fourCells 2 1727 40 5 = fast41Blocks40 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell40Block6 : fourCells 2 1727 40 6 = fast41Blocks40 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell40Block7 : fourCells 2 1727 40 7 = fast41Blocks40 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell40Block8 : fourCells 2 1727 40 8 = fast41Blocks40 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell40Block9 : fourCells 2 1727 40 9 = fast41Blocks40 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell40Block10 : fourCells 2 1727 40 10 = fast41Blocks40 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell40Block11 : fourCells 2 1727 40 11 = fast41Blocks40 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell40 : weightedShellBall 2 1727 40 = fast41Shells 40 := by
  apply shell_from_blocks 2 1727 40 fast41Blocks40 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast41Shell40Block0
  · exact fast41Shell40Block1
  · exact fast41Shell40Block2
  · exact fast41Shell40Block3
  · exact fast41Shell40Block4
  · exact fast41Shell40Block5
  · exact fast41Shell40Block6
  · exact fast41Shell40Block7
  · exact fast41Shell40Block8
  · exact fast41Shell40Block9
  · exact fast41Shell40Block10
  · exact fast41Shell40Block11

private def fast41Blocks41 : Fin 12 → Ball := ![⟨157017895,2180100,2220⟩,⟨0,0,2388⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell41Block0 : fourCells 2 1727 41 0 = fast41Blocks41 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell41Block1 : fourCells 2 1727 41 1 = fast41Blocks41 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell41Block2 : fourCells 2 1727 41 2 = fast41Blocks41 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell41Block3 : fourCells 2 1727 41 3 = fast41Blocks41 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell41Block4 : fourCells 2 1727 41 4 = fast41Blocks41 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell41Block5 : fourCells 2 1727 41 5 = fast41Blocks41 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell41Block6 : fourCells 2 1727 41 6 = fast41Blocks41 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell41Block7 : fourCells 2 1727 41 7 = fast41Blocks41 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell41Block8 : fourCells 2 1727 41 8 = fast41Blocks41 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell41Block9 : fourCells 2 1727 41 9 = fast41Blocks41 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell41Block10 : fourCells 2 1727 41 10 = fast41Blocks41 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell41Block11 : fourCells 2 1727 41 11 = fast41Blocks41 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell41 : weightedShellBall 2 1727 41 = fast41Shells 41 := by
  apply shell_from_blocks 2 1727 41 fast41Blocks41 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast41Shell41Block0
  · exact fast41Shell41Block1
  · exact fast41Shell41Block2
  · exact fast41Shell41Block3
  · exact fast41Shell41Block4
  · exact fast41Shell41Block5
  · exact fast41Shell41Block6
  · exact fast41Shell41Block7
  · exact fast41Shell41Block8
  · exact fast41Shell41Block9
  · exact fast41Shell41Block10
  · exact fast41Shell41Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell42 : weightedShellBall 2 1727 42 = fast41Shells 42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell43 : weightedShellBall 2 1727 43 = fast41Shells 43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell44 : weightedShellBall 2 1727 44 = fast41Shells 44 := by decide +kernel

private def fast41Blocks45 : Fin 12 → Ball := ![⟨438,-3,4504⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell45Block0 : fourCells 2 1727 45 0 = fast41Blocks45 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell45Block1 : fourCells 2 1727 45 1 = fast41Blocks45 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell45Block2 : fourCells 2 1727 45 2 = fast41Blocks45 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell45Block3 : fourCells 2 1727 45 3 = fast41Blocks45 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell45Block4 : fourCells 2 1727 45 4 = fast41Blocks45 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell45Block5 : fourCells 2 1727 45 5 = fast41Blocks45 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell45Block6 : fourCells 2 1727 45 6 = fast41Blocks45 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell45Block7 : fourCells 2 1727 45 7 = fast41Blocks45 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell45Block8 : fourCells 2 1727 45 8 = fast41Blocks45 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell45Block9 : fourCells 2 1727 45 9 = fast41Blocks45 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell45Block10 : fourCells 2 1727 45 10 = fast41Blocks45 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell45Block11 : fourCells 2 1727 45 11 = fast41Blocks45 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell45 : weightedShellBall 2 1727 45 = fast41Shells 45 := by
  apply shell_from_blocks 2 1727 45 fast41Blocks45 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast41Shell45Block0
  · exact fast41Shell45Block1
  · exact fast41Shell45Block2
  · exact fast41Shell45Block3
  · exact fast41Shell45Block4
  · exact fast41Shell45Block5
  · exact fast41Shell45Block6
  · exact fast41Shell45Block7
  · exact fast41Shell45Block8
  · exact fast41Shell45Block9
  · exact fast41Shell45Block10
  · exact fast41Shell45Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell46 : weightedShellBall 2 1727 46 = fast41Shells 46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell47 : weightedShellBall 2 1727 47 = fast41Shells 47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell48 : weightedShellBall 2 1727 48 = fast41Shells 48 := by decide +kernel

private def fast41Blocks49 : Fin 12 → Ball := ![⟨0,0,5947⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell49Block0 : fourCells 2 1727 49 0 = fast41Blocks49 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell49Block1 : fourCells 2 1727 49 1 = fast41Blocks49 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell49Block2 : fourCells 2 1727 49 2 = fast41Blocks49 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell49Block3 : fourCells 2 1727 49 3 = fast41Blocks49 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell49Block4 : fourCells 2 1727 49 4 = fast41Blocks49 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell49Block5 : fourCells 2 1727 49 5 = fast41Blocks49 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell49Block6 : fourCells 2 1727 49 6 = fast41Blocks49 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell49Block7 : fourCells 2 1727 49 7 = fast41Blocks49 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell49Block8 : fourCells 2 1727 49 8 = fast41Blocks49 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell49Block9 : fourCells 2 1727 49 9 = fast41Blocks49 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell49Block10 : fourCells 2 1727 49 10 = fast41Blocks49 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell49Block11 : fourCells 2 1727 49 11 = fast41Blocks49 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell49 : weightedShellBall 2 1727 49 = fast41Shells 49 := by
  apply shell_from_blocks 2 1727 49 fast41Blocks49 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast41Shell49Block0
  · exact fast41Shell49Block1
  · exact fast41Shell49Block2
  · exact fast41Shell49Block3
  · exact fast41Shell49Block4
  · exact fast41Shell49Block5
  · exact fast41Shell49Block6
  · exact fast41Shell49Block7
  · exact fast41Shell49Block8
  · exact fast41Shell49Block9
  · exact fast41Shell49Block10
  · exact fast41Shell49Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast41Blocks50 : Fin 12 → Ball := ![⟨0,0,6263⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell50Block0 : fourCells 2 1727 50 0 = fast41Blocks50 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell50Block1 : fourCells 2 1727 50 1 = fast41Blocks50 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell50Block2 : fourCells 2 1727 50 2 = fast41Blocks50 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell50Block3 : fourCells 2 1727 50 3 = fast41Blocks50 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell50Block4 : fourCells 2 1727 50 4 = fast41Blocks50 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell50Block5 : fourCells 2 1727 50 5 = fast41Blocks50 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell50Block6 : fourCells 2 1727 50 6 = fast41Blocks50 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell50Block7 : fourCells 2 1727 50 7 = fast41Blocks50 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell50Block8 : fourCells 2 1727 50 8 = fast41Blocks50 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell50Block9 : fourCells 2 1727 50 9 = fast41Blocks50 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell50Block10 : fourCells 2 1727 50 10 = fast41Blocks50 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell50Block11 : fourCells 2 1727 50 11 = fast41Blocks50 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell50 : weightedShellBall 2 1727 50 = fast41Shells 50 := by
  apply shell_from_blocks 2 1727 50 fast41Blocks50 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast41Shell50Block0
  · exact fast41Shell50Block1
  · exact fast41Shell50Block2
  · exact fast41Shell50Block3
  · exact fast41Shell50Block4
  · exact fast41Shell50Block5
  · exact fast41Shell50Block6
  · exact fast41Shell50Block7
  · exact fast41Shell50Block8
  · exact fast41Shell50Block9
  · exact fast41Shell50Block10
  · exact fast41Shell50Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell51 : weightedShellBall 2 1727 51 = fast41Shells 51 := by decide +kernel

private def fast41Blocks52 : Fin 12 → Ball := ![⟨0,0,4598⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell52Block0 : fourCells 2 1727 52 0 = fast41Blocks52 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell52Block1 : fourCells 2 1727 52 1 = fast41Blocks52 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell52Block2 : fourCells 2 1727 52 2 = fast41Blocks52 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell52Block3 : fourCells 2 1727 52 3 = fast41Blocks52 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell52Block4 : fourCells 2 1727 52 4 = fast41Blocks52 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell52Block5 : fourCells 2 1727 52 5 = fast41Blocks52 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell52Block6 : fourCells 2 1727 52 6 = fast41Blocks52 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell52Block7 : fourCells 2 1727 52 7 = fast41Blocks52 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell52Block8 : fourCells 2 1727 52 8 = fast41Blocks52 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell52Block9 : fourCells 2 1727 52 9 = fast41Blocks52 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell52Block10 : fourCells 2 1727 52 10 = fast41Blocks52 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell52Block11 : fourCells 2 1727 52 11 = fast41Blocks52 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell52 : weightedShellBall 2 1727 52 = fast41Shells 52 := by
  apply shell_from_blocks 2 1727 52 fast41Blocks52 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast41Shell52Block0
  · exact fast41Shell52Block1
  · exact fast41Shell52Block2
  · exact fast41Shell52Block3
  · exact fast41Shell52Block4
  · exact fast41Shell52Block5
  · exact fast41Shell52Block6
  · exact fast41Shell52Block7
  · exact fast41Shell52Block8
  · exact fast41Shell52Block9
  · exact fast41Shell52Block10
  · exact fast41Shell52Block11

private def fast41Blocks53 : Fin 12 → Ball := ![⟨0,0,5535⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell53Block0 : fourCells 2 1727 53 0 = fast41Blocks53 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell53Block1 : fourCells 2 1727 53 1 = fast41Blocks53 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell53Block2 : fourCells 2 1727 53 2 = fast41Blocks53 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell53Block3 : fourCells 2 1727 53 3 = fast41Blocks53 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell53Block4 : fourCells 2 1727 53 4 = fast41Blocks53 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell53Block5 : fourCells 2 1727 53 5 = fast41Blocks53 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell53Block6 : fourCells 2 1727 53 6 = fast41Blocks53 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell53Block7 : fourCells 2 1727 53 7 = fast41Blocks53 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell53Block8 : fourCells 2 1727 53 8 = fast41Blocks53 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell53Block9 : fourCells 2 1727 53 9 = fast41Blocks53 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell53Block10 : fourCells 2 1727 53 10 = fast41Blocks53 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell53Block11 : fourCells 2 1727 53 11 = fast41Blocks53 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell53 : weightedShellBall 2 1727 53 = fast41Shells 53 := by
  apply shell_from_blocks 2 1727 53 fast41Blocks53 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast41Shell53Block0
  · exact fast41Shell53Block1
  · exact fast41Shell53Block2
  · exact fast41Shell53Block3
  · exact fast41Shell53Block4
  · exact fast41Shell53Block5
  · exact fast41Shell53Block6
  · exact fast41Shell53Block7
  · exact fast41Shell53Block8
  · exact fast41Shell53Block9
  · exact fast41Shell53Block10
  · exact fast41Shell53Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell54 : weightedShellBall 2 1727 54 = fast41Shells 54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell55 : weightedShellBall 2 1727 55 = fast41Shells 55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell56 : weightedShellBall 2 1727 56 = fast41Shells 56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell57 : weightedShellBall 2 1727 57 = fast41Shells 57 := by decide +kernel

private def fast41Blocks58 : Fin 12 → Ball := ![⟨0,0,5469⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell58Block0 : fourCells 2 1727 58 0 = fast41Blocks58 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell58Block1 : fourCells 2 1727 58 1 = fast41Blocks58 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell58Block2 : fourCells 2 1727 58 2 = fast41Blocks58 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell58Block3 : fourCells 2 1727 58 3 = fast41Blocks58 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell58Block4 : fourCells 2 1727 58 4 = fast41Blocks58 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell58Block5 : fourCells 2 1727 58 5 = fast41Blocks58 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell58Block6 : fourCells 2 1727 58 6 = fast41Blocks58 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell58Block7 : fourCells 2 1727 58 7 = fast41Blocks58 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell58Block8 : fourCells 2 1727 58 8 = fast41Blocks58 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell58Block9 : fourCells 2 1727 58 9 = fast41Blocks58 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell58Block10 : fourCells 2 1727 58 10 = fast41Blocks58 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell58Block11 : fourCells 2 1727 58 11 = fast41Blocks58 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell58 : weightedShellBall 2 1727 58 = fast41Shells 58 := by
  apply shell_from_blocks 2 1727 58 fast41Blocks58 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast41Shell58Block0
  · exact fast41Shell58Block1
  · exact fast41Shell58Block2
  · exact fast41Shell58Block3
  · exact fast41Shell58Block4
  · exact fast41Shell58Block5
  · exact fast41Shell58Block6
  · exact fast41Shell58Block7
  · exact fast41Shell58Block8
  · exact fast41Shell58Block9
  · exact fast41Shell58Block10
  · exact fast41Shell58Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell59 : weightedShellBall 2 1727 59 = fast41Shells 59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shell60 : weightedShellBall 2 1727 60 = fast41Shells 60 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast41Shells_correct : ∀ n : Fin 61, weightedShellBall 2 1727 n.val = fast41Shells n := by
  intro n
  fin_cases n
  · exact fast41Shell0
  · exact fast41Shell1
  · exact fast41Shell2
  · exact fast41Shell3
  · exact fast41Shell4
  · exact fast41Shell5
  · exact fast41Shell6
  · exact fast41Shell7
  · exact fast41Shell8
  · exact fast41Shell9
  · exact fast41Shell10
  · exact fast41Shell11
  · exact fast41Shell12
  · exact fast41Shell13
  · exact fast41Shell14
  · exact fast41Shell15
  · exact fast41Shell16
  · exact fast41Shell17
  · exact fast41Shell18
  · exact fast41Shell19
  · exact fast41Shell20
  · exact fast41Shell21
  · exact fast41Shell22
  · exact fast41Shell23
  · exact fast41Shell24
  · exact fast41Shell25
  · exact fast41Shell26
  · exact fast41Shell27
  · exact fast41Shell28
  · exact fast41Shell29
  · exact fast41Shell30
  · exact fast41Shell31
  · exact fast41Shell32
  · exact fast41Shell33
  · exact fast41Shell34
  · exact fast41Shell35
  · exact fast41Shell36
  · exact fast41Shell37
  · exact fast41Shell38
  · exact fast41Shell39
  · exact fast41Shell40
  · exact fast41Shell41
  · exact fast41Shell42
  · exact fast41Shell43
  · exact fast41Shell44
  · exact fast41Shell45
  · exact fast41Shell46
  · exact fast41Shell47
  · exact fast41Shell48
  · exact fast41Shell49
  · exact fast41Shell50
  · exact fast41Shell51
  · exact fast41Shell52
  · exact fast41Shell53
  · exact fast41Shell54
  · exact fast41Shell55
  · exact fast41Shell56
  · exact fast41Shell57
  · exact fast41Shell58
  · exact fast41Shell59
  · exact fast41Shell60

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private def endpointCert41 : endpointGuard 2 0 true := by
  have h := endpointSum_eq_table 2 1727 fast41Shells fast41Shells_correct
  unfold endpointGuard
  rw [show endpointMilli 2 0 true = 1727 by decide, h]
  decide +kernel

end A263979EndpointRuntime
namespace A263979EndpointRuntime

def fast42Shells : Fin 61 → Ball := ![⟨0,0,0⟩,⟨2468592794238888292586595178070376505692459583524704818374139532,-17192015697309992277504858932185555945208043648349909859845613552,64617391028344⟩,⟨-12507262375310538755843512286333570136833057548599796459890566656,-170425604577863288169389306958104400631817157712512794424622840320,45729089435648⟩,⟨0,0,0⟩,⟨8248999888669081098727438066422017503181389949195857544274214912,6474158733891938297280635876509311377212562529544145184595902464,32429625950208⟩,⟨1744775140110605339968478779153807765774944154475146777806941024,982787324446918420552455436000259335753982047922799688896532560,206633830045048⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-991156874966346280065335005337956603120221922170824263991296,-305906963983040142819836448109669387119136694420792402771968,23954921095168⟩,⟨76596132910221356174725629461973717453848489110897965143196,20559768536828731939855312492242189349825777437469503236652,62071700831496⟩,⟨-8365895167406992599852837885510593804850234643838817962496,-1986742189035072252609012460270234223099111792938650179072,151298576683520⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨2335153168173956935979982985504180593835928684001247888,412043893902371269789786586329644906212994223959653680,981401933419488⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨365592195988999132841268492625940466941651897548800,51312902335827453038306910852098070922035038519296,17006594097152⟩,⟨-41725834510218776722777038817440153699471409934712,-5482425685776016527202861510347273949110932165736,67751277015912⟩,⟨-1219585620875306005931156376335760378793605668352,-150621779210415739916871333703668850350013847040,43919440655616⟩,⟨0,0,0⟩,⟨5759956136671632989580267190544208142966259712,635082914641765192801295455299628223500615680,106178604335104⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨2193475588230029883203927379342369898920,190699170576149752676941644650564793300,630840536079024⟩,⟨-130434352665923185475403890297208415744,-10879533720939160651454222280618260480,714806583873536⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-3678782498269587697912787627887992,-273530920130368963495879658793824,280579046588856⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-1657536744683310589098231595008,-111171098096397353331229458432,13606456393728⟩,⟨0,0,0⟩,⟨8189541456310316016189341696,515597457997450671603321344,53539496457216⟩,⟨0,0,0⟩,⟨10361202012088131164405760,614634975070287994699776,36648307408896⟩,⟨-409814995448887205354952,-23628004234544210287024,26339591240864⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-91658257435052736512,-4874021291606147072,88066687500288⟩,⟨-1431644043153140544,-74207005273244984,47565915496288⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨21286456856784,-49968208584,279222349567392⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,402947552995512⟩,⟨0,0,618796001131008⟩,⟨0,0,0⟩,⟨0,0,726625428996096⟩,⟨0,0,1337952597068672⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,354272212244992⟩,⟨0,0,0⟩,⟨0,0,0⟩]

end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell0 : weightedShellBall 2 6447 0 = fast42Shells 0 := by decide +kernel

private def fast42Blocks1 : Fin 12 → Ball := ![⟨554989828395813259837996769866539354187206490112637047813744557,42115716234888521137350661560868601528067779725264035032691722947,2411⟩,⟨-57345559253568856462364932049993862756004589127057282843635135997,-27585051971698166674232894461253370141875833709009081228953769384,4283⟩,⟨61537347799498041746841277976323615359528225590795121433813042285,-44246456336484232274345356140646385717535305444202551086922275546,7231⟩,⟨1030550956619355633286491528606811626653718538578182667786469583,26346611759618370215159302509841216915325600680051605030859462434,6708⟩,⟨-5230203516965671524858934130098429763286480254901121488002820423,-880981718919825260335109173160807957494808174633515472927509133,71593⟩,⟨69715523112286763393174065672653815999122767848836656392169228,-48508091063970753971657352045577348927438513401989880733166934,424058⟩,⟨306881144142712379476725737668120764034185297697316947172927,666210154067652021867739289186813026085157080357311190119856,8124961⟩,⟨-19675637774397775641525915236513636623024240057517623345,-10821988384973935267433130214302594561530863445195533044,49638133⟩,⟨247719029879948530030396597663009455817565068825812,-273726049134027948249062957822570347847241356345180,2069941694⟩,⟨-6398601514645756896956103497906756960088,39879442127157112341582268441566323344792,11678970102⟩,⟨-2145745252725120974187315349656,-956740015083626068049937454196,2629098129804⟩,⟨0,0,13511442436108⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell1Block0 : fourCells 2 6447 1 0 = fast42Blocks1 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell1Block1 : fourCells 2 6447 1 1 = fast42Blocks1 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell1Block2 : fourCells 2 6447 1 2 = fast42Blocks1 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell1Block3 : fourCells 2 6447 1 3 = fast42Blocks1 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell1Block4 : fourCells 2 6447 1 4 = fast42Blocks1 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell1Block5 : fourCells 2 6447 1 5 = fast42Blocks1 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell1Block6 : fourCells 2 6447 1 6 = fast42Blocks1 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell1Block7 : fourCells 2 6447 1 7 = fast42Blocks1 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell1Block8 : fourCells 2 6447 1 8 = fast42Blocks1 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell1Block9 : fourCells 2 6447 1 9 = fast42Blocks1 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell1Block10 : fourCells 2 6447 1 10 = fast42Blocks1 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell1Block11 : fourCells 2 6447 1 11 = fast42Blocks1 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell1 : weightedShellBall 2 6447 1 = fast42Shells 1 := by
  apply shell_from_blocks 2 6447 1 fast42Blocks1 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast42Shell1Block0
  · exact fast42Shell1Block1
  · exact fast42Shell1Block2
  · exact fast42Shell1Block3
  · exact fast42Shell1Block4
  · exact fast42Shell1Block5
  · exact fast42Shell1Block6
  · exact fast42Shell1Block7
  · exact fast42Shell1Block8
  · exact fast42Shell1Block9
  · exact fast42Shell1Block10
  · exact fast42Shell1Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast42Blocks2 : Fin 12 → Ball := ![⟨310382073178078107538762957632483376603400369058524414355732546,777757907236823771576880532907625039111846253317144484033199220,121⟩,⟨-285239691455532473075822482293622819505139005932340848872224918,-59180490371404977252175073833532963050707113025558731492984723,130⟩,⟨23387796956839872219632176478660438585400571869170132338436176,-53730718913073059193376208748186817636470629776065810685111516,918⟩,⟨334276049068410968746981196829139085453537586997006696350698,876805550226595097988904344098289280483630859834639774681491,4806⟩,⟨-7961243382407765715989632790165787547899692609016392891391,1514561820742194861252148589476875978561705103342981586713,94405⟩,⟨168483007520880180587582357216264269811903306580816847,-182117988747346508227679811696194212232182088319392661,573193⟩,⟨2274608530306436888005259381771778542003427766230,3385734844256624715555160688884842296535265232293,21783128⟩,⟨-410537539839088285709823542028314747164,-174910533432620873811749217855615614341,130624275⟩,⟨15978076226392572985102208502,-20456715791626851412720413506,27811429120⟩,⟨0,0,150664745512⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell2Block0 : fourCells 2 6447 2 0 = fast42Blocks2 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell2Block1 : fourCells 2 6447 2 1 = fast42Blocks2 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell2Block2 : fourCells 2 6447 2 2 = fast42Blocks2 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell2Block3 : fourCells 2 6447 2 3 = fast42Blocks2 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell2Block4 : fourCells 2 6447 2 4 = fast42Blocks2 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell2Block5 : fourCells 2 6447 2 5 = fast42Blocks2 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell2Block6 : fourCells 2 6447 2 6 = fast42Blocks2 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell2Block7 : fourCells 2 6447 2 7 = fast42Blocks2 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell2Block8 : fourCells 2 6447 2 8 = fast42Blocks2 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell2Block9 : fourCells 2 6447 2 9 = fast42Blocks2 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell2Block10 : fourCells 2 6447 2 10 = fast42Blocks2 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell2Block11 : fourCells 2 6447 2 11 = fast42Blocks2 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell2 : weightedShellBall 2 6447 2 = fast42Shells 2 := by
  apply shell_from_blocks 2 6447 2 fast42Blocks2 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast42Shell2Block0
  · exact fast42Shell2Block1
  · exact fast42Shell2Block2
  · exact fast42Shell2Block3
  · exact fast42Shell2Block4
  · exact fast42Shell2Block5
  · exact fast42Shell2Block6
  · exact fast42Shell2Block7
  · exact fast42Shell2Block8
  · exact fast42Shell2Block9
  · exact fast42Shell2Block10
  · exact fast42Shell2Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell3 : weightedShellBall 2 6447 3 = fast42Shells 3 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast42Blocks4 : Fin 12 → Ball := ![⟨513766319107545931612712554766363139059051728694992798069359,393993760845659506739449186232693695281990684990167951806857,76⟩,⟨-10292305824063600929462413541352430769400397351775135212294,1246925766447650353167751553806163877715609625608180369647,119⟩,⟨4982324124262789579143898184037217612034924042499794806,-89398993686442528628829689915160104173586693320342102077,1175⟩,⟨1503585741584466110261125760682167396009052591468299,2291960546410001643594150468218660761986153271492544,6458⟩,⟨-42365652547506596761341895397427722272319254967,15363615896744735053057450819012734244681123059,252581⟩,⟨2969758706375704248181975345827711285,-3935603686926086417560095521421850481,1507772⟩,⟨176748629491111962464491030,225849476520906289821774947,292916296⟩,⟨0,0,1684662810⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell4Block0 : fourCells 2 6447 4 0 = fast42Blocks4 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell4Block1 : fourCells 2 6447 4 1 = fast42Blocks4 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell4Block2 : fourCells 2 6447 4 2 = fast42Blocks4 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell4Block3 : fourCells 2 6447 4 3 = fast42Blocks4 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell4Block4 : fourCells 2 6447 4 4 = fast42Blocks4 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell4Block5 : fourCells 2 6447 4 5 = fast42Blocks4 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell4Block6 : fourCells 2 6447 4 6 = fast42Blocks4 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell4Block7 : fourCells 2 6447 4 7 = fast42Blocks4 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell4Block8 : fourCells 2 6447 4 8 = fast42Blocks4 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell4Block9 : fourCells 2 6447 4 9 = fast42Blocks4 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell4Block10 : fourCells 2 6447 4 10 = fast42Blocks4 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell4Block11 : fourCells 2 6447 4 11 = fast42Blocks4 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell4 : weightedShellBall 2 6447 4 = fast42Shells 4 := by
  apply shell_from_blocks 2 6447 4 fast42Blocks4 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast42Shell4Block0
  · exact fast42Shell4Block1
  · exact fast42Shell4Block2
  · exact fast42Shell4Block3
  · exact fast42Shell4Block4
  · exact fast42Shell4Block5
  · exact fast42Shell4Block6
  · exact fast42Shell4Block7
  · exact fast42Shell4Block8
  · exact fast42Shell4Block9
  · exact fast42Shell4Block10
  · exact fast42Shell4Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast42Blocks5 : Fin 12 → Ball := ![⟨18626758780406624612762921958280840578935061079327954928172,10437910544290988663848272280587180591286689074208609996253,76⟩,⟨-70057641572931245000167272490419116631146904691274494712,14734354725104469261777168892549121197403128196646812183,121⟩,⟨-1358977963749879105999085374591252209434775998072733,-129323910489940036311840147917119387210076388200416781,1422⟩,⟨100508690867932342512022739452650295548736697622,140274628336299474110149067820131323409723959211,7899⟩,⟨-114583296557673537836574470549094162772045,45437315039443553887314389059593207764645,459782⟩,⟨14876353515703785393207526210,-20509424752483874332397238648,2718530⟩,⟨1731643305712362,2150673590192827,1216927092⟩,⟨0,0,977556205⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell5Block0 : fourCells 2 6447 5 0 = fast42Blocks5 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell5Block1 : fourCells 2 6447 5 1 = fast42Blocks5 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell5Block2 : fourCells 2 6447 5 2 = fast42Blocks5 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell5Block3 : fourCells 2 6447 5 3 = fast42Blocks5 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell5Block4 : fourCells 2 6447 5 4 = fast42Blocks5 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell5Block5 : fourCells 2 6447 5 5 = fast42Blocks5 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell5Block6 : fourCells 2 6447 5 6 = fast42Blocks5 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell5Block7 : fourCells 2 6447 5 7 = fast42Blocks5 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell5Block8 : fourCells 2 6447 5 8 = fast42Blocks5 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell5Block9 : fourCells 2 6447 5 9 = fast42Blocks5 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell5Block10 : fourCells 2 6447 5 10 = fast42Blocks5 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell5Block11 : fourCells 2 6447 5 11 = fast42Blocks5 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell5 : weightedShellBall 2 6447 5 = fast42Shells 5 := by
  apply shell_from_blocks 2 6447 5 fast42Blocks5 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast42Shell5Block0
  · exact fast42Shell5Block1
  · exact fast42Shell5Block2
  · exact fast42Shell5Block3
  · exact fast42Shell5Block4
  · exact fast42Shell5Block5
  · exact fast42Shell5Block6
  · exact fast42Shell5Block7
  · exact fast42Shell5Block8
  · exact fast42Shell5Block9
  · exact fast42Shell5Block10
  · exact fast42Shell5Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell6 : weightedShellBall 2 6447 6 = fast42Shells 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell7 : weightedShellBall 2 6447 7 = fast42Shells 7 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast42Blocks8 : Fin 12 → Ball := ![⟨945269438005800165361118101415525957545463615168887643,291725603076986692364444852230283347895634365258977268,80⟩,⟨-28582769114704088308574878624826816660779231305021,10012178655486680953081530192731286737972944761654,138⟩,⟨-51800169191560465012742422437982040893053887,-495205031165371121616495692223727246247981668,2948⟩,⟨34281911281808490334859802476265978,42333081758143518803695716907662398,16795⟩,⟨-2892740388774620108738492,1293097029194277215979841,3389145⟩,⟨0,0,19436087⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell8Block0 : fourCells 2 6447 8 0 = fast42Blocks8 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell8Block1 : fourCells 2 6447 8 1 = fast42Blocks8 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell8Block2 : fourCells 2 6447 8 2 = fast42Blocks8 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell8Block3 : fourCells 2 6447 8 3 = fast42Blocks8 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell8Block4 : fourCells 2 6447 8 4 = fast42Blocks8 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell8Block5 : fourCells 2 6447 8 5 = fast42Blocks8 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell8Block6 : fourCells 2 6447 8 6 = fast42Blocks8 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell8Block7 : fourCells 2 6447 8 7 = fast42Blocks8 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell8Block8 : fourCells 2 6447 8 8 = fast42Blocks8 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell8Block9 : fourCells 2 6447 8 9 = fast42Blocks8 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell8Block10 : fourCells 2 6447 8 10 = fast42Blocks8 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell8Block11 : fourCells 2 6447 8 11 = fast42Blocks8 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell8 : weightedShellBall 2 6447 8 = fast42Shells 8 := by
  apply shell_from_blocks 2 6447 8 fast42Blocks8 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast42Shell8Block0
  · exact fast42Shell8Block1
  · exact fast42Shell8Block2
  · exact fast42Shell8Block3
  · exact fast42Shell8Block4
  · exact fast42Shell8Block5
  · exact fast42Shell8Block6
  · exact fast42Shell8Block7
  · exact fast42Shell8Block8
  · exact fast42Shell8Block9
  · exact fast42Shell8Block10
  · exact fast42Shell8Block11

private def fast42Blocks9 : Fin 12 → Ball := ![⟨36032507573686432265674160651714578655390074539035708,9671623922719430088407741552529048257598571662628264,81⟩,⟨-223223010270586924211187144835307946619047989808,84008430936630029248099701514958214066575660062,154⟩,⟨-98507633089013346024307839282938210771333,-811565261714154388182380833766422175226446,3915⟩,⟨2472172296697644643793957965060,2987777569880927046442149972191,22374⟩,⟨-8884142084805343988,4053900495042675172,6861990⟩,⟨0,0,22311200⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell9Block0 : fourCells 2 6447 9 0 = fast42Blocks9 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell9Block1 : fourCells 2 6447 9 1 = fast42Blocks9 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell9Block2 : fourCells 2 6447 9 2 = fast42Blocks9 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell9Block3 : fourCells 2 6447 9 3 = fast42Blocks9 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell9Block4 : fourCells 2 6447 9 4 = fast42Blocks9 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell9Block5 : fourCells 2 6447 9 5 = fast42Blocks9 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell9Block6 : fourCells 2 6447 9 6 = fast42Blocks9 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell9Block7 : fourCells 2 6447 9 7 = fast42Blocks9 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell9Block8 : fourCells 2 6447 9 8 = fast42Blocks9 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell9Block9 : fourCells 2 6447 9 9 = fast42Blocks9 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell9Block10 : fourCells 2 6447 9 10 = fast42Blocks9 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell9Block11 : fourCells 2 6447 9 11 = fast42Blocks9 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell9 : weightedShellBall 2 6447 9 = fast42Shells 9 := by
  apply shell_from_blocks 2 6447 9 fast42Blocks9 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast42Shell9Block0
  · exact fast42Shell9Block1
  · exact fast42Shell9Block2
  · exact fast42Shell9Block3
  · exact fast42Shell9Block4
  · exact fast42Shell9Block5
  · exact fast42Shell9Block6
  · exact fast42Shell9Block7
  · exact fast42Shell9Block8
  · exact fast42Shell9Block9
  · exact fast42Shell9Block10
  · exact fast42Shell9Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast42Blocks10 : Fin 12 → Ball := ![⟨1390254388220754390656703587895107926435015809262462,330158050437625067588429885626463961812778822201183,85⟩,⟨-1771965847683518946047089574388236249240752460,703750666305838001354953848400582691061908226,155⟩,⟨-181749970432442817531131973894768321497,-1349699523855307266137941951672903114669,5271⟩,⟨180250564642649746427148300,214177130030916673871706569,30183⟩,⟨-27675783811944,12834066943318,14069878⟩,⟨0,0,11037373⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell10Block0 : fourCells 2 6447 10 0 = fast42Blocks10 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell10Block1 : fourCells 2 6447 10 1 = fast42Blocks10 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell10Block2 : fourCells 2 6447 10 2 = fast42Blocks10 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell10Block3 : fourCells 2 6447 10 3 = fast42Blocks10 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell10Block4 : fourCells 2 6447 10 4 = fast42Blocks10 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell10Block5 : fourCells 2 6447 10 5 = fast42Blocks10 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell10Block6 : fourCells 2 6447 10 6 = fast42Blocks10 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell10Block7 : fourCells 2 6447 10 7 = fast42Blocks10 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell10Block8 : fourCells 2 6447 10 8 = fast42Blocks10 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell10Block9 : fourCells 2 6447 10 9 = fast42Blocks10 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell10Block10 : fourCells 2 6447 10 10 = fast42Blocks10 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell10Block11 : fourCells 2 6447 10 11 = fast42Blocks10 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell10 : weightedShellBall 2 6447 10 = fast42Shells 10 := by
  apply shell_from_blocks 2 6447 10 fast42Blocks10 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast42Shell10Block0
  · exact fast42Shell10Block1
  · exact fast42Shell10Block2
  · exact fast42Shell10Block3
  · exact fast42Shell10Block4
  · exact fast42Shell10Block5
  · exact fast42Shell10Block6
  · exact fast42Shell10Block7
  · exact fast42Shell10Block8
  · exact fast42Shell10Block9
  · exact fast42Shell10Block10
  · exact fast42Shell10Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell11 : weightedShellBall 2 6447 11 = fast42Shells 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell12 : weightedShellBall 2 6447 12 = fast42Shells 12 := by decide +kernel

private def fast42Blocks13 : Fin 12 → Ball := ![⟨84468887046994914601351413470451088679514644392,14904755815980366522565784628116805794854872476,92⟩,⟨-949815080036912551335635333421423055122,418187601609640917299802571474763442677,194⟩,⟨-1069727497965904019165254302385,-6609663323350339900064614336385,13720⟩,⟨73388961049661,84235731409542,78303⟩,⟨0,0,35407687⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell13Block0 : fourCells 2 6447 13 0 = fast42Blocks13 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell13Block1 : fourCells 2 6447 13 1 = fast42Blocks13 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell13Block2 : fourCells 2 6447 13 2 = fast42Blocks13 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell13Block3 : fourCells 2 6447 13 3 = fast42Blocks13 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell13Block4 : fourCells 2 6447 13 4 = fast42Blocks13 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell13Block5 : fourCells 2 6447 13 5 = fast42Blocks13 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell13Block6 : fourCells 2 6447 13 6 = fast42Blocks13 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell13Block7 : fourCells 2 6447 13 7 = fast42Blocks13 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell13Block8 : fourCells 2 6447 13 8 = fast42Blocks13 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell13Block9 : fourCells 2 6447 13 9 = fast42Blocks13 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell13Block10 : fourCells 2 6447 13 10 = fast42Blocks13 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell13Block11 : fourCells 2 6447 13 11 = fast42Blocks13 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell13 : weightedShellBall 2 6447 13 = fast42Shells 13 := by
  apply shell_from_blocks 2 6447 13 fast42Blocks13 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast42Shell13Block0
  · exact fast42Shell13Block1
  · exact fast42Shell13Block2
  · exact fast42Shell13Block3
  · exact fast42Shell13Block4
  · exact fast42Shell13Block5
  · exact fast42Shell13Block6
  · exact fast42Shell13Block7
  · exact fast42Shell13Block8
  · exact fast42Shell13Block9
  · exact fast42Shell13Block10
  · exact fast42Shell13Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell14 : weightedShellBall 2 6447 14 = fast42Shells 14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell15 : weightedShellBall 2 6447 15 = fast42Shells 15 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast42Blocks16 : Fin 12 → Ball := ![⟨5447748244190105552870672509213819005979887,764621828775594789029533896827169395550711,106⟩,⟨-545284909778256741745016809844577,254732010133982068444871954933786,259⟩,⟨-6153830060049949313610,-34463343369544671028933,38067⟩,⟨0,0,214986⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell16Block0 : fourCells 2 6447 16 0 = fast42Blocks16 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell16Block1 : fourCells 2 6447 16 1 = fast42Blocks16 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell16Block2 : fourCells 2 6447 16 2 = fast42Blocks16 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell16Block3 : fourCells 2 6447 16 3 = fast42Blocks16 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell16Block4 : fourCells 2 6447 16 4 = fast42Blocks16 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell16Block5 : fourCells 2 6447 16 5 = fast42Blocks16 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell16Block6 : fourCells 2 6447 16 6 = fast42Blocks16 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell16Block7 : fourCells 2 6447 16 7 = fast42Blocks16 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell16Block8 : fourCells 2 6447 16 8 = fast42Blocks16 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell16Block9 : fourCells 2 6447 16 9 = fast42Blocks16 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell16Block10 : fourCells 2 6447 16 10 = fast42Blocks16 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell16Block11 : fourCells 2 6447 16 11 = fast42Blocks16 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell16 : weightedShellBall 2 6447 16 = fast42Shells 16 := by
  apply shell_from_blocks 2 6447 16 fast42Blocks16 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast42Shell16Block0
  · exact fast42Shell16Block1
  · exact fast42Shell16Block2
  · exact fast42Shell16Block3
  · exact fast42Shell16Block4
  · exact fast42Shell16Block5
  · exact fast42Shell16Block6
  · exact fast42Shell16Block7
  · exact fast42Shell16Block8
  · exact fast42Shell16Block9
  · exact fast42Shell16Block10
  · exact fast42Shell16Block11

private def fast42Blocks17 : Fin 12 → Ball := ![⟨220561375334370043470237714153337916479746,28979920078324866471100959777639758630777,112⟩,⟨-4579755941664814679168232081710,2170768859682985566521278797630,289⟩,⟨-11029952888436566755,-60342212965361313764,54016⟩,⟨0,0,303714⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell17Block0 : fourCells 2 6447 17 0 = fast42Blocks17 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell17Block1 : fourCells 2 6447 17 1 = fast42Blocks17 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell17Block2 : fourCells 2 6447 17 2 = fast42Blocks17 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell17Block3 : fourCells 2 6447 17 3 = fast42Blocks17 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell17Block4 : fourCells 2 6447 17 4 = fast42Blocks17 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell17Block5 : fourCells 2 6447 17 5 = fast42Blocks17 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell17Block6 : fourCells 2 6447 17 6 = fast42Blocks17 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell17Block7 : fourCells 2 6447 17 7 = fast42Blocks17 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell17Block8 : fourCells 2 6447 17 8 = fast42Blocks17 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell17Block9 : fourCells 2 6447 17 9 = fast42Blocks17 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell17Block10 : fourCells 2 6447 17 10 = fast42Blocks17 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell17Block11 : fourCells 2 6447 17 11 = fast42Blocks17 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell17 : weightedShellBall 2 6447 17 = fast42Shells 17 := by
  apply shell_from_blocks 2 6447 17 fast42Blocks17 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast42Shell17Block0
  · exact fast42Shell17Block1
  · exact fast42Shell17Block2
  · exact fast42Shell17Block3
  · exact fast42Shell17Block4
  · exact fast42Shell17Block5
  · exact fast42Shell17Block6
  · exact fast42Shell17Block7
  · exact fast42Shell17Block8
  · exact fast42Shell17Block9
  · exact fast42Shell17Block10
  · exact fast42Shell17Block11

private def fast42Blocks18 : Fin 12 → Ball := ![⟨8964318393885099503390389173952698563161,1107115041991175155936652504938149969539,121⟩,⟨-38625321555359303279011116205,18542731938643179276063929215,325⟩,⟨-19784772215826094,-106063390911882764,76939⟩,⟨0,0,245436⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell18Block0 : fourCells 2 6447 18 0 = fast42Blocks18 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell18Block1 : fourCells 2 6447 18 1 = fast42Blocks18 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell18Block2 : fourCells 2 6447 18 2 = fast42Blocks18 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell18Block3 : fourCells 2 6447 18 3 = fast42Blocks18 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell18Block4 : fourCells 2 6447 18 4 = fast42Blocks18 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell18Block5 : fourCells 2 6447 18 5 = fast42Blocks18 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell18Block6 : fourCells 2 6447 18 6 = fast42Blocks18 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell18Block7 : fourCells 2 6447 18 7 = fast42Blocks18 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell18Block8 : fourCells 2 6447 18 8 = fast42Blocks18 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell18Block9 : fourCells 2 6447 18 9 = fast42Blocks18 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell18Block10 : fourCells 2 6447 18 10 = fast42Blocks18 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell18Block11 : fourCells 2 6447 18 11 = fast42Blocks18 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell18 : weightedShellBall 2 6447 18 = fast42Shells 18 := by
  apply shell_from_blocks 2 6447 18 fast42Blocks18 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast42Shell18Block0
  · exact fast42Shell18Block1
  · exact fast42Shell18Block2
  · exact fast42Shell18Block3
  · exact fast42Shell18Block4
  · exact fast42Shell18Block5
  · exact fast42Shell18Block6
  · exact fast42Shell18Block7
  · exact fast42Shell18Block8
  · exact fast42Shell18Block9
  · exact fast42Shell18Block10
  · exact fast42Shell18Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell19 : weightedShellBall 2 6447 19 = fast42Shells 19 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast42Blocks20 : Fin 12 → Ball := ![⟨14956173861778471403084761214237920470,1649042156335979826452874309069101243,140⟩,⟨-2776922454869637953789059,1361759458741920661910990,416⟩,⟨-63835638833,-330955052938,157587⟩,⟨0,0,117558⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell20Block0 : fourCells 2 6447 20 0 = fast42Blocks20 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell20Block1 : fourCells 2 6447 20 1 = fast42Blocks20 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell20Block2 : fourCells 2 6447 20 2 = fast42Blocks20 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell20Block3 : fourCells 2 6447 20 3 = fast42Blocks20 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell20Block4 : fourCells 2 6447 20 4 = fast42Blocks20 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell20Block5 : fourCells 2 6447 20 5 = fast42Blocks20 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell20Block6 : fourCells 2 6447 20 6 = fast42Blocks20 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell20Block7 : fourCells 2 6447 20 7 = fast42Blocks20 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell20Block8 : fourCells 2 6447 20 8 = fast42Blocks20 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell20Block9 : fourCells 2 6447 20 9 = fast42Blocks20 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell20Block10 : fourCells 2 6447 20 10 = fast42Blocks20 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell20Block11 : fourCells 2 6447 20 11 = fast42Blocks20 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell20 : weightedShellBall 2 6447 20 = fast42Shells 20 := by
  apply shell_from_blocks 2 6447 20 fast42Blocks20 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast42Shell20Block0
  · exact fast42Shell20Block1
  · exact fast42Shell20Block2
  · exact fast42Shell20Block3
  · exact fast42Shell20Block4
  · exact fast42Shell20Block5
  · exact fast42Shell20Block6
  · exact fast42Shell20Block7
  · exact fast42Shell20Block8
  · exact fast42Shell20Block9
  · exact fast42Shell20Block10
  · exact fast42Shell20Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell21 : weightedShellBall 2 6447 21 = fast42Shells 21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell22 : weightedShellBall 2 6447 22 = fast42Shells 22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell23 : weightedShellBall 2 6447 23 = fast42Shells 23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell24 : weightedShellBall 2 6447 24 = fast42Shells 24 := by decide +kernel

private def fast42Blocks25 : Fin 12 → Ball := ![⟨1778158786197542674574479602538,154591830198660812074827681920,233⟩,⟨-127577339514108,64927467985655,838⟩,⟨0,0,510325⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell25Block0 : fourCells 2 6447 25 0 = fast42Blocks25 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell25Block1 : fourCells 2 6447 25 1 = fast42Blocks25 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell25Block2 : fourCells 2 6447 25 2 = fast42Blocks25 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell25Block3 : fourCells 2 6447 25 3 = fast42Blocks25 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell25Block4 : fourCells 2 6447 25 4 = fast42Blocks25 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell25Block5 : fourCells 2 6447 25 5 = fast42Blocks25 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell25Block6 : fourCells 2 6447 25 6 = fast42Blocks25 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell25Block7 : fourCells 2 6447 25 7 = fast42Blocks25 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell25Block8 : fourCells 2 6447 25 8 = fast42Blocks25 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell25Block9 : fourCells 2 6447 25 9 = fast42Blocks25 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell25Block10 : fourCells 2 6447 25 10 = fast42Blocks25 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell25Block11 : fourCells 2 6447 25 11 = fast42Blocks25 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell25 : weightedShellBall 2 6447 25 = fast42Shells 25 := by
  apply shell_from_blocks 2 6447 25 fast42Blocks25 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast42Shell25Block0
  · exact fast42Shell25Block1
  · exact fast42Shell25Block2
  · exact fast42Shell25Block3
  · exact fast42Shell25Block4
  · exact fast42Shell25Block5
  · exact fast42Shell25Block6
  · exact fast42Shell25Block7
  · exact fast42Shell25Block8
  · exact fast42Shell25Block9
  · exact fast42Shell25Block10
  · exact fast42Shell25Block11

private def fast42Blocks26 : Fin 12 → Ball := ![⟨73721371823818280147956391281,6149102090960633990655025132,263⟩,⟨-1098816673574,562347305808,974⟩,⟨0,0,402771⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell26Block0 : fourCells 2 6447 26 0 = fast42Blocks26 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell26Block1 : fourCells 2 6447 26 1 = fast42Blocks26 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell26Block2 : fourCells 2 6447 26 2 = fast42Blocks26 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell26Block3 : fourCells 2 6447 26 3 = fast42Blocks26 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell26Block4 : fourCells 2 6447 26 4 = fast42Blocks26 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell26Block5 : fourCells 2 6447 26 5 = fast42Blocks26 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell26Block6 : fourCells 2 6447 26 6 = fast42Blocks26 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell26Block7 : fourCells 2 6447 26 7 = fast42Blocks26 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell26Block8 : fourCells 2 6447 26 8 = fast42Blocks26 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell26Block9 : fourCells 2 6447 26 9 = fast42Blocks26 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell26Block10 : fourCells 2 6447 26 10 = fast42Blocks26 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell26Block11 : fourCells 2 6447 26 11 = fast42Blocks26 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell26 : weightedShellBall 2 6447 26 = fast42Shells 26 := by
  apply shell_from_blocks 2 6447 26 fast42Blocks26 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast42Shell26Block0
  · exact fast42Shell26Block1
  · exact fast42Shell26Block2
  · exact fast42Shell26Block3
  · exact fast42Shell26Block4
  · exact fast42Shell26Block5
  · exact fast42Shell26Block6
  · exact fast42Shell26Block7
  · exact fast42Shell26Block8
  · exact fast42Shell26Block9
  · exact fast42Shell26Block10
  · exact fast42Shell26Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell27 : weightedShellBall 2 6447 27 = fast42Shells 27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell28 : weightedShellBall 2 6447 28 = fast42Shells 28 := by decide +kernel

private def fast42Blocks29 : Fin 12 → Ball := ![⟨5302680510932198859509124,394273670703531775050939,391⟩,⟨-708843,367993,1563⟩,⟨0,0,402479⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell29Block0 : fourCells 2 6447 29 0 = fast42Blocks29 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell29Block1 : fourCells 2 6447 29 1 = fast42Blocks29 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell29Block2 : fourCells 2 6447 29 2 = fast42Blocks29 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell29Block3 : fourCells 2 6447 29 3 = fast42Blocks29 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell29Block4 : fourCells 2 6447 29 4 = fast42Blocks29 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell29Block5 : fourCells 2 6447 29 5 = fast42Blocks29 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell29Block6 : fourCells 2 6447 29 6 = fast42Blocks29 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell29Block7 : fourCells 2 6447 29 7 = fast42Blocks29 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell29Block8 : fourCells 2 6447 29 8 = fast42Blocks29 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell29Block9 : fourCells 2 6447 29 9 = fast42Blocks29 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell29Block10 : fourCells 2 6447 29 10 = fast42Blocks29 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell29Block11 : fourCells 2 6447 29 11 = fast42Blocks29 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell29 : weightedShellBall 2 6447 29 = fast42Shells 29 := by
  apply shell_from_blocks 2 6447 29 fast42Blocks29 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast42Shell29Block0
  · exact fast42Shell29Block1
  · exact fast42Shell29Block2
  · exact fast42Shell29Block3
  · exact fast42Shell29Block4
  · exact fast42Shell29Block5
  · exact fast42Shell29Block6
  · exact fast42Shell29Block7
  · exact fast42Shell29Block8
  · exact fast42Shell29Block9
  · exact fast42Shell29Block10
  · exact fast42Shell29Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell30 : weightedShellBall 2 6447 30 = fast42Shells 30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell31 : weightedShellBall 2 6447 31 = fast42Shells 31 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast42Blocks32 : Fin 12 → Ball := ![⟨385925347144554971973,25884038325491676417,610⟩,⟨0,0,2558⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell32Block0 : fourCells 2 6447 32 0 = fast42Blocks32 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell32Block1 : fourCells 2 6447 32 1 = fast42Blocks32 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell32Block2 : fourCells 2 6447 32 2 = fast42Blocks32 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell32Block3 : fourCells 2 6447 32 3 = fast42Blocks32 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell32Block4 : fourCells 2 6447 32 4 = fast42Blocks32 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell32Block5 : fourCells 2 6447 32 5 = fast42Blocks32 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell32Block6 : fourCells 2 6447 32 6 = fast42Blocks32 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell32Block7 : fourCells 2 6447 32 7 = fast42Blocks32 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell32Block8 : fourCells 2 6447 32 8 = fast42Blocks32 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell32Block9 : fourCells 2 6447 32 9 = fast42Blocks32 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell32Block10 : fourCells 2 6447 32 10 = fast42Blocks32 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell32Block11 : fourCells 2 6447 32 11 = fast42Blocks32 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell32 : weightedShellBall 2 6447 32 = fast42Shells 32 := by
  apply shell_from_blocks 2 6447 32 fast42Blocks32 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast42Shell32Block0
  · exact fast42Shell32Block1
  · exact fast42Shell32Block2
  · exact fast42Shell32Block3
  · exact fast42Shell32Block4
  · exact fast42Shell32Block5
  · exact fast42Shell32Block6
  · exact fast42Shell32Block7
  · exact fast42Shell32Block8
  · exact fast42Shell32Block9
  · exact fast42Shell32Block10
  · exact fast42Shell32Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell33 : weightedShellBall 2 6447 33 = fast42Shells 33 := by decide +kernel

private def fast42Blocks34 : Fin 12 → Ball := ![⟨676400689512336832,42584859965701723,835⟩,⟨0,0,3587⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell34Block0 : fourCells 2 6447 34 0 = fast42Blocks34 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell34Block1 : fourCells 2 6447 34 1 = fast42Blocks34 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell34Block2 : fourCells 2 6447 34 2 = fast42Blocks34 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell34Block3 : fourCells 2 6447 34 3 = fast42Blocks34 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell34Block4 : fourCells 2 6447 34 4 = fast42Blocks34 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell34Block5 : fourCells 2 6447 34 5 = fast42Blocks34 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell34Block6 : fourCells 2 6447 34 6 = fast42Blocks34 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell34Block7 : fourCells 2 6447 34 7 = fast42Blocks34 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell34Block8 : fourCells 2 6447 34 8 = fast42Blocks34 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell34Block9 : fourCells 2 6447 34 9 = fast42Blocks34 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell34Block10 : fourCells 2 6447 34 10 = fast42Blocks34 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell34Block11 : fourCells 2 6447 34 11 = fast42Blocks34 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell34 : weightedShellBall 2 6447 34 = fast42Shells 34 := by
  apply shell_from_blocks 2 6447 34 fast42Blocks34 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast42Shell34Block0
  · exact fast42Shell34Block1
  · exact fast42Shell34Block2
  · exact fast42Shell34Block3
  · exact fast42Shell34Block4
  · exact fast42Shell34Block5
  · exact fast42Shell34Block6
  · exact fast42Shell34Block7
  · exact fast42Shell34Block8
  · exact fast42Shell34Block9
  · exact fast42Shell34Block10
  · exact fast42Shell34Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell35 : weightedShellBall 2 6447 35 = fast42Shells 35 := by decide +kernel

private def fast42Blocks36 : Fin 12 → Ball := ![⟨1189967623396790,70589852382729,1160⟩,⟨0,0,3049⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell36Block0 : fourCells 2 6447 36 0 = fast42Blocks36 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell36Block1 : fourCells 2 6447 36 1 = fast42Blocks36 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell36Block2 : fourCells 2 6447 36 2 = fast42Blocks36 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell36Block3 : fourCells 2 6447 36 3 = fast42Blocks36 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell36Block4 : fourCells 2 6447 36 4 = fast42Blocks36 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell36Block5 : fourCells 2 6447 36 5 = fast42Blocks36 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell36Block6 : fourCells 2 6447 36 6 = fast42Blocks36 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell36Block7 : fourCells 2 6447 36 7 = fast42Blocks36 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell36Block8 : fourCells 2 6447 36 8 = fast42Blocks36 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell36Block9 : fourCells 2 6447 36 9 = fast42Blocks36 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell36Block10 : fourCells 2 6447 36 10 = fast42Blocks36 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell36Block11 : fourCells 2 6447 36 11 = fast42Blocks36 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell36 : weightedShellBall 2 6447 36 = fast42Shells 36 := by
  apply shell_from_blocks 2 6447 36 fast42Blocks36 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast42Shell36Block0
  · exact fast42Shell36Block1
  · exact fast42Shell36Block2
  · exact fast42Shell36Block3
  · exact fast42Shell36Block4
  · exact fast42Shell36Block5
  · exact fast42Shell36Block6
  · exact fast42Shell36Block7
  · exact fast42Shell36Block8
  · exact fast42Shell36Block9
  · exact fast42Shell36Block10
  · exact fast42Shell36Block11

private def fast42Blocks37 : Fin 12 → Ball := ![⟨49975178177391,2881333613242,1374⟩,⟨0,0,1838⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell37Block0 : fourCells 2 6447 37 0 = fast42Blocks37 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell37Block1 : fourCells 2 6447 37 1 = fast42Blocks37 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell37Block2 : fourCells 2 6447 37 2 = fast42Blocks37 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell37Block3 : fourCells 2 6447 37 3 = fast42Blocks37 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell37Block4 : fourCells 2 6447 37 4 = fast42Blocks37 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell37Block5 : fourCells 2 6447 37 5 = fast42Blocks37 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell37Block6 : fourCells 2 6447 37 6 = fast42Blocks37 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell37Block7 : fourCells 2 6447 37 7 = fast42Blocks37 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell37Block8 : fourCells 2 6447 37 8 = fast42Blocks37 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell37Block9 : fourCells 2 6447 37 9 = fast42Blocks37 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell37Block10 : fourCells 2 6447 37 10 = fast42Blocks37 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell37Block11 : fourCells 2 6447 37 11 = fast42Blocks37 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell37 : weightedShellBall 2 6447 37 = fast42Shells 37 := by
  apply shell_from_blocks 2 6447 37 fast42Blocks37 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast42Shell37Block0
  · exact fast42Shell37Block1
  · exact fast42Shell37Block2
  · exact fast42Shell37Block3
  · exact fast42Shell37Block4
  · exact fast42Shell37Block5
  · exact fast42Shell37Block6
  · exact fast42Shell37Block7
  · exact fast42Shell37Block8
  · exact fast42Shell37Block9
  · exact fast42Shell37Block10
  · exact fast42Shell37Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell38 : weightedShellBall 2 6447 38 = fast42Shells 38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell39 : weightedShellBall 2 6447 39 = fast42Shells 39 := by decide +kernel

private def fast42Blocks40 : Fin 12 → Ball := ![⟨3718715477,197746487,2299⟩,⟨0,0,1274⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell40Block0 : fourCells 2 6447 40 0 = fast42Blocks40 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell40Block1 : fourCells 2 6447 40 1 = fast42Blocks40 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell40Block2 : fourCells 2 6447 40 2 = fast42Blocks40 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell40Block3 : fourCells 2 6447 40 3 = fast42Blocks40 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell40Block4 : fourCells 2 6447 40 4 = fast42Blocks40 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell40Block5 : fourCells 2 6447 40 5 = fast42Blocks40 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell40Block6 : fourCells 2 6447 40 6 = fast42Blocks40 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell40Block7 : fourCells 2 6447 40 7 = fast42Blocks40 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell40Block8 : fourCells 2 6447 40 8 = fast42Blocks40 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell40Block9 : fourCells 2 6447 40 9 = fast42Blocks40 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell40Block10 : fourCells 2 6447 40 10 = fast42Blocks40 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell40Block11 : fourCells 2 6447 40 11 = fast42Blocks40 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell40 : weightedShellBall 2 6447 40 = fast42Shells 40 := by
  apply shell_from_blocks 2 6447 40 fast42Blocks40 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast42Shell40Block0
  · exact fast42Shell40Block1
  · exact fast42Shell40Block2
  · exact fast42Shell40Block3
  · exact fast42Shell40Block4
  · exact fast42Shell40Block5
  · exact fast42Shell40Block6
  · exact fast42Shell40Block7
  · exact fast42Shell40Block8
  · exact fast42Shell40Block9
  · exact fast42Shell40Block10
  · exact fast42Shell40Block11

private def fast42Blocks41 : Fin 12 → Ball := ![⟨156630552,8118697,2739⟩,⟨0,0,2465⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell41Block0 : fourCells 2 6447 41 0 = fast42Blocks41 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell41Block1 : fourCells 2 6447 41 1 = fast42Blocks41 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell41Block2 : fourCells 2 6447 41 2 = fast42Blocks41 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell41Block3 : fourCells 2 6447 41 3 = fast42Blocks41 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell41Block4 : fourCells 2 6447 41 4 = fast42Blocks41 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell41Block5 : fourCells 2 6447 41 5 = fast42Blocks41 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell41Block6 : fourCells 2 6447 41 6 = fast42Blocks41 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell41Block7 : fourCells 2 6447 41 7 = fast42Blocks41 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell41Block8 : fourCells 2 6447 41 8 = fast42Blocks41 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell41Block9 : fourCells 2 6447 41 9 = fast42Blocks41 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell41Block10 : fourCells 2 6447 41 10 = fast42Blocks41 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell41Block11 : fourCells 2 6447 41 11 = fast42Blocks41 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell41 : weightedShellBall 2 6447 41 = fast42Shells 41 := by
  apply shell_from_blocks 2 6447 41 fast42Blocks41 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast42Shell41Block0
  · exact fast42Shell41Block1
  · exact fast42Shell41Block2
  · exact fast42Shell41Block3
  · exact fast42Shell41Block4
  · exact fast42Shell41Block5
  · exact fast42Shell41Block6
  · exact fast42Shell41Block7
  · exact fast42Shell41Block8
  · exact fast42Shell41Block9
  · exact fast42Shell41Block10
  · exact fast42Shell41Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell42 : weightedShellBall 2 6447 42 = fast42Shells 42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell43 : weightedShellBall 2 6447 43 = fast42Shells 43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell44 : weightedShellBall 2 6447 44 = fast42Shells 44 := by decide +kernel

private def fast42Blocks45 : Fin 12 → Ball := ![⟨426,-1,5588⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell45Block0 : fourCells 2 6447 45 0 = fast42Blocks45 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell45Block1 : fourCells 2 6447 45 1 = fast42Blocks45 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell45Block2 : fourCells 2 6447 45 2 = fast42Blocks45 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell45Block3 : fourCells 2 6447 45 3 = fast42Blocks45 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell45Block4 : fourCells 2 6447 45 4 = fast42Blocks45 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell45Block5 : fourCells 2 6447 45 5 = fast42Blocks45 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell45Block6 : fourCells 2 6447 45 6 = fast42Blocks45 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell45Block7 : fourCells 2 6447 45 7 = fast42Blocks45 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell45Block8 : fourCells 2 6447 45 8 = fast42Blocks45 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell45Block9 : fourCells 2 6447 45 9 = fast42Blocks45 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell45Block10 : fourCells 2 6447 45 10 = fast42Blocks45 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell45Block11 : fourCells 2 6447 45 11 = fast42Blocks45 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell45 : weightedShellBall 2 6447 45 = fast42Shells 45 := by
  apply shell_from_blocks 2 6447 45 fast42Blocks45 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast42Shell45Block0
  · exact fast42Shell45Block1
  · exact fast42Shell45Block2
  · exact fast42Shell45Block3
  · exact fast42Shell45Block4
  · exact fast42Shell45Block5
  · exact fast42Shell45Block6
  · exact fast42Shell45Block7
  · exact fast42Shell45Block8
  · exact fast42Shell45Block9
  · exact fast42Shell45Block10
  · exact fast42Shell45Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell46 : weightedShellBall 2 6447 46 = fast42Shells 46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell47 : weightedShellBall 2 6447 47 = fast42Shells 47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell48 : weightedShellBall 2 6447 48 = fast42Shells 48 := by decide +kernel

private def fast42Blocks49 : Fin 12 → Ball := ![⟨0,0,7278⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell49Block0 : fourCells 2 6447 49 0 = fast42Blocks49 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell49Block1 : fourCells 2 6447 49 1 = fast42Blocks49 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell49Block2 : fourCells 2 6447 49 2 = fast42Blocks49 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell49Block3 : fourCells 2 6447 49 3 = fast42Blocks49 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell49Block4 : fourCells 2 6447 49 4 = fast42Blocks49 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell49Block5 : fourCells 2 6447 49 5 = fast42Blocks49 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell49Block6 : fourCells 2 6447 49 6 = fast42Blocks49 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell49Block7 : fourCells 2 6447 49 7 = fast42Blocks49 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell49Block8 : fourCells 2 6447 49 8 = fast42Blocks49 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell49Block9 : fourCells 2 6447 49 9 = fast42Blocks49 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell49Block10 : fourCells 2 6447 49 10 = fast42Blocks49 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell49Block11 : fourCells 2 6447 49 11 = fast42Blocks49 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell49 : weightedShellBall 2 6447 49 = fast42Shells 49 := by
  apply shell_from_blocks 2 6447 49 fast42Blocks49 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast42Shell49Block0
  · exact fast42Shell49Block1
  · exact fast42Shell49Block2
  · exact fast42Shell49Block3
  · exact fast42Shell49Block4
  · exact fast42Shell49Block5
  · exact fast42Shell49Block6
  · exact fast42Shell49Block7
  · exact fast42Shell49Block8
  · exact fast42Shell49Block9
  · exact fast42Shell49Block10
  · exact fast42Shell49Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast42Blocks50 : Fin 12 → Ball := ![⟨0,0,7838⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell50Block0 : fourCells 2 6447 50 0 = fast42Blocks50 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell50Block1 : fourCells 2 6447 50 1 = fast42Blocks50 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell50Block2 : fourCells 2 6447 50 2 = fast42Blocks50 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell50Block3 : fourCells 2 6447 50 3 = fast42Blocks50 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell50Block4 : fourCells 2 6447 50 4 = fast42Blocks50 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell50Block5 : fourCells 2 6447 50 5 = fast42Blocks50 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell50Block6 : fourCells 2 6447 50 6 = fast42Blocks50 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell50Block7 : fourCells 2 6447 50 7 = fast42Blocks50 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell50Block8 : fourCells 2 6447 50 8 = fast42Blocks50 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell50Block9 : fourCells 2 6447 50 9 = fast42Blocks50 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell50Block10 : fourCells 2 6447 50 10 = fast42Blocks50 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell50Block11 : fourCells 2 6447 50 11 = fast42Blocks50 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell50 : weightedShellBall 2 6447 50 = fast42Shells 50 := by
  apply shell_from_blocks 2 6447 50 fast42Blocks50 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast42Shell50Block0
  · exact fast42Shell50Block1
  · exact fast42Shell50Block2
  · exact fast42Shell50Block3
  · exact fast42Shell50Block4
  · exact fast42Shell50Block5
  · exact fast42Shell50Block6
  · exact fast42Shell50Block7
  · exact fast42Shell50Block8
  · exact fast42Shell50Block9
  · exact fast42Shell50Block10
  · exact fast42Shell50Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell51 : weightedShellBall 2 6447 51 = fast42Shells 51 := by decide +kernel

private def fast42Blocks52 : Fin 12 → Ball := ![⟨0,0,6417⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell52Block0 : fourCells 2 6447 52 0 = fast42Blocks52 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell52Block1 : fourCells 2 6447 52 1 = fast42Blocks52 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell52Block2 : fourCells 2 6447 52 2 = fast42Blocks52 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell52Block3 : fourCells 2 6447 52 3 = fast42Blocks52 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell52Block4 : fourCells 2 6447 52 4 = fast42Blocks52 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell52Block5 : fourCells 2 6447 52 5 = fast42Blocks52 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell52Block6 : fourCells 2 6447 52 6 = fast42Blocks52 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell52Block7 : fourCells 2 6447 52 7 = fast42Blocks52 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell52Block8 : fourCells 2 6447 52 8 = fast42Blocks52 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell52Block9 : fourCells 2 6447 52 9 = fast42Blocks52 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell52Block10 : fourCells 2 6447 52 10 = fast42Blocks52 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell52Block11 : fourCells 2 6447 52 11 = fast42Blocks52 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell52 : weightedShellBall 2 6447 52 = fast42Shells 52 := by
  apply shell_from_blocks 2 6447 52 fast42Blocks52 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast42Shell52Block0
  · exact fast42Shell52Block1
  · exact fast42Shell52Block2
  · exact fast42Shell52Block3
  · exact fast42Shell52Block4
  · exact fast42Shell52Block5
  · exact fast42Shell52Block6
  · exact fast42Shell52Block7
  · exact fast42Shell52Block8
  · exact fast42Shell52Block9
  · exact fast42Shell52Block10
  · exact fast42Shell52Block11

private def fast42Blocks53 : Fin 12 → Ball := ![⟨0,0,7696⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell53Block0 : fourCells 2 6447 53 0 = fast42Blocks53 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell53Block1 : fourCells 2 6447 53 1 = fast42Blocks53 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell53Block2 : fourCells 2 6447 53 2 = fast42Blocks53 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell53Block3 : fourCells 2 6447 53 3 = fast42Blocks53 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell53Block4 : fourCells 2 6447 53 4 = fast42Blocks53 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell53Block5 : fourCells 2 6447 53 5 = fast42Blocks53 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell53Block6 : fourCells 2 6447 53 6 = fast42Blocks53 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell53Block7 : fourCells 2 6447 53 7 = fast42Blocks53 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell53Block8 : fourCells 2 6447 53 8 = fast42Blocks53 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell53Block9 : fourCells 2 6447 53 9 = fast42Blocks53 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell53Block10 : fourCells 2 6447 53 10 = fast42Blocks53 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell53Block11 : fourCells 2 6447 53 11 = fast42Blocks53 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell53 : weightedShellBall 2 6447 53 = fast42Shells 53 := by
  apply shell_from_blocks 2 6447 53 fast42Blocks53 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast42Shell53Block0
  · exact fast42Shell53Block1
  · exact fast42Shell53Block2
  · exact fast42Shell53Block3
  · exact fast42Shell53Block4
  · exact fast42Shell53Block5
  · exact fast42Shell53Block6
  · exact fast42Shell53Block7
  · exact fast42Shell53Block8
  · exact fast42Shell53Block9
  · exact fast42Shell53Block10
  · exact fast42Shell53Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell54 : weightedShellBall 2 6447 54 = fast42Shells 54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell55 : weightedShellBall 2 6447 55 = fast42Shells 55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell56 : weightedShellBall 2 6447 56 = fast42Shells 56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell57 : weightedShellBall 2 6447 57 = fast42Shells 57 := by decide +kernel

private def fast42Blocks58 : Fin 12 → Ball := ![⟨0,0,7979⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell58Block0 : fourCells 2 6447 58 0 = fast42Blocks58 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell58Block1 : fourCells 2 6447 58 1 = fast42Blocks58 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell58Block2 : fourCells 2 6447 58 2 = fast42Blocks58 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell58Block3 : fourCells 2 6447 58 3 = fast42Blocks58 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell58Block4 : fourCells 2 6447 58 4 = fast42Blocks58 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell58Block5 : fourCells 2 6447 58 5 = fast42Blocks58 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell58Block6 : fourCells 2 6447 58 6 = fast42Blocks58 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell58Block7 : fourCells 2 6447 58 7 = fast42Blocks58 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell58Block8 : fourCells 2 6447 58 8 = fast42Blocks58 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell58Block9 : fourCells 2 6447 58 9 = fast42Blocks58 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell58Block10 : fourCells 2 6447 58 10 = fast42Blocks58 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell58Block11 : fourCells 2 6447 58 11 = fast42Blocks58 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell58 : weightedShellBall 2 6447 58 = fast42Shells 58 := by
  apply shell_from_blocks 2 6447 58 fast42Blocks58 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast42Shell58Block0
  · exact fast42Shell58Block1
  · exact fast42Shell58Block2
  · exact fast42Shell58Block3
  · exact fast42Shell58Block4
  · exact fast42Shell58Block5
  · exact fast42Shell58Block6
  · exact fast42Shell58Block7
  · exact fast42Shell58Block8
  · exact fast42Shell58Block9
  · exact fast42Shell58Block10
  · exact fast42Shell58Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell59 : weightedShellBall 2 6447 59 = fast42Shells 59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shell60 : weightedShellBall 2 6447 60 = fast42Shells 60 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast42Shells_correct : ∀ n : Fin 61, weightedShellBall 2 6447 n.val = fast42Shells n := by
  intro n
  fin_cases n
  · exact fast42Shell0
  · exact fast42Shell1
  · exact fast42Shell2
  · exact fast42Shell3
  · exact fast42Shell4
  · exact fast42Shell5
  · exact fast42Shell6
  · exact fast42Shell7
  · exact fast42Shell8
  · exact fast42Shell9
  · exact fast42Shell10
  · exact fast42Shell11
  · exact fast42Shell12
  · exact fast42Shell13
  · exact fast42Shell14
  · exact fast42Shell15
  · exact fast42Shell16
  · exact fast42Shell17
  · exact fast42Shell18
  · exact fast42Shell19
  · exact fast42Shell20
  · exact fast42Shell21
  · exact fast42Shell22
  · exact fast42Shell23
  · exact fast42Shell24
  · exact fast42Shell25
  · exact fast42Shell26
  · exact fast42Shell27
  · exact fast42Shell28
  · exact fast42Shell29
  · exact fast42Shell30
  · exact fast42Shell31
  · exact fast42Shell32
  · exact fast42Shell33
  · exact fast42Shell34
  · exact fast42Shell35
  · exact fast42Shell36
  · exact fast42Shell37
  · exact fast42Shell38
  · exact fast42Shell39
  · exact fast42Shell40
  · exact fast42Shell41
  · exact fast42Shell42
  · exact fast42Shell43
  · exact fast42Shell44
  · exact fast42Shell45
  · exact fast42Shell46
  · exact fast42Shell47
  · exact fast42Shell48
  · exact fast42Shell49
  · exact fast42Shell50
  · exact fast42Shell51
  · exact fast42Shell52
  · exact fast42Shell53
  · exact fast42Shell54
  · exact fast42Shell55
  · exact fast42Shell56
  · exact fast42Shell57
  · exact fast42Shell58
  · exact fast42Shell59
  · exact fast42Shell60

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private def endpointCert42 : endpointGuard 2 1 false := by
  have h := endpointSum_eq_table 2 6447 fast42Shells fast42Shells_correct
  unfold endpointGuard
  rw [show endpointMilli 2 1 false = 6447 by decide, h]
  decide +kernel

end A263979EndpointRuntime
namespace A263979EndpointRuntime

def fast43Shells : Fin 61 → Ball := ![⟨0,0,0⟩,⟨2508696618174142571568707740520113660423486802658629245970379472,-17127552895666845417480729193091661564420721220426816255653471616,64557139100748⟩,⟨-12485054809094045132905010760797614875693209384288574298825491968,-170389722453018392369087132013664375093850006525957886579603374848,45748801897984⟩,⟨0,0,0⟩,⟨8248001105573621591482248907054185029835362582537380020992491520,6474531590478899181581074593825927079702907439279694597480611840,32429221707776⟩,⟨1744647193567166645465637585171449406436300874629363840196880552,982878530487297311117053943693706027060227726445018569806482352,206779704614112⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-991131036834448921764318793917742446407268190918766336409600,-305947158087993061225063487468755577518708337871013028036608,23961278611456⟩,⟨76594587520124814526168800621483017177404097791132782241740,20562575747019820964864863335571891389708099228159530355480,62085558687012⟩,⟨-8365760823505717389935696092769753520807570684818853392896,-1987020716323492276963349025683406822376748762557759494656,151311610666496⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨2335131838304706959739153994503257077743577022952992904,412104244728070854195431585735302767858329850031613360,981279465502448⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨365590050137383552981147413790743688004436978827264,51320573306248301411314877863153383208283933769728,17006191443968⟩,⟨-41725619116716322458840851921590316976369886078048,-5483248910913756535013986417110320821092558397976,67749196034240⟩,⟨-1219580041623015969458540093428048553177292284160,-150644479409121427534685106997551332089723003392,43917535971072⟩,⟨0,0,0⟩,⟨5759935031960422820599609487153772521150382080,635179175000705792679671876871460187119484928,106181685313536⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨2193470551478737508798626540091602738104,190728323957736545491624192605288054816,630866440957548⟩,⟨-130434076670326423320898701171361743872,-10881198827295554043825772087201234944,714836661772800⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-3678776295410693686321235719998672,-273572897142509207278977796677752,280595003046592⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-1657534465750569040129980104704,-111188192262725903778114961408,13606456393728⟩,⟨0,0,0⟩,⟨8189531523355127225891115008,515676819578173673920765440,53539496457216⟩,⟨0,0,0⟩,⟨10361190844043717227905024,614729661285847831363584,36648307408896⟩,⟨-409814577988523439756696,-23631645555000869310488,26339591240864⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-91658177945809190912,-4874772902456590336,88066687500288⟩,⟨-1431642772656934936,-74218567702742064,47565915496288⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨21286456856784,-49968208584,279222349567392⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,402947552995512⟩,⟨0,0,618874949332224⟩,⟨0,0,0⟩,⟨0,0,726625428996096⟩,⟨0,0,1337952597068672⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,354272212244992⟩,⟨0,0,0⟩,⟨0,0,0⟩]

end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell0 : weightedShellBall 2 6448 0 = fast43Shells 0 := by decide +kernel

private def fast43Blocks1 : Fin 12 → Ball := ![⟨544359321574127927888424250112989708170937119854678858596057751,42112067924639385266670468488520558334033808047133772744532831888,2411⟩,⟨-57327515456911189922158052008675734182158987180080847401135547196,-27615757621882706568438595799227258392256633781996577442358116935,4284⟩,⟨61570206685806634625051702178214078395836405984841166969642653312,-44188563152437710143496325912354162716249755258129013628659313315,7231⟩,⟨998657649511550771688485210439218743939517827067703435291155987,26346738958216113776465899019145478716521987284641073944260471357,6708⟩,⟨-5228643285246866518079139319401889422121617617247781084612098994,-888663236967007797129556226249064128665092092192187393378893119,71603⟩,⟨69803797694156926758158033518930102250467399495642924153354043,-48377936779374958013133974491419137179392104082203237459504919,424171⟩,⟨305461763140670908783699622042995453819631604976799673276210,666852166221510147264277449026572801498280700726760763994037,8131640⟩,⟨-19648267321298946267732136258218303416535205374592859537,-10871359408498045771350386351626031611914004676856340070,49629855⟩,⟨248482132767684889408757349397904598166279444213704,-273032078196258481074425574611575295065520959806500,2068739632⟩,⟨-6525856878282990646029695951807375278592,39858765387101281419900730682201135513204,11686126644⟩,⟨-2142405119923237892287592331820,-964192377394703907814934203532,2627264130928⟩,⟨0,0,13498207500080⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell1Block0 : fourCells 2 6448 1 0 = fast43Blocks1 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell1Block1 : fourCells 2 6448 1 1 = fast43Blocks1 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell1Block2 : fourCells 2 6448 1 2 = fast43Blocks1 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell1Block3 : fourCells 2 6448 1 3 = fast43Blocks1 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell1Block4 : fourCells 2 6448 1 4 = fast43Blocks1 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell1Block5 : fourCells 2 6448 1 5 = fast43Blocks1 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell1Block6 : fourCells 2 6448 1 6 = fast43Blocks1 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell1Block7 : fourCells 2 6448 1 7 = fast43Blocks1 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell1Block8 : fourCells 2 6448 1 8 = fast43Blocks1 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell1Block9 : fourCells 2 6448 1 9 = fast43Blocks1 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell1Block10 : fourCells 2 6448 1 10 = fast43Blocks1 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell1Block11 : fourCells 2 6448 1 11 = fast43Blocks1 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell1 : weightedShellBall 2 6448 1 = fast43Shells 1 := by
  apply shell_from_blocks 2 6448 1 fast43Blocks1 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast43Shell1Block0
  · exact fast43Shell1Block1
  · exact fast43Shell1Block2
  · exact fast43Shell1Block3
  · exact fast43Shell1Block4
  · exact fast43Shell1Block5
  · exact fast43Shell1Block6
  · exact fast43Shell1Block7
  · exact fast43Shell1Block8
  · exact fast43Shell1Block9
  · exact fast43Shell1Block10
  · exact fast43Shell1Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast43Blocks2 : Fin 12 → Ball := ![⟨310212907097157518639044595401978140452849792651985323359336931,777741067572949026462054183660089487030978580220502654877067307,121⟩,⟨-285197229209537718885242001697909766085058608566488900552704254,-59325125238515270502219268378129988509514153099241135686037570,130⟩,⟨23428777297537741024759004291917607492538989694744036811375752,-53709766291260672856435065865835023311859330007540153028198955,918⟩,⟨333253297659022142592596143739315564498476419915035536237964,877174319010711390358754754749149093956058293498634016276483,4807⟩,⟨-7963303608648308777777116537782413265733907713911057016510,1503151725880045341759113224765021304106812153853619309916,94420⟩,⟨168813431703862199182566515539711277812264271352570950,-181809969843557366927873891250443732647736269350965172,573347⟩,⟨2267484171992177284678502716370802986481393998115,3390496203789007805071061733851620921213845375042,21801149⟩,⟨-410098673041980747302904804173148584264,-175935653083513647187412838426115505744,130603378⟩,⟨16034933337154489079659572394,-20412156605787697377725745624,27795908624⟩,⟨0,0,150757270520⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell2Block0 : fourCells 2 6448 2 0 = fast43Blocks2 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell2Block1 : fourCells 2 6448 2 1 = fast43Blocks2 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell2Block2 : fourCells 2 6448 2 2 = fast43Blocks2 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell2Block3 : fourCells 2 6448 2 3 = fast43Blocks2 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell2Block4 : fourCells 2 6448 2 4 = fast43Blocks2 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell2Block5 : fourCells 2 6448 2 5 = fast43Blocks2 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell2Block6 : fourCells 2 6448 2 6 = fast43Blocks2 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell2Block7 : fourCells 2 6448 2 7 = fast43Blocks2 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell2Block8 : fourCells 2 6448 2 8 = fast43Blocks2 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell2Block9 : fourCells 2 6448 2 9 = fast43Blocks2 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell2Block10 : fourCells 2 6448 2 10 = fast43Blocks2 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell2Block11 : fourCells 2 6448 2 11 = fast43Blocks2 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell2 : weightedShellBall 2 6448 2 = fast43Shells 2 := by
  apply shell_from_blocks 2 6448 2 fast43Blocks2 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast43Shell2Block0
  · exact fast43Shell2Block1
  · exact fast43Shell2Block2
  · exact fast43Shell2Block3
  · exact fast43Shell2Block4
  · exact fast43Shell2Block5
  · exact fast43Shell2Block6
  · exact fast43Shell2Block7
  · exact fast43Shell2Block8
  · exact fast43Shell2Block9
  · exact fast43Shell2Block10
  · exact fast43Shell2Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell3 : weightedShellBall 2 6448 3 = fast43Shells 3 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast43Blocks4 : Fin 12 → Ball := ![⟨513705661589292035488635256615535563196971816740587468653034,394021327868803456981852191309599935504634301453048979056684,76⟩,⟨-10292675056068975499596334171025995970218666495922044531401,1242111297310641107158210841451160707823744877988872143154,119⟩,⟨5048194685548860154424929667238339225570945764248682184,-89394189331265032326545113913631496890584209294155795311,1175⟩,⟨1500992517981346986585360375151792539745261901770612,2293642486899563827404145199214070560119408118101039,6456⟩,⟨-42387116050579672931004266553877402354316727501,15303919554255665631968152244778097492719598326,252627⟩,⟨2976856837557785051157586801772653408,-3930229844113689308187640559070745561,1508189⟩,⟨176276143725880433480546569,226218198546437638084851179,293156773⟩,⟨0,0,1684397199⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell4Block0 : fourCells 2 6448 4 0 = fast43Blocks4 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell4Block1 : fourCells 2 6448 4 1 = fast43Blocks4 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell4Block2 : fourCells 2 6448 4 2 = fast43Blocks4 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell4Block3 : fourCells 2 6448 4 3 = fast43Blocks4 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell4Block4 : fourCells 2 6448 4 4 = fast43Blocks4 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell4Block5 : fourCells 2 6448 4 5 = fast43Blocks4 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell4Block6 : fourCells 2 6448 4 6 = fast43Blocks4 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell4Block7 : fourCells 2 6448 4 7 = fast43Blocks4 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell4Block8 : fourCells 2 6448 4 8 = fast43Blocks4 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell4Block9 : fourCells 2 6448 4 9 = fast43Blocks4 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell4Block10 : fourCells 2 6448 4 10 = fast43Blocks4 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell4Block11 : fourCells 2 6448 4 11 = fast43Blocks4 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell4 : weightedShellBall 2 6448 4 = fast43Shells 4 := by
  apply shell_from_blocks 2 6448 4 fast43Blocks4 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast43Shell4Block0
  · exact fast43Shell4Block1
  · exact fast43Shell4Block2
  · exact fast43Shell4Block3
  · exact fast43Shell4Block4
  · exact fast43Shell4Block5
  · exact fast43Shell4Block6
  · exact fast43Shell4Block7
  · exact fast43Shell4Block8
  · exact fast43Shell4Block9
  · exact fast43Shell4Block10
  · exact fast43Shell4Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast43Blocks5 : Fin 12 → Ball := ![⟨18625403608137857381633416128465235934603816267797930224214,10438912511933765203770051742906541793848044257836041289064,76⟩,⟨-70063349503427080497423843686372148059972284890635266429,14702416398008929393503627257697173677932037724809220199,121⟩,⟨-1264784655182724105427416475889906810173043475024730,-129323868045953461639002178613628063367642216777845477,1422⟩,⟨100350979660756558694367571317094117841402166070,140386800090320023963447423631948540212018549654,7899⟩,⟨-114646735295044596880895087658410383579783,45276405058059774753470030856384597375492,459868⟩,⟨14913292847161468941308619900,-20482555913823097474219749363,2719289⟩,⟨1727148901786531,2154283069255029,1217919460⟩,⟨0,0,978114453⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell5Block0 : fourCells 2 6448 5 0 = fast43Blocks5 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell5Block1 : fourCells 2 6448 5 1 = fast43Blocks5 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell5Block2 : fourCells 2 6448 5 2 = fast43Blocks5 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell5Block3 : fourCells 2 6448 5 3 = fast43Blocks5 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell5Block4 : fourCells 2 6448 5 4 = fast43Blocks5 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell5Block5 : fourCells 2 6448 5 5 = fast43Blocks5 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell5Block6 : fourCells 2 6448 5 6 = fast43Blocks5 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell5Block7 : fourCells 2 6448 5 7 = fast43Blocks5 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell5Block8 : fourCells 2 6448 5 8 = fast43Blocks5 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell5Block9 : fourCells 2 6448 5 9 = fast43Blocks5 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell5Block10 : fourCells 2 6448 5 10 = fast43Blocks5 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell5Block11 : fourCells 2 6448 5 11 = fast43Blocks5 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell5 : weightedShellBall 2 6448 5 = fast43Shells 5 := by
  apply shell_from_blocks 2 6448 5 fast43Blocks5 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast43Shell5Block0
  · exact fast43Shell5Block1
  · exact fast43Shell5Block2
  · exact fast43Shell5Block3
  · exact fast43Shell5Block4
  · exact fast43Shell5Block5
  · exact fast43Shell5Block6
  · exact fast43Shell5Block7
  · exact fast43Shell5Block8
  · exact fast43Shell5Block9
  · exact fast43Shell5Block10
  · exact fast43Shell5Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell6 : weightedShellBall 2 6448 6 = fast43Shells 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell7 : weightedShellBall 2 6448 7 = fast43Shells 7 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast43Blocks8 : Fin 12 → Ball := ![⟨945244801039742794434610675693557910242287350917031656,291763947633598478875743690442989863798349084531453843,80⟩,⟨-28586966185761485952844279608417428706714473750680,9999707643701903178335730679313366887328464646552,138⟩,⟨-51446168568373466715257843278651063421703126,-495240497371487446454967436736703846454906610,2948⟩,⟨34234748766405389941895126136054922,42371144871031293378812346301207885,16794⟩,⟨-2894541606123680901668172,1289054738176191847208838,3389768⟩,⟨0,0,19441528⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell8Block0 : fourCells 2 6448 8 0 = fast43Blocks8 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell8Block1 : fourCells 2 6448 8 1 = fast43Blocks8 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell8Block2 : fourCells 2 6448 8 2 = fast43Blocks8 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell8Block3 : fourCells 2 6448 8 3 = fast43Blocks8 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell8Block4 : fourCells 2 6448 8 4 = fast43Blocks8 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell8Block5 : fourCells 2 6448 8 5 = fast43Blocks8 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell8Block6 : fourCells 2 6448 8 6 = fast43Blocks8 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell8Block7 : fourCells 2 6448 8 7 = fast43Blocks8 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell8Block8 : fourCells 2 6448 8 8 = fast43Blocks8 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell8Block9 : fourCells 2 6448 8 9 = fast43Blocks8 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell8Block10 : fourCells 2 6448 8 10 = fast43Blocks8 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell8Block11 : fourCells 2 6448 8 11 = fast43Blocks8 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell8 : weightedShellBall 2 6448 8 = fast43Shells 8 := by
  apply shell_from_blocks 2 6448 8 fast43Blocks8 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast43Shell8Block0
  · exact fast43Shell8Block1
  · exact fast43Shell8Block2
  · exact fast43Shell8Block3
  · exact fast43Shell8Block4
  · exact fast43Shell8Block5
  · exact fast43Shell8Block6
  · exact fast43Shell8Block7
  · exact fast43Shell8Block8
  · exact fast43Shell8Block9
  · exact fast43Shell8Block10
  · exact fast43Shell8Block11

private def fast43Blocks9 : Fin 12 → Ball := ![⟨36031780627935325882042790508992476547032750941762513,9672944584599478275825466705858965349834765995806390,81⟩,⟨-223258287053739449977592838859448189357169619471,83911858812475366666020432289527070375902595067,154⟩,⟨-97929524050231316768428417161763174937409,-811633377721462323931170558540974270730979,3915⟩,⟨2468849057364713234567752302359,2990519347067932986173591703400,22373⟩,⟨-8889785761578947957,4041496888872094192,6863244⟩,⟨0,0,22316466⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell9Block0 : fourCells 2 6448 9 0 = fast43Blocks9 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell9Block1 : fourCells 2 6448 9 1 = fast43Blocks9 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell9Block2 : fourCells 2 6448 9 2 = fast43Blocks9 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell9Block3 : fourCells 2 6448 9 3 = fast43Blocks9 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell9Block4 : fourCells 2 6448 9 4 = fast43Blocks9 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell9Block5 : fourCells 2 6448 9 5 = fast43Blocks9 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell9Block6 : fourCells 2 6448 9 6 = fast43Blocks9 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell9Block7 : fourCells 2 6448 9 7 = fast43Blocks9 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell9Block8 : fourCells 2 6448 9 8 = fast43Blocks9 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell9Block9 : fourCells 2 6448 9 9 = fast43Blocks9 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell9Block10 : fourCells 2 6448 9 10 = fast43Blocks9 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell9Block11 : fourCells 2 6448 9 11 = fast43Blocks9 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell9 : weightedShellBall 2 6448 9 = fast43Shells 9 := by
  apply shell_from_blocks 2 6448 9 fast43Blocks9 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast43Shell9Block0
  · exact fast43Shell9Block1
  · exact fast43Shell9Block2
  · exact fast43Shell9Block3
  · exact fast43Shell9Block4
  · exact fast43Shell9Block5
  · exact fast43Shell9Block6
  · exact fast43Shell9Block7
  · exact fast43Shell9Block8
  · exact fast43Shell9Block9
  · exact fast43Shell9Block10
  · exact fast43Shell9Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast43Blocks10 : Fin 12 → Ball := ![⟨1390232063115720051656026595424914451886679932321666,330204337135404805507357079315108370672675333209435,85⟩,⟨-1772261322951630284955923697451670704649569218,702989259991239158913180309918102987132495992,155⟩,⟨-180791234951686680463257165577595066855,-1349825807688582794342389934227137585666,5271⟩,⟨180012644099683608087206179,214376853476620506512234645,30182⟩,⟨-27693642348011,12795454538015,14072412⟩,⟨0,0,11037006⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell10Block0 : fourCells 2 6448 10 0 = fast43Blocks10 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell10Block1 : fourCells 2 6448 10 1 = fast43Blocks10 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell10Block2 : fourCells 2 6448 10 2 = fast43Blocks10 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell10Block3 : fourCells 2 6448 10 3 = fast43Blocks10 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell10Block4 : fourCells 2 6448 10 4 = fast43Blocks10 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell10Block5 : fourCells 2 6448 10 5 = fast43Blocks10 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell10Block6 : fourCells 2 6448 10 6 = fast43Blocks10 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell10Block7 : fourCells 2 6448 10 7 = fast43Blocks10 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell10Block8 : fourCells 2 6448 10 8 = fast43Blocks10 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell10Block9 : fourCells 2 6448 10 9 = fast43Blocks10 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell10Block10 : fourCells 2 6448 10 10 = fast43Blocks10 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell10Block11 : fourCells 2 6448 10 11 = fast43Blocks10 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell10 : weightedShellBall 2 6448 10 = fast43Shells 10 := by
  apply shell_from_blocks 2 6448 10 fast43Blocks10 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast43Shell10Block0
  · exact fast43Shell10Block1
  · exact fast43Shell10Block2
  · exact fast43Shell10Block3
  · exact fast43Shell10Block4
  · exact fast43Shell10Block5
  · exact fast43Shell10Block6
  · exact fast43Shell10Block7
  · exact fast43Shell10Block8
  · exact fast43Shell10Block9
  · exact fast43Shell10Block10
  · exact fast43Shell10Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell11 : weightedShellBall 2 6448 11 = fast43Shells 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell12 : weightedShellBall 2 6448 12 = fast43Shells 12 := by decide +kernel

private def fast43Blocks13 : Fin 12 → Ball := ![⟨84468115487376385991621560607881971306717055047,14906938871049784880313810440316986079881544727,92⟩,⟨-949990015807954274178942975988100251002,417785160537231815291404199403560550676,194⟩,⟨-1065059696892610747843093302801,-6610410003652658992792303536782,13720⟩,⟨73295629268349,84316887226249,78300⟩,⟨0,0,35403260⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell13Block0 : fourCells 2 6448 13 0 = fast43Blocks13 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell13Block1 : fourCells 2 6448 13 1 = fast43Blocks13 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell13Block2 : fourCells 2 6448 13 2 = fast43Blocks13 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell13Block3 : fourCells 2 6448 13 3 = fast43Blocks13 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell13Block4 : fourCells 2 6448 13 4 = fast43Blocks13 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell13Block5 : fourCells 2 6448 13 5 = fast43Blocks13 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell13Block6 : fourCells 2 6448 13 6 = fast43Blocks13 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell13Block7 : fourCells 2 6448 13 7 = fast43Blocks13 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell13Block8 : fourCells 2 6448 13 8 = fast43Blocks13 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell13Block9 : fourCells 2 6448 13 9 = fast43Blocks13 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell13Block10 : fourCells 2 6448 13 10 = fast43Blocks13 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell13Block11 : fourCells 2 6448 13 11 = fast43Blocks13 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell13 : weightedShellBall 2 6448 13 = fast43Shells 13 := by
  apply shell_from_blocks 2 6448 13 fast43Blocks13 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast43Shell13Block0
  · exact fast43Shell13Block1
  · exact fast43Shell13Block2
  · exact fast43Shell13Block3
  · exact fast43Shell13Block4
  · exact fast43Shell13Block5
  · exact fast43Shell13Block6
  · exact fast43Shell13Block7
  · exact fast43Shell13Block8
  · exact fast43Shell13Block9
  · exact fast43Shell13Block10
  · exact fast43Shell13Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell14 : weightedShellBall 2 6448 14 = fast43Shells 14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell15 : weightedShellBall 2 6448 15 = fast43Shells 15 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast43Blocks16 : Fin 12 → Ball := ![⟨5447716268509389843180408151630116379417363,764736135142578136812355001153184692122433,106⟩,⟨-545391033998378742098806805598148,254502961351189565363030804850338,259⟩,⟨-6129579208690970046739,-34467640655074661564144,38068⟩,⟨0,0,214979⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell16Block0 : fourCells 2 6448 16 0 = fast43Blocks16 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell16Block1 : fourCells 2 6448 16 1 = fast43Blocks16 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell16Block2 : fourCells 2 6448 16 2 = fast43Blocks16 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell16Block3 : fourCells 2 6448 16 3 = fast43Blocks16 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell16Block4 : fourCells 2 6448 16 4 = fast43Blocks16 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell16Block5 : fourCells 2 6448 16 5 = fast43Blocks16 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell16Block6 : fourCells 2 6448 16 6 = fast43Blocks16 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell16Block7 : fourCells 2 6448 16 7 = fast43Blocks16 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell16Block8 : fourCells 2 6448 16 8 = fast43Blocks16 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell16Block9 : fourCells 2 6448 16 9 = fast43Blocks16 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell16Block10 : fourCells 2 6448 16 10 = fast43Blocks16 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell16Block11 : fourCells 2 6448 16 11 = fast43Blocks16 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell16 : weightedShellBall 2 6448 16 = fast43Shells 16 := by
  apply shell_from_blocks 2 6448 16 fast43Blocks16 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast43Shell16Block0
  · exact fast43Shell16Block1
  · exact fast43Shell16Block2
  · exact fast43Shell16Block3
  · exact fast43Shell16Block4
  · exact fast43Shell16Block5
  · exact fast43Shell16Block6
  · exact fast43Shell16Block7
  · exact fast43Shell16Block8
  · exact fast43Shell16Block9
  · exact fast43Shell16Block10
  · exact fast43Shell16Block11

private def fast43Blocks17 : Fin 12 → Ball := ![⟨220560236771471101596056536457692428215571,28984271619062095330117823549390253620576,112⟩,⟨-4580659205234635943092524292799,2168849314780249178191481947145,289⟩,⟨-10987530502518398048,-60349914512419389708,54017⟩,⟨0,0,303702⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell17Block0 : fourCells 2 6448 17 0 = fast43Blocks17 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell17Block1 : fourCells 2 6448 17 1 = fast43Blocks17 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell17Block2 : fourCells 2 6448 17 2 = fast43Blocks17 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell17Block3 : fourCells 2 6448 17 3 = fast43Blocks17 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell17Block4 : fourCells 2 6448 17 4 = fast43Blocks17 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell17Block5 : fourCells 2 6448 17 5 = fast43Blocks17 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell17Block6 : fourCells 2 6448 17 6 = fast43Blocks17 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell17Block7 : fourCells 2 6448 17 7 = fast43Blocks17 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell17Block8 : fourCells 2 6448 17 8 = fast43Blocks17 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell17Block9 : fourCells 2 6448 17 9 = fast43Blocks17 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell17Block10 : fourCells 2 6448 17 10 = fast43Blocks17 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell17Block11 : fourCells 2 6448 17 11 = fast43Blocks17 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell17 : weightedShellBall 2 6448 17 = fast43Shells 17 := by
  apply shell_from_blocks 2 6448 17 fast43Blocks17 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast43Shell17Block0
  · exact fast43Shell17Block1
  · exact fast43Shell17Block2
  · exact fast43Shell17Block3
  · exact fast43Shell17Block4
  · exact fast43Shell17Block5
  · exact fast43Shell17Block6
  · exact fast43Shell17Block7
  · exact fast43Shell17Block8
  · exact fast43Shell17Block9
  · exact fast43Shell17Block10
  · exact fast43Shell17Block11

private def fast43Blocks18 : Fin 12 → Ball := ![⟨8964277384715212612452137763749289919582,1107281895228322232097052634462374752488,121⟩,⟨-38633028457992195761241000702,18526573899135226436936927681,325⟩,⟨-19710266656213295,-106077203313646567,76942⟩,⟨0,0,245419⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell18Block0 : fourCells 2 6448 18 0 = fast43Blocks18 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell18Block1 : fourCells 2 6448 18 1 = fast43Blocks18 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell18Block2 : fourCells 2 6448 18 2 = fast43Blocks18 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell18Block3 : fourCells 2 6448 18 3 = fast43Blocks18 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell18Block4 : fourCells 2 6448 18 4 = fast43Blocks18 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell18Block5 : fourCells 2 6448 18 5 = fast43Blocks18 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell18Block6 : fourCells 2 6448 18 6 = fast43Blocks18 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell18Block7 : fourCells 2 6448 18 7 = fast43Blocks18 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell18Block8 : fourCells 2 6448 18 8 = fast43Blocks18 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell18Block9 : fourCells 2 6448 18 9 = fast43Blocks18 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell18Block10 : fourCells 2 6448 18 10 = fast43Blocks18 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell18Block11 : fourCells 2 6448 18 11 = fast43Blocks18 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell18 : weightedShellBall 2 6448 18 = fast43Shells 18 := by
  apply shell_from_blocks 2 6448 18 fast43Blocks18 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast43Shell18Block0
  · exact fast43Shell18Block1
  · exact fast43Shell18Block2
  · exact fast43Shell18Block3
  · exact fast43Shell18Block4
  · exact fast43Shell18Block5
  · exact fast43Shell18Block6
  · exact fast43Shell18Block7
  · exact fast43Shell18Block8
  · exact fast43Shell18Block9
  · exact fast43Shell18Block10
  · exact fast43Shell18Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell19 : weightedShellBall 2 6448 19 = fast43Shells 19 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast43Blocks20 : Fin 12 → Ball := ![⟨14956119061755230081148604333815291522,1649292103840814669262725460654389001,140⟩,⟨-2777487284787213400244000,1360601582330566915464312,416⟩,⟨-63603472877,-330999601731,157591⟩,⟨0,0,117562⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell20Block0 : fourCells 2 6448 20 0 = fast43Blocks20 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell20Block1 : fourCells 2 6448 20 1 = fast43Blocks20 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell20Block2 : fourCells 2 6448 20 2 = fast43Blocks20 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell20Block3 : fourCells 2 6448 20 3 = fast43Blocks20 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell20Block4 : fourCells 2 6448 20 4 = fast43Blocks20 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell20Block5 : fourCells 2 6448 20 5 = fast43Blocks20 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell20Block6 : fourCells 2 6448 20 6 = fast43Blocks20 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell20Block7 : fourCells 2 6448 20 7 = fast43Blocks20 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell20Block8 : fourCells 2 6448 20 8 = fast43Blocks20 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell20Block9 : fourCells 2 6448 20 9 = fast43Blocks20 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell20Block10 : fourCells 2 6448 20 10 = fast43Blocks20 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell20Block11 : fourCells 2 6448 20 11 = fast43Blocks20 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell20 : weightedShellBall 2 6448 20 = fast43Shells 20 := by
  apply shell_from_blocks 2 6448 20 fast43Blocks20 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast43Shell20Block0
  · exact fast43Shell20Block1
  · exact fast43Shell20Block2
  · exact fast43Shell20Block3
  · exact fast43Shell20Block4
  · exact fast43Shell20Block5
  · exact fast43Shell20Block6
  · exact fast43Shell20Block7
  · exact fast43Shell20Block8
  · exact fast43Shell20Block9
  · exact fast43Shell20Block10
  · exact fast43Shell20Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell21 : weightedShellBall 2 6448 21 = fast43Shells 21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell22 : weightedShellBall 2 6448 22 = fast43Shells 22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell23 : weightedShellBall 2 6448 23 = fast43Shells 23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell24 : weightedShellBall 2 6448 24 = fast43Shells 24 := by decide +kernel

private def fast43Blocks25 : Fin 12 → Ball := ![⟨1778154703114233024316245884490,154615463624031073829557928359,233⟩,⟨-127604162567024,64874580781105,838⟩,⟨0,0,510346⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell25Block0 : fourCells 2 6448 25 0 = fast43Blocks25 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell25Block1 : fourCells 2 6448 25 1 = fast43Blocks25 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell25Block2 : fourCells 2 6448 25 2 = fast43Blocks25 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell25Block3 : fourCells 2 6448 25 3 = fast43Blocks25 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell25Block4 : fourCells 2 6448 25 4 = fast43Blocks25 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell25Block5 : fourCells 2 6448 25 5 = fast43Blocks25 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell25Block6 : fourCells 2 6448 25 6 = fast43Blocks25 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell25Block7 : fourCells 2 6448 25 7 = fast43Blocks25 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell25Block8 : fourCells 2 6448 25 8 = fast43Blocks25 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell25Block9 : fourCells 2 6448 25 9 = fast43Blocks25 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell25Block10 : fourCells 2 6448 25 10 = fast43Blocks25 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell25Block11 : fourCells 2 6448 25 11 = fast43Blocks25 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell25 : weightedShellBall 2 6448 25 = fast43Shells 25 := by
  apply shell_from_blocks 2 6448 25 fast43Blocks25 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast43Shell25Block0
  · exact fast43Shell25Block1
  · exact fast43Shell25Block2
  · exact fast43Shell25Block3
  · exact fast43Shell25Block4
  · exact fast43Shell25Block5
  · exact fast43Shell25Block6
  · exact fast43Shell25Block7
  · exact fast43Shell25Block8
  · exact fast43Shell25Block9
  · exact fast43Shell25Block10
  · exact fast43Shell25Block11

private def fast43Blocks26 : Fin 12 → Ball := ![⟨73721215831370011915748341420,6150043207486433645783664622,263⟩,⟨-1099048841754,561892193810,974⟩,⟨0,0,402788⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell26Block0 : fourCells 2 6448 26 0 = fast43Blocks26 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell26Block1 : fourCells 2 6448 26 1 = fast43Blocks26 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell26Block2 : fourCells 2 6448 26 2 = fast43Blocks26 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell26Block3 : fourCells 2 6448 26 3 = fast43Blocks26 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell26Block4 : fourCells 2 6448 26 4 = fast43Blocks26 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell26Block5 : fourCells 2 6448 26 5 = fast43Blocks26 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell26Block6 : fourCells 2 6448 26 6 = fast43Blocks26 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell26Block7 : fourCells 2 6448 26 7 = fast43Blocks26 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell26Block8 : fourCells 2 6448 26 8 = fast43Blocks26 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell26Block9 : fourCells 2 6448 26 9 = fast43Blocks26 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell26Block10 : fourCells 2 6448 26 10 = fast43Blocks26 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell26Block11 : fourCells 2 6448 26 11 = fast43Blocks26 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell26 : weightedShellBall 2 6448 26 = fast43Shells 26 := by
  apply shell_from_blocks 2 6448 26 fast43Blocks26 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast43Shell26Block0
  · exact fast43Shell26Block1
  · exact fast43Shell26Block2
  · exact fast43Shell26Block3
  · exact fast43Shell26Block4
  · exact fast43Shell26Block5
  · exact fast43Shell26Block6
  · exact fast43Shell26Block7
  · exact fast43Shell26Block8
  · exact fast43Shell26Block9
  · exact fast43Shell26Block10
  · exact fast43Shell26Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell27 : weightedShellBall 2 6448 27 = fast43Shells 27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell28 : weightedShellBall 2 6448 28 = fast43Shells 28 := by decide +kernel

private def fast43Blocks29 : Fin 12 → Ball := ![⟨5302671569990736620511639,394334177320676968172262,391⟩,⟨-708993,367699,1563⟩,⟨0,0,402502⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell29Block0 : fourCells 2 6448 29 0 = fast43Blocks29 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell29Block1 : fourCells 2 6448 29 1 = fast43Blocks29 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell29Block2 : fourCells 2 6448 29 2 = fast43Blocks29 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell29Block3 : fourCells 2 6448 29 3 = fast43Blocks29 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell29Block4 : fourCells 2 6448 29 4 = fast43Blocks29 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell29Block5 : fourCells 2 6448 29 5 = fast43Blocks29 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell29Block6 : fourCells 2 6448 29 6 = fast43Blocks29 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell29Block7 : fourCells 2 6448 29 7 = fast43Blocks29 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell29Block8 : fourCells 2 6448 29 8 = fast43Blocks29 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell29Block9 : fourCells 2 6448 29 9 = fast43Blocks29 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell29Block10 : fourCells 2 6448 29 10 = fast43Blocks29 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell29Block11 : fourCells 2 6448 29 11 = fast43Blocks29 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell29 : weightedShellBall 2 6448 29 = fast43Shells 29 := by
  apply shell_from_blocks 2 6448 29 fast43Blocks29 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast43Shell29Block0
  · exact fast43Shell29Block1
  · exact fast43Shell29Block2
  · exact fast43Shell29Block3
  · exact fast43Shell29Block4
  · exact fast43Shell29Block5
  · exact fast43Shell29Block6
  · exact fast43Shell29Block7
  · exact fast43Shell29Block8
  · exact fast43Shell29Block9
  · exact fast43Shell29Block10
  · exact fast43Shell29Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell30 : weightedShellBall 2 6448 30 = fast43Shells 30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell31 : weightedShellBall 2 6448 31 = fast43Shells 31 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast43Blocks32 : Fin 12 → Ball := ![⟨385924816539177913249,25888018371240679123,610⟩,⟨0,0,2558⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell32Block0 : fourCells 2 6448 32 0 = fast43Blocks32 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell32Block1 : fourCells 2 6448 32 1 = fast43Blocks32 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell32Block2 : fourCells 2 6448 32 2 = fast43Blocks32 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell32Block3 : fourCells 2 6448 32 3 = fast43Blocks32 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell32Block4 : fourCells 2 6448 32 4 = fast43Blocks32 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell32Block5 : fourCells 2 6448 32 5 = fast43Blocks32 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell32Block6 : fourCells 2 6448 32 6 = fast43Blocks32 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell32Block7 : fourCells 2 6448 32 7 = fast43Blocks32 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell32Block8 : fourCells 2 6448 32 8 = fast43Blocks32 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell32Block9 : fourCells 2 6448 32 9 = fast43Blocks32 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell32Block10 : fourCells 2 6448 32 10 = fast43Blocks32 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell32Block11 : fourCells 2 6448 32 11 = fast43Blocks32 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell32 : weightedShellBall 2 6448 32 = fast43Shells 32 := by
  apply shell_from_blocks 2 6448 32 fast43Blocks32 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast43Shell32Block0
  · exact fast43Shell32Block1
  · exact fast43Shell32Block2
  · exact fast43Shell32Block3
  · exact fast43Shell32Block4
  · exact fast43Shell32Block5
  · exact fast43Shell32Block6
  · exact fast43Shell32Block7
  · exact fast43Shell32Block8
  · exact fast43Shell32Block9
  · exact fast43Shell32Block10
  · exact fast43Shell32Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell33 : weightedShellBall 2 6448 33 = fast43Shells 33 := by decide +kernel

private def fast43Blocks34 : Fin 12 → Ball := ![⟨676399869117474136,42591414695073105,835⟩,⟨0,0,3587⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell34Block0 : fourCells 2 6448 34 0 = fast43Blocks34 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell34Block1 : fourCells 2 6448 34 1 = fast43Blocks34 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell34Block2 : fourCells 2 6448 34 2 = fast43Blocks34 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell34Block3 : fourCells 2 6448 34 3 = fast43Blocks34 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell34Block4 : fourCells 2 6448 34 4 = fast43Blocks34 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell34Block5 : fourCells 2 6448 34 5 = fast43Blocks34 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell34Block6 : fourCells 2 6448 34 6 = fast43Blocks34 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell34Block7 : fourCells 2 6448 34 7 = fast43Blocks34 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell34Block8 : fourCells 2 6448 34 8 = fast43Blocks34 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell34Block9 : fourCells 2 6448 34 9 = fast43Blocks34 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell34Block10 : fourCells 2 6448 34 10 = fast43Blocks34 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell34Block11 : fourCells 2 6448 34 11 = fast43Blocks34 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell34 : weightedShellBall 2 6448 34 = fast43Shells 34 := by
  apply shell_from_blocks 2 6448 34 fast43Blocks34 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast43Shell34Block0
  · exact fast43Shell34Block1
  · exact fast43Shell34Block2
  · exact fast43Shell34Block3
  · exact fast43Shell34Block4
  · exact fast43Shell34Block5
  · exact fast43Shell34Block6
  · exact fast43Shell34Block7
  · exact fast43Shell34Block8
  · exact fast43Shell34Block9
  · exact fast43Shell34Block10
  · exact fast43Shell34Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell35 : weightedShellBall 2 6448 35 = fast43Shells 35 := by decide +kernel

private def fast43Blocks36 : Fin 12 → Ball := ![⟨1189966340764596,70600726944461,1160⟩,⟨0,0,3049⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell36Block0 : fourCells 2 6448 36 0 = fast43Blocks36 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell36Block1 : fourCells 2 6448 36 1 = fast43Blocks36 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell36Block2 : fourCells 2 6448 36 2 = fast43Blocks36 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell36Block3 : fourCells 2 6448 36 3 = fast43Blocks36 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell36Block4 : fourCells 2 6448 36 4 = fast43Blocks36 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell36Block5 : fourCells 2 6448 36 5 = fast43Blocks36 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell36Block6 : fourCells 2 6448 36 6 = fast43Blocks36 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell36Block7 : fourCells 2 6448 36 7 = fast43Blocks36 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell36Block8 : fourCells 2 6448 36 8 = fast43Blocks36 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell36Block9 : fourCells 2 6448 36 9 = fast43Blocks36 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell36Block10 : fourCells 2 6448 36 10 = fast43Blocks36 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell36Block11 : fourCells 2 6448 36 11 = fast43Blocks36 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell36 : weightedShellBall 2 6448 36 = fast43Shells 36 := by
  apply shell_from_blocks 2 6448 36 fast43Blocks36 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast43Shell36Block0
  · exact fast43Shell36Block1
  · exact fast43Shell36Block2
  · exact fast43Shell36Block3
  · exact fast43Shell36Block4
  · exact fast43Shell36Block5
  · exact fast43Shell36Block6
  · exact fast43Shell36Block7
  · exact fast43Shell36Block8
  · exact fast43Shell36Block9
  · exact fast43Shell36Block10
  · exact fast43Shell36Block11

private def fast43Blocks37 : Fin 12 → Ball := ![⟨49975127269893,2881777656629,1374⟩,⟨0,0,1838⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell37Block0 : fourCells 2 6448 37 0 = fast43Blocks37 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell37Block1 : fourCells 2 6448 37 1 = fast43Blocks37 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell37Block2 : fourCells 2 6448 37 2 = fast43Blocks37 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell37Block3 : fourCells 2 6448 37 3 = fast43Blocks37 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell37Block4 : fourCells 2 6448 37 4 = fast43Blocks37 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell37Block5 : fourCells 2 6448 37 5 = fast43Blocks37 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell37Block6 : fourCells 2 6448 37 6 = fast43Blocks37 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell37Block7 : fourCells 2 6448 37 7 = fast43Blocks37 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell37Block8 : fourCells 2 6448 37 8 = fast43Blocks37 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell37Block9 : fourCells 2 6448 37 9 = fast43Blocks37 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell37Block10 : fourCells 2 6448 37 10 = fast43Blocks37 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell37Block11 : fourCells 2 6448 37 11 = fast43Blocks37 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell37 : weightedShellBall 2 6448 37 = fast43Shells 37 := by
  apply shell_from_blocks 2 6448 37 fast43Blocks37 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast43Shell37Block0
  · exact fast43Shell37Block1
  · exact fast43Shell37Block2
  · exact fast43Shell37Block3
  · exact fast43Shell37Block4
  · exact fast43Shell37Block5
  · exact fast43Shell37Block6
  · exact fast43Shell37Block7
  · exact fast43Shell37Block8
  · exact fast43Shell37Block9
  · exact fast43Shell37Block10
  · exact fast43Shell37Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell38 : weightedShellBall 2 6448 38 = fast43Shells 38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell39 : weightedShellBall 2 6448 39 = fast43Shells 39 := by decide +kernel

private def fast43Blocks40 : Fin 12 → Ball := ![⟨3718712252,197776981,2299⟩,⟨0,0,1274⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell40Block0 : fourCells 2 6448 40 0 = fast43Blocks40 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell40Block1 : fourCells 2 6448 40 1 = fast43Blocks40 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell40Block2 : fourCells 2 6448 40 2 = fast43Blocks40 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell40Block3 : fourCells 2 6448 40 3 = fast43Blocks40 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell40Block4 : fourCells 2 6448 40 4 = fast43Blocks40 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell40Block5 : fourCells 2 6448 40 5 = fast43Blocks40 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell40Block6 : fourCells 2 6448 40 6 = fast43Blocks40 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell40Block7 : fourCells 2 6448 40 7 = fast43Blocks40 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell40Block8 : fourCells 2 6448 40 8 = fast43Blocks40 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell40Block9 : fourCells 2 6448 40 9 = fast43Blocks40 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell40Block10 : fourCells 2 6448 40 10 = fast43Blocks40 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell40Block11 : fourCells 2 6448 40 11 = fast43Blocks40 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell40 : weightedShellBall 2 6448 40 = fast43Shells 40 := by
  apply shell_from_blocks 2 6448 40 fast43Blocks40 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast43Shell40Block0
  · exact fast43Shell40Block1
  · exact fast43Shell40Block2
  · exact fast43Shell40Block3
  · exact fast43Shell40Block4
  · exact fast43Shell40Block5
  · exact fast43Shell40Block6
  · exact fast43Shell40Block7
  · exact fast43Shell40Block8
  · exact fast43Shell40Block9
  · exact fast43Shell40Block10
  · exact fast43Shell40Block11

private def fast43Blocks41 : Fin 12 → Ball := ![⟨156630413,8119962,2739⟩,⟨0,0,2465⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell41Block0 : fourCells 2 6448 41 0 = fast43Blocks41 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell41Block1 : fourCells 2 6448 41 1 = fast43Blocks41 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell41Block2 : fourCells 2 6448 41 2 = fast43Blocks41 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell41Block3 : fourCells 2 6448 41 3 = fast43Blocks41 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell41Block4 : fourCells 2 6448 41 4 = fast43Blocks41 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell41Block5 : fourCells 2 6448 41 5 = fast43Blocks41 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell41Block6 : fourCells 2 6448 41 6 = fast43Blocks41 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell41Block7 : fourCells 2 6448 41 7 = fast43Blocks41 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell41Block8 : fourCells 2 6448 41 8 = fast43Blocks41 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell41Block9 : fourCells 2 6448 41 9 = fast43Blocks41 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell41Block10 : fourCells 2 6448 41 10 = fast43Blocks41 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell41Block11 : fourCells 2 6448 41 11 = fast43Blocks41 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell41 : weightedShellBall 2 6448 41 = fast43Shells 41 := by
  apply shell_from_blocks 2 6448 41 fast43Blocks41 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast43Shell41Block0
  · exact fast43Shell41Block1
  · exact fast43Shell41Block2
  · exact fast43Shell41Block3
  · exact fast43Shell41Block4
  · exact fast43Shell41Block5
  · exact fast43Shell41Block6
  · exact fast43Shell41Block7
  · exact fast43Shell41Block8
  · exact fast43Shell41Block9
  · exact fast43Shell41Block10
  · exact fast43Shell41Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell42 : weightedShellBall 2 6448 42 = fast43Shells 42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell43 : weightedShellBall 2 6448 43 = fast43Shells 43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell44 : weightedShellBall 2 6448 44 = fast43Shells 44 := by decide +kernel

private def fast43Blocks45 : Fin 12 → Ball := ![⟨426,-1,5588⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell45Block0 : fourCells 2 6448 45 0 = fast43Blocks45 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell45Block1 : fourCells 2 6448 45 1 = fast43Blocks45 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell45Block2 : fourCells 2 6448 45 2 = fast43Blocks45 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell45Block3 : fourCells 2 6448 45 3 = fast43Blocks45 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell45Block4 : fourCells 2 6448 45 4 = fast43Blocks45 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell45Block5 : fourCells 2 6448 45 5 = fast43Blocks45 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell45Block6 : fourCells 2 6448 45 6 = fast43Blocks45 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell45Block7 : fourCells 2 6448 45 7 = fast43Blocks45 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell45Block8 : fourCells 2 6448 45 8 = fast43Blocks45 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell45Block9 : fourCells 2 6448 45 9 = fast43Blocks45 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell45Block10 : fourCells 2 6448 45 10 = fast43Blocks45 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell45Block11 : fourCells 2 6448 45 11 = fast43Blocks45 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell45 : weightedShellBall 2 6448 45 = fast43Shells 45 := by
  apply shell_from_blocks 2 6448 45 fast43Blocks45 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast43Shell45Block0
  · exact fast43Shell45Block1
  · exact fast43Shell45Block2
  · exact fast43Shell45Block3
  · exact fast43Shell45Block4
  · exact fast43Shell45Block5
  · exact fast43Shell45Block6
  · exact fast43Shell45Block7
  · exact fast43Shell45Block8
  · exact fast43Shell45Block9
  · exact fast43Shell45Block10
  · exact fast43Shell45Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell46 : weightedShellBall 2 6448 46 = fast43Shells 46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell47 : weightedShellBall 2 6448 47 = fast43Shells 47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell48 : weightedShellBall 2 6448 48 = fast43Shells 48 := by decide +kernel

private def fast43Blocks49 : Fin 12 → Ball := ![⟨0,0,7278⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell49Block0 : fourCells 2 6448 49 0 = fast43Blocks49 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell49Block1 : fourCells 2 6448 49 1 = fast43Blocks49 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell49Block2 : fourCells 2 6448 49 2 = fast43Blocks49 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell49Block3 : fourCells 2 6448 49 3 = fast43Blocks49 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell49Block4 : fourCells 2 6448 49 4 = fast43Blocks49 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell49Block5 : fourCells 2 6448 49 5 = fast43Blocks49 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell49Block6 : fourCells 2 6448 49 6 = fast43Blocks49 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell49Block7 : fourCells 2 6448 49 7 = fast43Blocks49 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell49Block8 : fourCells 2 6448 49 8 = fast43Blocks49 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell49Block9 : fourCells 2 6448 49 9 = fast43Blocks49 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell49Block10 : fourCells 2 6448 49 10 = fast43Blocks49 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell49Block11 : fourCells 2 6448 49 11 = fast43Blocks49 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell49 : weightedShellBall 2 6448 49 = fast43Shells 49 := by
  apply shell_from_blocks 2 6448 49 fast43Blocks49 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast43Shell49Block0
  · exact fast43Shell49Block1
  · exact fast43Shell49Block2
  · exact fast43Shell49Block3
  · exact fast43Shell49Block4
  · exact fast43Shell49Block5
  · exact fast43Shell49Block6
  · exact fast43Shell49Block7
  · exact fast43Shell49Block8
  · exact fast43Shell49Block9
  · exact fast43Shell49Block10
  · exact fast43Shell49Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast43Blocks50 : Fin 12 → Ball := ![⟨0,0,7839⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell50Block0 : fourCells 2 6448 50 0 = fast43Blocks50 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell50Block1 : fourCells 2 6448 50 1 = fast43Blocks50 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell50Block2 : fourCells 2 6448 50 2 = fast43Blocks50 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell50Block3 : fourCells 2 6448 50 3 = fast43Blocks50 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell50Block4 : fourCells 2 6448 50 4 = fast43Blocks50 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell50Block5 : fourCells 2 6448 50 5 = fast43Blocks50 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell50Block6 : fourCells 2 6448 50 6 = fast43Blocks50 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell50Block7 : fourCells 2 6448 50 7 = fast43Blocks50 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell50Block8 : fourCells 2 6448 50 8 = fast43Blocks50 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell50Block9 : fourCells 2 6448 50 9 = fast43Blocks50 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell50Block10 : fourCells 2 6448 50 10 = fast43Blocks50 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell50Block11 : fourCells 2 6448 50 11 = fast43Blocks50 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell50 : weightedShellBall 2 6448 50 = fast43Shells 50 := by
  apply shell_from_blocks 2 6448 50 fast43Blocks50 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast43Shell50Block0
  · exact fast43Shell50Block1
  · exact fast43Shell50Block2
  · exact fast43Shell50Block3
  · exact fast43Shell50Block4
  · exact fast43Shell50Block5
  · exact fast43Shell50Block6
  · exact fast43Shell50Block7
  · exact fast43Shell50Block8
  · exact fast43Shell50Block9
  · exact fast43Shell50Block10
  · exact fast43Shell50Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell51 : weightedShellBall 2 6448 51 = fast43Shells 51 := by decide +kernel

private def fast43Blocks52 : Fin 12 → Ball := ![⟨0,0,6417⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell52Block0 : fourCells 2 6448 52 0 = fast43Blocks52 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell52Block1 : fourCells 2 6448 52 1 = fast43Blocks52 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell52Block2 : fourCells 2 6448 52 2 = fast43Blocks52 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell52Block3 : fourCells 2 6448 52 3 = fast43Blocks52 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell52Block4 : fourCells 2 6448 52 4 = fast43Blocks52 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell52Block5 : fourCells 2 6448 52 5 = fast43Blocks52 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell52Block6 : fourCells 2 6448 52 6 = fast43Blocks52 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell52Block7 : fourCells 2 6448 52 7 = fast43Blocks52 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell52Block8 : fourCells 2 6448 52 8 = fast43Blocks52 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell52Block9 : fourCells 2 6448 52 9 = fast43Blocks52 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell52Block10 : fourCells 2 6448 52 10 = fast43Blocks52 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell52Block11 : fourCells 2 6448 52 11 = fast43Blocks52 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell52 : weightedShellBall 2 6448 52 = fast43Shells 52 := by
  apply shell_from_blocks 2 6448 52 fast43Blocks52 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast43Shell52Block0
  · exact fast43Shell52Block1
  · exact fast43Shell52Block2
  · exact fast43Shell52Block3
  · exact fast43Shell52Block4
  · exact fast43Shell52Block5
  · exact fast43Shell52Block6
  · exact fast43Shell52Block7
  · exact fast43Shell52Block8
  · exact fast43Shell52Block9
  · exact fast43Shell52Block10
  · exact fast43Shell52Block11

private def fast43Blocks53 : Fin 12 → Ball := ![⟨0,0,7696⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell53Block0 : fourCells 2 6448 53 0 = fast43Blocks53 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell53Block1 : fourCells 2 6448 53 1 = fast43Blocks53 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell53Block2 : fourCells 2 6448 53 2 = fast43Blocks53 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell53Block3 : fourCells 2 6448 53 3 = fast43Blocks53 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell53Block4 : fourCells 2 6448 53 4 = fast43Blocks53 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell53Block5 : fourCells 2 6448 53 5 = fast43Blocks53 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell53Block6 : fourCells 2 6448 53 6 = fast43Blocks53 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell53Block7 : fourCells 2 6448 53 7 = fast43Blocks53 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell53Block8 : fourCells 2 6448 53 8 = fast43Blocks53 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell53Block9 : fourCells 2 6448 53 9 = fast43Blocks53 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell53Block10 : fourCells 2 6448 53 10 = fast43Blocks53 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell53Block11 : fourCells 2 6448 53 11 = fast43Blocks53 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell53 : weightedShellBall 2 6448 53 = fast43Shells 53 := by
  apply shell_from_blocks 2 6448 53 fast43Blocks53 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast43Shell53Block0
  · exact fast43Shell53Block1
  · exact fast43Shell53Block2
  · exact fast43Shell53Block3
  · exact fast43Shell53Block4
  · exact fast43Shell53Block5
  · exact fast43Shell53Block6
  · exact fast43Shell53Block7
  · exact fast43Shell53Block8
  · exact fast43Shell53Block9
  · exact fast43Shell53Block10
  · exact fast43Shell53Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell54 : weightedShellBall 2 6448 54 = fast43Shells 54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell55 : weightedShellBall 2 6448 55 = fast43Shells 55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell56 : weightedShellBall 2 6448 56 = fast43Shells 56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell57 : weightedShellBall 2 6448 57 = fast43Shells 57 := by decide +kernel

private def fast43Blocks58 : Fin 12 → Ball := ![⟨0,0,7979⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell58Block0 : fourCells 2 6448 58 0 = fast43Blocks58 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell58Block1 : fourCells 2 6448 58 1 = fast43Blocks58 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell58Block2 : fourCells 2 6448 58 2 = fast43Blocks58 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell58Block3 : fourCells 2 6448 58 3 = fast43Blocks58 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell58Block4 : fourCells 2 6448 58 4 = fast43Blocks58 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell58Block5 : fourCells 2 6448 58 5 = fast43Blocks58 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell58Block6 : fourCells 2 6448 58 6 = fast43Blocks58 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell58Block7 : fourCells 2 6448 58 7 = fast43Blocks58 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell58Block8 : fourCells 2 6448 58 8 = fast43Blocks58 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell58Block9 : fourCells 2 6448 58 9 = fast43Blocks58 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell58Block10 : fourCells 2 6448 58 10 = fast43Blocks58 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell58Block11 : fourCells 2 6448 58 11 = fast43Blocks58 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell58 : weightedShellBall 2 6448 58 = fast43Shells 58 := by
  apply shell_from_blocks 2 6448 58 fast43Blocks58 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast43Shell58Block0
  · exact fast43Shell58Block1
  · exact fast43Shell58Block2
  · exact fast43Shell58Block3
  · exact fast43Shell58Block4
  · exact fast43Shell58Block5
  · exact fast43Shell58Block6
  · exact fast43Shell58Block7
  · exact fast43Shell58Block8
  · exact fast43Shell58Block9
  · exact fast43Shell58Block10
  · exact fast43Shell58Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell59 : weightedShellBall 2 6448 59 = fast43Shells 59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shell60 : weightedShellBall 2 6448 60 = fast43Shells 60 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast43Shells_correct : ∀ n : Fin 61, weightedShellBall 2 6448 n.val = fast43Shells n := by
  intro n
  fin_cases n
  · exact fast43Shell0
  · exact fast43Shell1
  · exact fast43Shell2
  · exact fast43Shell3
  · exact fast43Shell4
  · exact fast43Shell5
  · exact fast43Shell6
  · exact fast43Shell7
  · exact fast43Shell8
  · exact fast43Shell9
  · exact fast43Shell10
  · exact fast43Shell11
  · exact fast43Shell12
  · exact fast43Shell13
  · exact fast43Shell14
  · exact fast43Shell15
  · exact fast43Shell16
  · exact fast43Shell17
  · exact fast43Shell18
  · exact fast43Shell19
  · exact fast43Shell20
  · exact fast43Shell21
  · exact fast43Shell22
  · exact fast43Shell23
  · exact fast43Shell24
  · exact fast43Shell25
  · exact fast43Shell26
  · exact fast43Shell27
  · exact fast43Shell28
  · exact fast43Shell29
  · exact fast43Shell30
  · exact fast43Shell31
  · exact fast43Shell32
  · exact fast43Shell33
  · exact fast43Shell34
  · exact fast43Shell35
  · exact fast43Shell36
  · exact fast43Shell37
  · exact fast43Shell38
  · exact fast43Shell39
  · exact fast43Shell40
  · exact fast43Shell41
  · exact fast43Shell42
  · exact fast43Shell43
  · exact fast43Shell44
  · exact fast43Shell45
  · exact fast43Shell46
  · exact fast43Shell47
  · exact fast43Shell48
  · exact fast43Shell49
  · exact fast43Shell50
  · exact fast43Shell51
  · exact fast43Shell52
  · exact fast43Shell53
  · exact fast43Shell54
  · exact fast43Shell55
  · exact fast43Shell56
  · exact fast43Shell57
  · exact fast43Shell58
  · exact fast43Shell59
  · exact fast43Shell60

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private def endpointCert43 : endpointGuard 2 1 true := by
  have h := endpointSum_eq_table 2 6448 fast43Shells fast43Shells_correct
  unfold endpointGuard
  rw [show endpointMilli 2 1 true = 6448 by decide, h]
  decide +kernel

end A263979EndpointRuntime
theorem OMA.solution : OMA.R_oeis_a263979_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro i hbounds
  have h (b : Bool) : A263979Quadrature.endpointGuard 2 i b := by
    apply (A263979EndpointRuntime.endpointGuard_agrees 2 i b).mp
    have ih : i=0 ∨ i=1 := by
      have e : i.val = 0 ∨ i.val = 1 := by omega
      rcases e with e|e
      · exact Or.inl (Fin.ext e)
      · exact Or.inr (Fin.ext e)
    rcases ih with rfl|rfl <;> cases b
    · exact A263979EndpointRuntime.endpointCert40
    · exact A263979EndpointRuntime.endpointCert41
    · exact A263979EndpointRuntime.endpointCert42
    · exact A263979EndpointRuntime.endpointCert43
  simpa [A263979Hecke.thetaUpper,A263979Hecke.harmonicTheta,
    A263979Hecke.thetaGeneratorTerm,A263979Known.left,A263979Known.right,
    A263979Known.upperMillis] using A263979Quadrature.sign_at 2 i h
