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

def fast44Shells : Fin 61 → Ball := ![⟨0,0,0⟩,⟨-12852102453672711643269712995230757463233768983616088860170099764,33417797477979359148240919140191168189424050110229077646809775164,71025985336296⟩,⟨5667426940145305296570325702365930684618583706202180674059536640,-99989650353166140031926726381187387031640028341977720021774193408,50340790237440⟩,⟨0,0,0⟩,⟨5788666520635075115234896085188980978113938868466282221256949760,6857099429423584657510682327842588217240687013289309158354141184,35659596300288⟩,⟨1399867531641242110968380036321141074989878109387622516150301800,1149383771921796915715688097103710516824013530404624045236444304,235207646357320⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-914015498424550962310597266427790074613174116903353435815936,-401015327515055113196899959026269896838026832839998488707072,25247424184320⟩,⟨71916099390997441885139942408311562391134345823001727773500,27379283593540967961529827212659884325039777943153708768172,70371691099632⟩,⟨-7954853858162099681859457971311505346406721513964594038272,-2675683156967787488320985162143091805221505672005917224960,165850856202752⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨2268707297735469604248499034227518822030308573748197656,565863336305066157321811444497276041776865831953748088,1023979245567152⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨358847817967877970346757128808021362628534827220992,71141501904934431611995840552624671958488439586816,17920818151424⟩,⟨-41047519782665339519118218698203839347156600391496,-7616883709113858589652243860278680285224374253568,71466018480584⟩,⟨-1201986462596642435054863120020900078747188111616,-209628593732334702653706681746728777172324155392,49621385935872⟩,⟨0,0,0⟩,⟨5693211059186814783913312904609811076525588480,886291336167489423996832931272477591447699456,117450749050880⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨2177483328560590387785071368864609743360,267234398124458813953860802092056149788,773829297703284⟩,⟨-129557571236241948874464351639765821440,-15254316884710928512879307659140762112,722317212248576⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-3659052242182309081585667974348224,-384026132243336562175031111948376,394638581521912⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-1650281115248305033640260141056,-156229241268602905273055576064,14096082665472⟩,⟨0,0,0⟩,⟨8157901712661919791690403328,724934077804917336493050368,55561453921792⟩,⟨0,0,0⟩,⟨10325613645170634698440704,864542868589492714635264,38938282426368⟩,⟨-408484468285089819764832,-33241149847988472242840,27676251693000⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-91404700230503890944,-6860254784077692928,97506805415936⟩,⟨-1427879316108891296,-104461413679732536,53982378347632⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨21086584022448,1099300588848,289815609787200⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,473925673762240⟩,⟨0,0,700191596584704⟩,⟨0,0,0⟩,⟨0,0,722209285668864⟩,⟨0,0,1332563234996280⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,409506531336704⟩,⟨0,0,0⟩,⟨0,0,0⟩]

end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell0 : weightedShellBall 2 9099 0 = fast44Shells 0 := by decide +kernel

private def fast44Blocks1 : Fin 12 → Ball := ![⟨-19561846911937193432976526853994930484971450502351454187128078129,24216541312861589045600360214131792430891025431211944504146387876,2573⟩,⟨19191901995837547006217766785263844873892576366263688196443502771,-51156186780638360026894543329652541957063398426348102527591480739,4695⟩,⟨-5989640421102324679503013506370765176173262432674373764050340996,54737349206598230705991753751397586869968792376350543636486672935,8867⟩,⟨418363471406546039380733266877096658716595380757297601480911808,-23005425529805212540795835828106476878386349834090456216389585530,6537⟩,⟨2759767453648764452586399923926844108918172877171587191194201039,3634710393806185540752613706408169962173059555673022438855705852,73881⟩,⟨-32195670665014669378771751215717706810821301275519838807643815,-72868105322016553604788279648591013657136603121427318169128863,420000⟩,⟨624483372972609061544883751890647367794616947426046884767671,328889093625801107343221154095907834064994363540978296637512,9031806⟩,⟨-13979825713091286178276439927884042662731959386692830292,-17099307060366999783883844319702012641182582813944673480,52158909⟩,⟨350476885754057123180087607410173087040713798974584,104875270354126434153271213895203453060235287164750,2272677458⟩,⟨-28875892694737683026979861319752601003174,-28013186552721919978297493245167171728554,12641335236⟩,⟨2291211612218763564964435013592,496004050768740971661896472032,2837697557772⟩,⟨0,0,14903823056340⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell1Block0 : fourCells 2 9099 1 0 = fast44Blocks1 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell1Block1 : fourCells 2 9099 1 1 = fast44Blocks1 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell1Block2 : fourCells 2 9099 1 2 = fast44Blocks1 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell1Block3 : fourCells 2 9099 1 3 = fast44Blocks1 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell1Block4 : fourCells 2 9099 1 4 = fast44Blocks1 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell1Block5 : fourCells 2 9099 1 5 = fast44Blocks1 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell1Block6 : fourCells 2 9099 1 6 = fast44Blocks1 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell1Block7 : fourCells 2 9099 1 7 = fast44Blocks1 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell1Block8 : fourCells 2 9099 1 8 = fast44Blocks1 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell1Block9 : fourCells 2 9099 1 9 = fast44Blocks1 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell1Block10 : fourCells 2 9099 1 10 = fast44Blocks1 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell1Block11 : fourCells 2 9099 1 11 = fast44Blocks1 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell1 : weightedShellBall 2 9099 1 = fast44Shells 1 := by
  apply shell_from_blocks 2 9099 1 fast44Blocks1 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast44Shell1Block0
  · exact fast44Shell1Block1
  · exact fast44Shell1Block2
  · exact fast44Shell1Block3
  · exact fast44Shell1Block4
  · exact fast44Shell1Block5
  · exact fast44Shell1Block6
  · exact fast44Shell1Block7
  · exact fast44Shell1Block8
  · exact fast44Shell1Block9
  · exact fast44Shell1Block10
  · exact fast44Shell1Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast44Blocks2 : Fin 12 → Ball := ![⟨-51789649711255545095523605943462839426879009879119926391426058,606169541191674802455770334822340930308685440059676818828564156,125⟩,⟨-1417887696021739859558410851205928373087491618361119843787561,-254214515407170950912302943061426257299331265132712630914821396,133⟩,⟨31436909689652169842161004795885299340072000864174435556679887,39422485154529508858677141332829315383931206225414924807632462,929⟩,⟨-374742625395766635506659029438520981848860250525300009630899,-796407855546612652429367157731063637664651588888674499848608,4773⟩,⟨6984016976039239529382021779414452892754549752010814830771,3468793766845674185356964892188237347138233437273114204775,99156⟩,⟨-158901655001485731005392620382968064980685275155336224,-185199425316428859551842806721942701308614457030224919,578330⟩,⟨3898695656511536886684873055572540590279866437782,1066392242413415115080721428340803186655530424269,24908097⟩,⟨-326299918431675633926327935720841675937,-301837664161277245411326954036958122456,140183952⟩,⟨25437605682499758347745863174,4877135764746304595957247160,31120261410⟩,⟨0,0,165357674960⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell2Block0 : fourCells 2 9099 2 0 = fast44Blocks2 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell2Block1 : fourCells 2 9099 2 1 = fast44Blocks2 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell2Block2 : fourCells 2 9099 2 2 = fast44Blocks2 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell2Block3 : fourCells 2 9099 2 3 = fast44Blocks2 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell2Block4 : fourCells 2 9099 2 4 = fast44Blocks2 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell2Block5 : fourCells 2 9099 2 5 = fast44Blocks2 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell2Block6 : fourCells 2 9099 2 6 = fast44Blocks2 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell2Block7 : fourCells 2 9099 2 7 = fast44Blocks2 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell2Block8 : fourCells 2 9099 2 8 = fast44Blocks2 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell2Block9 : fourCells 2 9099 2 9 = fast44Blocks2 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell2Block10 : fourCells 2 9099 2 10 = fast44Blocks2 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell2Block11 : fourCells 2 9099 2 11 = fast44Blocks2 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell2 : weightedShellBall 2 9099 2 = fast44Shells 2 := by
  apply shell_from_blocks 2 9099 2 fast44Blocks2 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast44Shell2Block0
  · exact fast44Shell2Block1
  · exact fast44Shell2Block2
  · exact fast44Shell2Block3
  · exact fast44Shell2Block4
  · exact fast44Shell2Block5
  · exact fast44Shell2Block6
  · exact fast44Shell2Block7
  · exact fast44Shell2Block8
  · exact fast44Shell2Block9
  · exact fast44Shell2Block10
  · exact fast44Shell2Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell3 : weightedShellBall 2 9099 3 = fast44Shells 3 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast44Blocks4 : Fin 12 → Ball := ![⟨357582362712853715277720380544428433938068867599081881041258,427185949720622785935222080755178762340406382678239484347924,75⟩,⟨-4348247329920220077617370622085315645808385979812143067038,-8698293626422542771893616442677340942029289982639443780953,119⟩,⟨78051986879660862515500695527106660990077603823500934040,36481006338199567396174578194675842927275038472578447730,1210⟩,⟨-1803750839849483401969919840313445237222098308763004,-2003894861077879094246334605755540175750710326012597,6528⟩,⟨43342675717212717191204316739079661919721675796,10755353424935551576437629793301935604296192450,273071⟩,⟨-3683353119106428481561271766656106245,-3248271951879064565523050408683253749,1553906⟩,⟨282249399248748639737516208,47192702304844900904993896,341075724⟩,⟨0,0,1833578399⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell4Block0 : fourCells 2 9099 4 0 = fast44Blocks4 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell4Block1 : fourCells 2 9099 4 1 = fast44Blocks4 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell4Block2 : fourCells 2 9099 4 2 = fast44Blocks4 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell4Block3 : fourCells 2 9099 4 3 = fast44Blocks4 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell4Block4 : fourCells 2 9099 4 4 = fast44Blocks4 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell4Block5 : fourCells 2 9099 4 5 = fast44Blocks4 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell4Block6 : fourCells 2 9099 4 6 = fast44Blocks4 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell4Block7 : fourCells 2 9099 4 7 = fast44Blocks4 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell4Block8 : fourCells 2 9099 4 8 = fast44Blocks4 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell4Block9 : fourCells 2 9099 4 9 = fast44Blocks4 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell4Block10 : fourCells 2 9099 4 10 = fast44Blocks4 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell4Block11 : fourCells 2 9099 4 11 = fast44Blocks4 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell4 : weightedShellBall 2 9099 4 = fast44Shells 4 := by
  apply shell_from_blocks 2 9099 4 fast44Blocks4 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast44Shell4Block0
  · exact fast44Shell4Block1
  · exact fast44Shell4Block2
  · exact fast44Shell4Block3
  · exact fast44Shell4Block4
  · exact fast44Shell4Block5
  · exact fast44Shell4Block6
  · exact fast44Shell4Block7
  · exact fast44Shell4Block8
  · exact fast44Shell4Block9
  · exact fast44Shell4Block10
  · exact fast44Shell4Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast44Blocks5 : Fin 12 → Ball := ![⟨14925912423150655901916204832934926938417824531190473916501,12281668080443246606135721391713021143668990632748676060311,77⟩,⟨-37624593904440138140851506947915136679499174448783739711,-57345336027495527568300067593743235598231690721993256577,121⟩,⟨118659018953762721504287143284514915727874801890316950,43076365145712589282772592495976862121906650870448641,1476⟩,⟨-121269036419673441011132229099150166488043348064,-120247239933535546219994253409139720112052388969,8044⟩,⟨120068949116434443690908871733570873402531,24583945559791068159268190799389716760399,500866⟩,⟨-19392312307497115326238264078,-16208243186921583394735623159,2817361⟩,⟨2727952513372196,401681158912700,1421895078⟩,⟨0,0,1076347282⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell5Block0 : fourCells 2 9099 5 0 = fast44Blocks5 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell5Block1 : fourCells 2 9099 5 1 = fast44Blocks5 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell5Block2 : fourCells 2 9099 5 2 = fast44Blocks5 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell5Block3 : fourCells 2 9099 5 3 = fast44Blocks5 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell5Block4 : fourCells 2 9099 5 4 = fast44Blocks5 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell5Block5 : fourCells 2 9099 5 5 = fast44Blocks5 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell5Block6 : fourCells 2 9099 5 6 = fast44Blocks5 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell5Block7 : fourCells 2 9099 5 7 = fast44Blocks5 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell5Block8 : fourCells 2 9099 5 8 = fast44Blocks5 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell5Block9 : fourCells 2 9099 5 9 = fast44Blocks5 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell5Block10 : fourCells 2 9099 5 10 = fast44Blocks5 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell5Block11 : fourCells 2 9099 5 11 = fast44Blocks5 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell5 : weightedShellBall 2 9099 5 = fast44Shells 5 := by
  apply shell_from_blocks 2 9099 5 fast44Blocks5 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast44Shell5Block0
  · exact fast44Shell5Block1
  · exact fast44Shell5Block2
  · exact fast44Shell5Block3
  · exact fast44Shell5Block4
  · exact fast44Shell5Block5
  · exact fast44Shell5Block6
  · exact fast44Shell5Block7
  · exact fast44Shell5Block8
  · exact fast44Shell5Block9
  · exact fast44Shell5Block10
  · exact fast44Shell5Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell6 : weightedShellBall 2 9099 6 = fast44Shells 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell7 : weightedShellBall 2 9099 7 = fast44Shells 7 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast44Blocks8 : Fin 12 → Ball := ![⟨871693554376702812798569121162302402358264569163299593,382459678616836425351123980429277800916158951308769740,79⟩,⟨-20449213512825560932060261445119672144963246393694,-21660387907842430831275247899509489212305556229277,139⟩,⟨481561525627574261252550041729937347148083995,107420058697966244877314105641769302004430890,3128⟩,⟨-41536866105864674634439578411243262,-34911668578092992209363998417231745,17348⟩,⟨3129952502980133684564979,447173393465998849040689,3736456⟩,⟨0,0,20320670⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell8Block0 : fourCells 2 9099 8 0 = fast44Blocks8 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell8Block1 : fourCells 2 9099 8 1 = fast44Blocks8 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell8Block2 : fourCells 2 9099 8 2 = fast44Blocks8 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell8Block3 : fourCells 2 9099 8 3 = fast44Blocks8 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell8Block4 : fourCells 2 9099 8 4 = fast44Blocks8 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell8Block5 : fourCells 2 9099 8 5 = fast44Blocks8 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell8Block6 : fourCells 2 9099 8 6 = fast44Blocks8 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell8Block7 : fourCells 2 9099 8 7 = fast44Blocks8 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell8Block8 : fourCells 2 9099 8 8 = fast44Blocks8 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell8Block9 : fourCells 2 9099 8 9 = fast44Blocks8 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell8Block10 : fourCells 2 9099 8 10 = fast44Blocks8 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell8Block11 : fourCells 2 9099 8 11 = fast44Blocks8 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell8 : weightedShellBall 2 9099 8 = fast44Shells 8 := by
  apply shell_from_blocks 2 9099 8 fast44Blocks8 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast44Shell8Block0
  · exact fast44Shell8Block1
  · exact fast44Shell8Block2
  · exact fast44Shell8Block3
  · exact fast44Shell8Block4
  · exact fast44Shell8Block5
  · exact fast44Shell8Block6
  · exact fast44Shell8Block7
  · exact fast44Shell8Block8
  · exact fast44Shell8Block9
  · exact fast44Shell8Block10
  · exact fast44Shell8Block11

private def fast44Blocks9 : Fin 12 → Ball := ![⟨33830874134752162134846584382901720622739867365829694,12879904093506857787090122927680316957052476747142708,81⟩,⟨-166968149896012622416388645922439025972806413002,-165988428304603882970191227214492348438747447145,155⟩,⟨796110125160918562081212337038224364286058,158419482401551403325413141360636903762751,4170⟩,⟨-2995972287444413997322022361524,-2443420027931055337314237793562,23183⟩,⟨9665125028809792149,1273964269234528171,7582513⟩,⟨0,0,25494086⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell9Block0 : fourCells 2 9099 9 0 = fast44Blocks9 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell9Block1 : fourCells 2 9099 9 1 = fast44Blocks9 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell9Block2 : fourCells 2 9099 9 2 = fast44Blocks9 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell9Block3 : fourCells 2 9099 9 3 = fast44Blocks9 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell9Block4 : fourCells 2 9099 9 4 = fast44Blocks9 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell9Block5 : fourCells 2 9099 9 5 = fast44Blocks9 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell9Block6 : fourCells 2 9099 9 6 = fast44Blocks9 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell9Block7 : fourCells 2 9099 9 7 = fast44Blocks9 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell9Block8 : fourCells 2 9099 9 8 = fast44Blocks9 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell9Block9 : fourCells 2 9099 9 9 = fast44Blocks9 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell9Block10 : fourCells 2 9099 9 10 = fast44Blocks9 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell9Block11 : fourCells 2 9099 9 11 = fast44Blocks9 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell9 : weightedShellBall 2 9099 9 = fast44Shells 9 := by
  apply shell_from_blocks 2 9099 9 fast44Blocks9 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast44Shell9Block0
  · exact fast44Shell9Block1
  · exact fast44Shell9Block2
  · exact fast44Shell9Block3
  · exact fast44Shell9Block4
  · exact fast44Shell9Block5
  · exact fast44Shell9Block6
  · exact fast44Shell9Block7
  · exact fast44Shell9Block8
  · exact fast44Shell9Block9
  · exact fast44Shell9Block10
  · exact fast44Shell9Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast44Blocks10 : Fin 12 → Ball := ![⟨1321946741721679264979090906957603099600832091570102,444648932352458066287026776628575162832594848730548,84⟩,⟨-1371032732773007516968654322532489023950721533,-1296348893958636574271758276776691097238987767,155⟩,⟨1332665786594735028803012231191597398915,240022199536960720285900675674930575203,5637⟩,⟨-218450965236847870457426171,-173936476724319978257904079,31356⟩,⟨30236834805514,3720655528455,15576091⟩,⟨0,0,11947934⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell10Block0 : fourCells 2 9099 10 0 = fast44Blocks10 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell10Block1 : fourCells 2 9099 10 1 = fast44Blocks10 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell10Block2 : fourCells 2 9099 10 2 = fast44Blocks10 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell10Block3 : fourCells 2 9099 10 3 = fast44Blocks10 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell10Block4 : fourCells 2 9099 10 4 = fast44Blocks10 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell10Block5 : fourCells 2 9099 10 5 = fast44Blocks10 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell10Block6 : fourCells 2 9099 10 6 = fast44Blocks10 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell10Block7 : fourCells 2 9099 10 7 = fast44Blocks10 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell10Block8 : fourCells 2 9099 10 8 = fast44Blocks10 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell10Block9 : fourCells 2 9099 10 9 = fast44Blocks10 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell10Block10 : fourCells 2 9099 10 10 = fast44Blocks10 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell10Block11 : fourCells 2 9099 10 11 = fast44Blocks10 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell10 : weightedShellBall 2 9099 10 = fast44Shells 10 := by
  apply shell_from_blocks 2 9099 10 fast44Blocks10 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast44Shell10Block0
  · exact fast44Shell10Block1
  · exact fast44Shell10Block2
  · exact fast44Shell10Block3
  · exact fast44Shell10Block4
  · exact fast44Shell10Block5
  · exact fast44Shell10Block6
  · exact fast44Shell10Block7
  · exact fast44Shell10Block8
  · exact fast44Shell10Block9
  · exact fast44Shell10Block10
  · exact fast44Shell10Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell11 : weightedShellBall 2 9099 11 = fast44Shells 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell12 : weightedShellBall 2 9099 12 = fast44Shells 12 := by decide +kernel

private def fast44Blocks13 : Fin 12 → Ball := ![⟨82065357752354134349807625674195944958696151844,20468827448182811026715859351065249360844825690,93⟩,⟨-784736931724061558144054124497229508822,-669552372730248957344633719235657130290,197⟩,⟨6607233393958606623033267978918,937593126382559032851076799531,14796⟩,⟨-88919190295513,-67371510346860,81803⟩,⟨0,0,36943245⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell13Block0 : fourCells 2 9099 13 0 = fast44Blocks13 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell13Block1 : fourCells 2 9099 13 1 = fast44Blocks13 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell13Block2 : fourCells 2 9099 13 2 = fast44Blocks13 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell13Block3 : fourCells 2 9099 13 3 = fast44Blocks13 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell13Block4 : fourCells 2 9099 13 4 = fast44Blocks13 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell13Block5 : fourCells 2 9099 13 5 = fast44Blocks13 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell13Block6 : fourCells 2 9099 13 6 = fast44Blocks13 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell13Block7 : fourCells 2 9099 13 7 = fast44Blocks13 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell13Block8 : fourCells 2 9099 13 8 = fast44Blocks13 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell13Block9 : fourCells 2 9099 13 9 = fast44Blocks13 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell13Block10 : fourCells 2 9099 13 10 = fast44Blocks13 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell13Block11 : fourCells 2 9099 13 11 = fast44Blocks13 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell13 : weightedShellBall 2 9099 13 = fast44Shells 13 := by
  apply shell_from_blocks 2 9099 13 fast44Blocks13 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast44Shell13Block0
  · exact fast44Shell13Block1
  · exact fast44Shell13Block2
  · exact fast44Shell13Block3
  · exact fast44Shell13Block4
  · exact fast44Shell13Block5
  · exact fast44Shell13Block6
  · exact fast44Shell13Block7
  · exact fast44Shell13Block8
  · exact fast44Shell13Block9
  · exact fast44Shell13Block10
  · exact fast44Shell13Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell14 : weightedShellBall 2 9099 14 = fast44Shells 14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell15 : weightedShellBall 2 9099 15 = fast44Shells 15 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast44Blocks16 : Fin 12 → Ball := ![⟨5347249180067807516211715422228937042252180,1060090987832558907600274710345145200584977,107⟩,⟨-467956588256368317305131923145657,-374710841334102893210793744904387,263⟩,⟨34689037068128504274955,4117612181940829620029,41274⟩,⟨0,0,225397⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell16Block0 : fourCells 2 9099 16 0 = fast44Blocks16 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell16Block1 : fourCells 2 9099 16 1 = fast44Blocks16 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell16Block2 : fourCells 2 9099 16 2 = fast44Blocks16 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell16Block3 : fourCells 2 9099 16 3 = fast44Blocks16 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell16Block4 : fourCells 2 9099 16 4 = fast44Blocks16 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell16Block5 : fourCells 2 9099 16 5 = fast44Blocks16 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell16Block6 : fourCells 2 9099 16 6 = fast44Blocks16 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell16Block7 : fourCells 2 9099 16 7 = fast44Blocks16 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell16Block8 : fourCells 2 9099 16 8 = fast44Blocks16 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell16Block9 : fourCells 2 9099 16 9 = fast44Blocks16 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell16Block10 : fourCells 2 9099 16 10 = fast44Blocks16 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell16Block11 : fourCells 2 9099 16 11 = fast44Blocks16 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell16 : weightedShellBall 2 9099 16 = fast44Shells 16 := by
  apply shell_from_blocks 2 9099 16 fast44Blocks16 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast44Shell16Block0
  · exact fast44Shell16Block1
  · exact fast44Shell16Block2
  · exact fast44Shell16Block3
  · exact fast44Shell16Block4
  · exact fast44Shell16Block5
  · exact fast44Shell16Block6
  · exact fast44Shell16Block7
  · exact fast44Shell16Block8
  · exact fast44Shell16Block9
  · exact fast44Shell16Block10
  · exact fast44Shell16Block11

private def fast44Blocks17 : Fin 12 → Ball := ![⟨216975826213607450129652151032014307338146,40262594300617795914177435787315572038762,113⟩,⟨-3967130572732092646407977908773,-3125855059563127019206817199652,296⟩,⟨60838311230235894650,6866609098259378874,58643⟩,⟨0,0,318715⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell17Block0 : fourCells 2 9099 17 0 = fast44Blocks17 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell17Block1 : fourCells 2 9099 17 1 = fast44Blocks17 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell17Block2 : fourCells 2 9099 17 2 = fast44Blocks17 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell17Block3 : fourCells 2 9099 17 3 = fast44Blocks17 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell17Block4 : fourCells 2 9099 17 4 = fast44Blocks17 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell17Block5 : fourCells 2 9099 17 5 = fast44Blocks17 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell17Block6 : fourCells 2 9099 17 6 = fast44Blocks17 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell17Block7 : fourCells 2 9099 17 7 = fast44Blocks17 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell17Block8 : fourCells 2 9099 17 8 = fast44Blocks17 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell17Block9 : fourCells 2 9099 17 9 = fast44Blocks17 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell17Block10 : fourCells 2 9099 17 10 = fast44Blocks17 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell17Block11 : fourCells 2 9099 17 11 = fast44Blocks17 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell17 : weightedShellBall 2 9099 17 = fast44Shells 17 := by
  apply shell_from_blocks 2 9099 17 fast44Blocks17 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast44Shell17Block0
  · exact fast44Shell17Block1
  · exact fast44Shell17Block2
  · exact fast44Shell17Block3
  · exact fast44Shell17Block4
  · exact fast44Shell17Block5
  · exact fast44Shell17Block6
  · exact fast44Shell17Block7
  · exact fast44Shell17Block8
  · exact fast44Shell17Block9
  · exact fast44Shell17Block10
  · exact fast44Shell17Block11

private def fast44Blocks18 : Fin 12 → Ball := ![⟨8834959326691131672350120992210363030690,1540832743956257311029276314547384110626,121⟩,⟨-33733180451674785278275955823,-26202173693173914238639485240,331⟩,⟨107089824544296454,11534395501538966,83622⟩,⟨0,0,280658⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell18Block0 : fourCells 2 9099 18 0 = fast44Blocks18 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell18Block1 : fourCells 2 9099 18 1 = fast44Blocks18 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell18Block2 : fourCells 2 9099 18 2 = fast44Blocks18 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell18Block3 : fourCells 2 9099 18 3 = fast44Blocks18 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell18Block4 : fourCells 2 9099 18 4 = fast44Blocks18 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell18Block5 : fourCells 2 9099 18 5 = fast44Blocks18 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell18Block6 : fourCells 2 9099 18 6 = fast44Blocks18 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell18Block7 : fourCells 2 9099 18 7 = fast44Blocks18 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell18Block8 : fourCells 2 9099 18 8 = fast44Blocks18 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell18Block9 : fourCells 2 9099 18 9 = fast44Blocks18 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell18Block10 : fourCells 2 9099 18 10 = fast44Blocks18 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell18Block11 : fourCells 2 9099 18 11 = fast44Blocks18 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell18 : weightedShellBall 2 9099 18 = fast44Shells 18 := by
  apply shell_from_blocks 2 9099 18 fast44Blocks18 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast44Shell18Block0
  · exact fast44Shell18Block1
  · exact fast44Shell18Block2
  · exact fast44Shell18Block3
  · exact fast44Shell18Block4
  · exact fast44Shell18Block5
  · exact fast44Shell18Block6
  · exact fast44Shell18Block7
  · exact fast44Shell18Block8
  · exact fast44Shell18Block9
  · exact fast44Shell18Block10
  · exact fast44Shell18Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell19 : weightedShellBall 2 9099 19 = fast44Shells 19 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast44Blocks20 : Fin 12 → Ball := ![⟨14782865079628734312875909591518238809,2301324350635914449006478305192361449,142⟩,⟨-2458541755385822500084500,-1863859205185159360511668,426⟩,⟨334955348811,33159096408,171622⟩,⟨0,0,132780⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell20Block0 : fourCells 2 9099 20 0 = fast44Blocks20 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell20Block1 : fourCells 2 9099 20 1 = fast44Blocks20 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell20Block2 : fourCells 2 9099 20 2 = fast44Blocks20 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell20Block3 : fourCells 2 9099 20 3 = fast44Blocks20 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell20Block4 : fourCells 2 9099 20 4 = fast44Blocks20 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell20Block5 : fourCells 2 9099 20 5 = fast44Blocks20 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell20Block6 : fourCells 2 9099 20 6 = fast44Blocks20 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell20Block7 : fourCells 2 9099 20 7 = fast44Blocks20 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell20Block8 : fourCells 2 9099 20 8 = fast44Blocks20 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell20Block9 : fourCells 2 9099 20 9 = fast44Blocks20 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell20Block10 : fourCells 2 9099 20 10 = fast44Blocks20 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell20Block11 : fourCells 2 9099 20 11 = fast44Blocks20 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell20 : weightedShellBall 2 9099 20 = fast44Shells 20 := by
  apply shell_from_blocks 2 9099 20 fast44Blocks20 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast44Shell20Block0
  · exact fast44Shell20Block1
  · exact fast44Shell20Block2
  · exact fast44Shell20Block3
  · exact fast44Shell20Block4
  · exact fast44Shell20Block5
  · exact fast44Shell20Block6
  · exact fast44Shell20Block7
  · exact fast44Shell20Block8
  · exact fast44Shell20Block9
  · exact fast44Shell20Block10
  · exact fast44Shell20Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell21 : weightedShellBall 2 9099 21 = fast44Shells 21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell22 : weightedShellBall 2 9099 22 = fast44Shells 22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell23 : weightedShellBall 2 9099 23 = fast44Shells 23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell24 : weightedShellBall 2 9099 24 = fast44Shells 24 := by decide +kernel

private def fast44Blocks25 : Fin 12 → Ball := ![⟨1765194531115354677041124955791,216635733513067033433226888557,237⟩,⟨-115670841390351,-83950430817680,863⟩,⟨0,0,626211⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell25Block0 : fourCells 2 9099 25 0 = fast44Blocks25 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell25Block1 : fourCells 2 9099 25 1 = fast44Blocks25 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell25Block2 : fourCells 2 9099 25 2 = fast44Blocks25 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell25Block3 : fourCells 2 9099 25 3 = fast44Blocks25 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell25Block4 : fourCells 2 9099 25 4 = fast44Blocks25 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell25Block5 : fourCells 2 9099 25 5 = fast44Blocks25 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell25Block6 : fourCells 2 9099 25 6 = fast44Blocks25 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell25Block7 : fourCells 2 9099 25 7 = fast44Blocks25 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell25Block8 : fourCells 2 9099 25 8 = fast44Blocks25 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell25Block9 : fourCells 2 9099 25 9 = fast44Blocks25 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell25Block10 : fourCells 2 9099 25 10 = fast44Blocks25 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell25Block11 : fourCells 2 9099 25 11 = fast44Blocks25 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell25 : weightedShellBall 2 9099 25 = fast44Shells 25 := by
  apply shell_from_blocks 2 9099 25 fast44Blocks25 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast44Shell25Block0
  · exact fast44Shell25Block1
  · exact fast44Shell25Block2
  · exact fast44Shell25Block3
  · exact fast44Shell25Block4
  · exact fast44Shell25Block5
  · exact fast44Shell25Block6
  · exact fast44Shell25Block7
  · exact fast44Shell25Block8
  · exact fast44Shell25Block9
  · exact fast44Shell25Block10
  · exact fast44Shell25Block11

private def fast44Blocks26 : Fin 12 → Ball := ![⟨73225815795328582989526255615,8621725365988838175772147471,269⟩,⟨-999835142795,-720805790210,1006⟩,⟨0,0,406978⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell26Block0 : fourCells 2 9099 26 0 = fast44Blocks26 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell26Block1 : fourCells 2 9099 26 1 = fast44Blocks26 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell26Block2 : fourCells 2 9099 26 2 = fast44Blocks26 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell26Block3 : fourCells 2 9099 26 3 = fast44Blocks26 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell26Block4 : fourCells 2 9099 26 4 = fast44Blocks26 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell26Block5 : fourCells 2 9099 26 5 = fast44Blocks26 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell26Block6 : fourCells 2 9099 26 6 = fast44Blocks26 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell26Block7 : fourCells 2 9099 26 7 = fast44Blocks26 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell26Block8 : fourCells 2 9099 26 8 = fast44Blocks26 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell26Block9 : fourCells 2 9099 26 9 = fast44Blocks26 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell26Block10 : fourCells 2 9099 26 10 = fast44Blocks26 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell26Block11 : fourCells 2 9099 26 11 = fast44Blocks26 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell26 : weightedShellBall 2 9099 26 = fast44Shells 26 := by
  apply shell_from_blocks 2 9099 26 fast44Blocks26 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast44Shell26Block0
  · exact fast44Shell26Block1
  · exact fast44Shell26Block2
  · exact fast44Shell26Block3
  · exact fast44Shell26Block4
  · exact fast44Shell26Block5
  · exact fast44Shell26Block6
  · exact fast44Shell26Block7
  · exact fast44Shell26Block8
  · exact fast44Shell26Block9
  · exact fast44Shell26Block10
  · exact fast44Shell26Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell27 : weightedShellBall 2 9099 27 = fast44Shells 27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell28 : weightedShellBall 2 9099 28 = fast44Shells 28 := by decide +kernel

private def fast44Blocks29 : Fin 12 → Ball := ![⟨5274240872416215378421555,553543974968150847072495,402⟩,⟨-650923,-461202,1618⟩,⟨0,0,566821⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell29Block0 : fourCells 2 9099 29 0 = fast44Blocks29 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell29Block1 : fourCells 2 9099 29 1 = fast44Blocks29 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell29Block2 : fourCells 2 9099 29 2 = fast44Blocks29 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell29Block3 : fourCells 2 9099 29 3 = fast44Blocks29 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell29Block4 : fourCells 2 9099 29 4 = fast44Blocks29 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell29Block5 : fourCells 2 9099 29 5 = fast44Blocks29 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell29Block6 : fourCells 2 9099 29 6 = fast44Blocks29 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell29Block7 : fourCells 2 9099 29 7 = fast44Blocks29 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell29Block8 : fourCells 2 9099 29 8 = fast44Blocks29 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell29Block9 : fourCells 2 9099 29 9 = fast44Blocks29 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell29Block10 : fourCells 2 9099 29 10 = fast44Blocks29 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell29Block11 : fourCells 2 9099 29 11 = fast44Blocks29 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell29 : weightedShellBall 2 9099 29 = fast44Shells 29 := by
  apply shell_from_blocks 2 9099 29 fast44Blocks29 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast44Shell29Block0
  · exact fast44Shell29Block1
  · exact fast44Shell29Block2
  · exact fast44Shell29Block3
  · exact fast44Shell29Block4
  · exact fast44Shell29Block5
  · exact fast44Shell29Block6
  · exact fast44Shell29Block7
  · exact fast44Shell29Block8
  · exact fast44Shell29Block9
  · exact fast44Shell29Block10
  · exact fast44Shell29Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell30 : weightedShellBall 2 9099 30 = fast44Shells 30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell31 : weightedShellBall 2 9099 31 = fast44Shells 31 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast44Blocks32 : Fin 12 → Ball := ![⟨384236014273088666061,36374954802124506159,627⟩,⟨0,0,2655⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell32Block0 : fourCells 2 9099 32 0 = fast44Blocks32 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell32Block1 : fourCells 2 9099 32 1 = fast44Blocks32 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell32Block2 : fourCells 2 9099 32 2 = fast44Blocks32 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell32Block3 : fourCells 2 9099 32 3 = fast44Blocks32 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell32Block4 : fourCells 2 9099 32 4 = fast44Blocks32 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell32Block5 : fourCells 2 9099 32 5 = fast44Blocks32 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell32Block6 : fourCells 2 9099 32 6 = fast44Blocks32 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell32Block7 : fourCells 2 9099 32 7 = fast44Blocks32 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell32Block8 : fourCells 2 9099 32 8 = fast44Blocks32 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell32Block9 : fourCells 2 9099 32 9 = fast44Blocks32 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell32Block10 : fourCells 2 9099 32 10 = fast44Blocks32 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell32Block11 : fourCells 2 9099 32 11 = fast44Blocks32 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell32 : weightedShellBall 2 9099 32 = fast44Shells 32 := by
  apply shell_from_blocks 2 9099 32 fast44Blocks32 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast44Shell32Block0
  · exact fast44Shell32Block1
  · exact fast44Shell32Block2
  · exact fast44Shell32Block3
  · exact fast44Shell32Block4
  · exact fast44Shell32Block5
  · exact fast44Shell32Block6
  · exact fast44Shell32Block7
  · exact fast44Shell32Block8
  · exact fast44Shell32Block9
  · exact fast44Shell32Block10
  · exact fast44Shell32Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell33 : weightedShellBall 2 9099 33 = fast44Shells 33 := by decide +kernel

private def fast44Blocks34 : Fin 12 → Ball := ![⟨673787460855526201,59874647768027131,863⟩,⟨0,0,3726⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell34Block0 : fourCells 2 9099 34 0 = fast44Blocks34 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell34Block1 : fourCells 2 9099 34 1 = fast44Blocks34 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell34Block2 : fourCells 2 9099 34 2 = fast44Blocks34 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell34Block3 : fourCells 2 9099 34 3 = fast44Blocks34 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell34Block4 : fourCells 2 9099 34 4 = fast44Blocks34 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell34Block5 : fourCells 2 9099 34 5 = fast44Blocks34 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell34Block6 : fourCells 2 9099 34 6 = fast44Blocks34 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell34Block7 : fourCells 2 9099 34 7 = fast44Blocks34 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell34Block8 : fourCells 2 9099 34 8 = fast44Blocks34 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell34Block9 : fourCells 2 9099 34 9 = fast44Blocks34 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell34Block10 : fourCells 2 9099 34 10 = fast44Blocks34 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell34Block11 : fourCells 2 9099 34 11 = fast44Blocks34 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell34 : weightedShellBall 2 9099 34 = fast44Shells 34 := by
  apply shell_from_blocks 2 9099 34 fast44Blocks34 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast44Shell34Block0
  · exact fast44Shell34Block1
  · exact fast44Shell34Block2
  · exact fast44Shell34Block3
  · exact fast44Shell34Block4
  · exact fast44Shell34Block5
  · exact fast44Shell34Block6
  · exact fast44Shell34Block7
  · exact fast44Shell34Block8
  · exact fast44Shell34Block9
  · exact fast44Shell34Block10
  · exact fast44Shell34Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell35 : weightedShellBall 2 9099 35 = fast44Shells 35 := by decide +kernel

private def fast44Blocks36 : Fin 12 → Ball := ![⟨1185880355881691,99291377724306,1200⟩,⟨0,0,3272⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell36Block0 : fourCells 2 9099 36 0 = fast44Blocks36 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell36Block1 : fourCells 2 9099 36 1 = fast44Blocks36 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell36Block2 : fourCells 2 9099 36 2 = fast44Blocks36 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell36Block3 : fourCells 2 9099 36 3 = fast44Blocks36 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell36Block4 : fourCells 2 9099 36 4 = fast44Blocks36 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell36Block5 : fourCells 2 9099 36 5 = fast44Blocks36 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell36Block6 : fourCells 2 9099 36 6 = fast44Blocks36 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell36Block7 : fourCells 2 9099 36 7 = fast44Blocks36 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell36Block8 : fourCells 2 9099 36 8 = fast44Blocks36 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell36Block9 : fourCells 2 9099 36 9 = fast44Blocks36 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell36Block10 : fourCells 2 9099 36 10 = fast44Blocks36 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell36Block11 : fourCells 2 9099 36 11 = fast44Blocks36 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell36 : weightedShellBall 2 9099 36 = fast44Shells 36 := by
  apply shell_from_blocks 2 9099 36 fast44Blocks36 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast44Shell36Block0
  · exact fast44Shell36Block1
  · exact fast44Shell36Block2
  · exact fast44Shell36Block3
  · exact fast44Shell36Block4
  · exact fast44Shell36Block5
  · exact fast44Shell36Block6
  · exact fast44Shell36Block7
  · exact fast44Shell36Block8
  · exact fast44Shell36Block9
  · exact fast44Shell36Block10
  · exact fast44Shell36Block11

private def fast44Blocks37 : Fin 12 → Ball := ![⟨49812926105556,4053615423845,1418⟩,⟨0,0,1957⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell37Block0 : fourCells 2 9099 37 0 = fast44Blocks37 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell37Block1 : fourCells 2 9099 37 1 = fast44Blocks37 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell37Block2 : fourCells 2 9099 37 2 = fast44Blocks37 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell37Block3 : fourCells 2 9099 37 3 = fast44Blocks37 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell37Block4 : fourCells 2 9099 37 4 = fast44Blocks37 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell37Block5 : fourCells 2 9099 37 5 = fast44Blocks37 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell37Block6 : fourCells 2 9099 37 6 = fast44Blocks37 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell37Block7 : fourCells 2 9099 37 7 = fast44Blocks37 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell37Block8 : fourCells 2 9099 37 8 = fast44Blocks37 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell37Block9 : fourCells 2 9099 37 9 = fast44Blocks37 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell37Block10 : fourCells 2 9099 37 10 = fast44Blocks37 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell37Block11 : fourCells 2 9099 37 11 = fast44Blocks37 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell37 : weightedShellBall 2 9099 37 = fast44Shells 37 := by
  apply shell_from_blocks 2 9099 37 fast44Blocks37 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast44Shell37Block0
  · exact fast44Shell37Block1
  · exact fast44Shell37Block2
  · exact fast44Shell37Block3
  · exact fast44Shell37Block4
  · exact fast44Shell37Block5
  · exact fast44Shell37Block6
  · exact fast44Shell37Block7
  · exact fast44Shell37Block8
  · exact fast44Shell37Block9
  · exact fast44Shell37Block10
  · exact fast44Shell37Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell38 : weightedShellBall 2 9099 38 = fast44Shells 38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell39 : weightedShellBall 2 9099 39 = fast44Shells 39 := by decide +kernel

private def fast44Blocks40 : Fin 12 → Ball := ![⟨3708428274,278331013,2379⟩,⟨0,0,1577⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell40Block0 : fourCells 2 9099 40 0 = fast44Blocks40 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell40Block1 : fourCells 2 9099 40 1 = fast44Blocks40 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell40Block2 : fourCells 2 9099 40 2 = fast44Blocks40 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell40Block3 : fourCells 2 9099 40 3 = fast44Blocks40 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell40Block4 : fourCells 2 9099 40 4 = fast44Blocks40 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell40Block5 : fourCells 2 9099 40 5 = fast44Blocks40 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell40Block6 : fourCells 2 9099 40 6 = fast44Blocks40 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell40Block7 : fourCells 2 9099 40 7 = fast44Blocks40 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell40Block8 : fourCells 2 9099 40 8 = fast44Blocks40 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell40Block9 : fourCells 2 9099 40 9 = fast44Blocks40 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell40Block10 : fourCells 2 9099 40 10 = fast44Blocks40 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell40Block11 : fourCells 2 9099 40 11 = fast44Blocks40 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell40 : weightedShellBall 2 9099 40 = fast44Shells 40 := by
  apply shell_from_blocks 2 9099 40 fast44Blocks40 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast44Shell40Block0
  · exact fast44Shell40Block1
  · exact fast44Shell40Block2
  · exact fast44Shell40Block3
  · exact fast44Shell40Block4
  · exact fast44Shell40Block5
  · exact fast44Shell40Block6
  · exact fast44Shell40Block7
  · exact fast44Shell40Block8
  · exact fast44Shell40Block9
  · exact fast44Shell40Block10
  · exact fast44Shell40Block11

private def fast44Blocks41 : Fin 12 → Ball := ![⟨156218668,11428713,2835⟩,⟨0,0,3071⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell41Block0 : fourCells 2 9099 41 0 = fast44Blocks41 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell41Block1 : fourCells 2 9099 41 1 = fast44Blocks41 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell41Block2 : fourCells 2 9099 41 2 = fast44Blocks41 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell41Block3 : fourCells 2 9099 41 3 = fast44Blocks41 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell41Block4 : fourCells 2 9099 41 4 = fast44Blocks41 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell41Block5 : fourCells 2 9099 41 5 = fast44Blocks41 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell41Block6 : fourCells 2 9099 41 6 = fast44Blocks41 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell41Block7 : fourCells 2 9099 41 7 = fast44Blocks41 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell41Block8 : fourCells 2 9099 41 8 = fast44Blocks41 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell41Block9 : fourCells 2 9099 41 9 = fast44Blocks41 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell41Block10 : fourCells 2 9099 41 10 = fast44Blocks41 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell41Block11 : fourCells 2 9099 41 11 = fast44Blocks41 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell41 : weightedShellBall 2 9099 41 = fast44Shells 41 := by
  apply shell_from_blocks 2 9099 41 fast44Blocks41 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast44Shell41Block0
  · exact fast44Shell41Block1
  · exact fast44Shell41Block2
  · exact fast44Shell41Block3
  · exact fast44Shell41Block4
  · exact fast44Shell41Block5
  · exact fast44Shell41Block6
  · exact fast44Shell41Block7
  · exact fast44Shell41Block8
  · exact fast44Shell41Block9
  · exact fast44Shell41Block10
  · exact fast44Shell41Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell42 : weightedShellBall 2 9099 42 = fast44Shells 42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell43 : weightedShellBall 2 9099 43 = fast44Shells 43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell44 : weightedShellBall 2 9099 44 = fast44Shells 44 := by decide +kernel

private def fast44Blocks45 : Fin 12 → Ball := ![⟨422,22,5800⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell45Block0 : fourCells 2 9099 45 0 = fast44Blocks45 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell45Block1 : fourCells 2 9099 45 1 = fast44Blocks45 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell45Block2 : fourCells 2 9099 45 2 = fast44Blocks45 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell45Block3 : fourCells 2 9099 45 3 = fast44Blocks45 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell45Block4 : fourCells 2 9099 45 4 = fast44Blocks45 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell45Block5 : fourCells 2 9099 45 5 = fast44Blocks45 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell45Block6 : fourCells 2 9099 45 6 = fast44Blocks45 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell45Block7 : fourCells 2 9099 45 7 = fast44Blocks45 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell45Block8 : fourCells 2 9099 45 8 = fast44Blocks45 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell45Block9 : fourCells 2 9099 45 9 = fast44Blocks45 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell45Block10 : fourCells 2 9099 45 10 = fast44Blocks45 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell45Block11 : fourCells 2 9099 45 11 = fast44Blocks45 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell45 : weightedShellBall 2 9099 45 = fast44Shells 45 := by
  apply shell_from_blocks 2 9099 45 fast44Blocks45 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast44Shell45Block0
  · exact fast44Shell45Block1
  · exact fast44Shell45Block2
  · exact fast44Shell45Block3
  · exact fast44Shell45Block4
  · exact fast44Shell45Block5
  · exact fast44Shell45Block6
  · exact fast44Shell45Block7
  · exact fast44Shell45Block8
  · exact fast44Shell45Block9
  · exact fast44Shell45Block10
  · exact fast44Shell45Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell46 : weightedShellBall 2 9099 46 = fast44Shells 46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell47 : weightedShellBall 2 9099 47 = fast44Shells 47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell48 : weightedShellBall 2 9099 48 = fast44Shells 48 := by decide +kernel

private def fast44Blocks49 : Fin 12 → Ball := ![⟨0,0,8560⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell49Block0 : fourCells 2 9099 49 0 = fast44Blocks49 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell49Block1 : fourCells 2 9099 49 1 = fast44Blocks49 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell49Block2 : fourCells 2 9099 49 2 = fast44Blocks49 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell49Block3 : fourCells 2 9099 49 3 = fast44Blocks49 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell49Block4 : fourCells 2 9099 49 4 = fast44Blocks49 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell49Block5 : fourCells 2 9099 49 5 = fast44Blocks49 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell49Block6 : fourCells 2 9099 49 6 = fast44Blocks49 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell49Block7 : fourCells 2 9099 49 7 = fast44Blocks49 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell49Block8 : fourCells 2 9099 49 8 = fast44Blocks49 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell49Block9 : fourCells 2 9099 49 9 = fast44Blocks49 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell49Block10 : fourCells 2 9099 49 10 = fast44Blocks49 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell49Block11 : fourCells 2 9099 49 11 = fast44Blocks49 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell49 : weightedShellBall 2 9099 49 = fast44Shells 49 := by
  apply shell_from_blocks 2 9099 49 fast44Blocks49 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast44Shell49Block0
  · exact fast44Shell49Block1
  · exact fast44Shell49Block2
  · exact fast44Shell49Block3
  · exact fast44Shell49Block4
  · exact fast44Shell49Block5
  · exact fast44Shell49Block6
  · exact fast44Shell49Block7
  · exact fast44Shell49Block8
  · exact fast44Shell49Block9
  · exact fast44Shell49Block10
  · exact fast44Shell49Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast44Blocks50 : Fin 12 → Ball := ![⟨0,0,8869⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell50Block0 : fourCells 2 9099 50 0 = fast44Blocks50 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell50Block1 : fourCells 2 9099 50 1 = fast44Blocks50 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell50Block2 : fourCells 2 9099 50 2 = fast44Blocks50 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell50Block3 : fourCells 2 9099 50 3 = fast44Blocks50 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell50Block4 : fourCells 2 9099 50 4 = fast44Blocks50 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell50Block5 : fourCells 2 9099 50 5 = fast44Blocks50 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell50Block6 : fourCells 2 9099 50 6 = fast44Blocks50 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell50Block7 : fourCells 2 9099 50 7 = fast44Blocks50 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell50Block8 : fourCells 2 9099 50 8 = fast44Blocks50 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell50Block9 : fourCells 2 9099 50 9 = fast44Blocks50 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell50Block10 : fourCells 2 9099 50 10 = fast44Blocks50 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell50Block11 : fourCells 2 9099 50 11 = fast44Blocks50 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell50 : weightedShellBall 2 9099 50 = fast44Shells 50 := by
  apply shell_from_blocks 2 9099 50 fast44Blocks50 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast44Shell50Block0
  · exact fast44Shell50Block1
  · exact fast44Shell50Block2
  · exact fast44Shell50Block3
  · exact fast44Shell50Block4
  · exact fast44Shell50Block5
  · exact fast44Shell50Block6
  · exact fast44Shell50Block7
  · exact fast44Shell50Block8
  · exact fast44Shell50Block9
  · exact fast44Shell50Block10
  · exact fast44Shell50Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell51 : weightedShellBall 2 9099 51 = fast44Shells 51 := by decide +kernel

private def fast44Blocks52 : Fin 12 → Ball := ![⟨0,0,6378⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell52Block0 : fourCells 2 9099 52 0 = fast44Blocks52 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell52Block1 : fourCells 2 9099 52 1 = fast44Blocks52 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell52Block2 : fourCells 2 9099 52 2 = fast44Blocks52 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell52Block3 : fourCells 2 9099 52 3 = fast44Blocks52 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell52Block4 : fourCells 2 9099 52 4 = fast44Blocks52 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell52Block5 : fourCells 2 9099 52 5 = fast44Blocks52 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell52Block6 : fourCells 2 9099 52 6 = fast44Blocks52 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell52Block7 : fourCells 2 9099 52 7 = fast44Blocks52 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell52Block8 : fourCells 2 9099 52 8 = fast44Blocks52 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell52Block9 : fourCells 2 9099 52 9 = fast44Blocks52 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell52Block10 : fourCells 2 9099 52 10 = fast44Blocks52 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell52Block11 : fourCells 2 9099 52 11 = fast44Blocks52 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell52 : weightedShellBall 2 9099 52 = fast44Shells 52 := by
  apply shell_from_blocks 2 9099 52 fast44Blocks52 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast44Shell52Block0
  · exact fast44Shell52Block1
  · exact fast44Shell52Block2
  · exact fast44Shell52Block3
  · exact fast44Shell52Block4
  · exact fast44Shell52Block5
  · exact fast44Shell52Block6
  · exact fast44Shell52Block7
  · exact fast44Shell52Block8
  · exact fast44Shell52Block9
  · exact fast44Shell52Block10
  · exact fast44Shell52Block11

private def fast44Blocks53 : Fin 12 → Ball := ![⟨0,0,7665⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell53Block0 : fourCells 2 9099 53 0 = fast44Blocks53 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell53Block1 : fourCells 2 9099 53 1 = fast44Blocks53 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell53Block2 : fourCells 2 9099 53 2 = fast44Blocks53 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell53Block3 : fourCells 2 9099 53 3 = fast44Blocks53 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell53Block4 : fourCells 2 9099 53 4 = fast44Blocks53 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell53Block5 : fourCells 2 9099 53 5 = fast44Blocks53 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell53Block6 : fourCells 2 9099 53 6 = fast44Blocks53 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell53Block7 : fourCells 2 9099 53 7 = fast44Blocks53 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell53Block8 : fourCells 2 9099 53 8 = fast44Blocks53 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell53Block9 : fourCells 2 9099 53 9 = fast44Blocks53 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell53Block10 : fourCells 2 9099 53 10 = fast44Blocks53 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell53Block11 : fourCells 2 9099 53 11 = fast44Blocks53 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell53 : weightedShellBall 2 9099 53 = fast44Shells 53 := by
  apply shell_from_blocks 2 9099 53 fast44Blocks53 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast44Shell53Block0
  · exact fast44Shell53Block1
  · exact fast44Shell53Block2
  · exact fast44Shell53Block3
  · exact fast44Shell53Block4
  · exact fast44Shell53Block5
  · exact fast44Shell53Block6
  · exact fast44Shell53Block7
  · exact fast44Shell53Block8
  · exact fast44Shell53Block9
  · exact fast44Shell53Block10
  · exact fast44Shell53Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell54 : weightedShellBall 2 9099 54 = fast44Shells 54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell55 : weightedShellBall 2 9099 55 = fast44Shells 55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell56 : weightedShellBall 2 9099 56 = fast44Shells 56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell57 : weightedShellBall 2 9099 57 = fast44Shells 57 := by decide +kernel

private def fast44Blocks58 : Fin 12 → Ball := ![⟨0,0,9223⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell58Block0 : fourCells 2 9099 58 0 = fast44Blocks58 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell58Block1 : fourCells 2 9099 58 1 = fast44Blocks58 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell58Block2 : fourCells 2 9099 58 2 = fast44Blocks58 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell58Block3 : fourCells 2 9099 58 3 = fast44Blocks58 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell58Block4 : fourCells 2 9099 58 4 = fast44Blocks58 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell58Block5 : fourCells 2 9099 58 5 = fast44Blocks58 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell58Block6 : fourCells 2 9099 58 6 = fast44Blocks58 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell58Block7 : fourCells 2 9099 58 7 = fast44Blocks58 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell58Block8 : fourCells 2 9099 58 8 = fast44Blocks58 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell58Block9 : fourCells 2 9099 58 9 = fast44Blocks58 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell58Block10 : fourCells 2 9099 58 10 = fast44Blocks58 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell58Block11 : fourCells 2 9099 58 11 = fast44Blocks58 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell58 : weightedShellBall 2 9099 58 = fast44Shells 58 := by
  apply shell_from_blocks 2 9099 58 fast44Blocks58 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast44Shell58Block0
  · exact fast44Shell58Block1
  · exact fast44Shell58Block2
  · exact fast44Shell58Block3
  · exact fast44Shell58Block4
  · exact fast44Shell58Block5
  · exact fast44Shell58Block6
  · exact fast44Shell58Block7
  · exact fast44Shell58Block8
  · exact fast44Shell58Block9
  · exact fast44Shell58Block10
  · exact fast44Shell58Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell59 : weightedShellBall 2 9099 59 = fast44Shells 59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shell60 : weightedShellBall 2 9099 60 = fast44Shells 60 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast44Shells_correct : ∀ n : Fin 61, weightedShellBall 2 9099 n.val = fast44Shells n := by
  intro n
  fin_cases n
  · exact fast44Shell0
  · exact fast44Shell1
  · exact fast44Shell2
  · exact fast44Shell3
  · exact fast44Shell4
  · exact fast44Shell5
  · exact fast44Shell6
  · exact fast44Shell7
  · exact fast44Shell8
  · exact fast44Shell9
  · exact fast44Shell10
  · exact fast44Shell11
  · exact fast44Shell12
  · exact fast44Shell13
  · exact fast44Shell14
  · exact fast44Shell15
  · exact fast44Shell16
  · exact fast44Shell17
  · exact fast44Shell18
  · exact fast44Shell19
  · exact fast44Shell20
  · exact fast44Shell21
  · exact fast44Shell22
  · exact fast44Shell23
  · exact fast44Shell24
  · exact fast44Shell25
  · exact fast44Shell26
  · exact fast44Shell27
  · exact fast44Shell28
  · exact fast44Shell29
  · exact fast44Shell30
  · exact fast44Shell31
  · exact fast44Shell32
  · exact fast44Shell33
  · exact fast44Shell34
  · exact fast44Shell35
  · exact fast44Shell36
  · exact fast44Shell37
  · exact fast44Shell38
  · exact fast44Shell39
  · exact fast44Shell40
  · exact fast44Shell41
  · exact fast44Shell42
  · exact fast44Shell43
  · exact fast44Shell44
  · exact fast44Shell45
  · exact fast44Shell46
  · exact fast44Shell47
  · exact fast44Shell48
  · exact fast44Shell49
  · exact fast44Shell50
  · exact fast44Shell51
  · exact fast44Shell52
  · exact fast44Shell53
  · exact fast44Shell54
  · exact fast44Shell55
  · exact fast44Shell56
  · exact fast44Shell57
  · exact fast44Shell58
  · exact fast44Shell59
  · exact fast44Shell60

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private def endpointCert44 : endpointGuard 2 2 false := by
  have h := endpointSum_eq_table 2 9099 fast44Shells fast44Shells_correct
  unfold endpointGuard
  rw [show endpointMilli 2 2 false = 9099 by decide, h]
  decide +kernel

end A263979EndpointRuntime
namespace A263979EndpointRuntime

def fast45Shells : Fin 61 → Ball := ![⟨0,0,0⟩,⟨-12854398153658208799224733962336715664413949551304190643311436320,33408765519335927102601479504993038517979787823283567095026051344,70993492121084⟩,⟨5666399483463103614278645399025546040015434674743068728115259392,-99973187723674892994324174919444887539462738946518280184240474624,50325746285312⟩,⟨0,0,0⟩,⟨5787842513295128714338468326927894784729039322176278270404968448,6857055031648347387904002518799604005922057733715439729697783808,35653384306688⟩,⟨1399739887264845782847993010800710779694961249160232867424894144,1149420181965650810352215354997484425326813800412968339327460048,235274780433560⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-913983722247321886872216403846659837383791743029234344394752,-401046673047522709390055778457985719515757572879992195383296,25245395189760⟩,⟨71914143386430152294670486611696561211681788050858861982496,27381605438195919897889630039566377206749505608259312784928,70405397213616⟩,⟨-7954680266631537752721576158911041773848613452970885683712,-2675922874518282563257687826303741911887456428326280837632,165894687934976⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨2268678722004388506922932875569587581291183169498916576,565918774784524913350729610151459873918293937229658352,1025022710923512⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨358844891434314718064700879429808542732059374780416,71148765010929950908342775894393650833385953689600,17920885260288⟩,⟨-41047224863908230335936992122068905287459370356728,-7617668281342953598695835437331549711731871486456,71464883399672⟩,⟨-1201978798118769971150017174714990224605755544064,-209650345981606134181110150858172422158376908544,49639752536832⟩,⟨0,0,0⟩,⟨5693181916011945076043939143472082120699412480,886384357653876067601300841698578103814029312,117480403468288⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨2177476318038525684218655480736639786260,267262930390853148034101326128731894708,773862603975672⟩,⟨-129557186678029077176695507488763039744,-15255949250812740028649309255332136960,722370290894336⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-3659043577435543315812860212644200,-384067448997533937456761499596888,394787045954760⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-1650277925903257395606046375936,-156246115516635406440442363904,14096082665472⟩,⟨0,0,0⟩,⟨8157887798069146917441242112,725012537160071006532553728,55561453921792⟩,⟨0,0,0⟩,⟨10325597987677104313860096,864636596755004759556096,38938282426368⟩,⟨-408483882800348742146504,-33244756325430112456672,27676251693000⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-91404588748380307456,-6861000479449546752,97506805415936⟩,⟨-1427877707423048224,-104472884706624896,53982378347632⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨21086584022448,1099300588848,289815609787200⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,473925673762240⟩,⟨0,0,700270544785920⟩,⟨0,0,0⟩,⟨0,0,722209285668864⟩,⟨0,0,1332563234996280⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,409506531336704⟩,⟨0,0,0⟩,⟨0,0,0⟩]

end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell0 : weightedShellBall 2 9100 0 = fast45Shells 0 := by decide +kernel

private def fast45Blocks1 : Fin 12 → Ball := ![⟨-19565749855998921021245713899253414154297134722802692087467675475,24207770041425223744940576539688467647499394185908059515987550606,2573⟩,⟨19219188861566321732404354984007302099457223253763668372275612369,-51141884551124907504966031274375790897267947299134378999163104879,4694⟩,⟨-6035893038350663386973960662713881658525281433869562769520771530,54723891803968629020210571038028798587399670500572603512692150125,8871⟩,⟨446009505482557973176369023187118406680159778592386135883156032,-23003493419255814233127680870052050640985331156546636165940376754,6536⟩,⟨2754281393949809408868130903273223832234768905757077582130412555,3638502727476597158539980391842674885999088119010004836971066101,73928⟩,⟨-32060165204134131947379790062423484268359149534015154586734372,-72925412943913111643134514219292403818929561582277080271997036,419895⟩,⟨623774076836819958035751320536388240991898710804276273768200,330207422322150475054663672006833204793126274587210525727680,9039601⟩,⟨-13936709775187164411010814436479843118112786652214545811,-17134261302315788180516561063690980164833368423276468105,52138331⟩,⟨350181141173396948290055761760849411651122941119744,105853536850187344790100699295300608176438357885044,2275027964⟩,⟨-28786280118254379222726045083948249478400,-28105164783923509031996691012834543736418,12634189814⟩,⟨2289471449076302505461707277608,503964925902235133762417816472,2840997832016⟩,⟨0,0,14892404286048⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell1Block0 : fourCells 2 9100 1 0 = fast45Blocks1 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell1Block1 : fourCells 2 9100 1 1 = fast45Blocks1 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell1Block2 : fourCells 2 9100 1 2 = fast45Blocks1 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell1Block3 : fourCells 2 9100 1 3 = fast45Blocks1 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell1Block4 : fourCells 2 9100 1 4 = fast45Blocks1 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell1Block5 : fourCells 2 9100 1 5 = fast45Blocks1 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell1Block6 : fourCells 2 9100 1 6 = fast45Blocks1 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell1Block7 : fourCells 2 9100 1 7 = fast45Blocks1 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell1Block8 : fourCells 2 9100 1 8 = fast45Blocks1 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell1Block9 : fourCells 2 9100 1 9 = fast45Blocks1 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell1Block10 : fourCells 2 9100 1 10 = fast45Blocks1 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell1Block11 : fourCells 2 9100 1 11 = fast45Blocks1 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell1 : weightedShellBall 2 9100 1 = fast45Shells 1 := by
  apply shell_from_blocks 2 9100 1 fast45Blocks1 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast45Shell1Block0
  · exact fast45Shell1Block1
  · exact fast45Shell1Block2
  · exact fast45Shell1Block3
  · exact fast45Shell1Block4
  · exact fast45Shell1Block5
  · exact fast45Shell1Block6
  · exact fast45Shell1Block7
  · exact fast45Shell1Block8
  · exact fast45Shell1Block9
  · exact fast45Shell1Block10
  · exact fast45Shell1Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast45Blocks2 : Fin 12 → Ball := ![⟨-51883979436883062317686335658931234524295972630364332543894421,606069148532290623302515480501753397490159233099611713379681252,125⟩,⟨-1288216363078794728069069251859538386356673011685095873712525,-254199599610325776202695307554616551392176459175752763495102787,133⟩,⟨31404657389506084874196568363433978652978820911377249881282560,39444054600582949174837332664439817878677839748727594988049924,929⟩,⟨-373813354751759169021467660261523253484476354040431372234451,-796817496315686943791408698308762203413092730904450702933113,4772⟩,⟨6978941489090854985332284197814691757086783170722110478842,3478704858831416732910740936304224374616027427176599333235,99224⟩,⟨-158563204439280562183445763980590650257788996869602515,-185486964563221530650945750299072287461168074191347840,578189⟩,⟨3896431599901061036571011754363071540909532938219,1074574701633927371826420236361853460271286535194,24929816⟩,⟨-325544113868854483081472475280531486867,-302651548695115662367536563726080625861,140130349⟩,⟨25423910291262050143447030926,4947902480184999290186099350,31152536342⟩,⟨0,0,165266666548⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell2Block0 : fourCells 2 9100 2 0 = fast45Blocks2 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell2Block1 : fourCells 2 9100 2 1 = fast45Blocks2 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell2Block2 : fourCells 2 9100 2 2 = fast45Blocks2 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell2Block3 : fourCells 2 9100 2 3 = fast45Blocks2 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell2Block4 : fourCells 2 9100 2 4 = fast45Blocks2 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell2Block5 : fourCells 2 9100 2 5 = fast45Blocks2 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell2Block6 : fourCells 2 9100 2 6 = fast45Blocks2 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell2Block7 : fourCells 2 9100 2 7 = fast45Blocks2 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell2Block8 : fourCells 2 9100 2 8 = fast45Blocks2 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell2Block9 : fourCells 2 9100 2 9 = fast45Blocks2 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell2Block10 : fourCells 2 9100 2 10 = fast45Blocks2 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell2Block11 : fourCells 2 9100 2 11 = fast45Blocks2 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell2 : weightedShellBall 2 9100 2 = fast45Shells 2 := by
  apply shell_from_blocks 2 9100 2 fast45Blocks2 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast45Shell2Block0
  · exact fast45Shell2Block1
  · exact fast45Shell2Block2
  · exact fast45Shell2Block3
  · exact fast45Shell2Block4
  · exact fast45Shell2Block5
  · exact fast45Shell2Block6
  · exact fast45Shell2Block7
  · exact fast45Shell2Block8
  · exact fast45Shell2Block9
  · exact fast45Shell2Block10
  · exact fast45Shell2Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell3 : weightedShellBall 2 9100 3 = fast45Shells 3 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast45Blocks4 : Fin 12 → Ball := ![⟨357527972209914437386733025200770353593800989887144170674854,427184942728857408866009430378681418489264740824341271974950,75⟩,⟨-4344122131506839629239190880821105436009477283405572783893,-8700053189071945555913052806470785609507361068158993226663,119⟩,⟨78023872388771177112384091250629188222169266925568300392,36537737620787229037371608398888596792846371332802991960,1210⟩,⟨-1801478812814919690518104326743792959354296815059723,-2005911488960992442369394267001558650429581646927807,6527⟩,⟨43327323827179302220680923751327727643931104386,10816296862101835912161670321953766209046125149,273257⟩,⟨-3677475596373006367017865224932501561,-3254911800070988120654503249629409335,1553543⟩,⟨282149891996562636884543192,47782385844137949905411308,341374322⟩,⟨0,0,1832900829⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell4Block0 : fourCells 2 9100 4 0 = fast45Blocks4 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell4Block1 : fourCells 2 9100 4 1 = fast45Blocks4 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell4Block2 : fourCells 2 9100 4 2 = fast45Blocks4 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell4Block3 : fourCells 2 9100 4 3 = fast45Blocks4 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell4Block4 : fourCells 2 9100 4 4 = fast45Blocks4 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell4Block5 : fourCells 2 9100 4 5 = fast45Blocks4 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell4Block6 : fourCells 2 9100 4 6 = fast45Blocks4 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell4Block7 : fourCells 2 9100 4 7 = fast45Blocks4 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell4Block8 : fourCells 2 9100 4 8 = fast45Blocks4 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell4Block9 : fourCells 2 9100 4 9 = fast45Blocks4 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell4Block10 : fourCells 2 9100 4 10 = fast45Blocks4 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell4Block11 : fourCells 2 9100 4 11 = fast45Blocks4 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell4 : weightedShellBall 2 9100 4 = fast45Shells 4 := by
  apply shell_from_blocks 2 9100 4 fast45Blocks4 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast45Shell4Block0
  · exact fast45Shell4Block1
  · exact fast45Shell4Block2
  · exact fast45Shell4Block3
  · exact fast45Shell4Block4
  · exact fast45Shell4Block5
  · exact fast45Shell4Block6
  · exact fast45Shell4Block7
  · exact fast45Shell4Block8
  · exact fast45Shell4Block9
  · exact fast45Shell4Block10
  · exact fast45Shell4Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast45Blocks5 : Fin 12 → Ball := ![⟨14924528383974564135063274034483702623873030186189670064072,12282071096046068197926092586116014133987861569936838532764,77⟩,⟨-37598094426931919078665947751292073521132456004397361662,-57361195386950790336342788462839155225177138679306493103,121⟩,⟨118626433768675447531029699721212161816126855541919757,43162143673992002968133058461154770102948428652680043,1477⟩,⟨-121133602634463086582077014122655017905580948404,-120382567540227792546900207289470014216136602564,8043⟩,⟨120034037264654873462951236584031166126339,24752318793586855924030870622699430189921,501210⟩,⟨-19363039737588191536333260420,-16243159229202004697827565576,2816712⟩,⟨2727106350411574,407375030311517,1423139637⟩,⟨0,0,1075817038⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell5Block0 : fourCells 2 9100 5 0 = fast45Blocks5 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell5Block1 : fourCells 2 9100 5 1 = fast45Blocks5 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell5Block2 : fourCells 2 9100 5 2 = fast45Blocks5 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell5Block3 : fourCells 2 9100 5 3 = fast45Blocks5 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell5Block4 : fourCells 2 9100 5 4 = fast45Blocks5 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell5Block5 : fourCells 2 9100 5 5 = fast45Blocks5 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell5Block6 : fourCells 2 9100 5 6 = fast45Blocks5 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell5Block7 : fourCells 2 9100 5 7 = fast45Blocks5 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell5Block8 : fourCells 2 9100 5 8 = fast45Blocks5 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell5Block9 : fourCells 2 9100 5 9 = fast45Blocks5 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell5Block10 : fourCells 2 9100 5 10 = fast45Blocks5 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell5Block11 : fourCells 2 9100 5 11 = fast45Blocks5 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell5 : weightedShellBall 2 9100 5 = fast45Shells 5 := by
  apply shell_from_blocks 2 9100 5 fast45Blocks5 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast45Shell5Block0
  · exact fast45Shell5Block1
  · exact fast45Shell5Block2
  · exact fast45Shell5Block3
  · exact fast45Shell5Block4
  · exact fast45Shell5Block5
  · exact fast45Shell5Block6
  · exact fast45Shell5Block7
  · exact fast45Shell5Block8
  · exact fast45Shell5Block9
  · exact fast45Shell5Block10
  · exact fast45Shell5Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell6 : weightedShellBall 2 9100 6 = fast45Shells 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell7 : weightedShellBall 2 9100 7 = fast45Shells 7 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast45Blocks8 : Fin 12 → Ball := ![⟨871663240711324867027140781928632106821523987589744953,382489580754162050465591086906846729434831907747647664,79⟩,⟨-20439672153063211977363668506642490902896804372180,-21669096328506318246494940402644189372983654479094,139⟩,⟨481482766683999386806725029158181996916110980,107763522185197526034710907232864912757670812,3128⟩,⟨-41497930185698812056672545953553692,-34957795589129310529888901550401046,17346⟩,⟨3129321932233837209088166,451543847079717790984885,3739049⟩,⟨0,0,20316144⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell8Block0 : fourCells 2 9100 8 0 = fast45Blocks8 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell8Block1 : fourCells 2 9100 8 1 = fast45Blocks8 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell8Block2 : fourCells 2 9100 8 2 = fast45Blocks8 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell8Block3 : fourCells 2 9100 8 3 = fast45Blocks8 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell8Block4 : fourCells 2 9100 8 4 = fast45Blocks8 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell8Block5 : fourCells 2 9100 8 5 = fast45Blocks8 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell8Block6 : fourCells 2 9100 8 6 = fast45Blocks8 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell8Block7 : fourCells 2 9100 8 7 = fast45Blocks8 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell8Block8 : fourCells 2 9100 8 8 = fast45Blocks8 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell8Block9 : fourCells 2 9100 8 9 = fast45Blocks8 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell8Block10 : fourCells 2 9100 8 10 = fast45Blocks8 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell8Block11 : fourCells 2 9100 8 11 = fast45Blocks8 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell8 : weightedShellBall 2 9100 8 = fast45Shells 8 := by
  apply shell_from_blocks 2 9100 8 fast45Blocks8 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast45Shell8Block0
  · exact fast45Shell8Block1
  · exact fast45Shell8Block2
  · exact fast45Shell8Block3
  · exact fast45Shell8Block4
  · exact fast45Shell8Block5
  · exact fast45Shell8Block6
  · exact fast45Shell8Block7
  · exact fast45Shell8Block8
  · exact fast45Shell8Block9
  · exact fast45Shell8Block10
  · exact fast45Shell8Block11

private def fast45Blocks9 : Fin 12 → Ball := ![⟨33829953920421369464554206166648917390867529339276185,12880996404510242391478116037304456285508833038332140,81⟩,⟨-166895738452889060620791705742236653345659081007,-166059345890179307504419848115602490582266346038,155⟩,⟨795994674615481087292464792106972219509203,158985607970679343653056231726085025755606,4171⟩,⟨-2993251993797168984904500538884,-2446743422779552733998271980951,23182⟩,⟨9663330627920861967,1287449106518008595,7587767⟩,⟨0,0,25504688⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell9Block0 : fourCells 2 9100 9 0 = fast45Blocks9 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell9Block1 : fourCells 2 9100 9 1 = fast45Blocks9 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell9Block2 : fourCells 2 9100 9 2 = fast45Blocks9 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell9Block3 : fourCells 2 9100 9 3 = fast45Blocks9 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell9Block4 : fourCells 2 9100 9 4 = fast45Blocks9 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell9Block5 : fourCells 2 9100 9 5 = fast45Blocks9 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell9Block6 : fourCells 2 9100 9 6 = fast45Blocks9 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell9Block7 : fourCells 2 9100 9 7 = fast45Blocks9 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell9Block8 : fourCells 2 9100 9 8 = fast45Blocks9 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell9Block9 : fourCells 2 9100 9 9 = fast45Blocks9 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell9Block10 : fourCells 2 9100 9 10 = fast45Blocks9 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell9Block11 : fourCells 2 9100 9 11 = fast45Blocks9 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell9 : weightedShellBall 2 9100 9 = fast45Shells 9 := by
  apply shell_from_blocks 2 9100 9 fast45Blocks9 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast45Shell9Block0
  · exact fast45Shell9Block1
  · exact fast45Shell9Block2
  · exact fast45Shell9Block3
  · exact fast45Shell9Block4
  · exact fast45Shell9Block5
  · exact fast45Shell9Block6
  · exact fast45Shell9Block7
  · exact fast45Shell9Block8
  · exact fast45Shell9Block9
  · exact fast45Shell9Block10
  · exact fast45Shell9Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast45Blocks10 : Fin 12 → Ball := ![⟨1321917893550758573286909823175329469186786113450277,444688769429414979179494460860633949127111581518878,84⟩,⟨-1370471624616155300738927672072842811193826265,-1296929569106670604990868223536820601755382037,155⟩,⟨1332491714160591626973975231824859167277,240967562809124653241947766300936525452,5639⟩,⟨-218257586492464699534484828,-174178580470205460811682549,31352⟩,⟨30231598655656,3762814831093,15586911⟩,⟨0,0,11944400⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell10Block0 : fourCells 2 9100 10 0 = fast45Blocks10 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell10Block1 : fourCells 2 9100 10 1 = fast45Blocks10 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell10Block2 : fourCells 2 9100 10 2 = fast45Blocks10 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell10Block3 : fourCells 2 9100 10 3 = fast45Blocks10 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell10Block4 : fourCells 2 9100 10 4 = fast45Blocks10 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell10Block5 : fourCells 2 9100 10 5 = fast45Blocks10 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell10Block6 : fourCells 2 9100 10 6 = fast45Blocks10 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell10Block7 : fourCells 2 9100 10 7 = fast45Blocks10 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell10Block8 : fourCells 2 9100 10 8 = fast45Blocks10 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell10Block9 : fourCells 2 9100 10 9 = fast45Blocks10 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell10Block10 : fourCells 2 9100 10 10 = fast45Blocks10 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell10Block11 : fourCells 2 9100 10 11 = fast45Blocks10 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell10 : weightedShellBall 2 9100 10 = fast45Shells 10 := by
  apply shell_from_blocks 2 9100 10 fast45Blocks10 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast45Shell10Block0
  · exact fast45Shell10Block1
  · exact fast45Shell10Block2
  · exact fast45Shell10Block3
  · exact fast45Shell10Block4
  · exact fast45Shell10Block5
  · exact fast45Shell10Block6
  · exact fast45Shell10Block7
  · exact fast45Shell10Block8
  · exact fast45Shell10Block9
  · exact fast45Shell10Block10
  · exact fast45Shell10Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell11 : weightedShellBall 2 9100 11 = fast45Shells 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell12 : weightedShellBall 2 9100 12 = fast45Shells 12 := by decide +kernel

private def fast45Blocks13 : Fin 12 → Ball := ![⟨82064324089606635782514324531939526208383982585,20470832810161123677576788143331122636222303587,93⟩,⟨-784451806176236854001054483718456710879,-669882196869860412874001272450739609581,197⟩,⟨6606560208338592068898693116370,942255685274266176540502302516,14801⟩,⟨-88844496766384,-67469862400988,81795⟩,⟨0,0,36980993⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell13Block0 : fourCells 2 9100 13 0 = fast45Blocks13 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell13Block1 : fourCells 2 9100 13 1 = fast45Blocks13 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell13Block2 : fourCells 2 9100 13 2 = fast45Blocks13 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell13Block3 : fourCells 2 9100 13 3 = fast45Blocks13 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell13Block4 : fourCells 2 9100 13 4 = fast45Blocks13 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell13Block5 : fourCells 2 9100 13 5 = fast45Blocks13 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell13Block6 : fourCells 2 9100 13 6 = fast45Blocks13 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell13Block7 : fourCells 2 9100 13 7 = fast45Blocks13 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell13Block8 : fourCells 2 9100 13 8 = fast45Blocks13 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell13Block9 : fourCells 2 9100 13 9 = fast45Blocks13 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell13Block10 : fourCells 2 9100 13 10 = fast45Blocks13 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell13Block11 : fourCells 2 9100 13 11 = fast45Blocks13 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell13 : weightedShellBall 2 9100 13 = fast45Shells 13 := by
  apply shell_from_blocks 2 9100 13 fast45Blocks13 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast45Shell13Block0
  · exact fast45Shell13Block1
  · exact fast45Shell13Block2
  · exact fast45Shell13Block3
  · exact fast45Shell13Block4
  · exact fast45Shell13Block5
  · exact fast45Shell13Block6
  · exact fast45Shell13Block7
  · exact fast45Shell13Block8
  · exact fast45Shell13Block9
  · exact fast45Shell13Block10
  · exact fast45Shell13Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell14 : weightedShellBall 2 9100 14 = fast45Shells 14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell15 : weightedShellBall 2 9100 15 = fast45Shells 15 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast45Blocks16 : Fin 12 → Ball := ![⟨5347205571319284310762784742470979963548961,1060199216545961691837122748449640288912197,107⟩,⟨-467798610418145698262599385560837,-374906391183176194798118819312119,263⟩,⟨34686098738586051219895,4142009647562997593197,41291⟩,⟨0,0,225381⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell16Block0 : fourCells 2 9100 16 0 = fast45Blocks16 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell16Block1 : fourCells 2 9100 16 1 = fast45Blocks16 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell16Block2 : fourCells 2 9100 16 2 = fast45Blocks16 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell16Block3 : fourCells 2 9100 16 3 = fast45Blocks16 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell16Block4 : fourCells 2 9100 16 4 = fast45Blocks16 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell16Block5 : fourCells 2 9100 16 5 = fast45Blocks16 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell16Block6 : fourCells 2 9100 16 6 = fast45Blocks16 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell16Block7 : fourCells 2 9100 16 7 = fast45Blocks16 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell16Block8 : fourCells 2 9100 16 8 = fast45Blocks16 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell16Block9 : fourCells 2 9100 16 9 = fast45Blocks16 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell16Block10 : fourCells 2 9100 16 10 = fast45Blocks16 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell16Block11 : fourCells 2 9100 16 11 = fast45Blocks16 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell16 : weightedShellBall 2 9100 16 = fast45Shells 16 := by
  apply shell_from_blocks 2 9100 16 fast45Blocks16 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast45Shell16Block0
  · exact fast45Shell16Block1
  · exact fast45Shell16Block2
  · exact fast45Shell16Block3
  · exact fast45Shell16Block4
  · exact fast45Shell16Block5
  · exact fast45Shell16Block6
  · exact fast45Shell16Block7
  · exact fast45Shell16Block8
  · exact fast45Shell16Block9
  · exact fast45Shell16Block10
  · exact fast45Shell16Block11

private def fast45Blocks17 : Fin 12 → Ball := ![⟨216974267282851554187692616385318129056891,40266741523363489325905628726137180112188,113⟩,⟨-3965816026717443648013836804357,-3127510243414309428864702193027,296⟩,⟨60833418716267914155,6909361152269047592,58666⟩,⟨0,0,318686⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell17Block0 : fourCells 2 9100 17 0 = fast45Blocks17 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell17Block1 : fourCells 2 9100 17 1 = fast45Blocks17 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell17Block2 : fourCells 2 9100 17 2 = fast45Blocks17 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell17Block3 : fourCells 2 9100 17 3 = fast45Blocks17 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell17Block4 : fourCells 2 9100 17 4 = fast45Blocks17 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell17Block5 : fourCells 2 9100 17 5 = fast45Blocks17 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell17Block6 : fourCells 2 9100 17 6 = fast45Blocks17 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell17Block7 : fourCells 2 9100 17 7 = fast45Blocks17 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell17Block8 : fourCells 2 9100 17 8 = fast45Blocks17 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell17Block9 : fourCells 2 9100 17 9 = fast45Blocks17 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell17Block10 : fourCells 2 9100 17 10 = fast45Blocks17 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell17Block11 : fourCells 2 9100 17 11 = fast45Blocks17 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell17 : weightedShellBall 2 9100 17 = fast45Shells 17 := by
  apply shell_from_blocks 2 9100 17 fast45Blocks17 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast45Shell17Block0
  · exact fast45Shell17Block1
  · exact fast45Shell17Block2
  · exact fast45Shell17Block3
  · exact fast45Shell17Block4
  · exact fast45Shell17Block5
  · exact fast45Shell17Block6
  · exact fast45Shell17Block7
  · exact fast45Shell17Block8
  · exact fast45Shell17Block9
  · exact fast45Shell17Block10
  · exact fast45Shell17Block11

private def fast45Blocks18 : Fin 12 → Ball := ![⟨8834902990490697089557233988626535423203,1540992629482071086038146406069768269316,121⟩,⟨-33722185843185427885689346044,-26216227935449480208416490587,331⟩,⟨107081617253062475,11609591757830910,83658⟩,⟨0,0,280757⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell18Block0 : fourCells 2 9100 18 0 = fast45Blocks18 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell18Block1 : fourCells 2 9100 18 1 = fast45Blocks18 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell18Block2 : fourCells 2 9100 18 2 = fast45Blocks18 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell18Block3 : fourCells 2 9100 18 3 = fast45Blocks18 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell18Block4 : fourCells 2 9100 18 4 = fast45Blocks18 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell18Block5 : fourCells 2 9100 18 5 = fast45Blocks18 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell18Block6 : fourCells 2 9100 18 6 = fast45Blocks18 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell18Block7 : fourCells 2 9100 18 7 = fast45Blocks18 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell18Block8 : fourCells 2 9100 18 8 = fast45Blocks18 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell18Block9 : fourCells 2 9100 18 9 = fast45Blocks18 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell18Block10 : fourCells 2 9100 18 10 = fast45Blocks18 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell18Block11 : fourCells 2 9100 18 11 = fast45Blocks18 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell18 : weightedShellBall 2 9100 18 = fast45Shells 18 := by
  apply shell_from_blocks 2 9100 18 fast45Blocks18 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast45Shell18Block0
  · exact fast45Shell18Block1
  · exact fast45Shell18Block2
  · exact fast45Shell18Block3
  · exact fast45Shell18Block4
  · exact fast45Shell18Block5
  · exact fast45Shell18Block6
  · exact fast45Shell18Block7
  · exact fast45Shell18Block8
  · exact fast45Shell18Block9
  · exact fast45Shell18Block10
  · exact fast45Shell18Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell19 : weightedShellBall 2 9100 19 = fast45Shells 19 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast45Blocks20 : Fin 12 → Ball := ![⟨14782789407109725889137412381665761666,2301565888156387522168129608017860984,142⟩,⟨-2457762584194070834372528,-1864880962439197426092186,426⟩,⟨334931807482,33393989305,171693⟩,⟨0,0,132786⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell20Block0 : fourCells 2 9100 20 0 = fast45Blocks20 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell20Block1 : fourCells 2 9100 20 1 = fast45Blocks20 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell20Block2 : fourCells 2 9100 20 2 = fast45Blocks20 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell20Block3 : fourCells 2 9100 20 3 = fast45Blocks20 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell20Block4 : fourCells 2 9100 20 4 = fast45Blocks20 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell20Block5 : fourCells 2 9100 20 5 = fast45Blocks20 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell20Block6 : fourCells 2 9100 20 6 = fast45Blocks20 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell20Block7 : fourCells 2 9100 20 7 = fast45Blocks20 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell20Block8 : fourCells 2 9100 20 8 = fast45Blocks20 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell20Block9 : fourCells 2 9100 20 9 = fast45Blocks20 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell20Block10 : fourCells 2 9100 20 10 = fast45Blocks20 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell20Block11 : fourCells 2 9100 20 11 = fast45Blocks20 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell20 : weightedShellBall 2 9100 20 = fast45Shells 20 := by
  apply shell_from_blocks 2 9100 20 fast45Blocks20 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast45Shell20Block0
  · exact fast45Shell20Block1
  · exact fast45Shell20Block2
  · exact fast45Shell20Block3
  · exact fast45Shell20Block4
  · exact fast45Shell20Block5
  · exact fast45Shell20Block6
  · exact fast45Shell20Block7
  · exact fast45Shell20Block8
  · exact fast45Shell20Block9
  · exact fast45Shell20Block10
  · exact fast45Shell20Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell21 : weightedShellBall 2 9100 21 = fast45Shells 21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell22 : weightedShellBall 2 9100 22 = fast45Shells 22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell23 : weightedShellBall 2 9100 23 = fast45Shells 23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell24 : weightedShellBall 2 9100 24 = fast45Shells 24 := by decide +kernel

private def fast45Blocks25 : Fin 12 → Ball := ![⟨1765188847978750798334671869748,216658863426366024548178502845,237⟩,⟨-115635976768333,-83998279947038,863⟩,⟨0,0,626238⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell25Block0 : fourCells 2 9100 25 0 = fast45Blocks25 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell25Block1 : fourCells 2 9100 25 1 = fast45Blocks25 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell25Block2 : fourCells 2 9100 25 2 = fast45Blocks25 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell25Block3 : fourCells 2 9100 25 3 = fast45Blocks25 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell25Block4 : fourCells 2 9100 25 4 = fast45Blocks25 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell25Block5 : fourCells 2 9100 25 5 = fast45Blocks25 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell25Block6 : fourCells 2 9100 25 6 = fast45Blocks25 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell25Block7 : fourCells 2 9100 25 7 = fast45Blocks25 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell25Block8 : fourCells 2 9100 25 8 = fast45Blocks25 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell25Block9 : fourCells 2 9100 25 9 = fast45Blocks25 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell25Block10 : fourCells 2 9100 25 10 = fast45Blocks25 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell25Block11 : fourCells 2 9100 25 11 = fast45Blocks25 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell25 : weightedShellBall 2 9100 25 = fast45Shells 25 := by
  apply shell_from_blocks 2 9100 25 fast45Blocks25 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast45Shell25Block0
  · exact fast45Shell25Block1
  · exact fast45Shell25Block2
  · exact fast45Shell25Block3
  · exact fast45Shell25Block4
  · exact fast45Shell25Block5
  · exact fast45Shell25Block6
  · exact fast45Shell25Block7
  · exact fast45Shell25Block8
  · exact fast45Shell25Block9
  · exact fast45Shell25Block10
  · exact fast45Shell25Block11

private def fast45Blocks26 : Fin 12 → Ball := ![⟨73225598443393149003259107194,8622647977753949371688182431,269⟩,⟨-999536089362,-721219085051,1006⟩,⟨0,0,407008⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell26Block0 : fourCells 2 9100 26 0 = fast45Blocks26 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell26Block1 : fourCells 2 9100 26 1 = fast45Blocks26 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell26Block2 : fourCells 2 9100 26 2 = fast45Blocks26 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell26Block3 : fourCells 2 9100 26 3 = fast45Blocks26 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell26Block4 : fourCells 2 9100 26 4 = fast45Blocks26 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell26Block5 : fourCells 2 9100 26 5 = fast45Blocks26 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell26Block6 : fourCells 2 9100 26 6 = fast45Blocks26 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell26Block7 : fourCells 2 9100 26 7 = fast45Blocks26 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell26Block8 : fourCells 2 9100 26 8 = fast45Blocks26 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell26Block9 : fourCells 2 9100 26 9 = fast45Blocks26 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell26Block10 : fourCells 2 9100 26 10 = fast45Blocks26 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell26Block11 : fourCells 2 9100 26 11 = fast45Blocks26 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell26 : weightedShellBall 2 9100 26 = fast45Shells 26 := by
  apply shell_from_blocks 2 9100 26 fast45Blocks26 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast45Shell26Block0
  · exact fast45Shell26Block1
  · exact fast45Shell26Block2
  · exact fast45Shell26Block3
  · exact fast45Shell26Block4
  · exact fast45Shell26Block5
  · exact fast45Shell26Block6
  · exact fast45Shell26Block7
  · exact fast45Shell26Block8
  · exact fast45Shell26Block9
  · exact fast45Shell26Block10
  · exact fast45Shell26Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell27 : weightedShellBall 2 9100 27 = fast45Shells 27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell28 : weightedShellBall 2 9100 28 = fast45Shells 28 := by decide +kernel

private def fast45Blocks29 : Fin 12 → Ball := ![⟨5274228382853750459373208,553603529874525565494777,402⟩,⟨-650733,-461468,1618⟩,⟨0,0,567035⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell29Block0 : fourCells 2 9100 29 0 = fast45Blocks29 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell29Block1 : fourCells 2 9100 29 1 = fast45Blocks29 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell29Block2 : fourCells 2 9100 29 2 = fast45Blocks29 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell29Block3 : fourCells 2 9100 29 3 = fast45Blocks29 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell29Block4 : fourCells 2 9100 29 4 = fast45Blocks29 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell29Block5 : fourCells 2 9100 29 5 = fast45Blocks29 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell29Block6 : fourCells 2 9100 29 6 = fast45Blocks29 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell29Block7 : fourCells 2 9100 29 7 = fast45Blocks29 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell29Block8 : fourCells 2 9100 29 8 = fast45Blocks29 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell29Block9 : fourCells 2 9100 29 9 = fast45Blocks29 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell29Block10 : fourCells 2 9100 29 10 = fast45Blocks29 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell29Block11 : fourCells 2 9100 29 11 = fast45Blocks29 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell29 : weightedShellBall 2 9100 29 = fast45Shells 29 := by
  apply shell_from_blocks 2 9100 29 fast45Blocks29 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast45Shell29Block0
  · exact fast45Shell29Block1
  · exact fast45Shell29Block2
  · exact fast45Shell29Block3
  · exact fast45Shell29Block4
  · exact fast45Shell29Block5
  · exact fast45Shell29Block6
  · exact fast45Shell29Block7
  · exact fast45Shell29Block8
  · exact fast45Shell29Block9
  · exact fast45Shell29Block10
  · exact fast45Shell29Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell30 : weightedShellBall 2 9100 30 = fast45Shells 30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell31 : weightedShellBall 2 9100 31 = fast45Shells 31 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast45Blocks32 : Fin 12 → Ball := ![⟨384235271695828390216,36378883644155088449,627⟩,⟨0,0,2655⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell32Block0 : fourCells 2 9100 32 0 = fast45Blocks32 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell32Block1 : fourCells 2 9100 32 1 = fast45Blocks32 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell32Block2 : fourCells 2 9100 32 2 = fast45Blocks32 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell32Block3 : fourCells 2 9100 32 3 = fast45Blocks32 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell32Block4 : fourCells 2 9100 32 4 = fast45Blocks32 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell32Block5 : fourCells 2 9100 32 5 = fast45Blocks32 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell32Block6 : fourCells 2 9100 32 6 = fast45Blocks32 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell32Block7 : fourCells 2 9100 32 7 = fast45Blocks32 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell32Block8 : fourCells 2 9100 32 8 = fast45Blocks32 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell32Block9 : fourCells 2 9100 32 9 = fast45Blocks32 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell32Block10 : fourCells 2 9100 32 10 = fast45Blocks32 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell32Block11 : fourCells 2 9100 32 11 = fast45Blocks32 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell32 : weightedShellBall 2 9100 32 = fast45Shells 32 := by
  apply shell_from_blocks 2 9100 32 fast45Blocks32 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast45Shell32Block0
  · exact fast45Shell32Block1
  · exact fast45Shell32Block2
  · exact fast45Shell32Block3
  · exact fast45Shell32Block4
  · exact fast45Shell32Block5
  · exact fast45Shell32Block6
  · exact fast45Shell32Block7
  · exact fast45Shell32Block8
  · exact fast45Shell32Block9
  · exact fast45Shell32Block10
  · exact fast45Shell32Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell33 : weightedShellBall 2 9100 33 = fast45Shells 33 := by decide +kernel

private def fast45Blocks34 : Fin 12 → Ball := ![⟨673786311604350654,59881127979673626,863⟩,⟨0,0,3726⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell34Block0 : fourCells 2 9100 34 0 = fast45Blocks34 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell34Block1 : fourCells 2 9100 34 1 = fast45Blocks34 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell34Block2 : fourCells 2 9100 34 2 = fast45Blocks34 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell34Block3 : fourCells 2 9100 34 3 = fast45Blocks34 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell34Block4 : fourCells 2 9100 34 4 = fast45Blocks34 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell34Block5 : fourCells 2 9100 34 5 = fast45Blocks34 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell34Block6 : fourCells 2 9100 34 6 = fast45Blocks34 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell34Block7 : fourCells 2 9100 34 7 = fast45Blocks34 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell34Block8 : fourCells 2 9100 34 8 = fast45Blocks34 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell34Block9 : fourCells 2 9100 34 9 = fast45Blocks34 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell34Block10 : fourCells 2 9100 34 10 = fast45Blocks34 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell34Block11 : fourCells 2 9100 34 11 = fast45Blocks34 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell34 : weightedShellBall 2 9100 34 = fast45Shells 34 := by
  apply shell_from_blocks 2 9100 34 fast45Blocks34 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast45Shell34Block0
  · exact fast45Shell34Block1
  · exact fast45Shell34Block2
  · exact fast45Shell34Block3
  · exact fast45Shell34Block4
  · exact fast45Shell34Block5
  · exact fast45Shell34Block6
  · exact fast45Shell34Block7
  · exact fast45Shell34Block8
  · exact fast45Shell34Block9
  · exact fast45Shell34Block10
  · exact fast45Shell34Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell35 : weightedShellBall 2 9100 35 = fast45Shells 35 := by decide +kernel

private def fast45Blocks36 : Fin 12 → Ball := ![⟨1185878557643384,99302142255509,1200⟩,⟨0,0,3272⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell36Block0 : fourCells 2 9100 36 0 = fast45Blocks36 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell36Block1 : fourCells 2 9100 36 1 = fast45Blocks36 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell36Block2 : fourCells 2 9100 36 2 = fast45Blocks36 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell36Block3 : fourCells 2 9100 36 3 = fast45Blocks36 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell36Block4 : fourCells 2 9100 36 4 = fast45Blocks36 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell36Block5 : fourCells 2 9100 36 5 = fast45Blocks36 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell36Block6 : fourCells 2 9100 36 6 = fast45Blocks36 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell36Block7 : fourCells 2 9100 36 7 = fast45Blocks36 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell36Block8 : fourCells 2 9100 36 8 = fast45Blocks36 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell36Block9 : fourCells 2 9100 36 9 = fast45Blocks36 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell36Block10 : fourCells 2 9100 36 10 = fast45Blocks36 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell36Block11 : fourCells 2 9100 36 11 = fast45Blocks36 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell36 : weightedShellBall 2 9100 36 = fast45Shells 36 := by
  apply shell_from_blocks 2 9100 36 fast45Blocks36 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast45Shell36Block0
  · exact fast45Shell36Block1
  · exact fast45Shell36Block2
  · exact fast45Shell36Block3
  · exact fast45Shell36Block4
  · exact fast45Shell36Block5
  · exact fast45Shell36Block6
  · exact fast45Shell36Block7
  · exact fast45Shell36Block8
  · exact fast45Shell36Block9
  · exact fast45Shell36Block10
  · exact fast45Shell36Block11

private def fast45Blocks37 : Fin 12 → Ball := ![⟨49812854708207,4054055218276,1418⟩,⟨0,0,1957⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell37Block0 : fourCells 2 9100 37 0 = fast45Blocks37 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell37Block1 : fourCells 2 9100 37 1 = fast45Blocks37 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell37Block2 : fourCells 2 9100 37 2 = fast45Blocks37 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell37Block3 : fourCells 2 9100 37 3 = fast45Blocks37 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell37Block4 : fourCells 2 9100 37 4 = fast45Blocks37 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell37Block5 : fourCells 2 9100 37 5 = fast45Blocks37 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell37Block6 : fourCells 2 9100 37 6 = fast45Blocks37 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell37Block7 : fourCells 2 9100 37 7 = fast45Blocks37 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell37Block8 : fourCells 2 9100 37 8 = fast45Blocks37 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell37Block9 : fourCells 2 9100 37 9 = fast45Blocks37 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell37Block10 : fourCells 2 9100 37 10 = fast45Blocks37 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell37Block11 : fourCells 2 9100 37 11 = fast45Blocks37 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell37 : weightedShellBall 2 9100 37 = fast45Shells 37 := by
  apply shell_from_blocks 2 9100 37 fast45Blocks37 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast45Shell37Block0
  · exact fast45Shell37Block1
  · exact fast45Shell37Block2
  · exact fast45Shell37Block3
  · exact fast45Shell37Block4
  · exact fast45Shell37Block5
  · exact fast45Shell37Block6
  · exact fast45Shell37Block7
  · exact fast45Shell37Block8
  · exact fast45Shell37Block9
  · exact fast45Shell37Block10
  · exact fast45Shell37Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell38 : weightedShellBall 2 9100 38 = fast45Shells 38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell39 : weightedShellBall 2 9100 39 = fast45Shells 39 := by decide +kernel

private def fast45Blocks40 : Fin 12 → Ball := ![⟨3708423751,278361267,2379⟩,⟨0,0,1577⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell40Block0 : fourCells 2 9100 40 0 = fast45Blocks40 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell40Block1 : fourCells 2 9100 40 1 = fast45Blocks40 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell40Block2 : fourCells 2 9100 40 2 = fast45Blocks40 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell40Block3 : fourCells 2 9100 40 3 = fast45Blocks40 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell40Block4 : fourCells 2 9100 40 4 = fast45Blocks40 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell40Block5 : fourCells 2 9100 40 5 = fast45Blocks40 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell40Block6 : fourCells 2 9100 40 6 = fast45Blocks40 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell40Block7 : fourCells 2 9100 40 7 = fast45Blocks40 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell40Block8 : fourCells 2 9100 40 8 = fast45Blocks40 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell40Block9 : fourCells 2 9100 40 9 = fast45Blocks40 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell40Block10 : fourCells 2 9100 40 10 = fast45Blocks40 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell40Block11 : fourCells 2 9100 40 11 = fast45Blocks40 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell40 : weightedShellBall 2 9100 40 = fast45Shells 40 := by
  apply shell_from_blocks 2 9100 40 fast45Blocks40 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast45Shell40Block0
  · exact fast45Shell40Block1
  · exact fast45Shell40Block2
  · exact fast45Shell40Block3
  · exact fast45Shell40Block4
  · exact fast45Shell40Block5
  · exact fast45Shell40Block6
  · exact fast45Shell40Block7
  · exact fast45Shell40Block8
  · exact fast45Shell40Block9
  · exact fast45Shell40Block10
  · exact fast45Shell40Block11

private def fast45Blocks41 : Fin 12 → Ball := ![⟨156218492,11429968,2835⟩,⟨0,0,3071⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell41Block0 : fourCells 2 9100 41 0 = fast45Blocks41 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell41Block1 : fourCells 2 9100 41 1 = fast45Blocks41 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell41Block2 : fourCells 2 9100 41 2 = fast45Blocks41 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell41Block3 : fourCells 2 9100 41 3 = fast45Blocks41 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell41Block4 : fourCells 2 9100 41 4 = fast45Blocks41 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell41Block5 : fourCells 2 9100 41 5 = fast45Blocks41 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell41Block6 : fourCells 2 9100 41 6 = fast45Blocks41 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell41Block7 : fourCells 2 9100 41 7 = fast45Blocks41 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell41Block8 : fourCells 2 9100 41 8 = fast45Blocks41 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell41Block9 : fourCells 2 9100 41 9 = fast45Blocks41 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell41Block10 : fourCells 2 9100 41 10 = fast45Blocks41 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell41Block11 : fourCells 2 9100 41 11 = fast45Blocks41 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell41 : weightedShellBall 2 9100 41 = fast45Shells 41 := by
  apply shell_from_blocks 2 9100 41 fast45Blocks41 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast45Shell41Block0
  · exact fast45Shell41Block1
  · exact fast45Shell41Block2
  · exact fast45Shell41Block3
  · exact fast45Shell41Block4
  · exact fast45Shell41Block5
  · exact fast45Shell41Block6
  · exact fast45Shell41Block7
  · exact fast45Shell41Block8
  · exact fast45Shell41Block9
  · exact fast45Shell41Block10
  · exact fast45Shell41Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell42 : weightedShellBall 2 9100 42 = fast45Shells 42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell43 : weightedShellBall 2 9100 43 = fast45Shells 43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell44 : weightedShellBall 2 9100 44 = fast45Shells 44 := by decide +kernel

private def fast45Blocks45 : Fin 12 → Ball := ![⟨422,22,5800⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell45Block0 : fourCells 2 9100 45 0 = fast45Blocks45 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell45Block1 : fourCells 2 9100 45 1 = fast45Blocks45 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell45Block2 : fourCells 2 9100 45 2 = fast45Blocks45 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell45Block3 : fourCells 2 9100 45 3 = fast45Blocks45 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell45Block4 : fourCells 2 9100 45 4 = fast45Blocks45 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell45Block5 : fourCells 2 9100 45 5 = fast45Blocks45 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell45Block6 : fourCells 2 9100 45 6 = fast45Blocks45 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell45Block7 : fourCells 2 9100 45 7 = fast45Blocks45 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell45Block8 : fourCells 2 9100 45 8 = fast45Blocks45 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell45Block9 : fourCells 2 9100 45 9 = fast45Blocks45 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell45Block10 : fourCells 2 9100 45 10 = fast45Blocks45 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell45Block11 : fourCells 2 9100 45 11 = fast45Blocks45 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell45 : weightedShellBall 2 9100 45 = fast45Shells 45 := by
  apply shell_from_blocks 2 9100 45 fast45Blocks45 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast45Shell45Block0
  · exact fast45Shell45Block1
  · exact fast45Shell45Block2
  · exact fast45Shell45Block3
  · exact fast45Shell45Block4
  · exact fast45Shell45Block5
  · exact fast45Shell45Block6
  · exact fast45Shell45Block7
  · exact fast45Shell45Block8
  · exact fast45Shell45Block9
  · exact fast45Shell45Block10
  · exact fast45Shell45Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell46 : weightedShellBall 2 9100 46 = fast45Shells 46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell47 : weightedShellBall 2 9100 47 = fast45Shells 47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell48 : weightedShellBall 2 9100 48 = fast45Shells 48 := by decide +kernel

private def fast45Blocks49 : Fin 12 → Ball := ![⟨0,0,8560⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell49Block0 : fourCells 2 9100 49 0 = fast45Blocks49 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell49Block1 : fourCells 2 9100 49 1 = fast45Blocks49 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell49Block2 : fourCells 2 9100 49 2 = fast45Blocks49 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell49Block3 : fourCells 2 9100 49 3 = fast45Blocks49 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell49Block4 : fourCells 2 9100 49 4 = fast45Blocks49 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell49Block5 : fourCells 2 9100 49 5 = fast45Blocks49 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell49Block6 : fourCells 2 9100 49 6 = fast45Blocks49 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell49Block7 : fourCells 2 9100 49 7 = fast45Blocks49 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell49Block8 : fourCells 2 9100 49 8 = fast45Blocks49 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell49Block9 : fourCells 2 9100 49 9 = fast45Blocks49 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell49Block10 : fourCells 2 9100 49 10 = fast45Blocks49 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell49Block11 : fourCells 2 9100 49 11 = fast45Blocks49 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell49 : weightedShellBall 2 9100 49 = fast45Shells 49 := by
  apply shell_from_blocks 2 9100 49 fast45Blocks49 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast45Shell49Block0
  · exact fast45Shell49Block1
  · exact fast45Shell49Block2
  · exact fast45Shell49Block3
  · exact fast45Shell49Block4
  · exact fast45Shell49Block5
  · exact fast45Shell49Block6
  · exact fast45Shell49Block7
  · exact fast45Shell49Block8
  · exact fast45Shell49Block9
  · exact fast45Shell49Block10
  · exact fast45Shell49Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast45Blocks50 : Fin 12 → Ball := ![⟨0,0,8870⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell50Block0 : fourCells 2 9100 50 0 = fast45Blocks50 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell50Block1 : fourCells 2 9100 50 1 = fast45Blocks50 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell50Block2 : fourCells 2 9100 50 2 = fast45Blocks50 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell50Block3 : fourCells 2 9100 50 3 = fast45Blocks50 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell50Block4 : fourCells 2 9100 50 4 = fast45Blocks50 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell50Block5 : fourCells 2 9100 50 5 = fast45Blocks50 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell50Block6 : fourCells 2 9100 50 6 = fast45Blocks50 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell50Block7 : fourCells 2 9100 50 7 = fast45Blocks50 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell50Block8 : fourCells 2 9100 50 8 = fast45Blocks50 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell50Block9 : fourCells 2 9100 50 9 = fast45Blocks50 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell50Block10 : fourCells 2 9100 50 10 = fast45Blocks50 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell50Block11 : fourCells 2 9100 50 11 = fast45Blocks50 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell50 : weightedShellBall 2 9100 50 = fast45Shells 50 := by
  apply shell_from_blocks 2 9100 50 fast45Blocks50 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast45Shell50Block0
  · exact fast45Shell50Block1
  · exact fast45Shell50Block2
  · exact fast45Shell50Block3
  · exact fast45Shell50Block4
  · exact fast45Shell50Block5
  · exact fast45Shell50Block6
  · exact fast45Shell50Block7
  · exact fast45Shell50Block8
  · exact fast45Shell50Block9
  · exact fast45Shell50Block10
  · exact fast45Shell50Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell51 : weightedShellBall 2 9100 51 = fast45Shells 51 := by decide +kernel

private def fast45Blocks52 : Fin 12 → Ball := ![⟨0,0,6378⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell52Block0 : fourCells 2 9100 52 0 = fast45Blocks52 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell52Block1 : fourCells 2 9100 52 1 = fast45Blocks52 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell52Block2 : fourCells 2 9100 52 2 = fast45Blocks52 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell52Block3 : fourCells 2 9100 52 3 = fast45Blocks52 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell52Block4 : fourCells 2 9100 52 4 = fast45Blocks52 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell52Block5 : fourCells 2 9100 52 5 = fast45Blocks52 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell52Block6 : fourCells 2 9100 52 6 = fast45Blocks52 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell52Block7 : fourCells 2 9100 52 7 = fast45Blocks52 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell52Block8 : fourCells 2 9100 52 8 = fast45Blocks52 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell52Block9 : fourCells 2 9100 52 9 = fast45Blocks52 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell52Block10 : fourCells 2 9100 52 10 = fast45Blocks52 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell52Block11 : fourCells 2 9100 52 11 = fast45Blocks52 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell52 : weightedShellBall 2 9100 52 = fast45Shells 52 := by
  apply shell_from_blocks 2 9100 52 fast45Blocks52 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast45Shell52Block0
  · exact fast45Shell52Block1
  · exact fast45Shell52Block2
  · exact fast45Shell52Block3
  · exact fast45Shell52Block4
  · exact fast45Shell52Block5
  · exact fast45Shell52Block6
  · exact fast45Shell52Block7
  · exact fast45Shell52Block8
  · exact fast45Shell52Block9
  · exact fast45Shell52Block10
  · exact fast45Shell52Block11

private def fast45Blocks53 : Fin 12 → Ball := ![⟨0,0,7665⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell53Block0 : fourCells 2 9100 53 0 = fast45Blocks53 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell53Block1 : fourCells 2 9100 53 1 = fast45Blocks53 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell53Block2 : fourCells 2 9100 53 2 = fast45Blocks53 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell53Block3 : fourCells 2 9100 53 3 = fast45Blocks53 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell53Block4 : fourCells 2 9100 53 4 = fast45Blocks53 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell53Block5 : fourCells 2 9100 53 5 = fast45Blocks53 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell53Block6 : fourCells 2 9100 53 6 = fast45Blocks53 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell53Block7 : fourCells 2 9100 53 7 = fast45Blocks53 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell53Block8 : fourCells 2 9100 53 8 = fast45Blocks53 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell53Block9 : fourCells 2 9100 53 9 = fast45Blocks53 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell53Block10 : fourCells 2 9100 53 10 = fast45Blocks53 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell53Block11 : fourCells 2 9100 53 11 = fast45Blocks53 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell53 : weightedShellBall 2 9100 53 = fast45Shells 53 := by
  apply shell_from_blocks 2 9100 53 fast45Blocks53 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast45Shell53Block0
  · exact fast45Shell53Block1
  · exact fast45Shell53Block2
  · exact fast45Shell53Block3
  · exact fast45Shell53Block4
  · exact fast45Shell53Block5
  · exact fast45Shell53Block6
  · exact fast45Shell53Block7
  · exact fast45Shell53Block8
  · exact fast45Shell53Block9
  · exact fast45Shell53Block10
  · exact fast45Shell53Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell54 : weightedShellBall 2 9100 54 = fast45Shells 54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell55 : weightedShellBall 2 9100 55 = fast45Shells 55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell56 : weightedShellBall 2 9100 56 = fast45Shells 56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell57 : weightedShellBall 2 9100 57 = fast45Shells 57 := by decide +kernel

private def fast45Blocks58 : Fin 12 → Ball := ![⟨0,0,9223⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell58Block0 : fourCells 2 9100 58 0 = fast45Blocks58 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell58Block1 : fourCells 2 9100 58 1 = fast45Blocks58 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell58Block2 : fourCells 2 9100 58 2 = fast45Blocks58 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell58Block3 : fourCells 2 9100 58 3 = fast45Blocks58 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell58Block4 : fourCells 2 9100 58 4 = fast45Blocks58 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell58Block5 : fourCells 2 9100 58 5 = fast45Blocks58 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell58Block6 : fourCells 2 9100 58 6 = fast45Blocks58 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell58Block7 : fourCells 2 9100 58 7 = fast45Blocks58 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell58Block8 : fourCells 2 9100 58 8 = fast45Blocks58 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell58Block9 : fourCells 2 9100 58 9 = fast45Blocks58 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell58Block10 : fourCells 2 9100 58 10 = fast45Blocks58 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell58Block11 : fourCells 2 9100 58 11 = fast45Blocks58 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell58 : weightedShellBall 2 9100 58 = fast45Shells 58 := by
  apply shell_from_blocks 2 9100 58 fast45Blocks58 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast45Shell58Block0
  · exact fast45Shell58Block1
  · exact fast45Shell58Block2
  · exact fast45Shell58Block3
  · exact fast45Shell58Block4
  · exact fast45Shell58Block5
  · exact fast45Shell58Block6
  · exact fast45Shell58Block7
  · exact fast45Shell58Block8
  · exact fast45Shell58Block9
  · exact fast45Shell58Block10
  · exact fast45Shell58Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell59 : weightedShellBall 2 9100 59 = fast45Shells 59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shell60 : weightedShellBall 2 9100 60 = fast45Shells 60 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast45Shells_correct : ∀ n : Fin 61, weightedShellBall 2 9100 n.val = fast45Shells n := by
  intro n
  fin_cases n
  · exact fast45Shell0
  · exact fast45Shell1
  · exact fast45Shell2
  · exact fast45Shell3
  · exact fast45Shell4
  · exact fast45Shell5
  · exact fast45Shell6
  · exact fast45Shell7
  · exact fast45Shell8
  · exact fast45Shell9
  · exact fast45Shell10
  · exact fast45Shell11
  · exact fast45Shell12
  · exact fast45Shell13
  · exact fast45Shell14
  · exact fast45Shell15
  · exact fast45Shell16
  · exact fast45Shell17
  · exact fast45Shell18
  · exact fast45Shell19
  · exact fast45Shell20
  · exact fast45Shell21
  · exact fast45Shell22
  · exact fast45Shell23
  · exact fast45Shell24
  · exact fast45Shell25
  · exact fast45Shell26
  · exact fast45Shell27
  · exact fast45Shell28
  · exact fast45Shell29
  · exact fast45Shell30
  · exact fast45Shell31
  · exact fast45Shell32
  · exact fast45Shell33
  · exact fast45Shell34
  · exact fast45Shell35
  · exact fast45Shell36
  · exact fast45Shell37
  · exact fast45Shell38
  · exact fast45Shell39
  · exact fast45Shell40
  · exact fast45Shell41
  · exact fast45Shell42
  · exact fast45Shell43
  · exact fast45Shell44
  · exact fast45Shell45
  · exact fast45Shell46
  · exact fast45Shell47
  · exact fast45Shell48
  · exact fast45Shell49
  · exact fast45Shell50
  · exact fast45Shell51
  · exact fast45Shell52
  · exact fast45Shell53
  · exact fast45Shell54
  · exact fast45Shell55
  · exact fast45Shell56
  · exact fast45Shell57
  · exact fast45Shell58
  · exact fast45Shell59
  · exact fast45Shell60

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private def endpointCert45 : endpointGuard 2 2 true := by
  have h := endpointSum_eq_table 2 9100 fast45Shells fast45Shells_correct
  unfold endpointGuard
  rw [show endpointMilli 2 2 true = 9100 by decide, h]
  decide +kernel

end A263979EndpointRuntime
namespace A263979EndpointRuntime

def fast46Shells : Fin 61 → Ball := ![⟨0,0,0⟩,⟨-9187251573761468017173370018740704569601246462287497226857878900,24487294029025812752498663962125300107648421560291604979271284456,71212442685720⟩,⟨3352487415585422513588321267594753209205397720732800107762448128,-80683445926686355751971014182112720972976200179050570810287786240,54695486853632⟩,⟨0,0,0⟩,⟨4626783673836801882701565513371814025263026640229257575969161216,6675395676640779726238235636383188158636128385097012891154087936,38995307708416⟩,⟨1208764676723341394487491138925638757498993327691555497053497600,1185884840226674140787672598091566468655523205330293420806052368,240328573630376⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-862996646993976409411864767856709476757707656205719147905024,-445493824949946541102450110433814727196124742595600859529216,26342024282112⟩,⟨68743963727987617784133197265468639103726785050597360183676,30747223039522577862458704241549728029129928394174731764864,74387405973348⟩,⟨-7671275974012006244150806902723424573407647109535572531712,-3028524105313235312040885548530926821574346403135388796928,179357829543424⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨2221420145112464538639542687742223798720360855698329064,649415704629996741126177269176814024396392861779097088,1277575303024944⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨353973638530975727447514637547960420970564134371328,82207994306640943535908756817829582314974266523648,19224474943488⟩,⟨-40555621745454347655670994636972490804460475214544,-8815126497400110088247427201787429649117106110880,76706687051288⟩,⟨-1189187362310073810606233434397341709291506629888,-242914980999705092764136793551316495807586831104,53233212026880⟩,⟨0,0,0⟩,⟨5644451808466851665866673834473659789206847488,1029070726556499602147224645642953550997618688,124078318780416⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨2165719874411756666628503182069937724912,311229721422267465475649801235945834528,843316050429804⟩,⟨-128912041763795013462774224887475961344,-17772867392779219321321528113129707520,797320877283840⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-3644493728073712322630923809293328,-447865298601465706654345493195424,360971843217016⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-1644918700280351105579069997056,-182329285725878496193811578880,15049565405184⟩,⟨0,0,0⟩,⟨8134497962208899223122815488,846356611659061575575025152,59363218256384⟩,⟨0,0,0⟩,⟨10299270487091124613791744,1009661466621835755896832,39347517505536⟩,⟨-407499281263499265755184,-38826151154570247480752,31399220068888⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-91216804542523899904,-8015665519914909696,99281448992768⟩,⟨-1425088904269915360,-122067145754126664,52264009378896⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨22085948194128,949395963096,335636457058728⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,490313757808224⟩,⟨0,0,755850078441984⟩,⟨0,0,0⟩,⟨0,0,860581776588800⟩,⟨0,0,1592469567197120⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,447069420365312⟩,⟨0,0,0⟩,⟨0,0,0⟩]

end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell0 : weightedShellBall 2 10653 0 = fast46Shells 0 := by decide +kernel

private def fast46Blocks1 : Fin 12 → Ball := ![⟨-21979584091066608150275687761385068567704454671372352354177181755,10464690940690587618314474557981768412512151871913771823688482827,2843⟩,⟨45653730124481284469323586569561604624974451007243267934948679168,-16202104117518435187680720255875477374905308294743768759184039829,4625⟩,⟨-41618997982168165392977347078312592460792169580096724099023430410,5589246819587050669684821863982677482700811411436475151345427333,9674⟩,⟨19707811542515307870778199661764890268759536383446872146797902042,6371261791532706725840359509026589684395942029335135361102662102,6351⟩,⟨-4107690156389372500801676112487395359589731535980776451186740902,-159502840695246019301835237257319874659661545122967827258923980,76991⟩,⟨48469451960176101761162650339649081268519820985311630957800822,58639753178216619069508240391660637858878702837102433938605950,421578⟩,⟨-551781075709826770950729226964666898514176788056441033840526,-408861274024059246918895538999684281899625836326241083316132,9767801⟩,⟨-1697250337493058919824986115059861184479441010227304208,21755959037733893427776450407518329962035567472539488579,55822355⟩,⟨-29237837536644445864605144615430454135840291897920,-362216288938281662502012629271255246136625398031270,2446918984⟩,⟨-34140668450179322533867099508907624836260,21061706478798586014835201801044757796222,13630349792⟩,⟨1837109061619023669084146380224,-1450183882701737752589630330688,2870647194368⟩,⟨0,0,14916320096068⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell1Block0 : fourCells 2 10653 1 0 = fast46Blocks1 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell1Block1 : fourCells 2 10653 1 1 = fast46Blocks1 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell1Block2 : fourCells 2 10653 1 2 = fast46Blocks1 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell1Block3 : fourCells 2 10653 1 3 = fast46Blocks1 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell1Block4 : fourCells 2 10653 1 4 = fast46Blocks1 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell1Block5 : fourCells 2 10653 1 5 = fast46Blocks1 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell1Block6 : fourCells 2 10653 1 6 = fast46Blocks1 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell1Block7 : fourCells 2 10653 1 7 = fast46Blocks1 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell1Block8 : fourCells 2 10653 1 8 = fast46Blocks1 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell1Block9 : fourCells 2 10653 1 9 = fast46Blocks1 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell1Block10 : fourCells 2 10653 1 10 = fast46Blocks1 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell1Block11 : fourCells 2 10653 1 11 = fast46Blocks1 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell1 : weightedShellBall 2 10653 1 = fast46Shells 1 := by
  apply shell_from_blocks 2 10653 1 fast46Blocks1 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast46Shell1Block0
  · exact fast46Shell1Block1
  · exact fast46Shell1Block2
  · exact fast46Shell1Block3
  · exact fast46Shell1Block4
  · exact fast46Shell1Block5
  · exact fast46Shell1Block6
  · exact fast46Shell1Block7
  · exact fast46Shell1Block8
  · exact fast46Shell1Block9
  · exact fast46Shell1Block10
  · exact fast46Shell1Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast46Blocks2 : Fin 12 → Ball := ![⟨-153142851638974890076955723349430705041584262603666777844274320,437953989372804469562721554716744938802786950446972854022479270,131⟩,⟨161354248861081566592877274281502676999718202448310384052183859,-162270912148777588576742331459658335875719752559612517130584215,133⟩,⟨-22120403039197738561019789389860548609989192854661655958395721,39667369685403285098669706540295124284161020061303833422949388,967⟩,⟨820139719611725727848145128862977305065801084959878877233079,-184126670021737430371694755691745247945312009767041659479262,4944⟩,⟨-6788075477140951552137355549905963519833917198454835663286,3390286155555100962629729728572091530521480635496339510012,105031⟩,⟨205829635071940043192133539745537423936489737017055091,125556117398362655104673353709288053989534004950973942,586665⟩,⟨-3714496842229148293392431675557090374865297380014,-1523997466187413872269642193773000645636482081384,27363773⟩,⟨36689093358368588031650476082694931569,441686658203531027153514041146702139986,151760962⟩,⟨-5095599197500946829126637320,-25352246579973045847938221072,33834163834⟩,⟨0,0,179640259082⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell2Block0 : fourCells 2 10653 2 0 = fast46Blocks2 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell2Block1 : fourCells 2 10653 2 1 = fast46Blocks2 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell2Block2 : fourCells 2 10653 2 2 = fast46Blocks2 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell2Block3 : fourCells 2 10653 2 3 = fast46Blocks2 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell2Block4 : fourCells 2 10653 2 4 = fast46Blocks2 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell2Block5 : fourCells 2 10653 2 5 = fast46Blocks2 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell2Block6 : fourCells 2 10653 2 6 = fast46Blocks2 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell2Block7 : fourCells 2 10653 2 7 = fast46Blocks2 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell2Block8 : fourCells 2 10653 2 8 = fast46Blocks2 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell2Block9 : fourCells 2 10653 2 9 = fast46Blocks2 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell2Block10 : fourCells 2 10653 2 10 = fast46Blocks2 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell2Block11 : fourCells 2 10653 2 11 = fast46Blocks2 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell2 : weightedShellBall 2 10653 2 = fast46Shells 2 := by
  apply shell_from_blocks 2 10653 2 fast46Blocks2 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast46Shell2Block0
  · exact fast46Shell2Block1
  · exact fast46Shell2Block2
  · exact fast46Shell2Block3
  · exact fast46Shell2Block4
  · exact fast46Shell2Block5
  · exact fast46Shell2Block6
  · exact fast46Shell2Block7
  · exact fast46Shell2Block8
  · exact fast46Shell2Block9
  · exact fast46Shell2Block10
  · exact fast46Shell2Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell3 : weightedShellBall 2 10653 3 = fast46Shells 3 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast46Blocks4 : Fin 12 → Ball := ![⟨280108044323298805607803719567078786774102678067036681704711,416350385741869160863055771337322606337419037887936674044680,76⟩,⟨2288977817705440156194845682262457533352997678227528912673,-9000396490317814234746662521579873366932281411335337570529,119⟩,⟨-559939942212331261458066948905498461176881023611957229,83830302307256564755901242431667914907654718771037982216,1283⟩,⟨2266549801676688839155596105886576246049372301598294,-1399543105441914132635542722352033006766555257472117,6834⟩,⟨-33595198446257753379274511600838908605143003848,28967961630211215666212170752309575993005063424,293999⟩,⟨4534643651238432848336555701444732581,1848152668260061198485285922154188585,1595260⟩,⟨-275238947964226403930016408,-76629806316411275923016405,378605560⟩,⟨0,0,1999581568⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell4Block0 : fourCells 2 10653 4 0 = fast46Blocks4 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell4Block1 : fourCells 2 10653 4 1 = fast46Blocks4 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell4Block2 : fourCells 2 10653 4 2 = fast46Blocks4 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell4Block3 : fourCells 2 10653 4 3 = fast46Blocks4 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell4Block4 : fourCells 2 10653 4 4 = fast46Blocks4 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell4Block5 : fourCells 2 10653 4 5 = fast46Blocks4 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell4Block6 : fourCells 2 10653 4 6 = fast46Blocks4 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell4Block7 : fourCells 2 10653 4 7 = fast46Blocks4 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell4Block8 : fourCells 2 10653 4 8 = fast46Blocks4 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell4Block9 : fourCells 2 10653 4 9 = fast46Blocks4 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell4Block10 : fourCells 2 10653 4 10 = fast46Blocks4 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell4Block11 : fourCells 2 10653 4 11 = fast46Blocks4 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell4 : weightedShellBall 2 10653 4 = fast46Shells 4 := by
  apply shell_from_blocks 2 10653 4 fast46Blocks4 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast46Shell4Block0
  · exact fast46Shell4Block1
  · exact fast46Shell4Block2
  · exact fast46Shell4Block3
  · exact fast46Shell4Block4
  · exact fast46Shell4Block5
  · exact fast46Shell4Block6
  · exact fast46Shell4Block7
  · exact fast46Shell4Block8
  · exact fast46Shell4Block9
  · exact fast46Shell4Block10
  · exact fast46Shell4Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast46Blocks5 : Fin 12 → Ball := ![⟨12848153688135756913924573969303922265294182994097901689226,12678511158395131105194926449675854791657777590128083900097,77⟩,⟨7751010112540100755981229909726075802974091414843599747,-66058721447273435409548824227117440579584128099852369910,124⟩,⟨11628544418631643008422046297458589717748573191709097,123503619591166570938128731214931375399040782030894462,1576⟩,⟨138082903083416680184563646431913084042297123931,-98269340833760574622549689239993979423912843961,8453⟩,⟨-88508793254271281562912516271538462690471,84028119096060945318113367216790210179488,541589⟩,⟨23644803543851499751425735523,8794825160774295381377070878,2901435⟩,⟨-2669744206004653,-678263060833372,1581636239⟩,⟨0,0,970944856⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell5Block0 : fourCells 2 10653 5 0 = fast46Blocks5 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell5Block1 : fourCells 2 10653 5 1 = fast46Blocks5 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell5Block2 : fourCells 2 10653 5 2 = fast46Blocks5 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell5Block3 : fourCells 2 10653 5 3 = fast46Blocks5 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell5Block4 : fourCells 2 10653 5 4 = fast46Blocks5 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell5Block5 : fourCells 2 10653 5 5 = fast46Blocks5 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell5Block6 : fourCells 2 10653 5 6 = fast46Blocks5 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell5Block7 : fourCells 2 10653 5 7 = fast46Blocks5 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell5Block8 : fourCells 2 10653 5 8 = fast46Blocks5 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell5Block9 : fourCells 2 10653 5 9 = fast46Blocks5 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell5Block10 : fourCells 2 10653 5 10 = fast46Blocks5 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell5Block11 : fourCells 2 10653 5 11 = fast46Blocks5 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell5 : weightedShellBall 2 10653 5 = fast46Shells 5 := by
  apply shell_from_blocks 2 10653 5 fast46Blocks5 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast46Shell5Block0
  · exact fast46Shell5Block1
  · exact fast46Shell5Block2
  · exact fast46Shell5Block3
  · exact fast46Shell5Block4
  · exact fast46Shell5Block5
  · exact fast46Shell5Block6
  · exact fast46Shell5Block7
  · exact fast46Shell5Block8
  · exact fast46Shell5Block9
  · exact fast46Shell5Block10
  · exact fast46Shell5Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell6 : weightedShellBall 2 10653 6 = fast46Shells 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell7 : weightedShellBall 2 10653 7 = fast46Shells 7 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast46Blocks8 : Fin 12 → Ball := ![⟨823020185677535631230292608969982167308513409007716797,424885347874599714755189872326869825184935864409221957,82⟩,⟨-2448411972567026794961507493833895032054634978903,-29329378118838700549840171418740722009274548063028,142⟩,⟨117303231962910012417874514821435678173190065,475864992189146443139239732244807441440163518,3382⟩,⟨40891351215585208307726328297150784,-35425697982055796515274867484136715,18382⟩,⟨-2131798343230389150307644,2328060400768930851775659,4068460⟩,⟨0,0,21031264⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell8Block0 : fourCells 2 10653 8 0 = fast46Blocks8 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell8Block1 : fourCells 2 10653 8 1 = fast46Blocks8 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell8Block2 : fourCells 2 10653 8 2 = fast46Blocks8 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell8Block3 : fourCells 2 10653 8 3 = fast46Blocks8 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell8Block4 : fourCells 2 10653 8 4 = fast46Blocks8 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell8Block5 : fourCells 2 10653 8 5 = fast46Blocks8 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell8Block6 : fourCells 2 10653 8 6 = fast46Blocks8 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell8Block7 : fourCells 2 10653 8 7 = fast46Blocks8 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell8Block8 : fourCells 2 10653 8 8 = fast46Blocks8 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell8Block9 : fourCells 2 10653 8 9 = fast46Blocks8 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell8Block10 : fourCells 2 10653 8 10 = fast46Blocks8 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell8Block11 : fourCells 2 10653 8 11 = fast46Blocks8 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell8 : weightedShellBall 2 10653 8 = fast46Shells 8 := by
  apply shell_from_blocks 2 10653 8 fast46Blocks8 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast46Shell8Block0
  · exact fast46Shell8Block1
  · exact fast46Shell8Block2
  · exact fast46Shell8Block3
  · exact fast46Shell8Block4
  · exact fast46Shell8Block5
  · exact fast46Shell8Block6
  · exact fast46Shell8Block7
  · exact fast46Shell8Block8
  · exact fast46Shell8Block9
  · exact fast46Shell8Block10
  · exact fast46Shell8Block11

private def fast46Blocks9 : Fin 12 → Ball := ![⟨32338501801875899797636428932238725670667081782410713,14464312714264474157571626394763662256415014414432490,84⟩,⟨-27856728440325934690932721726998766642097023967,-231547273436843050352487488975211190148050720162,154⟩,⟨214122427383528943161881613925056775382753,778563573660188945738265382391443116271174,4523⟩,⟨2871376282515657835460690378933,-2575525186480350395499487544138,24612⟩,⟨-6483811799365713473,7263444441838984412,8267469⟩,⟨0,0,26696415⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell9Block0 : fourCells 2 10653 9 0 = fast46Blocks9 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell9Block1 : fourCells 2 10653 9 1 = fast46Blocks9 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell9Block2 : fourCells 2 10653 9 2 = fast46Blocks9 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell9Block3 : fourCells 2 10653 9 3 = fast46Blocks9 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell9Block4 : fourCells 2 10653 9 4 = fast46Blocks9 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell9Block5 : fourCells 2 10653 9 5 = fast46Blocks9 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell9Block6 : fourCells 2 10653 9 6 = fast46Blocks9 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell9Block7 : fourCells 2 10653 9 7 = fast46Blocks9 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell9Block8 : fourCells 2 10653 9 8 = fast46Blocks9 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell9Block9 : fourCells 2 10653 9 9 = fast46Blocks9 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell9Block10 : fourCells 2 10653 9 10 = fast46Blocks9 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell9Block11 : fourCells 2 10653 9 11 = fast46Blocks9 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell9 : weightedShellBall 2 10653 9 = fast46Shells 9 := by
  apply shell_from_blocks 2 10653 9 fast46Blocks9 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast46Shell9Block0
  · exact fast46Shell9Block1
  · exact fast46Shell9Block2
  · exact fast46Shell9Block3
  · exact fast46Shell9Block4
  · exact fast46Shell9Block5
  · exact fast46Shell9Block6
  · exact fast46Shell9Block7
  · exact fast46Shell9Block8
  · exact fast46Shell9Block9
  · exact fast46Shell9Block10
  · exact fast46Shell9Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast46Blocks10 : Fin 12 → Ball := ![⟨1274820398682071349000057303923940679631785387573179,503284940714833754583173511711890578890656609780820,87⟩,⟨-277288582466489389046694821722247844633297346,-1851871583121871559845749624058702116868425573,160⟩,⟨384996125173002313747505429843547262869,1292268575705044790306859416531706500737,6128⟩,⟨204924221822744992959433713,-188930530799147471601856717,33336⟩,⟨-20037300042298,22906860256481,17002120⟩,⟨0,0,12764028⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell10Block0 : fourCells 2 10653 10 0 = fast46Blocks10 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell10Block1 : fourCells 2 10653 10 1 = fast46Blocks10 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell10Block2 : fourCells 2 10653 10 2 = fast46Blocks10 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell10Block3 : fourCells 2 10653 10 3 = fast46Blocks10 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell10Block4 : fourCells 2 10653 10 4 = fast46Blocks10 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell10Block5 : fourCells 2 10653 10 5 = fast46Blocks10 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell10Block6 : fourCells 2 10653 10 6 = fast46Blocks10 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell10Block7 : fourCells 2 10653 10 7 = fast46Blocks10 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell10Block8 : fourCells 2 10653 10 8 = fast46Blocks10 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell10Block9 : fourCells 2 10653 10 9 = fast46Blocks10 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell10Block10 : fourCells 2 10653 10 10 = fast46Blocks10 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell10Block11 : fourCells 2 10653 10 11 = fast46Blocks10 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell10 : weightedShellBall 2 10653 10 = fast46Shells 10 := by
  apply shell_from_blocks 2 10653 10 fast46Blocks10 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast46Shell10Block0
  · exact fast46Shell10Block1
  · exact fast46Shell10Block2
  · exact fast46Shell10Block3
  · exact fast46Shell10Block4
  · exact fast46Shell10Block5
  · exact fast46Shell10Block6
  · exact fast46Shell10Block7
  · exact fast46Shell10Block8
  · exact fast46Shell10Block9
  · exact fast46Shell10Block10
  · exact fast46Shell10Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell11 : weightedShellBall 2 10653 11 = fast46Shells 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell12 : weightedShellBall 2 10653 12 = fast46Shells 12 := by decide +kernel

private def fast46Blocks13 : Fin 12 → Ball := ![⟨80354851349171325481731329375043341078584797261,23491145796479478340653464107227389074320355124,97⟩,⟨-211840202308653055770372139961343405245,-1004891008676304267394465749713011158643,202⟩,⟨2175284833549045779075521760029,6291565251184778070905207486389,16162⟩,⟨79779625503768,-77807719861174,87243⟩,⟨0,0,46109694⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell13Block0 : fourCells 2 10653 13 0 = fast46Blocks13 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell13Block1 : fourCells 2 10653 13 1 = fast46Blocks13 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell13Block2 : fourCells 2 10653 13 2 = fast46Blocks13 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell13Block3 : fourCells 2 10653 13 3 = fast46Blocks13 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell13Block4 : fourCells 2 10653 13 4 = fast46Blocks13 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell13Block5 : fourCells 2 10653 13 5 = fast46Blocks13 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell13Block6 : fourCells 2 10653 13 6 = fast46Blocks13 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell13Block7 : fourCells 2 10653 13 7 = fast46Blocks13 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell13Block8 : fourCells 2 10653 13 8 = fast46Blocks13 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell13Block9 : fourCells 2 10653 13 9 = fast46Blocks13 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell13Block10 : fourCells 2 10653 13 10 = fast46Blocks13 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell13Block11 : fourCells 2 10653 13 11 = fast46Blocks13 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell13 : weightedShellBall 2 10653 13 = fast46Shells 13 := by
  apply shell_from_blocks 2 10653 13 fast46Blocks13 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast46Shell13Block0
  · exact fast46Shell13Block1
  · exact fast46Shell13Block2
  · exact fast46Shell13Block3
  · exact fast46Shell13Block4
  · exact fast46Shell13Block5
  · exact fast46Shell13Block6
  · exact fast46Shell13Block7
  · exact fast46Shell13Block8
  · exact fast46Shell13Block9
  · exact fast46Shell13Block10
  · exact fast46Shell13Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell14 : weightedShellBall 2 10653 14 = fast46Shells 14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell15 : weightedShellBall 2 10653 15 = fast46Shells 15 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast46Blocks16 : Fin 12 → Ball := ![⟨5274618246267252373146828920877622549116310,1224994575166212729608688433858522511461946,114⟩,⟨-144419367857225908873175768419284,-580045639465158978412207378760624,273⟩,⟨12269443293864050053501,32646925930511366924335,45213⟩,⟨0,0,240867⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell16Block0 : fourCells 2 10653 16 0 = fast46Blocks16 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell16Block1 : fourCells 2 10653 16 1 = fast46Blocks16 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell16Block2 : fourCells 2 10653 16 2 = fast46Blocks16 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell16Block3 : fourCells 2 10653 16 3 = fast46Blocks16 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell16Block4 : fourCells 2 10653 16 4 = fast46Blocks16 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell16Block5 : fourCells 2 10653 16 5 = fast46Blocks16 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell16Block6 : fourCells 2 10653 16 6 = fast46Blocks16 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell16Block7 : fourCells 2 10653 16 7 = fast46Blocks16 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell16Block8 : fourCells 2 10653 16 8 = fast46Blocks16 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell16Block9 : fourCells 2 10653 16 9 = fast46Blocks16 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell16Block10 : fourCells 2 10653 16 10 = fast46Blocks16 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell16Block11 : fourCells 2 10653 16 11 = fast46Blocks16 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell16 : weightedShellBall 2 10653 16 = fast46Shells 16 := by
  apply shell_from_blocks 2 10653 16 fast46Blocks16 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast46Shell16Block0
  · exact fast46Shell16Block1
  · exact fast46Shell16Block2
  · exact fast46Shell16Block3
  · exact fast46Shell16Block4
  · exact fast46Shell16Block5
  · exact fast46Shell16Block6
  · exact fast46Shell16Block7
  · exact fast46Shell16Block8
  · exact fast46Shell16Block9
  · exact fast46Shell16Block10
  · exact fast46Shell16Block11

private def fast46Blocks17 : Fin 12 → Ball := ![⟨214375669524216522607938016314589615850092,46596465882545484119906822708392682332768,121⟩,⟨-1261769639630574319221092319721,-4877143477931716759366913330802,305⟩,⟨21892241409607425251,57083568336653082974,64277⟩,⟨0,0,340766⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell17Block0 : fourCells 2 10653 17 0 = fast46Blocks17 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell17Block1 : fourCells 2 10653 17 1 = fast46Blocks17 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell17Block2 : fourCells 2 10653 17 2 = fast46Blocks17 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell17Block3 : fourCells 2 10653 17 3 = fast46Blocks17 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell17Block4 : fourCells 2 10653 17 4 = fast46Blocks17 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell17Block5 : fourCells 2 10653 17 5 = fast46Blocks17 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell17Block6 : fourCells 2 10653 17 6 = fast46Blocks17 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell17Block7 : fourCells 2 10653 17 7 = fast46Blocks17 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell17Block8 : fourCells 2 10653 17 8 = fast46Blocks17 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell17Block9 : fourCells 2 10653 17 9 = fast46Blocks17 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell17Block10 : fourCells 2 10653 17 10 = fast46Blocks17 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell17Block11 : fourCells 2 10653 17 11 = fast46Blocks17 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell17 : weightedShellBall 2 10653 17 = fast46Shells 17 := by
  apply shell_from_blocks 2 10653 17 fast46Blocks17 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast46Shell17Block0
  · exact fast46Shell17Block1
  · exact fast46Shell17Block2
  · exact fast46Shell17Block3
  · exact fast46Shell17Block4
  · exact fast46Shell17Block5
  · exact fast46Shell17Block6
  · exact fast46Shell17Block7
  · exact fast46Shell17Block8
  · exact fast46Shell17Block9
  · exact fast46Shell17Block10
  · exact fast46Shell17Block11

private def fast46Blocks18 : Fin 12 → Ball := ![⟨8740882118672770118545251738038631162122,1785497627303835683389055211248088082620,130⟩,⟨-11007434295111901818659702982,-41170554786150853599941884615,345⟩,⟨39117068570546313,100208822694519494,91717⟩,⟨0,0,299088⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell18Block0 : fourCells 2 10653 18 0 = fast46Blocks18 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell18Block1 : fourCells 2 10653 18 1 = fast46Blocks18 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell18Block2 : fourCells 2 10653 18 2 = fast46Blocks18 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell18Block3 : fourCells 2 10653 18 3 = fast46Blocks18 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell18Block4 : fourCells 2 10653 18 4 = fast46Blocks18 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell18Block5 : fourCells 2 10653 18 5 = fast46Blocks18 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell18Block6 : fourCells 2 10653 18 6 = fast46Blocks18 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell18Block7 : fourCells 2 10653 18 7 = fast46Blocks18 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell18Block8 : fourCells 2 10653 18 8 = fast46Blocks18 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell18Block9 : fourCells 2 10653 18 9 = fast46Blocks18 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell18Block10 : fourCells 2 10653 18 10 = fast46Blocks18 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell18Block11 : fourCells 2 10653 18 11 = fast46Blocks18 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell18 : weightedShellBall 2 10653 18 = fast46Shells 18 := by
  apply shell_from_blocks 2 10653 18 fast46Blocks18 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast46Shell18Block0
  · exact fast46Shell18Block1
  · exact fast46Shell18Block2
  · exact fast46Shell18Block3
  · exact fast46Shell18Block4
  · exact fast46Shell18Block5
  · exact fast46Shell18Block6
  · exact fast46Shell18Block7
  · exact fast46Shell18Block8
  · exact fast46Shell18Block9
  · exact fast46Shell18Block10
  · exact fast46Shell18Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell19 : weightedShellBall 2 10653 19 = fast46Shells 19 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast46Blocks20 : Fin 12 → Ball := ![⟨14656257894809368497084793211234722558,2672062136805353803080574416470025544,154⟩,⟨-836021472386753020720045,-2963874121215766883269198,443⟩,⟨125419387334,311983419426,188414⟩,⟨0,0,133168⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell20Block0 : fourCells 2 10653 20 0 = fast46Blocks20 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell20Block1 : fourCells 2 10653 20 1 = fast46Blocks20 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell20Block2 : fourCells 2 10653 20 2 = fast46Blocks20 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell20Block3 : fourCells 2 10653 20 3 = fast46Blocks20 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell20Block4 : fourCells 2 10653 20 4 = fast46Blocks20 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell20Block5 : fourCells 2 10653 20 5 = fast46Blocks20 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell20Block6 : fourCells 2 10653 20 6 = fast46Blocks20 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell20Block7 : fourCells 2 10653 20 7 = fast46Blocks20 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell20Block8 : fourCells 2 10653 20 8 = fast46Blocks20 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell20Block9 : fourCells 2 10653 20 9 = fast46Blocks20 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell20Block10 : fourCells 2 10653 20 10 = fast46Blocks20 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell20Block11 : fourCells 2 10653 20 11 = fast46Blocks20 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell20 : weightedShellBall 2 10653 20 = fast46Shells 20 := by
  apply shell_from_blocks 2 10653 20 fast46Blocks20 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast46Shell20Block0
  · exact fast46Shell20Block1
  · exact fast46Shell20Block2
  · exact fast46Shell20Block3
  · exact fast46Shell20Block4
  · exact fast46Shell20Block5
  · exact fast46Shell20Block6
  · exact fast46Shell20Block7
  · exact fast46Shell20Block8
  · exact fast46Shell20Block9
  · exact fast46Shell20Block10
  · exact fast46Shell20Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell21 : weightedShellBall 2 10653 21 = fast46Shells 21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell22 : weightedShellBall 2 10653 22 = fast46Shells 22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell23 : weightedShellBall 2 10653 23 = fast46Shells 23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell24 : weightedShellBall 2 10653 24 = fast46Shells 24 := by decide +kernel

private def fast46Blocks25 : Fin 12 → Ball := ![⟨1755658391546252173791687447932,252300899377404866951044666630,263⟩,⟨-42090374289384,-136412318831918,903⟩,⟨0,0,682475⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell25Block0 : fourCells 2 10653 25 0 = fast46Blocks25 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell25Block1 : fourCells 2 10653 25 1 = fast46Blocks25 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell25Block2 : fourCells 2 10653 25 2 = fast46Blocks25 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell25Block3 : fourCells 2 10653 25 3 = fast46Blocks25 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell25Block4 : fourCells 2 10653 25 4 = fast46Blocks25 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell25Block5 : fourCells 2 10653 25 5 = fast46Blocks25 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell25Block6 : fourCells 2 10653 25 6 = fast46Blocks25 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell25Block7 : fourCells 2 10653 25 7 = fast46Blocks25 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell25Block8 : fourCells 2 10653 25 8 = fast46Blocks25 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell25Block9 : fourCells 2 10653 25 9 = fast46Blocks25 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell25Block10 : fourCells 2 10653 25 10 = fast46Blocks25 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell25Block11 : fourCells 2 10653 25 11 = fast46Blocks25 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell25 : weightedShellBall 2 10653 25 = fast46Shells 25 := by
  apply shell_from_blocks 2 10653 25 fast46Blocks25 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast46Shell25Block0
  · exact fast46Shell25Block1
  · exact fast46Shell25Block2
  · exact fast46Shell25Block3
  · exact fast46Shell25Block4
  · exact fast46Shell25Block5
  · exact fast46Shell25Block6
  · exact fast46Shell25Block7
  · exact fast46Shell25Block8
  · exact fast46Shell25Block9
  · exact fast46Shell25Block10
  · exact fast46Shell25Block11

private def fast46Blocks26 : Fin 12 → Ball := ![⟨72860963152686328510119502964,10045207712989259242462343749,300⟩,⟨-367386820957,-1175158445689,1054⟩,⟨0,0,449291⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell26Block0 : fourCells 2 10653 26 0 = fast46Blocks26 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell26Block1 : fourCells 2 10653 26 1 = fast46Blocks26 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell26Block2 : fourCells 2 10653 26 2 = fast46Blocks26 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell26Block3 : fourCells 2 10653 26 3 = fast46Blocks26 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell26Block4 : fourCells 2 10653 26 4 = fast46Blocks26 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell26Block5 : fourCells 2 10653 26 5 = fast46Blocks26 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell26Block6 : fourCells 2 10653 26 6 = fast46Blocks26 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell26Block7 : fourCells 2 10653 26 7 = fast46Blocks26 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell26Block8 : fourCells 2 10653 26 8 = fast46Blocks26 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell26Block9 : fourCells 2 10653 26 9 = fast46Blocks26 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell26Block10 : fourCells 2 10653 26 10 = fast46Blocks26 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell26Block11 : fourCells 2 10653 26 11 = fast46Blocks26 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell26 : weightedShellBall 2 10653 26 = fast46Shells 26 := by
  apply shell_from_blocks 2 10653 26 fast46Blocks26 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast46Shell26Block0
  · exact fast46Shell26Block1
  · exact fast46Shell26Block2
  · exact fast46Shell26Block3
  · exact fast46Shell26Block4
  · exact fast46Shell26Block5
  · exact fast46Shell26Block6
  · exact fast46Shell26Block7
  · exact fast46Shell26Block8
  · exact fast46Shell26Block9
  · exact fast46Shell26Block10
  · exact fast46Shell26Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell27 : weightedShellBall 2 10653 27 = fast46Shells 27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell28 : weightedShellBall 2 10653 28 = fast46Shells 28 := by decide +kernel

private def fast46Blocks29 : Fin 12 → Ball := ![⟨5253255900059708805060970,645563196936462669621173,452⟩,⟨-245116,-758441,1698⟩,⟨0,0,518163⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell29Block0 : fourCells 2 10653 29 0 = fast46Blocks29 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell29Block1 : fourCells 2 10653 29 1 = fast46Blocks29 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell29Block2 : fourCells 2 10653 29 2 = fast46Blocks29 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell29Block3 : fourCells 2 10653 29 3 = fast46Blocks29 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell29Block4 : fourCells 2 10653 29 4 = fast46Blocks29 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell29Block5 : fourCells 2 10653 29 5 = fast46Blocks29 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell29Block6 : fourCells 2 10653 29 6 = fast46Blocks29 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell29Block7 : fourCells 2 10653 29 7 = fast46Blocks29 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell29Block8 : fourCells 2 10653 29 8 = fast46Blocks29 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell29Block9 : fourCells 2 10653 29 9 = fast46Blocks29 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell29Block10 : fourCells 2 10653 29 10 = fast46Blocks29 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell29Block11 : fourCells 2 10653 29 11 = fast46Blocks29 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell29 : weightedShellBall 2 10653 29 = fast46Shells 29 := by
  apply shell_from_blocks 2 10653 29 fast46Blocks29 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast46Shell29Block0
  · exact fast46Shell29Block1
  · exact fast46Shell29Block2
  · exact fast46Shell29Block3
  · exact fast46Shell29Block4
  · exact fast46Shell29Block5
  · exact fast46Shell29Block6
  · exact fast46Shell29Block7
  · exact fast46Shell29Block8
  · exact fast46Shell29Block9
  · exact fast46Shell29Block10
  · exact fast46Shell29Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell30 : weightedShellBall 2 10653 30 = fast46Shells 30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell31 : weightedShellBall 2 10653 31 = fast46Shells 31 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast46Blocks32 : Fin 12 → Ball := ![⟨382987479744560808311,42451844952506594405,714⟩,⟨0,0,2790⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell32Block0 : fourCells 2 10653 32 0 = fast46Blocks32 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell32Block1 : fourCells 2 10653 32 1 = fast46Blocks32 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell32Block2 : fourCells 2 10653 32 2 = fast46Blocks32 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell32Block3 : fourCells 2 10653 32 3 = fast46Blocks32 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell32Block4 : fourCells 2 10653 32 4 = fast46Blocks32 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell32Block5 : fourCells 2 10653 32 5 = fast46Blocks32 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell32Block6 : fourCells 2 10653 32 6 = fast46Blocks32 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell32Block7 : fourCells 2 10653 32 7 = fast46Blocks32 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell32Block8 : fourCells 2 10653 32 8 = fast46Blocks32 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell32Block9 : fourCells 2 10653 32 9 = fast46Blocks32 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell32Block10 : fourCells 2 10653 32 10 = fast46Blocks32 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell32Block11 : fourCells 2 10653 32 11 = fast46Blocks32 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell32 : weightedShellBall 2 10653 32 = fast46Shells 32 := by
  apply shell_from_blocks 2 10653 32 fast46Blocks32 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast46Shell32Block0
  · exact fast46Shell32Block1
  · exact fast46Shell32Block2
  · exact fast46Shell32Block3
  · exact fast46Shell32Block4
  · exact fast46Shell32Block5
  · exact fast46Shell32Block6
  · exact fast46Shell32Block7
  · exact fast46Shell32Block8
  · exact fast46Shell32Block9
  · exact fast46Shell32Block10
  · exact fast46Shell32Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell33 : weightedShellBall 2 10653 33 = fast46Shells 33 := by decide +kernel

private def fast46Blocks34 : Fin 12 → Ball := ![⟨671854469487444171,69903327158616709,985⟩,⟨0,0,3918⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell34Block0 : fourCells 2 10653 34 0 = fast46Blocks34 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell34Block1 : fourCells 2 10653 34 1 = fast46Blocks34 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell34Block2 : fourCells 2 10653 34 2 = fast46Blocks34 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell34Block3 : fourCells 2 10653 34 3 = fast46Blocks34 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell34Block4 : fourCells 2 10653 34 4 = fast46Blocks34 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell34Block5 : fourCells 2 10653 34 5 = fast46Blocks34 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell34Block6 : fourCells 2 10653 34 6 = fast46Blocks34 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell34Block7 : fourCells 2 10653 34 7 = fast46Blocks34 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell34Block8 : fourCells 2 10653 34 8 = fast46Blocks34 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell34Block9 : fourCells 2 10653 34 9 = fast46Blocks34 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell34Block10 : fourCells 2 10653 34 10 = fast46Blocks34 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell34Block11 : fourCells 2 10653 34 11 = fast46Blocks34 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell34 : weightedShellBall 2 10653 34 = fast46Shells 34 := by
  apply shell_from_blocks 2 10653 34 fast46Blocks34 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast46Shell34Block0
  · exact fast46Shell34Block1
  · exact fast46Shell34Block2
  · exact fast46Shell34Block3
  · exact fast46Shell34Block4
  · exact fast46Shell34Block5
  · exact fast46Shell34Block6
  · exact fast46Shell34Block7
  · exact fast46Shell34Block8
  · exact fast46Shell34Block9
  · exact fast46Shell34Block10
  · exact fast46Shell34Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell35 : weightedShellBall 2 10653 35 = fast46Shells 35 := by decide +kernel

private def fast46Blocks36 : Fin 12 → Ball := ![⟨1182854885943351,115958018622703,1374⟩,⟨0,0,3145⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell36Block0 : fourCells 2 10653 36 0 = fast46Blocks36 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell36Block1 : fourCells 2 10653 36 1 = fast46Blocks36 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell36Block2 : fourCells 2 10653 36 2 = fast46Blocks36 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell36Block3 : fourCells 2 10653 36 3 = fast46Blocks36 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell36Block4 : fourCells 2 10653 36 4 = fast46Blocks36 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell36Block5 : fourCells 2 10653 36 5 = fast46Blocks36 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell36Block6 : fourCells 2 10653 36 6 = fast46Blocks36 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell36Block7 : fourCells 2 10653 36 7 = fast46Blocks36 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell36Block8 : fourCells 2 10653 36 8 = fast46Blocks36 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell36Block9 : fourCells 2 10653 36 9 = fast46Blocks36 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell36Block10 : fourCells 2 10653 36 10 = fast46Blocks36 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell36Block11 : fourCells 2 10653 36 11 = fast46Blocks36 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell36 : weightedShellBall 2 10653 36 = fast46Shells 36 := by
  apply shell_from_blocks 2 10653 36 fast46Blocks36 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast46Shell36Block0
  · exact fast46Shell36Block1
  · exact fast46Shell36Block2
  · exact fast46Shell36Block3
  · exact fast46Shell36Block4
  · exact fast46Shell36Block5
  · exact fast46Shell36Block6
  · exact fast46Shell36Block7
  · exact fast46Shell36Block8
  · exact fast46Shell36Block9
  · exact fast46Shell36Block10
  · exact fast46Shell36Block11

private def fast46Blocks37 : Fin 12 → Ball := ![⟨49692786780522,4734682340666,1629⟩,⟨0,0,2200⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell37Block0 : fourCells 2 10653 37 0 = fast46Blocks37 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell37Block1 : fourCells 2 10653 37 1 = fast46Blocks37 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell37Block2 : fourCells 2 10653 37 2 = fast46Blocks37 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell37Block3 : fourCells 2 10653 37 3 = fast46Blocks37 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell37Block4 : fourCells 2 10653 37 4 = fast46Blocks37 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell37Block5 : fourCells 2 10653 37 5 = fast46Blocks37 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell37Block6 : fourCells 2 10653 37 6 = fast46Blocks37 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell37Block7 : fourCells 2 10653 37 7 = fast46Blocks37 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell37Block8 : fourCells 2 10653 37 8 = fast46Blocks37 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell37Block9 : fourCells 2 10653 37 9 = fast46Blocks37 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell37Block10 : fourCells 2 10653 37 10 = fast46Blocks37 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell37Block11 : fourCells 2 10653 37 11 = fast46Blocks37 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell37 : weightedShellBall 2 10653 37 = fast46Shells 37 := by
  apply shell_from_blocks 2 10653 37 fast46Blocks37 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast46Shell37Block0
  · exact fast46Shell37Block1
  · exact fast46Shell37Block2
  · exact fast46Shell37Block3
  · exact fast46Shell37Block4
  · exact fast46Shell37Block5
  · exact fast46Shell37Block6
  · exact fast46Shell37Block7
  · exact fast46Shell37Block8
  · exact fast46Shell37Block9
  · exact fast46Shell37Block10
  · exact fast46Shell37Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell38 : weightedShellBall 2 10653 38 = fast46Shells 38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell39 : weightedShellBall 2 10653 39 = fast46Shells 39 := by decide +kernel

private def fast46Blocks40 : Fin 12 → Ball := ![⟨3700805059,325207791,2741⟩,⟨0,0,1287⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell40Block0 : fourCells 2 10653 40 0 = fast46Blocks40 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell40Block1 : fourCells 2 10653 40 1 = fast46Blocks40 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell40Block2 : fourCells 2 10653 40 2 = fast46Blocks40 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell40Block3 : fourCells 2 10653 40 3 = fast46Blocks40 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell40Block4 : fourCells 2 10653 40 4 = fast46Blocks40 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell40Block5 : fourCells 2 10653 40 5 = fast46Blocks40 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell40Block6 : fourCells 2 10653 40 6 = fast46Blocks40 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell40Block7 : fourCells 2 10653 40 7 = fast46Blocks40 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell40Block8 : fourCells 2 10653 40 8 = fast46Blocks40 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell40Block9 : fourCells 2 10653 40 9 = fast46Blocks40 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell40Block10 : fourCells 2 10653 40 10 = fast46Blocks40 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell40Block11 : fourCells 2 10653 40 11 = fast46Blocks40 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell40 : weightedShellBall 2 10653 40 = fast46Shells 40 := by
  apply shell_from_blocks 2 10653 40 fast46Blocks40 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast46Shell40Block0
  · exact fast46Shell40Block1
  · exact fast46Shell40Block2
  · exact fast46Shell40Block3
  · exact fast46Shell40Block4
  · exact fast46Shell40Block5
  · exact fast46Shell40Block6
  · exact fast46Shell40Block7
  · exact fast46Shell40Block8
  · exact fast46Shell40Block9
  · exact fast46Shell40Block10
  · exact fast46Shell40Block11

private def fast46Blocks41 : Fin 12 → Ball := ![⟨155913380,13354887,3269⟩,⟨0,0,2449⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell41Block0 : fourCells 2 10653 41 0 = fast46Blocks41 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell41Block1 : fourCells 2 10653 41 1 = fast46Blocks41 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell41Block2 : fourCells 2 10653 41 2 = fast46Blocks41 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell41Block3 : fourCells 2 10653 41 3 = fast46Blocks41 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell41Block4 : fourCells 2 10653 41 4 = fast46Blocks41 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell41Block5 : fourCells 2 10653 41 5 = fast46Blocks41 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell41Block6 : fourCells 2 10653 41 6 = fast46Blocks41 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell41Block7 : fourCells 2 10653 41 7 = fast46Blocks41 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell41Block8 : fourCells 2 10653 41 8 = fast46Blocks41 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell41Block9 : fourCells 2 10653 41 9 = fast46Blocks41 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell41Block10 : fourCells 2 10653 41 10 = fast46Blocks41 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell41Block11 : fourCells 2 10653 41 11 = fast46Blocks41 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell41 : weightedShellBall 2 10653 41 = fast46Shells 41 := by
  apply shell_from_blocks 2 10653 41 fast46Blocks41 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast46Shell41Block0
  · exact fast46Shell41Block1
  · exact fast46Shell41Block2
  · exact fast46Shell41Block3
  · exact fast46Shell41Block4
  · exact fast46Shell41Block5
  · exact fast46Shell41Block6
  · exact fast46Shell41Block7
  · exact fast46Shell41Block8
  · exact fast46Shell41Block9
  · exact fast46Shell41Block10
  · exact fast46Shell41Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell42 : weightedShellBall 2 10653 42 = fast46Shells 42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell43 : weightedShellBall 2 10653 43 = fast46Shells 43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell44 : weightedShellBall 2 10653 44 = fast46Shells 44 := by decide +kernel

private def fast46Blocks45 : Fin 12 → Ball := ![⟨442,19,6717⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell45Block0 : fourCells 2 10653 45 0 = fast46Blocks45 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell45Block1 : fourCells 2 10653 45 1 = fast46Blocks45 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell45Block2 : fourCells 2 10653 45 2 = fast46Blocks45 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell45Block3 : fourCells 2 10653 45 3 = fast46Blocks45 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell45Block4 : fourCells 2 10653 45 4 = fast46Blocks45 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell45Block5 : fourCells 2 10653 45 5 = fast46Blocks45 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell45Block6 : fourCells 2 10653 45 6 = fast46Blocks45 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell45Block7 : fourCells 2 10653 45 7 = fast46Blocks45 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell45Block8 : fourCells 2 10653 45 8 = fast46Blocks45 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell45Block9 : fourCells 2 10653 45 9 = fast46Blocks45 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell45Block10 : fourCells 2 10653 45 10 = fast46Blocks45 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell45Block11 : fourCells 2 10653 45 11 = fast46Blocks45 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell45 : weightedShellBall 2 10653 45 = fast46Shells 45 := by
  apply shell_from_blocks 2 10653 45 fast46Blocks45 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast46Shell45Block0
  · exact fast46Shell45Block1
  · exact fast46Shell45Block2
  · exact fast46Shell45Block3
  · exact fast46Shell45Block4
  · exact fast46Shell45Block5
  · exact fast46Shell45Block6
  · exact fast46Shell45Block7
  · exact fast46Shell45Block8
  · exact fast46Shell45Block9
  · exact fast46Shell45Block10
  · exact fast46Shell45Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell46 : weightedShellBall 2 10653 46 = fast46Shells 46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell47 : weightedShellBall 2 10653 47 = fast46Shells 47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell48 : weightedShellBall 2 10653 48 = fast46Shells 48 := by decide +kernel

private def fast46Blocks49 : Fin 12 → Ball := ![⟨0,0,8856⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell49Block0 : fourCells 2 10653 49 0 = fast46Blocks49 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell49Block1 : fourCells 2 10653 49 1 = fast46Blocks49 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell49Block2 : fourCells 2 10653 49 2 = fast46Blocks49 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell49Block3 : fourCells 2 10653 49 3 = fast46Blocks49 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell49Block4 : fourCells 2 10653 49 4 = fast46Blocks49 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell49Block5 : fourCells 2 10653 49 5 = fast46Blocks49 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell49Block6 : fourCells 2 10653 49 6 = fast46Blocks49 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell49Block7 : fourCells 2 10653 49 7 = fast46Blocks49 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell49Block8 : fourCells 2 10653 49 8 = fast46Blocks49 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell49Block9 : fourCells 2 10653 49 9 = fast46Blocks49 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell49Block10 : fourCells 2 10653 49 10 = fast46Blocks49 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell49Block11 : fourCells 2 10653 49 11 = fast46Blocks49 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell49 : weightedShellBall 2 10653 49 = fast46Shells 49 := by
  apply shell_from_blocks 2 10653 49 fast46Blocks49 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast46Shell49Block0
  · exact fast46Shell49Block1
  · exact fast46Shell49Block2
  · exact fast46Shell49Block3
  · exact fast46Shell49Block4
  · exact fast46Shell49Block5
  · exact fast46Shell49Block6
  · exact fast46Shell49Block7
  · exact fast46Shell49Block8
  · exact fast46Shell49Block9
  · exact fast46Shell49Block10
  · exact fast46Shell49Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast46Blocks50 : Fin 12 → Ball := ![⟨0,0,9574⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell50Block0 : fourCells 2 10653 50 0 = fast46Blocks50 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell50Block1 : fourCells 2 10653 50 1 = fast46Blocks50 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell50Block2 : fourCells 2 10653 50 2 = fast46Blocks50 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell50Block3 : fourCells 2 10653 50 3 = fast46Blocks50 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell50Block4 : fourCells 2 10653 50 4 = fast46Blocks50 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell50Block5 : fourCells 2 10653 50 5 = fast46Blocks50 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell50Block6 : fourCells 2 10653 50 6 = fast46Blocks50 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell50Block7 : fourCells 2 10653 50 7 = fast46Blocks50 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell50Block8 : fourCells 2 10653 50 8 = fast46Blocks50 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell50Block9 : fourCells 2 10653 50 9 = fast46Blocks50 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell50Block10 : fourCells 2 10653 50 10 = fast46Blocks50 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell50Block11 : fourCells 2 10653 50 11 = fast46Blocks50 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell50 : weightedShellBall 2 10653 50 = fast46Shells 50 := by
  apply shell_from_blocks 2 10653 50 fast46Blocks50 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast46Shell50Block0
  · exact fast46Shell50Block1
  · exact fast46Shell50Block2
  · exact fast46Shell50Block3
  · exact fast46Shell50Block4
  · exact fast46Shell50Block5
  · exact fast46Shell50Block6
  · exact fast46Shell50Block7
  · exact fast46Shell50Block8
  · exact fast46Shell50Block9
  · exact fast46Shell50Block10
  · exact fast46Shell50Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell51 : weightedShellBall 2 10653 51 = fast46Shells 51 := by decide +kernel

private def fast46Blocks52 : Fin 12 → Ball := ![⟨0,0,7600⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell52Block0 : fourCells 2 10653 52 0 = fast46Blocks52 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell52Block1 : fourCells 2 10653 52 1 = fast46Blocks52 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell52Block2 : fourCells 2 10653 52 2 = fast46Blocks52 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell52Block3 : fourCells 2 10653 52 3 = fast46Blocks52 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell52Block4 : fourCells 2 10653 52 4 = fast46Blocks52 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell52Block5 : fourCells 2 10653 52 5 = fast46Blocks52 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell52Block6 : fourCells 2 10653 52 6 = fast46Blocks52 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell52Block7 : fourCells 2 10653 52 7 = fast46Blocks52 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell52Block8 : fourCells 2 10653 52 8 = fast46Blocks52 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell52Block9 : fourCells 2 10653 52 9 = fast46Blocks52 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell52Block10 : fourCells 2 10653 52 10 = fast46Blocks52 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell52Block11 : fourCells 2 10653 52 11 = fast46Blocks52 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell52 : weightedShellBall 2 10653 52 = fast46Shells 52 := by
  apply shell_from_blocks 2 10653 52 fast46Blocks52 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast46Shell52Block0
  · exact fast46Shell52Block1
  · exact fast46Shell52Block2
  · exact fast46Shell52Block3
  · exact fast46Shell52Block4
  · exact fast46Shell52Block5
  · exact fast46Shell52Block6
  · exact fast46Shell52Block7
  · exact fast46Shell52Block8
  · exact fast46Shell52Block9
  · exact fast46Shell52Block10
  · exact fast46Shell52Block11

private def fast46Blocks53 : Fin 12 → Ball := ![⟨0,0,9160⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell53Block0 : fourCells 2 10653 53 0 = fast46Blocks53 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell53Block1 : fourCells 2 10653 53 1 = fast46Blocks53 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell53Block2 : fourCells 2 10653 53 2 = fast46Blocks53 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell53Block3 : fourCells 2 10653 53 3 = fast46Blocks53 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell53Block4 : fourCells 2 10653 53 4 = fast46Blocks53 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell53Block5 : fourCells 2 10653 53 5 = fast46Blocks53 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell53Block6 : fourCells 2 10653 53 6 = fast46Blocks53 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell53Block7 : fourCells 2 10653 53 7 = fast46Blocks53 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell53Block8 : fourCells 2 10653 53 8 = fast46Blocks53 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell53Block9 : fourCells 2 10653 53 9 = fast46Blocks53 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell53Block10 : fourCells 2 10653 53 10 = fast46Blocks53 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell53Block11 : fourCells 2 10653 53 11 = fast46Blocks53 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell53 : weightedShellBall 2 10653 53 = fast46Shells 53 := by
  apply shell_from_blocks 2 10653 53 fast46Blocks53 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast46Shell53Block0
  · exact fast46Shell53Block1
  · exact fast46Shell53Block2
  · exact fast46Shell53Block3
  · exact fast46Shell53Block4
  · exact fast46Shell53Block5
  · exact fast46Shell53Block6
  · exact fast46Shell53Block7
  · exact fast46Shell53Block8
  · exact fast46Shell53Block9
  · exact fast46Shell53Block10
  · exact fast46Shell53Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell54 : weightedShellBall 2 10653 54 = fast46Shells 54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell55 : weightedShellBall 2 10653 55 = fast46Shells 55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell56 : weightedShellBall 2 10653 56 = fast46Shells 56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell57 : weightedShellBall 2 10653 57 = fast46Shells 57 := by decide +kernel

private def fast46Blocks58 : Fin 12 → Ball := ![⟨0,0,10069⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell58Block0 : fourCells 2 10653 58 0 = fast46Blocks58 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell58Block1 : fourCells 2 10653 58 1 = fast46Blocks58 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell58Block2 : fourCells 2 10653 58 2 = fast46Blocks58 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell58Block3 : fourCells 2 10653 58 3 = fast46Blocks58 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell58Block4 : fourCells 2 10653 58 4 = fast46Blocks58 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell58Block5 : fourCells 2 10653 58 5 = fast46Blocks58 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell58Block6 : fourCells 2 10653 58 6 = fast46Blocks58 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell58Block7 : fourCells 2 10653 58 7 = fast46Blocks58 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell58Block8 : fourCells 2 10653 58 8 = fast46Blocks58 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell58Block9 : fourCells 2 10653 58 9 = fast46Blocks58 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell58Block10 : fourCells 2 10653 58 10 = fast46Blocks58 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell58Block11 : fourCells 2 10653 58 11 = fast46Blocks58 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell58 : weightedShellBall 2 10653 58 = fast46Shells 58 := by
  apply shell_from_blocks 2 10653 58 fast46Blocks58 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast46Shell58Block0
  · exact fast46Shell58Block1
  · exact fast46Shell58Block2
  · exact fast46Shell58Block3
  · exact fast46Shell58Block4
  · exact fast46Shell58Block5
  · exact fast46Shell58Block6
  · exact fast46Shell58Block7
  · exact fast46Shell58Block8
  · exact fast46Shell58Block9
  · exact fast46Shell58Block10
  · exact fast46Shell58Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell59 : weightedShellBall 2 10653 59 = fast46Shells 59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shell60 : weightedShellBall 2 10653 60 = fast46Shells 60 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast46Shells_correct : ∀ n : Fin 61, weightedShellBall 2 10653 n.val = fast46Shells n := by
  intro n
  fin_cases n
  · exact fast46Shell0
  · exact fast46Shell1
  · exact fast46Shell2
  · exact fast46Shell3
  · exact fast46Shell4
  · exact fast46Shell5
  · exact fast46Shell6
  · exact fast46Shell7
  · exact fast46Shell8
  · exact fast46Shell9
  · exact fast46Shell10
  · exact fast46Shell11
  · exact fast46Shell12
  · exact fast46Shell13
  · exact fast46Shell14
  · exact fast46Shell15
  · exact fast46Shell16
  · exact fast46Shell17
  · exact fast46Shell18
  · exact fast46Shell19
  · exact fast46Shell20
  · exact fast46Shell21
  · exact fast46Shell22
  · exact fast46Shell23
  · exact fast46Shell24
  · exact fast46Shell25
  · exact fast46Shell26
  · exact fast46Shell27
  · exact fast46Shell28
  · exact fast46Shell29
  · exact fast46Shell30
  · exact fast46Shell31
  · exact fast46Shell32
  · exact fast46Shell33
  · exact fast46Shell34
  · exact fast46Shell35
  · exact fast46Shell36
  · exact fast46Shell37
  · exact fast46Shell38
  · exact fast46Shell39
  · exact fast46Shell40
  · exact fast46Shell41
  · exact fast46Shell42
  · exact fast46Shell43
  · exact fast46Shell44
  · exact fast46Shell45
  · exact fast46Shell46
  · exact fast46Shell47
  · exact fast46Shell48
  · exact fast46Shell49
  · exact fast46Shell50
  · exact fast46Shell51
  · exact fast46Shell52
  · exact fast46Shell53
  · exact fast46Shell54
  · exact fast46Shell55
  · exact fast46Shell56
  · exact fast46Shell57
  · exact fast46Shell58
  · exact fast46Shell59
  · exact fast46Shell60

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private def endpointCert46 : endpointGuard 2 3 false := by
  have h := endpointSum_eq_table 2 10653 fast46Shells fast46Shells_correct
  unfold endpointGuard
  rw [show endpointMilli 2 3 false = 10653 by decide, h]
  decide +kernel

end A263979EndpointRuntime
namespace A263979EndpointRuntime

def fast47Shells : Fin 61 → Ball := ![⟨0,0,0⟩,⟨-9183956147657938342770897294212667642162329590162550098561251836,24485068458589103068756910885811242693102528259213944017681041564,71145333983224⟩,⟨3351089404880682020862098955171854488563893626836398353833426944,-80674160522675427939147550803899929400445808446682081742896726016,54693078642688⟩,⟨0,0,0⟩,⟨4626113552409082522973563404717546404713213211440142478300872704,6675219133841602149453876875852876737538670824739554662915096576,39004939206656⟩,⟨1208647219941757537620276483986338773532533320776756573025095144,1185896477706516151463347600818957715446579076862715393672044888,240423935779944⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-862962945859748808438072668186548124137462839084597131608064,-445519721921616212925820554116628152567064097698093025198080,26325613019136⟩,⟨68741846929467556192920356731435255046777882753731988458560,30749233942507768624520663856095539810842291702961705872468,74366919985680⟩,⟨-7671085341829344198608058250242217394348480867226773427200,-3028738245810617436399713284172851794907137354494673162752,179341389635072⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨2221387941084748770546440274609646288517277944397998320,649467741535085596583142355695090728353983325159401096,1277120319508320⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨353970297480218761751425160800282003218736334503936,82214967975853314909954057372209359558605115752448,19228300148736⟩,⟨-40555284082482366582241088154440384574042289390632,-8815883489922116208105316225441491854027028906816,76721253922992⟩,⟨-1189178565736167367727234993894449554996149093376,-242936053762636764882011857961459700495358087680,53230763146752⟩,⟨0,0,0⟩,⟨5644418233419062092581618937369579307701501952,1029161409675363071155415900734235487165382656,124110283931648⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨2165711750567618799361462510136178508560,311257800275507923843046519093194085808,843406100721816⟩,⟨-128911595786660937873531060634987896832,-17774475823025988564668301921228759040,797349185894912⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-3644483660577397082280909571564336,-447906130924970631730433488918296,360984330879592⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-1644914989518627042382592344064,-182345998197450783276379668480,15049565405184⟩,⟨0,0,0⟩,⟨8134481761112779778499852800,846434406406763085761758720,59363218256384⟩,⟨0,0,0⟩,⟨10299252245714366120460288,1009754488245647998844928,39347517505536⟩,⟨-407498598978144459653488,-38829731922988165033024,31399220068888⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-91216674328051449856,-8016406630790856704,99281448992768⟩,⟨-1425086893412611520,-122078388274507224,52264009378896⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨22085948194128,949395963096,335636457058728⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,490369122957028⟩,⟨0,0,755929026643200⟩,⟨0,0,0⟩,⟨0,0,860581776588800⟩,⟨0,0,1592469567197120⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,447069420365312⟩,⟨0,0,0⟩,⟨0,0,0⟩]

end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell0 : weightedShellBall 2 10654 0 = fast47Shells 0 := by decide +kernel

private def fast47Blocks1 : Fin 12 → Ball := ![⟨-21978868579656170768274287932661297645282377651851572403575105079,10456165376967504358562544691878552558421797519426670668175616273,2843⟩,⟨45658900815968503135607582557457522910511746480982684706916393814,-16175086852144552436153782988819037745338510702232774166208896462,4626⟩,⟨-41615369894905801607354698830558485410702234315667150377942017851,5552925565076676761415968127287768687399458942408337931777845072,9673⟩,⟨19698707563122123104191271842808623245405877639939070245036036526,6394380976896878572874686944441336968753471585036187833687769449,6353⟩,⟨-4107167813523095549870224001813757957493854985416482893276571293,-165435085795824827154469319922260374228464753643019164001332580,76962⟩,⟨48359777013487791706586753577315320157835278828197472532415939,58727133876453723401286171986271317946822789785514358369999267,421283⟩,⟨-550903181611544175434871618499628002381260938405706842653143,-410021980943957643853895023026500550501272906294019582984279,9763639⟩,⟨-1751890921730003366567899801635074359725398309813359756,21751445866762657557919565525941823713385274446897676513,55842001⟩,⟨-28225793482266525317024469607141570686329143965644,-362294875830520881819439272095231317252541529733778,2447266588⟩,⟨-34207651372761167276908653176277828681968,20952585461117989525529172203185466658256,13629303946⟩,⟨1842136764826532282349297195496,-1443787696054311362528632357340,2866461169004⟩,⟨0,0,14903729628888⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell1Block0 : fourCells 2 10654 1 0 = fast47Blocks1 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell1Block1 : fourCells 2 10654 1 1 = fast47Blocks1 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell1Block2 : fourCells 2 10654 1 2 = fast47Blocks1 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell1Block3 : fourCells 2 10654 1 3 = fast47Blocks1 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell1Block4 : fourCells 2 10654 1 4 = fast47Blocks1 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell1Block5 : fourCells 2 10654 1 5 = fast47Blocks1 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell1Block6 : fourCells 2 10654 1 6 = fast47Blocks1 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell1Block7 : fourCells 2 10654 1 7 = fast47Blocks1 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell1Block8 : fourCells 2 10654 1 8 = fast47Blocks1 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell1Block9 : fourCells 2 10654 1 9 = fast47Blocks1 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell1Block10 : fourCells 2 10654 1 10 = fast47Blocks1 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell1Block11 : fourCells 2 10654 1 11 = fast47Blocks1 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell1 : weightedShellBall 2 10654 1 = fast47Shells 1 := by
  apply shell_from_blocks 2 10654 1 fast47Blocks1 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast47Shell1Block0
  · exact fast47Shell1Block1
  · exact fast47Shell1Block2
  · exact fast47Shell1Block3
  · exact fast47Shell1Block4
  · exact fast47Shell1Block5
  · exact fast47Shell1Block6
  · exact fast47Shell1Block7
  · exact fast47Shell1Block8
  · exact fast47Shell1Block9
  · exact fast47Shell1Block10
  · exact fast47Shell1Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast47Blocks2 : Fin 12 → Ball := ![⟨-153179053667369882264903150441212140911162287426738943749111418,437842828854071220450525138560865819709748457499642439135879318,131⟩,⟨161424080805604692498684160460583914687139229956476460134206560,-162177501468718192991333938720696828090176658943182829221881427,133⟩,⟨-22148752639764545509301814782937044185837064807728161141897035,39647909259598441644842607356292173930382356955688458014533142,967⟩,⟨820325084513569395184568290775905809120227277036931730460508,-183177769759761784903955650126076415703133383835719682894767,4943⟩,⟨-6792776394454386435015759829783039768567482845071888108863,3380540581384976766042504960248406720324536127509381559537,104989⟩,⟨205599167393585234685195161819061929305697516630311562,125929329879669924707779397087639709961550078399969950,586257⟩,⟨-3711270806592081482232610431707770727196292643956,-1531788271140207406495998628881888967890953858452,27352458⟩,⟨35585266166860947411556223708243377028,441776065885956809752879903156053179141,151815866⟩,⟨-5025021880087224924736256210,-25366300488372073319318296106,33838854004⟩,⟨0,0,179626118700⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell2Block0 : fourCells 2 10654 2 0 = fast47Blocks2 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell2Block1 : fourCells 2 10654 2 1 = fast47Blocks2 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell2Block2 : fourCells 2 10654 2 2 = fast47Blocks2 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell2Block3 : fourCells 2 10654 2 3 = fast47Blocks2 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell2Block4 : fourCells 2 10654 2 4 = fast47Blocks2 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell2Block5 : fourCells 2 10654 2 5 = fast47Blocks2 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell2Block6 : fourCells 2 10654 2 6 = fast47Blocks2 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell2Block7 : fourCells 2 10654 2 7 = fast47Blocks2 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell2Block8 : fourCells 2 10654 2 8 = fast47Blocks2 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell2Block9 : fourCells 2 10654 2 9 = fast47Blocks2 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell2Block10 : fourCells 2 10654 2 10 = fast47Blocks2 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell2Block11 : fourCells 2 10654 2 11 = fast47Blocks2 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell2 : weightedShellBall 2 10654 2 = fast47Shells 2 := by
  apply shell_from_blocks 2 10654 2 fast47Blocks2 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast47Shell2Block0
  · exact fast47Shell2Block1
  · exact fast47Shell2Block2
  · exact fast47Shell2Block3
  · exact fast47Shell2Block4
  · exact fast47Shell2Block5
  · exact fast47Shell2Block6
  · exact fast47Shell2Block7
  · exact fast47Shell2Block8
  · exact fast47Shell2Block9
  · exact fast47Shell2Block10
  · exact fast47Shell2Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell3 : weightedShellBall 2 10654 3 = fast47Shells 3 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast47Blocks4 : Fin 12 → Ball := ![⟨280063166873820281683177518236813467298863201111460837525584,416338283057037274221995964307701489586001259605595878549232,76⟩,⟨2293015715880233688584221414431244113978000598006833966775,-8999067132263674411983162990159268811239986685898623804194,119⟩,⟨-621356241618193540116284038811760113109671425341311866,83828309187507533097048802402156725849429645268322355875,1283⟩,⟨2268105654300453493692392096012695098136895441356115,-1396978177929681878292740321586618432589287995677912,6834⟩,⟨-33635769843991323593055048454335918062726096638,28920528823399125283483246124315846510003129697,293895⟩,⟨4531290212766389232734809536148046448,1856333454721732272647405692418227122,1594167⟩,⟨-275077904884266597809801062,-77204726219022584918373381,378453306⟩,⟨0,0,2000322879⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell4Block0 : fourCells 2 10654 4 0 = fast47Blocks4 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell4Block1 : fourCells 2 10654 4 1 = fast47Blocks4 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell4Block2 : fourCells 2 10654 4 2 = fast47Blocks4 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell4Block3 : fourCells 2 10654 4 3 = fast47Blocks4 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell4Block4 : fourCells 2 10654 4 4 = fast47Blocks4 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell4Block5 : fourCells 2 10654 4 5 = fast47Blocks4 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell4Block6 : fourCells 2 10654 4 6 = fast47Blocks4 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell4Block7 : fourCells 2 10654 4 7 = fast47Blocks4 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell4Block8 : fourCells 2 10654 4 8 = fast47Blocks4 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell4Block9 : fourCells 2 10654 4 9 = fast47Blocks4 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell4Block10 : fourCells 2 10654 4 10 = fast47Blocks4 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell4Block11 : fourCells 2 10654 4 11 = fast47Blocks4 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell4 : weightedShellBall 2 10654 4 = fast47Shells 4 := by
  apply shell_from_blocks 2 10654 4 fast47Blocks4 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast47Shell4Block0
  · exact fast47Shell4Block1
  · exact fast47Shell4Block2
  · exact fast47Shell4Block3
  · exact fast47Shell4Block4
  · exact fast47Shell4Block5
  · exact fast47Shell4Block6
  · exact fast47Shell4Block7
  · exact fast47Shell4Block8
  · exact fast47Shell4Block9
  · exact fast47Shell4Block10
  · exact fast47Shell4Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast47Blocks5 : Fin 12 → Ball := ![⟨12846875147089646241145951710185742974376724315368180102503,12678630061557237316202880845291626850465670482976575457101,77⟩,⟨7780419657361629215577711644213226625771518701472940734,-66053860163191599011683732264835351695764737286541283196,124⟩,⟨11538766096870620302203587737687921370466379608887134,123510549088107731034086395223759267480783381810019664,1576⟩,⟨138192225253156246978075314986262967468800653863,-98114004723203714256170766424742234747408903268,8454⟩,⟨-88626329615098514336020187950601717459613,83903622910670609875217856591853880678343,541396⟩,⟨23628880222599860073757409521,8837425122395620666461245694,2899455⟩,⟨-2668320539730761,-683834530961551,1581005966⟩,⟨0,0,972591533⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell5Block0 : fourCells 2 10654 5 0 = fast47Blocks5 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell5Block1 : fourCells 2 10654 5 1 = fast47Blocks5 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell5Block2 : fourCells 2 10654 5 2 = fast47Blocks5 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell5Block3 : fourCells 2 10654 5 3 = fast47Blocks5 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell5Block4 : fourCells 2 10654 5 4 = fast47Blocks5 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell5Block5 : fourCells 2 10654 5 5 = fast47Blocks5 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell5Block6 : fourCells 2 10654 5 6 = fast47Blocks5 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell5Block7 : fourCells 2 10654 5 7 = fast47Blocks5 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell5Block8 : fourCells 2 10654 5 8 = fast47Blocks5 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell5Block9 : fourCells 2 10654 5 9 = fast47Blocks5 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell5Block10 : fourCells 2 10654 5 10 = fast47Blocks5 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell5Block11 : fourCells 2 10654 5 11 = fast47Blocks5 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell5 : weightedShellBall 2 10654 5 = fast47Shells 5 := by
  apply shell_from_blocks 2 10654 5 fast47Blocks5 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast47Shell5Block0
  · exact fast47Shell5Block1
  · exact fast47Shell5Block2
  · exact fast47Shell5Block3
  · exact fast47Shell5Block4
  · exact fast47Shell5Block5
  · exact fast47Shell5Block6
  · exact fast47Shell5Block7
  · exact fast47Shell5Block8
  · exact fast47Shell5Block9
  · exact fast47Shell5Block10
  · exact fast47Shell5Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell6 : weightedShellBall 2 10654 6 = fast47Shells 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell7 : weightedShellBall 2 10654 7 = fast47Shells 7 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast47Blocks8 : Fin 12 → Ball := ![⟨822988033051770185496595714455942669944956208427015331,424910045965595408160922401808813778591126433928201656,82⟩,⟨-2435692013444824530550151055310525062463468640069,-29330192441893558334107142070720581743250823813584,142⟩,⟨116962932861521117990997621028413279145818611,475946419939990684691249812999851333975266113,3383⟩,⟨40930651325318328889215452828869236,-35380117173287011587371355293706718,18385⟩,⟨-2135045198859338462797595,2325078313755522694808363,4067039⟩,⟨0,0,21017030⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell8Block0 : fourCells 2 10654 8 0 = fast47Blocks8 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell8Block1 : fourCells 2 10654 8 1 = fast47Blocks8 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell8Block2 : fourCells 2 10654 8 2 = fast47Blocks8 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell8Block3 : fourCells 2 10654 8 3 = fast47Blocks8 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell8Block4 : fourCells 2 10654 8 4 = fast47Blocks8 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell8Block5 : fourCells 2 10654 8 5 = fast47Blocks8 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell8Block6 : fourCells 2 10654 8 6 = fast47Blocks8 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell8Block7 : fourCells 2 10654 8 7 = fast47Blocks8 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell8Block8 : fourCells 2 10654 8 8 = fast47Blocks8 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell8Block9 : fourCells 2 10654 8 9 = fast47Blocks8 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell8Block10 : fourCells 2 10654 8 10 = fast47Blocks8 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell8Block11 : fourCells 2 10654 8 11 = fast47Blocks8 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell8 : weightedShellBall 2 10654 8 = fast47Shells 8 := by
  apply shell_from_blocks 2 10654 8 fast47Blocks8 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast47Shell8Block0
  · exact fast47Shell8Block1
  · exact fast47Shell8Block2
  · exact fast47Shell8Block3
  · exact fast47Shell8Block4
  · exact fast47Shell8Block5
  · exact fast47Shell8Block6
  · exact fast47Shell8Block7
  · exact fast47Shell8Block8
  · exact fast47Shell8Block9
  · exact fast47Shell8Block10
  · exact fast47Shell8Block11

private def fast47Blocks9 : Fin 12 → Ball := ![⟨32337505919653005791263109089781908012346017991273586,14465258691895263153678537968410897814660050286207959,84⟩,⟨-27756971935856715072239560856348726586510483842,-231557720251852399346037074267613462040810230450,154⟩,⟨213567566564150012806230038557322199989773,778712924235085299039904486149731752198774,4524⟩,⟨2874230977165099703291352234066,-2572329881689356570111414973271,24616⟩,⟨-6493935285994036543,7254383418968769825,8264606⟩,⟨0,0,26689636⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell9Block0 : fourCells 2 10654 9 0 = fast47Blocks9 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell9Block1 : fourCells 2 10654 9 1 = fast47Blocks9 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell9Block2 : fourCells 2 10654 9 2 = fast47Blocks9 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell9Block3 : fourCells 2 10654 9 3 = fast47Blocks9 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell9Block4 : fourCells 2 10654 9 4 = fast47Blocks9 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell9Block5 : fourCells 2 10654 9 5 = fast47Blocks9 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell9Block6 : fourCells 2 10654 9 6 = fast47Blocks9 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell9Block7 : fourCells 2 10654 9 7 = fast47Blocks9 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell9Block8 : fourCells 2 10654 9 8 = fast47Blocks9 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell9Block9 : fourCells 2 10654 9 9 = fast47Blocks9 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell9Block10 : fourCells 2 10654 9 10 = fast47Blocks9 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell9Block11 : fourCells 2 10654 9 11 = fast47Blocks9 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell9 : weightedShellBall 2 10654 9 = fast47Shells 9 := by
  apply shell_from_blocks 2 10654 9 fast47Blocks9 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast47Shell9Block0
  · exact fast47Shell9Block1
  · exact fast47Shell9Block2
  · exact fast47Shell9Block3
  · exact fast47Shell9Block4
  · exact fast47Shell9Block5
  · exact fast47Shell9Block6
  · exact fast47Shell9Block7
  · exact fast47Shell9Block8
  · exact fast47Shell9Block9
  · exact fast47Shell9Block10
  · exact fast47Shell9Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast47Blocks10 : Fin 12 → Ball := ![⟨1274788718446711276409960450861409213418538972495934,503320526900143820314725872463591932870099210048605,87⟩,⟨-276495216013717928569106215734072347746336075,-1851980236478817904627873341867670715345264281,160⟩,⟨384077723722509384995797070083184951302,1292537722798616379204825994553239057810,6130⟩,⟨205133471137824578997695978,-188702790961843209020197084,33343⟩,⟨-20069209555689,22878880151207,16996257⟩,⟨0,0,12767150⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell10Block0 : fourCells 2 10654 10 0 = fast47Blocks10 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell10Block1 : fourCells 2 10654 10 1 = fast47Blocks10 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell10Block2 : fourCells 2 10654 10 2 = fast47Blocks10 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell10Block3 : fourCells 2 10654 10 3 = fast47Blocks10 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell10Block4 : fourCells 2 10654 10 4 = fast47Blocks10 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell10Block5 : fourCells 2 10654 10 5 = fast47Blocks10 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell10Block6 : fourCells 2 10654 10 6 = fast47Blocks10 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell10Block7 : fourCells 2 10654 10 7 = fast47Blocks10 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell10Block8 : fourCells 2 10654 10 8 = fast47Blocks10 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell10Block9 : fourCells 2 10654 10 9 = fast47Blocks10 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell10Block10 : fourCells 2 10654 10 10 = fast47Blocks10 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell10Block11 : fourCells 2 10654 10 11 = fast47Blocks10 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell10 : weightedShellBall 2 10654 10 = fast47Shells 10 := by
  apply shell_from_blocks 2 10654 10 fast47Blocks10 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast47Shell10Block0
  · exact fast47Shell10Block1
  · exact fast47Shell10Block2
  · exact fast47Shell10Block3
  · exact fast47Shell10Block4
  · exact fast47Shell10Block5
  · exact fast47Shell10Block6
  · exact fast47Shell10Block7
  · exact fast47Shell10Block8
  · exact fast47Shell10Block9
  · exact fast47Shell10Block10
  · exact fast47Shell10Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell11 : weightedShellBall 2 10654 11 = fast47Shells 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell12 : weightedShellBall 2 10654 12 = fast47Shells 12 := by decide +kernel

private def fast47Blocks13 : Fin 12 → Ball := ![⟨80353686440856510844671085672548311114000979555,23493028113952385190212539420367687758367240837,97⟩,⟨-211414971976292507156903551578219207682,-1004977327356879000168587696362371163501,202⟩,⟨2170839625668819283481892919806,6293088387812370077900622839233,16169⟩,⟨79865651366511,-77719297106912,87258⟩,⟨0,0,46093214⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell13Block0 : fourCells 2 10654 13 0 = fast47Blocks13 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell13Block1 : fourCells 2 10654 13 1 = fast47Blocks13 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell13Block2 : fourCells 2 10654 13 2 = fast47Blocks13 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell13Block3 : fourCells 2 10654 13 3 = fast47Blocks13 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell13Block4 : fourCells 2 10654 13 4 = fast47Blocks13 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell13Block5 : fourCells 2 10654 13 5 = fast47Blocks13 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell13Block6 : fourCells 2 10654 13 6 = fast47Blocks13 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell13Block7 : fourCells 2 10654 13 7 = fast47Blocks13 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell13Block8 : fourCells 2 10654 13 8 = fast47Blocks13 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell13Block9 : fourCells 2 10654 13 9 = fast47Blocks13 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell13Block10 : fourCells 2 10654 13 10 = fast47Blocks13 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell13Block11 : fourCells 2 10654 13 11 = fast47Blocks13 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell13 : weightedShellBall 2 10654 13 = fast47Shells 13 := by
  apply shell_from_blocks 2 10654 13 fast47Blocks13 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast47Shell13Block0
  · exact fast47Shell13Block1
  · exact fast47Shell13Block2
  · exact fast47Shell13Block3
  · exact fast47Shell13Block4
  · exact fast47Shell13Block5
  · exact fast47Shell13Block6
  · exact fast47Shell13Block7
  · exact fast47Shell13Block8
  · exact fast47Shell13Block9
  · exact fast47Shell13Block10
  · exact fast47Shell13Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell14 : weightedShellBall 2 10654 14 = fast47Shells 14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell15 : weightedShellBall 2 10654 15 = fast47Shells 15 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast47Blocks16 : Fin 12 → Ball := ![⟨5274568460731122509190629273067776971295858,1225098490935318179483270064562900000401712,114⟩,⟨-144175876468559731476517626271545,-580104970871027976085596962439303,273⟩,⟨12246461735544148754636,32655512116999371308073,45231⟩,⟨0,0,240906⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell16Block0 : fourCells 2 10654 16 0 = fast47Blocks16 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell16Block1 : fourCells 2 10654 16 1 = fast47Blocks16 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell16Block2 : fourCells 2 10654 16 2 = fast47Blocks16 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell16Block3 : fourCells 2 10654 16 3 = fast47Blocks16 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell16Block4 : fourCells 2 10654 16 4 = fast47Blocks16 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell16Block5 : fourCells 2 10654 16 5 = fast47Blocks16 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell16Block6 : fourCells 2 10654 16 6 = fast47Blocks16 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell16Block7 : fourCells 2 10654 16 7 = fast47Blocks16 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell16Block8 : fourCells 2 10654 16 8 = fast47Blocks16 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell16Block9 : fourCells 2 10654 16 9 = fast47Blocks16 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell16Block10 : fourCells 2 10654 16 10 = fast47Blocks16 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell16Block11 : fourCells 2 10654 16 11 = fast47Blocks16 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell16 : weightedShellBall 2 10654 16 = fast47Shells 16 := by
  apply shell_from_blocks 2 10654 16 fast47Blocks16 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast47Shell16Block0
  · exact fast47Shell16Block1
  · exact fast47Shell16Block2
  · exact fast47Shell16Block3
  · exact fast47Shell16Block4
  · exact fast47Shell16Block5
  · exact fast47Shell16Block6
  · exact fast47Shell16Block7
  · exact fast47Shell16Block8
  · exact fast47Shell16Block9
  · exact fast47Shell16Block10
  · exact fast47Shell16Block11

private def fast47Blocks17 : Fin 12 → Ball := ![⟨214373884648959801240996172347367061409137,46600467319874407930841905075977833815644,121⟩,⟨-1259726540575410597916442613619,-4877662352085237992488920412666,305⟩,⟨21852095369553322973,57098884103140619830,64302⟩,⟨0,0,340818⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell17Block0 : fourCells 2 10654 17 0 = fast47Blocks17 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell17Block1 : fourCells 2 10654 17 1 = fast47Blocks17 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell17Block2 : fourCells 2 10654 17 2 = fast47Blocks17 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell17Block3 : fourCells 2 10654 17 3 = fast47Blocks17 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell17Block4 : fourCells 2 10654 17 4 = fast47Blocks17 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell17Block5 : fourCells 2 10654 17 5 = fast47Blocks17 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell17Block6 : fourCells 2 10654 17 6 = fast47Blocks17 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell17Block7 : fourCells 2 10654 17 7 = fast47Blocks17 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell17Block8 : fourCells 2 10654 17 8 = fast47Blocks17 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell17Block9 : fourCells 2 10654 17 9 = fast47Blocks17 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell17Block10 : fourCells 2 10654 17 10 = fast47Blocks17 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell17Block11 : fourCells 2 10654 17 11 = fast47Blocks17 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell17 : weightedShellBall 2 10654 17 = fast47Shells 17 := by
  apply shell_from_blocks 2 10654 17 fast47Blocks17 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast47Shell17Block0
  · exact fast47Shell17Block1
  · exact fast47Shell17Block2
  · exact fast47Shell17Block3
  · exact fast47Shell17Block4
  · exact fast47Shell17Block5
  · exact fast47Shell17Block6
  · exact fast47Shell17Block7
  · exact fast47Shell17Block8
  · exact fast47Shell17Block9
  · exact fast47Shell17Block10
  · exact fast47Shell17Block11

private def fast47Blocks18 : Fin 12 → Ball := ![⟨8740817461228517245068998309474642808808,1785652518402197027689594622588476765032,130⟩,⟨-10990219144218430036169269213,-41175083917274552165047933055,345⟩,⟨39046651522479161,100236180600505353,91748⟩,⟨0,0,299039⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell18Block0 : fourCells 2 10654 18 0 = fast47Blocks18 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell18Block1 : fourCells 2 10654 18 1 = fast47Blocks18 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell18Block2 : fourCells 2 10654 18 2 = fast47Blocks18 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell18Block3 : fourCells 2 10654 18 3 = fast47Blocks18 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell18Block4 : fourCells 2 10654 18 4 = fast47Blocks18 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell18Block5 : fourCells 2 10654 18 5 = fast47Blocks18 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell18Block6 : fourCells 2 10654 18 6 = fast47Blocks18 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell18Block7 : fourCells 2 10654 18 7 = fast47Blocks18 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell18Block8 : fourCells 2 10654 18 8 = fast47Blocks18 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell18Block9 : fourCells 2 10654 18 9 = fast47Blocks18 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell18Block10 : fourCells 2 10654 18 10 = fast47Blocks18 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell18Block11 : fourCells 2 10654 18 11 = fast47Blocks18 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell18 : weightedShellBall 2 10654 18 = fast47Shells 18 := by
  apply shell_from_blocks 2 10654 18 fast47Blocks18 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast47Shell18Block0
  · exact fast47Shell18Block1
  · exact fast47Shell18Block2
  · exact fast47Shell18Block3
  · exact fast47Shell18Block4
  · exact fast47Shell18Block5
  · exact fast47Shell18Block6
  · exact fast47Shell18Block7
  · exact fast47Shell18Block8
  · exact fast47Shell18Block9
  · exact fast47Shell18Block10
  · exact fast47Shell18Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell19 : weightedShellBall 2 10654 19 = fast47Shells 19 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast47Blocks20 : Fin 12 → Ball := ![⟨14656170714587809454166926186090611253,2672297602572778173132170687275547959,154⟩,⟨-834786032361616306336965,-2964218250409851765223839,443⟩,⟨125200463100,312071082869,188486⟩,⟨0,0,133179⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell20Block0 : fourCells 2 10654 20 0 = fast47Blocks20 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell20Block1 : fourCells 2 10654 20 1 = fast47Blocks20 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell20Block2 : fourCells 2 10654 20 2 = fast47Blocks20 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell20Block3 : fourCells 2 10654 20 3 = fast47Blocks20 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell20Block4 : fourCells 2 10654 20 4 = fast47Blocks20 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell20Block5 : fourCells 2 10654 20 5 = fast47Blocks20 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell20Block6 : fourCells 2 10654 20 6 = fast47Blocks20 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell20Block7 : fourCells 2 10654 20 7 = fast47Blocks20 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell20Block8 : fourCells 2 10654 20 8 = fast47Blocks20 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell20Block9 : fourCells 2 10654 20 9 = fast47Blocks20 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell20Block10 : fourCells 2 10654 20 10 = fast47Blocks20 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell20Block11 : fourCells 2 10654 20 11 = fast47Blocks20 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell20 : weightedShellBall 2 10654 20 = fast47Shells 20 := by
  apply shell_from_blocks 2 10654 20 fast47Blocks20 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast47Shell20Block0
  · exact fast47Shell20Block1
  · exact fast47Shell20Block2
  · exact fast47Shell20Block3
  · exact fast47Shell20Block4
  · exact fast47Shell20Block5
  · exact fast47Shell20Block6
  · exact fast47Shell20Block7
  · exact fast47Shell20Block8
  · exact fast47Shell20Block9
  · exact fast47Shell20Block10
  · exact fast47Shell20Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell21 : weightedShellBall 2 10654 21 = fast47Shells 21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell22 : weightedShellBall 2 10654 22 = fast47Shells 22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell23 : weightedShellBall 2 10654 23 = fast47Shells 23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell24 : weightedShellBall 2 10654 24 = fast47Shells 24 := by decide +kernel

private def fast47Blocks25 : Fin 12 → Ball := ![⟨1755651805886074799934161579900,252323661727651108397724239619,263⟩,⟨-42033833326160,-136429631296287,903⟩,⟨0,0,682548⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell25Block0 : fourCells 2 10654 25 0 = fast47Blocks25 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell25Block1 : fourCells 2 10654 25 1 = fast47Blocks25 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell25Block2 : fourCells 2 10654 25 2 = fast47Blocks25 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell25Block3 : fourCells 2 10654 25 3 = fast47Blocks25 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell25Block4 : fourCells 2 10654 25 4 = fast47Blocks25 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell25Block5 : fourCells 2 10654 25 5 = fast47Blocks25 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell25Block6 : fourCells 2 10654 25 6 = fast47Blocks25 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell25Block7 : fourCells 2 10654 25 7 = fast47Blocks25 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell25Block8 : fourCells 2 10654 25 8 = fast47Blocks25 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell25Block9 : fourCells 2 10654 25 9 = fast47Blocks25 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell25Block10 : fourCells 2 10654 25 10 = fast47Blocks25 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell25Block11 : fourCells 2 10654 25 11 = fast47Blocks25 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell25 : weightedShellBall 2 10654 25 = fast47Shells 25 := by
  apply shell_from_blocks 2 10654 25 fast47Blocks25 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast47Shell25Block0
  · exact fast47Shell25Block1
  · exact fast47Shell25Block2
  · exact fast47Shell25Block3
  · exact fast47Shell25Block4
  · exact fast47Shell25Block5
  · exact fast47Shell25Block6
  · exact fast47Shell25Block7
  · exact fast47Shell25Block8
  · exact fast47Shell25Block9
  · exact fast47Shell25Block10
  · exact fast47Shell25Block11

private def fast47Blocks26 : Fin 12 → Ball := ![⟨72860711086835161856256357899,10046116796231911236385821893,300⟩,⟨-366900156603,-1175309518773,1054⟩,⟨0,0,449307⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell26Block0 : fourCells 2 10654 26 0 = fast47Blocks26 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell26Block1 : fourCells 2 10654 26 1 = fast47Blocks26 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell26Block2 : fourCells 2 10654 26 2 = fast47Blocks26 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell26Block3 : fourCells 2 10654 26 3 = fast47Blocks26 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell26Block4 : fourCells 2 10654 26 4 = fast47Blocks26 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell26Block5 : fourCells 2 10654 26 5 = fast47Blocks26 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell26Block6 : fourCells 2 10654 26 6 = fast47Blocks26 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell26Block7 : fourCells 2 10654 26 7 = fast47Blocks26 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell26Block8 : fourCells 2 10654 26 8 = fast47Blocks26 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell26Block9 : fourCells 2 10654 26 9 = fast47Blocks26 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell26Block10 : fourCells 2 10654 26 10 = fast47Blocks26 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell26Block11 : fourCells 2 10654 26 11 = fast47Blocks26 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell26 : weightedShellBall 2 10654 26 = fast47Shells 26 := by
  apply shell_from_blocks 2 10654 26 fast47Blocks26 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast47Shell26Block0
  · exact fast47Shell26Block1
  · exact fast47Shell26Block2
  · exact fast47Shell26Block3
  · exact fast47Shell26Block4
  · exact fast47Shell26Block5
  · exact fast47Shell26Block6
  · exact fast47Shell26Block7
  · exact fast47Shell26Block8
  · exact fast47Shell26Block9
  · exact fast47Shell26Block10
  · exact fast47Shell26Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell27 : weightedShellBall 2 10654 27 = fast47Shells 27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell28 : weightedShellBall 2 10654 28 = fast47Shells 28 := by decide +kernel

private def fast47Blocks29 : Fin 12 → Ball := ![⟨5253241388542235342675501,645622053573452622461394,452⟩,⟨-244803,-758541,1698⟩,⟨0,0,518181⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell29Block0 : fourCells 2 10654 29 0 = fast47Blocks29 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell29Block1 : fourCells 2 10654 29 1 = fast47Blocks29 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell29Block2 : fourCells 2 10654 29 2 = fast47Blocks29 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell29Block3 : fourCells 2 10654 29 3 = fast47Blocks29 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell29Block4 : fourCells 2 10654 29 4 = fast47Blocks29 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell29Block5 : fourCells 2 10654 29 5 = fast47Blocks29 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell29Block6 : fourCells 2 10654 29 6 = fast47Blocks29 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell29Block7 : fourCells 2 10654 29 7 = fast47Blocks29 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell29Block8 : fourCells 2 10654 29 8 = fast47Blocks29 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell29Block9 : fourCells 2 10654 29 9 = fast47Blocks29 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell29Block10 : fourCells 2 10654 29 10 = fast47Blocks29 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell29Block11 : fourCells 2 10654 29 11 = fast47Blocks29 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell29 : weightedShellBall 2 10654 29 = fast47Shells 29 := by
  apply shell_from_blocks 2 10654 29 fast47Blocks29 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast47Shell29Block0
  · exact fast47Shell29Block1
  · exact fast47Shell29Block2
  · exact fast47Shell29Block3
  · exact fast47Shell29Block4
  · exact fast47Shell29Block5
  · exact fast47Shell29Block6
  · exact fast47Shell29Block7
  · exact fast47Shell29Block8
  · exact fast47Shell29Block9
  · exact fast47Shell29Block10
  · exact fast47Shell29Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell30 : weightedShellBall 2 10654 30 = fast47Shells 30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell31 : weightedShellBall 2 10654 31 = fast47Shells 31 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast47Blocks32 : Fin 12 → Ball := ![⟨382986615765520148534,42455736128019817005,714⟩,⟨0,0,2790⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell32Block0 : fourCells 2 10654 32 0 = fast47Blocks32 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell32Block1 : fourCells 2 10654 32 1 = fast47Blocks32 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell32Block2 : fourCells 2 10654 32 2 = fast47Blocks32 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell32Block3 : fourCells 2 10654 32 3 = fast47Blocks32 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell32Block4 : fourCells 2 10654 32 4 = fast47Blocks32 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell32Block5 : fourCells 2 10654 32 5 = fast47Blocks32 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell32Block6 : fourCells 2 10654 32 6 = fast47Blocks32 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell32Block7 : fourCells 2 10654 32 7 = fast47Blocks32 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell32Block8 : fourCells 2 10654 32 8 = fast47Blocks32 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell32Block9 : fourCells 2 10654 32 9 = fast47Blocks32 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell32Block10 : fourCells 2 10654 32 10 = fast47Blocks32 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell32Block11 : fourCells 2 10654 32 11 = fast47Blocks32 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell32 : weightedShellBall 2 10654 32 = fast47Shells 32 := by
  apply shell_from_blocks 2 10654 32 fast47Blocks32 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast47Shell32Block0
  · exact fast47Shell32Block1
  · exact fast47Shell32Block2
  · exact fast47Shell32Block3
  · exact fast47Shell32Block4
  · exact fast47Shell32Block5
  · exact fast47Shell32Block6
  · exact fast47Shell32Block7
  · exact fast47Shell32Block8
  · exact fast47Shell32Block9
  · exact fast47Shell32Block10
  · exact fast47Shell32Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell33 : weightedShellBall 2 10654 33 = fast47Shells 33 := by decide +kernel

private def fast47Blocks34 : Fin 12 → Ball := ![⟨671853131386569475,69909752478186365,985⟩,⟨0,0,3918⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell34Block0 : fourCells 2 10654 34 0 = fast47Blocks34 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell34Block1 : fourCells 2 10654 34 1 = fast47Blocks34 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell34Block2 : fourCells 2 10654 34 2 = fast47Blocks34 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell34Block3 : fourCells 2 10654 34 3 = fast47Blocks34 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell34Block4 : fourCells 2 10654 34 4 = fast47Blocks34 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell34Block5 : fourCells 2 10654 34 5 = fast47Blocks34 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell34Block6 : fourCells 2 10654 34 6 = fast47Blocks34 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell34Block7 : fourCells 2 10654 34 7 = fast47Blocks34 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell34Block8 : fourCells 2 10654 34 8 = fast47Blocks34 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell34Block9 : fourCells 2 10654 34 9 = fast47Blocks34 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell34Block10 : fourCells 2 10654 34 10 = fast47Blocks34 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell34Block11 : fourCells 2 10654 34 11 = fast47Blocks34 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell34 : weightedShellBall 2 10654 34 = fast47Shells 34 := by
  apply shell_from_blocks 2 10654 34 fast47Blocks34 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast47Shell34Block0
  · exact fast47Shell34Block1
  · exact fast47Shell34Block2
  · exact fast47Shell34Block3
  · exact fast47Shell34Block4
  · exact fast47Shell34Block5
  · exact fast47Shell34Block6
  · exact fast47Shell34Block7
  · exact fast47Shell34Block8
  · exact fast47Shell34Block9
  · exact fast47Shell34Block10
  · exact fast47Shell34Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell35 : weightedShellBall 2 10654 35 = fast47Shells 35 := by decide +kernel

private def fast47Blocks36 : Fin 12 → Ball := ![⟨1182852790950152,115968702008712,1374⟩,⟨0,0,3145⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell36Block0 : fourCells 2 10654 36 0 = fast47Blocks36 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell36Block1 : fourCells 2 10654 36 1 = fast47Blocks36 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell36Block2 : fourCells 2 10654 36 2 = fast47Blocks36 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell36Block3 : fourCells 2 10654 36 3 = fast47Blocks36 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell36Block4 : fourCells 2 10654 36 4 = fast47Blocks36 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell36Block5 : fourCells 2 10654 36 5 = fast47Blocks36 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell36Block6 : fourCells 2 10654 36 6 = fast47Blocks36 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell36Block7 : fourCells 2 10654 36 7 = fast47Blocks36 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell36Block8 : fourCells 2 10654 36 8 = fast47Blocks36 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell36Block9 : fourCells 2 10654 36 9 = fast47Blocks36 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell36Block10 : fourCells 2 10654 36 10 = fast47Blocks36 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell36Block11 : fourCells 2 10654 36 11 = fast47Blocks36 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell36 : weightedShellBall 2 10654 36 = fast47Shells 36 := by
  apply shell_from_blocks 2 10654 36 fast47Blocks36 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast47Shell36Block0
  · exact fast47Shell36Block1
  · exact fast47Shell36Block2
  · exact fast47Shell36Block3
  · exact fast47Shell36Block4
  · exact fast47Shell36Block5
  · exact fast47Shell36Block6
  · exact fast47Shell36Block7
  · exact fast47Shell36Block8
  · exact fast47Shell36Block9
  · exact fast47Shell36Block10
  · exact fast47Shell36Block11

private def fast47Blocks37 : Fin 12 → Ball := ![⟨49692703578754,4735118999992,1629⟩,⟨0,0,2200⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell37Block0 : fourCells 2 10654 37 0 = fast47Blocks37 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell37Block1 : fourCells 2 10654 37 1 = fast47Blocks37 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell37Block2 : fourCells 2 10654 37 2 = fast47Blocks37 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell37Block3 : fourCells 2 10654 37 3 = fast47Blocks37 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell37Block4 : fourCells 2 10654 37 4 = fast47Blocks37 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell37Block5 : fourCells 2 10654 37 5 = fast47Blocks37 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell37Block6 : fourCells 2 10654 37 6 = fast47Blocks37 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell37Block7 : fourCells 2 10654 37 7 = fast47Blocks37 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell37Block8 : fourCells 2 10654 37 8 = fast47Blocks37 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell37Block9 : fourCells 2 10654 37 9 = fast47Blocks37 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell37Block10 : fourCells 2 10654 37 10 = fast47Blocks37 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell37Block11 : fourCells 2 10654 37 11 = fast47Blocks37 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell37 : weightedShellBall 2 10654 37 = fast47Shells 37 := by
  apply shell_from_blocks 2 10654 37 fast47Blocks37 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast47Shell37Block0
  · exact fast47Shell37Block1
  · exact fast47Shell37Block2
  · exact fast47Shell37Block3
  · exact fast47Shell37Block4
  · exact fast47Shell37Block5
  · exact fast47Shell37Block6
  · exact fast47Shell37Block7
  · exact fast47Shell37Block8
  · exact fast47Shell37Block9
  · exact fast47Shell37Block10
  · exact fast47Shell37Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell38 : weightedShellBall 2 10654 38 = fast47Shells 38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell39 : weightedShellBall 2 10654 39 = fast47Shells 39 := by decide +kernel

private def fast47Blocks40 : Fin 12 → Ball := ![⟨3700799776,325237859,2741⟩,⟨0,0,1287⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell40Block0 : fourCells 2 10654 40 0 = fast47Blocks40 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell40Block1 : fourCells 2 10654 40 1 = fast47Blocks40 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell40Block2 : fourCells 2 10654 40 2 = fast47Blocks40 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell40Block3 : fourCells 2 10654 40 3 = fast47Blocks40 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell40Block4 : fourCells 2 10654 40 4 = fast47Blocks40 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell40Block5 : fourCells 2 10654 40 5 = fast47Blocks40 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell40Block6 : fourCells 2 10654 40 6 = fast47Blocks40 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell40Block7 : fourCells 2 10654 40 7 = fast47Blocks40 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell40Block8 : fourCells 2 10654 40 8 = fast47Blocks40 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell40Block9 : fourCells 2 10654 40 9 = fast47Blocks40 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell40Block10 : fourCells 2 10654 40 10 = fast47Blocks40 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell40Block11 : fourCells 2 10654 40 11 = fast47Blocks40 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell40 : weightedShellBall 2 10654 40 = fast47Shells 40 := by
  apply shell_from_blocks 2 10654 40 fast47Blocks40 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast47Shell40Block0
  · exact fast47Shell40Block1
  · exact fast47Shell40Block2
  · exact fast47Shell40Block3
  · exact fast47Shell40Block4
  · exact fast47Shell40Block5
  · exact fast47Shell40Block6
  · exact fast47Shell40Block7
  · exact fast47Shell40Block8
  · exact fast47Shell40Block9
  · exact fast47Shell40Block10
  · exact fast47Shell40Block11

private def fast47Blocks41 : Fin 12 → Ball := ![⟨155913160,13356117,3269⟩,⟨0,0,2449⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell41Block0 : fourCells 2 10654 41 0 = fast47Blocks41 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell41Block1 : fourCells 2 10654 41 1 = fast47Blocks41 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell41Block2 : fourCells 2 10654 41 2 = fast47Blocks41 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell41Block3 : fourCells 2 10654 41 3 = fast47Blocks41 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell41Block4 : fourCells 2 10654 41 4 = fast47Blocks41 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell41Block5 : fourCells 2 10654 41 5 = fast47Blocks41 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell41Block6 : fourCells 2 10654 41 6 = fast47Blocks41 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell41Block7 : fourCells 2 10654 41 7 = fast47Blocks41 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell41Block8 : fourCells 2 10654 41 8 = fast47Blocks41 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell41Block9 : fourCells 2 10654 41 9 = fast47Blocks41 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell41Block10 : fourCells 2 10654 41 10 = fast47Blocks41 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell41Block11 : fourCells 2 10654 41 11 = fast47Blocks41 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell41 : weightedShellBall 2 10654 41 = fast47Shells 41 := by
  apply shell_from_blocks 2 10654 41 fast47Blocks41 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast47Shell41Block0
  · exact fast47Shell41Block1
  · exact fast47Shell41Block2
  · exact fast47Shell41Block3
  · exact fast47Shell41Block4
  · exact fast47Shell41Block5
  · exact fast47Shell41Block6
  · exact fast47Shell41Block7
  · exact fast47Shell41Block8
  · exact fast47Shell41Block9
  · exact fast47Shell41Block10
  · exact fast47Shell41Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell42 : weightedShellBall 2 10654 42 = fast47Shells 42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell43 : weightedShellBall 2 10654 43 = fast47Shells 43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell44 : weightedShellBall 2 10654 44 = fast47Shells 44 := by decide +kernel

private def fast47Blocks45 : Fin 12 → Ball := ![⟨442,19,6717⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell45Block0 : fourCells 2 10654 45 0 = fast47Blocks45 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell45Block1 : fourCells 2 10654 45 1 = fast47Blocks45 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell45Block2 : fourCells 2 10654 45 2 = fast47Blocks45 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell45Block3 : fourCells 2 10654 45 3 = fast47Blocks45 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell45Block4 : fourCells 2 10654 45 4 = fast47Blocks45 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell45Block5 : fourCells 2 10654 45 5 = fast47Blocks45 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell45Block6 : fourCells 2 10654 45 6 = fast47Blocks45 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell45Block7 : fourCells 2 10654 45 7 = fast47Blocks45 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell45Block8 : fourCells 2 10654 45 8 = fast47Blocks45 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell45Block9 : fourCells 2 10654 45 9 = fast47Blocks45 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell45Block10 : fourCells 2 10654 45 10 = fast47Blocks45 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell45Block11 : fourCells 2 10654 45 11 = fast47Blocks45 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell45 : weightedShellBall 2 10654 45 = fast47Shells 45 := by
  apply shell_from_blocks 2 10654 45 fast47Blocks45 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast47Shell45Block0
  · exact fast47Shell45Block1
  · exact fast47Shell45Block2
  · exact fast47Shell45Block3
  · exact fast47Shell45Block4
  · exact fast47Shell45Block5
  · exact fast47Shell45Block6
  · exact fast47Shell45Block7
  · exact fast47Shell45Block8
  · exact fast47Shell45Block9
  · exact fast47Shell45Block10
  · exact fast47Shell45Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell46 : weightedShellBall 2 10654 46 = fast47Shells 46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell47 : weightedShellBall 2 10654 47 = fast47Shells 47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell48 : weightedShellBall 2 10654 48 = fast47Shells 48 := by decide +kernel

private def fast47Blocks49 : Fin 12 → Ball := ![⟨0,0,8857⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell49Block0 : fourCells 2 10654 49 0 = fast47Blocks49 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell49Block1 : fourCells 2 10654 49 1 = fast47Blocks49 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell49Block2 : fourCells 2 10654 49 2 = fast47Blocks49 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell49Block3 : fourCells 2 10654 49 3 = fast47Blocks49 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell49Block4 : fourCells 2 10654 49 4 = fast47Blocks49 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell49Block5 : fourCells 2 10654 49 5 = fast47Blocks49 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell49Block6 : fourCells 2 10654 49 6 = fast47Blocks49 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell49Block7 : fourCells 2 10654 49 7 = fast47Blocks49 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell49Block8 : fourCells 2 10654 49 8 = fast47Blocks49 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell49Block9 : fourCells 2 10654 49 9 = fast47Blocks49 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell49Block10 : fourCells 2 10654 49 10 = fast47Blocks49 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell49Block11 : fourCells 2 10654 49 11 = fast47Blocks49 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell49 : weightedShellBall 2 10654 49 = fast47Shells 49 := by
  apply shell_from_blocks 2 10654 49 fast47Blocks49 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast47Shell49Block0
  · exact fast47Shell49Block1
  · exact fast47Shell49Block2
  · exact fast47Shell49Block3
  · exact fast47Shell49Block4
  · exact fast47Shell49Block5
  · exact fast47Shell49Block6
  · exact fast47Shell49Block7
  · exact fast47Shell49Block8
  · exact fast47Shell49Block9
  · exact fast47Shell49Block10
  · exact fast47Shell49Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast47Blocks50 : Fin 12 → Ball := ![⟨0,0,9575⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell50Block0 : fourCells 2 10654 50 0 = fast47Blocks50 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell50Block1 : fourCells 2 10654 50 1 = fast47Blocks50 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell50Block2 : fourCells 2 10654 50 2 = fast47Blocks50 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell50Block3 : fourCells 2 10654 50 3 = fast47Blocks50 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell50Block4 : fourCells 2 10654 50 4 = fast47Blocks50 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell50Block5 : fourCells 2 10654 50 5 = fast47Blocks50 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell50Block6 : fourCells 2 10654 50 6 = fast47Blocks50 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell50Block7 : fourCells 2 10654 50 7 = fast47Blocks50 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell50Block8 : fourCells 2 10654 50 8 = fast47Blocks50 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell50Block9 : fourCells 2 10654 50 9 = fast47Blocks50 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell50Block10 : fourCells 2 10654 50 10 = fast47Blocks50 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell50Block11 : fourCells 2 10654 50 11 = fast47Blocks50 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell50 : weightedShellBall 2 10654 50 = fast47Shells 50 := by
  apply shell_from_blocks 2 10654 50 fast47Blocks50 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast47Shell50Block0
  · exact fast47Shell50Block1
  · exact fast47Shell50Block2
  · exact fast47Shell50Block3
  · exact fast47Shell50Block4
  · exact fast47Shell50Block5
  · exact fast47Shell50Block6
  · exact fast47Shell50Block7
  · exact fast47Shell50Block8
  · exact fast47Shell50Block9
  · exact fast47Shell50Block10
  · exact fast47Shell50Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell51 : weightedShellBall 2 10654 51 = fast47Shells 51 := by decide +kernel

private def fast47Blocks52 : Fin 12 → Ball := ![⟨0,0,7600⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell52Block0 : fourCells 2 10654 52 0 = fast47Blocks52 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell52Block1 : fourCells 2 10654 52 1 = fast47Blocks52 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell52Block2 : fourCells 2 10654 52 2 = fast47Blocks52 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell52Block3 : fourCells 2 10654 52 3 = fast47Blocks52 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell52Block4 : fourCells 2 10654 52 4 = fast47Blocks52 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell52Block5 : fourCells 2 10654 52 5 = fast47Blocks52 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell52Block6 : fourCells 2 10654 52 6 = fast47Blocks52 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell52Block7 : fourCells 2 10654 52 7 = fast47Blocks52 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell52Block8 : fourCells 2 10654 52 8 = fast47Blocks52 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell52Block9 : fourCells 2 10654 52 9 = fast47Blocks52 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell52Block10 : fourCells 2 10654 52 10 = fast47Blocks52 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell52Block11 : fourCells 2 10654 52 11 = fast47Blocks52 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell52 : weightedShellBall 2 10654 52 = fast47Shells 52 := by
  apply shell_from_blocks 2 10654 52 fast47Blocks52 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast47Shell52Block0
  · exact fast47Shell52Block1
  · exact fast47Shell52Block2
  · exact fast47Shell52Block3
  · exact fast47Shell52Block4
  · exact fast47Shell52Block5
  · exact fast47Shell52Block6
  · exact fast47Shell52Block7
  · exact fast47Shell52Block8
  · exact fast47Shell52Block9
  · exact fast47Shell52Block10
  · exact fast47Shell52Block11

private def fast47Blocks53 : Fin 12 → Ball := ![⟨0,0,9160⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell53Block0 : fourCells 2 10654 53 0 = fast47Blocks53 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell53Block1 : fourCells 2 10654 53 1 = fast47Blocks53 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell53Block2 : fourCells 2 10654 53 2 = fast47Blocks53 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell53Block3 : fourCells 2 10654 53 3 = fast47Blocks53 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell53Block4 : fourCells 2 10654 53 4 = fast47Blocks53 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell53Block5 : fourCells 2 10654 53 5 = fast47Blocks53 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell53Block6 : fourCells 2 10654 53 6 = fast47Blocks53 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell53Block7 : fourCells 2 10654 53 7 = fast47Blocks53 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell53Block8 : fourCells 2 10654 53 8 = fast47Blocks53 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell53Block9 : fourCells 2 10654 53 9 = fast47Blocks53 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell53Block10 : fourCells 2 10654 53 10 = fast47Blocks53 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell53Block11 : fourCells 2 10654 53 11 = fast47Blocks53 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell53 : weightedShellBall 2 10654 53 = fast47Shells 53 := by
  apply shell_from_blocks 2 10654 53 fast47Blocks53 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast47Shell53Block0
  · exact fast47Shell53Block1
  · exact fast47Shell53Block2
  · exact fast47Shell53Block3
  · exact fast47Shell53Block4
  · exact fast47Shell53Block5
  · exact fast47Shell53Block6
  · exact fast47Shell53Block7
  · exact fast47Shell53Block8
  · exact fast47Shell53Block9
  · exact fast47Shell53Block10
  · exact fast47Shell53Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell54 : weightedShellBall 2 10654 54 = fast47Shells 54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell55 : weightedShellBall 2 10654 55 = fast47Shells 55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell56 : weightedShellBall 2 10654 56 = fast47Shells 56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell57 : weightedShellBall 2 10654 57 = fast47Shells 57 := by decide +kernel

private def fast47Blocks58 : Fin 12 → Ball := ![⟨0,0,10069⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell58Block0 : fourCells 2 10654 58 0 = fast47Blocks58 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell58Block1 : fourCells 2 10654 58 1 = fast47Blocks58 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell58Block2 : fourCells 2 10654 58 2 = fast47Blocks58 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell58Block3 : fourCells 2 10654 58 3 = fast47Blocks58 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell58Block4 : fourCells 2 10654 58 4 = fast47Blocks58 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell58Block5 : fourCells 2 10654 58 5 = fast47Blocks58 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell58Block6 : fourCells 2 10654 58 6 = fast47Blocks58 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell58Block7 : fourCells 2 10654 58 7 = fast47Blocks58 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell58Block8 : fourCells 2 10654 58 8 = fast47Blocks58 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell58Block9 : fourCells 2 10654 58 9 = fast47Blocks58 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell58Block10 : fourCells 2 10654 58 10 = fast47Blocks58 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell58Block11 : fourCells 2 10654 58 11 = fast47Blocks58 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell58 : weightedShellBall 2 10654 58 = fast47Shells 58 := by
  apply shell_from_blocks 2 10654 58 fast47Blocks58 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast47Shell58Block0
  · exact fast47Shell58Block1
  · exact fast47Shell58Block2
  · exact fast47Shell58Block3
  · exact fast47Shell58Block4
  · exact fast47Shell58Block5
  · exact fast47Shell58Block6
  · exact fast47Shell58Block7
  · exact fast47Shell58Block8
  · exact fast47Shell58Block9
  · exact fast47Shell58Block10
  · exact fast47Shell58Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell59 : weightedShellBall 2 10654 59 = fast47Shells 59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shell60 : weightedShellBall 2 10654 60 = fast47Shells 60 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast47Shells_correct : ∀ n : Fin 61, weightedShellBall 2 10654 n.val = fast47Shells n := by
  intro n
  fin_cases n
  · exact fast47Shell0
  · exact fast47Shell1
  · exact fast47Shell2
  · exact fast47Shell3
  · exact fast47Shell4
  · exact fast47Shell5
  · exact fast47Shell6
  · exact fast47Shell7
  · exact fast47Shell8
  · exact fast47Shell9
  · exact fast47Shell10
  · exact fast47Shell11
  · exact fast47Shell12
  · exact fast47Shell13
  · exact fast47Shell14
  · exact fast47Shell15
  · exact fast47Shell16
  · exact fast47Shell17
  · exact fast47Shell18
  · exact fast47Shell19
  · exact fast47Shell20
  · exact fast47Shell21
  · exact fast47Shell22
  · exact fast47Shell23
  · exact fast47Shell24
  · exact fast47Shell25
  · exact fast47Shell26
  · exact fast47Shell27
  · exact fast47Shell28
  · exact fast47Shell29
  · exact fast47Shell30
  · exact fast47Shell31
  · exact fast47Shell32
  · exact fast47Shell33
  · exact fast47Shell34
  · exact fast47Shell35
  · exact fast47Shell36
  · exact fast47Shell37
  · exact fast47Shell38
  · exact fast47Shell39
  · exact fast47Shell40
  · exact fast47Shell41
  · exact fast47Shell42
  · exact fast47Shell43
  · exact fast47Shell44
  · exact fast47Shell45
  · exact fast47Shell46
  · exact fast47Shell47
  · exact fast47Shell48
  · exact fast47Shell49
  · exact fast47Shell50
  · exact fast47Shell51
  · exact fast47Shell52
  · exact fast47Shell53
  · exact fast47Shell54
  · exact fast47Shell55
  · exact fast47Shell56
  · exact fast47Shell57
  · exact fast47Shell58
  · exact fast47Shell59
  · exact fast47Shell60

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private def endpointCert47 : endpointGuard 2 3 true := by
  have h := endpointSum_eq_table 2 10654 fast47Shells fast47Shells_correct
  unfold endpointGuard
  rw [show endpointMilli 2 3 true = 10654 by decide, h]
  decide +kernel

end A263979EndpointRuntime
theorem OMA.solution : OMA.R_oeis_a263979_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro i hlo hhi
  have h (b : Bool) : A263979Quadrature.endpointGuard 2 i b := by
    apply (A263979EndpointRuntime.endpointGuard_agrees 2 i b).mp
    have ih : i=2 ∨ i=3 := by
      have e : i.val = 2 ∨ i.val = 3 := by omega
      rcases e with e|e
      · exact Or.inl (Fin.ext e)
      · exact Or.inr (Fin.ext e)
    rcases ih with rfl|rfl <;> cases b
    · exact A263979EndpointRuntime.endpointCert44
    · exact A263979EndpointRuntime.endpointCert45
    · exact A263979EndpointRuntime.endpointCert46
    · exact A263979EndpointRuntime.endpointCert47
  simpa [A263979Hecke.thetaUpper,A263979Hecke.harmonicTheta,
    A263979Hecke.thetaGeneratorTerm,A263979Known.left,A263979Known.right,
    A263979Known.upperMillis] using A263979Quadrature.sign_at 2 i h
