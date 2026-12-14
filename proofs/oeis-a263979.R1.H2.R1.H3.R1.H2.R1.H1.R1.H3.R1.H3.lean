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

def fast48Shells : Fin 61 → Ball := ![⟨0,0,0⟩,⟨-5444209329324047853404582078774070282783245058684964940793471204,20849147254901945027115536482170163061080227164234387045308423620,79014264761664⟩,⟨1348282852947545310488026620266045310921676917343641561214312192,-62767623457914900296849244888047618208919630905152797912106351360,57251936786176⟩,⟨0,0,0⟩,⟨3169933520605036271387386873872286458684067717844845705260810240,6063574124405191901778005971122165420528073129175888427354062848,41676547604480⟩,⟨926798325969851273337500644931975547512808318056562752305894136,1176245381625422910191393668045434014661095590939914158767359792,275925367355568⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-771169421765131331005293892933874252859905123942058857332736,-502509790443133173129310193111630777064697885232304034414592,30061560332288⟩,⟨62864282701606624558824117961314528910760819262908663410572,35397260854459980984812321210972820715525806732680038554240,80263289767140⟩,⟨-7134223001382923634616114545341417316863529371381813364736,-3539490015782189815302511404696274968199777628050806654976,194657216244736⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨2128350479311086900726927756795656208681340413415807736,779871009018244616698746907113856677421249888128158968,1408265406389576⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨344191792031883113194218113847845029528754767003648,100088257609497776832203999324500242639601086234624,21103858679808⟩,⟨-39564131667649756405039800072444223649936096038544,-10765456996483110581773821750705547627381626045632,84281460337368⟩,⟨-1163294224466596092426243463894155350020426407936,-297426046578900847570736230865454406087258738176,55407137336064⟩,⟨0,0,0⟩,⟨5545238954321692579056334112705377337774505984,1265117998914427564637971701936347647641681920,136230082838528⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨2141570439718508134405499982586171025592,385008937978254200116711257265893095340,970717476576480⟩,⟨-127585236964078488555211174780288699904,-22004392483459932916535418206174717440,1069522327046656⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-3614484426362832007703342827359480,-555608333841522950243233594141704,503191057258952⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-1633841937057652376631731290112,-226523250307584063128419172352,16441134809088⟩,⟨0,0,0⟩,⟨8086101105205853543283108352,1052306487848978634222540800,65005327109632⟩,⟨0,0,0⟩,⟨10244744821699999727173632,1256153757302640884613120,43918760411136⟩,⟨-405459289081667611124824,-48318526214170589590368,35318997345704⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-90827329407547342848,-9982560622738407424,113996201984000⟩,⟨-1419303119391139360,-152051477744187560,62007527042048⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨21636234316872,2798219680704,359821070013384⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,602040628094696⟩,⟨0,0,916588616117760⟩,⟨0,0,0⟩,⟨0,0,1032924600795136⟩,⟨0,0,1903314063501536⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,517266734259200⟩,⟨0,0,0⟩,⟨0,0,0⟩]

end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell0 : weightedShellBall 2 13323 0 = fast48Shells 0 := by decide +kernel

private def fast48Blocks1 : Fin 12 → Ball := ![⟨-12202003258047080604240000269321295539148317611654362162528583781,-6724345318597974134106673295436255908388164657139350751463688330,3243⟩,⟨14563460652467639354786014907587788337434622790794323034312153563,33819090266294780776641197143632471087627359546325043318813440193,5482⟩,⟨9140378200273178041681573694441322685053095338893042464036340500,-18476162611213300673070016868649440870610140267754552721426930360,9307⟩,⟨-15459244698959433800005200599644355058387280681616205376206146848,-5634026191988887319798617502968733093722959330415414012083756057,7560⟩,⟨2535793773915029946363397411803843515531178631973435373407996268,2260550013965532938739997543073142233417139658931402021033431099,77069⟩,⟨61213831983861245645845508329810376381122469233418357757476265,-32814411752393386875174147200507956192542419837569188671097828,463638⟩,⟨-650823730042640032987709759436195717737101610255823073412631,-4951657265846350228926432932977689318414493205923281698102,9794895⟩,⟨-10234481957534746618268068153702133961333001550172317119,18675158447203305243418674384518093866808675742053028882,57926466⟩,⟨318449984953568316663836626447851109126989790321582,-164545604865459338701038908884880729486767556713836,2631183840⟩,⟨4586820210230036063875491903208030771476,-39609555176787740140618554555163868496476,13957633732⟩,⟨-1604802872865952665750552967076,1692959614307917610207779586720,3542746927976⟩,⟨0,0,16194162157208⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell1Block0 : fourCells 2 13323 1 0 = fast48Blocks1 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell1Block1 : fourCells 2 13323 1 1 = fast48Blocks1 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell1Block2 : fourCells 2 13323 1 2 = fast48Blocks1 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell1Block3 : fourCells 2 13323 1 3 = fast48Blocks1 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell1Block4 : fourCells 2 13323 1 4 = fast48Blocks1 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell1Block5 : fourCells 2 13323 1 5 = fast48Blocks1 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell1Block6 : fourCells 2 13323 1 6 = fast48Blocks1 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell1Block7 : fourCells 2 13323 1 7 = fast48Blocks1 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell1Block8 : fourCells 2 13323 1 8 = fast48Blocks1 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell1Block9 : fourCells 2 13323 1 9 = fast48Blocks1 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell1Block10 : fourCells 2 13323 1 10 = fast48Blocks1 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell1Block11 : fourCells 2 13323 1 11 = fast48Blocks1 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell1 : weightedShellBall 2 13323 1 = fast48Shells 1 := by
  apply shell_from_blocks 2 13323 1 fast48Blocks1 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast48Shell1Block0
  · exact fast48Shell1Block1
  · exact fast48Shell1Block2
  · exact fast48Shell1Block3
  · exact fast48Shell1Block4
  · exact fast48Shell1Block5
  · exact fast48Shell1Block6
  · exact fast48Shell1Block7
  · exact fast48Shell1Block8
  · exact fast48Shell1Block9
  · exact fast48Shell1Block10
  · exact fast48Shell1Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast48Blocks2 : Fin 12 → Ball := ![⟨-137719185863895074171099390871390139486615132383332993584330760,181391688625501535016365096611939693555916807655494276717032446,139⟩,⟨155974421713236237549242423441773445890323504723160822147646259,93381669722997599742274450218979195339520712489775781414482813,136⟩,⟨-22796398063317049917780649307259543860417400185649769193244123,-29817054006705947763068903727412377878798721842839620317804235,968⟩,⟨-732618782038025999656790348968052846001785915614414155773276,228313383455686883150628058074675032738934953565397103283517,5185⟩,⟨7050951686230115400264256219708990554335713010501590371785,1411588498116849228667082017811674679692865634746854783930,107217⟩,⟨150005131965714331255885214647232186952341020473145710,-181268032317084166041602182257429298349450977940800818,656494⟩,⟨-3798410913910005268967151822051836021544988455870,1120873701170457524087147298676343406940678909628,28145751⟩,⟨-132406405926622924415455793243654239694,420184415121034649639788547611316198694,160632369⟩,⟨20943882957929526021516386562,-15019984135680881038981920540,36981844942⟩,⟨0,0,186468984870⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell2Block0 : fourCells 2 13323 2 0 = fast48Blocks2 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell2Block1 : fourCells 2 13323 2 1 = fast48Blocks2 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell2Block2 : fourCells 2 13323 2 2 = fast48Blocks2 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell2Block3 : fourCells 2 13323 2 3 = fast48Blocks2 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell2Block4 : fourCells 2 13323 2 4 = fast48Blocks2 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell2Block5 : fourCells 2 13323 2 5 = fast48Blocks2 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell2Block6 : fourCells 2 13323 2 6 = fast48Blocks2 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell2Block7 : fourCells 2 13323 2 7 = fast48Blocks2 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell2Block8 : fourCells 2 13323 2 8 = fast48Blocks2 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell2Block9 : fourCells 2 13323 2 9 = fast48Blocks2 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell2Block10 : fourCells 2 13323 2 10 = fast48Blocks2 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell2Block11 : fourCells 2 13323 2 11 = fast48Blocks2 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell2 : weightedShellBall 2 13323 2 = fast48Shells 2 := by
  apply shell_from_blocks 2 13323 2 fast48Blocks2 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast48Shell2Block0
  · exact fast48Shell2Block1
  · exact fast48Shell2Block2
  · exact fast48Shell2Block3
  · exact fast48Shell2Block4
  · exact fast48Shell2Block5
  · exact fast48Shell2Block6
  · exact fast48Shell2Block7
  · exact fast48Shell2Block8
  · exact fast48Shell2Block9
  · exact fast48Shell2Block10
  · exact fast48Shell2Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell3 : weightedShellBall 2 13323 3 = fast48Shells 3 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast48Blocks4 : Fin 12 → Ball := ![⟨185125858222674453302144163873491949105043482897359081318849,371069845155895757258125626607545432714909084529905537605825,76⟩,⟨8425087557482225030411984865529739596300472990104761980908,-948626344364356539637020099869689796535030348014522553928,121⟩,⟨-73556042245630844273670008680952603621295796157932678392,-30026348747005989983553541092471524127649943076614626784,1301⟩,⟨-2005713614548472412373957786110520829944093442523658,1653747667600607038157953098006751730701764285373678,7296⟩,⟨43550421234182528148001716173395523491544574162,-4236292852561212460465202221674249722553445972,307997⟩,⟨2313241463353420677683102485803682830,-4282651201669184902048165290071690354,1820076⟩,⟨-258573511666228948745476964,119266403488425110723233657,396078552⟩,⟨0,0,2145519176⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell4Block0 : fourCells 2 13323 4 0 = fast48Blocks4 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell4Block1 : fourCells 2 13323 4 1 = fast48Blocks4 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell4Block2 : fourCells 2 13323 4 2 = fast48Blocks4 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell4Block3 : fourCells 2 13323 4 3 = fast48Blocks4 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell4Block4 : fourCells 2 13323 4 4 = fast48Blocks4 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell4Block5 : fourCells 2 13323 4 5 = fast48Blocks4 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell4Block6 : fourCells 2 13323 4 6 = fast48Blocks4 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell4Block7 : fourCells 2 13323 4 7 = fast48Blocks4 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell4Block8 : fourCells 2 13323 4 8 = fast48Blocks4 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell4Block9 : fourCells 2 13323 4 9 = fast48Blocks4 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell4Block10 : fourCells 2 13323 4 10 = fast48Blocks4 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell4Block11 : fourCells 2 13323 4 11 = fast48Blocks4 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell4 : weightedShellBall 2 13323 4 = fast48Shells 4 := by
  apply shell_from_blocks 2 13323 4 fast48Blocks4 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast48Shell4Block0
  · exact fast48Shell4Block1
  · exact fast48Shell4Block2
  · exact fast48Shell4Block3
  · exact fast48Shell4Block4
  · exact fast48Shell4Block5
  · exact fast48Shell4Block6
  · exact fast48Shell4Block7
  · exact fast48Shell4Block8
  · exact fast48Shell4Block9
  · exact fast48Shell4Block10
  · exact fast48Shell4Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast48Blocks5 : Fin 12 → Ball := ![⟨9796737105710675411149934358647286341387354962058979704458,12526440114791922434089275538724540501512747375750661268775,78⟩,⟨60418290836340242920377458939975787773559128612577926549,-16353414355917757210467160047387133857889693244552281741,125⟩,⟨-115428229026249152457223453960517020716272345170110455,-32016371099386019685449207718967592262650844225156581,1613⟩,⟨-119962708547009337642255356502228595224399463762,115973122682583964039625024724746389345215505596,9085⟩,⟨119521912389758134926655718229091347454286,-18755336732193283035439474414394675587157,571257⟩,⟨11087977844240625570669948307,-22553226526720532355685537506,3327076⟩,⟨-2462425764666544,1221437065059772,1660309110⟩,⟨0,0,1270408638⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell5Block0 : fourCells 2 13323 5 0 = fast48Blocks5 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell5Block1 : fourCells 2 13323 5 1 = fast48Blocks5 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell5Block2 : fourCells 2 13323 5 2 = fast48Blocks5 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell5Block3 : fourCells 2 13323 5 3 = fast48Blocks5 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell5Block4 : fourCells 2 13323 5 4 = fast48Blocks5 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell5Block5 : fourCells 2 13323 5 5 = fast48Blocks5 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell5Block6 : fourCells 2 13323 5 6 = fast48Blocks5 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell5Block7 : fourCells 2 13323 5 7 = fast48Blocks5 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell5Block8 : fourCells 2 13323 5 8 = fast48Blocks5 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell5Block9 : fourCells 2 13323 5 9 = fast48Blocks5 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell5Block10 : fourCells 2 13323 5 10 = fast48Blocks5 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell5Block11 : fourCells 2 13323 5 11 = fast48Blocks5 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell5 : weightedShellBall 2 13323 5 = fast48Shells 5 := by
  apply shell_from_blocks 2 13323 5 fast48Blocks5 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast48Shell5Block0
  · exact fast48Shell5Block1
  · exact fast48Shell5Block2
  · exact fast48Shell5Block3
  · exact fast48Shell5Block4
  · exact fast48Shell5Block5
  · exact fast48Shell5Block6
  · exact fast48Shell5Block7
  · exact fast48Shell5Block8
  · exact fast48Shell5Block9
  · exact fast48Shell5Block10
  · exact fast48Shell5Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell6 : weightedShellBall 2 13323 6 = fast48Shells 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell7 : weightedShellBall 2 13323 7 = fast48Shells 7 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast48Blocks8 : Fin 12 → Ball := ![⟨735419259758376594653461315592972706918517845659896330,479244439025762085473380420623387272086765643661953697,83⟩,⟨25211858238339865558165198234879684120588497429527,-13758092559254628907695396976789273211095927339384,146⟩,⟨-481350222146258283557776388728495559210746917,-44899862737584847179080761178570229857631356,3527⟩,⟨-34033348292895088438712207871035135,41639451504769467357061253683171719,20022⟩,⟨3054295895136811049130856,-754530078721324932057109,4338040⟩,⟨0,0,24307120⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell8Block0 : fourCells 2 13323 8 0 = fast48Blocks8 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell8Block1 : fourCells 2 13323 8 1 = fast48Blocks8 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell8Block2 : fourCells 2 13323 8 2 = fast48Blocks8 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell8Block3 : fourCells 2 13323 8 3 = fast48Blocks8 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell8Block4 : fourCells 2 13323 8 4 = fast48Blocks8 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell8Block5 : fourCells 2 13323 8 5 = fast48Blocks8 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell8Block6 : fourCells 2 13323 8 6 = fast48Blocks8 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell8Block7 : fourCells 2 13323 8 7 = fast48Blocks8 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell8Block8 : fourCells 2 13323 8 8 = fast48Blocks8 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell8Block9 : fourCells 2 13323 8 9 = fast48Blocks8 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell8Block10 : fourCells 2 13323 8 10 = fast48Blocks8 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell8Block11 : fourCells 2 13323 8 11 = fast48Blocks8 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell8 : weightedShellBall 2 13323 8 = fast48Shells 8 := by
  apply shell_from_blocks 2 13323 8 fast48Blocks8 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast48Shell8Block0
  · exact fast48Shell8Block1
  · exact fast48Shell8Block2
  · exact fast48Shell8Block3
  · exact fast48Shell8Block4
  · exact fast48Shell8Block5
  · exact fast48Shell8Block6
  · exact fast48Shell8Block7
  · exact fast48Shell8Block8
  · exact fast48Shell8Block9
  · exact fast48Shell8Block10
  · exact fast48Shell8Block11

private def fast48Blocks9 : Fin 12 → Ball := ![⟨29572363852905322205757641289517352538047593774266347,16651666088227278387828747650497345203700856905437652,84⟩,⟨195802494619503961152967809007570667988741706394,-118289618226722853457854690997950865328557367810,162⟩,⟨-797349625729627768114278971199499139265504,-48166738517840308283925812027318485391905,4738⟩,⟨-2365526680723493488260179174569,3023646359244624441981771247731,26883⟩,⟨9389547314617816855,-2477229222828037508,8833515⟩,⟨0,0,28892003⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell9Block0 : fourCells 2 13323 9 0 = fast48Blocks9 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell9Block1 : fourCells 2 13323 9 1 = fast48Blocks9 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell9Block2 : fourCells 2 13323 9 2 = fast48Blocks9 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell9Block3 : fourCells 2 13323 9 3 = fast48Blocks9 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell9Block4 : fourCells 2 13323 9 4 = fast48Blocks9 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell9Block5 : fourCells 2 13323 9 5 = fast48Blocks9 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell9Block6 : fourCells 2 13323 9 6 = fast48Blocks9 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell9Block7 : fourCells 2 13323 9 7 = fast48Blocks9 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell9Block8 : fourCells 2 13323 9 8 = fast48Blocks9 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell9Block9 : fourCells 2 13323 9 9 = fast48Blocks9 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell9Block10 : fourCells 2 13323 9 10 = fast48Blocks9 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell9Block11 : fourCells 2 13323 9 11 = fast48Blocks9 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell9 : weightedShellBall 2 13323 9 = fast48Shells 9 := by
  apply shell_from_blocks 2 13323 9 fast48Blocks9 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast48Shell9Block0
  · exact fast48Shell9Block1
  · exact fast48Shell9Block2
  · exact fast48Shell9Block3
  · exact fast48Shell9Block4
  · exact fast48Shell9Block5
  · exact fast48Shell9Block6
  · exact fast48Shell9Block7
  · exact fast48Shell9Block8
  · exact fast48Shell9Block9
  · exact fast48Shell9Block10
  · exact fast48Shell9Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast48Blocks10 : Fin 12 → Ball := ![⟨1185570591208749188739703372570306653380383571351072,588196910067219645930368963888141476037959899241628,86⟩,⟨1543530612993972005741534810101220172506990888,-1007993270128829242953747577720947375536648581,167⟩,⟨-1335915047316985430684545216702935585915,-45876923068068911739376792683602684472,6443⟩,⟨-167356474607354147711984263,221563433942757196947134039,36501⟩,⟨29265113215294,-8114751219698,18196453⟩,⟨0,0,14108676⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell10Block0 : fourCells 2 13323 10 0 = fast48Blocks10 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell10Block1 : fourCells 2 13323 10 1 = fast48Blocks10 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell10Block2 : fourCells 2 13323 10 2 = fast48Blocks10 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell10Block3 : fourCells 2 13323 10 3 = fast48Blocks10 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell10Block4 : fourCells 2 13323 10 4 = fast48Blocks10 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell10Block5 : fourCells 2 13323 10 5 = fast48Blocks10 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell10Block6 : fourCells 2 13323 10 6 = fast48Blocks10 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell10Block7 : fourCells 2 13323 10 7 = fast48Blocks10 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell10Block8 : fourCells 2 13323 10 8 = fast48Blocks10 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell10Block9 : fourCells 2 13323 10 9 = fast48Blocks10 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell10Block10 : fourCells 2 13323 10 10 = fast48Blocks10 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell10Block11 : fourCells 2 13323 10 11 = fast48Blocks10 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell10 : weightedShellBall 2 13323 10 = fast48Shells 10 := by
  apply shell_from_blocks 2 13323 10 fast48Blocks10 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast48Shell10Block0
  · exact fast48Shell10Block1
  · exact fast48Shell10Block2
  · exact fast48Shell10Block3
  · exact fast48Shell10Block4
  · exact fast48Shell10Block5
  · exact fast48Shell10Block6
  · exact fast48Shell10Block7
  · exact fast48Shell10Block8
  · exact fast48Shell10Block9
  · exact fast48Shell10Block10
  · exact fast48Shell10Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell11 : weightedShellBall 2 13323 11 = fast48Shells 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell12 : weightedShellBall 2 13323 12 = fast48Shells 12 := by decide +kernel

private def fast48Blocks13 : Fin 12 → Ball := ![⟨76988265597137629093884264857690584378213639667,28210071086045212298660502596819885469659999832,98⟩,⟨809553889346176297232953570767039097941,-616548937469137977875566384190214648627,214⟩,⟨-6621886750169944855990261381767,127089971596862810623210004918,17127⟩,⟨-63879924428554,91010047738908,96007⟩,⟨0,0,50827371⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell13Block0 : fourCells 2 13323 13 0 = fast48Blocks13 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell13Block1 : fourCells 2 13323 13 1 = fast48Blocks13 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell13Block2 : fourCells 2 13323 13 2 = fast48Blocks13 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell13Block3 : fourCells 2 13323 13 3 = fast48Blocks13 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell13Block4 : fourCells 2 13323 13 4 = fast48Blocks13 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell13Block5 : fourCells 2 13323 13 5 = fast48Blocks13 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell13Block6 : fourCells 2 13323 13 6 = fast48Blocks13 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell13Block7 : fourCells 2 13323 13 7 = fast48Blocks13 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell13Block8 : fourCells 2 13323 13 8 = fast48Blocks13 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell13Block9 : fourCells 2 13323 13 9 = fast48Blocks13 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell13Block10 : fourCells 2 13323 13 10 = fast48Blocks13 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell13Block11 : fourCells 2 13323 13 11 = fast48Blocks13 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell13 : weightedShellBall 2 13323 13 = fast48Shells 13 := by
  apply shell_from_blocks 2 13323 13 fast48Blocks13 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast48Shell13Block0
  · exact fast48Shell13Block1
  · exact fast48Shell13Block2
  · exact fast48Shell13Block3
  · exact fast48Shell13Block4
  · exact fast48Shell13Block5
  · exact fast48Shell13Block6
  · exact fast48Shell13Block7
  · exact fast48Shell13Block8
  · exact fast48Shell13Block9
  · exact fast48Shell13Block10
  · exact fast48Shell13Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell14 : weightedShellBall 2 13323 14 = fast48Shells 14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell15 : weightedShellBall 2 13323 15 = fast48Shells 15 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast48Blocks16 : Fin 12 → Ball := ![⟨5128857374210250224470095964133152107410332,1491431260631247382034583813056506934050236,115⟩,⟨456129364320851805095377717176768,-380771724570284312500057585407119,292⟩,⟨-34712619012829115828943,1814056730114802399599,48168⟩,⟨0,0,265897⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell16Block0 : fourCells 2 13323 16 0 = fast48Blocks16 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell16Block1 : fourCells 2 13323 16 1 = fast48Blocks16 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell16Block2 : fourCells 2 13323 16 2 = fast48Blocks16 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell16Block3 : fourCells 2 13323 16 3 = fast48Blocks16 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell16Block4 : fourCells 2 13323 16 4 = fast48Blocks16 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell16Block5 : fourCells 2 13323 16 5 = fast48Blocks16 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell16Block6 : fourCells 2 13323 16 6 = fast48Blocks16 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell16Block7 : fourCells 2 13323 16 7 = fast48Blocks16 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell16Block8 : fourCells 2 13323 16 8 = fast48Blocks16 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell16Block9 : fourCells 2 13323 16 9 = fast48Blocks16 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell16Block10 : fourCells 2 13323 16 10 = fast48Blocks16 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell16Block11 : fourCells 2 13323 16 11 = fast48Blocks16 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell16 : weightedShellBall 2 13323 16 = fast48Shells 16 := by
  apply shell_from_blocks 2 13323 16 fast48Blocks16 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast48Shell16Block0
  · exact fast48Shell16Block1
  · exact fast48Shell16Block2
  · exact fast48Shell16Block3
  · exact fast48Shell16Block4
  · exact fast48Shell16Block5
  · exact fast48Shell16Block6
  · exact fast48Shell16Block7
  · exact fast48Shell16Block8
  · exact fast48Shell16Block9
  · exact fast48Shell16Block10
  · exact fast48Shell16Block11

private def fast48Blocks17 : Fin 12 → Ball := ![⟨209134685899443264262529987343864621738854,56905848120361052038293836475511618002189,125⟩,⟨3810246206429308283969539185020,-3254609594093222252550777373693,326⟩,⟨-60845475176372331252,3689781962189708120,68581⟩,⟨0,0,376477⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell17Block0 : fourCells 2 13323 17 0 = fast48Blocks17 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell17Block1 : fourCells 2 13323 17 1 = fast48Blocks17 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell17Block2 : fourCells 2 13323 17 2 = fast48Blocks17 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell17Block3 : fourCells 2 13323 17 3 = fast48Blocks17 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell17Block4 : fourCells 2 13323 17 4 = fast48Blocks17 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell17Block5 : fourCells 2 13323 17 5 = fast48Blocks17 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell17Block6 : fourCells 2 13323 17 6 = fast48Blocks17 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell17Block7 : fourCells 2 13323 17 7 = fast48Blocks17 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell17Block8 : fourCells 2 13323 17 8 = fast48Blocks17 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell17Block9 : fourCells 2 13323 17 9 = fast48Blocks17 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell17Block10 : fourCells 2 13323 17 10 = fast48Blocks17 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell17Block11 : fourCells 2 13323 17 11 = fast48Blocks17 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell17 : weightedShellBall 2 13323 17 = fast48Shells 17 := by
  apply shell_from_blocks 2 13323 17 fast48Blocks17 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast48Shell17Block0
  · exact fast48Shell17Block1
  · exact fast48Shell17Block2
  · exact fast48Shell17Block3
  · exact fast48Shell17Block4
  · exact fast48Shell17Block5
  · exact fast48Shell17Block6
  · exact fast48Shell17Block7
  · exact fast48Shell17Block8
  · exact fast48Shell17Block9
  · exact fast48Shell17Block10
  · exact fast48Shell17Block11

private def fast48Blocks18 : Fin 12 → Ball := ![⟨8550559825654491769031231554611769684636,2186170232375076333623642672663966119592,134⟩,⟨31973870691842912290183770078,-27870461620570781148652526498,369⟩,⟨-107042791761851098,7287204772500712,97974⟩,⟨0,0,308782⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell18Block0 : fourCells 2 13323 18 0 = fast48Blocks18 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell18Block1 : fourCells 2 13323 18 1 = fast48Blocks18 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell18Block2 : fourCells 2 13323 18 2 = fast48Blocks18 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell18Block3 : fourCells 2 13323 18 3 = fast48Blocks18 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell18Block4 : fourCells 2 13323 18 4 = fast48Blocks18 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell18Block5 : fourCells 2 13323 18 5 = fast48Blocks18 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell18Block6 : fourCells 2 13323 18 6 = fast48Blocks18 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell18Block7 : fourCells 2 13323 18 7 = fast48Blocks18 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell18Block8 : fourCells 2 13323 18 8 = fast48Blocks18 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell18Block9 : fourCells 2 13323 18 9 = fast48Blocks18 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell18Block10 : fourCells 2 13323 18 10 = fast48Blocks18 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell18Block11 : fourCells 2 13323 18 11 = fast48Blocks18 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell18 : weightedShellBall 2 13323 18 = fast48Shells 18 := by
  apply shell_from_blocks 2 13323 18 fast48Blocks18 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast48Shell18Block0
  · exact fast48Shell18Block1
  · exact fast48Shell18Block2
  · exact fast48Shell18Block3
  · exact fast48Shell18Block4
  · exact fast48Shell18Block5
  · exact fast48Shell18Block6
  · exact fast48Shell18Block7
  · exact fast48Shell18Block8
  · exact fast48Shell18Block9
  · exact fast48Shell18Block10
  · exact fast48Shell18Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell19 : weightedShellBall 2 13323 19 = fast48Shells 19 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast48Blocks20 : Fin 12 → Ball := ![⟨14398644006660323817267182335771973654,3284977228727887158438645631559933588,158⟩,⟨2278042988447630311515442,-2054741737140616821011551,478⟩,⟨-334449956550,26985038068,201731⟩,⟨0,0,151365⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell20Block0 : fourCells 2 13323 20 0 = fast48Blocks20 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell20Block1 : fourCells 2 13323 20 1 = fast48Blocks20 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell20Block2 : fourCells 2 13323 20 2 = fast48Blocks20 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell20Block3 : fourCells 2 13323 20 3 = fast48Blocks20 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell20Block4 : fourCells 2 13323 20 4 = fast48Blocks20 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell20Block5 : fourCells 2 13323 20 5 = fast48Blocks20 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell20Block6 : fourCells 2 13323 20 6 = fast48Blocks20 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell20Block7 : fourCells 2 13323 20 7 = fast48Blocks20 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell20Block8 : fourCells 2 13323 20 8 = fast48Blocks20 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell20Block9 : fourCells 2 13323 20 9 = fast48Blocks20 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell20Block10 : fourCells 2 13323 20 10 = fast48Blocks20 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell20Block11 : fourCells 2 13323 20 11 = fast48Blocks20 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell20 : weightedShellBall 2 13323 20 = fast48Shells 20 := by
  apply shell_from_blocks 2 13323 20 fast48Blocks20 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast48Shell20Block0
  · exact fast48Shell20Block1
  · exact fast48Shell20Block2
  · exact fast48Shell20Block3
  · exact fast48Shell20Block4
  · exact fast48Shell20Block5
  · exact fast48Shell20Block6
  · exact fast48Shell20Block7
  · exact fast48Shell20Block8
  · exact fast48Shell20Block9
  · exact fast48Shell20Block10
  · exact fast48Shell20Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell21 : weightedShellBall 2 13323 21 = fast48Shells 21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell22 : weightedShellBall 2 13323 22 = fast48Shells 22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell23 : weightedShellBall 2 13323 23 = fast48Shells 23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell24 : weightedShellBall 2 13323 24 = fast48Shells 24 := by decide +kernel

private def fast48Blocks25 : Fin 12 → Ball := ![⟨1736081456333513133718133556971,312110620015171500412168037711,276⟩,⟨102814173744047,-98543333842726,986⟩,⟨0,0,785658⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell25Block0 : fourCells 2 13323 25 0 = fast48Blocks25 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell25Block1 : fourCells 2 13323 25 1 = fast48Blocks25 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell25Block2 : fourCells 2 13323 25 2 = fast48Blocks25 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell25Block3 : fourCells 2 13323 25 3 = fast48Blocks25 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell25Block4 : fourCells 2 13323 25 4 = fast48Blocks25 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell25Block5 : fourCells 2 13323 25 5 = fast48Blocks25 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell25Block6 : fourCells 2 13323 25 6 = fast48Blocks25 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell25Block7 : fourCells 2 13323 25 7 = fast48Blocks25 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell25Block8 : fourCells 2 13323 25 8 = fast48Blocks25 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell25Block9 : fourCells 2 13323 25 9 = fast48Blocks25 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell25Block10 : fourCells 2 13323 25 10 = fast48Blocks25 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell25Block11 : fourCells 2 13323 25 11 = fast48Blocks25 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell25 : weightedShellBall 2 13323 25 = fast48Shells 25 := by
  apply shell_from_blocks 2 13323 25 fast48Blocks25 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast48Shell25Block0
  · exact fast48Shell25Block1
  · exact fast48Shell25Block2
  · exact fast48Shell25Block3
  · exact fast48Shell25Block4
  · exact fast48Shell25Block5
  · exact fast48Shell25Block6
  · exact fast48Shell25Block7
  · exact fast48Shell25Block8
  · exact fast48Shell25Block9
  · exact fast48Shell25Block10
  · exact fast48Shell25Block11

private def fast48Blocks26 : Fin 12 → Ball := ![⟨72111054344321587487876351525,12436861661630269009216404856,313⟩,⟨882963335162,-854159719661,1151⟩,⟨0,0,603029⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell26Block0 : fourCells 2 13323 26 0 = fast48Blocks26 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell26Block1 : fourCells 2 13323 26 1 = fast48Blocks26 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell26Block2 : fourCells 2 13323 26 2 = fast48Blocks26 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell26Block3 : fourCells 2 13323 26 3 = fast48Blocks26 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell26Block4 : fourCells 2 13323 26 4 = fast48Blocks26 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell26Block5 : fourCells 2 13323 26 5 = fast48Blocks26 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell26Block6 : fourCells 2 13323 26 6 = fast48Blocks26 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell26Block7 : fourCells 2 13323 26 7 = fast48Blocks26 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell26Block8 : fourCells 2 13323 26 8 = fast48Blocks26 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell26Block9 : fourCells 2 13323 26 9 = fast48Blocks26 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell26Block10 : fourCells 2 13323 26 10 = fast48Blocks26 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell26Block11 : fourCells 2 13323 26 11 = fast48Blocks26 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell26 : weightedShellBall 2 13323 26 = fast48Shells 26 := by
  apply shell_from_blocks 2 13323 26 fast48Blocks26 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast48Shell26Block0
  · exact fast48Shell26Block1
  · exact fast48Shell26Block2
  · exact fast48Shell26Block3
  · exact fast48Shell26Block4
  · exact fast48Shell26Block5
  · exact fast48Shell26Block6
  · exact fast48Shell26Block7
  · exact fast48Shell26Block8
  · exact fast48Shell26Block9
  · exact fast48Shell26Block10
  · exact fast48Shell26Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell27 : weightedShellBall 2 13323 27 = fast48Shells 27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell28 : weightedShellBall 2 13323 28 = fast48Shells 28 := by decide +kernel

private def fast48Blocks29 : Fin 12 → Ball := ![⟨5209999812100222152223059,800866451049711091374638,478⟩,⟨565206,-559991,1862⟩,⟨0,0,722971⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell29Block0 : fourCells 2 13323 29 0 = fast48Blocks29 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell29Block1 : fourCells 2 13323 29 1 = fast48Blocks29 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell29Block2 : fourCells 2 13323 29 2 = fast48Blocks29 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell29Block3 : fourCells 2 13323 29 3 = fast48Blocks29 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell29Block4 : fourCells 2 13323 29 4 = fast48Blocks29 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell29Block5 : fourCells 2 13323 29 5 = fast48Blocks29 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell29Block6 : fourCells 2 13323 29 6 = fast48Blocks29 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell29Block7 : fourCells 2 13323 29 7 = fast48Blocks29 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell29Block8 : fourCells 2 13323 29 8 = fast48Blocks29 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell29Block9 : fourCells 2 13323 29 9 = fast48Blocks29 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell29Block10 : fourCells 2 13323 29 10 = fast48Blocks29 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell29Block11 : fourCells 2 13323 29 11 = fast48Blocks29 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell29 : weightedShellBall 2 13323 29 = fast48Shells 29 := by
  apply shell_from_blocks 2 13323 29 fast48Blocks29 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast48Shell29Block0
  · exact fast48Shell29Block1
  · exact fast48Shell29Block2
  · exact fast48Shell29Block3
  · exact fast48Shell29Block4
  · exact fast48Shell29Block5
  · exact fast48Shell29Block6
  · exact fast48Shell29Block7
  · exact fast48Shell29Block8
  · exact fast48Shell29Block9
  · exact fast48Shell29Block10
  · exact fast48Shell29Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell30 : weightedShellBall 2 13323 30 = fast48Shells 30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell31 : weightedShellBall 2 13323 31 = fast48Shells 31 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast48Blocks32 : Fin 12 → Ball := ![⟨380408469833818351997,52741554171681418812,757⟩,⟨0,0,3071⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell32Block0 : fourCells 2 13323 32 0 = fast48Blocks32 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell32Block1 : fourCells 2 13323 32 1 = fast48Blocks32 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell32Block2 : fourCells 2 13323 32 2 = fast48Blocks32 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell32Block3 : fourCells 2 13323 32 3 = fast48Blocks32 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell32Block4 : fourCells 2 13323 32 4 = fast48Blocks32 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell32Block5 : fourCells 2 13323 32 5 = fast48Blocks32 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell32Block6 : fourCells 2 13323 32 6 = fast48Blocks32 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell32Block7 : fourCells 2 13323 32 7 = fast48Blocks32 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell32Block8 : fourCells 2 13323 32 8 = fast48Blocks32 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell32Block9 : fourCells 2 13323 32 9 = fast48Blocks32 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell32Block10 : fourCells 2 13323 32 10 = fast48Blocks32 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell32Block11 : fourCells 2 13323 32 11 = fast48Blocks32 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell32 : weightedShellBall 2 13323 32 = fast48Shells 32 := by
  apply shell_from_blocks 2 13323 32 fast48Blocks32 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast48Shell32Block0
  · exact fast48Shell32Block1
  · exact fast48Shell32Block2
  · exact fast48Shell32Block3
  · exact fast48Shell32Block4
  · exact fast48Shell32Block5
  · exact fast48Shell32Block6
  · exact fast48Shell32Block7
  · exact fast48Shell32Block8
  · exact fast48Shell32Block9
  · exact fast48Shell32Block10
  · exact fast48Shell32Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell33 : weightedShellBall 2 13323 33 = fast48Shells 33 := by decide +kernel

private def fast48Blocks34 : Fin 12 → Ball := ![⟨667857216695974859,86913392862906100,1052⟩,⟨0,0,4317⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell34Block0 : fourCells 2 13323 34 0 = fast48Blocks34 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell34Block1 : fourCells 2 13323 34 1 = fast48Blocks34 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell34Block2 : fourCells 2 13323 34 2 = fast48Blocks34 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell34Block3 : fourCells 2 13323 34 3 = fast48Blocks34 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell34Block4 : fourCells 2 13323 34 4 = fast48Blocks34 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell34Block5 : fourCells 2 13323 34 5 = fast48Blocks34 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell34Block6 : fourCells 2 13323 34 6 = fast48Blocks34 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell34Block7 : fourCells 2 13323 34 7 = fast48Blocks34 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell34Block8 : fourCells 2 13323 34 8 = fast48Blocks34 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell34Block9 : fourCells 2 13323 34 9 = fast48Blocks34 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell34Block10 : fourCells 2 13323 34 10 = fast48Blocks34 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell34Block11 : fourCells 2 13323 34 11 = fast48Blocks34 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell34 : weightedShellBall 2 13323 34 = fast48Shells 34 := by
  apply shell_from_blocks 2 13323 34 fast48Blocks34 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast48Shell34Block0
  · exact fast48Shell34Block1
  · exact fast48Shell34Block2
  · exact fast48Shell34Block3
  · exact fast48Shell34Block4
  · exact fast48Shell34Block5
  · exact fast48Shell34Block6
  · exact fast48Shell34Block7
  · exact fast48Shell34Block8
  · exact fast48Shell34Block9
  · exact fast48Shell34Block10
  · exact fast48Shell34Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell35 : weightedShellBall 2 13323 35 = fast48Shells 35 := by decide +kernel

private def fast48Blocks36 : Fin 12 → Ball := ![⟨1176592699723653,144267267393730,1470⟩,⟨0,0,3574⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell36Block0 : fourCells 2 13323 36 0 = fast48Blocks36 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell36Block1 : fourCells 2 13323 36 1 = fast48Blocks36 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell36Block2 : fourCells 2 13323 36 2 = fast48Blocks36 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell36Block3 : fourCells 2 13323 36 3 = fast48Blocks36 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell36Block4 : fourCells 2 13323 36 4 = fast48Blocks36 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell36Block5 : fourCells 2 13323 36 5 = fast48Blocks36 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell36Block6 : fourCells 2 13323 36 6 = fast48Blocks36 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell36Block7 : fourCells 2 13323 36 7 = fast48Blocks36 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell36Block8 : fourCells 2 13323 36 8 = fast48Blocks36 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell36Block9 : fourCells 2 13323 36 9 = fast48Blocks36 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell36Block10 : fourCells 2 13323 36 10 = fast48Blocks36 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell36Block11 : fourCells 2 13323 36 11 = fast48Blocks36 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell36 : weightedShellBall 2 13323 36 = fast48Shells 36 := by
  apply shell_from_blocks 2 13323 36 fast48Blocks36 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast48Shell36Block0
  · exact fast48Shell36Block1
  · exact fast48Shell36Block2
  · exact fast48Shell36Block3
  · exact fast48Shell36Block4
  · exact fast48Shell36Block5
  · exact fast48Shell36Block6
  · exact fast48Shell36Block7
  · exact fast48Shell36Block8
  · exact fast48Shell36Block9
  · exact fast48Shell36Block10
  · exact fast48Shell36Block11

private def fast48Blocks37 : Fin 12 → Ball := ![⟨49444018497517,5892236701044,1738⟩,⟨0,0,2569⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell37Block0 : fourCells 2 13323 37 0 = fast48Blocks37 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell37Block1 : fourCells 2 13323 37 1 = fast48Blocks37 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell37Block2 : fourCells 2 13323 37 2 = fast48Blocks37 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell37Block3 : fourCells 2 13323 37 3 = fast48Blocks37 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell37Block4 : fourCells 2 13323 37 4 = fast48Blocks37 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell37Block5 : fourCells 2 13323 37 5 = fast48Blocks37 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell37Block6 : fourCells 2 13323 37 6 = fast48Blocks37 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell37Block7 : fourCells 2 13323 37 7 = fast48Blocks37 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell37Block8 : fourCells 2 13323 37 8 = fast48Blocks37 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell37Block9 : fourCells 2 13323 37 9 = fast48Blocks37 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell37Block10 : fourCells 2 13323 37 10 = fast48Blocks37 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell37Block11 : fourCells 2 13323 37 11 = fast48Blocks37 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell37 : weightedShellBall 2 13323 37 = fast48Shells 37 := by
  apply shell_from_blocks 2 13323 37 fast48Blocks37 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast48Shell37Block0
  · exact fast48Shell37Block1
  · exact fast48Shell37Block2
  · exact fast48Shell37Block3
  · exact fast48Shell37Block4
  · exact fast48Shell37Block5
  · exact fast48Shell37Block6
  · exact fast48Shell37Block7
  · exact fast48Shell37Block8
  · exact fast48Shell37Block9
  · exact fast48Shell37Block10
  · exact fast48Shell37Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell38 : weightedShellBall 2 13323 38 = fast48Shells 38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell39 : weightedShellBall 2 13323 39 = fast48Shells 39 := by decide +kernel

private def fast48Blocks40 : Fin 12 → Ball := ![⟨3685003458,405007729,2934⟩,⟨0,0,1691⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell40Block0 : fourCells 2 13323 40 0 = fast48Blocks40 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell40Block1 : fourCells 2 13323 40 1 = fast48Blocks40 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell40Block2 : fourCells 2 13323 40 2 = fast48Blocks40 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell40Block3 : fourCells 2 13323 40 3 = fast48Blocks40 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell40Block4 : fourCells 2 13323 40 4 = fast48Blocks40 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell40Block5 : fourCells 2 13323 40 5 = fast48Blocks40 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell40Block6 : fourCells 2 13323 40 6 = fast48Blocks40 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell40Block7 : fourCells 2 13323 40 7 = fast48Blocks40 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell40Block8 : fourCells 2 13323 40 8 = fast48Blocks40 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell40Block9 : fourCells 2 13323 40 9 = fast48Blocks40 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell40Block10 : fourCells 2 13323 40 10 = fast48Blocks40 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell40Block11 : fourCells 2 13323 40 11 = fast48Blocks40 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell40 : weightedShellBall 2 13323 40 = fast48Shells 40 := by
  apply shell_from_blocks 2 13323 40 fast48Blocks40 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast48Shell40Block0
  · exact fast48Shell40Block1
  · exact fast48Shell40Block2
  · exact fast48Shell40Block3
  · exact fast48Shell40Block4
  · exact fast48Shell40Block5
  · exact fast48Shell40Block6
  · exact fast48Shell40Block7
  · exact fast48Shell40Block8
  · exact fast48Shell40Block9
  · exact fast48Shell40Block10
  · exact fast48Shell40Block11

private def fast48Blocks41 : Fin 12 → Ball := ![⟨155280380,16635355,3507⟩,⟨0,0,3277⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell41Block0 : fourCells 2 13323 41 0 = fast48Blocks41 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell41Block1 : fourCells 2 13323 41 1 = fast48Blocks41 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell41Block2 : fourCells 2 13323 41 2 = fast48Blocks41 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell41Block3 : fourCells 2 13323 41 3 = fast48Blocks41 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell41Block4 : fourCells 2 13323 41 4 = fast48Blocks41 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell41Block5 : fourCells 2 13323 41 5 = fast48Blocks41 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell41Block6 : fourCells 2 13323 41 6 = fast48Blocks41 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell41Block7 : fourCells 2 13323 41 7 = fast48Blocks41 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell41Block8 : fourCells 2 13323 41 8 = fast48Blocks41 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell41Block9 : fourCells 2 13323 41 9 = fast48Blocks41 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell41Block10 : fourCells 2 13323 41 10 = fast48Blocks41 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell41Block11 : fourCells 2 13323 41 11 = fast48Blocks41 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell41 : weightedShellBall 2 13323 41 = fast48Shells 41 := by
  apply shell_from_blocks 2 13323 41 fast48Blocks41 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast48Shell41Block0
  · exact fast48Shell41Block1
  · exact fast48Shell41Block2
  · exact fast48Shell41Block3
  · exact fast48Shell41Block4
  · exact fast48Shell41Block5
  · exact fast48Shell41Block6
  · exact fast48Shell41Block7
  · exact fast48Shell41Block8
  · exact fast48Shell41Block9
  · exact fast48Shell41Block10
  · exact fast48Shell41Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell42 : weightedShellBall 2 13323 42 = fast48Shells 42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell43 : weightedShellBall 2 13323 43 = fast48Shells 43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell44 : weightedShellBall 2 13323 44 = fast48Shells 44 := by decide +kernel

private def fast48Blocks45 : Fin 12 → Ball := ![⟨433,56,7201⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell45Block0 : fourCells 2 13323 45 0 = fast48Blocks45 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell45Block1 : fourCells 2 13323 45 1 = fast48Blocks45 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell45Block2 : fourCells 2 13323 45 2 = fast48Blocks45 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell45Block3 : fourCells 2 13323 45 3 = fast48Blocks45 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell45Block4 : fourCells 2 13323 45 4 = fast48Blocks45 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell45Block5 : fourCells 2 13323 45 5 = fast48Blocks45 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell45Block6 : fourCells 2 13323 45 6 = fast48Blocks45 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell45Block7 : fourCells 2 13323 45 7 = fast48Blocks45 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell45Block8 : fourCells 2 13323 45 8 = fast48Blocks45 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell45Block9 : fourCells 2 13323 45 9 = fast48Blocks45 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell45Block10 : fourCells 2 13323 45 10 = fast48Blocks45 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell45Block11 : fourCells 2 13323 45 11 = fast48Blocks45 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell45 : weightedShellBall 2 13323 45 = fast48Shells 45 := by
  apply shell_from_blocks 2 13323 45 fast48Blocks45 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast48Shell45Block0
  · exact fast48Shell45Block1
  · exact fast48Shell45Block2
  · exact fast48Shell45Block3
  · exact fast48Shell45Block4
  · exact fast48Shell45Block5
  · exact fast48Shell45Block6
  · exact fast48Shell45Block7
  · exact fast48Shell45Block8
  · exact fast48Shell45Block9
  · exact fast48Shell45Block10
  · exact fast48Shell45Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell46 : weightedShellBall 2 13323 46 = fast48Shells 46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell47 : weightedShellBall 2 13323 47 = fast48Shells 47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell48 : weightedShellBall 2 13323 48 = fast48Shells 48 := by decide +kernel

private def fast48Blocks49 : Fin 12 → Ball := ![⟨0,0,10874⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell49Block0 : fourCells 2 13323 49 0 = fast48Blocks49 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell49Block1 : fourCells 2 13323 49 1 = fast48Blocks49 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell49Block2 : fourCells 2 13323 49 2 = fast48Blocks49 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell49Block3 : fourCells 2 13323 49 3 = fast48Blocks49 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell49Block4 : fourCells 2 13323 49 4 = fast48Blocks49 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell49Block5 : fourCells 2 13323 49 5 = fast48Blocks49 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell49Block6 : fourCells 2 13323 49 6 = fast48Blocks49 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell49Block7 : fourCells 2 13323 49 7 = fast48Blocks49 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell49Block8 : fourCells 2 13323 49 8 = fast48Blocks49 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell49Block9 : fourCells 2 13323 49 9 = fast48Blocks49 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell49Block10 : fourCells 2 13323 49 10 = fast48Blocks49 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell49Block11 : fourCells 2 13323 49 11 = fast48Blocks49 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell49 : weightedShellBall 2 13323 49 = fast48Shells 49 := by
  apply shell_from_blocks 2 13323 49 fast48Blocks49 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast48Shell49Block0
  · exact fast48Shell49Block1
  · exact fast48Shell49Block2
  · exact fast48Shell49Block3
  · exact fast48Shell49Block4
  · exact fast48Shell49Block5
  · exact fast48Shell49Block6
  · exact fast48Shell49Block7
  · exact fast48Shell49Block8
  · exact fast48Shell49Block9
  · exact fast48Shell49Block10
  · exact fast48Shell49Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast48Blocks50 : Fin 12 → Ball := ![⟨0,0,11610⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell50Block0 : fourCells 2 13323 50 0 = fast48Blocks50 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell50Block1 : fourCells 2 13323 50 1 = fast48Blocks50 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell50Block2 : fourCells 2 13323 50 2 = fast48Blocks50 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell50Block3 : fourCells 2 13323 50 3 = fast48Blocks50 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell50Block4 : fourCells 2 13323 50 4 = fast48Blocks50 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell50Block5 : fourCells 2 13323 50 5 = fast48Blocks50 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell50Block6 : fourCells 2 13323 50 6 = fast48Blocks50 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell50Block7 : fourCells 2 13323 50 7 = fast48Blocks50 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell50Block8 : fourCells 2 13323 50 8 = fast48Blocks50 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell50Block9 : fourCells 2 13323 50 9 = fast48Blocks50 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell50Block10 : fourCells 2 13323 50 10 = fast48Blocks50 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell50Block11 : fourCells 2 13323 50 11 = fast48Blocks50 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell50 : weightedShellBall 2 13323 50 = fast48Shells 50 := by
  apply shell_from_blocks 2 13323 50 fast48Blocks50 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast48Shell50Block0
  · exact fast48Shell50Block1
  · exact fast48Shell50Block2
  · exact fast48Shell50Block3
  · exact fast48Shell50Block4
  · exact fast48Shell50Block5
  · exact fast48Shell50Block6
  · exact fast48Shell50Block7
  · exact fast48Shell50Block8
  · exact fast48Shell50Block9
  · exact fast48Shell50Block10
  · exact fast48Shell50Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell51 : weightedShellBall 2 13323 51 = fast48Shells 51 := by decide +kernel

private def fast48Blocks52 : Fin 12 → Ball := ![⟨0,0,9122⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell52Block0 : fourCells 2 13323 52 0 = fast48Blocks52 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell52Block1 : fourCells 2 13323 52 1 = fast48Blocks52 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell52Block2 : fourCells 2 13323 52 2 = fast48Blocks52 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell52Block3 : fourCells 2 13323 52 3 = fast48Blocks52 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell52Block4 : fourCells 2 13323 52 4 = fast48Blocks52 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell52Block5 : fourCells 2 13323 52 5 = fast48Blocks52 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell52Block6 : fourCells 2 13323 52 6 = fast48Blocks52 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell52Block7 : fourCells 2 13323 52 7 = fast48Blocks52 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell52Block8 : fourCells 2 13323 52 8 = fast48Blocks52 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell52Block9 : fourCells 2 13323 52 9 = fast48Blocks52 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell52Block10 : fourCells 2 13323 52 10 = fast48Blocks52 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell52Block11 : fourCells 2 13323 52 11 = fast48Blocks52 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell52 : weightedShellBall 2 13323 52 = fast48Shells 52 := by
  apply shell_from_blocks 2 13323 52 fast48Blocks52 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast48Shell52Block0
  · exact fast48Shell52Block1
  · exact fast48Shell52Block2
  · exact fast48Shell52Block3
  · exact fast48Shell52Block4
  · exact fast48Shell52Block5
  · exact fast48Shell52Block6
  · exact fast48Shell52Block7
  · exact fast48Shell52Block8
  · exact fast48Shell52Block9
  · exact fast48Shell52Block10
  · exact fast48Shell52Block11

private def fast48Blocks53 : Fin 12 → Ball := ![⟨0,0,10948⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell53Block0 : fourCells 2 13323 53 0 = fast48Blocks53 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell53Block1 : fourCells 2 13323 53 1 = fast48Blocks53 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell53Block2 : fourCells 2 13323 53 2 = fast48Blocks53 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell53Block3 : fourCells 2 13323 53 3 = fast48Blocks53 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell53Block4 : fourCells 2 13323 53 4 = fast48Blocks53 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell53Block5 : fourCells 2 13323 53 5 = fast48Blocks53 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell53Block6 : fourCells 2 13323 53 6 = fast48Blocks53 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell53Block7 : fourCells 2 13323 53 7 = fast48Blocks53 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell53Block8 : fourCells 2 13323 53 8 = fast48Blocks53 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell53Block9 : fourCells 2 13323 53 9 = fast48Blocks53 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell53Block10 : fourCells 2 13323 53 10 = fast48Blocks53 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell53Block11 : fourCells 2 13323 53 11 = fast48Blocks53 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell53 : weightedShellBall 2 13323 53 = fast48Shells 53 := by
  apply shell_from_blocks 2 13323 53 fast48Blocks53 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast48Shell53Block0
  · exact fast48Shell53Block1
  · exact fast48Shell53Block2
  · exact fast48Shell53Block3
  · exact fast48Shell53Block4
  · exact fast48Shell53Block5
  · exact fast48Shell53Block6
  · exact fast48Shell53Block7
  · exact fast48Shell53Block8
  · exact fast48Shell53Block9
  · exact fast48Shell53Block10
  · exact fast48Shell53Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell54 : weightedShellBall 2 13323 54 = fast48Shells 54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell55 : weightedShellBall 2 13323 55 = fast48Shells 55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell56 : weightedShellBall 2 13323 56 = fast48Shells 56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell57 : weightedShellBall 2 13323 57 = fast48Shells 57 := by decide +kernel

private def fast48Blocks58 : Fin 12 → Ball := ![⟨0,0,11650⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell58Block0 : fourCells 2 13323 58 0 = fast48Blocks58 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell58Block1 : fourCells 2 13323 58 1 = fast48Blocks58 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell58Block2 : fourCells 2 13323 58 2 = fast48Blocks58 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell58Block3 : fourCells 2 13323 58 3 = fast48Blocks58 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell58Block4 : fourCells 2 13323 58 4 = fast48Blocks58 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell58Block5 : fourCells 2 13323 58 5 = fast48Blocks58 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell58Block6 : fourCells 2 13323 58 6 = fast48Blocks58 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell58Block7 : fourCells 2 13323 58 7 = fast48Blocks58 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell58Block8 : fourCells 2 13323 58 8 = fast48Blocks58 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell58Block9 : fourCells 2 13323 58 9 = fast48Blocks58 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell58Block10 : fourCells 2 13323 58 10 = fast48Blocks58 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell58Block11 : fourCells 2 13323 58 11 = fast48Blocks58 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell58 : weightedShellBall 2 13323 58 = fast48Shells 58 := by
  apply shell_from_blocks 2 13323 58 fast48Blocks58 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast48Shell58Block0
  · exact fast48Shell58Block1
  · exact fast48Shell58Block2
  · exact fast48Shell58Block3
  · exact fast48Shell58Block4
  · exact fast48Shell58Block5
  · exact fast48Shell58Block6
  · exact fast48Shell58Block7
  · exact fast48Shell58Block8
  · exact fast48Shell58Block9
  · exact fast48Shell58Block10
  · exact fast48Shell58Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell59 : weightedShellBall 2 13323 59 = fast48Shells 59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shell60 : weightedShellBall 2 13323 60 = fast48Shells 60 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast48Shells_correct : ∀ n : Fin 61, weightedShellBall 2 13323 n.val = fast48Shells n := by
  intro n
  fin_cases n
  · exact fast48Shell0
  · exact fast48Shell1
  · exact fast48Shell2
  · exact fast48Shell3
  · exact fast48Shell4
  · exact fast48Shell5
  · exact fast48Shell6
  · exact fast48Shell7
  · exact fast48Shell8
  · exact fast48Shell9
  · exact fast48Shell10
  · exact fast48Shell11
  · exact fast48Shell12
  · exact fast48Shell13
  · exact fast48Shell14
  · exact fast48Shell15
  · exact fast48Shell16
  · exact fast48Shell17
  · exact fast48Shell18
  · exact fast48Shell19
  · exact fast48Shell20
  · exact fast48Shell21
  · exact fast48Shell22
  · exact fast48Shell23
  · exact fast48Shell24
  · exact fast48Shell25
  · exact fast48Shell26
  · exact fast48Shell27
  · exact fast48Shell28
  · exact fast48Shell29
  · exact fast48Shell30
  · exact fast48Shell31
  · exact fast48Shell32
  · exact fast48Shell33
  · exact fast48Shell34
  · exact fast48Shell35
  · exact fast48Shell36
  · exact fast48Shell37
  · exact fast48Shell38
  · exact fast48Shell39
  · exact fast48Shell40
  · exact fast48Shell41
  · exact fast48Shell42
  · exact fast48Shell43
  · exact fast48Shell44
  · exact fast48Shell45
  · exact fast48Shell46
  · exact fast48Shell47
  · exact fast48Shell48
  · exact fast48Shell49
  · exact fast48Shell50
  · exact fast48Shell51
  · exact fast48Shell52
  · exact fast48Shell53
  · exact fast48Shell54
  · exact fast48Shell55
  · exact fast48Shell56
  · exact fast48Shell57
  · exact fast48Shell58
  · exact fast48Shell59
  · exact fast48Shell60

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private def endpointCert48 : endpointGuard 2 4 false := by
  have h := endpointSum_eq_table 2 13323 fast48Shells fast48Shells_correct
  unfold endpointGuard
  rw [show endpointMilli 2 4 false = 13323 by decide, h]
  decide +kernel

end A263979EndpointRuntime
namespace A263979EndpointRuntime

def fast49Shells : Fin 61 → Ball := ![⟨0,0,0⟩,⟨-5443495241495621614356083109753004100649134534592870852984532684,20847700445288410172132323390685682234754788553779604357571455716,79089126021428⟩,⟨1347975552554074769881285757574867557730952228936431646155447808,-62762571440828435941567621519497526260118721588982865007608317184,57265314307328⟩,⟨0,0,0⟩,⟨3169501351147831255633885874956168134062259555021439939869310976,6063316206520119284948202745716115591855115100514463268617863168,41695971688448⟩,⟨926705233383243469279950520464381095582369482279653616053278760,1176229554497652812862626861917116237079128890007391674304722728,275893858032688⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-771134798009733763288099265032799987529671436985855588171776,-502526751841718911408909547840191922207239554055682272526336,30064654680064⟩,⟨62862021682116162297457762820145728510401406747817998077056,35398736108928914203609665070201958785822577561106998219124,80256663760752⟩,⟨-7134013480130794379765437279823700870711792242672824809472,-3539658510035718401194603410687012289640439756055876976128,194664509498368⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨2128313220173508455527282480358657788098157105458478320,779916584897855387676145742377520298118559020412277328,1409261626222184⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨344187824466566473082907796100595414267181779648512,100094664055010725729158423477474117668547546054656,21099161059328⟩,⟨-39563728333535666927700463869593563524082641782136,-10766159559918115921119200539048595706029452627600,84261785601560⟩,⟨-1163283665242819033618801545874456084939407076608,-297445770443744184329075986288200302017020876288,55387546295040⟩,⟨0,0,0⟩,⟨5545198337923968784954691005142210117669617664,1265203996709451910207873717316366661018550272,136176550838272⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨2141560493885574436255502955246603024096,385036095226180323368223759810917050956,970753249980156⟩,⟨-127584690085440853377827488069578157568,-22005952167769675480414514123040207872,1069566559251456⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-3614472033226399786655024166145064,-555648175011146882065277454845856,503218807620232⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-1633837356118647682571280842752,-226539630650131613497453182976,16441134809088⟩,⟨0,0,0⟩,⟨8086081075149287064401630720,1052382915700847251337646592,65005327109632⟩,⟨0,0,0⟩,⟨10244722241024922035847168,1256245323597899150819328,43918760411136⟩,⟨-405458444029127656075280,-48322053992349557497936,35318997345704⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-90827167988925333504,-9983292342792093696,113996201984000⟩,⟨-1419300660661072392,-152062592300921512,62007527042048⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨21636234316872,2798219680704,359821070013384⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,602040628094696⟩,⟨0,0,916588616117760⟩,⟨0,0,0⟩,⟨0,0,1032924600795136⟩,⟨0,0,1903314063501536⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,517266734259200⟩,⟨0,0,0⟩,⟨0,0,0⟩]

end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell0 : weightedShellBall 2 13324 0 = fast49Shells 0 := by decide +kernel

private def fast49Blocks1 : Fin 12 → Ball := ![⟨-12196275714289453186012851251764010150234387230348335456551076532,-6728032951317617233849762353418431269904800856346173386345948387,3244⟩,⟨14542513602582478377489034464167182734412214252057521434427564091,33823216488843731248000391434763064417317015074199568907178485220,5483⟩,⟨9150919091169671786952487182730244456082074697154988009957937102,-18462813295965577189831965172910433336966542022688332637068143826,9307⟩,⟨-15451048330585193956588355946994605068349311086041228476901844430,-5651733007712896488070406182396265172647012324797253681942572297,7560⟩,⟨2532396621956258625017393204354459709417862081511754210009938239,2263994995015139752039134803516411598217128560824228679826403189,77076⟩,⟨61271726901685550135230617067238348925599214908928045033443013,-32700807920249643178968318560968888132638584363919438061177547,463676⟩,⟨-650797828426475133837809742753889125980397470337339594973022,-6328269476701298608773338121918650300530933329162358364415,9789804⟩,⟨-10281245031942379034587580483353277718714097342274178660,18649212453884682416126034455278496032611842211713876314,57962877⟩,⟨318906494253084125226424521067810856021219559739292,-163654661377411494642719944087695301384088587751244,2628955484⟩,⟨4713206348503217436395558219217927890832,-39594615228293247397394865788082290216494,13963926202⟩,⟨-1610675581653121651234840573096,1687368836880105441767328273416,3539839322916⟩,⟨0,0,16215780981728⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell1Block0 : fourCells 2 13324 1 0 = fast49Blocks1 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell1Block1 : fourCells 2 13324 1 1 = fast49Blocks1 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell1Block2 : fourCells 2 13324 1 2 = fast49Blocks1 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell1Block3 : fourCells 2 13324 1 3 = fast49Blocks1 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell1Block4 : fourCells 2 13324 1 4 = fast49Blocks1 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell1Block5 : fourCells 2 13324 1 5 = fast49Blocks1 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell1Block6 : fourCells 2 13324 1 6 = fast49Blocks1 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell1Block7 : fourCells 2 13324 1 7 = fast49Blocks1 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell1Block8 : fourCells 2 13324 1 8 = fast49Blocks1 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell1Block9 : fourCells 2 13324 1 9 = fast49Blocks1 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell1Block10 : fourCells 2 13324 1 10 = fast49Blocks1 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell1Block11 : fourCells 2 13324 1 11 = fast49Blocks1 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell1 : weightedShellBall 2 13324 1 = fast49Shells 1 := by
  apply shell_from_blocks 2 13324 1 fast49Blocks1 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast49Shell1Block0
  · exact fast49Shell1Block1
  · exact fast49Shell1Block2
  · exact fast49Shell1Block3
  · exact fast49Shell1Block4
  · exact fast49Shell1Block5
  · exact fast49Shell1Block6
  · exact fast49Shell1Block7
  · exact fast49Shell1Block8
  · exact fast49Shell1Block9
  · exact fast49Shell1Block10
  · exact fast49Shell1Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast49Blocks2 : Fin 12 → Ball := ![⟨-137680051713521384629991105706549663863167262987954214296903204,181320335538362091606860874787152736521518979591007137104631786,139⟩,⟨155913361065206942897209268494103308282570188242534585685484809,93448635292856773809449176568072008280910498088623114229353660,136⟩,⟨-22773035374924722739577469735511220238005235608618990885259308,-29831565591765710011380601142970280609217644258578094988894776,968⟩,⟨-732852414841779629491146937562939870562127080955022315210820,227468047406269747722692700250945949591557537785158554314719,5185⟩,⟨7048785587442014105204688995794501512892725364453023236151,1421584868745202878927355006340173516243392271568744543074,107227⟩,⟨150332948252500044023421666664553617294178091958504164,-180993205348243880175187347980337764157684166150162176,656550⟩,⟨-3800734603433861915313737691060531444564908596963,1112889460911616976666259567627186782602518589240,28131727⟩,⟨-133455508479122167957656978928986839857,419851236158319661781454057596024570954,160734439⟩,⟨20985570413459591654607790310,-14961622522627300599600976492,36950922642⟩,⟨0,0,186552075000⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell2Block0 : fourCells 2 13324 2 0 = fast49Blocks2 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell2Block1 : fourCells 2 13324 2 1 = fast49Blocks2 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell2Block2 : fourCells 2 13324 2 2 = fast49Blocks2 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell2Block3 : fourCells 2 13324 2 3 = fast49Blocks2 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell2Block4 : fourCells 2 13324 2 4 = fast49Blocks2 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell2Block5 : fourCells 2 13324 2 5 = fast49Blocks2 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell2Block6 : fourCells 2 13324 2 6 = fast49Blocks2 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell2Block7 : fourCells 2 13324 2 7 = fast49Blocks2 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell2Block8 : fourCells 2 13324 2 8 = fast49Blocks2 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell2Block9 : fourCells 2 13324 2 9 = fast49Blocks2 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell2Block10 : fourCells 2 13324 2 10 = fast49Blocks2 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell2Block11 : fourCells 2 13324 2 11 = fast49Blocks2 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell2 : weightedShellBall 2 13324 2 = fast49Shells 2 := by
  apply shell_from_blocks 2 13324 2 fast49Blocks2 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast49Shell2Block0
  · exact fast49Shell2Block1
  · exact fast49Shell2Block2
  · exact fast49Shell2Block3
  · exact fast49Shell2Block4
  · exact fast49Shell2Block5
  · exact fast49Shell2Block6
  · exact fast49Shell2Block7
  · exact fast49Shell2Block8
  · exact fast49Shell2Block9
  · exact fast49Shell2Block10
  · exact fast49Shell2Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell3 : weightedShellBall 2 13324 3 = fast49Shells 3 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast49Blocks4 : Fin 12 → Ball := ![⟨185099338899915166586395208389387284137904538926203414688557,371050337069809327561189812257676619300339155678890059327010,76⟩,⟨8425205860933730848934825683378155272496643177385556569987,-944807337126161599853640304362191714365609514602927744735,121⟩,⟨-73532551445737647485865212016708191621818925793032858776,-30079326040079458723391225875372559224707268587471151316,1301⟩,⟨-2007552718342737315151375455737863814130860313859573,1651473837832275639107585418416816389916705177783755,7294⟩,⟨43556091138742499448072592620608246958586720156,-4175009432313636300423080656506371975860646105,308032⟩,⟨2320963796594712038907108893770926013,-4278457262035796618744155028887758785,1820246⟩,⟨-258821814105233998923356450,118725648199236234631175153,395891011⟩,⟨0,0,2146892066⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell4Block0 : fourCells 2 13324 4 0 = fast49Blocks4 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell4Block1 : fourCells 2 13324 4 1 = fast49Blocks4 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell4Block2 : fourCells 2 13324 4 2 = fast49Blocks4 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell4Block3 : fourCells 2 13324 4 3 = fast49Blocks4 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell4Block4 : fourCells 2 13324 4 4 = fast49Blocks4 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell4Block5 : fourCells 2 13324 4 5 = fast49Blocks4 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell4Block6 : fourCells 2 13324 4 6 = fast49Blocks4 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell4Block7 : fourCells 2 13324 4 7 = fast49Blocks4 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell4Block8 : fourCells 2 13324 4 8 = fast49Blocks4 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell4Block9 : fourCells 2 13324 4 9 = fast49Blocks4 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell4Block10 : fourCells 2 13324 4 10 = fast49Blocks4 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell4Block11 : fourCells 2 13324 4 11 = fast49Blocks4 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell4 : weightedShellBall 2 13324 4 = fast49Shells 4 := by
  apply shell_from_blocks 2 13324 4 fast49Blocks4 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast49Shell4Block0
  · exact fast49Shell4Block1
  · exact fast49Shell4Block2
  · exact fast49Shell4Block3
  · exact fast49Shell4Block4
  · exact fast49Shell4Block5
  · exact fast49Shell4Block6
  · exact fast49Shell4Block7
  · exact fast49Shell4Block8
  · exact fast49Shell4Block9
  · exact fast49Shell4Block10
  · exact fast49Shell4Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast49Blocks5 : Fin 12 → Ball := ![⟨9795741213967984450552960896837506698966887412879955246184,12526244681431797834604418502098044238113854913101066711590,78⟩,⟨60424063864942634466590309437173177514345717781630057579,-16326228634269272700234521502092690871362423318045530774,125⟩,⟨-115403390923272532331988560871122513992796640374152167,-32099454113382745713704316427943499910944940878899363,1613⟩,⟨-120091768332532341024066209907245220916452681411,115837932922573248781835279223558192356430492935,9083⟩,⟨119547671249568816337444540403488397427091,-18587607147974286481104264422242771163422,571324⟩,⟨11128598100349555790633782032,-22533166356804528277094380126,3327392⟩,⟨-2464968091388943,1216292785944357,1659539159⟩,⟨0,0,1270843088⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell5Block0 : fourCells 2 13324 5 0 = fast49Blocks5 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell5Block1 : fourCells 2 13324 5 1 = fast49Blocks5 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell5Block2 : fourCells 2 13324 5 2 = fast49Blocks5 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell5Block3 : fourCells 2 13324 5 3 = fast49Blocks5 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell5Block4 : fourCells 2 13324 5 4 = fast49Blocks5 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell5Block5 : fourCells 2 13324 5 5 = fast49Blocks5 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell5Block6 : fourCells 2 13324 5 6 = fast49Blocks5 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell5Block7 : fourCells 2 13324 5 7 = fast49Blocks5 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell5Block8 : fourCells 2 13324 5 8 = fast49Blocks5 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell5Block9 : fourCells 2 13324 5 9 = fast49Blocks5 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell5Block10 : fourCells 2 13324 5 10 = fast49Blocks5 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell5Block11 : fourCells 2 13324 5 11 = fast49Blocks5 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell5 : weightedShellBall 2 13324 5 = fast49Shells 5 := by
  apply shell_from_blocks 2 13324 5 fast49Blocks5 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast49Shell5Block0
  · exact fast49Shell5Block1
  · exact fast49Shell5Block2
  · exact fast49Shell5Block3
  · exact fast49Shell5Block4
  · exact fast49Shell5Block5
  · exact fast49Shell5Block6
  · exact fast49Shell5Block7
  · exact fast49Shell5Block8
  · exact fast49Shell5Block9
  · exact fast49Shell5Block10
  · exact fast49Shell5Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell6 : weightedShellBall 2 13324 6 = fast49Shells 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell7 : weightedShellBall 2 13324 7 = fast49Shells 7 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast49Blocks8 : Fin 12 → Ball := ![⟨735386234284993240487478309011007468988898944078433466,479260603651500552223581679914308656875796204944522981,83⟩,⟨25217545326633851879400096042098513491955070933862,-13747067753044874994726118076029294710067587791544,146⟩,⟨-481315354567939834375990512935509020884558141,-45242991352333705385428623168963162215776151,3526⟩,⟨-34079555878065824864228498309070674,41601468692180071059412149395081643,20017⟩,⟨3055342389089552350413438,-750262941742764177148043,4338619⟩,⟨0,0,24309498⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell8Block0 : fourCells 2 13324 8 0 = fast49Blocks8 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell8Block1 : fourCells 2 13324 8 1 = fast49Blocks8 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell8Block2 : fourCells 2 13324 8 2 = fast49Blocks8 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell8Block3 : fourCells 2 13324 8 3 = fast49Blocks8 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell8Block4 : fourCells 2 13324 8 4 = fast49Blocks8 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell8Block5 : fourCells 2 13324 8 5 = fast49Blocks8 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell8Block6 : fourCells 2 13324 8 6 = fast49Blocks8 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell8Block7 : fourCells 2 13324 8 7 = fast49Blocks8 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell8Block8 : fourCells 2 13324 8 8 = fast49Blocks8 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell8Block9 : fourCells 2 13324 8 9 = fast49Blocks8 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell8Block10 : fourCells 2 13324 8 10 = fast49Blocks8 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell8Block11 : fourCells 2 13324 8 11 = fast49Blocks8 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell8 : weightedShellBall 2 13324 8 = fast49Shells 8 := by
  apply shell_from_blocks 2 13324 8 fast49Blocks8 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast49Shell8Block0
  · exact fast49Shell8Block1
  · exact fast49Shell8Block2
  · exact fast49Shell8Block3
  · exact fast49Shell8Block4
  · exact fast49Shell8Block5
  · exact fast49Shell8Block6
  · exact fast49Shell8Block7
  · exact fast49Shell8Block8
  · exact fast49Shell8Block9
  · exact fast49Shell8Block10
  · exact fast49Shell8Block11

private def fast49Blocks9 : Fin 12 → Ball := ![⟨29571300176937305528678353094502001968822823496398903,16652359991136217843557393060402311107145834173873561,84⟩,⟨195851695721764135104595587122835481640275159575,-118204638511432328448266485235025829569567855899,162⟩,⟨-797311617196221487975887892822226613490812,-48733616693312845331096341071867939485875,4736⟩,⟨-2368879049289764417474689374762,3021011103790160819403748606498,26877⟩,⟨9392984559444660600,-2464122269012260544,8834725⟩,⟨0,0,28887684⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell9Block0 : fourCells 2 13324 9 0 = fast49Blocks9 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell9Block1 : fourCells 2 13324 9 1 = fast49Blocks9 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell9Block2 : fourCells 2 13324 9 2 = fast49Blocks9 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell9Block3 : fourCells 2 13324 9 3 = fast49Blocks9 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell9Block4 : fourCells 2 13324 9 4 = fast49Blocks9 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell9Block5 : fourCells 2 13324 9 5 = fast49Blocks9 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell9Block6 : fourCells 2 13324 9 6 = fast49Blocks9 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell9Block7 : fourCells 2 13324 9 7 = fast49Blocks9 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell9Block8 : fourCells 2 13324 9 8 = fast49Blocks9 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell9Block9 : fourCells 2 13324 9 9 = fast49Blocks9 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell9Block10 : fourCells 2 13324 9 10 = fast49Blocks9 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell9Block11 : fourCells 2 13324 9 11 = fast49Blocks9 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell9 : weightedShellBall 2 13324 9 = fast49Shells 9 := by
  apply shell_from_blocks 2 13324 9 fast49Blocks9 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast49Shell9Block0
  · exact fast49Shell9Block1
  · exact fast49Shell9Block2
  · exact fast49Shell9Block3
  · exact fast49Shell9Block4
  · exact fast49Shell9Block5
  · exact fast49Shell9Block6
  · exact fast49Shell9Block7
  · exact fast49Shell9Block8
  · exact fast49Shell9Block9
  · exact fast49Shell9Block10
  · exact fast49Shell9Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast49Blocks10 : Fin 12 → Ball := ![⟨1185535772342416684414709542391093544105639832228206,588224909940948636878792852090813607050725629315184,86⟩,⟨1543950968692895740664647477544305769576323925,-1007327653067135408996960164052076418794014895,167⟩,⟨-1335877354747692192897095241231108664265,-46824543587447009224984403391351947831,6440⟩,⟨-167601934882920464695380375,221377262647866834603337162,36494⟩,⟨29276374559161,-8073927534797,18198981⟩,⟨0,0,14107370⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell10Block0 : fourCells 2 13324 10 0 = fast49Blocks10 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell10Block1 : fourCells 2 13324 10 1 = fast49Blocks10 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell10Block2 : fourCells 2 13324 10 2 = fast49Blocks10 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell10Block3 : fourCells 2 13324 10 3 = fast49Blocks10 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell10Block4 : fourCells 2 13324 10 4 = fast49Blocks10 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell10Block5 : fourCells 2 13324 10 5 = fast49Blocks10 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell10Block6 : fourCells 2 13324 10 6 = fast49Blocks10 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell10Block7 : fourCells 2 13324 10 7 = fast49Blocks10 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell10Block8 : fourCells 2 13324 10 8 = fast49Blocks10 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell10Block9 : fourCells 2 13324 10 9 = fast49Blocks10 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell10Block10 : fourCells 2 13324 10 10 = fast49Blocks10 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell10Block11 : fourCells 2 13324 10 11 = fast49Blocks10 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell10 : weightedShellBall 2 13324 10 = fast49Shells 10 := by
  apply shell_from_blocks 2 13324 10 fast49Blocks10 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast49Shell10Block0
  · exact fast49Shell10Block1
  · exact fast49Shell10Block2
  · exact fast49Shell10Block3
  · exact fast49Shell10Block4
  · exact fast49Shell10Block5
  · exact fast49Shell10Block6
  · exact fast49Shell10Block7
  · exact fast49Shell10Block8
  · exact fast49Shell10Block9
  · exact fast49Shell10Block10
  · exact fast49Shell10Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell11 : weightedShellBall 2 13324 11 = fast49Shells 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell12 : weightedShellBall 2 13324 12 = fast49Shells 12 := by decide +kernel

private def fast49Blocks13 : Fin 12 → Ball := ![⟨76986917831821152911442724439612733582097122756,28211719690099268570599621091467296615731179426,98⟩,⟨809811059411547281697375242812912916758,-616204751450189491940395372798856308454,214⟩,⟨-6621960787521734700778081780519,122416373311767741244285366388,17121⟩,⟨-63980572040805,90939193930666,95987⟩,⟨0,0,50863433⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell13Block0 : fourCells 2 13324 13 0 = fast49Blocks13 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell13Block1 : fourCells 2 13324 13 1 = fast49Blocks13 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell13Block2 : fourCells 2 13324 13 2 = fast49Blocks13 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell13Block3 : fourCells 2 13324 13 3 = fast49Blocks13 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell13Block4 : fourCells 2 13324 13 4 = fast49Blocks13 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell13Block5 : fourCells 2 13324 13 5 = fast49Blocks13 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell13Block6 : fourCells 2 13324 13 6 = fast49Blocks13 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell13Block7 : fourCells 2 13324 13 7 = fast49Blocks13 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell13Block8 : fourCells 2 13324 13 8 = fast49Blocks13 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell13Block9 : fourCells 2 13324 13 9 = fast49Blocks13 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell13Block10 : fourCells 2 13324 13 10 = fast49Blocks13 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell13Block11 : fourCells 2 13324 13 11 = fast49Blocks13 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell13 : weightedShellBall 2 13324 13 = fast49Shells 13 := by
  apply shell_from_blocks 2 13324 13 fast49Blocks13 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast49Shell13Block0
  · exact fast49Shell13Block1
  · exact fast49Shell13Block2
  · exact fast49Shell13Block3
  · exact fast49Shell13Block4
  · exact fast49Shell13Block5
  · exact fast49Shell13Block6
  · exact fast49Shell13Block7
  · exact fast49Shell13Block8
  · exact fast49Shell13Block9
  · exact fast49Shell13Block10
  · exact fast49Shell13Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell14 : weightedShellBall 2 13324 14 = fast49Shells 14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell15 : weightedShellBall 2 13324 15 = fast49Shells 15 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast49Blocks16 : Fin 12 → Ball := ![⟨5128798252879761444169883777686805756432303,1491526724108323290596952966245020618300465,115⟩,⟨456287771105722770333802811337926,-380579579586760290445939635816539,292⟩,⟨-34713838220075894959946,1789638153873394281378,48151⟩,⟨0,0,265844⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell16Block0 : fourCells 2 13324 16 0 = fast49Blocks16 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell16Block1 : fourCells 2 13324 16 1 = fast49Blocks16 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell16Block2 : fourCells 2 13324 16 2 = fast49Blocks16 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell16Block3 : fourCells 2 13324 16 3 = fast49Blocks16 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell16Block4 : fourCells 2 13324 16 4 = fast49Blocks16 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell16Block5 : fourCells 2 13324 16 5 = fast49Blocks16 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell16Block6 : fourCells 2 13324 16 6 = fast49Blocks16 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell16Block7 : fourCells 2 13324 16 7 = fast49Blocks16 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell16Block8 : fourCells 2 13324 16 8 = fast49Blocks16 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell16Block9 : fourCells 2 13324 16 9 = fast49Blocks16 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell16Block10 : fourCells 2 13324 16 10 = fast49Blocks16 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell16Block11 : fourCells 2 13324 16 11 = fast49Blocks16 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell16 : weightedShellBall 2 13324 16 = fast49Shells 16 := by
  apply shell_from_blocks 2 13324 16 fast49Blocks16 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast49Shell16Block0
  · exact fast49Shell16Block1
  · exact fast49Shell16Block2
  · exact fast49Shell16Block3
  · exact fast49Shell16Block4
  · exact fast49Shell16Block5
  · exact fast49Shell16Block6
  · exact fast49Shell16Block7
  · exact fast49Shell16Block8
  · exact fast49Shell16Block9
  · exact fast49Shell16Block10
  · exact fast49Shell16Block11

private def fast49Blocks17 : Fin 12 → Ball := ![⟨209132553888711264326329973044225830459319,56909561847341789479896449782350683243142,125⟩,⟨3811598895135115425661906815435,-3253008321085928286226225052092,326⟩,⟨-60847978561968998161,3647016905363806500,68559⟩,⟨0,0,376395⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell17Block0 : fourCells 2 13324 17 0 = fast49Blocks17 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell17Block1 : fourCells 2 13324 17 1 = fast49Blocks17 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell17Block2 : fourCells 2 13324 17 2 = fast49Blocks17 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell17Block3 : fourCells 2 13324 17 3 = fast49Blocks17 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell17Block4 : fourCells 2 13324 17 4 = fast49Blocks17 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell17Block5 : fourCells 2 13324 17 5 = fast49Blocks17 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell17Block6 : fourCells 2 13324 17 6 = fast49Blocks17 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell17Block7 : fourCells 2 13324 17 7 = fast49Blocks17 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell17Block8 : fourCells 2 13324 17 8 = fast49Blocks17 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell17Block9 : fourCells 2 13324 17 9 = fast49Blocks17 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell17Block10 : fourCells 2 13324 17 10 = fast49Blocks17 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell17Block11 : fourCells 2 13324 17 11 = fast49Blocks17 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell17 : weightedShellBall 2 13324 17 = fast49Shells 17 := by
  apply shell_from_blocks 2 13324 17 fast49Blocks17 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast49Shell17Block0
  · exact fast49Shell17Block1
  · exact fast49Shell17Block2
  · exact fast49Shell17Block3
  · exact fast49Shell17Block4
  · exact fast49Shell17Block5
  · exact fast49Shell17Block6
  · exact fast49Shell17Block7
  · exact fast49Shell17Block8
  · exact fast49Shell17Block9
  · exact fast49Shell17Block10
  · exact fast49Shell17Block11

private def fast49Blocks18 : Fin 12 → Ball := ![⟨8550482212207495232659422958821155170696,2186315208669786674333504538619834462406,134⟩,⟨31985443602853433372432057450,-27857052728379531947211517616,369⟩,⟨-107047765712672373,7212027632454688,97942⟩,⟨0,0,308670⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell18Block0 : fourCells 2 13324 18 0 = fast49Blocks18 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell18Block1 : fourCells 2 13324 18 1 = fast49Blocks18 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell18Block2 : fourCells 2 13324 18 2 = fast49Blocks18 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell18Block3 : fourCells 2 13324 18 3 = fast49Blocks18 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell18Block4 : fourCells 2 13324 18 4 = fast49Blocks18 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell18Block5 : fourCells 2 13324 18 5 = fast49Blocks18 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell18Block6 : fourCells 2 13324 18 6 = fast49Blocks18 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell18Block7 : fourCells 2 13324 18 7 = fast49Blocks18 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell18Block8 : fourCells 2 13324 18 8 = fast49Blocks18 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell18Block9 : fourCells 2 13324 18 9 = fast49Blocks18 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell18Block10 : fourCells 2 13324 18 10 = fast49Blocks18 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell18Block11 : fourCells 2 13324 18 11 = fast49Blocks18 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell18 : weightedShellBall 2 13324 18 = fast49Shells 18 := by
  apply shell_from_blocks 2 13324 18 fast49Blocks18 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast49Shell18Block0
  · exact fast49Shell18Block1
  · exact fast49Shell18Block2
  · exact fast49Shell18Block3
  · exact fast49Shell18Block4
  · exact fast49Shell18Block5
  · exact fast49Shell18Block6
  · exact fast49Shell18Block7
  · exact fast49Shell18Block8
  · exact fast49Shell18Block9
  · exact fast49Shell18Block10
  · exact fast49Shell18Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell19 : weightedShellBall 2 13324 19 = fast49Shells 19 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast49Blocks20 : Fin 12 → Ball := ![⟨14398538543026298294501780450295908987,3285200528687746089275096537640844312,158⟩,⟨2278894719364046059957886,-2053789802683464898714156,478⟩,⟨-334468504157,26750457687,201658⟩,⟨0,0,151299⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell20Block0 : fourCells 2 13324 20 0 = fast49Blocks20 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell20Block1 : fourCells 2 13324 20 1 = fast49Blocks20 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell20Block2 : fourCells 2 13324 20 2 = fast49Blocks20 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell20Block3 : fourCells 2 13324 20 3 = fast49Blocks20 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell20Block4 : fourCells 2 13324 20 4 = fast49Blocks20 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell20Block5 : fourCells 2 13324 20 5 = fast49Blocks20 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell20Block6 : fourCells 2 13324 20 6 = fast49Blocks20 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell20Block7 : fourCells 2 13324 20 7 = fast49Blocks20 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell20Block8 : fourCells 2 13324 20 8 = fast49Blocks20 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell20Block9 : fourCells 2 13324 20 9 = fast49Blocks20 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell20Block10 : fourCells 2 13324 20 10 = fast49Blocks20 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell20Block11 : fourCells 2 13324 20 11 = fast49Blocks20 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell20 : weightedShellBall 2 13324 20 = fast49Shells 20 := by
  apply shell_from_blocks 2 13324 20 fast49Blocks20 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast49Shell20Block0
  · exact fast49Shell20Block1
  · exact fast49Shell20Block2
  · exact fast49Shell20Block3
  · exact fast49Shell20Block4
  · exact fast49Shell20Block5
  · exact fast49Shell20Block6
  · exact fast49Shell20Block7
  · exact fast49Shell20Block8
  · exact fast49Shell20Block9
  · exact fast49Shell20Block10
  · exact fast49Shell20Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell21 : weightedShellBall 2 13324 21 = fast49Shells 21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell22 : weightedShellBall 2 13324 22 = fast49Shells 22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell23 : weightedShellBall 2 13324 23 = fast49Shells 23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell24 : weightedShellBall 2 13324 24 = fast49Shells 24 := by decide +kernel

private def fast49Blocks25 : Fin 12 → Ball := ![⟨1736073393663332528234113604037,312132635258590620148005654025,276⟩,⟨102854875248547,-98500643886376,986⟩,⟨0,0,785687⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell25Block0 : fourCells 2 13324 25 0 = fast49Blocks25 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell25Block1 : fourCells 2 13324 25 1 = fast49Blocks25 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell25Block2 : fourCells 2 13324 25 2 = fast49Blocks25 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell25Block3 : fourCells 2 13324 25 3 = fast49Blocks25 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell25Block4 : fourCells 2 13324 25 4 = fast49Blocks25 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell25Block5 : fourCells 2 13324 25 5 = fast49Blocks25 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell25Block6 : fourCells 2 13324 25 6 = fast49Blocks25 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell25Block7 : fourCells 2 13324 25 7 = fast49Blocks25 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell25Block8 : fourCells 2 13324 25 8 = fast49Blocks25 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell25Block9 : fourCells 2 13324 25 9 = fast49Blocks25 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell25Block10 : fourCells 2 13324 25 10 = fast49Blocks25 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell25Block11 : fourCells 2 13324 25 11 = fast49Blocks25 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell25 : weightedShellBall 2 13324 25 = fast49Shells 25 := by
  apply shell_from_blocks 2 13324 25 fast49Blocks25 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast49Shell25Block0
  · exact fast49Shell25Block1
  · exact fast49Shell25Block2
  · exact fast49Shell25Block3
  · exact fast49Shell25Block4
  · exact fast49Shell25Block5
  · exact fast49Shell25Block6
  · exact fast49Shell25Block7
  · exact fast49Shell25Block8
  · exact fast49Shell25Block9
  · exact fast49Shell25Block10
  · exact fast49Shell25Block11

private def fast49Blocks26 : Fin 12 → Ball := ![⟨72110745249036767332355013557,12437743193715768036404323403,313⟩,⟨883315917722,-853793456737,1151⟩,⟨0,0,603054⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell26Block0 : fourCells 2 13324 26 0 = fast49Blocks26 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell26Block1 : fourCells 2 13324 26 1 = fast49Blocks26 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell26Block2 : fourCells 2 13324 26 2 = fast49Blocks26 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell26Block3 : fourCells 2 13324 26 3 = fast49Blocks26 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell26Block4 : fourCells 2 13324 26 4 = fast49Blocks26 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell26Block5 : fourCells 2 13324 26 5 = fast49Blocks26 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell26Block6 : fourCells 2 13324 26 6 = fast49Blocks26 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell26Block7 : fourCells 2 13324 26 7 = fast49Blocks26 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell26Block8 : fourCells 2 13324 26 8 = fast49Blocks26 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell26Block9 : fourCells 2 13324 26 9 = fast49Blocks26 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell26Block10 : fourCells 2 13324 26 10 = fast49Blocks26 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell26Block11 : fourCells 2 13324 26 11 = fast49Blocks26 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell26 : weightedShellBall 2 13324 26 = fast49Shells 26 := by
  apply shell_from_blocks 2 13324 26 fast49Blocks26 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast49Shell26Block0
  · exact fast49Shell26Block1
  · exact fast49Shell26Block2
  · exact fast49Shell26Block3
  · exact fast49Shell26Block4
  · exact fast49Shell26Block5
  · exact fast49Shell26Block6
  · exact fast49Shell26Block7
  · exact fast49Shell26Block8
  · exact fast49Shell26Block9
  · exact fast49Shell26Block10
  · exact fast49Shell26Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell27 : weightedShellBall 2 13324 27 = fast49Shells 27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell28 : weightedShellBall 2 13324 28 = fast49Shells 28 := by decide +kernel

private def fast49Blocks29 : Fin 12 → Ball := ![⟨5209981948352349214911192,800923879015022153187064,478⟩,⟨565435,-559756,1862⟩,⟨0,0,723011⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell29Block0 : fourCells 2 13324 29 0 = fast49Blocks29 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell29Block1 : fourCells 2 13324 29 1 = fast49Blocks29 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell29Block2 : fourCells 2 13324 29 2 = fast49Blocks29 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell29Block3 : fourCells 2 13324 29 3 = fast49Blocks29 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell29Block4 : fourCells 2 13324 29 4 = fast49Blocks29 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell29Block5 : fourCells 2 13324 29 5 = fast49Blocks29 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell29Block6 : fourCells 2 13324 29 6 = fast49Blocks29 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell29Block7 : fourCells 2 13324 29 7 = fast49Blocks29 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell29Block8 : fourCells 2 13324 29 8 = fast49Blocks29 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell29Block9 : fourCells 2 13324 29 9 = fast49Blocks29 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell29Block10 : fourCells 2 13324 29 10 = fast49Blocks29 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell29Block11 : fourCells 2 13324 29 11 = fast49Blocks29 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell29 : weightedShellBall 2 13324 29 = fast49Shells 29 := by
  apply shell_from_blocks 2 13324 29 fast49Blocks29 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast49Shell29Block0
  · exact fast49Shell29Block1
  · exact fast49Shell29Block2
  · exact fast49Shell29Block3
  · exact fast49Shell29Block4
  · exact fast49Shell29Block5
  · exact fast49Shell29Block6
  · exact fast49Shell29Block7
  · exact fast49Shell29Block8
  · exact fast49Shell29Block9
  · exact fast49Shell29Block10
  · exact fast49Shell29Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell30 : weightedShellBall 2 13324 30 = fast49Shells 30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell31 : weightedShellBall 2 13324 31 = fast49Shells 31 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast49Blocks32 : Fin 12 → Ball := ![⟨380407403250841349962,52745368017380035831,757⟩,⟨0,0,3071⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell32Block0 : fourCells 2 13324 32 0 = fast49Blocks32 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell32Block1 : fourCells 2 13324 32 1 = fast49Blocks32 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell32Block2 : fourCells 2 13324 32 2 = fast49Blocks32 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell32Block3 : fourCells 2 13324 32 3 = fast49Blocks32 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell32Block4 : fourCells 2 13324 32 4 = fast49Blocks32 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell32Block5 : fourCells 2 13324 32 5 = fast49Blocks32 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell32Block6 : fourCells 2 13324 32 6 = fast49Blocks32 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell32Block7 : fourCells 2 13324 32 7 = fast49Blocks32 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell32Block8 : fourCells 2 13324 32 8 = fast49Blocks32 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell32Block9 : fourCells 2 13324 32 9 = fast49Blocks32 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell32Block10 : fourCells 2 13324 32 10 = fast49Blocks32 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell32Block11 : fourCells 2 13324 32 11 = fast49Blocks32 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell32 : weightedShellBall 2 13324 32 = fast49Shells 32 := by
  apply shell_from_blocks 2 13324 32 fast49Blocks32 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast49Shell32Block0
  · exact fast49Shell32Block1
  · exact fast49Shell32Block2
  · exact fast49Shell32Block3
  · exact fast49Shell32Block4
  · exact fast49Shell32Block5
  · exact fast49Shell32Block6
  · exact fast49Shell32Block7
  · exact fast49Shell32Block8
  · exact fast49Shell32Block9
  · exact fast49Shell32Block10
  · exact fast49Shell32Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell33 : weightedShellBall 2 13324 33 = fast49Shells 33 := by decide +kernel

private def fast49Blocks34 : Fin 12 → Ball := ![⟨667855562348885365,86919705286132439,1052⟩,⟨0,0,4317⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell34Block0 : fourCells 2 13324 34 0 = fast49Blocks34 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell34Block1 : fourCells 2 13324 34 1 = fast49Blocks34 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell34Block2 : fourCells 2 13324 34 2 = fast49Blocks34 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell34Block3 : fourCells 2 13324 34 3 = fast49Blocks34 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell34Block4 : fourCells 2 13324 34 4 = fast49Blocks34 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell34Block5 : fourCells 2 13324 34 5 = fast49Blocks34 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell34Block6 : fourCells 2 13324 34 6 = fast49Blocks34 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell34Block7 : fourCells 2 13324 34 7 = fast49Blocks34 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell34Block8 : fourCells 2 13324 34 8 = fast49Blocks34 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell34Block9 : fourCells 2 13324 34 9 = fast49Blocks34 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell34Block10 : fourCells 2 13324 34 10 = fast49Blocks34 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell34Block11 : fourCells 2 13324 34 11 = fast49Blocks34 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell34 : weightedShellBall 2 13324 34 = fast49Shells 34 := by
  apply shell_from_blocks 2 13324 34 fast49Blocks34 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast49Shell34Block0
  · exact fast49Shell34Block1
  · exact fast49Shell34Block2
  · exact fast49Shell34Block3
  · exact fast49Shell34Block4
  · exact fast49Shell34Block5
  · exact fast49Shell34Block6
  · exact fast49Shell34Block7
  · exact fast49Shell34Block8
  · exact fast49Shell34Block9
  · exact fast49Shell34Block10
  · exact fast49Shell34Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell35 : weightedShellBall 2 13324 35 = fast49Shells 35 := by decide +kernel

private def fast49Blocks36 : Fin 12 → Ball := ![⟨1176590106368922,144277783637562,1470⟩,⟨0,0,3574⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell36Block0 : fourCells 2 13324 36 0 = fast49Blocks36 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell36Block1 : fourCells 2 13324 36 1 = fast49Blocks36 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell36Block2 : fourCells 2 13324 36 2 = fast49Blocks36 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell36Block3 : fourCells 2 13324 36 3 = fast49Blocks36 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell36Block4 : fourCells 2 13324 36 4 = fast49Blocks36 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell36Block5 : fourCells 2 13324 36 5 = fast49Blocks36 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell36Block6 : fourCells 2 13324 36 6 = fast49Blocks36 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell36Block7 : fourCells 2 13324 36 7 = fast49Blocks36 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell36Block8 : fourCells 2 13324 36 8 = fast49Blocks36 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell36Block9 : fourCells 2 13324 36 9 = fast49Blocks36 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell36Block10 : fourCells 2 13324 36 10 = fast49Blocks36 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell36Block11 : fourCells 2 13324 36 11 = fast49Blocks36 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell36 : weightedShellBall 2 13324 36 = fast49Shells 36 := by
  apply shell_from_blocks 2 13324 36 fast49Blocks36 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast49Shell36Block0
  · exact fast49Shell36Block1
  · exact fast49Shell36Block2
  · exact fast49Shell36Block3
  · exact fast49Shell36Block4
  · exact fast49Shell36Block5
  · exact fast49Shell36Block6
  · exact fast49Shell36Block7
  · exact fast49Shell36Block8
  · exact fast49Shell36Block9
  · exact fast49Shell36Block10
  · exact fast49Shell36Block11

private def fast49Blocks37 : Fin 12 → Ball := ![⟨49443915446990,5892666898438,1738⟩,⟨0,0,2569⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell37Block0 : fourCells 2 13324 37 0 = fast49Blocks37 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell37Block1 : fourCells 2 13324 37 1 = fast49Blocks37 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell37Block2 : fourCells 2 13324 37 2 = fast49Blocks37 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell37Block3 : fourCells 2 13324 37 3 = fast49Blocks37 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell37Block4 : fourCells 2 13324 37 4 = fast49Blocks37 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell37Block5 : fourCells 2 13324 37 5 = fast49Blocks37 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell37Block6 : fourCells 2 13324 37 6 = fast49Blocks37 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell37Block7 : fourCells 2 13324 37 7 = fast49Blocks37 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell37Block8 : fourCells 2 13324 37 8 = fast49Blocks37 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell37Block9 : fourCells 2 13324 37 9 = fast49Blocks37 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell37Block10 : fourCells 2 13324 37 10 = fast49Blocks37 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell37Block11 : fourCells 2 13324 37 11 = fast49Blocks37 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell37 : weightedShellBall 2 13324 37 = fast49Shells 37 := by
  apply shell_from_blocks 2 13324 37 fast49Blocks37 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast49Shell37Block0
  · exact fast49Shell37Block1
  · exact fast49Shell37Block2
  · exact fast49Shell37Block3
  · exact fast49Shell37Block4
  · exact fast49Shell37Block5
  · exact fast49Shell37Block6
  · exact fast49Shell37Block7
  · exact fast49Shell37Block8
  · exact fast49Shell37Block9
  · exact fast49Shell37Block10
  · exact fast49Shell37Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell38 : weightedShellBall 2 13324 38 = fast49Shells 38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell39 : weightedShellBall 2 13324 39 = fast49Shells 39 := by decide +kernel

private def fast49Blocks40 : Fin 12 → Ball := ![⟨3684996909,405037416,2934⟩,⟨0,0,1691⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell40Block0 : fourCells 2 13324 40 0 = fast49Blocks40 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell40Block1 : fourCells 2 13324 40 1 = fast49Blocks40 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell40Block2 : fourCells 2 13324 40 2 = fast49Blocks40 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell40Block3 : fourCells 2 13324 40 3 = fast49Blocks40 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell40Block4 : fourCells 2 13324 40 4 = fast49Blocks40 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell40Block5 : fourCells 2 13324 40 5 = fast49Blocks40 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell40Block6 : fourCells 2 13324 40 6 = fast49Blocks40 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell40Block7 : fourCells 2 13324 40 7 = fast49Blocks40 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell40Block8 : fourCells 2 13324 40 8 = fast49Blocks40 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell40Block9 : fourCells 2 13324 40 9 = fast49Blocks40 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell40Block10 : fourCells 2 13324 40 10 = fast49Blocks40 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell40Block11 : fourCells 2 13324 40 11 = fast49Blocks40 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell40 : weightedShellBall 2 13324 40 = fast49Shells 40 := by
  apply shell_from_blocks 2 13324 40 fast49Blocks40 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast49Shell40Block0
  · exact fast49Shell40Block1
  · exact fast49Shell40Block2
  · exact fast49Shell40Block3
  · exact fast49Shell40Block4
  · exact fast49Shell40Block5
  · exact fast49Shell40Block6
  · exact fast49Shell40Block7
  · exact fast49Shell40Block8
  · exact fast49Shell40Block9
  · exact fast49Shell40Block10
  · exact fast49Shell40Block11

private def fast49Blocks41 : Fin 12 → Ball := ![⟨155280111,16636571,3507⟩,⟨0,0,3277⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell41Block0 : fourCells 2 13324 41 0 = fast49Blocks41 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell41Block1 : fourCells 2 13324 41 1 = fast49Blocks41 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell41Block2 : fourCells 2 13324 41 2 = fast49Blocks41 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell41Block3 : fourCells 2 13324 41 3 = fast49Blocks41 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell41Block4 : fourCells 2 13324 41 4 = fast49Blocks41 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell41Block5 : fourCells 2 13324 41 5 = fast49Blocks41 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell41Block6 : fourCells 2 13324 41 6 = fast49Blocks41 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell41Block7 : fourCells 2 13324 41 7 = fast49Blocks41 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell41Block8 : fourCells 2 13324 41 8 = fast49Blocks41 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell41Block9 : fourCells 2 13324 41 9 = fast49Blocks41 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell41Block10 : fourCells 2 13324 41 10 = fast49Blocks41 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell41Block11 : fourCells 2 13324 41 11 = fast49Blocks41 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell41 : weightedShellBall 2 13324 41 = fast49Shells 41 := by
  apply shell_from_blocks 2 13324 41 fast49Blocks41 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast49Shell41Block0
  · exact fast49Shell41Block1
  · exact fast49Shell41Block2
  · exact fast49Shell41Block3
  · exact fast49Shell41Block4
  · exact fast49Shell41Block5
  · exact fast49Shell41Block6
  · exact fast49Shell41Block7
  · exact fast49Shell41Block8
  · exact fast49Shell41Block9
  · exact fast49Shell41Block10
  · exact fast49Shell41Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell42 : weightedShellBall 2 13324 42 = fast49Shells 42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell43 : weightedShellBall 2 13324 43 = fast49Shells 43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell44 : weightedShellBall 2 13324 44 = fast49Shells 44 := by decide +kernel

private def fast49Blocks45 : Fin 12 → Ball := ![⟨433,56,7201⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell45Block0 : fourCells 2 13324 45 0 = fast49Blocks45 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell45Block1 : fourCells 2 13324 45 1 = fast49Blocks45 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell45Block2 : fourCells 2 13324 45 2 = fast49Blocks45 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell45Block3 : fourCells 2 13324 45 3 = fast49Blocks45 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell45Block4 : fourCells 2 13324 45 4 = fast49Blocks45 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell45Block5 : fourCells 2 13324 45 5 = fast49Blocks45 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell45Block6 : fourCells 2 13324 45 6 = fast49Blocks45 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell45Block7 : fourCells 2 13324 45 7 = fast49Blocks45 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell45Block8 : fourCells 2 13324 45 8 = fast49Blocks45 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell45Block9 : fourCells 2 13324 45 9 = fast49Blocks45 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell45Block10 : fourCells 2 13324 45 10 = fast49Blocks45 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell45Block11 : fourCells 2 13324 45 11 = fast49Blocks45 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell45 : weightedShellBall 2 13324 45 = fast49Shells 45 := by
  apply shell_from_blocks 2 13324 45 fast49Blocks45 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast49Shell45Block0
  · exact fast49Shell45Block1
  · exact fast49Shell45Block2
  · exact fast49Shell45Block3
  · exact fast49Shell45Block4
  · exact fast49Shell45Block5
  · exact fast49Shell45Block6
  · exact fast49Shell45Block7
  · exact fast49Shell45Block8
  · exact fast49Shell45Block9
  · exact fast49Shell45Block10
  · exact fast49Shell45Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell46 : weightedShellBall 2 13324 46 = fast49Shells 46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell47 : weightedShellBall 2 13324 47 = fast49Shells 47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell48 : weightedShellBall 2 13324 48 = fast49Shells 48 := by decide +kernel

private def fast49Blocks49 : Fin 12 → Ball := ![⟨0,0,10874⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell49Block0 : fourCells 2 13324 49 0 = fast49Blocks49 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell49Block1 : fourCells 2 13324 49 1 = fast49Blocks49 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell49Block2 : fourCells 2 13324 49 2 = fast49Blocks49 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell49Block3 : fourCells 2 13324 49 3 = fast49Blocks49 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell49Block4 : fourCells 2 13324 49 4 = fast49Blocks49 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell49Block5 : fourCells 2 13324 49 5 = fast49Blocks49 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell49Block6 : fourCells 2 13324 49 6 = fast49Blocks49 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell49Block7 : fourCells 2 13324 49 7 = fast49Blocks49 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell49Block8 : fourCells 2 13324 49 8 = fast49Blocks49 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell49Block9 : fourCells 2 13324 49 9 = fast49Blocks49 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell49Block10 : fourCells 2 13324 49 10 = fast49Blocks49 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell49Block11 : fourCells 2 13324 49 11 = fast49Blocks49 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell49 : weightedShellBall 2 13324 49 = fast49Shells 49 := by
  apply shell_from_blocks 2 13324 49 fast49Blocks49 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast49Shell49Block0
  · exact fast49Shell49Block1
  · exact fast49Shell49Block2
  · exact fast49Shell49Block3
  · exact fast49Shell49Block4
  · exact fast49Shell49Block5
  · exact fast49Shell49Block6
  · exact fast49Shell49Block7
  · exact fast49Shell49Block8
  · exact fast49Shell49Block9
  · exact fast49Shell49Block10
  · exact fast49Shell49Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast49Blocks50 : Fin 12 → Ball := ![⟨0,0,11610⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell50Block0 : fourCells 2 13324 50 0 = fast49Blocks50 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell50Block1 : fourCells 2 13324 50 1 = fast49Blocks50 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell50Block2 : fourCells 2 13324 50 2 = fast49Blocks50 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell50Block3 : fourCells 2 13324 50 3 = fast49Blocks50 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell50Block4 : fourCells 2 13324 50 4 = fast49Blocks50 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell50Block5 : fourCells 2 13324 50 5 = fast49Blocks50 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell50Block6 : fourCells 2 13324 50 6 = fast49Blocks50 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell50Block7 : fourCells 2 13324 50 7 = fast49Blocks50 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell50Block8 : fourCells 2 13324 50 8 = fast49Blocks50 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell50Block9 : fourCells 2 13324 50 9 = fast49Blocks50 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell50Block10 : fourCells 2 13324 50 10 = fast49Blocks50 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell50Block11 : fourCells 2 13324 50 11 = fast49Blocks50 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell50 : weightedShellBall 2 13324 50 = fast49Shells 50 := by
  apply shell_from_blocks 2 13324 50 fast49Blocks50 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast49Shell50Block0
  · exact fast49Shell50Block1
  · exact fast49Shell50Block2
  · exact fast49Shell50Block3
  · exact fast49Shell50Block4
  · exact fast49Shell50Block5
  · exact fast49Shell50Block6
  · exact fast49Shell50Block7
  · exact fast49Shell50Block8
  · exact fast49Shell50Block9
  · exact fast49Shell50Block10
  · exact fast49Shell50Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell51 : weightedShellBall 2 13324 51 = fast49Shells 51 := by decide +kernel

private def fast49Blocks52 : Fin 12 → Ball := ![⟨0,0,9122⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell52Block0 : fourCells 2 13324 52 0 = fast49Blocks52 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell52Block1 : fourCells 2 13324 52 1 = fast49Blocks52 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell52Block2 : fourCells 2 13324 52 2 = fast49Blocks52 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell52Block3 : fourCells 2 13324 52 3 = fast49Blocks52 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell52Block4 : fourCells 2 13324 52 4 = fast49Blocks52 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell52Block5 : fourCells 2 13324 52 5 = fast49Blocks52 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell52Block6 : fourCells 2 13324 52 6 = fast49Blocks52 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell52Block7 : fourCells 2 13324 52 7 = fast49Blocks52 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell52Block8 : fourCells 2 13324 52 8 = fast49Blocks52 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell52Block9 : fourCells 2 13324 52 9 = fast49Blocks52 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell52Block10 : fourCells 2 13324 52 10 = fast49Blocks52 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell52Block11 : fourCells 2 13324 52 11 = fast49Blocks52 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell52 : weightedShellBall 2 13324 52 = fast49Shells 52 := by
  apply shell_from_blocks 2 13324 52 fast49Blocks52 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast49Shell52Block0
  · exact fast49Shell52Block1
  · exact fast49Shell52Block2
  · exact fast49Shell52Block3
  · exact fast49Shell52Block4
  · exact fast49Shell52Block5
  · exact fast49Shell52Block6
  · exact fast49Shell52Block7
  · exact fast49Shell52Block8
  · exact fast49Shell52Block9
  · exact fast49Shell52Block10
  · exact fast49Shell52Block11

private def fast49Blocks53 : Fin 12 → Ball := ![⟨0,0,10948⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell53Block0 : fourCells 2 13324 53 0 = fast49Blocks53 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell53Block1 : fourCells 2 13324 53 1 = fast49Blocks53 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell53Block2 : fourCells 2 13324 53 2 = fast49Blocks53 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell53Block3 : fourCells 2 13324 53 3 = fast49Blocks53 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell53Block4 : fourCells 2 13324 53 4 = fast49Blocks53 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell53Block5 : fourCells 2 13324 53 5 = fast49Blocks53 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell53Block6 : fourCells 2 13324 53 6 = fast49Blocks53 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell53Block7 : fourCells 2 13324 53 7 = fast49Blocks53 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell53Block8 : fourCells 2 13324 53 8 = fast49Blocks53 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell53Block9 : fourCells 2 13324 53 9 = fast49Blocks53 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell53Block10 : fourCells 2 13324 53 10 = fast49Blocks53 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell53Block11 : fourCells 2 13324 53 11 = fast49Blocks53 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell53 : weightedShellBall 2 13324 53 = fast49Shells 53 := by
  apply shell_from_blocks 2 13324 53 fast49Blocks53 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast49Shell53Block0
  · exact fast49Shell53Block1
  · exact fast49Shell53Block2
  · exact fast49Shell53Block3
  · exact fast49Shell53Block4
  · exact fast49Shell53Block5
  · exact fast49Shell53Block6
  · exact fast49Shell53Block7
  · exact fast49Shell53Block8
  · exact fast49Shell53Block9
  · exact fast49Shell53Block10
  · exact fast49Shell53Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell54 : weightedShellBall 2 13324 54 = fast49Shells 54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell55 : weightedShellBall 2 13324 55 = fast49Shells 55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell56 : weightedShellBall 2 13324 56 = fast49Shells 56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell57 : weightedShellBall 2 13324 57 = fast49Shells 57 := by decide +kernel

private def fast49Blocks58 : Fin 12 → Ball := ![⟨0,0,11650⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell58Block0 : fourCells 2 13324 58 0 = fast49Blocks58 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell58Block1 : fourCells 2 13324 58 1 = fast49Blocks58 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell58Block2 : fourCells 2 13324 58 2 = fast49Blocks58 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell58Block3 : fourCells 2 13324 58 3 = fast49Blocks58 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell58Block4 : fourCells 2 13324 58 4 = fast49Blocks58 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell58Block5 : fourCells 2 13324 58 5 = fast49Blocks58 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell58Block6 : fourCells 2 13324 58 6 = fast49Blocks58 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell58Block7 : fourCells 2 13324 58 7 = fast49Blocks58 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell58Block8 : fourCells 2 13324 58 8 = fast49Blocks58 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell58Block9 : fourCells 2 13324 58 9 = fast49Blocks58 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell58Block10 : fourCells 2 13324 58 10 = fast49Blocks58 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell58Block11 : fourCells 2 13324 58 11 = fast49Blocks58 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell58 : weightedShellBall 2 13324 58 = fast49Shells 58 := by
  apply shell_from_blocks 2 13324 58 fast49Blocks58 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast49Shell58Block0
  · exact fast49Shell58Block1
  · exact fast49Shell58Block2
  · exact fast49Shell58Block3
  · exact fast49Shell58Block4
  · exact fast49Shell58Block5
  · exact fast49Shell58Block6
  · exact fast49Shell58Block7
  · exact fast49Shell58Block8
  · exact fast49Shell58Block9
  · exact fast49Shell58Block10
  · exact fast49Shell58Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell59 : weightedShellBall 2 13324 59 = fast49Shells 59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shell60 : weightedShellBall 2 13324 60 = fast49Shells 60 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast49Shells_correct : ∀ n : Fin 61, weightedShellBall 2 13324 n.val = fast49Shells n := by
  intro n
  fin_cases n
  · exact fast49Shell0
  · exact fast49Shell1
  · exact fast49Shell2
  · exact fast49Shell3
  · exact fast49Shell4
  · exact fast49Shell5
  · exact fast49Shell6
  · exact fast49Shell7
  · exact fast49Shell8
  · exact fast49Shell9
  · exact fast49Shell10
  · exact fast49Shell11
  · exact fast49Shell12
  · exact fast49Shell13
  · exact fast49Shell14
  · exact fast49Shell15
  · exact fast49Shell16
  · exact fast49Shell17
  · exact fast49Shell18
  · exact fast49Shell19
  · exact fast49Shell20
  · exact fast49Shell21
  · exact fast49Shell22
  · exact fast49Shell23
  · exact fast49Shell24
  · exact fast49Shell25
  · exact fast49Shell26
  · exact fast49Shell27
  · exact fast49Shell28
  · exact fast49Shell29
  · exact fast49Shell30
  · exact fast49Shell31
  · exact fast49Shell32
  · exact fast49Shell33
  · exact fast49Shell34
  · exact fast49Shell35
  · exact fast49Shell36
  · exact fast49Shell37
  · exact fast49Shell38
  · exact fast49Shell39
  · exact fast49Shell40
  · exact fast49Shell41
  · exact fast49Shell42
  · exact fast49Shell43
  · exact fast49Shell44
  · exact fast49Shell45
  · exact fast49Shell46
  · exact fast49Shell47
  · exact fast49Shell48
  · exact fast49Shell49
  · exact fast49Shell50
  · exact fast49Shell51
  · exact fast49Shell52
  · exact fast49Shell53
  · exact fast49Shell54
  · exact fast49Shell55
  · exact fast49Shell56
  · exact fast49Shell57
  · exact fast49Shell58
  · exact fast49Shell59
  · exact fast49Shell60

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private def endpointCert49 : endpointGuard 2 4 true := by
  have h := endpointSum_eq_table 2 13324 fast49Shells fast49Shells_correct
  unfold endpointGuard
  rw [show endpointMilli 2 4 true = 13324 by decide, h]
  decide +kernel

end A263979EndpointRuntime
namespace A263979EndpointRuntime

def fast50Shells : Fin 61 → Ball := ![⟨0,0,0⟩,⟨-3914360649396783811384959200956967383161962789955091607888052624,17853753215113866653015132810533775821009797344900345215406910656,91735113218736⟩,⟨872040822085333411471035862567414097149688000535853056982079488,-52522840893967351151144536466949943530956117267399671492582434816,65532692310272⟩,⟨0,0,0⟩,⟨2314944467345196887550212884463306919077594310154109945040142336,5439305515090627275481250999324413546012951816562636965567660032,46544911253504⟩,⟨728009406846008113010214639119349034811570444940076210759688192,1121817770381560561224633226229834569504248874322404311238272072,327903231564160⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-688242002787777801607122851562139872983199374769061954060288,-534901225818625553727235044543457743654689453710168031232000,32860968845312⟩,⟨57345503551875648213004882479843429820411971939606461173212,38420844253535051614557539885625964748450975701535034792456,87947875608804⟩,⟨-6615507927871610506208260580806395570132145055151440469504,-3899014360159609949835959827124638000851323625407447772160,232661307852288⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨2033662367599743065173463860189971363028856758696735808,882986415135585662236156987254750447356301876145358392,1723452597421128⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨333970413054349342247105613282371032149545057255424,114956557545376023585017224219848072679499763810304,23120949805056⟩,⟨-38521826033502512233507826564368320685693657976768,-12404866594750038725008206927714738401106157232168,92419044575648⟩,⟨-1135935379378557791981827836312995443974511224576,-343658423453583360843058270138292348377944857856,61873949509632⟩,⟨0,0,0⟩,⟨5439565772679986531839790979328890133637562368,1468102479054151621025354479898943145497395200,164731444068352⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨2115526895737224933610034246335478561964,449783147566771330040959972845446261868,1137456077544672⟩,⟨-126151967006600296346276364694980209664,-25729623043835366438130962453708692992,1212627663880192⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-3581935988312766447268722731162160,-651081705917585615887150900604016,580488301086328⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-1621792317652221952922813988864,-265870496251339053051605417984,17858474016768⟩,⟨0,0,0⟩,⟨8033371661784628273757282304,1236123747376226815762374656,70659543492608⟩,⟨0,0,0⟩,⟨10185260383032472771264512,1476610710360196302913536,48341982117888⟩,⟨-403232493700476888830120,-56815975630835681592072,39451984265192⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-90401563994520289280,-11747376593159323648,135291924905984⟩,⟨-1412975435889759896,-178972972431904560,73789322790456⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨21786138942624,2598346846368,424779741172584⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,662776196332684⟩,⟨0,0,1010063286357504⟩,⟨0,0,0⟩,⟨0,0,1166428010610688⟩,⟨0,0,2167045104269880⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,590527688038400⟩,⟨0,0,0⟩,⟨0,0,0⟩]

end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell0 : weightedShellBall 2 15751 0 = fast50Shells 0 := by decide +kernel

private def fast50Blocks1 : Fin 12 → Ball := ![⟨2011328575403439095619177800074197225541535673058482618411165153,-8772322289325691433159656025945681553638642417646947557316370479,3341⟩,⟨-21527323804866942140100523805238321176866923065697686418267079056,14371882163964361919946866148734813886720768355731192629946228126,5981⟩,⟨7555188956774682088592523581411564466246624383733552023587727251,766363907497485132693960903145982491674403748401509080038777020,10612⟩,⟨12547242445434676291742918984785357219756745906973073394865006041,604892766703437655053578553515052552967922720492103113595076744,7525⟩,⟨-1521256460232698138208851756072094302012439062475704147553897712,-2461889370028820218744077954915724823716443887469036534102931794,93281⟩,⟨-43514478162411348100047979502481370831561484815732558784304544,-46049830211933639451844479952179403590611496492004994612657590,469975⟩,⟨-255390291130180906505785636413074358881915989331946898343132,560935441844847653437198665565337480780581320677752961579062,12080752⟩,⟨-6409164750446628296969384917045186640468485821537924849,19737775245009017579151529253498952843762822214685848441,61185257⟩,⟨353128961657845279032538073163852680660723891143674,7154252500863080073906094189634150225029112253906,3215160356⟩,⟨39611629302067811183981161892823970449966,417154014572535182519414527173796272296,15533034224⟩,⟨-522104752325649493593655955948,-2264774053265439981604252348068,4138622612188⟩,⟨0,0,18776333641192⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell1Block0 : fourCells 2 15751 1 0 = fast50Blocks1 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell1Block1 : fourCells 2 15751 1 1 = fast50Blocks1 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell1Block2 : fourCells 2 15751 1 2 = fast50Blocks1 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell1Block3 : fourCells 2 15751 1 3 = fast50Blocks1 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell1Block4 : fourCells 2 15751 1 4 = fast50Blocks1 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell1Block5 : fourCells 2 15751 1 5 = fast50Blocks1 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell1Block6 : fourCells 2 15751 1 6 = fast50Blocks1 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell1Block7 : fourCells 2 15751 1 7 = fast50Blocks1 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell1Block8 : fourCells 2 15751 1 8 = fast50Blocks1 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell1Block9 : fourCells 2 15751 1 9 = fast50Blocks1 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell1Block10 : fourCells 2 15751 1 10 = fast50Blocks1 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell1Block11 : fourCells 2 15751 1 11 = fast50Blocks1 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell1 : weightedShellBall 2 15751 1 = fast50Shells 1 := by
  apply shell_from_blocks 2 15751 1 fast50Blocks1 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast50Shell1Block0
  · exact fast50Shell1Block1
  · exact fast50Shell1Block2
  · exact fast50Shell1Block3
  · exact fast50Shell1Block4
  · exact fast50Shell1Block5
  · exact fast50Shell1Block6
  · exact fast50Shell1Block7
  · exact fast50Shell1Block8
  · exact fast50Shell1Block9
  · exact fast50Shell1Block10
  · exact fast50Shell1Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast50Blocks2 : Fin 12 → Ball := ![⟨-14930384477433002716994191694996373261722777336886303427270057,82563055050126047405579491222160281361499910393123210081107504,144⟩,⟨-17439204485395522094454112703610428894317802665932366290176115,137689761304443863179730460819191822138024202262418046451909066,141⟩,⟨28424522556871240602897450567823258615224403157792412206415695,-14642407336795081439248596221475211755370627216308219622390417,1138⟩,⟨544616580231150159292648789208032032679668598779535879360678,-439766774244683621183413434790895048081863439902911884782261,5278⟩,⟨-5959423635054418608107633463920651488509923983518187441408,-3294913924541359748991734501620344085165321429238632797624,132880⟩,⟨-211909263079756002502197313030751897811000937105896822,-87549522341431554724738577031707103351281144819444745,675642⟩,⟨-382090936380045332518706161659074238580576202313,3883610460513679934917968908807959499209880692118,35515703⟩,⟨-38615584722815602794585643741686455816,435968242503434542139932744290718920811,172529509⟩,⟨25395150400889020323183829910,-3805932968143083275405314316,45993383898⟩,⟨0,0,209784835004⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell2Block0 : fourCells 2 15751 2 0 = fast50Blocks2 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell2Block1 : fourCells 2 15751 2 1 = fast50Blocks2 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell2Block2 : fourCells 2 15751 2 2 = fast50Blocks2 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell2Block3 : fourCells 2 15751 2 3 = fast50Blocks2 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell2Block4 : fourCells 2 15751 2 4 = fast50Blocks2 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell2Block5 : fourCells 2 15751 2 5 = fast50Blocks2 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell2Block6 : fourCells 2 15751 2 6 = fast50Blocks2 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell2Block7 : fourCells 2 15751 2 7 = fast50Blocks2 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell2Block8 : fourCells 2 15751 2 8 = fast50Blocks2 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell2Block9 : fourCells 2 15751 2 9 = fast50Blocks2 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell2Block10 : fourCells 2 15751 2 10 = fast50Blocks2 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell2Block11 : fourCells 2 15751 2 11 = fast50Blocks2 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell2 : weightedShellBall 2 15751 2 = fast50Shells 2 := by
  apply shell_from_blocks 2 15751 2 fast50Blocks2 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast50Shell2Block0
  · exact fast50Shell2Block1
  · exact fast50Shell2Block2
  · exact fast50Shell2Block3
  · exact fast50Shell2Block4
  · exact fast50Shell2Block5
  · exact fast50Shell2Block6
  · exact fast50Shell2Block7
  · exact fast50Shell2Block8
  · exact fast50Shell2Block9
  · exact fast50Shell2Block10
  · exact fast50Shell2Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell3 : weightedShellBall 2 15751 3 = fast50Shells 3 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast50Blocks4 : Fin 12 → Ball := ![⟨136875249782934966874332337164658743964892680584769304269400,325674970495656166710601062551027097566151129754342561858059,79⟩,⟨4376334228814347786369287539258159106242450136477355234146,6376707636332526668210847659943443651057099231971837594114,124⟩,⟨41412116413479237401449776134592609098522693646778403311,-62813867926016697658676920172543863325188008478763785433,1575⟩,⟨1146366771062964327923236462253637615461312862035995,-2259011963784883877711375418629122983343356931691281,7537⟩,⟨-42450242421710205599958340979156565705374967415,-7544226758607102360534623595540997222121950690,390211⟩,⟨-4769073706884507347395990293330981839,-799787828101879801608792388820750276,1905002⟩,⟨20112062358274159468081606,282999154170802754123830955,508043163⟩,⟨0,0,2330528240⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell4Block0 : fourCells 2 15751 4 0 = fast50Blocks4 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell4Block1 : fourCells 2 15751 4 1 = fast50Blocks4 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell4Block2 : fourCells 2 15751 4 2 = fast50Blocks4 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell4Block3 : fourCells 2 15751 4 3 = fast50Blocks4 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell4Block4 : fourCells 2 15751 4 4 = fast50Blocks4 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell4Block5 : fourCells 2 15751 4 5 = fast50Blocks4 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell4Block6 : fourCells 2 15751 4 6 = fast50Blocks4 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell4Block7 : fourCells 2 15751 4 7 = fast50Blocks4 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell4Block8 : fourCells 2 15751 4 8 = fast50Blocks4 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell4Block9 : fourCells 2 15751 4 9 = fast50Blocks4 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell4Block10 : fourCells 2 15751 4 10 = fast50Blocks4 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell4Block11 : fourCells 2 15751 4 11 = fast50Blocks4 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell4 : weightedShellBall 2 15751 4 = fast50Shells 4 := by
  apply shell_from_blocks 2 15751 4 fast50Blocks4 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast50Shell4Block0
  · exact fast50Shell4Block1
  · exact fast50Shell4Block2
  · exact fast50Shell4Block3
  · exact fast50Shell4Block4
  · exact fast50Shell4Block5
  · exact fast50Shell4Block6
  · exact fast50Shell4Block7
  · exact fast50Shell4Block8
  · exact fast50Shell4Block9
  · exact fast50Shell4Block10
  · exact fast50Shell4Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast50Blocks5 : Fin 12 → Ball := ![⟨7702054333000309252364250792731480057787853110026998560255,11888795264930206401266123565575638565683502119267482404553,79⟩,⟨40698972073637432306247476740824887713435957892665939236,42493836196096199012481295138916986308301465974186496784,128⟩,⟨50732621654383541104732122479206906208508209320155804,-103761256800317778914994079283298591030620087876415998,1970⟩,⟨60802873473245868874346464302573850412403330030,-152402792591768061423692327178496741570864456754,9440⟩,⟨-119147894059764577925978535340101592142777,-12916587398782164785909127349175731092564,727934⟩,⟨-24842884601501009044104574934,-3028584707679867798964800960,3497773⟩,⟨285278479271394,2727442694343692,2137733150⟩,⟨0,0,1345471366⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell5Block0 : fourCells 2 15751 5 0 = fast50Blocks5 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell5Block1 : fourCells 2 15751 5 1 = fast50Blocks5 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell5Block2 : fourCells 2 15751 5 2 = fast50Blocks5 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell5Block3 : fourCells 2 15751 5 3 = fast50Blocks5 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell5Block4 : fourCells 2 15751 5 4 = fast50Blocks5 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell5Block5 : fourCells 2 15751 5 5 = fast50Blocks5 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell5Block6 : fourCells 2 15751 5 6 = fast50Blocks5 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell5Block7 : fourCells 2 15751 5 7 = fast50Blocks5 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell5Block8 : fourCells 2 15751 5 8 = fast50Blocks5 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell5Block9 : fourCells 2 15751 5 9 = fast50Blocks5 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell5Block10 : fourCells 2 15751 5 10 = fast50Blocks5 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell5Block11 : fourCells 2 15751 5 11 = fast50Blocks5 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell5 : weightedShellBall 2 15751 5 = fast50Shells 5 := by
  apply shell_from_blocks 2 15751 5 fast50Blocks5 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast50Shell5Block0
  · exact fast50Shell5Block1
  · exact fast50Shell5Block2
  · exact fast50Shell5Block3
  · exact fast50Shell5Block4
  · exact fast50Shell5Block5
  · exact fast50Shell5Block6
  · exact fast50Shell5Block7
  · exact fast50Shell5Block8
  · exact fast50Shell5Block9
  · exact fast50Shell5Block10
  · exact fast50Shell5Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell6 : weightedShellBall 2 15751 6 = fast50Shells 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell7 : weightedShellBall 2 15751 7 = fast50Shells 7 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast50Blocks8 : Fin 12 → Ball := ![⟨656334822703418616286669541477707215547153183009180122,510106993820315700825146154529463553725204147734336285,84⟩,⟨23898707724746361988887428743351647673972203556810,14567518241958565822814654785184043410087956498533,150⟩,⟨119559039078627201349253683828162893845976235,-461114771339365227864344906140797152276288521,4400⟩,⟨12905687841817222863669578708014675,-51844978441981480622497918902093354,21042⟩,⟨-3134540575960761142790279,-21518204750151193277193,5578691⟩,⟨0,0,25734295⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell8Block0 : fourCells 2 15751 8 0 = fast50Blocks8 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell8Block1 : fourCells 2 15751 8 1 = fast50Blocks8 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell8Block2 : fourCells 2 15751 8 2 = fast50Blocks8 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell8Block3 : fourCells 2 15751 8 3 = fast50Blocks8 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell8Block4 : fourCells 2 15751 8 4 = fast50Blocks8 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell8Block5 : fourCells 2 15751 8 5 = fast50Blocks8 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell8Block6 : fourCells 2 15751 8 6 = fast50Blocks8 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell8Block7 : fourCells 2 15751 8 7 = fast50Blocks8 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell8Block8 : fourCells 2 15751 8 8 = fast50Blocks8 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell8Block9 : fourCells 2 15751 8 9 = fast50Blocks8 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell8Block10 : fourCells 2 15751 8 10 = fast50Blocks8 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell8Block11 : fourCells 2 15751 8 11 = fast50Blocks8 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell8 : weightedShellBall 2 15751 8 = fast50Shells 8 := by
  apply shell_from_blocks 2 15751 8 fast50Blocks8 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast50Shell8Block0
  · exact fast50Shell8Block1
  · exact fast50Shell8Block2
  · exact fast50Shell8Block3
  · exact fast50Shell8Block4
  · exact fast50Shell8Block5
  · exact fast50Shell8Block6
  · exact fast50Shell8Block7
  · exact fast50Shell8Block8
  · exact fast50Shell8Block9
  · exact fast50Shell8Block10
  · exact fast50Shell8Block11

private def fast50Blocks9 : Fin 12 → Ball := ![⟨26976223573099710697155802548860198957668989949050662,18073792243136617170952154183891252601051365133986007,86⟩,⟨196928666237680451648544715833094791831114755257,106955069028110247386802136990709118703336007467,166⟩,⟨169190336286997463893154850541667861669244,-771192719877839811325267956864348225735424,5936⟩,⟨829789442064958678226485594763,-3728019815619791456696735932306,28326⟩,⟨-9682204549693894143,112840629577122610,11379372⟩,⟨0,0,29958475⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell9Block0 : fourCells 2 15751 9 0 = fast50Blocks9 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell9Block1 : fourCells 2 15751 9 1 = fast50Blocks9 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell9Block2 : fourCells 2 15751 9 2 = fast50Blocks9 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell9Block3 : fourCells 2 15751 9 3 = fast50Blocks9 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell9Block4 : fourCells 2 15751 9 4 = fast50Blocks9 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell9Block5 : fourCells 2 15751 9 5 = fast50Blocks9 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell9Block6 : fourCells 2 15751 9 6 = fast50Blocks9 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell9Block7 : fourCells 2 15751 9 7 = fast50Blocks9 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell9Block8 : fourCells 2 15751 9 8 = fast50Blocks9 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell9Block9 : fourCells 2 15751 9 9 = fast50Blocks9 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell9Block10 : fourCells 2 15751 9 10 = fast50Blocks9 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell9Block11 : fourCells 2 15751 9 11 = fast50Blocks9 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell9 : weightedShellBall 2 15751 9 = fast50Shells 9 := by
  apply shell_from_blocks 2 15751 9 fast50Blocks9 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast50Shell9Block0
  · exact fast50Shell9Block1
  · exact fast50Shell9Block2
  · exact fast50Shell9Block3
  · exact fast50Shell9Block4
  · exact fast50Shell9Block5
  · exact fast50Shell9Block6
  · exact fast50Shell9Block7
  · exact fast50Shell9Block8
  · exact fast50Shell9Block9
  · exact fast50Shell9Block10
  · exact fast50Shell9Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast50Blocks10 : Fin 12 → Ball := ![⟨1099369931525059159380355671412419077176861264945295,647941207543208639304406254159623280382304476528113,91⟩,⟨1626513004687238957788377166255674391209358475,800642108535927371250636204363784151677118113,171⟩,⟨244608238000273218020083890403938456359,-1301333891408048235216610756995827356474,8104⟩,⟨54696597029295127542572389,-271046035299945379646923916,38539⟩,⟨-30288098032879,799900560474,23472881⟩,⟨0,0,15144097⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell10Block0 : fourCells 2 15751 10 0 = fast50Blocks10 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell10Block1 : fourCells 2 15751 10 1 = fast50Blocks10 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell10Block2 : fourCells 2 15751 10 2 = fast50Blocks10 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell10Block3 : fourCells 2 15751 10 3 = fast50Blocks10 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell10Block4 : fourCells 2 15751 10 4 = fast50Blocks10 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell10Block5 : fourCells 2 15751 10 5 = fast50Blocks10 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell10Block6 : fourCells 2 15751 10 6 = fast50Blocks10 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell10Block7 : fourCells 2 15751 10 7 = fast50Blocks10 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell10Block8 : fourCells 2 15751 10 8 = fast50Blocks10 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell10Block9 : fourCells 2 15751 10 9 = fast50Blocks10 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell10Block10 : fourCells 2 15751 10 10 = fast50Blocks10 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell10Block11 : fourCells 2 15751 10 11 = fast50Blocks10 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell10 : weightedShellBall 2 15751 10 = fast50Shells 10 := by
  apply shell_from_blocks 2 15751 10 fast50Blocks10 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast50Shell10Block0
  · exact fast50Shell10Block1
  · exact fast50Shell10Block2
  · exact fast50Shell10Block3
  · exact fast50Shell10Block4
  · exact fast50Shell10Block5
  · exact fast50Shell10Block6
  · exact fast50Shell10Block7
  · exact fast50Shell10Block8
  · exact fast50Shell10Block9
  · exact fast50Shell10Block10
  · exact fast50Shell10Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell11 : weightedShellBall 2 15751 11 = fast50Shells 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell12 : weightedShellBall 2 15751 12 = fast50Shells 12 := by decide +kernel

private def fast50Blocks13 : Fin 12 → Ball := ![⟨73563137116620648881956107368594936333259938340,31940036774765758204493279098875118659527361248,102⟩,⟨937930700736127839584471431981253391332,367966438330486812823517043909091318932,221⟩,⟨810587023938801843698956837461,-6536215861666169312904972846046,21709⟩,⟨17463667965803,-109535392426295,101823⟩,⟨0,0,62218146⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell13Block0 : fourCells 2 15751 13 0 = fast50Blocks13 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell13Block1 : fourCells 2 15751 13 1 = fast50Blocks13 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell13Block2 : fourCells 2 15751 13 2 = fast50Blocks13 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell13Block3 : fourCells 2 15751 13 3 = fast50Blocks13 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell13Block4 : fourCells 2 15751 13 4 = fast50Blocks13 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell13Block5 : fourCells 2 15751 13 5 = fast50Blocks13 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell13Block6 : fourCells 2 15751 13 6 = fast50Blocks13 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell13Block7 : fourCells 2 15751 13 7 = fast50Blocks13 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell13Block8 : fourCells 2 15751 13 8 = fast50Blocks13 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell13Block9 : fourCells 2 15751 13 9 = fast50Blocks13 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell13Block10 : fourCells 2 15751 13 10 = fast50Blocks13 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell13Block11 : fourCells 2 15751 13 11 = fast50Blocks13 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell13 : weightedShellBall 2 15751 13 = fast50Shells 13 := by
  apply shell_from_blocks 2 15751 13 fast50Blocks13 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast50Shell13Block0
  · exact fast50Shell13Block1
  · exact fast50Shell13Block2
  · exact fast50Shell13Block3
  · exact fast50Shell13Block4
  · exact fast50Shell13Block5
  · exact fast50Shell13Block6
  · exact fast50Shell13Block7
  · exact fast50Shell13Block8
  · exact fast50Shell13Block9
  · exact fast50Shell13Block10
  · exact fast50Shell13Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell14 : weightedShellBall 2 15751 14 = fast50Shells 14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell15 : weightedShellBall 2 15751 15 = fast50Shells 15 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast50Blocks16 : Fin 12 → Ball := ![⟨4976546958338748999261702172189056620348468,1712986194086787350634206839610490669488482,123⟩,⟨559994127233615082076012633719503,186684833119836036378555742372631,304⟩,⟨2929136589811438735070,-34508833215679354425902,61292⟩,⟨0,0,282810⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell16Block0 : fourCells 2 15751 16 0 = fast50Blocks16 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell16Block1 : fourCells 2 15751 16 1 = fast50Blocks16 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell16Block2 : fourCells 2 15751 16 2 = fast50Blocks16 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell16Block3 : fourCells 2 15751 16 3 = fast50Blocks16 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell16Block4 : fourCells 2 15751 16 4 = fast50Blocks16 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell16Block5 : fourCells 2 15751 16 5 = fast50Blocks16 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell16Block6 : fourCells 2 15751 16 6 = fast50Blocks16 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell16Block7 : fourCells 2 15751 16 7 = fast50Blocks16 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell16Block8 : fourCells 2 15751 16 8 = fast50Blocks16 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell16Block9 : fourCells 2 15751 16 9 = fast50Blocks16 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell16Block10 : fourCells 2 15751 16 10 = fast50Blocks16 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell16Block11 : fourCells 2 15751 16 11 = fast50Blocks16 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell16 : weightedShellBall 2 15751 16 = fast50Shells 16 := by
  apply shell_from_blocks 2 15751 16 fast50Blocks16 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast50Shell16Block0
  · exact fast50Shell16Block1
  · exact fast50Shell16Block2
  · exact fast50Shell16Block3
  · exact fast50Shell16Block4
  · exact fast50Shell16Block5
  · exact fast50Shell16Block6
  · exact fast50Shell16Block7
  · exact fast50Shell16Block8
  · exact fast50Shell16Block9
  · exact fast50Shell16Block10
  · exact fast50Shell16Block11

private def fast50Blocks17 : Fin 12 → Ball := ![⟨203625092935777515443499439951896118158438,65571712800314346751574221692415269977578,132⟩,⟨4746775040773808997417128815903,1512975625350760083282562665977,343⟩,⟨4544443982687610243,-60589956651517461896,87343⟩,⟨0,0,400706⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell17Block0 : fourCells 2 15751 17 0 = fast50Blocks17 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell17Block1 : fourCells 2 15751 17 1 = fast50Blocks17 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell17Block2 : fourCells 2 15751 17 2 = fast50Blocks17 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell17Block3 : fourCells 2 15751 17 3 = fast50Blocks17 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell17Block4 : fourCells 2 15751 17 4 = fast50Blocks17 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell17Block5 : fourCells 2 15751 17 5 = fast50Blocks17 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell17Block6 : fourCells 2 15751 17 6 = fast50Blocks17 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell17Block7 : fourCells 2 15751 17 7 = fast50Blocks17 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell17Block8 : fourCells 2 15751 17 8 = fast50Blocks17 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell17Block9 : fourCells 2 15751 17 9 = fast50Blocks17 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell17Block10 : fourCells 2 15751 17 10 = fast50Blocks17 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell17Block11 : fourCells 2 15751 17 11 = fast50Blocks17 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell17 : weightedShellBall 2 15751 17 = fast50Shells 17 := by
  apply shell_from_blocks 2 15751 17 fast50Blocks17 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast50Shell17Block0
  · exact fast50Shell17Block1
  · exact fast50Shell17Block2
  · exact fast50Shell17Block3
  · exact fast50Shell17Block4
  · exact fast50Shell17Block5
  · exact fast50Shell17Block6
  · exact fast50Shell17Block7
  · exact fast50Shell17Block8
  · exact fast50Shell17Block9
  · exact fast50Shell17Block10
  · exact fast50Shell17Block11

private def fast50Blocks18 : Fin 12 → Ball := ![⟨8349464146868696107229372103540381490367,2525992004021144273640601514774415947754,145⟩,⟨40351886675899087250439577525,12342046182771348278398378630,387⟩,⟨7072643197859939,-106747477041125123,124874⟩,⟨0,0,329386⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell18Block0 : fourCells 2 15751 18 0 = fast50Blocks18 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell18Block1 : fourCells 2 15751 18 1 = fast50Blocks18 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell18Block2 : fourCells 2 15751 18 2 = fast50Blocks18 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell18Block3 : fourCells 2 15751 18 3 = fast50Blocks18 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell18Block4 : fourCells 2 15751 18 4 = fast50Blocks18 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell18Block5 : fourCells 2 15751 18 5 = fast50Blocks18 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell18Block6 : fourCells 2 15751 18 6 = fast50Blocks18 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell18Block7 : fourCells 2 15751 18 7 = fast50Blocks18 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell18Block8 : fourCells 2 15751 18 8 = fast50Blocks18 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell18Block9 : fourCells 2 15751 18 9 = fast50Blocks18 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell18Block10 : fourCells 2 15751 18 10 = fast50Blocks18 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell18Block11 : fourCells 2 15751 18 11 = fast50Blocks18 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell18 : weightedShellBall 2 15751 18 = fast50Shells 18 := by
  apply shell_from_blocks 2 15751 18 fast50Blocks18 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast50Shell18Block0
  · exact fast50Shell18Block1
  · exact fast50Shell18Block2
  · exact fast50Shell18Block3
  · exact fast50Shell18Block4
  · exact fast50Shell18Block5
  · exact fast50Shell18Block6
  · exact fast50Shell18Block7
  · exact fast50Shell18Block8
  · exact fast50Shell18Block9
  · exact fast50Shell18Block10
  · exact fast50Shell18Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell19 : weightedShellBall 2 15751 19 = fast50Shells 19 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast50Blocks20 : Fin 12 → Ball := ![⟨14124255375972342545603583229540491832,3812042210502121260819073517951896641,174⟩,⟨2938625958453781704639405,835277957124208188200240,503⟩,⟨17202045205,-334313776831,257427⟩,⟨0,0,169634⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell20Block0 : fourCells 2 15751 20 0 = fast50Blocks20 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell20Block1 : fourCells 2 15751 20 1 = fast50Blocks20 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell20Block2 : fourCells 2 15751 20 2 = fast50Blocks20 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell20Block3 : fourCells 2 15751 20 3 = fast50Blocks20 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell20Block4 : fourCells 2 15751 20 4 = fast50Blocks20 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell20Block5 : fourCells 2 15751 20 5 = fast50Blocks20 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell20Block6 : fourCells 2 15751 20 6 = fast50Blocks20 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell20Block7 : fourCells 2 15751 20 7 = fast50Blocks20 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell20Block8 : fourCells 2 15751 20 8 = fast50Blocks20 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell20Block9 : fourCells 2 15751 20 9 = fast50Blocks20 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell20Block10 : fourCells 2 15751 20 10 = fast50Blocks20 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell20Block11 : fourCells 2 15751 20 11 = fast50Blocks20 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell20 : weightedShellBall 2 15751 20 = fast50Shells 20 := by
  apply shell_from_blocks 2 15751 20 fast50Blocks20 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast50Shell20Block0
  · exact fast50Shell20Block1
  · exact fast50Shell20Block2
  · exact fast50Shell20Block3
  · exact fast50Shell20Block4
  · exact fast50Shell20Block5
  · exact fast50Shell20Block6
  · exact fast50Shell20Block7
  · exact fast50Shell20Block8
  · exact fast50Shell20Block9
  · exact fast50Shell20Block10
  · exact fast50Shell20Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell21 : weightedShellBall 2 15751 21 = fast50Shells 21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell22 : weightedShellBall 2 15751 22 = fast50Shells 22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell23 : weightedShellBall 2 15751 23 = fast50Shells 23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell24 : weightedShellBall 2 15751 24 = fast50Shells 24 := by decide +kernel

private def fast50Blocks25 : Fin 12 → Ball := ![⟨1714969046055261866127710871508,364620358676892016426407365706,311⟩,⟨137918532042773,33949924266991,1047⟩,⟨0,0,920730⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell25Block0 : fourCells 2 15751 25 0 = fast50Blocks25 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell25Block1 : fourCells 2 15751 25 1 = fast50Blocks25 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell25Block2 : fourCells 2 15751 25 2 = fast50Blocks25 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell25Block3 : fourCells 2 15751 25 3 = fast50Blocks25 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell25Block4 : fourCells 2 15751 25 4 = fast50Blocks25 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell25Block5 : fourCells 2 15751 25 5 = fast50Blocks25 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell25Block6 : fourCells 2 15751 25 6 = fast50Blocks25 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell25Block7 : fourCells 2 15751 25 7 = fast50Blocks25 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell25Block8 : fourCells 2 15751 25 8 = fast50Blocks25 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell25Block9 : fourCells 2 15751 25 9 = fast50Blocks25 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell25Block10 : fourCells 2 15751 25 10 = fast50Blocks25 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell25Block11 : fourCells 2 15751 25 11 = fast50Blocks25 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell25 : weightedShellBall 2 15751 25 = fast50Shells 25 := by
  apply shell_from_blocks 2 15751 25 fast50Blocks25 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast50Shell25Block0
  · exact fast50Shell25Block1
  · exact fast50Shell25Block2
  · exact fast50Shell25Block3
  · exact fast50Shell25Block4
  · exact fast50Shell25Block5
  · exact fast50Shell25Block6
  · exact fast50Shell25Block7
  · exact fast50Shell25Block8
  · exact fast50Shell25Block9
  · exact fast50Shell25Block10
  · exact fast50Shell25Block11

private def fast50Blocks26 : Fin 12 → Ball := ![⟨71300971530250451271925057098,14542358424237630322317571069,357⟩,⟨1191545837244,286439107082,1223⟩,⟨0,0,683796⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell26Block0 : fourCells 2 15751 26 0 = fast50Blocks26 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell26Block1 : fourCells 2 15751 26 1 = fast50Blocks26 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell26Block2 : fourCells 2 15751 26 2 = fast50Blocks26 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell26Block3 : fourCells 2 15751 26 3 = fast50Blocks26 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell26Block4 : fourCells 2 15751 26 4 = fast50Blocks26 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell26Block5 : fourCells 2 15751 26 5 = fast50Blocks26 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell26Block6 : fourCells 2 15751 26 6 = fast50Blocks26 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell26Block7 : fourCells 2 15751 26 7 = fast50Blocks26 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell26Block8 : fourCells 2 15751 26 8 = fast50Blocks26 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell26Block9 : fourCells 2 15751 26 9 = fast50Blocks26 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell26Block10 : fourCells 2 15751 26 10 = fast50Blocks26 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell26Block11 : fourCells 2 15751 26 11 = fast50Blocks26 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell26 : weightedShellBall 2 15751 26 = fast50Shells 26 := by
  apply shell_from_blocks 2 15751 26 fast50Blocks26 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast50Shell26Block0
  · exact fast50Shell26Block1
  · exact fast50Shell26Block2
  · exact fast50Shell26Block3
  · exact fast50Shell26Block4
  · exact fast50Shell26Block5
  · exact fast50Shell26Block6
  · exact fast50Shell26Block7
  · exact fast50Shell26Block8
  · exact fast50Shell26Block9
  · exact fast50Shell26Block10
  · exact fast50Shell26Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell27 : weightedShellBall 2 15751 27 = fast50Shells 27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell28 : weightedShellBall 2 15751 28 = fast50Shells 28 := by decide +kernel

private def fast50Blocks29 : Fin 12 → Ball := ![⟨5163083755445459118334512,938483934458651654377206,550⟩,⟨774618,174732,1983⟩,⟨0,0,834196⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell29Block0 : fourCells 2 15751 29 0 = fast50Blocks29 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell29Block1 : fourCells 2 15751 29 1 = fast50Blocks29 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell29Block2 : fourCells 2 15751 29 2 = fast50Blocks29 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell29Block3 : fourCells 2 15751 29 3 = fast50Blocks29 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell29Block4 : fourCells 2 15751 29 4 = fast50Blocks29 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell29Block5 : fourCells 2 15751 29 5 = fast50Blocks29 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell29Block6 : fourCells 2 15751 29 6 = fast50Blocks29 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell29Block7 : fourCells 2 15751 29 7 = fast50Blocks29 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell29Block8 : fourCells 2 15751 29 8 = fast50Blocks29 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell29Block9 : fourCells 2 15751 29 9 = fast50Blocks29 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell29Block10 : fourCells 2 15751 29 10 = fast50Blocks29 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell29Block11 : fourCells 2 15751 29 11 = fast50Blocks29 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell29 : weightedShellBall 2 15751 29 = fast50Shells 29 := by
  apply shell_from_blocks 2 15751 29 fast50Blocks29 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast50Shell29Block0
  · exact fast50Shell29Block1
  · exact fast50Shell29Block2
  · exact fast50Shell29Block3
  · exact fast50Shell29Block4
  · exact fast50Shell29Block5
  · exact fast50Shell29Block6
  · exact fast50Shell29Block7
  · exact fast50Shell29Block8
  · exact fast50Shell29Block9
  · exact fast50Shell29Block10
  · exact fast50Shell29Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell30 : weightedShellBall 2 15751 30 = fast50Shells 30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell31 : weightedShellBall 2 15751 31 = fast50Shells 31 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast50Blocks32 : Fin 12 → Ball := ![⟨377602949191867828584,61902798770773004054,882⟩,⟨0,0,3276⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell32Block0 : fourCells 2 15751 32 0 = fast50Blocks32 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell32Block1 : fourCells 2 15751 32 1 = fast50Blocks32 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell32Block2 : fourCells 2 15751 32 2 = fast50Blocks32 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell32Block3 : fourCells 2 15751 32 3 = fast50Blocks32 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell32Block4 : fourCells 2 15751 32 4 = fast50Blocks32 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell32Block5 : fourCells 2 15751 32 5 = fast50Blocks32 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell32Block6 : fourCells 2 15751 32 6 = fast50Blocks32 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell32Block7 : fourCells 2 15751 32 7 = fast50Blocks32 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell32Block8 : fourCells 2 15751 32 8 = fast50Blocks32 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell32Block9 : fourCells 2 15751 32 9 = fast50Blocks32 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell32Block10 : fourCells 2 15751 32 10 = fast50Blocks32 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell32Block11 : fourCells 2 15751 32 11 = fast50Blocks32 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell32 : weightedShellBall 2 15751 32 = fast50Shells 32 := by
  apply shell_from_blocks 2 15751 32 fast50Blocks32 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast50Shell32Block0
  · exact fast50Shell32Block1
  · exact fast50Shell32Block2
  · exact fast50Shell32Block3
  · exact fast50Shell32Block4
  · exact fast50Shell32Block5
  · exact fast50Shell32Block6
  · exact fast50Shell32Block7
  · exact fast50Shell32Block8
  · exact fast50Shell32Block9
  · exact fast50Shell32Block10
  · exact fast50Shell32Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell33 : weightedShellBall 2 15751 33 = fast50Shells 33 := by decide +kernel

private def fast50Blocks34 : Fin 12 → Ball := ![⟨663502121593521168,102095454245927152,1226⟩,⟨0,0,4610⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell34Block0 : fourCells 2 15751 34 0 = fast50Blocks34 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell34Block1 : fourCells 2 15751 34 1 = fast50Blocks34 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell34Block2 : fourCells 2 15751 34 2 = fast50Blocks34 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell34Block3 : fourCells 2 15751 34 3 = fast50Blocks34 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell34Block4 : fourCells 2 15751 34 4 = fast50Blocks34 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell34Block5 : fourCells 2 15751 34 5 = fast50Blocks34 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell34Block6 : fourCells 2 15751 34 6 = fast50Blocks34 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell34Block7 : fourCells 2 15751 34 7 = fast50Blocks34 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell34Block8 : fourCells 2 15751 34 8 = fast50Blocks34 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell34Block9 : fourCells 2 15751 34 9 = fast50Blocks34 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell34Block10 : fourCells 2 15751 34 10 = fast50Blocks34 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell34Block11 : fourCells 2 15751 34 11 = fast50Blocks34 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell34 : weightedShellBall 2 15751 34 = fast50Shells 34 := by
  apply shell_from_blocks 2 15751 34 fast50Blocks34 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast50Shell34Block0
  · exact fast50Shell34Block1
  · exact fast50Shell34Block2
  · exact fast50Shell34Block3
  · exact fast50Shell34Block4
  · exact fast50Shell34Block5
  · exact fast50Shell34Block6
  · exact fast50Shell34Block7
  · exact fast50Shell34Block8
  · exact fast50Shell34Block9
  · exact fast50Shell34Block10
  · exact fast50Shell34Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell35 : weightedShellBall 2 15751 35 = fast50Shells 35 := by decide +kernel

private def fast50Blocks36 : Fin 12 → Ball := ![⟨1169761006255298,169586398917769,1718⟩,⟨0,0,3834⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell36Block0 : fourCells 2 15751 36 0 = fast50Blocks36 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell36Block1 : fourCells 2 15751 36 1 = fast50Blocks36 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell36Block2 : fourCells 2 15751 36 2 = fast50Blocks36 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell36Block3 : fourCells 2 15751 36 3 = fast50Blocks36 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell36Block4 : fourCells 2 15751 36 4 = fast50Blocks36 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell36Block5 : fourCells 2 15751 36 5 = fast50Blocks36 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell36Block6 : fourCells 2 15751 36 6 = fast50Blocks36 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell36Block7 : fourCells 2 15751 36 7 = fast50Blocks36 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell36Block8 : fourCells 2 15751 36 8 = fast50Blocks36 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell36Block9 : fourCells 2 15751 36 9 = fast50Blocks36 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell36Block10 : fourCells 2 15751 36 10 = fast50Blocks36 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell36Block11 : fourCells 2 15751 36 11 = fast50Blocks36 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell36 : weightedShellBall 2 15751 36 = fast50Shells 36 := by
  apply shell_from_blocks 2 15751 36 fast50Blocks36 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast50Shell36Block0
  · exact fast50Shell36Block1
  · exact fast50Shell36Block2
  · exact fast50Shell36Block3
  · exact fast50Shell36Block4
  · exact fast50Shell36Block5
  · exact fast50Shell36Block6
  · exact fast50Shell36Block7
  · exact fast50Shell36Block8
  · exact fast50Shell36Block9
  · exact fast50Shell36Block10
  · exact fast50Shell36Block11

private def fast50Blocks37 : Fin 12 → Ball := ![⟨49172470366835,6928464153351,2041⟩,⟨0,0,2770⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell37Block0 : fourCells 2 15751 37 0 = fast50Blocks37 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell37Block1 : fourCells 2 15751 37 1 = fast50Blocks37 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell37Block2 : fourCells 2 15751 37 2 = fast50Blocks37 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell37Block3 : fourCells 2 15751 37 3 = fast50Blocks37 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell37Block4 : fourCells 2 15751 37 4 = fast50Blocks37 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell37Block5 : fourCells 2 15751 37 5 = fast50Blocks37 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell37Block6 : fourCells 2 15751 37 6 = fast50Blocks37 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell37Block7 : fourCells 2 15751 37 7 = fast50Blocks37 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell37Block8 : fourCells 2 15751 37 8 = fast50Blocks37 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell37Block9 : fourCells 2 15751 37 9 = fast50Blocks37 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell37Block10 : fourCells 2 15751 37 10 = fast50Blocks37 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell37Block11 : fourCells 2 15751 37 11 = fast50Blocks37 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell37 : weightedShellBall 2 15751 37 = fast50Shells 37 := by
  apply shell_from_blocks 2 15751 37 fast50Blocks37 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast50Shell37Block0
  · exact fast50Shell37Block1
  · exact fast50Shell37Block2
  · exact fast50Shell37Block3
  · exact fast50Shell37Block4
  · exact fast50Shell37Block5
  · exact fast50Shell37Block6
  · exact fast50Shell37Block7
  · exact fast50Shell37Block8
  · exact fast50Shell37Block9
  · exact fast50Shell37Block10
  · exact fast50Shell37Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell38 : weightedShellBall 2 15751 38 = fast50Shells 38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell39 : weightedShellBall 2 15751 39 = fast50Shells 39 := by decide +kernel

private def fast50Blocks40 : Fin 12 → Ball := ![⟨3667729505,476609008,3453⟩,⟨0,0,2036⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell40Block0 : fourCells 2 15751 40 0 = fast50Blocks40 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell40Block1 : fourCells 2 15751 40 1 = fast50Blocks40 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell40Block2 : fourCells 2 15751 40 2 = fast50Blocks40 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell40Block3 : fourCells 2 15751 40 3 = fast50Blocks40 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell40Block4 : fourCells 2 15751 40 4 = fast50Blocks40 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell40Block5 : fourCells 2 15751 40 5 = fast50Blocks40 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell40Block6 : fourCells 2 15751 40 6 = fast50Blocks40 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell40Block7 : fourCells 2 15751 40 7 = fast50Blocks40 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell40Block8 : fourCells 2 15751 40 8 = fast50Blocks40 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell40Block9 : fourCells 2 15751 40 9 = fast50Blocks40 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell40Block10 : fourCells 2 15751 40 10 = fast50Blocks40 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell40Block11 : fourCells 2 15751 40 11 = fast50Blocks40 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell40 : weightedShellBall 2 15751 40 = fast50Shells 40 := by
  apply shell_from_blocks 2 15751 40 fast50Blocks40 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast50Shell40Block0
  · exact fast50Shell40Block1
  · exact fast50Shell40Block2
  · exact fast50Shell40Block3
  · exact fast50Shell40Block4
  · exact fast50Shell40Block5
  · exact fast50Shell40Block6
  · exact fast50Shell40Block7
  · exact fast50Shell40Block8
  · exact fast50Shell40Block9
  · exact fast50Shell40Block10
  · exact fast50Shell40Block11

private def fast50Blocks41 : Fin 12 → Ball := ![⟨154588093,19580730,4127⟩,⟨0,0,3946⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell41Block0 : fourCells 2 15751 41 0 = fast50Blocks41 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell41Block1 : fourCells 2 15751 41 1 = fast50Blocks41 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell41Block2 : fourCells 2 15751 41 2 = fast50Blocks41 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell41Block3 : fourCells 2 15751 41 3 = fast50Blocks41 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell41Block4 : fourCells 2 15751 41 4 = fast50Blocks41 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell41Block5 : fourCells 2 15751 41 5 = fast50Blocks41 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell41Block6 : fourCells 2 15751 41 6 = fast50Blocks41 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell41Block7 : fourCells 2 15751 41 7 = fast50Blocks41 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell41Block8 : fourCells 2 15751 41 8 = fast50Blocks41 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell41Block9 : fourCells 2 15751 41 9 = fast50Blocks41 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell41Block10 : fourCells 2 15751 41 10 = fast50Blocks41 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell41Block11 : fourCells 2 15751 41 11 = fast50Blocks41 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell41 : weightedShellBall 2 15751 41 = fast50Shells 41 := by
  apply shell_from_blocks 2 15751 41 fast50Blocks41 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast50Shell41Block0
  · exact fast50Shell41Block1
  · exact fast50Shell41Block2
  · exact fast50Shell41Block3
  · exact fast50Shell41Block4
  · exact fast50Shell41Block5
  · exact fast50Shell41Block6
  · exact fast50Shell41Block7
  · exact fast50Shell41Block8
  · exact fast50Shell41Block9
  · exact fast50Shell41Block10
  · exact fast50Shell41Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell42 : weightedShellBall 2 15751 42 = fast50Shells 42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell43 : weightedShellBall 2 15751 43 = fast50Shells 43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell44 : weightedShellBall 2 15751 44 = fast50Shells 44 := by decide +kernel

private def fast50Blocks45 : Fin 12 → Ball := ![⟨436,52,8501⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell45Block0 : fourCells 2 15751 45 0 = fast50Blocks45 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell45Block1 : fourCells 2 15751 45 1 = fast50Blocks45 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell45Block2 : fourCells 2 15751 45 2 = fast50Blocks45 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell45Block3 : fourCells 2 15751 45 3 = fast50Blocks45 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell45Block4 : fourCells 2 15751 45 4 = fast50Blocks45 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell45Block5 : fourCells 2 15751 45 5 = fast50Blocks45 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell45Block6 : fourCells 2 15751 45 6 = fast50Blocks45 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell45Block7 : fourCells 2 15751 45 7 = fast50Blocks45 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell45Block8 : fourCells 2 15751 45 8 = fast50Blocks45 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell45Block9 : fourCells 2 15751 45 9 = fast50Blocks45 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell45Block10 : fourCells 2 15751 45 10 = fast50Blocks45 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell45Block11 : fourCells 2 15751 45 11 = fast50Blocks45 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell45 : weightedShellBall 2 15751 45 = fast50Shells 45 := by
  apply shell_from_blocks 2 15751 45 fast50Blocks45 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast50Shell45Block0
  · exact fast50Shell45Block1
  · exact fast50Shell45Block2
  · exact fast50Shell45Block3
  · exact fast50Shell45Block4
  · exact fast50Shell45Block5
  · exact fast50Shell45Block6
  · exact fast50Shell45Block7
  · exact fast50Shell45Block8
  · exact fast50Shell45Block9
  · exact fast50Shell45Block10
  · exact fast50Shell45Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell46 : weightedShellBall 2 15751 46 = fast50Shells 46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell47 : weightedShellBall 2 15751 47 = fast50Shells 47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell48 : weightedShellBall 2 15751 48 = fast50Shells 48 := by decide +kernel

private def fast50Blocks49 : Fin 12 → Ball := ![⟨0,0,11971⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell49Block0 : fourCells 2 15751 49 0 = fast50Blocks49 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell49Block1 : fourCells 2 15751 49 1 = fast50Blocks49 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell49Block2 : fourCells 2 15751 49 2 = fast50Blocks49 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell49Block3 : fourCells 2 15751 49 3 = fast50Blocks49 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell49Block4 : fourCells 2 15751 49 4 = fast50Blocks49 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell49Block5 : fourCells 2 15751 49 5 = fast50Blocks49 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell49Block6 : fourCells 2 15751 49 6 = fast50Blocks49 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell49Block7 : fourCells 2 15751 49 7 = fast50Blocks49 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell49Block8 : fourCells 2 15751 49 8 = fast50Blocks49 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell49Block9 : fourCells 2 15751 49 9 = fast50Blocks49 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell49Block10 : fourCells 2 15751 49 10 = fast50Blocks49 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell49Block11 : fourCells 2 15751 49 11 = fast50Blocks49 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell49 : weightedShellBall 2 15751 49 = fast50Shells 49 := by
  apply shell_from_blocks 2 15751 49 fast50Blocks49 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast50Shell49Block0
  · exact fast50Shell49Block1
  · exact fast50Shell49Block2
  · exact fast50Shell49Block3
  · exact fast50Shell49Block4
  · exact fast50Shell49Block5
  · exact fast50Shell49Block6
  · exact fast50Shell49Block7
  · exact fast50Shell49Block8
  · exact fast50Shell49Block9
  · exact fast50Shell49Block10
  · exact fast50Shell49Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast50Blocks50 : Fin 12 → Ball := ![⟨0,0,12794⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell50Block0 : fourCells 2 15751 50 0 = fast50Blocks50 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell50Block1 : fourCells 2 15751 50 1 = fast50Blocks50 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell50Block2 : fourCells 2 15751 50 2 = fast50Blocks50 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell50Block3 : fourCells 2 15751 50 3 = fast50Blocks50 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell50Block4 : fourCells 2 15751 50 4 = fast50Blocks50 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell50Block5 : fourCells 2 15751 50 5 = fast50Blocks50 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell50Block6 : fourCells 2 15751 50 6 = fast50Blocks50 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell50Block7 : fourCells 2 15751 50 7 = fast50Blocks50 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell50Block8 : fourCells 2 15751 50 8 = fast50Blocks50 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell50Block9 : fourCells 2 15751 50 9 = fast50Blocks50 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell50Block10 : fourCells 2 15751 50 10 = fast50Blocks50 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell50Block11 : fourCells 2 15751 50 11 = fast50Blocks50 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell50 : weightedShellBall 2 15751 50 = fast50Shells 50 := by
  apply shell_from_blocks 2 15751 50 fast50Blocks50 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast50Shell50Block0
  · exact fast50Shell50Block1
  · exact fast50Shell50Block2
  · exact fast50Shell50Block3
  · exact fast50Shell50Block4
  · exact fast50Shell50Block5
  · exact fast50Shell50Block6
  · exact fast50Shell50Block7
  · exact fast50Shell50Block8
  · exact fast50Shell50Block9
  · exact fast50Shell50Block10
  · exact fast50Shell50Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell51 : weightedShellBall 2 15751 51 = fast50Shells 51 := by decide +kernel

private def fast50Blocks52 : Fin 12 → Ball := ![⟨0,0,10301⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell52Block0 : fourCells 2 15751 52 0 = fast50Blocks52 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell52Block1 : fourCells 2 15751 52 1 = fast50Blocks52 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell52Block2 : fourCells 2 15751 52 2 = fast50Blocks52 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell52Block3 : fourCells 2 15751 52 3 = fast50Blocks52 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell52Block4 : fourCells 2 15751 52 4 = fast50Blocks52 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell52Block5 : fourCells 2 15751 52 5 = fast50Blocks52 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell52Block6 : fourCells 2 15751 52 6 = fast50Blocks52 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell52Block7 : fourCells 2 15751 52 7 = fast50Blocks52 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell52Block8 : fourCells 2 15751 52 8 = fast50Blocks52 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell52Block9 : fourCells 2 15751 52 9 = fast50Blocks52 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell52Block10 : fourCells 2 15751 52 10 = fast50Blocks52 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell52Block11 : fourCells 2 15751 52 11 = fast50Blocks52 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell52 : weightedShellBall 2 15751 52 = fast50Shells 52 := by
  apply shell_from_blocks 2 15751 52 fast50Blocks52 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast50Shell52Block0
  · exact fast50Shell52Block1
  · exact fast50Shell52Block2
  · exact fast50Shell52Block3
  · exact fast50Shell52Block4
  · exact fast50Shell52Block5
  · exact fast50Shell52Block6
  · exact fast50Shell52Block7
  · exact fast50Shell52Block8
  · exact fast50Shell52Block9
  · exact fast50Shell52Block10
  · exact fast50Shell52Block11

private def fast50Blocks53 : Fin 12 → Ball := ![⟨0,0,12465⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell53Block0 : fourCells 2 15751 53 0 = fast50Blocks53 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell53Block1 : fourCells 2 15751 53 1 = fast50Blocks53 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell53Block2 : fourCells 2 15751 53 2 = fast50Blocks53 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell53Block3 : fourCells 2 15751 53 3 = fast50Blocks53 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell53Block4 : fourCells 2 15751 53 4 = fast50Blocks53 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell53Block5 : fourCells 2 15751 53 5 = fast50Blocks53 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell53Block6 : fourCells 2 15751 53 6 = fast50Blocks53 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell53Block7 : fourCells 2 15751 53 7 = fast50Blocks53 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell53Block8 : fourCells 2 15751 53 8 = fast50Blocks53 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell53Block9 : fourCells 2 15751 53 9 = fast50Blocks53 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell53Block10 : fourCells 2 15751 53 10 = fast50Blocks53 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell53Block11 : fourCells 2 15751 53 11 = fast50Blocks53 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell53 : weightedShellBall 2 15751 53 = fast50Shells 53 := by
  apply shell_from_blocks 2 15751 53 fast50Blocks53 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast50Shell53Block0
  · exact fast50Shell53Block1
  · exact fast50Shell53Block2
  · exact fast50Shell53Block3
  · exact fast50Shell53Block4
  · exact fast50Shell53Block5
  · exact fast50Shell53Block6
  · exact fast50Shell53Block7
  · exact fast50Shell53Block8
  · exact fast50Shell53Block9
  · exact fast50Shell53Block10
  · exact fast50Shell53Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell54 : weightedShellBall 2 15751 54 = fast50Shells 54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell55 : weightedShellBall 2 15751 55 = fast50Shells 55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell56 : weightedShellBall 2 15751 56 = fast50Shells 56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell57 : weightedShellBall 2 15751 57 = fast50Shells 57 := by decide +kernel

private def fast50Blocks58 : Fin 12 → Ball := ![⟨0,0,13300⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell58Block0 : fourCells 2 15751 58 0 = fast50Blocks58 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell58Block1 : fourCells 2 15751 58 1 = fast50Blocks58 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell58Block2 : fourCells 2 15751 58 2 = fast50Blocks58 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell58Block3 : fourCells 2 15751 58 3 = fast50Blocks58 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell58Block4 : fourCells 2 15751 58 4 = fast50Blocks58 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell58Block5 : fourCells 2 15751 58 5 = fast50Blocks58 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell58Block6 : fourCells 2 15751 58 6 = fast50Blocks58 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell58Block7 : fourCells 2 15751 58 7 = fast50Blocks58 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell58Block8 : fourCells 2 15751 58 8 = fast50Blocks58 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell58Block9 : fourCells 2 15751 58 9 = fast50Blocks58 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell58Block10 : fourCells 2 15751 58 10 = fast50Blocks58 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell58Block11 : fourCells 2 15751 58 11 = fast50Blocks58 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell58 : weightedShellBall 2 15751 58 = fast50Shells 58 := by
  apply shell_from_blocks 2 15751 58 fast50Blocks58 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast50Shell58Block0
  · exact fast50Shell58Block1
  · exact fast50Shell58Block2
  · exact fast50Shell58Block3
  · exact fast50Shell58Block4
  · exact fast50Shell58Block5
  · exact fast50Shell58Block6
  · exact fast50Shell58Block7
  · exact fast50Shell58Block8
  · exact fast50Shell58Block9
  · exact fast50Shell58Block10
  · exact fast50Shell58Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell59 : weightedShellBall 2 15751 59 = fast50Shells 59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shell60 : weightedShellBall 2 15751 60 = fast50Shells 60 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast50Shells_correct : ∀ n : Fin 61, weightedShellBall 2 15751 n.val = fast50Shells n := by
  intro n
  fin_cases n
  · exact fast50Shell0
  · exact fast50Shell1
  · exact fast50Shell2
  · exact fast50Shell3
  · exact fast50Shell4
  · exact fast50Shell5
  · exact fast50Shell6
  · exact fast50Shell7
  · exact fast50Shell8
  · exact fast50Shell9
  · exact fast50Shell10
  · exact fast50Shell11
  · exact fast50Shell12
  · exact fast50Shell13
  · exact fast50Shell14
  · exact fast50Shell15
  · exact fast50Shell16
  · exact fast50Shell17
  · exact fast50Shell18
  · exact fast50Shell19
  · exact fast50Shell20
  · exact fast50Shell21
  · exact fast50Shell22
  · exact fast50Shell23
  · exact fast50Shell24
  · exact fast50Shell25
  · exact fast50Shell26
  · exact fast50Shell27
  · exact fast50Shell28
  · exact fast50Shell29
  · exact fast50Shell30
  · exact fast50Shell31
  · exact fast50Shell32
  · exact fast50Shell33
  · exact fast50Shell34
  · exact fast50Shell35
  · exact fast50Shell36
  · exact fast50Shell37
  · exact fast50Shell38
  · exact fast50Shell39
  · exact fast50Shell40
  · exact fast50Shell41
  · exact fast50Shell42
  · exact fast50Shell43
  · exact fast50Shell44
  · exact fast50Shell45
  · exact fast50Shell46
  · exact fast50Shell47
  · exact fast50Shell48
  · exact fast50Shell49
  · exact fast50Shell50
  · exact fast50Shell51
  · exact fast50Shell52
  · exact fast50Shell53
  · exact fast50Shell54
  · exact fast50Shell55
  · exact fast50Shell56
  · exact fast50Shell57
  · exact fast50Shell58
  · exact fast50Shell59
  · exact fast50Shell60

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private def endpointCert50 : endpointGuard 2 5 false := by
  have h := endpointSum_eq_table 2 15751 fast50Shells fast50Shells_correct
  unfold endpointGuard
  rw [show endpointMilli 2 5 false = 15751 by decide, h]
  decide +kernel

end A263979EndpointRuntime
namespace A263979EndpointRuntime

def fast51Shells : Fin 61 → Ball := ![⟨0,0,0⟩,⟨-3913866621141569183080114965793984617528993901027172587970151052,17852709928671628959378790823691687341438008107162852225029032448,91769750039812⟩,⟨871906336531971172086155847406871824966043270475914725415340544,-52519318774048221422460508284480162381267267167523908162985142016,65554783106304⟩,⟨0,0,0⟩,⟨2314661587185336898081853945771237515929783904572341130928963584,5439056391055082994277249829754729253203146524123256547706912768,46548099039232⟩,⟨727938262127810813734993163736888040734133284916565327342378256,1121790480361348189409521302796051639798646534110711084971540792,327985282359952⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-688208581828291066050241303792808655327662897344850216091648,-534911156419640063934513942577430021072772786310987265343488,32857974112256⟩,⟨57343236003723782590318628561947627407852610303485859013268,38421867714287690887019355955239674460795841738929301113936,87939495847116⟩,⟨-6615291700185285559488441496525002882044709516403120383488,-3899142397033868995060486223536509700014161706673096132096,232676688674304⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨2033621837609007043539960925320518488118768723425901848,883025743383707129426597761339461814661677941522220784,1723199893306080⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨333965977428500518226107891282145945105604393566208,114962390987995207399812631541656498183016248508416,23118466777088⟩,⟨-38521372309179363063142568381866138642409314382688,-12405513632585648610914241375262084965548223538096,92408828847440⟩,⟨-1135923438523051225632329727802343918307078255360,-343676759839009827779227635165833304471750219264,61866466820352⟩,⟨0,0,0⟩,⟨5439519459261202350683380547860173897916284928,1468183594350887271391590550501699436712525824,164733754802176⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨2115515407712662305694480235892025825680,449809324863266675291245285231518855516,1137494318079636⟩,⟨-126151334227418453701688024269183448576,-25731130754867361476385700774906985984,1212712589713408⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-3581921588132667401369484988694280,-651120483354580790657296108267800,580521601519864⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-1621786978379919877250578644992,-265886518422058927209995829248,17858474016768⟩,⟨0,0,0⟩,⟨8033348278009579320814710272,1236198697411051442949242880,70683758552064⟩,⟨0,0,0⟩,⟨10185233985663948239929344,1476700699880086887628800,48350689247232⟩,⟨-403231505220449046761424,-56819445942939474579488,39451984265192⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-90401374748501082112,-11748098232251580416,135291924905984⟩,⟨-1412972602409013576,-178983995586033792,73798463050928⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨21786138942624,2598346846368,424779741172584⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,662776196332684⟩,⟨0,0,1010063286357504⟩,⟨0,0,0⟩,⟨0,0,1166428010610688⟩,⟨0,0,2167045104269880⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,590527688038400⟩,⟨0,0,0⟩,⟨0,0,0⟩]

end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell0 : weightedShellBall 2 15752 0 = fast51Shells 0 := by decide +kernel

private def fast51Blocks1 : Fin 12 → Ball := ![⟨2016514160564218136953143148952105550677254107805621976595542117,-8770536382640623919816522591165772745768117608347997989077252245,3341⟩,⟨-21531923709735646484295452425401024615457475503340879459551366939,14356937481249315176995212153964666076336450416211647225922320115,5980⟩,⟨7553347625200774858240845697937304468280413937737782590871196283,766912542713273462687617725180175792391784878274763942732122324,10611⟩,⟨12544985239405307502643189070907792038073281531018214291054969922,619307909041520902304442278744165148942321353898601698724275616,7523⟩,⟨-1517704850708256411180896689452587183382275740851793869914610758,-2463876972910278471711385466102764919048336634984348631407971002,93266⟩,⟨-43428545137575690377597201237376355433415114946503780412344510,-46127496777628504962070960552500475174808863423788327104478343,469925⟩,⟨-256568415953581159412451731808012692033170963937305493465569,560381770917204210319332879981690798110538655923811028764663,12079882⟩,⟨-6458613731907322605971618454293910517803823588213073443,19721403249927175533382629729451736932831296558031980584,61189839⟩,⟨353105313435104567655749946771113150971836062840138,8140209909156020863703403726426823180743617095136,3215619674⟩,⟨39609981061174127829589783125906974273012,543571480100598085821819072418872709700,15538733928⟩,⟨-514228688706845571744966498016,-2266571451234967638395082308436,4140540616236⟩,⟨0,0,18783068679748⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell1Block0 : fourCells 2 15752 1 0 = fast51Blocks1 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell1Block1 : fourCells 2 15752 1 1 = fast51Blocks1 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell1Block2 : fourCells 2 15752 1 2 = fast51Blocks1 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell1Block3 : fourCells 2 15752 1 3 = fast51Blocks1 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell1Block4 : fourCells 2 15752 1 4 = fast51Blocks1 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell1Block5 : fourCells 2 15752 1 5 = fast51Blocks1 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell1Block6 : fourCells 2 15752 1 6 = fast51Blocks1 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell1Block7 : fourCells 2 15752 1 7 = fast51Blocks1 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell1Block8 : fourCells 2 15752 1 8 = fast51Blocks1 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell1Block9 : fourCells 2 15752 1 9 = fast51Blocks1 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell1Block10 : fourCells 2 15752 1 10 = fast51Blocks1 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell1Block11 : fourCells 2 15752 1 11 = fast51Blocks1 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell1 : weightedShellBall 2 15752 1 = fast51Shells 1 := by
  apply shell_from_blocks 2 15752 1 fast51Blocks1 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast51Shell1Block0
  · exact fast51Shell1Block1
  · exact fast51Shell1Block2
  · exact fast51Shell1Block3
  · exact fast51Shell1Block4
  · exact fast51Shell1Block5
  · exact fast51Shell1Block6
  · exact fast51Shell1Block7
  · exact fast51Shell1Block8
  · exact fast51Shell1Block9
  · exact fast51Shell1Block10
  · exact fast51Shell1Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast51Blocks2 : Fin 12 → Ball := ![⟨-14877628774831566675135823572756561267788120284595275243234313,82552633597045056347248159641359851903541169430161578575038067,144⟩,⟨-17500632603649406310383016624664719400063518376158392989077502,137664681016510739550291558951126014555949565425751351425040571,141⟩,⟨28433238036811025530013935823275135379579102860836558563762581,-14621290831508462966725534885165244253633548434691390624282398,1138⟩,⟨545094030486849500768690755118572404201891822291154246310349,-439131444036451618174851023195977706885213111623804388552328,5276⟩,⟨-5954604147068252248200968450932886314783858606566734660661,-3303288955502927712254180447391174927737278141510294595681,132856⟩,⟨-211747455944160513395849641956499097575765390287509707,-87933396228047230751055257523140256224019914069821041,675576⟩,⟨-390239816578591045259027821266510425339842835975,3882774606076864489970918664546564454489822875109,35513454⟩,⟨-39704559711717169399105774216281603504,435869138671317501000014798249222794466,172544324⟩,⟨25405601584502900926672695058,-3735244264013548783406836054,46000200046⟩,⟨0,0,209864298554⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell2Block0 : fourCells 2 15752 2 0 = fast51Blocks2 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell2Block1 : fourCells 2 15752 2 1 = fast51Blocks2 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell2Block2 : fourCells 2 15752 2 2 = fast51Blocks2 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell2Block3 : fourCells 2 15752 2 3 = fast51Blocks2 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell2Block4 : fourCells 2 15752 2 4 = fast51Blocks2 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell2Block5 : fourCells 2 15752 2 5 = fast51Blocks2 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell2Block6 : fourCells 2 15752 2 6 = fast51Blocks2 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell2Block7 : fourCells 2 15752 2 7 = fast51Blocks2 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell2Block8 : fourCells 2 15752 2 8 = fast51Blocks2 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell2Block9 : fourCells 2 15752 2 9 = fast51Blocks2 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell2Block10 : fourCells 2 15752 2 10 = fast51Blocks2 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell2Block11 : fourCells 2 15752 2 11 = fast51Blocks2 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell2 : weightedShellBall 2 15752 2 = fast51Shells 2 := by
  apply shell_from_blocks 2 15752 2 fast51Blocks2 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast51Shell2Block0
  · exact fast51Shell2Block1
  · exact fast51Shell2Block2
  · exact fast51Shell2Block3
  · exact fast51Shell2Block4
  · exact fast51Shell2Block5
  · exact fast51Shell2Block6
  · exact fast51Shell2Block7
  · exact fast51Shell2Block8
  · exact fast51Shell2Block9
  · exact fast51Shell2Block10
  · exact fast51Shell2Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell3 : weightedShellBall 2 15752 3 = fast51Shells 3 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast51Blocks4 : Fin 12 → Ball := ![⟨136860925619194867139716237018653717247714894922007309270288,325658049969646893449379163438465238107674071705175829732275,79⟩,⟨4373348150044592818495620200621139657676078837736141435112,6378391307158424977591976288197130805976312673965467738755,124⟩,⟨41456721641438592044530585528610329985028106572377845407,-62782338492779709946156137764242918913965211152372944846,1575⟩,⟨1148891576050547326653018749440193080623397735445866,-2257696841949751885426159975121584509871783806609976,7536⟩,⟨-42439317482665979717708980048956550404635642628,-7603854842490589938968013827080217789333117811,390150⟩,⟨-4767608278018675519382133702820319955,-808393433666753726172447432562491857,1904837⟩,⟨19520635480838701822320461,283040101204460524135341587,508013824⟩,⟨0,0,2330752373⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell4Block0 : fourCells 2 15752 4 0 = fast51Blocks4 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell4Block1 : fourCells 2 15752 4 1 = fast51Blocks4 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell4Block2 : fourCells 2 15752 4 2 = fast51Blocks4 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell4Block3 : fourCells 2 15752 4 3 = fast51Blocks4 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell4Block4 : fourCells 2 15752 4 4 = fast51Blocks4 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell4Block5 : fourCells 2 15752 4 5 = fast51Blocks4 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell4Block6 : fourCells 2 15752 4 6 = fast51Blocks4 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell4Block7 : fourCells 2 15752 4 7 = fast51Blocks4 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell4Block8 : fourCells 2 15752 4 8 = fast51Blocks4 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell4Block9 : fourCells 2 15752 4 9 = fast51Blocks4 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell4Block10 : fourCells 2 15752 4 10 = fast51Blocks4 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell4Block11 : fourCells 2 15752 4 11 = fast51Blocks4 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell4 : weightedShellBall 2 15752 4 = fast51Shells 4 := by
  apply shell_from_blocks 2 15752 4 fast51Blocks4 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast51Shell4Block0
  · exact fast51Shell4Block1
  · exact fast51Shell4Block2
  · exact fast51Shell4Block3
  · exact fast51Shell4Block4
  · exact fast51Shell4Block5
  · exact fast51Shell4Block6
  · exact fast51Shell4Block7
  · exact fast51Shell4Block8
  · exact fast51Shell4Block9
  · exact fast51Shell4Block10
  · exact fast51Shell4Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast51Blocks5 : Fin 12 → Ball := ![⟨7701317329671208497688173143171252311888803871956638001705,11888488237941209921733402296804930913939805790646346296929,79⟩,⟨40679235809327814173282171097484244775338828742208025482,42510579641924155621277242252236400031713569252267495069,128⟩,⟨50806701862861489825244446468963443665728012963208737,-103722972490025561689699530516415161605198165836410116,1970⟩,⟨60972996903056364012372891621754571455797532783,-152333507254423042830538273522405019548920808874,9437⟩,⟨-119129165011947103780922302647801587626110,-13083605267763705910453647934234410200109,727822⟩,⟨-24837338901648395536155187911,-3073355280488902894678822654,3497477⟩,⟨279583874317908,2728029456530538,2137612149⟩,⟨0,0,1346465436⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell5Block0 : fourCells 2 15752 5 0 = fast51Blocks5 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell5Block1 : fourCells 2 15752 5 1 = fast51Blocks5 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell5Block2 : fourCells 2 15752 5 2 = fast51Blocks5 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell5Block3 : fourCells 2 15752 5 3 = fast51Blocks5 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell5Block4 : fourCells 2 15752 5 4 = fast51Blocks5 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell5Block5 : fourCells 2 15752 5 5 = fast51Blocks5 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell5Block6 : fourCells 2 15752 5 6 = fast51Blocks5 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell5Block7 : fourCells 2 15752 5 7 = fast51Blocks5 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell5Block8 : fourCells 2 15752 5 8 = fast51Blocks5 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell5Block9 : fourCells 2 15752 5 9 = fast51Blocks5 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell5Block10 : fourCells 2 15752 5 10 = fast51Blocks5 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell5Block11 : fourCells 2 15752 5 11 = fast51Blocks5 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell5 : weightedShellBall 2 15752 5 = fast51Shells 5 := by
  apply shell_from_blocks 2 15752 5 fast51Blocks5 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast51Shell5Block0
  · exact fast51Shell5Block1
  · exact fast51Shell5Block2
  · exact fast51Shell5Block3
  · exact fast51Shell5Block4
  · exact fast51Shell5Block5
  · exact fast51Shell5Block6
  · exact fast51Shell5Block7
  · exact fast51Shell5Block8
  · exact fast51Shell5Block9
  · exact fast51Shell5Block10
  · exact fast51Shell5Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell6 : weightedShellBall 2 15752 6 = fast51Shells 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell7 : weightedShellBall 2 15752 7 = fast51Shells 7 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast51Blocks8 : Fin 12 → Ball := ![⟨656302956536859439301612052921892435849913354630830217,510116454255132056553226740748659032916261871625801545,84⟩,⟨23892163263873108366759698383969859233672395908523,14577642471277896548476010963290607140751673988396,150⟩,⟨119886935809175832045509825939228830273054242,-461026430163522144257456672670961161467136457,4399⟩,⟨12963297949813800471270669631191512,-51830443548749613955699723715287047,21041⟩,⟨-3134502365329341200193196,-25895340218618848007549,5577864⟩,⟨0,0,25732268⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell8Block0 : fourCells 2 15752 8 0 = fast51Blocks8 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell8Block1 : fourCells 2 15752 8 1 = fast51Blocks8 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell8Block2 : fourCells 2 15752 8 2 = fast51Blocks8 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell8Block3 : fourCells 2 15752 8 3 = fast51Blocks8 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell8Block4 : fourCells 2 15752 8 4 = fast51Blocks8 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell8Block5 : fourCells 2 15752 8 5 = fast51Blocks8 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell8Block6 : fourCells 2 15752 8 6 = fast51Blocks8 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell8Block7 : fourCells 2 15752 8 7 = fast51Blocks8 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell8Block8 : fourCells 2 15752 8 8 = fast51Blocks8 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell8Block9 : fourCells 2 15752 8 9 = fast51Blocks8 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell8Block10 : fourCells 2 15752 8 10 = fast51Blocks8 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell8Block11 : fourCells 2 15752 8 11 = fast51Blocks8 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell8 : weightedShellBall 2 15752 8 = fast51Shells 8 := by
  apply shell_from_blocks 2 15752 8 fast51Blocks8 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast51Shell8Block0
  · exact fast51Shell8Block1
  · exact fast51Shell8Block2
  · exact fast51Shell8Block3
  · exact fast51Shell8Block4
  · exact fast51Shell8Block5
  · exact fast51Shell8Block6
  · exact fast51Shell8Block7
  · exact fast51Shell8Block8
  · exact fast51Shell8Block9
  · exact fast51Shell8Block10
  · exact fast51Shell8Block11

private def fast51Blocks9 : Fin 12 → Ball := ![⟨26975156922729321403552758053226544800624980564586226,18074273615261623092549385081694507419484450121677100,86⟩,⟨196881062143908679249992094428073409731400495434,107038435965199896657712972593564732635857332166,166⟩,⟨169737620133417199001692188797171232716593,-771068280334030895211646442077544292074237,5934⟩,⟨833927414013133911838633051135,-3727087388040544328734710871842,28324⟩,⟨-9682340142551359351,99330663920484737,11377674⟩,⟨0,0,29956235⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell9Block0 : fourCells 2 15752 9 0 = fast51Blocks9 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell9Block1 : fourCells 2 15752 9 1 = fast51Blocks9 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell9Block2 : fourCells 2 15752 9 2 = fast51Blocks9 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell9Block3 : fourCells 2 15752 9 3 = fast51Blocks9 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell9Block4 : fourCells 2 15752 9 4 = fast51Blocks9 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell9Block5 : fourCells 2 15752 9 5 = fast51Blocks9 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell9Block6 : fourCells 2 15752 9 6 = fast51Blocks9 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell9Block7 : fourCells 2 15752 9 7 = fast51Blocks9 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell9Block8 : fourCells 2 15752 9 8 = fast51Blocks9 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell9Block9 : fourCells 2 15752 9 9 = fast51Blocks9 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell9Block10 : fourCells 2 15752 9 10 = fast51Blocks9 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell9Block11 : fourCells 2 15752 9 11 = fast51Blocks9 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell9 : weightedShellBall 2 15752 9 = fast51Shells 9 := by
  apply shell_from_blocks 2 15752 9 fast51Blocks9 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast51Shell9Block0
  · exact fast51Shell9Block1
  · exact fast51Shell9Block2
  · exact fast51Shell9Block3
  · exact fast51Shell9Block4
  · exact fast51Shell9Block5
  · exact fast51Shell9Block6
  · exact fast51Shell9Block7
  · exact fast51Shell9Block8
  · exact fast51Shell9Block9
  · exact fast51Shell9Block10
  · exact fast51Shell9Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast51Blocks10 : Fin 12 → Ball := ![⟨1099333998950774487212132477740621585978582041738544,647962484148370468918648882295543229589541194532798,91⟩,⟨1626159537785723441246148695714488062692833434,801329555835134087210278752057352505825303042,171⟩,⟨245530040335546213522991341058681230886,-1301154645987573878836036701577918444407,8101⟩,⟨54997167897960829017125601,-270984683660362884250933963,38536⟩,⟨-30289152555382,757664929741,23469409⟩,⟨0,0,15150131⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell10Block0 : fourCells 2 15752 10 0 = fast51Blocks10 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell10Block1 : fourCells 2 15752 10 1 = fast51Blocks10 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell10Block2 : fourCells 2 15752 10 2 = fast51Blocks10 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell10Block3 : fourCells 2 15752 10 3 = fast51Blocks10 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell10Block4 : fourCells 2 15752 10 4 = fast51Blocks10 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell10Block5 : fourCells 2 15752 10 5 = fast51Blocks10 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell10Block6 : fourCells 2 15752 10 6 = fast51Blocks10 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell10Block7 : fourCells 2 15752 10 7 = fast51Blocks10 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell10Block8 : fourCells 2 15752 10 8 = fast51Blocks10 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell10Block9 : fourCells 2 15752 10 9 = fast51Blocks10 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell10Block10 : fourCells 2 15752 10 10 = fast51Blocks10 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell10Block11 : fourCells 2 15752 10 11 = fast51Blocks10 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell10 : weightedShellBall 2 15752 10 = fast51Shells 10 := by
  apply shell_from_blocks 2 15752 10 fast51Blocks10 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast51Shell10Block0
  · exact fast51Shell10Block1
  · exact fast51Shell10Block2
  · exact fast51Shell10Block3
  · exact fast51Shell10Block4
  · exact fast51Shell10Block5
  · exact fast51Shell10Block6
  · exact fast51Shell10Block7
  · exact fast51Shell10Block8
  · exact fast51Shell10Block9
  · exact fast51Shell10Block10
  · exact fast51Shell10Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell11 : weightedShellBall 2 15752 11 = fast51Shells 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell12 : weightedShellBall 2 15752 12 = fast51Shells 12 := by decide +kernel

private def fast51Blocks13 : Fin 12 → Ball := ![⟨73561671036003191698808713416748629205452044906,31941459384826662979791404314598268855601699463,102⟩,⟨937771247725155666627653117074346653752,368360492098847332726888029661711255343,221⟩,⟨815196781564997132321245107973,-6535626103446899040963575189110,21702⟩,⟨17584886991860,-109515874532018,101815⟩,⟨0,0,62209020⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell13Block0 : fourCells 2 15752 13 0 = fast51Blocks13 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell13Block1 : fourCells 2 15752 13 1 = fast51Blocks13 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell13Block2 : fourCells 2 15752 13 2 = fast51Blocks13 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell13Block3 : fourCells 2 15752 13 3 = fast51Blocks13 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell13Block4 : fourCells 2 15752 13 4 = fast51Blocks13 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell13Block5 : fourCells 2 15752 13 5 = fast51Blocks13 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell13Block6 : fourCells 2 15752 13 6 = fast51Blocks13 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell13Block7 : fourCells 2 15752 13 7 = fast51Blocks13 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell13Block8 : fourCells 2 15752 13 8 = fast51Blocks13 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell13Block9 : fourCells 2 15752 13 9 = fast51Blocks13 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell13Block10 : fourCells 2 15752 13 10 = fast51Blocks13 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell13Block11 : fourCells 2 15752 13 11 = fast51Blocks13 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell13 : weightedShellBall 2 15752 13 = fast51Shells 13 := by
  apply shell_from_blocks 2 15752 13 fast51Blocks13 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast51Shell13Block0
  · exact fast51Shell13Block1
  · exact fast51Shell13Block2
  · exact fast51Shell13Block3
  · exact fast51Shell13Block4
  · exact fast51Shell13Block5
  · exact fast51Shell13Block6
  · exact fast51Shell13Block7
  · exact fast51Shell13Block8
  · exact fast51Shell13Block9
  · exact fast51Shell13Block10
  · exact fast51Shell13Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell14 : weightedShellBall 2 15752 14 = fast51Shells 14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell15 : weightedShellBall 2 15752 15 = fast51Shells 15 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast51Blocks16 : Fin 12 → Ball := ![⟨4976480862363059960517316311982356295028325,1713073119155336829147052732312221932988837,123⟩,⟨559914241905625788533010467393264,186918873499446209243945267758876,304⟩,⟨2953400891808675767983,-34506708433930201131444,61277⟩,⟨0,0,282788⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell16Block0 : fourCells 2 15752 16 0 = fast51Blocks16 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell16Block1 : fourCells 2 15752 16 1 = fast51Blocks16 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell16Block2 : fourCells 2 15752 16 2 = fast51Blocks16 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell16Block3 : fourCells 2 15752 16 3 = fast51Blocks16 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell16Block4 : fourCells 2 15752 16 4 = fast51Blocks16 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell16Block5 : fourCells 2 15752 16 5 = fast51Blocks16 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell16Block6 : fourCells 2 15752 16 6 = fast51Blocks16 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell16Block7 : fourCells 2 15752 16 7 = fast51Blocks16 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell16Block8 : fourCells 2 15752 16 8 = fast51Blocks16 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell16Block9 : fourCells 2 15752 16 9 = fast51Blocks16 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell16Block10 : fourCells 2 15752 16 10 = fast51Blocks16 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell16Block11 : fourCells 2 15752 16 11 = fast51Blocks16 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell16 : weightedShellBall 2 15752 16 = fast51Shells 16 := by
  apply shell_from_blocks 2 15752 16 fast51Blocks16 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast51Shell16Block0
  · exact fast51Shell16Block1
  · exact fast51Shell16Block2
  · exact fast51Shell16Block3
  · exact fast51Shell16Block4
  · exact fast51Shell16Block5
  · exact fast51Shell16Block6
  · exact fast51Shell16Block7
  · exact fast51Shell16Block8
  · exact fast51Shell16Block9
  · exact fast51Shell16Block10
  · exact fast51Shell16Block11

private def fast51Blocks17 : Fin 12 → Ball := ![⟨203622694564076095662229337863045261959068,65575133020820539929134586390159514462805,132⟩,⟨4746129743011380043237108249731,1514956507752213283206476783951,343⟩,⟨4587012735448544245,-60586661008939300058,87318⟩,⟨0,0,400677⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell17Block0 : fourCells 2 15752 17 0 = fast51Blocks17 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell17Block1 : fourCells 2 15752 17 1 = fast51Blocks17 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell17Block2 : fourCells 2 15752 17 2 = fast51Blocks17 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell17Block3 : fourCells 2 15752 17 3 = fast51Blocks17 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell17Block4 : fourCells 2 15752 17 4 = fast51Blocks17 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell17Block5 : fourCells 2 15752 17 5 = fast51Blocks17 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell17Block6 : fourCells 2 15752 17 6 = fast51Blocks17 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell17Block7 : fourCells 2 15752 17 7 = fast51Blocks17 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell17Block8 : fourCells 2 15752 17 8 = fast51Blocks17 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell17Block9 : fourCells 2 15752 17 9 = fast51Blocks17 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell17Block10 : fourCells 2 15752 17 10 = fast51Blocks17 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell17Block11 : fourCells 2 15752 17 11 = fast51Blocks17 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell17 : weightedShellBall 2 15752 17 = fast51Shells 17 := by
  apply shell_from_blocks 2 15752 17 fast51Blocks17 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast51Shell17Block0
  · exact fast51Shell17Block1
  · exact fast51Shell17Block2
  · exact fast51Shell17Block3
  · exact fast51Shell17Block4
  · exact fast51Shell17Block5
  · exact fast51Shell17Block6
  · exact fast51Shell17Block7
  · exact fast51Shell17Block8
  · exact fast51Shell17Block9
  · exact fast51Shell17Block10
  · exact fast51Shell17Block11

private def fast51Blocks18 : Fin 12 → Ball := ![⟨8349376378016048803892029439351703002598,2526126781927935807681800715351042171320,145⟩,⟨40346638172629103566748081846,12358862399477690203732709705,387⟩,⟨7147586997179591,-106742347501927691,124838⟩,⟨0,0,329367⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell18Block0 : fourCells 2 15752 18 0 = fast51Blocks18 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell18Block1 : fourCells 2 15752 18 1 = fast51Blocks18 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell18Block2 : fourCells 2 15752 18 2 = fast51Blocks18 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell18Block3 : fourCells 2 15752 18 3 = fast51Blocks18 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell18Block4 : fourCells 2 15752 18 4 = fast51Blocks18 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell18Block5 : fourCells 2 15752 18 5 = fast51Blocks18 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell18Block6 : fourCells 2 15752 18 6 = fast51Blocks18 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell18Block7 : fourCells 2 15752 18 7 = fast51Blocks18 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell18Block8 : fourCells 2 15752 18 8 = fast51Blocks18 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell18Block9 : fourCells 2 15752 18 9 = fast51Blocks18 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell18Block10 : fourCells 2 15752 18 10 = fast51Blocks18 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell18Block11 : fourCells 2 15752 18 11 = fast51Blocks18 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell18 : weightedShellBall 2 15752 18 = fast51Shells 18 := by
  apply shell_from_blocks 2 15752 18 fast51Blocks18 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast51Shell18Block0
  · exact fast51Shell18Block1
  · exact fast51Shell18Block2
  · exact fast51Shell18Block3
  · exact fast51Shell18Block4
  · exact fast51Shell18Block5
  · exact fast51Shell18Block6
  · exact fast51Shell18Block7
  · exact fast51Shell18Block8
  · exact fast51Shell18Block9
  · exact fast51Shell18Block10
  · exact fast51Shell18Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell19 : weightedShellBall 2 15752 19 = fast51Shells 19 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast51Blocks20 : Fin 12 → Ball := ![⟨14124135119580274313047705476960362832,3812252832675630016811046189398620910,174⟩,⟨2938272540119997684185968,836499632495546497777367,503⟩,⟨17436465282,-334301284646,257344⟩,⟨0,0,169723⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell20Block0 : fourCells 2 15752 20 0 = fast51Blocks20 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell20Block1 : fourCells 2 15752 20 1 = fast51Blocks20 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell20Block2 : fourCells 2 15752 20 2 = fast51Blocks20 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell20Block3 : fourCells 2 15752 20 3 = fast51Blocks20 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell20Block4 : fourCells 2 15752 20 4 = fast51Blocks20 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell20Block5 : fourCells 2 15752 20 5 = fast51Blocks20 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell20Block6 : fourCells 2 15752 20 6 = fast51Blocks20 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell20Block7 : fourCells 2 15752 20 7 = fast51Blocks20 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell20Block8 : fourCells 2 15752 20 8 = fast51Blocks20 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell20Block9 : fourCells 2 15752 20 9 = fast51Blocks20 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell20Block10 : fourCells 2 15752 20 10 = fast51Blocks20 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell20Block11 : fourCells 2 15752 20 11 = fast51Blocks20 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell20 : weightedShellBall 2 15752 20 = fast51Shells 20 := by
  apply shell_from_blocks 2 15752 20 fast51Blocks20 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast51Shell20Block0
  · exact fast51Shell20Block1
  · exact fast51Shell20Block2
  · exact fast51Shell20Block3
  · exact fast51Shell20Block4
  · exact fast51Shell20Block5
  · exact fast51Shell20Block6
  · exact fast51Shell20Block7
  · exact fast51Shell20Block8
  · exact fast51Shell20Block9
  · exact fast51Shell20Block10
  · exact fast51Shell20Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell21 : weightedShellBall 2 15752 21 = fast51Shells 21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell22 : weightedShellBall 2 15752 22 = fast51Shells 22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell23 : weightedShellBall 2 15752 23 = fast51Shells 23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell24 : weightedShellBall 2 15752 24 = fast51Shells 24 := by decide +kernel

private def fast51Blocks25 : Fin 12 → Ball := ![⟨1714959733194922000908511405265,364641579514731226854257699326,311⟩,⟨137904297680955,34006996706063,1047⟩,⟨0,0,920761⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell25Block0 : fourCells 2 15752 25 0 = fast51Blocks25 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell25Block1 : fourCells 2 15752 25 1 = fast51Blocks25 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell25Block2 : fourCells 2 15752 25 2 = fast51Blocks25 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell25Block3 : fourCells 2 15752 25 3 = fast51Blocks25 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell25Block4 : fourCells 2 15752 25 4 = fast51Blocks25 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell25Block5 : fourCells 2 15752 25 5 = fast51Blocks25 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell25Block6 : fourCells 2 15752 25 6 = fast51Blocks25 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell25Block7 : fourCells 2 15752 25 7 = fast51Blocks25 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell25Block8 : fourCells 2 15752 25 8 = fast51Blocks25 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell25Block9 : fourCells 2 15752 25 9 = fast51Blocks25 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell25Block10 : fourCells 2 15752 25 10 = fast51Blocks25 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell25Block11 : fourCells 2 15752 25 11 = fast51Blocks25 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell25 : weightedShellBall 2 15752 25 = fast51Shells 25 := by
  apply shell_from_blocks 2 15752 25 fast51Blocks25 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast51Shell25Block0
  · exact fast51Shell25Block1
  · exact fast51Shell25Block2
  · exact fast51Shell25Block3
  · exact fast51Shell25Block4
  · exact fast51Shell25Block5
  · exact fast51Shell25Block6
  · exact fast51Shell25Block7
  · exact fast51Shell25Block8
  · exact fast51Shell25Block9
  · exact fast51Shell25Block10
  · exact fast51Shell25Block11

private def fast51Blocks26 : Fin 12 → Ball := ![⟨71300613884059907631889193749,14543210581076076592456351273,357⟩,⟨1191425908254,286931820654,1223⟩,⟨0,0,683844⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell26Block0 : fourCells 2 15752 26 0 = fast51Blocks26 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell26Block1 : fourCells 2 15752 26 1 = fast51Blocks26 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell26Block2 : fourCells 2 15752 26 2 = fast51Blocks26 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell26Block3 : fourCells 2 15752 26 3 = fast51Blocks26 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell26Block4 : fourCells 2 15752 26 4 = fast51Blocks26 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell26Block5 : fourCells 2 15752 26 5 = fast51Blocks26 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell26Block6 : fourCells 2 15752 26 6 = fast51Blocks26 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell26Block7 : fourCells 2 15752 26 7 = fast51Blocks26 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell26Block8 : fourCells 2 15752 26 8 = fast51Blocks26 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell26Block9 : fourCells 2 15752 26 9 = fast51Blocks26 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell26Block10 : fourCells 2 15752 26 10 = fast51Blocks26 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell26Block11 : fourCells 2 15752 26 11 = fast51Blocks26 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell26 : weightedShellBall 2 15752 26 = fast51Shells 26 := by
  apply shell_from_blocks 2 15752 26 fast51Blocks26 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast51Shell26Block0
  · exact fast51Shell26Block1
  · exact fast51Shell26Block2
  · exact fast51Shell26Block3
  · exact fast51Shell26Block4
  · exact fast51Shell26Block5
  · exact fast51Shell26Block6
  · exact fast51Shell26Block7
  · exact fast51Shell26Block8
  · exact fast51Shell26Block9
  · exact fast51Shell26Block10
  · exact fast51Shell26Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell27 : weightedShellBall 2 15752 27 = fast51Shells 27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell28 : weightedShellBall 2 15752 28 = fast51Shells 28 := by decide +kernel

private def fast51Blocks29 : Fin 12 → Ball := ![⟨5163062998699334268028873,938539829135631045068473,550⟩,⟨774542,175052,1983⟩,⟨0,0,834244⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell29Block0 : fourCells 2 15752 29 0 = fast51Blocks29 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell29Block1 : fourCells 2 15752 29 1 = fast51Blocks29 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell29Block2 : fourCells 2 15752 29 2 = fast51Blocks29 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell29Block3 : fourCells 2 15752 29 3 = fast51Blocks29 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell29Block4 : fourCells 2 15752 29 4 = fast51Blocks29 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell29Block5 : fourCells 2 15752 29 5 = fast51Blocks29 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell29Block6 : fourCells 2 15752 29 6 = fast51Blocks29 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell29Block7 : fourCells 2 15752 29 7 = fast51Blocks29 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell29Block8 : fourCells 2 15752 29 8 = fast51Blocks29 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell29Block9 : fourCells 2 15752 29 9 = fast51Blocks29 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell29Block10 : fourCells 2 15752 29 10 = fast51Blocks29 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell29Block11 : fourCells 2 15752 29 11 = fast51Blocks29 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell29 : weightedShellBall 2 15752 29 = fast51Shells 29 := by
  apply shell_from_blocks 2 15752 29 fast51Blocks29 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast51Shell29Block0
  · exact fast51Shell29Block1
  · exact fast51Shell29Block2
  · exact fast51Shell29Block3
  · exact fast51Shell29Block4
  · exact fast51Shell29Block5
  · exact fast51Shell29Block6
  · exact fast51Shell29Block7
  · exact fast51Shell29Block8
  · exact fast51Shell29Block9
  · exact fast51Shell29Block10
  · exact fast51Shell29Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell30 : weightedShellBall 2 15752 30 = fast51Shells 30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell31 : weightedShellBall 2 15752 31 = fast51Shells 31 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast51Blocks32 : Fin 12 → Ball := ![⟨377601706045661093027,61906529223094444538,882⟩,⟨0,0,3276⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell32Block0 : fourCells 2 15752 32 0 = fast51Blocks32 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell32Block1 : fourCells 2 15752 32 1 = fast51Blocks32 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell32Block2 : fourCells 2 15752 32 2 = fast51Blocks32 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell32Block3 : fourCells 2 15752 32 3 = fast51Blocks32 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell32Block4 : fourCells 2 15752 32 4 = fast51Blocks32 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell32Block5 : fourCells 2 15752 32 5 = fast51Blocks32 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell32Block6 : fourCells 2 15752 32 6 = fast51Blocks32 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell32Block7 : fourCells 2 15752 32 7 = fast51Blocks32 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell32Block8 : fourCells 2 15752 32 8 = fast51Blocks32 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell32Block9 : fourCells 2 15752 32 9 = fast51Blocks32 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell32Block10 : fourCells 2 15752 32 10 = fast51Blocks32 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell32Block11 : fourCells 2 15752 32 11 = fast51Blocks32 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell32 : weightedShellBall 2 15752 32 = fast51Shells 32 := by
  apply shell_from_blocks 2 15752 32 fast51Blocks32 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast51Shell32Block0
  · exact fast51Shell32Block1
  · exact fast51Shell32Block2
  · exact fast51Shell32Block3
  · exact fast51Shell32Block4
  · exact fast51Shell32Block5
  · exact fast51Shell32Block6
  · exact fast51Shell32Block7
  · exact fast51Shell32Block8
  · exact fast51Shell32Block9
  · exact fast51Shell32Block10
  · exact fast51Shell32Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell33 : weightedShellBall 2 15752 33 = fast51Shells 33 := by decide +kernel

private def fast51Blocks34 : Fin 12 → Ball := ![⟨663500190251986249,102101644611468960,1226⟩,⟨0,0,4612⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell34Block0 : fourCells 2 15752 34 0 = fast51Blocks34 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell34Block1 : fourCells 2 15752 34 1 = fast51Blocks34 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell34Block2 : fourCells 2 15752 34 2 = fast51Blocks34 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell34Block3 : fourCells 2 15752 34 3 = fast51Blocks34 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell34Block4 : fourCells 2 15752 34 4 = fast51Blocks34 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell34Block5 : fourCells 2 15752 34 5 = fast51Blocks34 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell34Block6 : fourCells 2 15752 34 6 = fast51Blocks34 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell34Block7 : fourCells 2 15752 34 7 = fast51Blocks34 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell34Block8 : fourCells 2 15752 34 8 = fast51Blocks34 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell34Block9 : fourCells 2 15752 34 9 = fast51Blocks34 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell34Block10 : fourCells 2 15752 34 10 = fast51Blocks34 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell34Block11 : fourCells 2 15752 34 11 = fast51Blocks34 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell34 : weightedShellBall 2 15752 34 = fast51Shells 34 := by
  apply shell_from_blocks 2 15752 34 fast51Blocks34 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast51Shell34Block0
  · exact fast51Shell34Block1
  · exact fast51Shell34Block2
  · exact fast51Shell34Block3
  · exact fast51Shell34Block4
  · exact fast51Shell34Block5
  · exact fast51Shell34Block6
  · exact fast51Shell34Block7
  · exact fast51Shell34Block8
  · exact fast51Shell34Block9
  · exact fast51Shell34Block10
  · exact fast51Shell34Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell35 : weightedShellBall 2 15752 35 = fast51Shells 35 := by decide +kernel

private def fast51Blocks36 : Fin 12 → Ball := ![⟨1169757974559376,169596734071450,1718⟩,⟨0,0,3835⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell36Block0 : fourCells 2 15752 36 0 = fast51Blocks36 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell36Block1 : fourCells 2 15752 36 1 = fast51Blocks36 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell36Block2 : fourCells 2 15752 36 2 = fast51Blocks36 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell36Block3 : fourCells 2 15752 36 3 = fast51Blocks36 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell36Block4 : fourCells 2 15752 36 4 = fast51Blocks36 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell36Block5 : fourCells 2 15752 36 5 = fast51Blocks36 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell36Block6 : fourCells 2 15752 36 6 = fast51Blocks36 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell36Block7 : fourCells 2 15752 36 7 = fast51Blocks36 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell36Block8 : fourCells 2 15752 36 8 = fast51Blocks36 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell36Block9 : fourCells 2 15752 36 9 = fast51Blocks36 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell36Block10 : fourCells 2 15752 36 10 = fast51Blocks36 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell36Block11 : fourCells 2 15752 36 11 = fast51Blocks36 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell36 : weightedShellBall 2 15752 36 = fast51Shells 36 := by
  apply shell_from_blocks 2 15752 36 fast51Blocks36 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast51Shell36Block0
  · exact fast51Shell36Block1
  · exact fast51Shell36Block2
  · exact fast51Shell36Block3
  · exact fast51Shell36Block4
  · exact fast51Shell36Block5
  · exact fast51Shell36Block6
  · exact fast51Shell36Block7
  · exact fast51Shell36Block8
  · exact fast51Shell36Block9
  · exact fast51Shell36Block10
  · exact fast51Shell36Block11

private def fast51Blocks37 : Fin 12 → Ball := ![⟨49172349825942,6928887343004,2041⟩,⟨0,0,2770⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell37Block0 : fourCells 2 15752 37 0 = fast51Blocks37 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell37Block1 : fourCells 2 15752 37 1 = fast51Blocks37 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell37Block2 : fourCells 2 15752 37 2 = fast51Blocks37 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell37Block3 : fourCells 2 15752 37 3 = fast51Blocks37 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell37Block4 : fourCells 2 15752 37 4 = fast51Blocks37 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell37Block5 : fourCells 2 15752 37 5 = fast51Blocks37 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell37Block6 : fourCells 2 15752 37 6 = fast51Blocks37 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell37Block7 : fourCells 2 15752 37 7 = fast51Blocks37 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell37Block8 : fourCells 2 15752 37 8 = fast51Blocks37 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell37Block9 : fourCells 2 15752 37 9 = fast51Blocks37 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell37Block10 : fourCells 2 15752 37 10 = fast51Blocks37 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell37Block11 : fourCells 2 15752 37 11 = fast51Blocks37 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell37 : weightedShellBall 2 15752 37 = fast51Shells 37 := by
  apply shell_from_blocks 2 15752 37 fast51Blocks37 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast51Shell37Block0
  · exact fast51Shell37Block1
  · exact fast51Shell37Block2
  · exact fast51Shell37Block3
  · exact fast51Shell37Block4
  · exact fast51Shell37Block5
  · exact fast51Shell37Block6
  · exact fast51Shell37Block7
  · exact fast51Shell37Block8
  · exact fast51Shell37Block9
  · exact fast51Shell37Block10
  · exact fast51Shell37Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell38 : weightedShellBall 2 15752 38 = fast51Shells 38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell39 : weightedShellBall 2 15752 39 = fast51Shells 39 := by decide +kernel

private def fast51Blocks40 : Fin 12 → Ball := ![⟨3667721827,476638286,3453⟩,⟨0,0,2036⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell40Block0 : fourCells 2 15752 40 0 = fast51Blocks40 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell40Block1 : fourCells 2 15752 40 1 = fast51Blocks40 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell40Block2 : fourCells 2 15752 40 2 = fast51Blocks40 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell40Block3 : fourCells 2 15752 40 3 = fast51Blocks40 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell40Block4 : fourCells 2 15752 40 4 = fast51Blocks40 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell40Block5 : fourCells 2 15752 40 5 = fast51Blocks40 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell40Block6 : fourCells 2 15752 40 6 = fast51Blocks40 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell40Block7 : fourCells 2 15752 40 7 = fast51Blocks40 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell40Block8 : fourCells 2 15752 40 8 = fast51Blocks40 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell40Block9 : fourCells 2 15752 40 9 = fast51Blocks40 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell40Block10 : fourCells 2 15752 40 10 = fast51Blocks40 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell40Block11 : fourCells 2 15752 40 11 = fast51Blocks40 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell40 : weightedShellBall 2 15752 40 = fast51Shells 40 := by
  apply shell_from_blocks 2 15752 40 fast51Blocks40 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast51Shell40Block0
  · exact fast51Shell40Block1
  · exact fast51Shell40Block2
  · exact fast51Shell40Block3
  · exact fast51Shell40Block4
  · exact fast51Shell40Block5
  · exact fast51Shell40Block6
  · exact fast51Shell40Block7
  · exact fast51Shell40Block8
  · exact fast51Shell40Block9
  · exact fast51Shell40Block10
  · exact fast51Shell40Block11

private def fast51Blocks41 : Fin 12 → Ball := ![⟨154587783,19581936,4128⟩,⟨0,0,3946⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell41Block0 : fourCells 2 15752 41 0 = fast51Blocks41 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell41Block1 : fourCells 2 15752 41 1 = fast51Blocks41 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell41Block2 : fourCells 2 15752 41 2 = fast51Blocks41 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell41Block3 : fourCells 2 15752 41 3 = fast51Blocks41 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell41Block4 : fourCells 2 15752 41 4 = fast51Blocks41 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell41Block5 : fourCells 2 15752 41 5 = fast51Blocks41 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell41Block6 : fourCells 2 15752 41 6 = fast51Blocks41 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell41Block7 : fourCells 2 15752 41 7 = fast51Blocks41 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell41Block8 : fourCells 2 15752 41 8 = fast51Blocks41 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell41Block9 : fourCells 2 15752 41 9 = fast51Blocks41 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell41Block10 : fourCells 2 15752 41 10 = fast51Blocks41 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell41Block11 : fourCells 2 15752 41 11 = fast51Blocks41 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell41 : weightedShellBall 2 15752 41 = fast51Shells 41 := by
  apply shell_from_blocks 2 15752 41 fast51Blocks41 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast51Shell41Block0
  · exact fast51Shell41Block1
  · exact fast51Shell41Block2
  · exact fast51Shell41Block3
  · exact fast51Shell41Block4
  · exact fast51Shell41Block5
  · exact fast51Shell41Block6
  · exact fast51Shell41Block7
  · exact fast51Shell41Block8
  · exact fast51Shell41Block9
  · exact fast51Shell41Block10
  · exact fast51Shell41Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell42 : weightedShellBall 2 15752 42 = fast51Shells 42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell43 : weightedShellBall 2 15752 43 = fast51Shells 43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell44 : weightedShellBall 2 15752 44 = fast51Shells 44 := by decide +kernel

private def fast51Blocks45 : Fin 12 → Ball := ![⟨436,52,8501⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell45Block0 : fourCells 2 15752 45 0 = fast51Blocks45 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell45Block1 : fourCells 2 15752 45 1 = fast51Blocks45 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell45Block2 : fourCells 2 15752 45 2 = fast51Blocks45 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell45Block3 : fourCells 2 15752 45 3 = fast51Blocks45 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell45Block4 : fourCells 2 15752 45 4 = fast51Blocks45 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell45Block5 : fourCells 2 15752 45 5 = fast51Blocks45 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell45Block6 : fourCells 2 15752 45 6 = fast51Blocks45 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell45Block7 : fourCells 2 15752 45 7 = fast51Blocks45 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell45Block8 : fourCells 2 15752 45 8 = fast51Blocks45 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell45Block9 : fourCells 2 15752 45 9 = fast51Blocks45 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell45Block10 : fourCells 2 15752 45 10 = fast51Blocks45 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell45Block11 : fourCells 2 15752 45 11 = fast51Blocks45 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell45 : weightedShellBall 2 15752 45 = fast51Shells 45 := by
  apply shell_from_blocks 2 15752 45 fast51Blocks45 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast51Shell45Block0
  · exact fast51Shell45Block1
  · exact fast51Shell45Block2
  · exact fast51Shell45Block3
  · exact fast51Shell45Block4
  · exact fast51Shell45Block5
  · exact fast51Shell45Block6
  · exact fast51Shell45Block7
  · exact fast51Shell45Block8
  · exact fast51Shell45Block9
  · exact fast51Shell45Block10
  · exact fast51Shell45Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell46 : weightedShellBall 2 15752 46 = fast51Shells 46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell47 : weightedShellBall 2 15752 47 = fast51Shells 47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell48 : weightedShellBall 2 15752 48 = fast51Shells 48 := by decide +kernel

private def fast51Blocks49 : Fin 12 → Ball := ![⟨0,0,11971⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell49Block0 : fourCells 2 15752 49 0 = fast51Blocks49 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell49Block1 : fourCells 2 15752 49 1 = fast51Blocks49 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell49Block2 : fourCells 2 15752 49 2 = fast51Blocks49 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell49Block3 : fourCells 2 15752 49 3 = fast51Blocks49 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell49Block4 : fourCells 2 15752 49 4 = fast51Blocks49 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell49Block5 : fourCells 2 15752 49 5 = fast51Blocks49 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell49Block6 : fourCells 2 15752 49 6 = fast51Blocks49 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell49Block7 : fourCells 2 15752 49 7 = fast51Blocks49 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell49Block8 : fourCells 2 15752 49 8 = fast51Blocks49 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell49Block9 : fourCells 2 15752 49 9 = fast51Blocks49 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell49Block10 : fourCells 2 15752 49 10 = fast51Blocks49 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell49Block11 : fourCells 2 15752 49 11 = fast51Blocks49 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell49 : weightedShellBall 2 15752 49 = fast51Shells 49 := by
  apply shell_from_blocks 2 15752 49 fast51Blocks49 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast51Shell49Block0
  · exact fast51Shell49Block1
  · exact fast51Shell49Block2
  · exact fast51Shell49Block3
  · exact fast51Shell49Block4
  · exact fast51Shell49Block5
  · exact fast51Shell49Block6
  · exact fast51Shell49Block7
  · exact fast51Shell49Block8
  · exact fast51Shell49Block9
  · exact fast51Shell49Block10
  · exact fast51Shell49Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast51Blocks50 : Fin 12 → Ball := ![⟨0,0,12794⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell50Block0 : fourCells 2 15752 50 0 = fast51Blocks50 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell50Block1 : fourCells 2 15752 50 1 = fast51Blocks50 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell50Block2 : fourCells 2 15752 50 2 = fast51Blocks50 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell50Block3 : fourCells 2 15752 50 3 = fast51Blocks50 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell50Block4 : fourCells 2 15752 50 4 = fast51Blocks50 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell50Block5 : fourCells 2 15752 50 5 = fast51Blocks50 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell50Block6 : fourCells 2 15752 50 6 = fast51Blocks50 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell50Block7 : fourCells 2 15752 50 7 = fast51Blocks50 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell50Block8 : fourCells 2 15752 50 8 = fast51Blocks50 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell50Block9 : fourCells 2 15752 50 9 = fast51Blocks50 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell50Block10 : fourCells 2 15752 50 10 = fast51Blocks50 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell50Block11 : fourCells 2 15752 50 11 = fast51Blocks50 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell50 : weightedShellBall 2 15752 50 = fast51Shells 50 := by
  apply shell_from_blocks 2 15752 50 fast51Blocks50 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast51Shell50Block0
  · exact fast51Shell50Block1
  · exact fast51Shell50Block2
  · exact fast51Shell50Block3
  · exact fast51Shell50Block4
  · exact fast51Shell50Block5
  · exact fast51Shell50Block6
  · exact fast51Shell50Block7
  · exact fast51Shell50Block8
  · exact fast51Shell50Block9
  · exact fast51Shell50Block10
  · exact fast51Shell50Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell51 : weightedShellBall 2 15752 51 = fast51Shells 51 := by decide +kernel

private def fast51Blocks52 : Fin 12 → Ball := ![⟨0,0,10301⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell52Block0 : fourCells 2 15752 52 0 = fast51Blocks52 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell52Block1 : fourCells 2 15752 52 1 = fast51Blocks52 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell52Block2 : fourCells 2 15752 52 2 = fast51Blocks52 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell52Block3 : fourCells 2 15752 52 3 = fast51Blocks52 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell52Block4 : fourCells 2 15752 52 4 = fast51Blocks52 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell52Block5 : fourCells 2 15752 52 5 = fast51Blocks52 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell52Block6 : fourCells 2 15752 52 6 = fast51Blocks52 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell52Block7 : fourCells 2 15752 52 7 = fast51Blocks52 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell52Block8 : fourCells 2 15752 52 8 = fast51Blocks52 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell52Block9 : fourCells 2 15752 52 9 = fast51Blocks52 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell52Block10 : fourCells 2 15752 52 10 = fast51Blocks52 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell52Block11 : fourCells 2 15752 52 11 = fast51Blocks52 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell52 : weightedShellBall 2 15752 52 = fast51Shells 52 := by
  apply shell_from_blocks 2 15752 52 fast51Blocks52 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast51Shell52Block0
  · exact fast51Shell52Block1
  · exact fast51Shell52Block2
  · exact fast51Shell52Block3
  · exact fast51Shell52Block4
  · exact fast51Shell52Block5
  · exact fast51Shell52Block6
  · exact fast51Shell52Block7
  · exact fast51Shell52Block8
  · exact fast51Shell52Block9
  · exact fast51Shell52Block10
  · exact fast51Shell52Block11

private def fast51Blocks53 : Fin 12 → Ball := ![⟨0,0,12465⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell53Block0 : fourCells 2 15752 53 0 = fast51Blocks53 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell53Block1 : fourCells 2 15752 53 1 = fast51Blocks53 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell53Block2 : fourCells 2 15752 53 2 = fast51Blocks53 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell53Block3 : fourCells 2 15752 53 3 = fast51Blocks53 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell53Block4 : fourCells 2 15752 53 4 = fast51Blocks53 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell53Block5 : fourCells 2 15752 53 5 = fast51Blocks53 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell53Block6 : fourCells 2 15752 53 6 = fast51Blocks53 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell53Block7 : fourCells 2 15752 53 7 = fast51Blocks53 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell53Block8 : fourCells 2 15752 53 8 = fast51Blocks53 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell53Block9 : fourCells 2 15752 53 9 = fast51Blocks53 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell53Block10 : fourCells 2 15752 53 10 = fast51Blocks53 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell53Block11 : fourCells 2 15752 53 11 = fast51Blocks53 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell53 : weightedShellBall 2 15752 53 = fast51Shells 53 := by
  apply shell_from_blocks 2 15752 53 fast51Blocks53 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast51Shell53Block0
  · exact fast51Shell53Block1
  · exact fast51Shell53Block2
  · exact fast51Shell53Block3
  · exact fast51Shell53Block4
  · exact fast51Shell53Block5
  · exact fast51Shell53Block6
  · exact fast51Shell53Block7
  · exact fast51Shell53Block8
  · exact fast51Shell53Block9
  · exact fast51Shell53Block10
  · exact fast51Shell53Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell54 : weightedShellBall 2 15752 54 = fast51Shells 54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell55 : weightedShellBall 2 15752 55 = fast51Shells 55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell56 : weightedShellBall 2 15752 56 = fast51Shells 56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell57 : weightedShellBall 2 15752 57 = fast51Shells 57 := by decide +kernel

private def fast51Blocks58 : Fin 12 → Ball := ![⟨0,0,13300⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell58Block0 : fourCells 2 15752 58 0 = fast51Blocks58 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell58Block1 : fourCells 2 15752 58 1 = fast51Blocks58 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell58Block2 : fourCells 2 15752 58 2 = fast51Blocks58 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell58Block3 : fourCells 2 15752 58 3 = fast51Blocks58 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell58Block4 : fourCells 2 15752 58 4 = fast51Blocks58 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell58Block5 : fourCells 2 15752 58 5 = fast51Blocks58 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell58Block6 : fourCells 2 15752 58 6 = fast51Blocks58 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell58Block7 : fourCells 2 15752 58 7 = fast51Blocks58 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell58Block8 : fourCells 2 15752 58 8 = fast51Blocks58 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell58Block9 : fourCells 2 15752 58 9 = fast51Blocks58 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell58Block10 : fourCells 2 15752 58 10 = fast51Blocks58 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell58Block11 : fourCells 2 15752 58 11 = fast51Blocks58 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell58 : weightedShellBall 2 15752 58 = fast51Shells 58 := by
  apply shell_from_blocks 2 15752 58 fast51Blocks58 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast51Shell58Block0
  · exact fast51Shell58Block1
  · exact fast51Shell58Block2
  · exact fast51Shell58Block3
  · exact fast51Shell58Block4
  · exact fast51Shell58Block5
  · exact fast51Shell58Block6
  · exact fast51Shell58Block7
  · exact fast51Shell58Block8
  · exact fast51Shell58Block9
  · exact fast51Shell58Block10
  · exact fast51Shell58Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell59 : weightedShellBall 2 15752 59 = fast51Shells 59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shell60 : weightedShellBall 2 15752 60 = fast51Shells 60 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast51Shells_correct : ∀ n : Fin 61, weightedShellBall 2 15752 n.val = fast51Shells n := by
  intro n
  fin_cases n
  · exact fast51Shell0
  · exact fast51Shell1
  · exact fast51Shell2
  · exact fast51Shell3
  · exact fast51Shell4
  · exact fast51Shell5
  · exact fast51Shell6
  · exact fast51Shell7
  · exact fast51Shell8
  · exact fast51Shell9
  · exact fast51Shell10
  · exact fast51Shell11
  · exact fast51Shell12
  · exact fast51Shell13
  · exact fast51Shell14
  · exact fast51Shell15
  · exact fast51Shell16
  · exact fast51Shell17
  · exact fast51Shell18
  · exact fast51Shell19
  · exact fast51Shell20
  · exact fast51Shell21
  · exact fast51Shell22
  · exact fast51Shell23
  · exact fast51Shell24
  · exact fast51Shell25
  · exact fast51Shell26
  · exact fast51Shell27
  · exact fast51Shell28
  · exact fast51Shell29
  · exact fast51Shell30
  · exact fast51Shell31
  · exact fast51Shell32
  · exact fast51Shell33
  · exact fast51Shell34
  · exact fast51Shell35
  · exact fast51Shell36
  · exact fast51Shell37
  · exact fast51Shell38
  · exact fast51Shell39
  · exact fast51Shell40
  · exact fast51Shell41
  · exact fast51Shell42
  · exact fast51Shell43
  · exact fast51Shell44
  · exact fast51Shell45
  · exact fast51Shell46
  · exact fast51Shell47
  · exact fast51Shell48
  · exact fast51Shell49
  · exact fast51Shell50
  · exact fast51Shell51
  · exact fast51Shell52
  · exact fast51Shell53
  · exact fast51Shell54
  · exact fast51Shell55
  · exact fast51Shell56
  · exact fast51Shell57
  · exact fast51Shell58
  · exact fast51Shell59
  · exact fast51Shell60

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private def endpointCert51 : endpointGuard 2 5 true := by
  have h := endpointSum_eq_table 2 15752 fast51Shells fast51Shells_correct
  unfold endpointGuard
  rw [show endpointMilli 2 5 true = 15752 by decide, h]
  decide +kernel

end A263979EndpointRuntime
theorem OMA.solution : OMA.R_oeis_a263979_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro i hlo hhi
  have h (b : Bool) : A263979Quadrature.endpointGuard 2 i b := by
    apply (A263979EndpointRuntime.endpointGuard_agrees 2 i b).mp
    have ih : i=4 ∨ i=5 := by
      have e : i.val = 4 ∨ i.val = 5 := by omega
      rcases e with e|e
      · exact Or.inl (Fin.ext e)
      · exact Or.inr (Fin.ext e)
    rcases ih with rfl|rfl <;> cases b
    · exact A263979EndpointRuntime.endpointCert48
    · exact A263979EndpointRuntime.endpointCert49
    · exact A263979EndpointRuntime.endpointCert50
    · exact A263979EndpointRuntime.endpointCert51
  simpa [A263979Hecke.thetaUpper,A263979Hecke.harmonicTheta,
    A263979Hecke.thetaGeneratorTerm,A263979Known.left,A263979Known.right,
    A263979Known.upperMillis] using A263979Quadrature.sign_at 2 i h
