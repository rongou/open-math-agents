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

def fast52Shells : Fin 61 → Ball := ![⟨0,0,0⟩,⟨-3173743847994169194800067650370948122859790051433035808490752208,16172975362818092637284667298486316737138510204404489510972574808,93471163798180⟩,⟨675549562184867978614344207330873832344046169101707941493754368,-46986545673890104182849725974103764999375077725569457293648274944,68164166276096⟩,⟨0,0,0⟩,⟨1883910131389537646905410379969878681535977880006161659091091456,5019529441177286475450161342699701470015032856935615338462330880,46907543060480⟩,⟨614867858314701269577994645499075314081160105210738854499788992,1070521592882175304786251140421398589413947259329404205317465136,313254559298296⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-630765510023496800080803141676208511251407267540662106456064,-548548534806110383278964836449078743079244240585169820450816,33409991704576⟩,⟨53390529433081444365498011554494703665157363975379901223800,39962429618473969545779070123447470228517787416758840672064,94337966833848⟩,⟨-6234291618732941999529333530539987169383029329668457274880,-4100224679771737977043337545289864881898662191232271662592,249487475822592⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1960742360649895744184952432869983094653153873488190768,948245049559521475703077867077172925176585317057733856,1767970708134904⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨325903240998374661305726222906301731261302259580928,124851600407468886980391131634972979445957560107008,24154359201792⟩,⟨-37694578985922951197732575750104273224590141708000,-13507493872413865271978807037161068867715608276048,96612979365336⟩,⟨-1114118577405996681167312234093586066038659252992,-375025037371503952166771570639099518484121949440,70796172158208⟩,⟨0,0,0⟩,⟨5354664750642985326826794479573007710658265088,1607677624134852297974690137345501463249387520,168861880778752⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨2094356820293612508071956241519118377916,495224188774768652580559474119558529296,1213723740616260⟩,⟨-124985055581242314547455021823665114624,-28349887532175744882448068187405950464,1334381230812672⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-3555334892049487420585965068074176,-718660201691678363139266980538792,635818358924456⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-1611916727693993437311220580352,-293848939243343001704720236544,18648747999232⟩,⟨0,0,0⟩,⟨7990091894643379731399945728,1367141255796574974577913856,73940684048896⟩,⟨0,0,0⟩,⟨10136375578862807114317824,1634055936158705248419840,50309793349632⟩,⟨-401401494073321170122680,-62889950517636258819632,36253839625112⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-90050982934086680576,-13011679976475328512,118999710957568⟩,⟨-1407763092672476232,-198271681831443472,63369425852376⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨20836742979528,1848823717608,391500914255640⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,622968654342608⟩,⟨0,0,975720818828544⟩,⟨0,0,0⟩,⟨0,0,1171636795047936⟩,⟨0,0,2163915797260104⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,651978088056832⟩,⟨0,0,0⟩,⟨0,0,0⟩]

end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell0 : weightedShellBall 2 17513 0 = fast52Shells 0 := by decide +kernel

private def fast52Blocks1 : Fin 12 → Ball := ![⟨8922214463272611969349526212724120047010549492200706349760920739,-3298557756782055577225961584870756442370370050145149790555740314,3178⟩,⟨-16382407509138632029693113409520199636205168741173231083325550979,-7875896328995072023287178783473250634368659027954221215485148586,6193⟩,⟨8800852347767884524771623260307875151390189852240645158080593987,5469796389894480535772656303216920075135491488412639731588115576,11255⟩,⟨-4645614490026710372125805607193389794298916693360614512693504596,8810634512043278702906392960329010090800717371775940321279268258,7710⟩,⟨2473699579117782283056794931132891638452908665250502316901758870,891715402976698093062886162237772751274117137747748165684047723,95127⟩,⟨37320755498110018634406737379452242118393513239490780045021418,45868627202279132399720071860350784539992312036986020536586748,457523⟩,⟨498871187801200497113270756746994431656755854314654332733924,-317006110535334892469144762384816225361063376042872519915317,11259721⟩,⟨20322531389736698133890946160311164443579943454557495297,475789637154288063830720892384272189315270992533652392,61183216⟩,⟨78717072708174887655606226976592232501425977609258,-340006569143400278073442345210391214487904398587048,2752401418⟩,⟨31383041165430736464854119435006914861274,-23823468727927263591167358837076186396942,16607169916⟩,⟨-870889166247041952502674627244,-2147276771248138723994732738788,4347565115356⟩,⟨0,0,19000793238932⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell1Block0 : fourCells 2 17513 1 0 = fast52Blocks1 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell1Block1 : fourCells 2 17513 1 1 = fast52Blocks1 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell1Block2 : fourCells 2 17513 1 2 = fast52Blocks1 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell1Block3 : fourCells 2 17513 1 3 = fast52Blocks1 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell1Block4 : fourCells 2 17513 1 4 = fast52Blocks1 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell1Block5 : fourCells 2 17513 1 5 = fast52Blocks1 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell1Block6 : fourCells 2 17513 1 6 = fast52Blocks1 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell1Block7 : fourCells 2 17513 1 7 = fast52Blocks1 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell1Block8 : fourCells 2 17513 1 8 = fast52Blocks1 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell1Block9 : fourCells 2 17513 1 9 = fast52Blocks1 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell1Block10 : fourCells 2 17513 1 10 = fast52Blocks1 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell1Block11 : fourCells 2 17513 1 11 = fast52Blocks1 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell1 : weightedShellBall 2 17513 1 = fast52Shells 1 := by
  apply shell_from_blocks 2 17513 1 fast52Blocks1 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast52Shell1Block0
  · exact fast52Shell1Block1
  · exact fast52Shell1Block2
  · exact fast52Shell1Block3
  · exact fast52Shell1Block4
  · exact fast52Shell1Block5
  · exact fast52Shell1Block6
  · exact fast52Shell1Block7
  · exact fast52Shell1Block8
  · exact fast52Shell1Block9
  · exact fast52Shell1Block10
  · exact fast52Shell1Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast52Blocks2 : Fin 12 → Ball := ![⟨63450918179208804656557163154846509591794837713499559835203638,95294905394738589347465232063263780320267328980141320972190523,141⟩,⟨-87052363150055267444554496622038379819766686403491669340982702,67322815391088472845314361366542653135486461727189630498286620,145⟩,⟨20790853758418447913558689290458526419619861745011492943121228,20292283582637516732671349745263522576539206267856515428749646,1126⟩,⟨165257853938957176055145890281129166780491017259128503813328,632093045464044869018122854556095344704727830181607129691943,5353⟩,⟨6467679032963804709008869983991785908164666276368820639249,-903473123683160940409729377332610646901010896128836814081,138127⟩,⟨202169105107010344881201302794234273167541711554513420,97831337263600842396213321263769494725371408164423881,665179⟩,⟨2348245201437835717434836343611064934963769200019,-3058432872660747867448172611500500178105059119575,33591146⟩,⟨424639663258243118363791296700913158042,-95862251734249974483047450233713073731,174508617⟩,⟨1074373152889618196354873800,-25578725437606710322031021652,39883326346⟩,⟨0,0,226174038336⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell2Block0 : fourCells 2 17513 2 0 = fast52Blocks2 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell2Block1 : fourCells 2 17513 2 1 = fast52Blocks2 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell2Block2 : fourCells 2 17513 2 2 = fast52Blocks2 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell2Block3 : fourCells 2 17513 2 3 = fast52Blocks2 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell2Block4 : fourCells 2 17513 2 4 = fast52Blocks2 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell2Block5 : fourCells 2 17513 2 5 = fast52Blocks2 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell2Block6 : fourCells 2 17513 2 6 = fast52Blocks2 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell2Block7 : fourCells 2 17513 2 7 = fast52Blocks2 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell2Block8 : fourCells 2 17513 2 8 = fast52Blocks2 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell2Block9 : fourCells 2 17513 2 9 = fast52Blocks2 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell2Block10 : fourCells 2 17513 2 10 = fast52Blocks2 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell2Block11 : fourCells 2 17513 2 11 = fast52Blocks2 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell2 : weightedShellBall 2 17513 2 = fast52Shells 2 := by
  apply shell_from_blocks 2 17513 2 fast52Blocks2 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast52Shell2Block0
  · exact fast52Shell2Block1
  · exact fast52Shell2Block2
  · exact fast52Shell2Block3
  · exact fast52Shell2Block4
  · exact fast52Shell2Block5
  · exact fast52Shell2Block6
  · exact fast52Shell2Block7
  · exact fast52Shell2Block8
  · exact fast52Shell2Block9
  · exact fast52Shell2Block10
  · exact fast52Shell2Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell3 : weightedShellBall 2 17513 3 = fast52Shells 3 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast52Blocks4 : Fin 12 → Ball := ![⟨116147925357467646151247344158396459451570661072882910095019,299234762768117889367639392750604847112793829773886878711762,76⟩,⟨-1232348218021924873943292374712435296620089063620196976919,7112471272869559294827759458041332075553411369027459784434,126⟩,⟨69170505903330229747284149873069661285303029753928951718,20527793412020547655647011495696717107820920927029452727,1574⟩,⟨1584931793161756372628611639268254970098852607057407,1909351396490995978812412196422035218878000164704613,7732⟩,⟨37615225316634197062850455261433886522273779176,-20001721007371699429360098218878161598400049846,411604⟩,⟨4708752601704165511186242763901209424,980306261616102113927004756509072897,1899258⟩,⟨127915828934635564403709559,-252280663109513050463303642,485317733⟩,⟨0,0,2375371117⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell4Block0 : fourCells 2 17513 4 0 = fast52Blocks4 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell4Block1 : fourCells 2 17513 4 1 = fast52Blocks4 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell4Block2 : fourCells 2 17513 4 2 = fast52Blocks4 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell4Block3 : fourCells 2 17513 4 3 = fast52Blocks4 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell4Block4 : fourCells 2 17513 4 4 = fast52Blocks4 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell4Block5 : fourCells 2 17513 4 5 = fast52Blocks4 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell4Block6 : fourCells 2 17513 4 6 = fast52Blocks4 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell4Block7 : fourCells 2 17513 4 7 = fast52Blocks4 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell4Block8 : fourCells 2 17513 4 8 = fast52Blocks4 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell4Block9 : fourCells 2 17513 4 9 = fast52Blocks4 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell4Block10 : fourCells 2 17513 4 10 = fast52Blocks4 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell4Block11 : fourCells 2 17513 4 11 = fast52Blocks4 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell4 : weightedShellBall 2 17513 4 = fast52Shells 4 := by
  apply shell_from_blocks 2 17513 4 fast52Blocks4 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast52Shell4Block0
  · exact fast52Shell4Block1
  · exact fast52Shell4Block2
  · exact fast52Shell4Block3
  · exact fast52Shell4Block4
  · exact fast52Shell4Block5
  · exact fast52Shell4Block6
  · exact fast52Shell4Block7
  · exact fast52Shell4Block8
  · exact fast52Shell4Block9
  · exact fast52Shell4Block10
  · exact fast52Shell4Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast52Blocks5 : Fin 12 → Ball := ![⟨6539764107911105228725597468348249078584180811326234429358,11329486235344917488547250884607797293781646780807221330867,78⟩,⟨-397229067713833240667111441308753663391606265948417689,56117113010789181854723293022844988314599577143912761821,131⟩,⟨110896021434483688369158016242355669886866935039463095,17268417264508640285747836834516508032266882997713560,1979⟩,⟨114979916384672473418325240123467628211650923896,113943978291402044133937710635871838708011858292,9723⟩,⟨100574873301124571800544244537570401045616,-63461340642907860586785620285470488661861,770804⟩,⟨24638755738548686398687043096,3870026898267969070265855569,3499147⟩,⟨1147068924605836,-2485083252802034,2046267208⟩,⟨0,0,1281095609⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell5Block0 : fourCells 2 17513 5 0 = fast52Blocks5 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell5Block1 : fourCells 2 17513 5 1 = fast52Blocks5 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell5Block2 : fourCells 2 17513 5 2 = fast52Blocks5 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell5Block3 : fourCells 2 17513 5 3 = fast52Blocks5 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell5Block4 : fourCells 2 17513 5 4 = fast52Blocks5 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell5Block5 : fourCells 2 17513 5 5 = fast52Blocks5 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell5Block6 : fourCells 2 17513 5 6 = fast52Blocks5 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell5Block7 : fourCells 2 17513 5 7 = fast52Blocks5 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell5Block8 : fourCells 2 17513 5 8 = fast52Blocks5 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell5Block9 : fourCells 2 17513 5 9 = fast52Blocks5 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell5Block10 : fourCells 2 17513 5 10 = fast52Blocks5 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell5Block11 : fourCells 2 17513 5 11 = fast52Blocks5 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell5 : weightedShellBall 2 17513 5 = fast52Shells 5 := by
  apply shell_from_blocks 2 17513 5 fast52Blocks5 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast52Shell5Block0
  · exact fast52Shell5Block1
  · exact fast52Shell5Block2
  · exact fast52Shell5Block3
  · exact fast52Shell5Block4
  · exact fast52Shell5Block5
  · exact fast52Shell5Block6
  · exact fast52Shell5Block7
  · exact fast52Shell5Block8
  · exact fast52Shell5Block9
  · exact fast52Shell5Block10
  · exact fast52Shell5Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell6 : weightedShellBall 2 17513 6 = fast52Shells 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell7 : weightedShellBall 2 17513 7 = fast52Shells 7 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast52Blocks8 : Fin 12 → Ball := ![⟨601537671285440100125443502837651846857880388104523701,523110193381995327623248349897932042674373828318585966,83⟩,⟨7194829050156758041443243092712671680083302230622,26455593771570067202992125790225895898585173750822,154⟩,⟨469807686265950122042471792303551146465181546,-28899543062820695987247104369485890271066026,4462⟩,⟨42859187775877875445547104471504072,31416324761182411739959448892229814,21863⟩,⟨2441294468365115261714198,-1951071997069747800556335,5943091⟩,⟨0,0,25892598⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell8Block0 : fourCells 2 17513 8 0 = fast52Blocks8 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell8Block1 : fourCells 2 17513 8 1 = fast52Blocks8 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell8Block2 : fourCells 2 17513 8 2 = fast52Blocks8 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell8Block3 : fourCells 2 17513 8 3 = fast52Blocks8 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell8Block4 : fourCells 2 17513 8 4 = fast52Blocks8 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell8Block5 : fourCells 2 17513 8 5 = fast52Blocks8 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell8Block6 : fourCells 2 17513 8 6 = fast52Blocks8 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell8Block7 : fourCells 2 17513 8 7 = fast52Blocks8 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell8Block8 : fourCells 2 17513 8 8 = fast52Blocks8 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell8Block9 : fourCells 2 17513 8 9 = fast52Blocks8 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell8Block10 : fourCells 2 17513 8 10 = fast52Blocks8 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell8Block11 : fourCells 2 17513 8 11 = fast52Blocks8 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell8 : weightedShellBall 2 17513 8 = fast52Shells 8 := by
  apply shell_from_blocks 2 17513 8 fast52Blocks8 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast52Shell8Block0
  · exact fast52Shell8Block1
  · exact fast52Shell8Block2
  · exact fast52Shell8Block3
  · exact fast52Shell8Block4
  · exact fast52Shell8Block5
  · exact fast52Shell8Block6
  · exact fast52Shell8Block7
  · exact fast52Shell8Block8
  · exact fast52Shell8Block9
  · exact fast52Shell8Block10
  · exact fast52Shell8Block11

private def fast52Blocks9 : Fin 12 → Ball := ![⟨25115855943180531137097757579233012767840139316312914,18798881123905985819523189004289505324562822688504657,84⟩,⟨69169591965763373826794653413378567630908275704,209282481655024559653152094791962621670799806343,174⟩,⟨777946312176368222378578966522377939378905,-80087632261364421708169809975630611385905,6036⟩,⟨3127935014425665886907354206190,2163141473568996312375133502321,29487⟩,⟨7420887786588184237,-6184045177913088840,12136192⟩,⟨0,0,32206409⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell9Block0 : fourCells 2 17513 9 0 = fast52Blocks9 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell9Block1 : fourCells 2 17513 9 1 = fast52Blocks9 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell9Block2 : fourCells 2 17513 9 2 = fast52Blocks9 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell9Block3 : fourCells 2 17513 9 3 = fast52Blocks9 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell9Block4 : fourCells 2 17513 9 4 = fast52Blocks9 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell9Block5 : fourCells 2 17513 9 5 = fast52Blocks9 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell9Block6 : fourCells 2 17513 9 6 = fast52Blocks9 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell9Block7 : fourCells 2 17513 9 7 = fast52Blocks9 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell9Block8 : fourCells 2 17513 9 8 = fast52Blocks9 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell9Block9 : fourCells 2 17513 9 9 = fast52Blocks9 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell9Block10 : fourCells 2 17513 9 10 = fast52Blocks9 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell9Block11 : fourCells 2 17513 9 11 = fast52Blocks9 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell9 : weightedShellBall 2 17513 9 = fast52Shells 9 := by
  apply shell_from_blocks 2 17513 9 fast52Blocks9 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast52Shell9Block0
  · exact fast52Shell9Block1
  · exact fast52Shell9Block2
  · exact fast52Shell9Block3
  · exact fast52Shell9Block4
  · exact fast52Shell9Block5
  · exact fast52Shell9Block6
  · exact fast52Shell9Block7
  · exact fast52Shell9Block8
  · exact fast52Shell9Block9
  · exact fast52Shell9Block10
  · exact fast52Shell9Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast52Blocks10 : Fin 12 → Ball := ![⟨1036020025618429759952899603099805502269569907003818,681377663121645214253651053329320810582445481258738,88⟩,⟨634453252071333197078022667234360844502721968,1672169877244844045799661078178357969856487030,178⟩,⟨1301861628965587941079435728845878506268,-177633401043499808825341984072915520027,8257⟩,⟨230029097571530124886295429,151723069197227294426529454,40183⟩,⟨22912039758972,-19736177245748,25055931⟩,⟨0,0,16355435⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell10Block0 : fourCells 2 17513 10 0 = fast52Blocks10 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell10Block1 : fourCells 2 17513 10 1 = fast52Blocks10 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell10Block2 : fourCells 2 17513 10 2 = fast52Blocks10 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell10Block3 : fourCells 2 17513 10 3 = fast52Blocks10 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell10Block4 : fourCells 2 17513 10 4 = fast52Blocks10 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell10Block5 : fourCells 2 17513 10 5 = fast52Blocks10 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell10Block6 : fourCells 2 17513 10 6 = fast52Blocks10 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell10Block7 : fourCells 2 17513 10 7 = fast52Blocks10 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell10Block8 : fourCells 2 17513 10 8 = fast52Blocks10 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell10Block9 : fourCells 2 17513 10 9 = fast52Blocks10 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell10Block10 : fourCells 2 17513 10 10 = fast52Blocks10 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell10Block11 : fourCells 2 17513 10 11 = fast52Blocks10 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell10 : weightedShellBall 2 17513 10 = fast52Shells 10 := by
  apply shell_from_blocks 2 17513 10 fast52Blocks10 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast52Shell10Block0
  · exact fast52Shell10Block1
  · exact fast52Shell10Block2
  · exact fast52Shell10Block3
  · exact fast52Shell10Block4
  · exact fast52Shell10Block5
  · exact fast52Shell10Block6
  · exact fast52Shell10Block7
  · exact fast52Shell10Block8
  · exact fast52Shell10Block9
  · exact fast52Shell10Block10
  · exact fast52Shell10Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell11 : weightedShellBall 2 17513 11 = fast52Shells 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell12 : weightedShellBall 2 17513 12 = fast52Shells 12 := by decide +kernel

private def fast52Blocks13 : Fin 12 → Ball := ![⟨70925421236576314171113410618228366570092964927,34300619795562849132067202021618318283635151082,100⟩,⟨438081714784520092287640087799603617046,898236127398714048188846739142238049708,232⟩,⟨6419892789932058737225454168087,-1329686942849067730639373199441,22213⟩,⟨95073702939946,56693749586103,106532⟩,⟨0,0,63823266⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell13Block0 : fourCells 2 17513 13 0 = fast52Blocks13 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell13Block1 : fourCells 2 17513 13 1 = fast52Blocks13 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell13Block2 : fourCells 2 17513 13 2 = fast52Blocks13 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell13Block3 : fourCells 2 17513 13 3 = fast52Blocks13 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell13Block4 : fourCells 2 17513 13 4 = fast52Blocks13 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell13Block5 : fourCells 2 17513 13 5 = fast52Blocks13 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell13Block6 : fourCells 2 17513 13 6 = fast52Blocks13 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell13Block7 : fourCells 2 17513 13 7 = fast52Blocks13 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell13Block8 : fourCells 2 17513 13 8 = fast52Blocks13 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell13Block9 : fourCells 2 17513 13 9 = fast52Blocks13 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell13Block10 : fourCells 2 17513 13 10 = fast52Blocks13 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell13Block11 : fourCells 2 17513 13 11 = fast52Blocks13 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell13 : weightedShellBall 2 17513 13 = fast52Shells 13 := by
  apply shell_from_blocks 2 17513 13 fast52Blocks13 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast52Shell13Block0
  · exact fast52Shell13Block1
  · exact fast52Shell13Block2
  · exact fast52Shell13Block3
  · exact fast52Shell13Block4
  · exact fast52Shell13Block5
  · exact fast52Shell13Block6
  · exact fast52Shell13Block7
  · exact fast52Shell13Block8
  · exact fast52Shell13Block9
  · exact fast52Shell13Block10
  · exact fast52Shell13Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell14 : weightedShellBall 2 17513 14 = fast52Shells 14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell15 : weightedShellBall 2 17513 15 = fast52Shells 15 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast52Blocks16 : Fin 12 → Ball := ![⟨4856336727427042798347765267159051471412288,1860433822469419799705505164303824659139888,120⟩,⟨287118199869688776372623759458983,512129805737936603018744002709786,320⟩,⟨33480779419607795783781,-8440935912682488751027,62908⟩,⟨0,0,296580⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell16Block0 : fourCells 2 17513 16 0 = fast52Blocks16 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell16Block1 : fourCells 2 17513 16 1 = fast52Blocks16 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell16Block2 : fourCells 2 17513 16 2 = fast52Blocks16 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell16Block3 : fourCells 2 17513 16 3 = fast52Blocks16 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell16Block4 : fourCells 2 17513 16 4 = fast52Blocks16 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell16Block5 : fourCells 2 17513 16 5 = fast52Blocks16 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell16Block6 : fourCells 2 17513 16 6 = fast52Blocks16 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell16Block7 : fourCells 2 17513 16 7 = fast52Blocks16 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell16Block8 : fourCells 2 17513 16 8 = fast52Blocks16 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell16Block9 : fourCells 2 17513 16 9 = fast52Blocks16 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell16Block10 : fourCells 2 17513 16 10 = fast52Blocks16 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell16Block11 : fourCells 2 17513 16 11 = fast52Blocks16 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell16 : weightedShellBall 2 17513 16 = fast52Shells 16 := by
  apply shell_from_blocks 2 17513 16 fast52Blocks16 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast52Shell16Block0
  · exact fast52Shell16Block1
  · exact fast52Shell16Block2
  · exact fast52Shell16Block3
  · exact fast52Shell16Block4
  · exact fast52Shell16Block5
  · exact fast52Shell16Block6
  · exact fast52Shell16Block7
  · exact fast52Shell16Block8
  · exact fast52Shell16Block9
  · exact fast52Shell16Block10
  · exact fast52Shell16Block11

private def fast52Blocks17 : Fin 12 → Ball := ![⟨199252292520900200668056474246487621316559,71400163964359348240270993117394411716721,127⟩,⟨2487512847056309589106838841342,4289251175072166315355429328600,361⟩,⟨58594978522748208599,-15450862344057315347,89723⟩,⟨0,0,420482⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell17Block0 : fourCells 2 17513 17 0 = fast52Blocks17 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell17Block1 : fourCells 2 17513 17 1 = fast52Blocks17 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell17Block2 : fourCells 2 17513 17 2 = fast52Blocks17 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell17Block3 : fourCells 2 17513 17 3 = fast52Blocks17 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell17Block4 : fourCells 2 17513 17 4 = fast52Blocks17 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell17Block5 : fourCells 2 17513 17 5 = fast52Blocks17 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell17Block6 : fourCells 2 17513 17 6 = fast52Blocks17 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell17Block7 : fourCells 2 17513 17 7 = fast52Blocks17 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell17Block8 : fourCells 2 17513 17 8 = fast52Blocks17 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell17Block9 : fourCells 2 17513 17 9 = fast52Blocks17 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell17Block10 : fourCells 2 17513 17 10 = fast52Blocks17 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell17Block11 : fourCells 2 17513 17 11 = fast52Blocks17 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell17 : weightedShellBall 2 17513 17 = fast52Shells 17 := by
  apply shell_from_blocks 2 17513 17 fast52Blocks17 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast52Shell17Block0
  · exact fast52Shell17Block1
  · exact fast52Shell17Block2
  · exact fast52Shell17Block3
  · exact fast52Shell17Block4
  · exact fast52Shell17Block5
  · exact fast52Shell17Block6
  · exact fast52Shell17Block7
  · exact fast52Shell17Block8
  · exact fast52Shell17Block9
  · exact fast52Shell17Block10
  · exact fast52Shell17Block11

private def fast52Blocks18 : Fin 12 → Ball := ![⟨8189104139463690233938706240556351325500,2756545980105537728045909466440615969446,138⟩,⟨21548081903990713395696307457,36072183781492704685124256817,410⟩,⟨102932447516138870,-28205231158336498,128362⟩,⟨0,0,391463⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell18Block0 : fourCells 2 17513 18 0 = fast52Blocks18 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell18Block1 : fourCells 2 17513 18 1 = fast52Blocks18 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell18Block2 : fourCells 2 17513 18 2 = fast52Blocks18 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell18Block3 : fourCells 2 17513 18 3 = fast52Blocks18 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell18Block4 : fourCells 2 17513 18 4 = fast52Blocks18 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell18Block5 : fourCells 2 17513 18 5 = fast52Blocks18 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell18Block6 : fourCells 2 17513 18 6 = fast52Blocks18 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell18Block7 : fourCells 2 17513 18 7 = fast52Blocks18 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell18Block8 : fourCells 2 17513 18 8 = fast52Blocks18 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell18Block9 : fourCells 2 17513 18 9 = fast52Blocks18 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell18Block10 : fourCells 2 17513 18 10 = fast52Blocks18 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell18Block11 : fourCells 2 17513 18 11 = fast52Blocks18 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell18 : weightedShellBall 2 17513 18 = fast52Shells 18 := by
  apply shell_from_blocks 2 17513 18 fast52Blocks18 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast52Shell18Block0
  · exact fast52Shell18Block1
  · exact fast52Shell18Block2
  · exact fast52Shell18Block3
  · exact fast52Shell18Block4
  · exact fast52Shell18Block5
  · exact fast52Shell18Block6
  · exact fast52Shell18Block7
  · exact fast52Shell18Block8
  · exact fast52Shell18Block9
  · exact fast52Shell18Block10
  · exact fast52Shell18Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell19 : weightedShellBall 2 17513 19 = fast52Shells 19 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast52Blocks20 : Fin 12 → Ball := ![⟨13903803272433585341064777992288262503,4174459924642170669314082696759272330,165⟩,⟨1618325630138633588981438,2578802206242891480461505,537⟩,⟨320748126556,-93548308580,264948⟩,⟨0,0,172813⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell20Block0 : fourCells 2 17513 20 0 = fast52Blocks20 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell20Block1 : fourCells 2 17513 20 1 = fast52Blocks20 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell20Block2 : fourCells 2 17513 20 2 = fast52Blocks20 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell20Block3 : fourCells 2 17513 20 3 = fast52Blocks20 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell20Block4 : fourCells 2 17513 20 4 = fast52Blocks20 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell20Block5 : fourCells 2 17513 20 5 = fast52Blocks20 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell20Block6 : fourCells 2 17513 20 6 = fast52Blocks20 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell20Block7 : fourCells 2 17513 20 7 = fast52Blocks20 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell20Block8 : fourCells 2 17513 20 8 = fast52Blocks20 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell20Block9 : fourCells 2 17513 20 9 = fast52Blocks20 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell20Block10 : fourCells 2 17513 20 10 = fast52Blocks20 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell20Block11 : fourCells 2 17513 20 11 = fast52Blocks20 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell20 : weightedShellBall 2 17513 20 = fast52Shells 20 := by
  apply shell_from_blocks 2 17513 20 fast52Blocks20 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast52Shell20Block0
  · exact fast52Shell20Block1
  · exact fast52Shell20Block2
  · exact fast52Shell20Block3
  · exact fast52Shell20Block4
  · exact fast52Shell20Block5
  · exact fast52Shell20Block6
  · exact fast52Shell20Block7
  · exact fast52Shell20Block8
  · exact fast52Shell20Block9
  · exact fast52Shell20Block10
  · exact fast52Shell20Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell21 : weightedShellBall 2 17513 21 = fast52Shells 21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell22 : weightedShellBall 2 17513 22 = fast52Shells 22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell23 : weightedShellBall 2 17513 23 = fast52Shells 23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell24 : weightedShellBall 2 17513 24 = fast52Shells 24 := by decide +kernel

private def fast52Blocks25 : Fin 12 → Ball := ![⟨1697807352596480394025643581371,401457507497483861725056837664,291⟩,⟨79997639318618,116987761038220,1121⟩,⟨0,0,982503⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell25Block0 : fourCells 2 17513 25 0 = fast52Blocks25 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell25Block1 : fourCells 2 17513 25 1 = fast52Blocks25 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell25Block2 : fourCells 2 17513 25 2 = fast52Blocks25 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell25Block3 : fourCells 2 17513 25 3 = fast52Blocks25 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell25Block4 : fourCells 2 17513 25 4 = fast52Blocks25 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell25Block5 : fourCells 2 17513 25 5 = fast52Blocks25 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell25Block6 : fourCells 2 17513 25 6 = fast52Blocks25 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell25Block7 : fourCells 2 17513 25 7 = fast52Blocks25 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell25Block8 : fourCells 2 17513 25 8 = fast52Blocks25 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell25Block9 : fourCells 2 17513 25 9 = fast52Blocks25 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell25Block10 : fourCells 2 17513 25 10 = fast52Blocks25 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell25Block11 : fourCells 2 17513 25 11 = fast52Blocks25 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell25 : weightedShellBall 2 17513 25 = fast52Shells 25 := by
  apply shell_from_blocks 2 17513 25 fast52Blocks25 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast52Shell25Block0
  · exact fast52Shell25Block1
  · exact fast52Shell25Block2
  · exact fast52Shell25Block3
  · exact fast52Shell25Block4
  · exact fast52Shell25Block5
  · exact fast52Shell25Block6
  · exact fast52Shell25Block7
  · exact fast52Shell25Block8
  · exact fast52Shell25Block9
  · exact fast52Shell25Block10
  · exact fast52Shell25Block11

private def fast52Blocks26 : Fin 12 → Ball := ![⟨70641434304695971946722334847,16023329415955172498922826421,332⟩,⟨696413364000,1005365200946,1311⟩,⟨0,0,752548⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell26Block0 : fourCells 2 17513 26 0 = fast52Blocks26 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell26Block1 : fourCells 2 17513 26 1 = fast52Blocks26 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell26Block2 : fourCells 2 17513 26 2 = fast52Blocks26 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell26Block3 : fourCells 2 17513 26 3 = fast52Blocks26 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell26Block4 : fourCells 2 17513 26 4 = fast52Blocks26 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell26Block5 : fourCells 2 17513 26 5 = fast52Blocks26 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell26Block6 : fourCells 2 17513 26 6 = fast52Blocks26 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell26Block7 : fourCells 2 17513 26 7 = fast52Blocks26 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell26Block8 : fourCells 2 17513 26 8 = fast52Blocks26 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell26Block9 : fourCells 2 17513 26 9 = fast52Blocks26 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell26Block10 : fourCells 2 17513 26 10 = fast52Blocks26 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell26Block11 : fourCells 2 17513 26 11 = fast52Blocks26 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell26 : weightedShellBall 2 17513 26 = fast52Shells 26 := by
  apply shell_from_blocks 2 17513 26 fast52Blocks26 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast52Shell26Block0
  · exact fast52Shell26Block1
  · exact fast52Shell26Block2
  · exact fast52Shell26Block3
  · exact fast52Shell26Block4
  · exact fast52Shell26Block5
  · exact fast52Shell26Block6
  · exact fast52Shell26Block7
  · exact fast52Shell26Block8
  · exact fast52Shell26Block9
  · exact fast52Shell26Block10
  · exact fast52Shell26Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell27 : weightedShellBall 2 17513 27 = fast52Shells 27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell28 : weightedShellBall 2 17513 28 = fast52Shells 28 := by decide +kernel

private def fast52Blocks29 : Fin 12 → Ball := ![⟨5124740332100623981881040,1035893110637986422196332,510⟩,⟨461528,644599,2133⟩,⟨0,0,913840⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell29Block0 : fourCells 2 17513 29 0 = fast52Blocks29 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell29Block1 : fourCells 2 17513 29 1 = fast52Blocks29 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell29Block2 : fourCells 2 17513 29 2 = fast52Blocks29 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell29Block3 : fourCells 2 17513 29 3 = fast52Blocks29 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell29Block4 : fourCells 2 17513 29 4 = fast52Blocks29 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell29Block5 : fourCells 2 17513 29 5 = fast52Blocks29 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell29Block6 : fourCells 2 17513 29 6 = fast52Blocks29 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell29Block7 : fourCells 2 17513 29 7 = fast52Blocks29 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell29Block8 : fourCells 2 17513 29 8 = fast52Blocks29 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell29Block9 : fourCells 2 17513 29 9 = fast52Blocks29 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell29Block10 : fourCells 2 17513 29 10 = fast52Blocks29 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell29Block11 : fourCells 2 17513 29 11 = fast52Blocks29 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell29 : weightedShellBall 2 17513 29 = fast52Shells 29 := by
  apply shell_from_blocks 2 17513 29 fast52Blocks29 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast52Shell29Block0
  · exact fast52Shell29Block1
  · exact fast52Shell29Block2
  · exact fast52Shell29Block3
  · exact fast52Shell29Block4
  · exact fast52Shell29Block5
  · exact fast52Shell29Block6
  · exact fast52Shell29Block7
  · exact fast52Shell29Block8
  · exact fast52Shell29Block9
  · exact fast52Shell29Block10
  · exact fast52Shell29Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell30 : weightedShellBall 2 17513 30 = fast52Shells 30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell31 : weightedShellBall 2 17513 31 = fast52Shells 31 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast52Blocks32 : Fin 12 → Ball := ![⟨375303609225431791812,68417037661034381414,814⟩,⟨0,0,3528⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell32Block0 : fourCells 2 17513 32 0 = fast52Blocks32 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell32Block1 : fourCells 2 17513 32 1 = fast52Blocks32 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell32Block2 : fourCells 2 17513 32 2 = fast52Blocks32 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell32Block3 : fourCells 2 17513 32 3 = fast52Blocks32 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell32Block4 : fourCells 2 17513 32 4 = fast52Blocks32 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell32Block5 : fourCells 2 17513 32 5 = fast52Blocks32 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell32Block6 : fourCells 2 17513 32 6 = fast52Blocks32 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell32Block7 : fourCells 2 17513 32 7 = fast52Blocks32 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell32Block8 : fourCells 2 17513 32 8 = fast52Blocks32 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell32Block9 : fourCells 2 17513 32 9 = fast52Blocks32 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell32Block10 : fourCells 2 17513 32 10 = fast52Blocks32 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell32Block11 : fourCells 2 17513 32 11 = fast52Blocks32 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell32 : weightedShellBall 2 17513 32 = fast52Shells 32 := by
  apply shell_from_blocks 2 17513 32 fast52Blocks32 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast52Shell32Block0
  · exact fast52Shell32Block1
  · exact fast52Shell32Block2
  · exact fast52Shell32Block3
  · exact fast52Shell32Block4
  · exact fast52Shell32Block5
  · exact fast52Shell32Block6
  · exact fast52Shell32Block7
  · exact fast52Shell32Block8
  · exact fast52Shell32Block9
  · exact fast52Shell32Block10
  · exact fast52Shell32Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell33 : weightedShellBall 2 17513 33 = fast52Shells 33 := by decide +kernel

private def fast52Blocks34 : Fin 12 → Ball := ![⟨659927505787197001,112916613587568552,1133⟩,⟨0,0,4974⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell34Block0 : fourCells 2 17513 34 0 = fast52Blocks34 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell34Block1 : fourCells 2 17513 34 1 = fast52Blocks34 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell34Block2 : fourCells 2 17513 34 2 = fast52Blocks34 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell34Block3 : fourCells 2 17513 34 3 = fast52Blocks34 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell34Block4 : fourCells 2 17513 34 4 = fast52Blocks34 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell34Block5 : fourCells 2 17513 34 5 = fast52Blocks34 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell34Block6 : fourCells 2 17513 34 6 = fast52Blocks34 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell34Block7 : fourCells 2 17513 34 7 = fast52Blocks34 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell34Block8 : fourCells 2 17513 34 8 = fast52Blocks34 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell34Block9 : fourCells 2 17513 34 9 = fast52Blocks34 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell34Block10 : fourCells 2 17513 34 10 = fast52Blocks34 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell34Block11 : fourCells 2 17513 34 11 = fast52Blocks34 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell34 : weightedShellBall 2 17513 34 = fast52Shells 34 := by
  apply shell_from_blocks 2 17513 34 fast52Blocks34 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast52Shell34Block0
  · exact fast52Shell34Block1
  · exact fast52Shell34Block2
  · exact fast52Shell34Block3
  · exact fast52Shell34Block4
  · exact fast52Shell34Block5
  · exact fast52Shell34Block6
  · exact fast52Shell34Block7
  · exact fast52Shell34Block8
  · exact fast52Shell34Block9
  · exact fast52Shell34Block10
  · exact fast52Shell34Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell35 : weightedShellBall 2 17513 35 = fast52Shells 35 := by decide +kernel

private def fast52Blocks36 : Fin 12 → Ball := ![⟨1164146664003296,187668733471235,1583⟩,⟨0,0,4195⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell36Block0 : fourCells 2 17513 36 0 = fast52Blocks36 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell36Block1 : fourCells 2 17513 36 1 = fast52Blocks36 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell36Block2 : fourCells 2 17513 36 2 = fast52Blocks36 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell36Block3 : fourCells 2 17513 36 3 = fast52Blocks36 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell36Block4 : fourCells 2 17513 36 4 = fast52Blocks36 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell36Block5 : fourCells 2 17513 36 5 = fast52Blocks36 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell36Block6 : fourCells 2 17513 36 6 = fast52Blocks36 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell36Block7 : fourCells 2 17513 36 7 = fast52Blocks36 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell36Block8 : fourCells 2 17513 36 8 = fast52Blocks36 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell36Block9 : fourCells 2 17513 36 9 = fast52Blocks36 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell36Block10 : fourCells 2 17513 36 10 = fast52Blocks36 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell36Block11 : fourCells 2 17513 36 11 = fast52Blocks36 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell36 : weightedShellBall 2 17513 36 = fast52Shells 36 := by
  apply shell_from_blocks 2 17513 36 fast52Blocks36 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast52Shell36Block0
  · exact fast52Shell36Block1
  · exact fast52Shell36Block2
  · exact fast52Shell36Block3
  · exact fast52Shell36Block4
  · exact fast52Shell36Block5
  · exact fast52Shell36Block6
  · exact fast52Shell36Block7
  · exact fast52Shell36Block8
  · exact fast52Shell36Block9
  · exact fast52Shell36Block10
  · exact fast52Shell36Block11

private def fast52Blocks37 : Fin 12 → Ball := ![⟨48949187828065,7669159297706,1880⟩,⟨0,0,2541⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell37Block0 : fourCells 2 17513 37 0 = fast52Blocks37 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell37Block1 : fourCells 2 17513 37 1 = fast52Blocks37 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell37Block2 : fourCells 2 17513 37 2 = fast52Blocks37 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell37Block3 : fourCells 2 17513 37 3 = fast52Blocks37 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell37Block4 : fourCells 2 17513 37 4 = fast52Blocks37 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell37Block5 : fourCells 2 17513 37 5 = fast52Blocks37 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell37Block6 : fourCells 2 17513 37 6 = fast52Blocks37 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell37Block7 : fourCells 2 17513 37 7 = fast52Blocks37 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell37Block8 : fourCells 2 17513 37 8 = fast52Blocks37 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell37Block9 : fourCells 2 17513 37 9 = fast52Blocks37 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell37Block10 : fourCells 2 17513 37 10 = fast52Blocks37 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell37Block11 : fourCells 2 17513 37 11 = fast52Blocks37 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell37 : weightedShellBall 2 17513 37 = fast52Shells 37 := by
  apply shell_from_blocks 2 17513 37 fast52Blocks37 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast52Shell37Block0
  · exact fast52Shell37Block1
  · exact fast52Shell37Block2
  · exact fast52Shell37Block3
  · exact fast52Shell37Block4
  · exact fast52Shell37Block5
  · exact fast52Shell37Block6
  · exact fast52Shell37Block7
  · exact fast52Shell37Block8
  · exact fast52Shell37Block9
  · exact fast52Shell37Block10
  · exact fast52Shell37Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell38 : weightedShellBall 2 17513 38 = fast52Shells 38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell39 : weightedShellBall 2 17513 39 = fast52Shells 39 := by decide +kernel

private def fast52Blocks40 : Fin 12 → Ball := ![⟨3653505896,527903727,3185⟩,⟨0,0,1643⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell40Block0 : fourCells 2 17513 40 0 = fast52Blocks40 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell40Block1 : fourCells 2 17513 40 1 = fast52Blocks40 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell40Block2 : fourCells 2 17513 40 2 = fast52Blocks40 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell40Block3 : fourCells 2 17513 40 3 = fast52Blocks40 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell40Block4 : fourCells 2 17513 40 4 = fast52Blocks40 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell40Block5 : fourCells 2 17513 40 5 = fast52Blocks40 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell40Block6 : fourCells 2 17513 40 6 = fast52Blocks40 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell40Block7 : fourCells 2 17513 40 7 = fast52Blocks40 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell40Block8 : fourCells 2 17513 40 8 = fast52Blocks40 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell40Block9 : fourCells 2 17513 40 9 = fast52Blocks40 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell40Block10 : fourCells 2 17513 40 10 = fast52Blocks40 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell40Block11 : fourCells 2 17513 40 11 = fast52Blocks40 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell40 : weightedShellBall 2 17513 40 = fast52Shells 40 := by
  apply shell_from_blocks 2 17513 40 fast52Blocks40 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast52Shell40Block0
  · exact fast52Shell40Block1
  · exact fast52Shell40Block2
  · exact fast52Shell40Block3
  · exact fast52Shell40Block4
  · exact fast52Shell40Block5
  · exact fast52Shell40Block6
  · exact fast52Shell40Block7
  · exact fast52Shell40Block8
  · exact fast52Shell40Block9
  · exact fast52Shell40Block10
  · exact fast52Shell40Block11

private def fast52Blocks41 : Fin 12 → Ball := ![⟨154017831,21692126,3802⟩,⟨0,0,3131⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell41Block0 : fourCells 2 17513 41 0 = fast52Blocks41 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell41Block1 : fourCells 2 17513 41 1 = fast52Blocks41 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell41Block2 : fourCells 2 17513 41 2 = fast52Blocks41 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell41Block3 : fourCells 2 17513 41 3 = fast52Blocks41 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell41Block4 : fourCells 2 17513 41 4 = fast52Blocks41 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell41Block5 : fourCells 2 17513 41 5 = fast52Blocks41 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell41Block6 : fourCells 2 17513 41 6 = fast52Blocks41 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell41Block7 : fourCells 2 17513 41 7 = fast52Blocks41 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell41Block8 : fourCells 2 17513 41 8 = fast52Blocks41 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell41Block9 : fourCells 2 17513 41 9 = fast52Blocks41 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell41Block10 : fourCells 2 17513 41 10 = fast52Blocks41 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell41Block11 : fourCells 2 17513 41 11 = fast52Blocks41 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell41 : weightedShellBall 2 17513 41 = fast52Shells 41 := by
  apply shell_from_blocks 2 17513 41 fast52Blocks41 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast52Shell41Block0
  · exact fast52Shell41Block1
  · exact fast52Shell41Block2
  · exact fast52Shell41Block3
  · exact fast52Shell41Block4
  · exact fast52Shell41Block5
  · exact fast52Shell41Block6
  · exact fast52Shell41Block7
  · exact fast52Shell41Block8
  · exact fast52Shell41Block9
  · exact fast52Shell41Block10
  · exact fast52Shell41Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell42 : weightedShellBall 2 17513 42 = fast52Shells 42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell43 : weightedShellBall 2 17513 43 = fast52Shells 43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell44 : weightedShellBall 2 17513 44 = fast52Shells 44 := by decide +kernel

private def fast52Blocks45 : Fin 12 → Ball := ![⟨417,37,7835⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell45Block0 : fourCells 2 17513 45 0 = fast52Blocks45 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell45Block1 : fourCells 2 17513 45 1 = fast52Blocks45 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell45Block2 : fourCells 2 17513 45 2 = fast52Blocks45 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell45Block3 : fourCells 2 17513 45 3 = fast52Blocks45 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell45Block4 : fourCells 2 17513 45 4 = fast52Blocks45 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell45Block5 : fourCells 2 17513 45 5 = fast52Blocks45 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell45Block6 : fourCells 2 17513 45 6 = fast52Blocks45 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell45Block7 : fourCells 2 17513 45 7 = fast52Blocks45 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell45Block8 : fourCells 2 17513 45 8 = fast52Blocks45 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell45Block9 : fourCells 2 17513 45 9 = fast52Blocks45 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell45Block10 : fourCells 2 17513 45 10 = fast52Blocks45 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell45Block11 : fourCells 2 17513 45 11 = fast52Blocks45 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell45 : weightedShellBall 2 17513 45 = fast52Shells 45 := by
  apply shell_from_blocks 2 17513 45 fast52Blocks45 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast52Shell45Block0
  · exact fast52Shell45Block1
  · exact fast52Shell45Block2
  · exact fast52Shell45Block3
  · exact fast52Shell45Block4
  · exact fast52Shell45Block5
  · exact fast52Shell45Block6
  · exact fast52Shell45Block7
  · exact fast52Shell45Block8
  · exact fast52Shell45Block9
  · exact fast52Shell45Block10
  · exact fast52Shell45Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell46 : weightedShellBall 2 17513 46 = fast52Shells 46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell47 : weightedShellBall 2 17513 47 = fast52Shells 47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell48 : weightedShellBall 2 17513 48 = fast52Shells 48 := by decide +kernel

private def fast52Blocks49 : Fin 12 → Ball := ![⟨0,0,11252⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell49Block0 : fourCells 2 17513 49 0 = fast52Blocks49 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell49Block1 : fourCells 2 17513 49 1 = fast52Blocks49 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell49Block2 : fourCells 2 17513 49 2 = fast52Blocks49 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell49Block3 : fourCells 2 17513 49 3 = fast52Blocks49 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell49Block4 : fourCells 2 17513 49 4 = fast52Blocks49 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell49Block5 : fourCells 2 17513 49 5 = fast52Blocks49 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell49Block6 : fourCells 2 17513 49 6 = fast52Blocks49 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell49Block7 : fourCells 2 17513 49 7 = fast52Blocks49 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell49Block8 : fourCells 2 17513 49 8 = fast52Blocks49 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell49Block9 : fourCells 2 17513 49 9 = fast52Blocks49 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell49Block10 : fourCells 2 17513 49 10 = fast52Blocks49 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell49Block11 : fourCells 2 17513 49 11 = fast52Blocks49 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell49 : weightedShellBall 2 17513 49 = fast52Shells 49 := by
  apply shell_from_blocks 2 17513 49 fast52Blocks49 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast52Shell49Block0
  · exact fast52Shell49Block1
  · exact fast52Shell49Block2
  · exact fast52Shell49Block3
  · exact fast52Shell49Block4
  · exact fast52Shell49Block5
  · exact fast52Shell49Block6
  · exact fast52Shell49Block7
  · exact fast52Shell49Block8
  · exact fast52Shell49Block9
  · exact fast52Shell49Block10
  · exact fast52Shell49Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast52Blocks50 : Fin 12 → Ball := ![⟨0,0,12359⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell50Block0 : fourCells 2 17513 50 0 = fast52Blocks50 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell50Block1 : fourCells 2 17513 50 1 = fast52Blocks50 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell50Block2 : fourCells 2 17513 50 2 = fast52Blocks50 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell50Block3 : fourCells 2 17513 50 3 = fast52Blocks50 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell50Block4 : fourCells 2 17513 50 4 = fast52Blocks50 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell50Block5 : fourCells 2 17513 50 5 = fast52Blocks50 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell50Block6 : fourCells 2 17513 50 6 = fast52Blocks50 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell50Block7 : fourCells 2 17513 50 7 = fast52Blocks50 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell50Block8 : fourCells 2 17513 50 8 = fast52Blocks50 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell50Block9 : fourCells 2 17513 50 9 = fast52Blocks50 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell50Block10 : fourCells 2 17513 50 10 = fast52Blocks50 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell50Block11 : fourCells 2 17513 50 11 = fast52Blocks50 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell50 : weightedShellBall 2 17513 50 = fast52Shells 50 := by
  apply shell_from_blocks 2 17513 50 fast52Blocks50 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast52Shell50Block0
  · exact fast52Shell50Block1
  · exact fast52Shell50Block2
  · exact fast52Shell50Block3
  · exact fast52Shell50Block4
  · exact fast52Shell50Block5
  · exact fast52Shell50Block6
  · exact fast52Shell50Block7
  · exact fast52Shell50Block8
  · exact fast52Shell50Block9
  · exact fast52Shell50Block10
  · exact fast52Shell50Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell51 : weightedShellBall 2 17513 51 = fast52Shells 51 := by decide +kernel

private def fast52Blocks52 : Fin 12 → Ball := ![⟨0,0,10347⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell52Block0 : fourCells 2 17513 52 0 = fast52Blocks52 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell52Block1 : fourCells 2 17513 52 1 = fast52Blocks52 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell52Block2 : fourCells 2 17513 52 2 = fast52Blocks52 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell52Block3 : fourCells 2 17513 52 3 = fast52Blocks52 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell52Block4 : fourCells 2 17513 52 4 = fast52Blocks52 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell52Block5 : fourCells 2 17513 52 5 = fast52Blocks52 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell52Block6 : fourCells 2 17513 52 6 = fast52Blocks52 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell52Block7 : fourCells 2 17513 52 7 = fast52Blocks52 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell52Block8 : fourCells 2 17513 52 8 = fast52Blocks52 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell52Block9 : fourCells 2 17513 52 9 = fast52Blocks52 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell52Block10 : fourCells 2 17513 52 10 = fast52Blocks52 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell52Block11 : fourCells 2 17513 52 11 = fast52Blocks52 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell52 : weightedShellBall 2 17513 52 = fast52Shells 52 := by
  apply shell_from_blocks 2 17513 52 fast52Blocks52 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast52Shell52Block0
  · exact fast52Shell52Block1
  · exact fast52Shell52Block2
  · exact fast52Shell52Block3
  · exact fast52Shell52Block4
  · exact fast52Shell52Block5
  · exact fast52Shell52Block6
  · exact fast52Shell52Block7
  · exact fast52Shell52Block8
  · exact fast52Shell52Block9
  · exact fast52Shell52Block10
  · exact fast52Shell52Block11

private def fast52Blocks53 : Fin 12 → Ball := ![⟨0,0,12447⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell53Block0 : fourCells 2 17513 53 0 = fast52Blocks53 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell53Block1 : fourCells 2 17513 53 1 = fast52Blocks53 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell53Block2 : fourCells 2 17513 53 2 = fast52Blocks53 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell53Block3 : fourCells 2 17513 53 3 = fast52Blocks53 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell53Block4 : fourCells 2 17513 53 4 = fast52Blocks53 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell53Block5 : fourCells 2 17513 53 5 = fast52Blocks53 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell53Block6 : fourCells 2 17513 53 6 = fast52Blocks53 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell53Block7 : fourCells 2 17513 53 7 = fast52Blocks53 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell53Block8 : fourCells 2 17513 53 8 = fast52Blocks53 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell53Block9 : fourCells 2 17513 53 9 = fast52Blocks53 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell53Block10 : fourCells 2 17513 53 10 = fast52Blocks53 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell53Block11 : fourCells 2 17513 53 11 = fast52Blocks53 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell53 : weightedShellBall 2 17513 53 = fast52Shells 53 := by
  apply shell_from_blocks 2 17513 53 fast52Blocks53 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast52Shell53Block0
  · exact fast52Shell53Block1
  · exact fast52Shell53Block2
  · exact fast52Shell53Block3
  · exact fast52Shell53Block4
  · exact fast52Shell53Block5
  · exact fast52Shell53Block6
  · exact fast52Shell53Block7
  · exact fast52Shell53Block8
  · exact fast52Shell53Block9
  · exact fast52Shell53Block10
  · exact fast52Shell53Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell54 : weightedShellBall 2 17513 54 = fast52Shells 54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell55 : weightedShellBall 2 17513 55 = fast52Shells 55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell56 : weightedShellBall 2 17513 56 = fast52Shells 56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell57 : weightedShellBall 2 17513 57 = fast52Shells 57 := by decide +kernel

private def fast52Blocks58 : Fin 12 → Ball := ![⟨0,0,14684⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell58Block0 : fourCells 2 17513 58 0 = fast52Blocks58 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell58Block1 : fourCells 2 17513 58 1 = fast52Blocks58 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell58Block2 : fourCells 2 17513 58 2 = fast52Blocks58 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell58Block3 : fourCells 2 17513 58 3 = fast52Blocks58 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell58Block4 : fourCells 2 17513 58 4 = fast52Blocks58 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell58Block5 : fourCells 2 17513 58 5 = fast52Blocks58 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell58Block6 : fourCells 2 17513 58 6 = fast52Blocks58 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell58Block7 : fourCells 2 17513 58 7 = fast52Blocks58 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell58Block8 : fourCells 2 17513 58 8 = fast52Blocks58 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell58Block9 : fourCells 2 17513 58 9 = fast52Blocks58 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell58Block10 : fourCells 2 17513 58 10 = fast52Blocks58 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell58Block11 : fourCells 2 17513 58 11 = fast52Blocks58 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell58 : weightedShellBall 2 17513 58 = fast52Shells 58 := by
  apply shell_from_blocks 2 17513 58 fast52Blocks58 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast52Shell58Block0
  · exact fast52Shell58Block1
  · exact fast52Shell58Block2
  · exact fast52Shell58Block3
  · exact fast52Shell58Block4
  · exact fast52Shell58Block5
  · exact fast52Shell58Block6
  · exact fast52Shell58Block7
  · exact fast52Shell58Block8
  · exact fast52Shell58Block9
  · exact fast52Shell58Block10
  · exact fast52Shell58Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell59 : weightedShellBall 2 17513 59 = fast52Shells 59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shell60 : weightedShellBall 2 17513 60 = fast52Shells 60 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast52Shells_correct : ∀ n : Fin 61, weightedShellBall 2 17513 n.val = fast52Shells n := by
  intro n
  fin_cases n
  · exact fast52Shell0
  · exact fast52Shell1
  · exact fast52Shell2
  · exact fast52Shell3
  · exact fast52Shell4
  · exact fast52Shell5
  · exact fast52Shell6
  · exact fast52Shell7
  · exact fast52Shell8
  · exact fast52Shell9
  · exact fast52Shell10
  · exact fast52Shell11
  · exact fast52Shell12
  · exact fast52Shell13
  · exact fast52Shell14
  · exact fast52Shell15
  · exact fast52Shell16
  · exact fast52Shell17
  · exact fast52Shell18
  · exact fast52Shell19
  · exact fast52Shell20
  · exact fast52Shell21
  · exact fast52Shell22
  · exact fast52Shell23
  · exact fast52Shell24
  · exact fast52Shell25
  · exact fast52Shell26
  · exact fast52Shell27
  · exact fast52Shell28
  · exact fast52Shell29
  · exact fast52Shell30
  · exact fast52Shell31
  · exact fast52Shell32
  · exact fast52Shell33
  · exact fast52Shell34
  · exact fast52Shell35
  · exact fast52Shell36
  · exact fast52Shell37
  · exact fast52Shell38
  · exact fast52Shell39
  · exact fast52Shell40
  · exact fast52Shell41
  · exact fast52Shell42
  · exact fast52Shell43
  · exact fast52Shell44
  · exact fast52Shell45
  · exact fast52Shell46
  · exact fast52Shell47
  · exact fast52Shell48
  · exact fast52Shell49
  · exact fast52Shell50
  · exact fast52Shell51
  · exact fast52Shell52
  · exact fast52Shell53
  · exact fast52Shell54
  · exact fast52Shell55
  · exact fast52Shell56
  · exact fast52Shell57
  · exact fast52Shell58
  · exact fast52Shell59
  · exact fast52Shell60

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private def endpointCert52 : endpointGuard 2 6 false := by
  have h := endpointSum_eq_table 2 17513 fast52Shells fast52Shells_correct
  unfold endpointGuard
  rw [show endpointMilli 2 6 false = 17513 by decide, h]
  decide +kernel

end A263979EndpointRuntime
namespace A263979EndpointRuntime

def fast53Shells : Fin 61 → Ball := ![⟨0,0,0⟩,⟨-3173384291948988593263068353844646280742816155212778661902182864,16172105440095818152142250582980261862609612349610376199016894324,93587057971260⟩,⟨675457866939432231672991287634971115089745096111363058113192960,-46983742910240250190797864200252033947727903948615441237110694912,68136784502016⟩,⟨0,0,0⟩,⟨1883699562112663661908784664988135576958296422057972046151630848,5019303051825624639081185332886605912933225617654158283294736384,46919611662336⟩,⟨614810181459404239297040108351111869701083387951588573270951104,1070491203558725858744900996849641398900934321705689937011315344,313627840313760⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-630733780145166359112132297150797732264700092389442590867456,-548554217801295482556535294538515108281887253207245064765440,33414625361920⟩,⟨53388314656533014794419723856217954883912722360930702382852,39963161574227817059870953413697098606550964531636965351920,94405942389276⟩,⟨-6234075799560101619003278681481883854165483985290424294400,-4100325369600811336734326656081474609273172474869585843200,249539852455936⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1960700224258451282477353788310257653365273535093824824,948279796172239056376216810222797451565099197832098448,1769026641443992⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨325898528450735788186999890402228252402002534858752,124856996043882045304576344587817305112872285634560,24160533217280⟩,⟨-37694094533416362653723260754490280634867014681336,-13508098092087984432969908684316126561348919020264,96637194424792⟩,⟨-1114105774068514411185943094452587063092074394880,-375042295454772311629145367607048541279043866112,70792906984704⟩,⟨0,0,0⟩,⟨5354614758648476282656005265497155820264587264,1607754897979121191757209348762845886078713856,168802571943936⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨2094344289257332045318791601295123203524,495249580197597213883149998326442767320,1213773083242020⟩,⟨-124984364368394292222152780530877528576,-28351353455281739091836447590991216128,1334436078746624⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-3555319107913138913476220683978784,-718698118506822952686985622128304,635847496803800⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-1611910860442883259800376836096,-293864670299298848784865296384,18648747999232⟩,⟨0,0,0⟩,⟨7990066164255884089064785920,1367215001787080490513989632,73940684048896⟩,⟨0,0,0⟩,⟨10136346499919353209569280,1634144638400589912440832,50309793349632⟩,⟨-401400404640897430043992,-62893373872563154917976,36253839625112⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-90050774512057712640,-13012393358545387520,118999710957568⟩,⟨-1407760067246260000,-198282513040102792,63378566112848⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨20836742979528,1848823717608,391500914255640⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,622968654342608⟩,⟨0,0,976194508035840⟩,⟨0,0,0⟩,⟨0,0,1171750029492224⟩,⟨0,0,2164089647649536⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,652022488634880⟩,⟨0,0,0⟩,⟨0,0,0⟩]

end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell0 : weightedShellBall 2 17514 0 = fast53Shells 0 := by decide +kernel

private def fast53Blocks1 : Fin 12 → Ball := ![⟨8924667144244804398775113805622549573151553743067918124092266622,-3294471510320012960259936343018127424278022876545496665238154036,3179⟩,⟨-16373840094487482157736503225962590025845763525350423834584022704,-7883901908526548416960717039035130925769124635361819297083027822,6193⟩,⟨8800610390982209512526458633418307339291201720843551431966148133,5476449755639126772720503867157298836022835276935017565448251105,11255⟩,⟨-4654846486671544065136954428395291528243711623846868309335543620,8804197312130297178354658139855245958320420737373328776278989007,7713⟩,⟨2472327775549438648027783174842737933758467542884064429669692234,895133898813340668011990338260460609641904072774796818122249608,95143⟩,⟨37235650357562725520128665387393004376824872805973184592017789,45934757176463432081072870457823754909722996056332674353004927,457566⟩,⟨499526716657007716797431530805730498768678320746069670423134,-315945415144689858732930853399610267532707466214462343432268,11270864⟩,⟨20321027116541014049032204978395004191011269388933737188,526772337019169751795397126882478550986909897397154558,61188042⟩,⟨79665450363347252349232111471562284840127036708544,-339783072422285758224282265466070180132123429263922,2746439040⟩,⟨31458810373055739289380974852769449155656,-23723116276427257833628230221584243713232,16605746748⟩,⟨-863418810581799118046966128692,-2150286978628939907549507834344,4344516906504⟩,⟨0,0,19032822360568⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell1Block0 : fourCells 2 17514 1 0 = fast53Blocks1 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell1Block1 : fourCells 2 17514 1 1 = fast53Blocks1 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell1Block2 : fourCells 2 17514 1 2 = fast53Blocks1 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell1Block3 : fourCells 2 17514 1 3 = fast53Blocks1 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell1Block4 : fourCells 2 17514 1 4 = fast53Blocks1 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell1Block5 : fourCells 2 17514 1 5 = fast53Blocks1 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell1Block6 : fourCells 2 17514 1 6 = fast53Blocks1 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell1Block7 : fourCells 2 17514 1 7 = fast53Blocks1 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell1Block8 : fourCells 2 17514 1 8 = fast53Blocks1 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell1Block9 : fourCells 2 17514 1 9 = fast53Blocks1 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell1Block10 : fourCells 2 17514 1 10 = fast53Blocks1 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell1Block11 : fourCells 2 17514 1 11 = fast53Blocks1 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell1 : weightedShellBall 2 17514 1 = fast53Shells 1 := by
  apply shell_from_blocks 2 17514 1 fast53Blocks1 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast53Shell1Block0
  · exact fast53Shell1Block1
  · exact fast53Shell1Block2
  · exact fast53Shell1Block3
  · exact fast53Shell1Block4
  · exact fast53Shell1Block5
  · exact fast53Shell1Block6
  · exact fast53Shell1Block7
  · exact fast53Shell1Block8
  · exact fast53Shell1Block9
  · exact fast53Shell1Block10
  · exact fast53Shell1Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast53Blocks2 : Fin 12 → Ball := ![⟨63484106424993614822138846545486852040678803191226469196366921,95316717716424598865278877324630828726575115878215048091816938,141⟩,⟨-87069108660827815911165830397199003355341139864209885379953366,67276186890689965745020422848367445250821597478788438311159687,145⟩,⟨20775488334980033576739090797784349545283502105277945647719922,20305980883909771781785639663929682345533416864495264767429312,1126⟩,⟨164537610349849985291918385776872990630150825684759561753781,632254444194438037980092274064800491231951640875652996309788,5355⟩,⟨6468795781138294535689709348329928219177338948576858759176,-894290286851536108149773920739758970130271697145520511969,138148⟩,⟨201988667435367491487836764796566097521694134095748347,98197107890089866374165220942638507185581350478429964,665248⟩,⟨2354642119746377177232503654715712356155631969174,-3053476242496878203272235647354866832611403150187,33624421⟩,⟨424876464494486445225452167641729618609,-94800799432578280262023968956627386203,174524915⟩,⟨1145544150935169190712262776,-25575590717086177973761633678,39797901328⟩,⟨0,0,226152453634⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell2Block0 : fourCells 2 17514 2 0 = fast53Blocks2 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell2Block1 : fourCells 2 17514 2 1 = fast53Blocks2 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell2Block2 : fourCells 2 17514 2 2 = fast53Blocks2 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell2Block3 : fourCells 2 17514 2 3 = fast53Blocks2 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell2Block4 : fourCells 2 17514 2 4 = fast53Blocks2 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell2Block5 : fourCells 2 17514 2 5 = fast53Blocks2 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell2Block6 : fourCells 2 17514 2 6 = fast53Blocks2 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell2Block7 : fourCells 2 17514 2 7 = fast53Blocks2 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell2Block8 : fourCells 2 17514 2 8 = fast53Blocks2 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell2Block9 : fourCells 2 17514 2 9 = fast53Blocks2 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell2Block10 : fourCells 2 17514 2 10 = fast53Blocks2 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell2Block11 : fourCells 2 17514 2 11 = fast53Blocks2 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell2 : weightedShellBall 2 17514 2 = fast53Shells 2 := by
  apply shell_from_blocks 2 17514 2 fast53Blocks2 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast53Shell2Block0
  · exact fast53Shell2Block1
  · exact fast53Shell2Block2
  · exact fast53Shell2Block3
  · exact fast53Shell2Block4
  · exact fast53Shell2Block5
  · exact fast53Shell2Block6
  · exact fast53Shell2Block7
  · exact fast53Shell2Block8
  · exact fast53Shell2Block9
  · exact fast53Shell2Block10
  · exact fast53Shell2Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell3 : weightedShellBall 2 17514 3 = fast53Shells 3 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast53Blocks4 : Fin 12 → Ball := ![⟨116138141815024633956316514239970663486353716053273486949397,299221712266597169794254176778417961819352866130482978531300,76⟩,⟨-1235400267171293938573378653847040181667390400833804483053,7111654543617197232719336950641409192017452177422044650611,126⟩,⟨69153970944201765595412161703328296956460441349239334309,20577312977898562535656150496007013569403922859778272677,1573⟩,⟨1582767821889597574718336330882697520400726250347517,1911106530700181094436959909634757444164351541300962,7735⟩,⟨37643035359015848669003522552802898736194919649,-19948689521249889791844441527246326858187038533,411679⟩,⟨4706960322344886474640129316276826938,988801219064222258254815533148121436,1899480⟩,⟨128442465772331556626500240,-252012374853493766994555327,485796352⟩,⟨0,0,2375628808⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell4Block0 : fourCells 2 17514 4 0 = fast53Blocks4 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell4Block1 : fourCells 2 17514 4 1 = fast53Blocks4 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell4Block2 : fourCells 2 17514 4 2 = fast53Blocks4 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell4Block3 : fourCells 2 17514 4 3 = fast53Blocks4 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell4Block4 : fourCells 2 17514 4 4 = fast53Blocks4 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell4Block5 : fourCells 2 17514 4 5 = fast53Blocks4 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell4Block6 : fourCells 2 17514 4 6 = fast53Blocks4 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell4Block7 : fourCells 2 17514 4 7 = fast53Blocks4 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell4Block8 : fourCells 2 17514 4 8 = fast53Blocks4 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell4Block9 : fourCells 2 17514 4 9 = fast53Blocks4 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell4Block10 : fourCells 2 17514 4 10 = fast53Blocks4 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell4Block11 : fourCells 2 17514 4 11 = fast53Blocks4 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell4 : weightedShellBall 2 17514 4 = fast53Shells 4 := by
  apply shell_from_blocks 2 17514 4 fast53Blocks4 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast53Shell4Block0
  · exact fast53Shell4Block1
  · exact fast53Shell4Block2
  · exact fast53Shell4Block3
  · exact fast53Shell4Block4
  · exact fast53Shell4Block5
  · exact fast53Shell4Block6
  · exact fast53Shell4Block7
  · exact fast53Shell4Block8
  · exact fast53Shell4Block9
  · exact fast53Shell4Block10
  · exact fast53Shell4Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast53Blocks5 : Fin 12 → Ball := ![⟨6539175148836413585854211013909223987706223915291696389508,11329164655654874267527921869695736785884086572888202670860,78⟩,⟨-421682615516465760985171067683324963336243850036022072,56115404961978591676677886997861002251155230204829542041,131⟩,⟨110881696713694770948211182396147345468546936122232275,17348002227288562872508410252984731793336742573303218,1978⟩,⟨114851427034434403403962214434011636506504778026,114071650693537472831467541900230155667531680689,9726⟩,⟨100663291784518794370035925801941061581442,-63319971313179156599757345750721289250590,770944⟩,⟨24631689474328648247538768175,3914424070895514535308334409,3499566⟩,⟨1152252779902942,-2482680447174321,2048278576⟩,⟨0,0,1283053741⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell5Block0 : fourCells 2 17514 5 0 = fast53Blocks5 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell5Block1 : fourCells 2 17514 5 1 = fast53Blocks5 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell5Block2 : fourCells 2 17514 5 2 = fast53Blocks5 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell5Block3 : fourCells 2 17514 5 3 = fast53Blocks5 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell5Block4 : fourCells 2 17514 5 4 = fast53Blocks5 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell5Block5 : fourCells 2 17514 5 5 = fast53Blocks5 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell5Block6 : fourCells 2 17514 5 6 = fast53Blocks5 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell5Block7 : fourCells 2 17514 5 7 = fast53Blocks5 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell5Block8 : fourCells 2 17514 5 8 = fast53Blocks5 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell5Block9 : fourCells 2 17514 5 9 = fast53Blocks5 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell5Block10 : fourCells 2 17514 5 10 = fast53Blocks5 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell5Block11 : fourCells 2 17514 5 11 = fast53Blocks5 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell5 : weightedShellBall 2 17514 5 = fast53Shells 5 := by
  apply shell_from_blocks 2 17514 5 fast53Blocks5 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast53Shell5Block0
  · exact fast53Shell5Block1
  · exact fast53Shell5Block2
  · exact fast53Shell5Block3
  · exact fast53Shell5Block4
  · exact fast53Shell5Block5
  · exact fast53Shell5Block6
  · exact fast53Shell5Block7
  · exact fast53Shell5Block8
  · exact fast53Shell5Block9
  · exact fast53Shell5Block10
  · exact fast53Shell5Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell6 : weightedShellBall 2 17514 6 = fast53Shells 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell7 : weightedShellBall 2 17514 7 = fast53Shells 7 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast53Blocks8 : Fin 12 → Ball := ![⟨601507422769261869812063319920071311061931458699519982,523115610340519663419775339672398586396974583806714685,83⟩,⟨7183375184806693461618646663312756725842710919292,26458361460616274928233766008636637001420480427165,154⟩,⟨469824829868097939575236934435618479836027792,-28564635503397416895385371381216441103683466,4460⟩,⟨42824091031683951507617963734312828,31463861596395200908840440330348849,21871⟩,⟨2444012127506825306392987,-1947657608933479382752293,5944207⟩,⟨0,0,25895895⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell8Block0 : fourCells 2 17514 8 0 = fast53Blocks8 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell8Block1 : fourCells 2 17514 8 1 = fast53Blocks8 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell8Block2 : fourCells 2 17514 8 2 = fast53Blocks8 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell8Block3 : fourCells 2 17514 8 3 = fast53Blocks8 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell8Block4 : fourCells 2 17514 8 4 = fast53Blocks8 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell8Block5 : fourCells 2 17514 8 5 = fast53Blocks8 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell8Block6 : fourCells 2 17514 8 6 = fast53Blocks8 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell8Block7 : fourCells 2 17514 8 7 = fast53Blocks8 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell8Block8 : fourCells 2 17514 8 8 = fast53Blocks8 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell8Block9 : fourCells 2 17514 8 9 = fast53Blocks8 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell8Block10 : fourCells 2 17514 8 10 = fast53Blocks8 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell8Block11 : fourCells 2 17514 8 11 = fast53Blocks8 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell8 : weightedShellBall 2 17514 8 = fast53Shells 8 := by
  apply shell_from_blocks 2 17514 8 fast53Blocks8 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast53Shell8Block0
  · exact fast53Shell8Block1
  · exact fast53Shell8Block2
  · exact fast53Shell8Block3
  · exact fast53Shell8Block4
  · exact fast53Shell8Block5
  · exact fast53Shell8Block6
  · exact fast53Shell8Block7
  · exact fast53Shell8Block8
  · exact fast53Shell8Block9
  · exact fast53Shell8Block10
  · exact fast53Shell8Block11

private def fast53Blocks9 : Fin 12 → Ball := ![⟨25114814160146913843634967363410363437915394002095761,18799225422362331798554985906306963384545235782090630,84⟩,⟨69079422094431072108746555867813567527083713568,209309995958413707117117947310335938295359006172,174⟩,⟨777998634062232116166704034017288584858750,-79534405001114638053911165833997880030485,6034⟩,⟨3125522965242635733001739703602,2166608284966828259203458179415,29497⟩,⟨7429498441943872112,-6173676213950190952,12138498⟩,⟨0,0,32236072⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell9Block0 : fourCells 2 17514 9 0 = fast53Blocks9 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell9Block1 : fourCells 2 17514 9 1 = fast53Blocks9 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell9Block2 : fourCells 2 17514 9 2 = fast53Blocks9 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell9Block3 : fourCells 2 17514 9 3 = fast53Blocks9 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell9Block4 : fourCells 2 17514 9 4 = fast53Blocks9 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell9Block5 : fourCells 2 17514 9 5 = fast53Blocks9 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell9Block6 : fourCells 2 17514 9 6 = fast53Blocks9 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell9Block7 : fourCells 2 17514 9 7 = fast53Blocks9 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell9Block8 : fourCells 2 17514 9 8 = fast53Blocks9 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell9Block9 : fourCells 2 17514 9 9 = fast53Blocks9 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell9Block10 : fourCells 2 17514 9 10 = fast53Blocks9 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell9Block11 : fourCells 2 17514 9 11 = fast53Blocks9 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell9 : weightedShellBall 2 17514 9 = fast53Shells 9 := by
  apply shell_from_blocks 2 17514 9 fast53Blocks9 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast53Shell9Block0
  · exact fast53Shell9Block1
  · exact fast53Shell9Block2
  · exact fast53Shell9Block3
  · exact fast53Shell9Block4
  · exact fast53Shell9Block5
  · exact fast53Shell9Block6
  · exact fast53Shell9Block7
  · exact fast53Shell9Block8
  · exact fast53Shell9Block9
  · exact fast53Shell9Block10
  · exact fast53Shell9Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast53Blocks10 : Fin 12 → Ball := ![⟨1035984161294997950137071509417887370708190203336892,681394395599007276752466909522324897307796793098716,88⟩,⟨633736102304169044011443429439621834087744202,1672426489320693360515809792772470472416371560,178⟩,⟨1301981260614333067274376326952172394254,-176709582368737000332592673654469631290,8254⟩,⟨229860169504434434481600591,151977849067068638753166860,40198⟩,⟨22939510873211,-19704187298396,25060773⟩,⟨0,0,16359285⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell10Block0 : fourCells 2 17514 10 0 = fast53Blocks10 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell10Block1 : fourCells 2 17514 10 1 = fast53Blocks10 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell10Block2 : fourCells 2 17514 10 2 = fast53Blocks10 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell10Block3 : fourCells 2 17514 10 3 = fast53Blocks10 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell10Block4 : fourCells 2 17514 10 4 = fast53Blocks10 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell10Block5 : fourCells 2 17514 10 5 = fast53Blocks10 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell10Block6 : fourCells 2 17514 10 6 = fast53Blocks10 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell10Block7 : fourCells 2 17514 10 7 = fast53Blocks10 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell10Block8 : fourCells 2 17514 10 8 = fast53Blocks10 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell10Block9 : fourCells 2 17514 10 9 = fast53Blocks10 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell10Block10 : fourCells 2 17514 10 10 = fast53Blocks10 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell10Block11 : fourCells 2 17514 10 11 = fast53Blocks10 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell10 : weightedShellBall 2 17514 10 = fast53Shells 10 := by
  apply shell_from_blocks 2 17514 10 fast53Blocks10 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast53Shell10Block0
  · exact fast53Shell10Block1
  · exact fast53Shell10Block2
  · exact fast53Shell10Block3
  · exact fast53Shell10Block4
  · exact fast53Shell10Block5
  · exact fast53Shell10Block6
  · exact fast53Shell10Block7
  · exact fast53Shell10Block8
  · exact fast53Shell10Block9
  · exact fast53Shell10Block10
  · exact fast53Shell10Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell11 : weightedShellBall 2 17514 11 = fast53Shells 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell12 : weightedShellBall 2 17514 12 = fast53Shells 12 := by decide +kernel

private def fast53Blocks13 : Fin 12 → Ball := ![⟨70923897048266720739802917835463469834541008234,34301876675535809272750747829029038712769200158,100⟩,⟨437700828586544602488667294377909486210,898416429002661216866346642886463014713,232⟩,⟨6420811754478657453182680872978,-1325153792252737836646852659754,22206⟩,⟨95010775146561,56798883784949,106572⟩,⟨0,0,63861429⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell13Block0 : fourCells 2 17514 13 0 = fast53Blocks13 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell13Block1 : fourCells 2 17514 13 1 = fast53Blocks13 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell13Block2 : fourCells 2 17514 13 2 = fast53Blocks13 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell13Block3 : fourCells 2 17514 13 3 = fast53Blocks13 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell13Block4 : fourCells 2 17514 13 4 = fast53Blocks13 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell13Block5 : fourCells 2 17514 13 5 = fast53Blocks13 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell13Block6 : fourCells 2 17514 13 6 = fast53Blocks13 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell13Block7 : fourCells 2 17514 13 7 = fast53Blocks13 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell13Block8 : fourCells 2 17514 13 8 = fast53Blocks13 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell13Block9 : fourCells 2 17514 13 9 = fast53Blocks13 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell13Block10 : fourCells 2 17514 13 10 = fast53Blocks13 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell13Block11 : fourCells 2 17514 13 11 = fast53Blocks13 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell13 : weightedShellBall 2 17514 13 = fast53Shells 13 := by
  apply shell_from_blocks 2 17514 13 fast53Blocks13 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast53Shell13Block0
  · exact fast53Shell13Block1
  · exact fast53Shell13Block2
  · exact fast53Shell13Block3
  · exact fast53Shell13Block4
  · exact fast53Shell13Block5
  · exact fast53Shell13Block6
  · exact fast53Shell13Block7
  · exact fast53Shell13Block8
  · exact fast53Shell13Block9
  · exact fast53Shell13Block10
  · exact fast53Shell13Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell14 : weightedShellBall 2 17514 14 = fast53Shells 14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell15 : weightedShellBall 2 17514 15 = fast53Shells 15 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast53Blocks16 : Fin 12 → Ball := ![⟨4856266504995257685375132282625919970900688,1860514223717237106576280324791759433574936,120⟩,⟨286902778326840672494068979349896,512248365046979830272348799127393,320⟩,⟨33486646792334471019109,-8417373821122133088539,62891⟩,⟨0,0,296689⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell16Block0 : fourCells 2 17514 16 0 = fast53Blocks16 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell16Block1 : fourCells 2 17514 16 1 = fast53Blocks16 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell16Block2 : fourCells 2 17514 16 2 = fast53Blocks16 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell16Block3 : fourCells 2 17514 16 3 = fast53Blocks16 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell16Block4 : fourCells 2 17514 16 4 = fast53Blocks16 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell16Block5 : fourCells 2 17514 16 5 = fast53Blocks16 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell16Block6 : fourCells 2 17514 16 6 = fast53Blocks16 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell16Block7 : fourCells 2 17514 16 7 = fast53Blocks16 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell16Block8 : fourCells 2 17514 16 8 = fast53Blocks16 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell16Block9 : fourCells 2 17514 16 9 = fast53Blocks16 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell16Block10 : fourCells 2 17514 16 10 = fast53Blocks16 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell16Block11 : fourCells 2 17514 16 11 = fast53Blocks16 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell16 : weightedShellBall 2 17514 16 = fast53Shells 16 := by
  apply shell_from_blocks 2 17514 16 fast53Blocks16 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast53Shell16Block0
  · exact fast53Shell16Block1
  · exact fast53Shell16Block2
  · exact fast53Shell16Block3
  · exact fast53Shell16Block4
  · exact fast53Shell16Block5
  · exact fast53Shell16Block6
  · exact fast53Shell16Block7
  · exact fast53Shell16Block8
  · exact fast53Shell16Block9
  · exact fast53Shell16Block10
  · exact fast53Shell16Block11

private def fast53Blocks17 : Fin 12 → Ball := ![⟨199249731721042888209569396474908812891005,71403357849487027001141403496831672357636,127⟩,⟨2485712474249557820662931497425,4290278521759454974608953079920,361⟩,⟨58605727164047867763,-15409662222380590449,89693⟩,⟨0,0,420640⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell17Block0 : fourCells 2 17514 17 0 = fast53Blocks17 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell17Block1 : fourCells 2 17514 17 1 = fast53Blocks17 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell17Block2 : fourCells 2 17514 17 2 = fast53Blocks17 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell17Block3 : fourCells 2 17514 17 3 = fast53Blocks17 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell17Block4 : fourCells 2 17514 17 4 = fast53Blocks17 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell17Block5 : fourCells 2 17514 17 5 = fast53Blocks17 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell17Block6 : fourCells 2 17514 17 6 = fast53Blocks17 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell17Block7 : fourCells 2 17514 17 7 = fast53Blocks17 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell17Block8 : fourCells 2 17514 17 8 = fast53Blocks17 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell17Block9 : fourCells 2 17514 17 9 = fast53Blocks17 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell17Block10 : fourCells 2 17514 17 10 = fast53Blocks17 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell17Block11 : fourCells 2 17514 17 11 = fast53Blocks17 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell17 : weightedShellBall 2 17514 17 = fast53Shells 17 := by
  apply shell_from_blocks 2 17514 17 fast53Blocks17 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast53Shell17Block0
  · exact fast53Shell17Block1
  · exact fast53Shell17Block2
  · exact fast53Shell17Block3
  · exact fast53Shell17Block4
  · exact fast53Shell17Block5
  · exact fast53Shell17Block6
  · exact fast53Shell17Block7
  · exact fast53Shell17Block8
  · exact fast53Shell17Block9
  · exact fast53Shell17Block10
  · exact fast53Shell17Block11

private def fast53Blocks18 : Fin 12 → Ball := ![⟨8189010031111056383636639999817389871237,2756672832169571740878582142081774120834,138⟩,⟨21532970016983826250486437484,36081082861708959278902283414,410⟩,⟨102952079496993684,-28132912563886826,128333⟩,⟨0,0,391468⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell18Block0 : fourCells 2 17514 18 0 = fast53Blocks18 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell18Block1 : fourCells 2 17514 18 1 = fast53Blocks18 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell18Block2 : fourCells 2 17514 18 2 = fast53Blocks18 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell18Block3 : fourCells 2 17514 18 3 = fast53Blocks18 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell18Block4 : fourCells 2 17514 18 4 = fast53Blocks18 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell18Block5 : fourCells 2 17514 18 5 = fast53Blocks18 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell18Block6 : fourCells 2 17514 18 6 = fast53Blocks18 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell18Block7 : fourCells 2 17514 18 7 = fast53Blocks18 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell18Block8 : fourCells 2 17514 18 8 = fast53Blocks18 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell18Block9 : fourCells 2 17514 18 9 = fast53Blocks18 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell18Block10 : fourCells 2 17514 18 10 = fast53Blocks18 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell18Block11 : fourCells 2 17514 18 11 = fast53Blocks18 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell18 : weightedShellBall 2 17514 18 = fast53Shells 18 := by
  apply shell_from_blocks 2 17514 18 fast53Blocks18 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast53Shell18Block0
  · exact fast53Shell18Block1
  · exact fast53Shell18Block2
  · exact fast53Shell18Block3
  · exact fast53Shell18Block4
  · exact fast53Shell18Block5
  · exact fast53Shell18Block6
  · exact fast53Shell18Block7
  · exact fast53Shell18Block8
  · exact fast53Shell18Block9
  · exact fast53Shell18Block10
  · exact fast53Shell18Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell19 : weightedShellBall 2 17514 19 = fast53Shells 19 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast53Blocks20 : Fin 12 → Ball := ![⟨13903673464333692405553255622915935444,4174660572185732925577703176717983647,165⟩,⟨1617248846831114062058269,2579470261124648490795519,537⟩,⟨320813278278,-93323258752,264869⟩,⟨0,0,172738⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell20Block0 : fourCells 2 17514 20 0 = fast53Blocks20 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell20Block1 : fourCells 2 17514 20 1 = fast53Blocks20 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell20Block2 : fourCells 2 17514 20 2 = fast53Blocks20 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell20Block3 : fourCells 2 17514 20 3 = fast53Blocks20 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell20Block4 : fourCells 2 17514 20 4 = fast53Blocks20 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell20Block5 : fourCells 2 17514 20 5 = fast53Blocks20 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell20Block6 : fourCells 2 17514 20 6 = fast53Blocks20 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell20Block7 : fourCells 2 17514 20 7 = fast53Blocks20 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell20Block8 : fourCells 2 17514 20 8 = fast53Blocks20 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell20Block9 : fourCells 2 17514 20 9 = fast53Blocks20 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell20Block10 : fourCells 2 17514 20 10 = fast53Blocks20 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell20Block11 : fourCells 2 17514 20 11 = fast53Blocks20 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell20 : weightedShellBall 2 17514 20 = fast53Shells 20 := by
  apply shell_from_blocks 2 17514 20 fast53Blocks20 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast53Shell20Block0
  · exact fast53Shell20Block1
  · exact fast53Shell20Block2
  · exact fast53Shell20Block3
  · exact fast53Shell20Block4
  · exact fast53Shell20Block5
  · exact fast53Shell20Block6
  · exact fast53Shell20Block7
  · exact fast53Shell20Block8
  · exact fast53Shell20Block9
  · exact fast53Shell20Block10
  · exact fast53Shell20Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell21 : weightedShellBall 2 17514 21 = fast53Shells 21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell22 : weightedShellBall 2 17514 22 = fast53Shells 22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell23 : weightedShellBall 2 17514 23 = fast53Shells 23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell24 : weightedShellBall 2 17514 24 = fast53Shells 24 := by decide +kernel

private def fast53Blocks25 : Fin 12 → Ball := ![⟨1697797194210227167040287380513,401478091260457533892217658180,291⟩,⟨79949084513258,117020723946350,1121⟩,⟨0,0,982543⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell25Block0 : fourCells 2 17514 25 0 = fast53Blocks25 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell25Block1 : fourCells 2 17514 25 1 = fast53Blocks25 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell25Block2 : fourCells 2 17514 25 2 = fast53Blocks25 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell25Block3 : fourCells 2 17514 25 3 = fast53Blocks25 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell25Block4 : fourCells 2 17514 25 4 = fast53Blocks25 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell25Block5 : fourCells 2 17514 25 5 = fast53Blocks25 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell25Block6 : fourCells 2 17514 25 6 = fast53Blocks25 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell25Block7 : fourCells 2 17514 25 7 = fast53Blocks25 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell25Block8 : fourCells 2 17514 25 8 = fast53Blocks25 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell25Block9 : fourCells 2 17514 25 9 = fast53Blocks25 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell25Block10 : fourCells 2 17514 25 10 = fast53Blocks25 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell25Block11 : fourCells 2 17514 25 11 = fast53Blocks25 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell25 : weightedShellBall 2 17514 25 = fast53Shells 25 := by
  apply shell_from_blocks 2 17514 25 fast53Blocks25 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast53Shell25Block0
  · exact fast53Shell25Block1
  · exact fast53Shell25Block2
  · exact fast53Shell25Block3
  · exact fast53Shell25Block4
  · exact fast53Shell25Block5
  · exact fast53Shell25Block6
  · exact fast53Shell25Block7
  · exact fast53Shell25Block8
  · exact fast53Shell25Block9
  · exact fast53Shell25Block10
  · exact fast53Shell25Block11

private def fast53Blocks26 : Fin 12 → Ball := ![⟨70641043631852990397809889319,16024157954297666681397350240,332⟩,⟨695996483934,1005652045719,1311⟩,⟨0,0,752579⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell26Block0 : fourCells 2 17514 26 0 = fast53Blocks26 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell26Block1 : fourCells 2 17514 26 1 = fast53Blocks26 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell26Block2 : fourCells 2 17514 26 2 = fast53Blocks26 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell26Block3 : fourCells 2 17514 26 3 = fast53Blocks26 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell26Block4 : fourCells 2 17514 26 4 = fast53Blocks26 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell26Block5 : fourCells 2 17514 26 5 = fast53Blocks26 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell26Block6 : fourCells 2 17514 26 6 = fast53Blocks26 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell26Block7 : fourCells 2 17514 26 7 = fast53Blocks26 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell26Block8 : fourCells 2 17514 26 8 = fast53Blocks26 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell26Block9 : fourCells 2 17514 26 9 = fast53Blocks26 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell26Block10 : fourCells 2 17514 26 10 = fast53Blocks26 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell26Block11 : fourCells 2 17514 26 11 = fast53Blocks26 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell26 : weightedShellBall 2 17514 26 = fast53Shells 26 := by
  apply shell_from_blocks 2 17514 26 fast53Blocks26 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast53Shell26Block0
  · exact fast53Shell26Block1
  · exact fast53Shell26Block2
  · exact fast53Shell26Block3
  · exact fast53Shell26Block4
  · exact fast53Shell26Block5
  · exact fast53Shell26Block6
  · exact fast53Shell26Block7
  · exact fast53Shell26Block8
  · exact fast53Shell26Block9
  · exact fast53Shell26Block10
  · exact fast53Shell26Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell27 : weightedShellBall 2 17514 27 = fast53Shells 27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell28 : weightedShellBall 2 17514 28 = fast53Shells 28 := by decide +kernel

private def fast53Blocks29 : Fin 12 → Ball := ![⟨5124717580488579373415950,1035947764795115420190533,510⟩,⟨461262,644789,2133⟩,⟨0,0,913882⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell29Block0 : fourCells 2 17514 29 0 = fast53Blocks29 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell29Block1 : fourCells 2 17514 29 1 = fast53Blocks29 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell29Block2 : fourCells 2 17514 29 2 = fast53Blocks29 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell29Block3 : fourCells 2 17514 29 3 = fast53Blocks29 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell29Block4 : fourCells 2 17514 29 4 = fast53Blocks29 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell29Block5 : fourCells 2 17514 29 5 = fast53Blocks29 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell29Block6 : fourCells 2 17514 29 6 = fast53Blocks29 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell29Block7 : fourCells 2 17514 29 7 = fast53Blocks29 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell29Block8 : fourCells 2 17514 29 8 = fast53Blocks29 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell29Block9 : fourCells 2 17514 29 9 = fast53Blocks29 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell29Block10 : fourCells 2 17514 29 10 = fast53Blocks29 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell29Block11 : fourCells 2 17514 29 11 = fast53Blocks29 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell29 : weightedShellBall 2 17514 29 = fast53Shells 29 := by
  apply shell_from_blocks 2 17514 29 fast53Blocks29 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast53Shell29Block0
  · exact fast53Shell29Block1
  · exact fast53Shell29Block2
  · exact fast53Shell29Block3
  · exact fast53Shell29Block4
  · exact fast53Shell29Block5
  · exact fast53Shell29Block6
  · exact fast53Shell29Block7
  · exact fast53Shell29Block8
  · exact fast53Shell29Block9
  · exact fast53Shell29Block10
  · exact fast53Shell29Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell30 : weightedShellBall 2 17514 30 = fast53Shells 30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell31 : weightedShellBall 2 17514 31 = fast53Shells 31 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast53Blocks32 : Fin 12 → Ball := ![⟨375302243149579330301,68420700332917936329,814⟩,⟨0,0,3528⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell32Block0 : fourCells 2 17514 32 0 = fast53Blocks32 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell32Block1 : fourCells 2 17514 32 1 = fast53Blocks32 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell32Block2 : fourCells 2 17514 32 2 = fast53Blocks32 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell32Block3 : fourCells 2 17514 32 3 = fast53Blocks32 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell32Block4 : fourCells 2 17514 32 4 = fast53Blocks32 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell32Block5 : fourCells 2 17514 32 5 = fast53Blocks32 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell32Block6 : fourCells 2 17514 32 6 = fast53Blocks32 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell32Block7 : fourCells 2 17514 32 7 = fast53Blocks32 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell32Block8 : fourCells 2 17514 32 8 = fast53Blocks32 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell32Block9 : fourCells 2 17514 32 9 = fast53Blocks32 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell32Block10 : fourCells 2 17514 32 10 = fast53Blocks32 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell32Block11 : fourCells 2 17514 32 11 = fast53Blocks32 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell32 : weightedShellBall 2 17514 32 = fast53Shells 32 := by
  apply shell_from_blocks 2 17514 32 fast53Blocks32 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast53Shell32Block0
  · exact fast53Shell32Block1
  · exact fast53Shell32Block2
  · exact fast53Shell32Block3
  · exact fast53Shell32Block4
  · exact fast53Shell32Block5
  · exact fast53Shell32Block6
  · exact fast53Shell32Block7
  · exact fast53Shell32Block8
  · exact fast53Shell32Block9
  · exact fast53Shell32Block10
  · exact fast53Shell32Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell33 : weightedShellBall 2 17514 33 = fast53Shells 33 := by decide +kernel

private def fast53Blocks34 : Fin 12 → Ball := ![⟨659925380631358140,112922704507199744,1133⟩,⟨0,0,4974⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell34Block0 : fourCells 2 17514 34 0 = fast53Blocks34 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell34Block1 : fourCells 2 17514 34 1 = fast53Blocks34 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell34Block2 : fourCells 2 17514 34 2 = fast53Blocks34 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell34Block3 : fourCells 2 17514 34 3 = fast53Blocks34 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell34Block4 : fourCells 2 17514 34 4 = fast53Blocks34 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell34Block5 : fourCells 2 17514 34 5 = fast53Blocks34 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell34Block6 : fourCells 2 17514 34 6 = fast53Blocks34 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell34Block7 : fourCells 2 17514 34 7 = fast53Blocks34 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell34Block8 : fourCells 2 17514 34 8 = fast53Blocks34 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell34Block9 : fourCells 2 17514 34 9 = fast53Blocks34 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell34Block10 : fourCells 2 17514 34 10 = fast53Blocks34 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell34Block11 : fourCells 2 17514 34 11 = fast53Blocks34 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell34 : weightedShellBall 2 17514 34 = fast53Shells 34 := by
  apply shell_from_blocks 2 17514 34 fast53Blocks34 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast53Shell34Block0
  · exact fast53Shell34Block1
  · exact fast53Shell34Block2
  · exact fast53Shell34Block3
  · exact fast53Shell34Block4
  · exact fast53Shell34Block5
  · exact fast53Shell34Block6
  · exact fast53Shell34Block7
  · exact fast53Shell34Block8
  · exact fast53Shell34Block9
  · exact fast53Shell34Block10
  · exact fast53Shell34Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell35 : weightedShellBall 2 17514 35 = fast53Shells 35 := by decide +kernel

private def fast53Blocks36 : Fin 12 → Ball := ![⟨1164143324332745,187678920783078,1583⟩,⟨0,0,4195⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell36Block0 : fourCells 2 17514 36 0 = fast53Blocks36 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell36Block1 : fourCells 2 17514 36 1 = fast53Blocks36 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell36Block2 : fourCells 2 17514 36 2 = fast53Blocks36 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell36Block3 : fourCells 2 17514 36 3 = fast53Blocks36 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell36Block4 : fourCells 2 17514 36 4 = fast53Blocks36 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell36Block5 : fourCells 2 17514 36 5 = fast53Blocks36 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell36Block6 : fourCells 2 17514 36 6 = fast53Blocks36 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell36Block7 : fourCells 2 17514 36 7 = fast53Blocks36 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell36Block8 : fourCells 2 17514 36 8 = fast53Blocks36 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell36Block9 : fourCells 2 17514 36 9 = fast53Blocks36 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell36Block10 : fourCells 2 17514 36 10 = fast53Blocks36 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell36Block11 : fourCells 2 17514 36 11 = fast53Blocks36 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell36 : weightedShellBall 2 17514 36 = fast53Shells 36 := by
  apply shell_from_blocks 2 17514 36 fast53Blocks36 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast53Shell36Block0
  · exact fast53Shell36Block1
  · exact fast53Shell36Block2
  · exact fast53Shell36Block3
  · exact fast53Shell36Block4
  · exact fast53Shell36Block5
  · exact fast53Shell36Block6
  · exact fast53Shell36Block7
  · exact fast53Shell36Block8
  · exact fast53Shell36Block9
  · exact fast53Shell36Block10
  · exact fast53Shell36Block11

private def fast53Blocks37 : Fin 12 → Ball := ![⟨48949054976461,7669576761133,1880⟩,⟨0,0,2541⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell37Block0 : fourCells 2 17514 37 0 = fast53Blocks37 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell37Block1 : fourCells 2 17514 37 1 = fast53Blocks37 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell37Block2 : fourCells 2 17514 37 2 = fast53Blocks37 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell37Block3 : fourCells 2 17514 37 3 = fast53Blocks37 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell37Block4 : fourCells 2 17514 37 4 = fast53Blocks37 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell37Block5 : fourCells 2 17514 37 5 = fast53Blocks37 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell37Block6 : fourCells 2 17514 37 6 = fast53Blocks37 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell37Block7 : fourCells 2 17514 37 7 = fast53Blocks37 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell37Block8 : fourCells 2 17514 37 8 = fast53Blocks37 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell37Block9 : fourCells 2 17514 37 9 = fast53Blocks37 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell37Block10 : fourCells 2 17514 37 10 = fast53Blocks37 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell37Block11 : fourCells 2 17514 37 11 = fast53Blocks37 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell37 : weightedShellBall 2 17514 37 = fast53Shells 37 := by
  apply shell_from_blocks 2 17514 37 fast53Blocks37 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast53Shell37Block0
  · exact fast53Shell37Block1
  · exact fast53Shell37Block2
  · exact fast53Shell37Block3
  · exact fast53Shell37Block4
  · exact fast53Shell37Block5
  · exact fast53Shell37Block6
  · exact fast53Shell37Block7
  · exact fast53Shell37Block8
  · exact fast53Shell37Block9
  · exact fast53Shell37Block10
  · exact fast53Shell37Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell38 : weightedShellBall 2 17514 38 = fast53Shells 38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell39 : weightedShellBall 2 17514 39 = fast53Shells 39 := by decide +kernel

private def fast53Blocks40 : Fin 12 → Ball := ![⟨3653497440,527932670,3185⟩,⟨0,0,1643⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell40Block0 : fourCells 2 17514 40 0 = fast53Blocks40 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell40Block1 : fourCells 2 17514 40 1 = fast53Blocks40 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell40Block2 : fourCells 2 17514 40 2 = fast53Blocks40 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell40Block3 : fourCells 2 17514 40 3 = fast53Blocks40 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell40Block4 : fourCells 2 17514 40 4 = fast53Blocks40 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell40Block5 : fourCells 2 17514 40 5 = fast53Blocks40 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell40Block6 : fourCells 2 17514 40 6 = fast53Blocks40 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell40Block7 : fourCells 2 17514 40 7 = fast53Blocks40 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell40Block8 : fourCells 2 17514 40 8 = fast53Blocks40 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell40Block9 : fourCells 2 17514 40 9 = fast53Blocks40 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell40Block10 : fourCells 2 17514 40 10 = fast53Blocks40 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell40Block11 : fourCells 2 17514 40 11 = fast53Blocks40 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell40 : weightedShellBall 2 17514 40 = fast53Shells 40 := by
  apply shell_from_blocks 2 17514 40 fast53Blocks40 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast53Shell40Block0
  · exact fast53Shell40Block1
  · exact fast53Shell40Block2
  · exact fast53Shell40Block3
  · exact fast53Shell40Block4
  · exact fast53Shell40Block5
  · exact fast53Shell40Block6
  · exact fast53Shell40Block7
  · exact fast53Shell40Block8
  · exact fast53Shell40Block9
  · exact fast53Shell40Block10
  · exact fast53Shell40Block11

private def fast53Blocks41 : Fin 12 → Ball := ![⟨154017500,21693311,3803⟩,⟨0,0,3131⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell41Block0 : fourCells 2 17514 41 0 = fast53Blocks41 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell41Block1 : fourCells 2 17514 41 1 = fast53Blocks41 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell41Block2 : fourCells 2 17514 41 2 = fast53Blocks41 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell41Block3 : fourCells 2 17514 41 3 = fast53Blocks41 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell41Block4 : fourCells 2 17514 41 4 = fast53Blocks41 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell41Block5 : fourCells 2 17514 41 5 = fast53Blocks41 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell41Block6 : fourCells 2 17514 41 6 = fast53Blocks41 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell41Block7 : fourCells 2 17514 41 7 = fast53Blocks41 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell41Block8 : fourCells 2 17514 41 8 = fast53Blocks41 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell41Block9 : fourCells 2 17514 41 9 = fast53Blocks41 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell41Block10 : fourCells 2 17514 41 10 = fast53Blocks41 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell41Block11 : fourCells 2 17514 41 11 = fast53Blocks41 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell41 : weightedShellBall 2 17514 41 = fast53Shells 41 := by
  apply shell_from_blocks 2 17514 41 fast53Blocks41 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast53Shell41Block0
  · exact fast53Shell41Block1
  · exact fast53Shell41Block2
  · exact fast53Shell41Block3
  · exact fast53Shell41Block4
  · exact fast53Shell41Block5
  · exact fast53Shell41Block6
  · exact fast53Shell41Block7
  · exact fast53Shell41Block8
  · exact fast53Shell41Block9
  · exact fast53Shell41Block10
  · exact fast53Shell41Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell42 : weightedShellBall 2 17514 42 = fast53Shells 42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell43 : weightedShellBall 2 17514 43 = fast53Shells 43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell44 : weightedShellBall 2 17514 44 = fast53Shells 44 := by decide +kernel

private def fast53Blocks45 : Fin 12 → Ball := ![⟨417,37,7835⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell45Block0 : fourCells 2 17514 45 0 = fast53Blocks45 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell45Block1 : fourCells 2 17514 45 1 = fast53Blocks45 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell45Block2 : fourCells 2 17514 45 2 = fast53Blocks45 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell45Block3 : fourCells 2 17514 45 3 = fast53Blocks45 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell45Block4 : fourCells 2 17514 45 4 = fast53Blocks45 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell45Block5 : fourCells 2 17514 45 5 = fast53Blocks45 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell45Block6 : fourCells 2 17514 45 6 = fast53Blocks45 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell45Block7 : fourCells 2 17514 45 7 = fast53Blocks45 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell45Block8 : fourCells 2 17514 45 8 = fast53Blocks45 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell45Block9 : fourCells 2 17514 45 9 = fast53Blocks45 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell45Block10 : fourCells 2 17514 45 10 = fast53Blocks45 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell45Block11 : fourCells 2 17514 45 11 = fast53Blocks45 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell45 : weightedShellBall 2 17514 45 = fast53Shells 45 := by
  apply shell_from_blocks 2 17514 45 fast53Blocks45 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast53Shell45Block0
  · exact fast53Shell45Block1
  · exact fast53Shell45Block2
  · exact fast53Shell45Block3
  · exact fast53Shell45Block4
  · exact fast53Shell45Block5
  · exact fast53Shell45Block6
  · exact fast53Shell45Block7
  · exact fast53Shell45Block8
  · exact fast53Shell45Block9
  · exact fast53Shell45Block10
  · exact fast53Shell45Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell46 : weightedShellBall 2 17514 46 = fast53Shells 46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell47 : weightedShellBall 2 17514 47 = fast53Shells 47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell48 : weightedShellBall 2 17514 48 = fast53Shells 48 := by decide +kernel

private def fast53Blocks49 : Fin 12 → Ball := ![⟨0,0,11252⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell49Block0 : fourCells 2 17514 49 0 = fast53Blocks49 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell49Block1 : fourCells 2 17514 49 1 = fast53Blocks49 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell49Block2 : fourCells 2 17514 49 2 = fast53Blocks49 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell49Block3 : fourCells 2 17514 49 3 = fast53Blocks49 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell49Block4 : fourCells 2 17514 49 4 = fast53Blocks49 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell49Block5 : fourCells 2 17514 49 5 = fast53Blocks49 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell49Block6 : fourCells 2 17514 49 6 = fast53Blocks49 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell49Block7 : fourCells 2 17514 49 7 = fast53Blocks49 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell49Block8 : fourCells 2 17514 49 8 = fast53Blocks49 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell49Block9 : fourCells 2 17514 49 9 = fast53Blocks49 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell49Block10 : fourCells 2 17514 49 10 = fast53Blocks49 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell49Block11 : fourCells 2 17514 49 11 = fast53Blocks49 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell49 : weightedShellBall 2 17514 49 = fast53Shells 49 := by
  apply shell_from_blocks 2 17514 49 fast53Blocks49 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast53Shell49Block0
  · exact fast53Shell49Block1
  · exact fast53Shell49Block2
  · exact fast53Shell49Block3
  · exact fast53Shell49Block4
  · exact fast53Shell49Block5
  · exact fast53Shell49Block6
  · exact fast53Shell49Block7
  · exact fast53Shell49Block8
  · exact fast53Shell49Block9
  · exact fast53Shell49Block10
  · exact fast53Shell49Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast53Blocks50 : Fin 12 → Ball := ![⟨0,0,12365⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell50Block0 : fourCells 2 17514 50 0 = fast53Blocks50 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell50Block1 : fourCells 2 17514 50 1 = fast53Blocks50 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell50Block2 : fourCells 2 17514 50 2 = fast53Blocks50 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell50Block3 : fourCells 2 17514 50 3 = fast53Blocks50 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell50Block4 : fourCells 2 17514 50 4 = fast53Blocks50 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell50Block5 : fourCells 2 17514 50 5 = fast53Blocks50 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell50Block6 : fourCells 2 17514 50 6 = fast53Blocks50 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell50Block7 : fourCells 2 17514 50 7 = fast53Blocks50 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell50Block8 : fourCells 2 17514 50 8 = fast53Blocks50 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell50Block9 : fourCells 2 17514 50 9 = fast53Blocks50 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell50Block10 : fourCells 2 17514 50 10 = fast53Blocks50 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell50Block11 : fourCells 2 17514 50 11 = fast53Blocks50 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell50 : weightedShellBall 2 17514 50 = fast53Shells 50 := by
  apply shell_from_blocks 2 17514 50 fast53Blocks50 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast53Shell50Block0
  · exact fast53Shell50Block1
  · exact fast53Shell50Block2
  · exact fast53Shell50Block3
  · exact fast53Shell50Block4
  · exact fast53Shell50Block5
  · exact fast53Shell50Block6
  · exact fast53Shell50Block7
  · exact fast53Shell50Block8
  · exact fast53Shell50Block9
  · exact fast53Shell50Block10
  · exact fast53Shell50Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell51 : weightedShellBall 2 17514 51 = fast53Shells 51 := by decide +kernel

private def fast53Blocks52 : Fin 12 → Ball := ![⟨0,0,10348⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell52Block0 : fourCells 2 17514 52 0 = fast53Blocks52 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell52Block1 : fourCells 2 17514 52 1 = fast53Blocks52 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell52Block2 : fourCells 2 17514 52 2 = fast53Blocks52 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell52Block3 : fourCells 2 17514 52 3 = fast53Blocks52 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell52Block4 : fourCells 2 17514 52 4 = fast53Blocks52 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell52Block5 : fourCells 2 17514 52 5 = fast53Blocks52 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell52Block6 : fourCells 2 17514 52 6 = fast53Blocks52 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell52Block7 : fourCells 2 17514 52 7 = fast53Blocks52 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell52Block8 : fourCells 2 17514 52 8 = fast53Blocks52 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell52Block9 : fourCells 2 17514 52 9 = fast53Blocks52 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell52Block10 : fourCells 2 17514 52 10 = fast53Blocks52 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell52Block11 : fourCells 2 17514 52 11 = fast53Blocks52 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell52 : weightedShellBall 2 17514 52 = fast53Shells 52 := by
  apply shell_from_blocks 2 17514 52 fast53Blocks52 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast53Shell52Block0
  · exact fast53Shell52Block1
  · exact fast53Shell52Block2
  · exact fast53Shell52Block3
  · exact fast53Shell52Block4
  · exact fast53Shell52Block5
  · exact fast53Shell52Block6
  · exact fast53Shell52Block7
  · exact fast53Shell52Block8
  · exact fast53Shell52Block9
  · exact fast53Shell52Block10
  · exact fast53Shell52Block11

private def fast53Blocks53 : Fin 12 → Ball := ![⟨0,0,12448⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell53Block0 : fourCells 2 17514 53 0 = fast53Blocks53 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell53Block1 : fourCells 2 17514 53 1 = fast53Blocks53 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell53Block2 : fourCells 2 17514 53 2 = fast53Blocks53 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell53Block3 : fourCells 2 17514 53 3 = fast53Blocks53 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell53Block4 : fourCells 2 17514 53 4 = fast53Blocks53 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell53Block5 : fourCells 2 17514 53 5 = fast53Blocks53 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell53Block6 : fourCells 2 17514 53 6 = fast53Blocks53 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell53Block7 : fourCells 2 17514 53 7 = fast53Blocks53 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell53Block8 : fourCells 2 17514 53 8 = fast53Blocks53 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell53Block9 : fourCells 2 17514 53 9 = fast53Blocks53 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell53Block10 : fourCells 2 17514 53 10 = fast53Blocks53 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell53Block11 : fourCells 2 17514 53 11 = fast53Blocks53 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell53 : weightedShellBall 2 17514 53 = fast53Shells 53 := by
  apply shell_from_blocks 2 17514 53 fast53Blocks53 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast53Shell53Block0
  · exact fast53Shell53Block1
  · exact fast53Shell53Block2
  · exact fast53Shell53Block3
  · exact fast53Shell53Block4
  · exact fast53Shell53Block5
  · exact fast53Shell53Block6
  · exact fast53Shell53Block7
  · exact fast53Shell53Block8
  · exact fast53Shell53Block9
  · exact fast53Shell53Block10
  · exact fast53Shell53Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell54 : weightedShellBall 2 17514 54 = fast53Shells 54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell55 : weightedShellBall 2 17514 55 = fast53Shells 55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell56 : weightedShellBall 2 17514 56 = fast53Shells 56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell57 : weightedShellBall 2 17514 57 = fast53Shells 57 := by decide +kernel

private def fast53Blocks58 : Fin 12 → Ball := ![⟨0,0,14685⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell58Block0 : fourCells 2 17514 58 0 = fast53Blocks58 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell58Block1 : fourCells 2 17514 58 1 = fast53Blocks58 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell58Block2 : fourCells 2 17514 58 2 = fast53Blocks58 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell58Block3 : fourCells 2 17514 58 3 = fast53Blocks58 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell58Block4 : fourCells 2 17514 58 4 = fast53Blocks58 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell58Block5 : fourCells 2 17514 58 5 = fast53Blocks58 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell58Block6 : fourCells 2 17514 58 6 = fast53Blocks58 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell58Block7 : fourCells 2 17514 58 7 = fast53Blocks58 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell58Block8 : fourCells 2 17514 58 8 = fast53Blocks58 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell58Block9 : fourCells 2 17514 58 9 = fast53Blocks58 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell58Block10 : fourCells 2 17514 58 10 = fast53Blocks58 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell58Block11 : fourCells 2 17514 58 11 = fast53Blocks58 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell58 : weightedShellBall 2 17514 58 = fast53Shells 58 := by
  apply shell_from_blocks 2 17514 58 fast53Blocks58 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast53Shell58Block0
  · exact fast53Shell58Block1
  · exact fast53Shell58Block2
  · exact fast53Shell58Block3
  · exact fast53Shell58Block4
  · exact fast53Shell58Block5
  · exact fast53Shell58Block6
  · exact fast53Shell58Block7
  · exact fast53Shell58Block8
  · exact fast53Shell58Block9
  · exact fast53Shell58Block10
  · exact fast53Shell58Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell59 : weightedShellBall 2 17514 59 = fast53Shells 59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shell60 : weightedShellBall 2 17514 60 = fast53Shells 60 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast53Shells_correct : ∀ n : Fin 61, weightedShellBall 2 17514 n.val = fast53Shells n := by
  intro n
  fin_cases n
  · exact fast53Shell0
  · exact fast53Shell1
  · exact fast53Shell2
  · exact fast53Shell3
  · exact fast53Shell4
  · exact fast53Shell5
  · exact fast53Shell6
  · exact fast53Shell7
  · exact fast53Shell8
  · exact fast53Shell9
  · exact fast53Shell10
  · exact fast53Shell11
  · exact fast53Shell12
  · exact fast53Shell13
  · exact fast53Shell14
  · exact fast53Shell15
  · exact fast53Shell16
  · exact fast53Shell17
  · exact fast53Shell18
  · exact fast53Shell19
  · exact fast53Shell20
  · exact fast53Shell21
  · exact fast53Shell22
  · exact fast53Shell23
  · exact fast53Shell24
  · exact fast53Shell25
  · exact fast53Shell26
  · exact fast53Shell27
  · exact fast53Shell28
  · exact fast53Shell29
  · exact fast53Shell30
  · exact fast53Shell31
  · exact fast53Shell32
  · exact fast53Shell33
  · exact fast53Shell34
  · exact fast53Shell35
  · exact fast53Shell36
  · exact fast53Shell37
  · exact fast53Shell38
  · exact fast53Shell39
  · exact fast53Shell40
  · exact fast53Shell41
  · exact fast53Shell42
  · exact fast53Shell43
  · exact fast53Shell44
  · exact fast53Shell45
  · exact fast53Shell46
  · exact fast53Shell47
  · exact fast53Shell48
  · exact fast53Shell49
  · exact fast53Shell50
  · exact fast53Shell51
  · exact fast53Shell52
  · exact fast53Shell53
  · exact fast53Shell54
  · exact fast53Shell55
  · exact fast53Shell56
  · exact fast53Shell57
  · exact fast53Shell58
  · exact fast53Shell59
  · exact fast53Shell60

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private def endpointCert53 : endpointGuard 2 6 true := by
  have h := endpointSum_eq_table 2 17514 fast53Shells fast53Shells_correct
  unfold endpointGuard
  rw [show endpointMilli 2 6 true = 17514 by decide, h]
  decide +kernel

end A263979EndpointRuntime
namespace A263979EndpointRuntime

def fast54Shells : Fin 61 → Ball := ![⟨0,0,0⟩,⟨-2841755409196300286629478860039923495044784743609160802216903508,15345280557978262256411061277015608566938953659409840006881415948,93717207541024⟩,⟨592663794751482339586322369739455229035234093181820851391745024,-44342351108238735842032643759553535670054949923151620687808935680,70133853087232⟩,⟨0,0,0⟩,⟨1689168089400195052322344584776285499439254482904558853765513216,4800051026947677068376777098496997012853300420560597356549341184,52037155307520⟩,⟨560477852871383194717686296782930920306397308769928210601045352,1039777621874960716310913643318076074276456204108350627158797064,344634764566512⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-599574351982270001698191303665013670208050592905259686821888,-553178003887253061710978760365714652392688102868025062981632,35928853708800⟩,⟨51195873571256738548616238897955427315598246225504605707452,40619318043582013170871859662870907993243266119619938344892,104943718042920⟩,⟨-6019103745771371210179309098552865142480973704517641093120,-4193692662515891087568126055306916421778124511213353988096,256539053173760⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1918227262852777616285594224524133264610683700437477048,981735254028939510914711291156639920830762403514725912,1802308224011400⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨321117644908302291243191618310661870675501525237760,130126032367123085284571530207680394417440076857344,23869616291840⟩,⟨-37201885598333885930083377047390256895012959727544,-14099863900940192027690638055365866554018390352648,95514410222672⟩,⟨-1101081000584998718633571092015767724090901104640,-391985208053237110256679542930655902172853095168,71253296448768⟩,⟨0,0,0⟩,⟨5303655599720684302391480063590669153827291136,1683897203556120231225633748941501661996089344,181634847113216⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨2081530276565524084477571503409906672172,520406703052966715830308791777224585116,1235716982483136⟩,⟨-124277236934856499601757871670171014656,-29804797511234249177622797715721003520,1239619924537344⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-3539154654581403994570568211905008,-756356909103849663349072357657192,562071080063824⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-1605897598822721444330457792512,-309508191997483543831303421952,18330920419328⟩,⟨0,0,0⟩,⟨7963684723855845469350659584,1440598396519683830181329920,72608855778816⟩,⟨0,0,0⟩,⟨10106521575784980178305024,1722458718709560477941760,50562300100608⟩,⟨-400282855778158131440720,-66302561369433561057416,41174062148312⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-89836579493590859776,-13723177473647050752,142119373111296⟩,⟨-1404574595069163280,-209137111625970640,77418006197840⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨21536297899704,3347869975128,454211016028560⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,711663622726616⟩,⟨0,0,1073063950927872⟩,⟨0,0,0⟩,⟨0,0,1227801079414784⟩,⟨0,0,2287523424146256⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,693581429687808⟩,⟨0,0,0⟩,⟨0,0,0⟩]

end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell0 : weightedShellBall 2 18514 0 = fast54Shells 0 := by decide +kernel

private def fast54Blocks1 : Fin 12 → Ball := ![⟨10446849556820864724810781736800331126244090849300042611391153046,1018537818609568264468827149265502007938012273209652696831564998,3445⟩,⟨-6825555021196223864950356688753412872939123044836889330229604057,-12250744643567706294877655197093214141518935949824250475545757264,5865⟩,⟨4807167535692862175928879767929286454683883859407794942558242294,12781545011005512719617933093865724535010066792932097271240770087,12235⟩,⟨-8646549102513457747120841963171315803059131433117806893734711729,-209222036242710172035435575853448980337933134983681622522785296,7218⟩,⟨-440707270620472030860786372042276765026892093559295320101957990,2471855431905193731871629102473923212033378528307086462929249338,95640⟩,⟨-51659521284406836073288657746206773077951934245493360147073048,23771909253221688297329919178736805312905729589223073042660429,488632⟩,⟨14987294701542555315685205064563983968303622037865371129147,576637080242843918081839199262363415560390067525301086920144,12171363⟩,⟨-16492984364557586899500247400972650324028616795998424470,11450898775179169300549436758850279314938116591722689263,67148434⟩,⟨41328610546169070391265030923758927279806731149442,344007662863630891425505860891935533696120855269820,2962835246⟩,⟨-32492801594778719617561365439753425206708,22056776551764914088987153264133744817800,16859849370⟩,⟨110091303433994096027031078196,2310256423547929730448334954668,3897886158100⟩,⟨0,0,19511513109708⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell1Block0 : fourCells 2 18514 1 0 = fast54Blocks1 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell1Block1 : fourCells 2 18514 1 1 = fast54Blocks1 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell1Block2 : fourCells 2 18514 1 2 = fast54Blocks1 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell1Block3 : fourCells 2 18514 1 3 = fast54Blocks1 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell1Block4 : fourCells 2 18514 1 4 = fast54Blocks1 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell1Block5 : fourCells 2 18514 1 5 = fast54Blocks1 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell1Block6 : fourCells 2 18514 1 6 = fast54Blocks1 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell1Block7 : fourCells 2 18514 1 7 = fast54Blocks1 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell1Block8 : fourCells 2 18514 1 8 = fast54Blocks1 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell1Block9 : fourCells 2 18514 1 9 = fast54Blocks1 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell1Block10 : fourCells 2 18514 1 10 = fast54Blocks1 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell1Block11 : fourCells 2 18514 1 11 = fast54Blocks1 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell1 : weightedShellBall 2 18514 1 = fast54Shells 1 := by
  apply shell_from_blocks 2 18514 1 fast54Blocks1 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast54Shell1Block0
  · exact fast54Shell1Block1
  · exact fast54Shell1Block2
  · exact fast54Shell1Block3
  · exact fast54Shell1Block4
  · exact fast54Shell1Block5
  · exact fast54Shell1Block6
  · exact fast54Shell1Block7
  · exact fast54Shell1Block8
  · exact fast54Shell1Block9
  · exact fast54Shell1Block10
  · exact fast54Shell1Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast54Blocks2 : Fin 12 → Ball := ![⟨88434693029338306009238230832786575460689193355612356811374387,122239848375198340514308538157246645272925253642085743977700462,147⟩,⟨-92766847591857205638380131752918059386496852970300859461440100,22934149766109927888361705382134361140176281768923647778051602,141⟩,⟨2496645537067882522092292172069418070063729190896286165984479,27628493931248507938074634888625559969894836244436396836961029,1171⟩,⟨-481421711040172693964426054268635493591566574874522042317039,403714391710764907284226967521351158687425733726972256368307,5109⟩,⟨1837930704141693986992972531985996825906564624387638634882,6102382239140448479774685089836211621599787329450847653223,139755⟩,⟨-142462371444654154598075444552695374816218676270650381,170047333911272476076216334171970946366760385290883089,714736⟩,⟨1441662672406798744770777369495797715757173973887,3546275158328876051397372440970466655201456711759,36651015⟩,⟨-282127665365757530264469564184637802005,329652870489110312593234768634103221386,192915328⟩,⟨7896946850745617966921492886,24303122240892624585764202798,43200897436⟩,⟨0,0,230529038784⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell2Block0 : fourCells 2 18514 2 0 = fast54Blocks2 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell2Block1 : fourCells 2 18514 2 1 = fast54Blocks2 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell2Block2 : fourCells 2 18514 2 2 = fast54Blocks2 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell2Block3 : fourCells 2 18514 2 3 = fast54Blocks2 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell2Block4 : fourCells 2 18514 2 4 = fast54Blocks2 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell2Block5 : fourCells 2 18514 2 5 = fast54Blocks2 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell2Block6 : fourCells 2 18514 2 6 = fast54Blocks2 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell2Block7 : fourCells 2 18514 2 7 = fast54Blocks2 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell2Block8 : fourCells 2 18514 2 8 = fast54Blocks2 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell2Block9 : fourCells 2 18514 2 9 = fast54Blocks2 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell2Block10 : fourCells 2 18514 2 10 = fast54Blocks2 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell2Block11 : fourCells 2 18514 2 11 = fast54Blocks2 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell2 : weightedShellBall 2 18514 2 = fast54Shells 2 := by
  apply shell_from_blocks 2 18514 2 fast54Blocks2 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast54Shell2Block0
  · exact fast54Shell2Block1
  · exact fast54Shell2Block2
  · exact fast54Shell2Block3
  · exact fast54Shell2Block4
  · exact fast54Shell2Block5
  · exact fast54Shell2Block6
  · exact fast54Shell2Block7
  · exact fast54Shell2Block8
  · exact fast54Shell2Block9
  · exact fast54Shell2Block10
  · exact fast54Shell2Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell3 : weightedShellBall 2 18514 3 = fast54Shells 3 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast54Blocks4 : Fin 12 → Ball := ![⟨107017518529733915587149271895758251167953142317535162318256,287208155585487721961830985407984897508828260211896513846300,78⟩,⟨-3956228351142063333866425142263550288371630002591936210226,5704014241387280103908034925602152223331207143473228490188,121⟩,⟨37349113961233759876646165559644917327778242858922429641,59692383782590925500555484330967308344215277061449141163,1657⟩,⟨-1023523898708680770937315587683650773198530056109256,2227033235690398111740554274451408400143541608219447,7422⟩,⟨25686494494552740823810144461875573385119968497,33601761276501885927317365445956020394704923686,419879⟩,⟨-2047624400766402804479271305083637766,4334633786007929280572060044223968937,2054495⟩,⟨154897968271086240574717753,236048645838640695043660605,533366373⟩,⟨0,0,2640245880⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell4Block0 : fourCells 2 18514 4 0 = fast54Blocks4 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell4Block1 : fourCells 2 18514 4 1 = fast54Blocks4 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell4Block2 : fourCells 2 18514 4 2 = fast54Blocks4 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell4Block3 : fourCells 2 18514 4 3 = fast54Blocks4 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell4Block4 : fourCells 2 18514 4 4 = fast54Blocks4 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell4Block5 : fourCells 2 18514 4 5 = fast54Blocks4 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell4Block6 : fourCells 2 18514 4 6 = fast54Blocks4 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell4Block7 : fourCells 2 18514 4 7 = fast54Blocks4 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell4Block8 : fourCells 2 18514 4 8 = fast54Blocks4 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell4Block9 : fourCells 2 18514 4 9 = fast54Blocks4 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell4Block10 : fourCells 2 18514 4 10 = fast54Blocks4 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell4Block11 : fourCells 2 18514 4 11 = fast54Blocks4 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell4 : weightedShellBall 2 18514 4 = fast54Shells 4 := by
  apply shell_from_blocks 2 18514 4 fast54Blocks4 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast54Shell4Block0
  · exact fast54Shell4Block1
  · exact fast54Shell4Block2
  · exact fast54Shell4Block3
  · exact fast54Shell4Block4
  · exact fast54Shell4Block5
  · exact fast54Shell4Block6
  · exact fast54Shell4Block7
  · exact fast54Shell4Block8
  · exact fast54Shell4Block9
  · exact fast54Shell4Block10
  · exact fast54Shell4Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast54Blocks5 : Fin 12 → Ball := ![⟨5984323274052124039922267237559143821463289886182384586806,11009217033813860737964537907012220469220481597931435089323,79⟩,⟨-23385604656388455112884820768822546439093095195662383984,49338848925187374543637647368475168157167426409258494569,126⟩,⟨70720762892856743264025447857586188453266475841494491,84696907415928078211734005332152832080189316612641538,2089⟩,⟨-52026007132427316132980468240831351277083117798,151892847225875802706477159761517228223632080838,9354⟩,⟨78956007122340082175979780865601604018430,88182308968338183595503659287143594300327,788003⟩,⟨-9445885185782764224508563132,23026189874111488256336014232,3791939⟩,⟨1587420919781160,2225716138815134,2253068155⟩,⟨0,0,1407731693⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell5Block0 : fourCells 2 18514 5 0 = fast54Blocks5 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell5Block1 : fourCells 2 18514 5 1 = fast54Blocks5 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell5Block2 : fourCells 2 18514 5 2 = fast54Blocks5 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell5Block3 : fourCells 2 18514 5 3 = fast54Blocks5 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell5Block4 : fourCells 2 18514 5 4 = fast54Blocks5 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell5Block5 : fourCells 2 18514 5 5 = fast54Blocks5 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell5Block6 : fourCells 2 18514 5 6 = fast54Blocks5 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell5Block7 : fourCells 2 18514 5 7 = fast54Blocks5 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell5Block8 : fourCells 2 18514 5 8 = fast54Blocks5 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell5Block9 : fourCells 2 18514 5 9 = fast54Blocks5 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell5Block10 : fourCells 2 18514 5 10 = fast54Blocks5 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell5Block11 : fourCells 2 18514 5 11 = fast54Blocks5 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell5 : weightedShellBall 2 18514 5 = fast54Shells 5 := by
  apply shell_from_blocks 2 18514 5 fast54Blocks5 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast54Shell5Block0
  · exact fast54Shell5Block1
  · exact fast54Shell5Block2
  · exact fast54Shell5Block3
  · exact fast54Shell5Block4
  · exact fast54Shell5Block5
  · exact fast54Shell5Block6
  · exact fast54Shell5Block7
  · exact fast54Shell5Block8
  · exact fast54Shell5Block9
  · exact fast54Shell5Block10
  · exact fast54Shell5Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell6 : weightedShellBall 2 18514 6 = fast54Shells 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell7 : weightedShellBall 2 18514 7 = fast54Shells 7 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast54Blocks8 : Fin 12 → Ball := ![⟨571803087615683692050284756764409641203541753554976344,527524939156256573863685388131743978665405621475007018,86⟩,⟨-4427725839111548739936420665541327833213587890415,26715268509642195118388104706862952910974540054896,149⟩,⟨371567087997302980889992645743168923127045997,283383752714356979322734828670038056228402108,4744⟩,⟨-9209183086304254211618202457064687,52159259741135193605494281248447806,21127⟩,⟨2337930772964769767271299,2065088476497233946619154,6096978⟩,⟨0,0,28141341⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell8Block0 : fourCells 2 18514 8 0 = fast54Blocks8 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell8Block1 : fourCells 2 18514 8 1 = fast54Blocks8 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell8Block2 : fourCells 2 18514 8 2 = fast54Blocks8 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell8Block3 : fourCells 2 18514 8 3 = fast54Blocks8 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell8Block4 : fourCells 2 18514 8 4 = fast54Blocks8 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell8Block5 : fourCells 2 18514 8 5 = fast54Blocks8 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell8Block6 : fourCells 2 18514 8 6 = fast54Blocks8 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell8Block7 : fourCells 2 18514 8 7 = fast54Blocks8 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell8Block8 : fourCells 2 18514 8 8 = fast54Blocks8 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell8Block9 : fourCells 2 18514 8 9 = fast54Blocks8 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell8Block10 : fourCells 2 18514 8 10 = fast54Blocks8 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell8Block11 : fourCells 2 18514 8 11 = fast54Blocks8 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell8 : weightedShellBall 2 18514 8 = fast54Shells 8 := by
  apply shell_from_blocks 2 18514 8 fast54Blocks8 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast54Shell8Block0
  · exact fast54Shell8Block1
  · exact fast54Shell8Block2
  · exact fast54Shell8Block3
  · exact fast54Shell8Block4
  · exact fast54Shell8Block5
  · exact fast54Shell8Block6
  · exact fast54Shell8Block7
  · exact fast54Shell8Block8
  · exact fast54Shell8Block9
  · exact fast54Shell8Block10
  · exact fast54Shell8Block11

private def fast54Blocks9 : Fin 12 → Ball := ![⟨24083540722015310650293778422281083148213838522710430,19107886326509371609786482764895193718127350978380950,87⟩,⟨-23657138593323511583569482498024188193833814777,216944896610462269065090665239792189683124211099,165⟩,⟨637958125722133330523676022597672490218589,444521168597639363937969888126762112367455,6425⟩,⟨-551236325599401342462302591006,3752903144982581269074046068062,28520⟩,⟨7365494492822235707,6228097247004868337,12458751⟩,⟨0,0,36873582⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell9Block0 : fourCells 2 18514 9 0 = fast54Blocks9 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell9Block1 : fourCells 2 18514 9 1 = fast54Blocks9 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell9Block2 : fourCells 2 18514 9 2 = fast54Blocks9 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell9Block3 : fourCells 2 18514 9 3 = fast54Blocks9 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell9Block4 : fourCells 2 18514 9 4 = fast54Blocks9 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell9Block5 : fourCells 2 18514 9 5 = fast54Blocks9 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell9Block6 : fourCells 2 18514 9 6 = fast54Blocks9 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell9Block7 : fourCells 2 18514 9 7 = fast54Blocks9 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell9Block8 : fourCells 2 18514 9 8 = fast54Blocks9 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell9Block9 : fourCells 2 18514 9 9 = fast54Blocks9 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell9Block10 : fourCells 2 18514 9 10 = fast54Blocks9 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell9Block11 : fourCells 2 18514 9 11 = fast54Blocks9 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell9 : weightedShellBall 2 18514 9 = fast54Shells 9 := by
  apply shell_from_blocks 2 18514 9 fast54Blocks9 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast54Shell9Block0
  · exact fast54Shell9Block1
  · exact fast54Shell9Block2
  · exact fast54Shell9Block3
  · exact fast54Shell9Block4
  · exact fast54Shell9Block5
  · exact fast54Shell9Block6
  · exact fast54Shell9Block7
  · exact fast54Shell9Block8
  · exact fast54Shell9Block9
  · exact fast54Shell9Block10
  · exact fast54Shell9Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast54Blocks10 : Fin 12 → Ball := ![⟨1000260641976446788382197576041656660318583510852289,696910165462115660699139771310725294787898088336858,91⟩,⟨-112456596324264101473154445569494510310634759,1770338786583202053618314737479131864547688070,170⟩,⟨1098178346080148177815063241905706630074,710091707288954817750269348634511955458,8798⟩,⟨-33664271901438294986262932,272911617309497780578258695,38899⟩,⟨23396804901248,19102579722255,25735650⟩,⟨0,0,16848302⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell10Block0 : fourCells 2 18514 10 0 = fast54Blocks10 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell10Block1 : fourCells 2 18514 10 1 = fast54Blocks10 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell10Block2 : fourCells 2 18514 10 2 = fast54Blocks10 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell10Block3 : fourCells 2 18514 10 3 = fast54Blocks10 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell10Block4 : fourCells 2 18514 10 4 = fast54Blocks10 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell10Block5 : fourCells 2 18514 10 5 = fast54Blocks10 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell10Block6 : fourCells 2 18514 10 6 = fast54Blocks10 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell10Block7 : fourCells 2 18514 10 7 = fast54Blocks10 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell10Block8 : fourCells 2 18514 10 8 = fast54Blocks10 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell10Block9 : fourCells 2 18514 10 9 = fast54Blocks10 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell10Block10 : fourCells 2 18514 10 10 = fast54Blocks10 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell10Block11 : fourCells 2 18514 10 11 = fast54Blocks10 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell10 : weightedShellBall 2 18514 10 = fast54Shells 10 := by
  apply shell_from_blocks 2 18514 10 fast54Blocks10 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast54Shell10Block0
  · exact fast54Shell10Block1
  · exact fast54Shell10Block2
  · exact fast54Shell10Block3
  · exact fast54Shell10Block4
  · exact fast54Shell10Block5
  · exact fast54Shell10Block6
  · exact fast54Shell10Block7
  · exact fast54Shell10Block8
  · exact fast54Shell10Block9
  · exact fast54Shell10Block10
  · exact fast54Shell10Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell11 : weightedShellBall 2 18514 11 = fast54Shells 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell12 : weightedShellBall 2 18514 12 = fast54Shells 12 := by decide +kernel

private def fast54Blocks13 : Fin 12 → Ball := ![⟨69387534106526042926190934851326086265175485598,35512052125471149985599320337527989142870892998,105⟩,⟨31596864583620484729675535997163459426,993940683591633114106483356096885257502,221⟩,⟨5731378645609658138595033768959,3145488158173850177161328912072,23720⟩,⟨-8274180344592,110246474478607,103324⟩,⟨0,0,65067055⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell13Block0 : fourCells 2 18514 13 0 = fast54Blocks13 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell13Block1 : fourCells 2 18514 13 1 = fast54Blocks13 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell13Block2 : fourCells 2 18514 13 2 = fast54Blocks13 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell13Block3 : fourCells 2 18514 13 3 = fast54Blocks13 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell13Block4 : fourCells 2 18514 13 4 = fast54Blocks13 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell13Block5 : fourCells 2 18514 13 5 = fast54Blocks13 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell13Block6 : fourCells 2 18514 13 6 = fast54Blocks13 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell13Block7 : fourCells 2 18514 13 7 = fast54Blocks13 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell13Block8 : fourCells 2 18514 13 8 = fast54Blocks13 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell13Block9 : fourCells 2 18514 13 9 = fast54Blocks13 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell13Block10 : fourCells 2 18514 13 10 = fast54Blocks13 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell13Block11 : fourCells 2 18514 13 11 = fast54Blocks13 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell13 : weightedShellBall 2 18514 13 = fast54Shells 13 := by
  apply shell_from_blocks 2 18514 13 fast54Blocks13 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast54Shell13Block0
  · exact fast54Shell13Block1
  · exact fast54Shell13Block2
  · exact fast54Shell13Block3
  · exact fast54Shell13Block4
  · exact fast54Shell13Block5
  · exact fast54Shell13Block6
  · exact fast54Shell13Block7
  · exact fast54Shell13Block8
  · exact fast54Shell13Block9
  · exact fast54Shell13Block10
  · exact fast54Shell13Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell14 : weightedShellBall 2 18514 14 = fast54Shells 14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell15 : weightedShellBall 2 18514 15 = fast54Shells 15 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast54Blocks16 : Fin 12 → Ball := ![⟨4785025788913700768401411912940205477102463,1939028983235605393206804278015208055920680,127⟩,⟨53644756045493343498605105175517,582733198898570207443505360509404,305⟩,⟨30928525856503948385235,15206339865350993562612,67236⟩,⟨0,0,288017⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell16Block0 : fourCells 2 18514 16 0 = fast54Blocks16 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell16Block1 : fourCells 2 18514 16 1 = fast54Blocks16 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell16Block2 : fourCells 2 18514 16 2 = fast54Blocks16 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell16Block3 : fourCells 2 18514 16 3 = fast54Blocks16 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell16Block4 : fourCells 2 18514 16 4 = fast54Blocks16 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell16Block5 : fourCells 2 18514 16 5 = fast54Blocks16 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell16Block6 : fourCells 2 18514 16 6 = fast54Blocks16 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell16Block7 : fourCells 2 18514 16 7 = fast54Blocks16 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell16Block8 : fourCells 2 18514 16 8 = fast54Blocks16 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell16Block9 : fourCells 2 18514 16 9 = fast54Blocks16 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell16Block10 : fourCells 2 18514 16 10 = fast54Blocks16 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell16Block11 : fourCells 2 18514 16 11 = fast54Blocks16 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell16 : weightedShellBall 2 18514 16 = fast54Shells 16 := by
  apply shell_from_blocks 2 18514 16 fast54Blocks16 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast54Shell16Block0
  · exact fast54Shell16Block1
  · exact fast54Shell16Block2
  · exact fast54Shell16Block3
  · exact fast54Shell16Block4
  · exact fast54Shell16Block5
  · exact fast54Shell16Block6
  · exact fast54Shell16Block7
  · exact fast54Shell16Block8
  · exact fast54Shell16Block9
  · exact fast54Shell16Block10
  · exact fast54Shell16Block11

private def fast54Blocks17 : Fin 12 → Ball := ![⟨196647931640492060423310434111502837728561,74531412259412163380131760990532011170251,138⟩,⟨528536336084542436540531582585,4915608318062593276541494525888,344⟩,⟨54593232354401460351,26070333102661590260,95916⟩,⟨0,0,408488⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell17Block0 : fourCells 2 18514 17 0 = fast54Blocks17 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell17Block1 : fourCells 2 18514 17 1 = fast54Blocks17 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell17Block2 : fourCells 2 18514 17 2 = fast54Blocks17 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell17Block3 : fourCells 2 18514 17 3 = fast54Blocks17 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell17Block4 : fourCells 2 18514 17 4 = fast54Blocks17 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell17Block5 : fourCells 2 18514 17 5 = fast54Blocks17 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell17Block6 : fourCells 2 18514 17 6 = fast54Blocks17 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell17Block7 : fourCells 2 18514 17 7 = fast54Blocks17 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell17Block8 : fourCells 2 18514 17 8 = fast54Blocks17 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell17Block9 : fourCells 2 18514 17 9 = fast54Blocks17 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell17Block10 : fourCells 2 18514 17 10 = fast54Blocks17 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell17Block11 : fourCells 2 18514 17 11 = fast54Blocks17 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell17 : weightedShellBall 2 18514 17 = fast54Shells 17 := by
  apply shell_from_blocks 2 18514 17 fast54Blocks17 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast54Shell17Block0
  · exact fast54Shell17Block1
  · exact fast54Shell17Block2
  · exact fast54Shell17Block3
  · exact fast54Shell17Block4
  · exact fast54Shell17Block5
  · exact fast54Shell17Block6
  · exact fast54Shell17Block7
  · exact fast54Shell17Block8
  · exact fast54Shell17Block9
  · exact fast54Shell17Block10
  · exact fast54Shell17Block11

private def fast54Blocks18 : Fin 12 → Ball := ![⟨8093274057764585630749151883234915923020,2881208297695976371183552082709460174462,150⟩,⟨5046830168119695747225745764,41604022388134292164055616443,390⟩,⟨96629693125524056,44945391338854978,137253⟩,⟨0,0,385940⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell18Block0 : fourCells 2 18514 18 0 = fast54Blocks18 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell18Block1 : fourCells 2 18514 18 1 = fast54Blocks18 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell18Block2 : fourCells 2 18514 18 2 = fast54Blocks18 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell18Block3 : fourCells 2 18514 18 3 = fast54Blocks18 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell18Block4 : fourCells 2 18514 18 4 = fast54Blocks18 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell18Block5 : fourCells 2 18514 18 5 = fast54Blocks18 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell18Block6 : fourCells 2 18514 18 6 = fast54Blocks18 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell18Block7 : fourCells 2 18514 18 7 = fast54Blocks18 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell18Block8 : fourCells 2 18514 18 8 = fast54Blocks18 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell18Block9 : fourCells 2 18514 18 9 = fast54Blocks18 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell18Block10 : fourCells 2 18514 18 10 = fast54Blocks18 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell18Block11 : fourCells 2 18514 18 11 = fast54Blocks18 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell18 : weightedShellBall 2 18514 18 = fast54Shells 18 := by
  apply shell_from_blocks 2 18514 18 fast54Blocks18 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast54Shell18Block0
  · exact fast54Shell18Block1
  · exact fast54Shell18Block2
  · exact fast54Shell18Block3
  · exact fast54Shell18Block4
  · exact fast54Shell18Block5
  · exact fast54Shell18Block6
  · exact fast54Shell18Block7
  · exact fast54Shell18Block8
  · exact fast54Shell18Block9
  · exact fast54Shell18Block10
  · exact fast54Shell18Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell19 : weightedShellBall 2 18514 19 = fast54Shells 19 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast54Blocks20 : Fin 12 → Ball := ![⟨13771354046844600827148922341128456440,4372369987574031184994618225681585478,180⟩,⟨435450966717375603123854,3006760918879676412238680,507⟩,⟨304965706690,135510099353,283338⟩,⟨0,0,187604⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell20Block0 : fourCells 2 18514 20 0 = fast54Blocks20 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell20Block1 : fourCells 2 18514 20 1 = fast54Blocks20 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell20Block2 : fourCells 2 18514 20 2 = fast54Blocks20 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell20Block3 : fourCells 2 18514 20 3 = fast54Blocks20 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell20Block4 : fourCells 2 18514 20 4 = fast54Blocks20 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell20Block5 : fourCells 2 18514 20 5 = fast54Blocks20 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell20Block6 : fourCells 2 18514 20 6 = fast54Blocks20 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell20Block7 : fourCells 2 18514 20 7 = fast54Blocks20 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell20Block8 : fourCells 2 18514 20 8 = fast54Blocks20 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell20Block9 : fourCells 2 18514 20 9 = fast54Blocks20 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell20Block10 : fourCells 2 18514 20 10 = fast54Blocks20 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell20Block11 : fourCells 2 18514 20 11 = fast54Blocks20 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell20 : weightedShellBall 2 18514 20 = fast54Shells 20 := by
  apply shell_from_blocks 2 18514 20 fast54Blocks20 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast54Shell20Block0
  · exact fast54Shell20Block1
  · exact fast54Shell20Block2
  · exact fast54Shell20Block3
  · exact fast54Shell20Block4
  · exact fast54Shell20Block5
  · exact fast54Shell20Block6
  · exact fast54Shell20Block7
  · exact fast54Shell20Block8
  · exact fast54Shell20Block9
  · exact fast54Shell20Block10
  · exact fast54Shell20Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell21 : weightedShellBall 2 18514 21 = fast54Shells 21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell22 : weightedShellBall 2 18514 22 = fast54Shells 22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell23 : weightedShellBall 2 18514 23 = fast54Shells 23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell24 : weightedShellBall 2 18514 24 = fast54Shells 24 := by decide +kernel

private def fast54Blocks25 : Fin 12 → Ball := ![⟨1687409410832719375178128815220,421871917059459337721081505218,326⟩,⟨26074563257493,139111031688571,1060⟩,⟨0,0,1000358⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell25Block0 : fourCells 2 18514 25 0 = fast54Blocks25 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell25Block1 : fourCells 2 18514 25 1 = fast54Blocks25 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell25Block2 : fourCells 2 18514 25 2 = fast54Blocks25 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell25Block3 : fourCells 2 18514 25 3 = fast54Blocks25 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell25Block4 : fourCells 2 18514 25 4 = fast54Blocks25 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell25Block5 : fourCells 2 18514 25 5 = fast54Blocks25 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell25Block6 : fourCells 2 18514 25 6 = fast54Blocks25 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell25Block7 : fourCells 2 18514 25 7 = fast54Blocks25 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell25Block8 : fourCells 2 18514 25 8 = fast54Blocks25 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell25Block9 : fourCells 2 18514 25 9 = fast54Blocks25 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell25Block10 : fourCells 2 18514 25 10 = fast54Blocks25 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell25Block11 : fourCells 2 18514 25 11 = fast54Blocks25 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell25 : weightedShellBall 2 18514 25 = fast54Shells 25 := by
  apply shell_from_blocks 2 18514 25 fast54Blocks25 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast54Shell25Block0
  · exact fast54Shell25Block1
  · exact fast54Shell25Block2
  · exact fast54Shell25Block3
  · exact fast54Shell25Block4
  · exact fast54Shell25Block5
  · exact fast54Shell25Block6
  · exact fast54Shell25Block7
  · exact fast54Shell25Block8
  · exact fast54Shell25Block9
  · exact fast54Shell25Block10
  · exact fast54Shell25Block11

private def fast54Blocks26 : Fin 12 → Ball := ![⟨70241375880304580244500838099,16845643149600722060334340785,373⟩,⟨232661964144,1199125923400,1239⟩,⟨0,0,699020⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell26Block0 : fourCells 2 18514 26 0 = fast54Blocks26 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell26Block1 : fourCells 2 18514 26 1 = fast54Blocks26 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell26Block2 : fourCells 2 18514 26 2 = fast54Blocks26 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell26Block3 : fourCells 2 18514 26 3 = fast54Blocks26 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell26Block4 : fourCells 2 18514 26 4 = fast54Blocks26 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell26Block5 : fourCells 2 18514 26 5 = fast54Blocks26 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell26Block6 : fourCells 2 18514 26 6 = fast54Blocks26 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell26Block7 : fourCells 2 18514 26 7 = fast54Blocks26 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell26Block8 : fourCells 2 18514 26 8 = fast54Blocks26 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell26Block9 : fourCells 2 18514 26 9 = fast54Blocks26 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell26Block10 : fourCells 2 18514 26 10 = fast54Blocks26 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell26Block11 : fourCells 2 18514 26 11 = fast54Blocks26 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell26 : weightedShellBall 2 18514 26 = fast54Shells 26 := by
  apply shell_from_blocks 2 18514 26 fast54Blocks26 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast54Shell26Block0
  · exact fast54Shell26Block1
  · exact fast54Shell26Block2
  · exact fast54Shell26Block3
  · exact fast54Shell26Block4
  · exact fast54Shell26Block5
  · exact fast54Shell26Block6
  · exact fast54Shell26Block7
  · exact fast54Shell26Block8
  · exact fast54Shell26Block9
  · exact fast54Shell26Block10
  · exact fast54Shell26Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell27 : weightedShellBall 2 18514 27 = fast54Shells 27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell28 : weightedShellBall 2 18514 28 = fast54Shells 28 := by decide +kernel

private def fast54Blocks29 : Fin 12 → Ball := ![⟨5101417770920500238556989,1090229999490442183982212,582⟩,⟨163605,774919,2014⟩,⟨0,0,807586⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell29Block0 : fourCells 2 18514 29 0 = fast54Blocks29 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell29Block1 : fourCells 2 18514 29 1 = fast54Blocks29 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell29Block2 : fourCells 2 18514 29 2 = fast54Blocks29 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell29Block3 : fourCells 2 18514 29 3 = fast54Blocks29 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell29Block4 : fourCells 2 18514 29 4 = fast54Blocks29 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell29Block5 : fourCells 2 18514 29 5 = fast54Blocks29 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell29Block6 : fourCells 2 18514 29 6 = fast54Blocks29 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell29Block7 : fourCells 2 18514 29 7 = fast54Blocks29 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell29Block8 : fourCells 2 18514 29 8 = fast54Blocks29 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell29Block9 : fourCells 2 18514 29 9 = fast54Blocks29 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell29Block10 : fourCells 2 18514 29 10 = fast54Blocks29 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell29Block11 : fourCells 2 18514 29 11 = fast54Blocks29 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell29 : weightedShellBall 2 18514 29 = fast54Shells 29 := by
  apply shell_from_blocks 2 18514 29 fast54Blocks29 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast54Shell29Block0
  · exact fast54Shell29Block1
  · exact fast54Shell29Block2
  · exact fast54Shell29Block3
  · exact fast54Shell29Block4
  · exact fast54Shell29Block5
  · exact fast54Shell29Block6
  · exact fast54Shell29Block7
  · exact fast54Shell29Block8
  · exact fast54Shell29Block9
  · exact fast54Shell29Block10
  · exact fast54Shell29Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell30 : weightedShellBall 2 18514 30 = fast54Shells 30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell31 : weightedShellBall 2 18514 31 = fast54Shells 31 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast54Blocks32 : Fin 12 → Ball := ![⟨373902171576097943897,72062991558919554537,935⟩,⟨0,0,3333⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell32Block0 : fourCells 2 18514 32 0 = fast54Blocks32 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell32Block1 : fourCells 2 18514 32 1 = fast54Blocks32 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell32Block2 : fourCells 2 18514 32 2 = fast54Blocks32 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell32Block3 : fourCells 2 18514 32 3 = fast54Blocks32 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell32Block4 : fourCells 2 18514 32 4 = fast54Blocks32 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell32Block5 : fourCells 2 18514 32 5 = fast54Blocks32 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell32Block6 : fourCells 2 18514 32 6 = fast54Blocks32 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell32Block7 : fourCells 2 18514 32 7 = fast54Blocks32 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell32Block8 : fourCells 2 18514 32 8 = fast54Blocks32 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell32Block9 : fourCells 2 18514 32 9 = fast54Blocks32 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell32Block10 : fourCells 2 18514 32 10 = fast54Blocks32 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell32Block11 : fourCells 2 18514 32 11 = fast54Blocks32 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell32 : weightedShellBall 2 18514 32 = fast54Shells 32 := by
  apply shell_from_blocks 2 18514 32 fast54Blocks32 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast54Shell32Block0
  · exact fast54Shell32Block1
  · exact fast54Shell32Block2
  · exact fast54Shell32Block3
  · exact fast54Shell32Block4
  · exact fast54Shell32Block5
  · exact fast54Shell32Block6
  · exact fast54Shell32Block7
  · exact fast54Shell32Block8
  · exact fast54Shell32Block9
  · exact fast54Shell32Block10
  · exact fast54Shell32Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell33 : weightedShellBall 2 18514 33 = fast54Shells 33 := by decide +kernel

private def fast54Blocks34 : Fin 12 → Ball := ![⟨657746452229553053,118983676181949890,1300⟩,⟨0,0,4697⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell34Block0 : fourCells 2 18514 34 0 = fast54Blocks34 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell34Block1 : fourCells 2 18514 34 1 = fast54Blocks34 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell34Block2 : fourCells 2 18514 34 2 = fast54Blocks34 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell34Block3 : fourCells 2 18514 34 3 = fast54Blocks34 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell34Block4 : fourCells 2 18514 34 4 = fast54Blocks34 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell34Block5 : fourCells 2 18514 34 5 = fast54Blocks34 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell34Block6 : fourCells 2 18514 34 6 = fast54Blocks34 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell34Block7 : fourCells 2 18514 34 7 = fast54Blocks34 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell34Block8 : fourCells 2 18514 34 8 = fast54Blocks34 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell34Block9 : fourCells 2 18514 34 9 = fast54Blocks34 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell34Block10 : fourCells 2 18514 34 10 = fast54Blocks34 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell34Block11 : fourCells 2 18514 34 11 = fast54Blocks34 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell34 : weightedShellBall 2 18514 34 = fast54Shells 34 := by
  apply shell_from_blocks 2 18514 34 fast54Blocks34 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast54Shell34Block0
  · exact fast54Shell34Block1
  · exact fast54Shell34Block2
  · exact fast54Shell34Block3
  · exact fast54Shell34Block4
  · exact fast54Shell34Block5
  · exact fast54Shell34Block6
  · exact fast54Shell34Block7
  · exact fast54Shell34Block8
  · exact fast54Shell34Block9
  · exact fast54Shell34Block10
  · exact fast54Shell34Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell35 : weightedShellBall 2 18514 35 = fast54Shells 35 := by decide +kernel

private def fast54Blocks36 : Fin 12 → Ball := ![⟨1160717979083346,197821652884540,1833⟩,⟨0,0,3974⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell36Block0 : fourCells 2 18514 36 0 = fast54Blocks36 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell36Block1 : fourCells 2 18514 36 1 = fast54Blocks36 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell36Block2 : fourCells 2 18514 36 2 = fast54Blocks36 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell36Block3 : fourCells 2 18514 36 3 = fast54Blocks36 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell36Block4 : fourCells 2 18514 36 4 = fast54Blocks36 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell36Block5 : fourCells 2 18514 36 5 = fast54Blocks36 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell36Block6 : fourCells 2 18514 36 6 = fast54Blocks36 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell36Block7 : fourCells 2 18514 36 7 = fast54Blocks36 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell36Block8 : fourCells 2 18514 36 8 = fast54Blocks36 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell36Block9 : fourCells 2 18514 36 9 = fast54Blocks36 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell36Block10 : fourCells 2 18514 36 10 = fast54Blocks36 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell36Block11 : fourCells 2 18514 36 11 = fast54Blocks36 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell36 : weightedShellBall 2 18514 36 = fast54Shells 36 := by
  apply shell_from_blocks 2 18514 36 fast54Blocks36 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast54Shell36Block0
  · exact fast54Shell36Block1
  · exact fast54Shell36Block2
  · exact fast54Shell36Block3
  · exact fast54Shell36Block4
  · exact fast54Shell36Block5
  · exact fast54Shell36Block6
  · exact fast54Shell36Block7
  · exact fast54Shell36Block8
  · exact fast54Shell36Block9
  · exact fast54Shell36Block10
  · exact fast54Shell36Block11

private def fast54Blocks37 : Fin 12 → Ball := ![⟨48812774693510,8085312530903,2176⟩,⟨0,0,2845⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell37Block0 : fourCells 2 18514 37 0 = fast54Blocks37 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell37Block1 : fourCells 2 18514 37 1 = fast54Blocks37 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell37Block2 : fourCells 2 18514 37 2 = fast54Blocks37 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell37Block3 : fourCells 2 18514 37 3 = fast54Blocks37 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell37Block4 : fourCells 2 18514 37 4 = fast54Blocks37 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell37Block5 : fourCells 2 18514 37 5 = fast54Blocks37 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell37Block6 : fourCells 2 18514 37 6 = fast54Blocks37 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell37Block7 : fourCells 2 18514 37 7 = fast54Blocks37 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell37Block8 : fourCells 2 18514 37 8 = fast54Blocks37 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell37Block9 : fourCells 2 18514 37 9 = fast54Blocks37 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell37Block10 : fourCells 2 18514 37 10 = fast54Blocks37 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell37Block11 : fourCells 2 18514 37 11 = fast54Blocks37 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell37 : weightedShellBall 2 18514 37 = fast54Shells 37 := by
  apply shell_from_blocks 2 18514 37 fast54Blocks37 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast54Shell37Block0
  · exact fast54Shell37Block1
  · exact fast54Shell37Block2
  · exact fast54Shell37Block3
  · exact fast54Shell37Block4
  · exact fast54Shell37Block5
  · exact fast54Shell37Block6
  · exact fast54Shell37Block7
  · exact fast54Shell37Block8
  · exact fast54Shell37Block9
  · exact fast54Shell37Block10
  · exact fast54Shell37Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell38 : weightedShellBall 2 18514 38 = fast54Shells 38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell39 : weightedShellBall 2 18514 39 = fast54Shells 39 := by decide +kernel

private def fast54Blocks40 : Fin 12 → Ball := ![⟨3644807221,556770267,3688⟩,⟨0,0,2078⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell40Block0 : fourCells 2 18514 40 0 = fast54Blocks40 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell40Block1 : fourCells 2 18514 40 1 = fast54Blocks40 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell40Block2 : fourCells 2 18514 40 2 = fast54Blocks40 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell40Block3 : fourCells 2 18514 40 3 = fast54Blocks40 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell40Block4 : fourCells 2 18514 40 4 = fast54Blocks40 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell40Block5 : fourCells 2 18514 40 5 = fast54Blocks40 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell40Block6 : fourCells 2 18514 40 6 = fast54Blocks40 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell40Block7 : fourCells 2 18514 40 7 = fast54Blocks40 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell40Block8 : fourCells 2 18514 40 8 = fast54Blocks40 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell40Block9 : fourCells 2 18514 40 9 = fast54Blocks40 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell40Block10 : fourCells 2 18514 40 10 = fast54Blocks40 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell40Block11 : fourCells 2 18514 40 11 = fast54Blocks40 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell40 : weightedShellBall 2 18514 40 = fast54Shells 40 := by
  apply shell_from_blocks 2 18514 40 fast54Blocks40 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast54Shell40Block0
  · exact fast54Shell40Block1
  · exact fast54Shell40Block2
  · exact fast54Shell40Block3
  · exact fast54Shell40Block4
  · exact fast54Shell40Block5
  · exact fast54Shell40Block6
  · exact fast54Shell40Block7
  · exact fast54Shell40Block8
  · exact fast54Shell40Block9
  · exact fast54Shell40Block10
  · exact fast54Shell40Block11

private def fast54Blocks41 : Fin 12 → Ball := ![⟨153668990,22880870,4414⟩,⟨0,0,4056⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell41Block0 : fourCells 2 18514 41 0 = fast54Blocks41 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell41Block1 : fourCells 2 18514 41 1 = fast54Blocks41 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell41Block2 : fourCells 2 18514 41 2 = fast54Blocks41 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell41Block3 : fourCells 2 18514 41 3 = fast54Blocks41 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell41Block4 : fourCells 2 18514 41 4 = fast54Blocks41 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell41Block5 : fourCells 2 18514 41 5 = fast54Blocks41 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell41Block6 : fourCells 2 18514 41 6 = fast54Blocks41 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell41Block7 : fourCells 2 18514 41 7 = fast54Blocks41 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell41Block8 : fourCells 2 18514 41 8 = fast54Blocks41 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell41Block9 : fourCells 2 18514 41 9 = fast54Blocks41 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell41Block10 : fourCells 2 18514 41 10 = fast54Blocks41 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell41Block11 : fourCells 2 18514 41 11 = fast54Blocks41 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell41 : weightedShellBall 2 18514 41 = fast54Shells 41 := by
  apply shell_from_blocks 2 18514 41 fast54Blocks41 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast54Shell41Block0
  · exact fast54Shell41Block1
  · exact fast54Shell41Block2
  · exact fast54Shell41Block3
  · exact fast54Shell41Block4
  · exact fast54Shell41Block5
  · exact fast54Shell41Block6
  · exact fast54Shell41Block7
  · exact fast54Shell41Block8
  · exact fast54Shell41Block9
  · exact fast54Shell41Block10
  · exact fast54Shell41Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell42 : weightedShellBall 2 18514 42 = fast54Shells 42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell43 : weightedShellBall 2 18514 43 = fast54Shells 43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell44 : weightedShellBall 2 18514 44 = fast54Shells 44 := by decide +kernel

private def fast54Blocks45 : Fin 12 → Ball := ![⟨431,67,9090⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell45Block0 : fourCells 2 18514 45 0 = fast54Blocks45 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell45Block1 : fourCells 2 18514 45 1 = fast54Blocks45 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell45Block2 : fourCells 2 18514 45 2 = fast54Blocks45 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell45Block3 : fourCells 2 18514 45 3 = fast54Blocks45 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell45Block4 : fourCells 2 18514 45 4 = fast54Blocks45 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell45Block5 : fourCells 2 18514 45 5 = fast54Blocks45 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell45Block6 : fourCells 2 18514 45 6 = fast54Blocks45 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell45Block7 : fourCells 2 18514 45 7 = fast54Blocks45 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell45Block8 : fourCells 2 18514 45 8 = fast54Blocks45 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell45Block9 : fourCells 2 18514 45 9 = fast54Blocks45 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell45Block10 : fourCells 2 18514 45 10 = fast54Blocks45 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell45Block11 : fourCells 2 18514 45 11 = fast54Blocks45 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell45 : weightedShellBall 2 18514 45 = fast54Shells 45 := by
  apply shell_from_blocks 2 18514 45 fast54Blocks45 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast54Shell45Block0
  · exact fast54Shell45Block1
  · exact fast54Shell45Block2
  · exact fast54Shell45Block3
  · exact fast54Shell45Block4
  · exact fast54Shell45Block5
  · exact fast54Shell45Block6
  · exact fast54Shell45Block7
  · exact fast54Shell45Block8
  · exact fast54Shell45Block9
  · exact fast54Shell45Block10
  · exact fast54Shell45Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell46 : weightedShellBall 2 18514 46 = fast54Shells 46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell47 : weightedShellBall 2 18514 47 = fast54Shells 47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell48 : weightedShellBall 2 18514 48 = fast54Shells 48 := by decide +kernel

private def fast54Blocks49 : Fin 12 → Ball := ![⟨0,0,12854⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell49Block0 : fourCells 2 18514 49 0 = fast54Blocks49 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell49Block1 : fourCells 2 18514 49 1 = fast54Blocks49 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell49Block2 : fourCells 2 18514 49 2 = fast54Blocks49 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell49Block3 : fourCells 2 18514 49 3 = fast54Blocks49 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell49Block4 : fourCells 2 18514 49 4 = fast54Blocks49 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell49Block5 : fourCells 2 18514 49 5 = fast54Blocks49 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell49Block6 : fourCells 2 18514 49 6 = fast54Blocks49 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell49Block7 : fourCells 2 18514 49 7 = fast54Blocks49 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell49Block8 : fourCells 2 18514 49 8 = fast54Blocks49 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell49Block9 : fourCells 2 18514 49 9 = fast54Blocks49 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell49Block10 : fourCells 2 18514 49 10 = fast54Blocks49 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell49Block11 : fourCells 2 18514 49 11 = fast54Blocks49 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell49 : weightedShellBall 2 18514 49 = fast54Shells 49 := by
  apply shell_from_blocks 2 18514 49 fast54Blocks49 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast54Shell49Block0
  · exact fast54Shell49Block1
  · exact fast54Shell49Block2
  · exact fast54Shell49Block3
  · exact fast54Shell49Block4
  · exact fast54Shell49Block5
  · exact fast54Shell49Block6
  · exact fast54Shell49Block7
  · exact fast54Shell49Block8
  · exact fast54Shell49Block9
  · exact fast54Shell49Block10
  · exact fast54Shell49Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast54Blocks50 : Fin 12 → Ball := ![⟨0,0,13592⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell50Block0 : fourCells 2 18514 50 0 = fast54Blocks50 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell50Block1 : fourCells 2 18514 50 1 = fast54Blocks50 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell50Block2 : fourCells 2 18514 50 2 = fast54Blocks50 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell50Block3 : fourCells 2 18514 50 3 = fast54Blocks50 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell50Block4 : fourCells 2 18514 50 4 = fast54Blocks50 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell50Block5 : fourCells 2 18514 50 5 = fast54Blocks50 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell50Block6 : fourCells 2 18514 50 6 = fast54Blocks50 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell50Block7 : fourCells 2 18514 50 7 = fast54Blocks50 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell50Block8 : fourCells 2 18514 50 8 = fast54Blocks50 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell50Block9 : fourCells 2 18514 50 9 = fast54Blocks50 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell50Block10 : fourCells 2 18514 50 10 = fast54Blocks50 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell50Block11 : fourCells 2 18514 50 11 = fast54Blocks50 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell50 : weightedShellBall 2 18514 50 = fast54Shells 50 := by
  apply shell_from_blocks 2 18514 50 fast54Blocks50 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast54Shell50Block0
  · exact fast54Shell50Block1
  · exact fast54Shell50Block2
  · exact fast54Shell50Block3
  · exact fast54Shell50Block4
  · exact fast54Shell50Block5
  · exact fast54Shell50Block6
  · exact fast54Shell50Block7
  · exact fast54Shell50Block8
  · exact fast54Shell50Block9
  · exact fast54Shell50Block10
  · exact fast54Shell50Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell51 : weightedShellBall 2 18514 51 = fast54Shells 51 := by decide +kernel

private def fast54Blocks52 : Fin 12 → Ball := ![⟨0,0,10843⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell52Block0 : fourCells 2 18514 52 0 = fast54Blocks52 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell52Block1 : fourCells 2 18514 52 1 = fast54Blocks52 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell52Block2 : fourCells 2 18514 52 2 = fast54Blocks52 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell52Block3 : fourCells 2 18514 52 3 = fast54Blocks52 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell52Block4 : fourCells 2 18514 52 4 = fast54Blocks52 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell52Block5 : fourCells 2 18514 52 5 = fast54Blocks52 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell52Block6 : fourCells 2 18514 52 6 = fast54Blocks52 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell52Block7 : fourCells 2 18514 52 7 = fast54Blocks52 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell52Block8 : fourCells 2 18514 52 8 = fast54Blocks52 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell52Block9 : fourCells 2 18514 52 9 = fast54Blocks52 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell52Block10 : fourCells 2 18514 52 10 = fast54Blocks52 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell52Block11 : fourCells 2 18514 52 11 = fast54Blocks52 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell52 : weightedShellBall 2 18514 52 = fast54Shells 52 := by
  apply shell_from_blocks 2 18514 52 fast54Blocks52 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast54Shell52Block0
  · exact fast54Shell52Block1
  · exact fast54Shell52Block2
  · exact fast54Shell52Block3
  · exact fast54Shell52Block4
  · exact fast54Shell52Block5
  · exact fast54Shell52Block6
  · exact fast54Shell52Block7
  · exact fast54Shell52Block8
  · exact fast54Shell52Block9
  · exact fast54Shell52Block10
  · exact fast54Shell52Block11

private def fast54Blocks53 : Fin 12 → Ball := ![⟨0,0,13158⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell53Block0 : fourCells 2 18514 53 0 = fast54Blocks53 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell53Block1 : fourCells 2 18514 53 1 = fast54Blocks53 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell53Block2 : fourCells 2 18514 53 2 = fast54Blocks53 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell53Block3 : fourCells 2 18514 53 3 = fast54Blocks53 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell53Block4 : fourCells 2 18514 53 4 = fast54Blocks53 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell53Block5 : fourCells 2 18514 53 5 = fast54Blocks53 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell53Block6 : fourCells 2 18514 53 6 = fast54Blocks53 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell53Block7 : fourCells 2 18514 53 7 = fast54Blocks53 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell53Block8 : fourCells 2 18514 53 8 = fast54Blocks53 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell53Block9 : fourCells 2 18514 53 9 = fast54Blocks53 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell53Block10 : fourCells 2 18514 53 10 = fast54Blocks53 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell53Block11 : fourCells 2 18514 53 11 = fast54Blocks53 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell53 : weightedShellBall 2 18514 53 = fast54Shells 53 := by
  apply shell_from_blocks 2 18514 53 fast54Blocks53 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast54Shell53Block0
  · exact fast54Shell53Block1
  · exact fast54Shell53Block2
  · exact fast54Shell53Block3
  · exact fast54Shell53Block4
  · exact fast54Shell53Block5
  · exact fast54Shell53Block6
  · exact fast54Shell53Block7
  · exact fast54Shell53Block8
  · exact fast54Shell53Block9
  · exact fast54Shell53Block10
  · exact fast54Shell53Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell54 : weightedShellBall 2 18514 54 = fast54Shells 54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell55 : weightedShellBall 2 18514 55 = fast54Shells 55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell56 : weightedShellBall 2 18514 56 = fast54Shells 56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell57 : weightedShellBall 2 18514 57 = fast54Shells 57 := by decide +kernel

private def fast54Blocks58 : Fin 12 → Ball := ![⟨0,0,15621⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell58Block0 : fourCells 2 18514 58 0 = fast54Blocks58 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell58Block1 : fourCells 2 18514 58 1 = fast54Blocks58 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell58Block2 : fourCells 2 18514 58 2 = fast54Blocks58 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell58Block3 : fourCells 2 18514 58 3 = fast54Blocks58 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell58Block4 : fourCells 2 18514 58 4 = fast54Blocks58 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell58Block5 : fourCells 2 18514 58 5 = fast54Blocks58 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell58Block6 : fourCells 2 18514 58 6 = fast54Blocks58 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell58Block7 : fourCells 2 18514 58 7 = fast54Blocks58 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell58Block8 : fourCells 2 18514 58 8 = fast54Blocks58 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell58Block9 : fourCells 2 18514 58 9 = fast54Blocks58 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell58Block10 : fourCells 2 18514 58 10 = fast54Blocks58 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell58Block11 : fourCells 2 18514 58 11 = fast54Blocks58 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell58 : weightedShellBall 2 18514 58 = fast54Shells 58 := by
  apply shell_from_blocks 2 18514 58 fast54Blocks58 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast54Shell58Block0
  · exact fast54Shell58Block1
  · exact fast54Shell58Block2
  · exact fast54Shell58Block3
  · exact fast54Shell58Block4
  · exact fast54Shell58Block5
  · exact fast54Shell58Block6
  · exact fast54Shell58Block7
  · exact fast54Shell58Block8
  · exact fast54Shell58Block9
  · exact fast54Shell58Block10
  · exact fast54Shell58Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell59 : weightedShellBall 2 18514 59 = fast54Shells 59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shell60 : weightedShellBall 2 18514 60 = fast54Shells 60 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast54Shells_correct : ∀ n : Fin 61, weightedShellBall 2 18514 n.val = fast54Shells n := by
  intro n
  fin_cases n
  · exact fast54Shell0
  · exact fast54Shell1
  · exact fast54Shell2
  · exact fast54Shell3
  · exact fast54Shell4
  · exact fast54Shell5
  · exact fast54Shell6
  · exact fast54Shell7
  · exact fast54Shell8
  · exact fast54Shell9
  · exact fast54Shell10
  · exact fast54Shell11
  · exact fast54Shell12
  · exact fast54Shell13
  · exact fast54Shell14
  · exact fast54Shell15
  · exact fast54Shell16
  · exact fast54Shell17
  · exact fast54Shell18
  · exact fast54Shell19
  · exact fast54Shell20
  · exact fast54Shell21
  · exact fast54Shell22
  · exact fast54Shell23
  · exact fast54Shell24
  · exact fast54Shell25
  · exact fast54Shell26
  · exact fast54Shell27
  · exact fast54Shell28
  · exact fast54Shell29
  · exact fast54Shell30
  · exact fast54Shell31
  · exact fast54Shell32
  · exact fast54Shell33
  · exact fast54Shell34
  · exact fast54Shell35
  · exact fast54Shell36
  · exact fast54Shell37
  · exact fast54Shell38
  · exact fast54Shell39
  · exact fast54Shell40
  · exact fast54Shell41
  · exact fast54Shell42
  · exact fast54Shell43
  · exact fast54Shell44
  · exact fast54Shell45
  · exact fast54Shell46
  · exact fast54Shell47
  · exact fast54Shell48
  · exact fast54Shell49
  · exact fast54Shell50
  · exact fast54Shell51
  · exact fast54Shell52
  · exact fast54Shell53
  · exact fast54Shell54
  · exact fast54Shell55
  · exact fast54Shell56
  · exact fast54Shell57
  · exact fast54Shell58
  · exact fast54Shell59
  · exact fast54Shell60

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private def endpointCert54 : endpointGuard 2 7 false := by
  have h := endpointSum_eq_table 2 18514 fast54Shells fast54Shells_correct
  unfold endpointGuard
  rw [show endpointMilli 2 7 false = 18514 by decide, h]
  decide +kernel

end A263979EndpointRuntime
namespace A263979EndpointRuntime

def fast55Shells : Fin 61 → Ball := ![⟨0,0,0⟩,⟨-2841450033731650371993294668408587975371007542754569716228630468,15344494826422503491146014279038335936788869773452917065813877840,93731460326608⟩,⟨592589150684554384966691535499543647068529344762721225079469568,-44339861545271254910258374688232863629505045603754238073502594816,70062952746240⟩,⟨0,0,0⟩,⟨1688988561186421791481640416277140260068834501434592162602991616,4799838940662385735187348473337213120863087486036442696349007872,52033894383616⟩,⟨560426733770567341172038597312115260705635990340765446532987072,1039746700954600042937457308607243492579690340424128229047094808,344361172403024⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-599543781916472884488302226085429525344019230985947173617664,-553181608633773721950864929513682434622394252069411096625152,35946384850944⟩,⟨51193705183477896576870312534622928814947971229162543705784,40619900406197245089212867535135629503944577800569561876880,104958154106244⟩,⟨-6018889800981584995115959968582305038673430417219374775808,-4193778841682290503181827241064193641016214228599686103552,256517829324288⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1918184484992172621281746197092113224068376568876258088,981767423511273393480644999437683182505111404452721544,1803480543309368⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨321112798504338932939957020237804277206268573122560,130131174379349878622385390749320361218995667337216,23868341223424⟩,⟨-37201385899781492604749380191584041988849190323440,-14100443150332175894661234415980525419561403141920,95507221376896⟩,⟨-1101067760876654708966267000586630795375191957760,-392001833765924601733859498947991274667500688128,71275744516608⟩,⟨0,0,0⟩,⟨5303603695039704048425108493203243510443048960,1683972204493608032613289469040583260900851712,181642934681600⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨2081517183325846151766035016874931042892,520431623015456375591177958290450214672,1235776193634048⟩,⟨-124276514085995046264393970429814016000,-29806238317909521557568967641979843584,1239665926030336⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-3539138113442719848765928371313496,-756394306296791272154125915541952,562102299220264⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-1605891440678587763470500888576,-309523746697797301388886147072,18330920419328⟩,⟨0,0,0⟩,⟨7963657695783656501539985920,1440671411823141303079099392,72608855778816⟩,⟨0,0,0⟩,⟨10106491009369872924573696,1722546638597945604243456,50562300100608⟩,⟨-400281710272484008680208,-66305956167077318409824,41174062148312⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-89836360029335191552,-13723885950799446016,142144020938752⟩,⟨-1404571167471486280,-209147988535932320,77418006197840⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨21536297899704,3347869975128,454260984237144⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,711663622726616⟩,⟨0,0,1073063950927872⟩,⟨0,0,0⟩,⟨0,0,1227801079414784⟩,⟨0,0,2287523424146256⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,693581429687808⟩,⟨0,0,0⟩,⟨0,0,0⟩]

end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell0 : weightedShellBall 2 18515 0 = fast55Shells 0 := by decide +kernel

private def fast55Blocks1 : Fin 12 → Ball := ![⟨10447438194427037091627751223743124736737538226362445423125535302,1022955778776826180488652866549116792552905656424025257399811988,3446⟩,⟨-6815881544261524799225994624436045617212070969147470452133054828,-12251510910089141495596004410204037255665558361155440587184787824,5866⟩,⟨4799000729708094378555085251941365002197847956090774495311365709,12787954003537297072113343666199562877480959904470458800070878660,12237⟩,⟨-8645084843153571075886562873017837515569279351182999049823080912,-218657232964469264805416906458259382420801143206797016245648909,7217⟩,⟨-444148125715475944764319549312072669344645873169933598230875194,2471128431334365051011885620312922624441675840012691181497533304,95641⟩,⟨-51700674236127435760999078078746695938789860871603782640507445,23676971355340497669809149810487948574590671430590978424417012,488920⟩,⟨13771320064519515403638143259657318926061610297484492656126,576653245717122042267767323991646402317653698347158611340521,12163431⟩,⟨-16521449694880570563351561459898609957165815159020577193,11409346590709832333809886270553592603617004689170044854,67151960⟩,⟨40367821915470182666914156619361725932877237098894,344119152111529519683657232343987623527301120200888,2957537616⟩,⟨-32562916299448350787790552317580715755592,21952896226494424453186605084646072835122,16845270546⟩,⟨102060500310612046913340037516,2310620737443843736857516843844,3903693157600⟩,⟨0,0,19509289187172⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell1Block0 : fourCells 2 18515 1 0 = fast55Blocks1 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell1Block1 : fourCells 2 18515 1 1 = fast55Blocks1 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell1Block2 : fourCells 2 18515 1 2 = fast55Blocks1 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell1Block3 : fourCells 2 18515 1 3 = fast55Blocks1 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell1Block4 : fourCells 2 18515 1 4 = fast55Blocks1 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell1Block5 : fourCells 2 18515 1 5 = fast55Blocks1 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell1Block6 : fourCells 2 18515 1 6 = fast55Blocks1 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell1Block7 : fourCells 2 18515 1 7 = fast55Blocks1 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell1Block8 : fourCells 2 18515 1 8 = fast55Blocks1 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell1Block9 : fourCells 2 18515 1 9 = fast55Blocks1 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell1Block10 : fourCells 2 18515 1 10 = fast55Blocks1 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell1Block11 : fourCells 2 18515 1 11 = fast55Blocks1 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell1 : weightedShellBall 2 18515 1 = fast55Shells 1 := by
  apply shell_from_blocks 2 18515 1 fast55Blocks1 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast55Shell1Block0
  · exact fast55Shell1Block1
  · exact fast55Shell1Block2
  · exact fast55Shell1Block3
  · exact fast55Shell1Block4
  · exact fast55Shell1Block5
  · exact fast55Shell1Block6
  · exact fast55Shell1Block7
  · exact fast55Shell1Block8
  · exact fast55Shell1Block9
  · exact fast55Shell1Block10
  · exact fast55Shell1Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast55Blocks2 : Fin 12 → Ball := ![⟨88451073281917247856410947834054617678937983959447557547329959,122270645338480078792616817174596427811447876798733491738198335,147⟩,⟨-92762853952397737536364178712428556564873230049825395888043286,22893628497516714649304843537109056544321592595548482173452862,141⟩,⟨2477007495035615313138257570325916270285086131724338026424377,27629048955574966232718045690982818200284519112969399592975000,1172⟩,⟨-481857301098995327189864105767465154517365038324444582627768,403156372930892107158473348740352513430271273457773208136709,5108⟩,⟨1829249449936840993233583908624886433670288095312279637842,6104826923338676887685991962465711837269034966532620076883,139754⟩,⟨-142769041920491332501522184200850691747589571748377537,169786299768135030847678606551972302916522072126779648,715159⟩,⟨1434207227080470240048232906668417309538660375416,3549266375550588902392512540751062311183255834655,36627849⟩,⟨-282949356101348958223994857145687138747,328945937479381963169683058292518424269,192925365⟩,⟨7829274659281040431606953066,24324956331912097765240741150,43125018366⟩,⟨0,0,230327976104⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell2Block0 : fourCells 2 18515 2 0 = fast55Blocks2 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell2Block1 : fourCells 2 18515 2 1 = fast55Blocks2 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell2Block2 : fourCells 2 18515 2 2 = fast55Blocks2 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell2Block3 : fourCells 2 18515 2 3 = fast55Blocks2 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell2Block4 : fourCells 2 18515 2 4 = fast55Blocks2 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell2Block5 : fourCells 2 18515 2 5 = fast55Blocks2 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell2Block6 : fourCells 2 18515 2 6 = fast55Blocks2 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell2Block7 : fourCells 2 18515 2 7 = fast55Blocks2 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell2Block8 : fourCells 2 18515 2 8 = fast55Blocks2 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell2Block9 : fourCells 2 18515 2 9 = fast55Blocks2 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell2Block10 : fourCells 2 18515 2 10 = fast55Blocks2 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell2Block11 : fourCells 2 18515 2 11 = fast55Blocks2 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell2 : weightedShellBall 2 18515 2 = fast55Shells 2 := by
  apply shell_from_blocks 2 18515 2 fast55Blocks2 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast55Shell2Block0
  · exact fast55Shell2Block1
  · exact fast55Shell2Block2
  · exact fast55Shell2Block3
  · exact fast55Shell2Block4
  · exact fast55Shell2Block5
  · exact fast55Shell2Block6
  · exact fast55Shell2Block7
  · exact fast55Shell2Block8
  · exact fast55Shell2Block9
  · exact fast55Shell2Block10
  · exact fast55Shell2Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell3 : weightedShellBall 2 18515 3 = fast55Shells 3 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast55Blocks4 : Fin 12 → Ball := ![⟨107008920258579540125103216066962387251870798081863595819165,287197120025115324598779766195200379511530248391894807042902,78⟩,⟨-3958543599241542658330536691228300628136215453655694555259,5702079605541574540571968618611121484546762797124032798550,121⟩,⟨37305103121893661324625313067855368236869061133765843473,59717861617397209060751727590619017331158318130479609616,1657⟩,⟨-1026009590765665655734581741836680717840067775387420,2225855257919722823225187994987615089065874919136277,7421⟩,⟨25639059057248297761906617622090451292595128178,33637576791296410565210554301698562639468501275,419883⟩,⟨-2055438191962100561351431252553223086,4330916180199844763638840478233480254,2055713⟩,⟨154404115476681137248174448,236371340083591512032596959,533040576⟩,⟨0,0,2640371425⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell4Block0 : fourCells 2 18515 4 0 = fast55Blocks4 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell4Block1 : fourCells 2 18515 4 1 = fast55Blocks4 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell4Block2 : fourCells 2 18515 4 2 = fast55Blocks4 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell4Block3 : fourCells 2 18515 4 3 = fast55Blocks4 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell4Block4 : fourCells 2 18515 4 4 = fast55Blocks4 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell4Block5 : fourCells 2 18515 4 5 = fast55Blocks4 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell4Block6 : fourCells 2 18515 4 6 = fast55Blocks4 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell4Block7 : fourCells 2 18515 4 7 = fast55Blocks4 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell4Block8 : fourCells 2 18515 4 8 = fast55Blocks4 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell4Block9 : fourCells 2 18515 4 9 = fast55Blocks4 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell4Block10 : fourCells 2 18515 4 10 = fast55Blocks4 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell4Block11 : fourCells 2 18515 4 11 = fast55Blocks4 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell4 : weightedShellBall 2 18515 4 = fast55Shells 4 := by
  apply shell_from_blocks 2 18515 4 fast55Blocks4 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast55Shell4Block0
  · exact fast55Shell4Block1
  · exact fast55Shell4Block2
  · exact fast55Shell4Block3
  · exact fast55Shell4Block4
  · exact fast55Shell4Block5
  · exact fast55Shell4Block6
  · exact fast55Shell4Block7
  · exact fast55Shell4Block8
  · exact fast55Shell4Block9
  · exact fast55Shell4Block10
  · exact fast55Shell4Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast55Blocks5 : Fin 12 → Ball := ![⟨5983800433906806348242044022604230692027038028265472485885,11008899639190631377070352962752268427402164730252004994589,79⟩,⟨-23406383749717753915576878339550083462948972023428551059,49327332151974303217554647201990262695894502926807303528,126⟩,⟨70658592538724319762490645596348366637847292035591235,84746307399230136228279576984982338882811913656601348,2089⟩,⟨-52195452740227186175216194801872064656959785324,151833286587734970916300369134079207077326268426,9353⟩,⟨78831921882425146202069051293098313589045,88292490883416576684291297752954268609048,788010⟩,⟨-9487353187570031379192142262,23009076950687576626675784731,3794185⟩,⟨1582769340435608,2229022342088197,2251709754⟩,⟨0,0,1406178030⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell5Block0 : fourCells 2 18515 5 0 = fast55Blocks5 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell5Block1 : fourCells 2 18515 5 1 = fast55Blocks5 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell5Block2 : fourCells 2 18515 5 2 = fast55Blocks5 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell5Block3 : fourCells 2 18515 5 3 = fast55Blocks5 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell5Block4 : fourCells 2 18515 5 4 = fast55Blocks5 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell5Block5 : fourCells 2 18515 5 5 = fast55Blocks5 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell5Block6 : fourCells 2 18515 5 6 = fast55Blocks5 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell5Block7 : fourCells 2 18515 5 7 = fast55Blocks5 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell5Block8 : fourCells 2 18515 5 8 = fast55Blocks5 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell5Block9 : fourCells 2 18515 5 9 = fast55Blocks5 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell5Block10 : fourCells 2 18515 5 10 = fast55Blocks5 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell5Block11 : fourCells 2 18515 5 11 = fast55Blocks5 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell5 : weightedShellBall 2 18515 5 = fast55Shells 5 := by
  apply shell_from_blocks 2 18515 5 fast55Blocks5 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast55Shell5Block0
  · exact fast55Shell5Block1
  · exact fast55Shell5Block2
  · exact fast55Shell5Block3
  · exact fast55Shell5Block4
  · exact fast55Shell5Block5
  · exact fast55Shell5Block6
  · exact fast55Shell5Block7
  · exact fast55Shell5Block8
  · exact fast55Shell5Block9
  · exact fast55Shell5Block10
  · exact fast55Shell5Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell6 : weightedShellBall 2 18515 6 = fast55Shells 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell7 : weightedShellBall 2 18515 7 = fast55Shells 7 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast55Blocks8 : Fin 12 → Ball := ![⟨571773945135945676785388690628983577247703384852066974,527528379147951656050008914989116175154450873815385708,86⟩,⟨-4439132498004523722802023552028503300889841826906,26713030726023162053722260336779766187101646382952,149⟩,⟨371362436398096996187568836915078448098918711,283646198023524421806992967268192902551796474,4744⟩,⟨-9267140008663286649679905582147545,52148812746373916807638070240249364,21126⟩,⟨2335040486066911945365755,2068347098191097436160379,6097112⟩,⟨0,0,28157927⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell8Block0 : fourCells 2 18515 8 0 = fast55Blocks8 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell8Block1 : fourCells 2 18515 8 1 = fast55Blocks8 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell8Block2 : fourCells 2 18515 8 2 = fast55Blocks8 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell8Block3 : fourCells 2 18515 8 3 = fast55Blocks8 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell8Block4 : fourCells 2 18515 8 4 = fast55Blocks8 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell8Block5 : fourCells 2 18515 8 5 = fast55Blocks8 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell8Block6 : fourCells 2 18515 8 6 = fast55Blocks8 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell8Block7 : fourCells 2 18515 8 7 = fast55Blocks8 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell8Block8 : fourCells 2 18515 8 8 = fast55Blocks8 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell8Block9 : fourCells 2 18515 8 9 = fast55Blocks8 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell8Block10 : fourCells 2 18515 8 10 = fast55Blocks8 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell8Block11 : fourCells 2 18515 8 11 = fast55Blocks8 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell8 : weightedShellBall 2 18515 8 = fast55Shells 8 := by
  apply shell_from_blocks 2 18515 8 fast55Blocks8 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast55Shell8Block0
  · exact fast55Shell8Block1
  · exact fast55Shell8Block2
  · exact fast55Shell8Block3
  · exact fast55Shell8Block4
  · exact fast55Shell8Block5
  · exact fast55Shell8Block6
  · exact fast55Shell8Block7
  · exact fast55Shell8Block8
  · exact fast55Shell8Block9
  · exact fast55Shell8Block10
  · exact fast55Shell8Block11

private def fast55Blocks9 : Fin 12 → Ball := ![⟨24082520763409306394057959739693801321527691277540144,19108160293336749822791146036554092793204382094816349,87⟩,⟨-23749572197598788224410800935869374396371680368,216932569484582961095129795797162624520592908285,165⟩,⟨637638437664632356372585093423088820037289,444971602631046478060436933248569607510528,6425⟩,⟨-555401953232831777508663233166,3752278711720639560037258111077,28519⟩,⟨7356786557388521907,6238358534128158181,12459056⟩,⟨0,0,36880069⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell9Block0 : fourCells 2 18515 9 0 = fast55Blocks9 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell9Block1 : fourCells 2 18515 9 1 = fast55Blocks9 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell9Block2 : fourCells 2 18515 9 2 = fast55Blocks9 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell9Block3 : fourCells 2 18515 9 3 = fast55Blocks9 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell9Block4 : fourCells 2 18515 9 4 = fast55Blocks9 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell9Block5 : fourCells 2 18515 9 5 = fast55Blocks9 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell9Block6 : fourCells 2 18515 9 6 = fast55Blocks9 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell9Block7 : fourCells 2 18515 9 7 = fast55Blocks9 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell9Block8 : fourCells 2 18515 9 8 = fast55Blocks9 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell9Block9 : fourCells 2 18515 9 9 = fast55Blocks9 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell9Block10 : fourCells 2 18515 9 10 = fast55Blocks9 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell9Block11 : fourCells 2 18515 9 11 = fast55Blocks9 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell9 : weightedShellBall 2 18515 9 = fast55Shells 9 := by
  apply shell_from_blocks 2 18515 9 fast55Blocks9 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast55Shell9Block0
  · exact fast55Shell9Block1
  · exact fast55Shell9Block2
  · exact fast55Shell9Block3
  · exact fast55Shell9Block4
  · exact fast55Shell9Block5
  · exact fast55Shell9Block6
  · exact fast55Shell9Block7
  · exact fast55Shell9Block8
  · exact fast55Shell9Block9
  · exact fast55Shell9Block10
  · exact fast55Shell9Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast55Blocks10 : Fin 12 → Ball := ![⟨1000225089174985252119294668911856691869953746295024,696924486862801589322864661635521273002689684780343,91⟩,⟨-113208912140201133230228168282902090114844457,1770276002871229686469580854593135647575413767,170⟩,⟨1097669464111998979083602772571840139611,710866515176523265124128401348763087268,8798⟩,⟨-33966922906968515554299150,272873516018808812050498366,38896⟩,⟨23370117902675,19135161584313,25736389⟩,⟨0,0,16844039⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell10Block0 : fourCells 2 18515 10 0 = fast55Blocks10 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell10Block1 : fourCells 2 18515 10 1 = fast55Blocks10 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell10Block2 : fourCells 2 18515 10 2 = fast55Blocks10 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell10Block3 : fourCells 2 18515 10 3 = fast55Blocks10 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell10Block4 : fourCells 2 18515 10 4 = fast55Blocks10 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell10Block5 : fourCells 2 18515 10 5 = fast55Blocks10 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell10Block6 : fourCells 2 18515 10 6 = fast55Blocks10 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell10Block7 : fourCells 2 18515 10 7 = fast55Blocks10 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell10Block8 : fourCells 2 18515 10 8 = fast55Blocks10 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell10Block9 : fourCells 2 18515 10 9 = fast55Blocks10 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell10Block10 : fourCells 2 18515 10 10 = fast55Blocks10 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell10Block11 : fourCells 2 18515 10 11 = fast55Blocks10 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell10 : weightedShellBall 2 18515 10 = fast55Shells 10 := by
  apply shell_from_blocks 2 18515 10 fast55Blocks10 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast55Shell10Block0
  · exact fast55Shell10Block1
  · exact fast55Shell10Block2
  · exact fast55Shell10Block3
  · exact fast55Shell10Block4
  · exact fast55Shell10Block5
  · exact fast55Shell10Block6
  · exact fast55Shell10Block7
  · exact fast55Shell10Block8
  · exact fast55Shell10Block9
  · exact fast55Shell10Block10
  · exact fast55Shell10Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell11 : weightedShellBall 2 18515 11 = fast55Shells 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell12 : weightedShellBall 2 18515 12 = fast55Shells 12 := by decide +kernel

private def fast55Blocks13 : Fin 12 → Ball := ![⟨69385986714558137659506545165586330370735541106,35513215783751445714623181611545156301380593303,105⟩,⟨31177764265016514985927800867470390626,993948889274302256951687050799040462036,221⟩,⟨5729141853141421732765833301240,3149521415415439193335350389119,23721⟩,⟨-8396194821151,110237107748015,103316⟩,⟨0,0,65109468⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell13Block0 : fourCells 2 18515 13 0 = fast55Blocks13 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell13Block1 : fourCells 2 18515 13 1 = fast55Blocks13 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell13Block2 : fourCells 2 18515 13 2 = fast55Blocks13 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell13Block3 : fourCells 2 18515 13 3 = fast55Blocks13 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell13Block4 : fourCells 2 18515 13 4 = fast55Blocks13 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell13Block5 : fourCells 2 18515 13 5 = fast55Blocks13 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell13Block6 : fourCells 2 18515 13 6 = fast55Blocks13 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell13Block7 : fourCells 2 18515 13 7 = fast55Blocks13 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell13Block8 : fourCells 2 18515 13 8 = fast55Blocks13 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell13Block9 : fourCells 2 18515 13 9 = fast55Blocks13 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell13Block10 : fourCells 2 18515 13 10 = fast55Blocks13 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell13Block11 : fourCells 2 18515 13 11 = fast55Blocks13 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell13 : weightedShellBall 2 18515 13 = fast55Shells 13 := by
  apply shell_from_blocks 2 18515 13 fast55Blocks13 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast55Shell13Block0
  · exact fast55Shell13Block1
  · exact fast55Shell13Block2
  · exact fast55Shell13Block3
  · exact fast55Shell13Block4
  · exact fast55Shell13Block5
  · exact fast55Shell13Block6
  · exact fast55Shell13Block7
  · exact fast55Shell13Block8
  · exact fast55Shell13Block9
  · exact fast55Shell13Block10
  · exact fast55Shell13Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell14 : weightedShellBall 2 18515 14 = fast55Shells 14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell15 : weightedShellBall 2 18515 15 = fast55Shells 15 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast55Blocks16 : Fin 12 → Ball := ![⟨4784953571867276446458486135107370959297113,1939105605188637126023777043828441070532739,127⟩,⟨53400573761706596106296575192363,582753649140640181331229167075793,305⟩,⟨30917766466702635481939,15228056115249886490062,67240⟩,⟨0,0,287994⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell16Block0 : fourCells 2 18515 16 0 = fast55Blocks16 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell16Block1 : fourCells 2 18515 16 1 = fast55Blocks16 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell16Block2 : fourCells 2 18515 16 2 = fast55Blocks16 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell16Block3 : fourCells 2 18515 16 3 = fast55Blocks16 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell16Block4 : fourCells 2 18515 16 4 = fast55Blocks16 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell16Block5 : fourCells 2 18515 16 5 = fast55Blocks16 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell16Block6 : fourCells 2 18515 16 6 = fast55Blocks16 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell16Block7 : fourCells 2 18515 16 7 = fast55Blocks16 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell16Block8 : fourCells 2 18515 16 8 = fast55Blocks16 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell16Block9 : fourCells 2 18515 16 9 = fast55Blocks16 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell16Block10 : fourCells 2 18515 16 10 = fast55Blocks16 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell16Block11 : fourCells 2 18515 16 11 = fast55Blocks16 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell16 : weightedShellBall 2 18515 16 = fast55Shells 16 := by
  apply shell_from_blocks 2 18515 16 fast55Blocks16 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast55Shell16Block0
  · exact fast55Shell16Block1
  · exact fast55Shell16Block2
  · exact fast55Shell16Block3
  · exact fast55Shell16Block4
  · exact fast55Shell16Block5
  · exact fast55Shell16Block6
  · exact fast55Shell16Block7
  · exact fast55Shell16Block8
  · exact fast55Shell16Block9
  · exact fast55Shell16Block10
  · exact fast55Shell16Block11

private def fast55Blocks17 : Fin 12 → Ball := ![⟨196645290250543265325793937404277856262964,74534474152458665055695208271562527154337,138⟩,⟨526480113141198459233487863660,4915814137324444124602546329577,344⟩,⟨54574809646598937346,26108641073787702546,95919⟩,⟨0,0,408447⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell17Block0 : fourCells 2 18515 17 0 = fast55Blocks17 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell17Block1 : fourCells 2 18515 17 1 = fast55Blocks17 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell17Block2 : fourCells 2 18515 17 2 = fast55Blocks17 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell17Block3 : fourCells 2 18515 17 3 = fast55Blocks17 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell17Block4 : fourCells 2 18515 17 4 = fast55Blocks17 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell17Block5 : fourCells 2 18515 17 5 = fast55Blocks17 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell17Block6 : fourCells 2 18515 17 6 = fast55Blocks17 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell17Block7 : fourCells 2 18515 17 7 = fast55Blocks17 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell17Block8 : fourCells 2 18515 17 8 = fast55Blocks17 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell17Block9 : fourCells 2 18515 17 9 = fast55Blocks17 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell17Block10 : fourCells 2 18515 17 10 = fast55Blocks17 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell17Block11 : fourCells 2 18515 17 11 = fast55Blocks17 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell17 : weightedShellBall 2 18515 17 = fast55Shells 17 := by
  apply shell_from_blocks 2 18515 17 fast55Blocks17 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast55Shell17Block0
  · exact fast55Shell17Block1
  · exact fast55Shell17Block2
  · exact fast55Shell17Block3
  · exact fast55Shell17Block4
  · exact fast55Shell17Block5
  · exact fast55Shell17Block6
  · exact fast55Shell17Block7
  · exact fast55Shell17Block8
  · exact fast55Shell17Block9
  · exact fast55Shell17Block10
  · exact fast55Shell17Block11

private def fast55Blocks18 : Fin 12 → Ball := ![⟨8093176741955851352444070803123932718334,2881330501647467609397968979843720369438,150⟩,⟨5029454455338792523812152706,41606014057625801004162060441,390⟩,⟨96597968341476145,45013156703058764,137258⟩,⟨0,0,386100⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell18Block0 : fourCells 2 18515 18 0 = fast55Blocks18 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell18Block1 : fourCells 2 18515 18 1 = fast55Blocks18 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell18Block2 : fourCells 2 18515 18 2 = fast55Blocks18 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell18Block3 : fourCells 2 18515 18 3 = fast55Blocks18 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell18Block4 : fourCells 2 18515 18 4 = fast55Blocks18 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell18Block5 : fourCells 2 18515 18 5 = fast55Blocks18 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell18Block6 : fourCells 2 18515 18 6 = fast55Blocks18 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell18Block7 : fourCells 2 18515 18 7 = fast55Blocks18 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell18Block8 : fourCells 2 18515 18 8 = fast55Blocks18 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell18Block9 : fourCells 2 18515 18 9 = fast55Blocks18 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell18Block10 : fourCells 2 18515 18 10 = fast55Blocks18 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell18Block11 : fourCells 2 18515 18 11 = fast55Blocks18 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell18 : weightedShellBall 2 18515 18 = fast55Shells 18 := by
  apply shell_from_blocks 2 18515 18 fast55Blocks18 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast55Shell18Block0
  · exact fast55Shell18Block1
  · exact fast55Shell18Block2
  · exact fast55Shell18Block3
  · exact fast55Shell18Block4
  · exact fast55Shell18Block5
  · exact fast55Shell18Block6
  · exact fast55Shell18Block7
  · exact fast55Shell18Block8
  · exact fast55Shell18Block9
  · exact fast55Shell18Block10
  · exact fast55Shell18Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell19 : weightedShellBall 2 18515 19 = fast55Shells 19 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast55Blocks20 : Fin 12 → Ball := ![⟨13771219272305601985679425862271223617,4372564733338451347467670870816015526,180⟩,⟨434198672827015274175974,3006935388077252175948647,507⟩,⟨304870240274,135723748280,283345⟩,⟨0,0,187618⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell20Block0 : fourCells 2 18515 20 0 = fast55Blocks20 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell20Block1 : fourCells 2 18515 20 1 = fast55Blocks20 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell20Block2 : fourCells 2 18515 20 2 = fast55Blocks20 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell20Block3 : fourCells 2 18515 20 3 = fast55Blocks20 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell20Block4 : fourCells 2 18515 20 4 = fast55Blocks20 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell20Block5 : fourCells 2 18515 20 5 = fast55Blocks20 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell20Block6 : fourCells 2 18515 20 6 = fast55Blocks20 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell20Block7 : fourCells 2 18515 20 7 = fast55Blocks20 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell20Block8 : fourCells 2 18515 20 8 = fast55Blocks20 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell20Block9 : fourCells 2 18515 20 9 = fast55Blocks20 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell20Block10 : fourCells 2 18515 20 10 = fast55Blocks20 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell20Block11 : fourCells 2 18515 20 11 = fast55Blocks20 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell20 : weightedShellBall 2 18515 20 = fast55Shells 20 := by
  apply shell_from_blocks 2 18515 20 fast55Blocks20 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast55Shell20Block0
  · exact fast55Shell20Block1
  · exact fast55Shell20Block2
  · exact fast55Shell20Block3
  · exact fast55Shell20Block4
  · exact fast55Shell20Block5
  · exact fast55Shell20Block6
  · exact fast55Shell20Block7
  · exact fast55Shell20Block8
  · exact fast55Shell20Block9
  · exact fast55Shell20Block10
  · exact fast55Shell20Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell21 : weightedShellBall 2 18515 21 = fast55Shells 21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell22 : weightedShellBall 2 18515 22 = fast55Shells 22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell23 : weightedShellBall 2 18515 23 = fast55Shells 23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell24 : weightedShellBall 2 18515 24 = fast55Shells 24 := by decide +kernel

private def fast55Blocks25 : Fin 12 → Ball := ![⟨1687398796691719569058013977239,421892118629283261698492832674,326⟩,⟨26016923937354,139121624331914,1060⟩,⟨0,0,1000406⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell25Block0 : fourCells 2 18515 25 0 = fast55Blocks25 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell25Block1 : fourCells 2 18515 25 1 = fast55Blocks25 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell25Block2 : fourCells 2 18515 25 2 = fast55Blocks25 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell25Block3 : fourCells 2 18515 25 3 = fast55Blocks25 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell25Block4 : fourCells 2 18515 25 4 = fast55Blocks25 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell25Block5 : fourCells 2 18515 25 5 = fast55Blocks25 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell25Block6 : fourCells 2 18515 25 6 = fast55Blocks25 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell25Block7 : fourCells 2 18515 25 7 = fast55Blocks25 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell25Block8 : fourCells 2 18515 25 8 = fast55Blocks25 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell25Block9 : fourCells 2 18515 25 9 = fast55Blocks25 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell25Block10 : fourCells 2 18515 25 10 = fast55Blocks25 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell25Block11 : fourCells 2 18515 25 11 = fast55Blocks25 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell25 : weightedShellBall 2 18515 25 = fast55Shells 25 := by
  apply shell_from_blocks 2 18515 25 fast55Blocks25 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast55Shell25Block0
  · exact fast55Shell25Block1
  · exact fast55Shell25Block2
  · exact fast55Shell25Block3
  · exact fast55Shell25Block4
  · exact fast55Shell25Block5
  · exact fast55Shell25Block6
  · exact fast55Shell25Block7
  · exact fast55Shell25Block8
  · exact fast55Shell25Block9
  · exact fast55Shell25Block10
  · exact fast55Shell25Block11

private def fast55Blocks26 : Fin 12 → Ball := ![⟨70240967326816956371585987372,16846457492160508035427054303,373⟩,⟨232165523128,1199220552299,1239⟩,⟨0,0,699046⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell26Block0 : fourCells 2 18515 26 0 = fast55Blocks26 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell26Block1 : fourCells 2 18515 26 1 = fast55Blocks26 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell26Block2 : fourCells 2 18515 26 2 = fast55Blocks26 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell26Block3 : fourCells 2 18515 26 3 = fast55Blocks26 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell26Block4 : fourCells 2 18515 26 4 = fast55Blocks26 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell26Block5 : fourCells 2 18515 26 5 = fast55Blocks26 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell26Block6 : fourCells 2 18515 26 6 = fast55Blocks26 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell26Block7 : fourCells 2 18515 26 7 = fast55Blocks26 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell26Block8 : fourCells 2 18515 26 8 = fast55Blocks26 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell26Block9 : fourCells 2 18515 26 9 = fast55Blocks26 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell26Block10 : fourCells 2 18515 26 10 = fast55Blocks26 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell26Block11 : fourCells 2 18515 26 11 = fast55Blocks26 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell26 : weightedShellBall 2 18515 26 = fast55Shells 26 := by
  apply shell_from_blocks 2 18515 26 fast55Blocks26 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast55Shell26Block0
  · exact fast55Shell26Block1
  · exact fast55Shell26Block2
  · exact fast55Shell26Block3
  · exact fast55Shell26Block4
  · exact fast55Shell26Block5
  · exact fast55Shell26Block6
  · exact fast55Shell26Block7
  · exact fast55Shell26Block8
  · exact fast55Shell26Block9
  · exact fast55Shell26Block10
  · exact fast55Shell26Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell27 : weightedShellBall 2 18515 27 = fast55Shells 27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell28 : weightedShellBall 2 18515 28 = fast55Shells 28 := by decide +kernel

private def fast55Blocks29 : Fin 12 → Ball := ![⟨5101393928148123697008169,1090283904652345155509949,582⟩,⟨163284,774987,2014⟩,⟨0,0,807631⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell29Block0 : fourCells 2 18515 29 0 = fast55Blocks29 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell29Block1 : fourCells 2 18515 29 1 = fast55Blocks29 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell29Block2 : fourCells 2 18515 29 2 = fast55Blocks29 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell29Block3 : fourCells 2 18515 29 3 = fast55Blocks29 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell29Block4 : fourCells 2 18515 29 4 = fast55Blocks29 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell29Block5 : fourCells 2 18515 29 5 = fast55Blocks29 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell29Block6 : fourCells 2 18515 29 6 = fast55Blocks29 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell29Block7 : fourCells 2 18515 29 7 = fast55Blocks29 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell29Block8 : fourCells 2 18515 29 8 = fast55Blocks29 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell29Block9 : fourCells 2 18515 29 9 = fast55Blocks29 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell29Block10 : fourCells 2 18515 29 10 = fast55Blocks29 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell29Block11 : fourCells 2 18515 29 11 = fast55Blocks29 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell29 : weightedShellBall 2 18515 29 = fast55Shells 29 := by
  apply shell_from_blocks 2 18515 29 fast55Blocks29 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast55Shell29Block0
  · exact fast55Shell29Block1
  · exact fast55Shell29Block2
  · exact fast55Shell29Block3
  · exact fast55Shell29Block4
  · exact fast55Shell29Block5
  · exact fast55Shell29Block6
  · exact fast55Shell29Block7
  · exact fast55Shell29Block8
  · exact fast55Shell29Block9
  · exact fast55Shell29Block10
  · exact fast55Shell29Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell30 : weightedShellBall 2 18515 30 = fast55Shells 30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell31 : weightedShellBall 2 18515 31 = fast55Shells 31 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast55Blocks32 : Fin 12 → Ball := ![⟨373900737771435585681,72066613169805449757,935⟩,⟨0,0,3333⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell32Block0 : fourCells 2 18515 32 0 = fast55Blocks32 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell32Block1 : fourCells 2 18515 32 1 = fast55Blocks32 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell32Block2 : fourCells 2 18515 32 2 = fast55Blocks32 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell32Block3 : fourCells 2 18515 32 3 = fast55Blocks32 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell32Block4 : fourCells 2 18515 32 4 = fast55Blocks32 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell32Block5 : fourCells 2 18515 32 5 = fast55Blocks32 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell32Block6 : fourCells 2 18515 32 6 = fast55Blocks32 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell32Block7 : fourCells 2 18515 32 7 = fast55Blocks32 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell32Block8 : fourCells 2 18515 32 8 = fast55Blocks32 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell32Block9 : fourCells 2 18515 32 9 = fast55Blocks32 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell32Block10 : fourCells 2 18515 32 10 = fast55Blocks32 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell32Block11 : fourCells 2 18515 32 11 = fast55Blocks32 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell32 : weightedShellBall 2 18515 32 = fast55Shells 32 := by
  apply shell_from_blocks 2 18515 32 fast55Blocks32 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast55Shell32Block0
  · exact fast55Shell32Block1
  · exact fast55Shell32Block2
  · exact fast55Shell32Block3
  · exact fast55Shell32Block4
  · exact fast55Shell32Block5
  · exact fast55Shell32Block6
  · exact fast55Shell32Block7
  · exact fast55Shell32Block8
  · exact fast55Shell32Block9
  · exact fast55Shell32Block10
  · exact fast55Shell32Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell33 : weightedShellBall 2 18515 33 = fast55Shells 33 := by decide +kernel

private def fast55Blocks34 : Fin 12 → Ball := ![⟨657744219893742515,118989706751776914,1300⟩,⟨0,0,4697⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell34Block0 : fourCells 2 18515 34 0 = fast55Blocks34 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell34Block1 : fourCells 2 18515 34 1 = fast55Blocks34 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell34Block2 : fourCells 2 18515 34 2 = fast55Blocks34 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell34Block3 : fourCells 2 18515 34 3 = fast55Blocks34 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell34Block4 : fourCells 2 18515 34 4 = fast55Blocks34 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell34Block5 : fourCells 2 18515 34 5 = fast55Blocks34 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell34Block6 : fourCells 2 18515 34 6 = fast55Blocks34 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell34Block7 : fourCells 2 18515 34 7 = fast55Blocks34 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell34Block8 : fourCells 2 18515 34 8 = fast55Blocks34 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell34Block9 : fourCells 2 18515 34 9 = fast55Blocks34 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell34Block10 : fourCells 2 18515 34 10 = fast55Blocks34 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell34Block11 : fourCells 2 18515 34 11 = fast55Blocks34 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell34 : weightedShellBall 2 18515 34 = fast55Shells 34 := by
  apply shell_from_blocks 2 18515 34 fast55Blocks34 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast55Shell34Block0
  · exact fast55Shell34Block1
  · exact fast55Shell34Block2
  · exact fast55Shell34Block3
  · exact fast55Shell34Block4
  · exact fast55Shell34Block5
  · exact fast55Shell34Block6
  · exact fast55Shell34Block7
  · exact fast55Shell34Block8
  · exact fast55Shell34Block9
  · exact fast55Shell34Block10
  · exact fast55Shell34Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell35 : weightedShellBall 2 18515 35 = fast55Shells 35 := by decide +kernel

private def fast55Blocks36 : Fin 12 → Ball := ![⟨1160714468579034,197831750344324,1833⟩,⟨0,0,3974⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell36Block0 : fourCells 2 18515 36 0 = fast55Blocks36 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell36Block1 : fourCells 2 18515 36 1 = fast55Blocks36 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell36Block2 : fourCells 2 18515 36 2 = fast55Blocks36 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell36Block3 : fourCells 2 18515 36 3 = fast55Blocks36 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell36Block4 : fourCells 2 18515 36 4 = fast55Blocks36 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell36Block5 : fourCells 2 18515 36 5 = fast55Blocks36 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell36Block6 : fourCells 2 18515 36 6 = fast55Blocks36 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell36Block7 : fourCells 2 18515 36 7 = fast55Blocks36 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell36Block8 : fourCells 2 18515 36 8 = fast55Blocks36 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell36Block9 : fourCells 2 18515 36 9 = fast55Blocks36 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell36Block10 : fourCells 2 18515 36 10 = fast55Blocks36 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell36Block11 : fourCells 2 18515 36 11 = fast55Blocks36 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell36 : weightedShellBall 2 18515 36 = fast55Shells 36 := by
  apply shell_from_blocks 2 18515 36 fast55Blocks36 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast55Shell36Block0
  · exact fast55Shell36Block1
  · exact fast55Shell36Block2
  · exact fast55Shell36Block3
  · exact fast55Shell36Block4
  · exact fast55Shell36Block5
  · exact fast55Shell36Block6
  · exact fast55Shell36Block7
  · exact fast55Shell36Block8
  · exact fast55Shell36Block9
  · exact fast55Shell36Block10
  · exact fast55Shell36Block11

private def fast55Blocks37 : Fin 12 → Ball := ![⟨48812635004014,8085726511892,2176⟩,⟨0,0,2845⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell37Block0 : fourCells 2 18515 37 0 = fast55Blocks37 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell37Block1 : fourCells 2 18515 37 1 = fast55Blocks37 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell37Block2 : fourCells 2 18515 37 2 = fast55Blocks37 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell37Block3 : fourCells 2 18515 37 3 = fast55Blocks37 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell37Block4 : fourCells 2 18515 37 4 = fast55Blocks37 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell37Block5 : fourCells 2 18515 37 5 = fast55Blocks37 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell37Block6 : fourCells 2 18515 37 6 = fast55Blocks37 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell37Block7 : fourCells 2 18515 37 7 = fast55Blocks37 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell37Block8 : fourCells 2 18515 37 8 = fast55Blocks37 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell37Block9 : fourCells 2 18515 37 9 = fast55Blocks37 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell37Block10 : fourCells 2 18515 37 10 = fast55Blocks37 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell37Block11 : fourCells 2 18515 37 11 = fast55Blocks37 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell37 : weightedShellBall 2 18515 37 = fast55Shells 37 := by
  apply shell_from_blocks 2 18515 37 fast55Blocks37 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast55Shell37Block0
  · exact fast55Shell37Block1
  · exact fast55Shell37Block2
  · exact fast55Shell37Block3
  · exact fast55Shell37Block4
  · exact fast55Shell37Block5
  · exact fast55Shell37Block6
  · exact fast55Shell37Block7
  · exact fast55Shell37Block8
  · exact fast55Shell37Block9
  · exact fast55Shell37Block10
  · exact fast55Shell37Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell38 : weightedShellBall 2 18515 38 = fast55Shells 38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell39 : weightedShellBall 2 18515 39 = fast55Shells 39 := by decide +kernel

private def fast55Blocks40 : Fin 12 → Ball := ![⟨3644798317,556799011,3689⟩,⟨0,0,2078⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell40Block0 : fourCells 2 18515 40 0 = fast55Blocks40 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell40Block1 : fourCells 2 18515 40 1 = fast55Blocks40 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell40Block2 : fourCells 2 18515 40 2 = fast55Blocks40 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell40Block3 : fourCells 2 18515 40 3 = fast55Blocks40 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell40Block4 : fourCells 2 18515 40 4 = fast55Blocks40 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell40Block5 : fourCells 2 18515 40 5 = fast55Blocks40 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell40Block6 : fourCells 2 18515 40 6 = fast55Blocks40 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell40Block7 : fourCells 2 18515 40 7 = fast55Blocks40 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell40Block8 : fourCells 2 18515 40 8 = fast55Blocks40 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell40Block9 : fourCells 2 18515 40 9 = fast55Blocks40 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell40Block10 : fourCells 2 18515 40 10 = fast55Blocks40 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell40Block11 : fourCells 2 18515 40 11 = fast55Blocks40 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell40 : weightedShellBall 2 18515 40 = fast55Shells 40 := by
  apply shell_from_blocks 2 18515 40 fast55Blocks40 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast55Shell40Block0
  · exact fast55Shell40Block1
  · exact fast55Shell40Block2
  · exact fast55Shell40Block3
  · exact fast55Shell40Block4
  · exact fast55Shell40Block5
  · exact fast55Shell40Block6
  · exact fast55Shell40Block7
  · exact fast55Shell40Block8
  · exact fast55Shell40Block9
  · exact fast55Shell40Block10
  · exact fast55Shell40Block11

private def fast55Blocks41 : Fin 12 → Ball := ![⟨153668615,22882060,4414⟩,⟨0,0,4056⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell41Block0 : fourCells 2 18515 41 0 = fast55Blocks41 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell41Block1 : fourCells 2 18515 41 1 = fast55Blocks41 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell41Block2 : fourCells 2 18515 41 2 = fast55Blocks41 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell41Block3 : fourCells 2 18515 41 3 = fast55Blocks41 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell41Block4 : fourCells 2 18515 41 4 = fast55Blocks41 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell41Block5 : fourCells 2 18515 41 5 = fast55Blocks41 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell41Block6 : fourCells 2 18515 41 6 = fast55Blocks41 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell41Block7 : fourCells 2 18515 41 7 = fast55Blocks41 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell41Block8 : fourCells 2 18515 41 8 = fast55Blocks41 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell41Block9 : fourCells 2 18515 41 9 = fast55Blocks41 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell41Block10 : fourCells 2 18515 41 10 = fast55Blocks41 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell41Block11 : fourCells 2 18515 41 11 = fast55Blocks41 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell41 : weightedShellBall 2 18515 41 = fast55Shells 41 := by
  apply shell_from_blocks 2 18515 41 fast55Blocks41 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast55Shell41Block0
  · exact fast55Shell41Block1
  · exact fast55Shell41Block2
  · exact fast55Shell41Block3
  · exact fast55Shell41Block4
  · exact fast55Shell41Block5
  · exact fast55Shell41Block6
  · exact fast55Shell41Block7
  · exact fast55Shell41Block8
  · exact fast55Shell41Block9
  · exact fast55Shell41Block10
  · exact fast55Shell41Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell42 : weightedShellBall 2 18515 42 = fast55Shells 42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell43 : weightedShellBall 2 18515 43 = fast55Shells 43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell44 : weightedShellBall 2 18515 44 = fast55Shells 44 := by decide +kernel

private def fast55Blocks45 : Fin 12 → Ball := ![⟨431,67,9091⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell45Block0 : fourCells 2 18515 45 0 = fast55Blocks45 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell45Block1 : fourCells 2 18515 45 1 = fast55Blocks45 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell45Block2 : fourCells 2 18515 45 2 = fast55Blocks45 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell45Block3 : fourCells 2 18515 45 3 = fast55Blocks45 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell45Block4 : fourCells 2 18515 45 4 = fast55Blocks45 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell45Block5 : fourCells 2 18515 45 5 = fast55Blocks45 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell45Block6 : fourCells 2 18515 45 6 = fast55Blocks45 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell45Block7 : fourCells 2 18515 45 7 = fast55Blocks45 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell45Block8 : fourCells 2 18515 45 8 = fast55Blocks45 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell45Block9 : fourCells 2 18515 45 9 = fast55Blocks45 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell45Block10 : fourCells 2 18515 45 10 = fast55Blocks45 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell45Block11 : fourCells 2 18515 45 11 = fast55Blocks45 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell45 : weightedShellBall 2 18515 45 = fast55Shells 45 := by
  apply shell_from_blocks 2 18515 45 fast55Blocks45 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast55Shell45Block0
  · exact fast55Shell45Block1
  · exact fast55Shell45Block2
  · exact fast55Shell45Block3
  · exact fast55Shell45Block4
  · exact fast55Shell45Block5
  · exact fast55Shell45Block6
  · exact fast55Shell45Block7
  · exact fast55Shell45Block8
  · exact fast55Shell45Block9
  · exact fast55Shell45Block10
  · exact fast55Shell45Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell46 : weightedShellBall 2 18515 46 = fast55Shells 46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell47 : weightedShellBall 2 18515 47 = fast55Shells 47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell48 : weightedShellBall 2 18515 48 = fast55Shells 48 := by decide +kernel

private def fast55Blocks49 : Fin 12 → Ball := ![⟨0,0,12854⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell49Block0 : fourCells 2 18515 49 0 = fast55Blocks49 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell49Block1 : fourCells 2 18515 49 1 = fast55Blocks49 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell49Block2 : fourCells 2 18515 49 2 = fast55Blocks49 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell49Block3 : fourCells 2 18515 49 3 = fast55Blocks49 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell49Block4 : fourCells 2 18515 49 4 = fast55Blocks49 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell49Block5 : fourCells 2 18515 49 5 = fast55Blocks49 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell49Block6 : fourCells 2 18515 49 6 = fast55Blocks49 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell49Block7 : fourCells 2 18515 49 7 = fast55Blocks49 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell49Block8 : fourCells 2 18515 49 8 = fast55Blocks49 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell49Block9 : fourCells 2 18515 49 9 = fast55Blocks49 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell49Block10 : fourCells 2 18515 49 10 = fast55Blocks49 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell49Block11 : fourCells 2 18515 49 11 = fast55Blocks49 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell49 : weightedShellBall 2 18515 49 = fast55Shells 49 := by
  apply shell_from_blocks 2 18515 49 fast55Blocks49 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast55Shell49Block0
  · exact fast55Shell49Block1
  · exact fast55Shell49Block2
  · exact fast55Shell49Block3
  · exact fast55Shell49Block4
  · exact fast55Shell49Block5
  · exact fast55Shell49Block6
  · exact fast55Shell49Block7
  · exact fast55Shell49Block8
  · exact fast55Shell49Block9
  · exact fast55Shell49Block10
  · exact fast55Shell49Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast55Blocks50 : Fin 12 → Ball := ![⟨0,0,13592⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell50Block0 : fourCells 2 18515 50 0 = fast55Blocks50 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell50Block1 : fourCells 2 18515 50 1 = fast55Blocks50 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell50Block2 : fourCells 2 18515 50 2 = fast55Blocks50 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell50Block3 : fourCells 2 18515 50 3 = fast55Blocks50 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell50Block4 : fourCells 2 18515 50 4 = fast55Blocks50 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell50Block5 : fourCells 2 18515 50 5 = fast55Blocks50 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell50Block6 : fourCells 2 18515 50 6 = fast55Blocks50 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell50Block7 : fourCells 2 18515 50 7 = fast55Blocks50 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell50Block8 : fourCells 2 18515 50 8 = fast55Blocks50 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell50Block9 : fourCells 2 18515 50 9 = fast55Blocks50 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell50Block10 : fourCells 2 18515 50 10 = fast55Blocks50 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell50Block11 : fourCells 2 18515 50 11 = fast55Blocks50 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell50 : weightedShellBall 2 18515 50 = fast55Shells 50 := by
  apply shell_from_blocks 2 18515 50 fast55Blocks50 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast55Shell50Block0
  · exact fast55Shell50Block1
  · exact fast55Shell50Block2
  · exact fast55Shell50Block3
  · exact fast55Shell50Block4
  · exact fast55Shell50Block5
  · exact fast55Shell50Block6
  · exact fast55Shell50Block7
  · exact fast55Shell50Block8
  · exact fast55Shell50Block9
  · exact fast55Shell50Block10
  · exact fast55Shell50Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell51 : weightedShellBall 2 18515 51 = fast55Shells 51 := by decide +kernel

private def fast55Blocks52 : Fin 12 → Ball := ![⟨0,0,10843⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell52Block0 : fourCells 2 18515 52 0 = fast55Blocks52 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell52Block1 : fourCells 2 18515 52 1 = fast55Blocks52 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell52Block2 : fourCells 2 18515 52 2 = fast55Blocks52 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell52Block3 : fourCells 2 18515 52 3 = fast55Blocks52 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell52Block4 : fourCells 2 18515 52 4 = fast55Blocks52 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell52Block5 : fourCells 2 18515 52 5 = fast55Blocks52 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell52Block6 : fourCells 2 18515 52 6 = fast55Blocks52 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell52Block7 : fourCells 2 18515 52 7 = fast55Blocks52 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell52Block8 : fourCells 2 18515 52 8 = fast55Blocks52 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell52Block9 : fourCells 2 18515 52 9 = fast55Blocks52 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell52Block10 : fourCells 2 18515 52 10 = fast55Blocks52 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell52Block11 : fourCells 2 18515 52 11 = fast55Blocks52 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell52 : weightedShellBall 2 18515 52 = fast55Shells 52 := by
  apply shell_from_blocks 2 18515 52 fast55Blocks52 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast55Shell52Block0
  · exact fast55Shell52Block1
  · exact fast55Shell52Block2
  · exact fast55Shell52Block3
  · exact fast55Shell52Block4
  · exact fast55Shell52Block5
  · exact fast55Shell52Block6
  · exact fast55Shell52Block7
  · exact fast55Shell52Block8
  · exact fast55Shell52Block9
  · exact fast55Shell52Block10
  · exact fast55Shell52Block11

private def fast55Blocks53 : Fin 12 → Ball := ![⟨0,0,13158⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell53Block0 : fourCells 2 18515 53 0 = fast55Blocks53 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell53Block1 : fourCells 2 18515 53 1 = fast55Blocks53 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell53Block2 : fourCells 2 18515 53 2 = fast55Blocks53 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell53Block3 : fourCells 2 18515 53 3 = fast55Blocks53 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell53Block4 : fourCells 2 18515 53 4 = fast55Blocks53 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell53Block5 : fourCells 2 18515 53 5 = fast55Blocks53 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell53Block6 : fourCells 2 18515 53 6 = fast55Blocks53 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell53Block7 : fourCells 2 18515 53 7 = fast55Blocks53 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell53Block8 : fourCells 2 18515 53 8 = fast55Blocks53 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell53Block9 : fourCells 2 18515 53 9 = fast55Blocks53 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell53Block10 : fourCells 2 18515 53 10 = fast55Blocks53 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell53Block11 : fourCells 2 18515 53 11 = fast55Blocks53 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell53 : weightedShellBall 2 18515 53 = fast55Shells 53 := by
  apply shell_from_blocks 2 18515 53 fast55Blocks53 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast55Shell53Block0
  · exact fast55Shell53Block1
  · exact fast55Shell53Block2
  · exact fast55Shell53Block3
  · exact fast55Shell53Block4
  · exact fast55Shell53Block5
  · exact fast55Shell53Block6
  · exact fast55Shell53Block7
  · exact fast55Shell53Block8
  · exact fast55Shell53Block9
  · exact fast55Shell53Block10
  · exact fast55Shell53Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell54 : weightedShellBall 2 18515 54 = fast55Shells 54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell55 : weightedShellBall 2 18515 55 = fast55Shells 55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell56 : weightedShellBall 2 18515 56 = fast55Shells 56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell57 : weightedShellBall 2 18515 57 = fast55Shells 57 := by decide +kernel

private def fast55Blocks58 : Fin 12 → Ball := ![⟨0,0,15621⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell58Block0 : fourCells 2 18515 58 0 = fast55Blocks58 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell58Block1 : fourCells 2 18515 58 1 = fast55Blocks58 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell58Block2 : fourCells 2 18515 58 2 = fast55Blocks58 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell58Block3 : fourCells 2 18515 58 3 = fast55Blocks58 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell58Block4 : fourCells 2 18515 58 4 = fast55Blocks58 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell58Block5 : fourCells 2 18515 58 5 = fast55Blocks58 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell58Block6 : fourCells 2 18515 58 6 = fast55Blocks58 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell58Block7 : fourCells 2 18515 58 7 = fast55Blocks58 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell58Block8 : fourCells 2 18515 58 8 = fast55Blocks58 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell58Block9 : fourCells 2 18515 58 9 = fast55Blocks58 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell58Block10 : fourCells 2 18515 58 10 = fast55Blocks58 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell58Block11 : fourCells 2 18515 58 11 = fast55Blocks58 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell58 : weightedShellBall 2 18515 58 = fast55Shells 58 := by
  apply shell_from_blocks 2 18515 58 fast55Blocks58 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast55Shell58Block0
  · exact fast55Shell58Block1
  · exact fast55Shell58Block2
  · exact fast55Shell58Block3
  · exact fast55Shell58Block4
  · exact fast55Shell58Block5
  · exact fast55Shell58Block6
  · exact fast55Shell58Block7
  · exact fast55Shell58Block8
  · exact fast55Shell58Block9
  · exact fast55Shell58Block10
  · exact fast55Shell58Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell59 : weightedShellBall 2 18515 59 = fast55Shells 59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shell60 : weightedShellBall 2 18515 60 = fast55Shells 60 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast55Shells_correct : ∀ n : Fin 61, weightedShellBall 2 18515 n.val = fast55Shells n := by
  intro n
  fin_cases n
  · exact fast55Shell0
  · exact fast55Shell1
  · exact fast55Shell2
  · exact fast55Shell3
  · exact fast55Shell4
  · exact fast55Shell5
  · exact fast55Shell6
  · exact fast55Shell7
  · exact fast55Shell8
  · exact fast55Shell9
  · exact fast55Shell10
  · exact fast55Shell11
  · exact fast55Shell12
  · exact fast55Shell13
  · exact fast55Shell14
  · exact fast55Shell15
  · exact fast55Shell16
  · exact fast55Shell17
  · exact fast55Shell18
  · exact fast55Shell19
  · exact fast55Shell20
  · exact fast55Shell21
  · exact fast55Shell22
  · exact fast55Shell23
  · exact fast55Shell24
  · exact fast55Shell25
  · exact fast55Shell26
  · exact fast55Shell27
  · exact fast55Shell28
  · exact fast55Shell29
  · exact fast55Shell30
  · exact fast55Shell31
  · exact fast55Shell32
  · exact fast55Shell33
  · exact fast55Shell34
  · exact fast55Shell35
  · exact fast55Shell36
  · exact fast55Shell37
  · exact fast55Shell38
  · exact fast55Shell39
  · exact fast55Shell40
  · exact fast55Shell41
  · exact fast55Shell42
  · exact fast55Shell43
  · exact fast55Shell44
  · exact fast55Shell45
  · exact fast55Shell46
  · exact fast55Shell47
  · exact fast55Shell48
  · exact fast55Shell49
  · exact fast55Shell50
  · exact fast55Shell51
  · exact fast55Shell52
  · exact fast55Shell53
  · exact fast55Shell54
  · exact fast55Shell55
  · exact fast55Shell56
  · exact fast55Shell57
  · exact fast55Shell58
  · exact fast55Shell59
  · exact fast55Shell60

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private def endpointCert55 : endpointGuard 2 7 true := by
  have h := endpointSum_eq_table 2 18515 fast55Shells fast55Shells_correct
  unfold endpointGuard
  rw [show endpointMilli 2 7 true = 18515 by decide, h]
  decide +kernel

end A263979EndpointRuntime
theorem OMA.solution : OMA.R_oeis_a263979_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H4 := by
  intro i hlo hhi
  have h (b : Bool) : A263979Quadrature.endpointGuard 2 i b := by
    apply (A263979EndpointRuntime.endpointGuard_agrees 2 i b).mp
    have ih : i=6 ∨ i=7 := by
      have e : i.val = 6 ∨ i.val = 7 := by omega
      rcases e with e|e
      · exact Or.inl (Fin.ext e)
      · exact Or.inr (Fin.ext e)
    rcases ih with rfl|rfl <;> cases b
    · exact A263979EndpointRuntime.endpointCert52
    · exact A263979EndpointRuntime.endpointCert53
    · exact A263979EndpointRuntime.endpointCert54
    · exact A263979EndpointRuntime.endpointCert55
  simpa [A263979Hecke.thetaUpper,A263979Hecke.harmonicTheta,
    A263979Hecke.thetaGeneratorTerm,A263979Known.left,A263979Known.right,
    A263979Known.upperMillis] using A263979Quadrature.sign_at 2 i h
