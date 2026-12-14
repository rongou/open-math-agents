import OMAReductions.R_oeis_a263979_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1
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

def fast16Shells : Fin 61 → Ball := ![⟨0,0,0⟩,⟨332429679427903228483302333126584252192080631834800187212808928,12300513414612443931373534372786743158473585764468169057475856096,20394476⟩,⟨-338107175883591620043472596478969361062543054113619213976069872,-2084946640777744177774342385805322115730074222282659675547915168,13138672⟩,⟨0,0,0⟩,⟨5942889989568114080664087228174873316856462775211938671395968,13508965218862502590601740340422163431702497040148720551712896,10500608⟩,⟨-265286982041292179377957562407109166591521173842223397778248,-457140752432388283173547853948892142532387767516269049012608,21917448⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-112850154371375344394239193368192099487515803101991987968,-113123407541760518465773787389119125309516275829157153280,7191296⟩,⟨6119425245576775328261986974595049375564668667658518040,5392718485210419875914536534996017354009315780474825700,16050636⟩,⟨178971232433583681345647186545266496437384630350625536,140800815288292788869438034174716243759998231223327616,16742208⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-55427829676690785259178985320287892923749952713432,-33064322175020528181623086934525955214372515282616,262761520⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨4262572245919131087217245477167604000400160768,2051266331647613309573728468367583611484863488,6427648⟩,⟨222453749423368941296331694631776064614349936,100593931297694767833553538557302770557839400,11275152⟩,⟨-9291230091643906758138801299100353964383568,-3962813328912955523797717830242387837699904,13755744⟩,⟨0,0,0⟩,⟨-11090382279234348700803656568110716679808,-4248254257650459545639844938707778699776,13213312⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-2670637797290353460864242223786940,-815751875225036575889628127125420,100971156⟩,⟨247658841588231140499065443000800,72706107343964784583098357443200,218773408⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1564654894324593368756587344,411377708904493296739185648,33405160⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-1443331817745043097530368,-343623413449325070454784,5623808⟩,⟨0,0,0⟩,⟨-3207526750996262804480,-718401931774495250688,9752736⟩,⟨0,0,0⟩,⟨5717115571600143360,1208891965214653632,12156480⟩,⟨401774803274808096,82645826546930256,21092472⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨12490061233664,2375488346112,12561920⟩,⟨-1787905738584,-331705840648,55194384⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-1796256,-326592,31842720⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,112587692⟩,⟨0,0,90584208⟩,⟨0,0,0⟩,⟨0,0,203423360⟩,⟨0,0,159473464⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,26355456⟩,⟨0,0,0⟩,⟨0,0,0⟩]

end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell0 : weightedShellBall 0 23795 0 = fast16Shells 0 := by decide +kernel

private def fast16Blocks1 : Fin 12 → Ball := ![⟨-143894185484023023406663523308808383989767298616111024001521596,4820544192011403925326478884649313930178832017168667260738797240,1845⟩,⟨-209754134143541171337446235095326920579628661201063384192961123,-1139685458001974799796009088348170007018027639538130712701561070,794⟩,⟨493751028000845201167555700430738903836538338716960068032527904,-671085883348955765409657341752926154310400834383864427507632922,620⟩,⟨-50240355928830797410477455100671273583383508629328776239773166,62385081066915148489325689024624650993836947999502339159952375,188⟩,⟨-6786035066652275853096724001948731391951668399828409448229822,2983601986220814561621853024540882403543352087110058178033028,410⟩,⟨30989492430873547436066861971126437642687483469369072651768,-13180222794414803693738795055967295332918701376451800851198,424⟩,⟨112987578898476810435608088477909840109401508037549174841,162307291420430943847752736235778942208033346583068911,1845⟩,⟨-831893801342001985043494495432351236578843572143934,-11214892556151232498506102297258146024675538888834,2513⟩,⟨-4261950680222496488764781837977050451661977378,-2052557457276866922890628568447654131646006570,27072⟩,⟨95142847667845316722538128469206470,55971147421305029362685253440442872,28960⟩,⟨1099031694185332796248268,1787371508094405463610192,2198852⟩,⟨0,0,2835096⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell1Block0 : fourCells 0 23795 1 0 = fast16Blocks1 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell1Block1 : fourCells 0 23795 1 1 = fast16Blocks1 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell1Block2 : fourCells 0 23795 1 2 = fast16Blocks1 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell1Block3 : fourCells 0 23795 1 3 = fast16Blocks1 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell1Block4 : fourCells 0 23795 1 4 = fast16Blocks1 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell1Block5 : fourCells 0 23795 1 5 = fast16Blocks1 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell1Block6 : fourCells 0 23795 1 6 = fast16Blocks1 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell1Block7 : fourCells 0 23795 1 7 = fast16Blocks1 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell1Block8 : fourCells 0 23795 1 8 = fast16Blocks1 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell1Block9 : fourCells 0 23795 1 9 = fast16Blocks1 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell1Block10 : fourCells 0 23795 1 10 = fast16Blocks1 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell1Block11 : fourCells 0 23795 1 11 = fast16Blocks1 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell1 : weightedShellBall 0 23795 1 = fast16Shells 1 := by
  apply shell_from_blocks 0 23795 1 fast16Blocks1 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast16Shell1Block0
  · exact fast16Shell1Block1
  · exact fast16Shell1Block2
  · exact fast16Shell1Block3
  · exact fast16Shell1Block4
  · exact fast16Shell1Block5
  · exact fast16Shell1Block6
  · exact fast16Shell1Block7
  · exact fast16Shell1Block8
  · exact fast16Shell1Block9
  · exact fast16Shell1Block10
  · exact fast16Shell1Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast16Blocks2 : Fin 12 → Ball := ![⟨22177883503633436619371435600599410054533201363852059472637099,145602934803410226791610527015106247518528304290579933237799337,119⟩,⟨-1519156779540162587898395531053519898722479376075149929690470,-14078064618976892544632914812329232761499181606816943244180428,75⟩,⟨475211651769700099801481557413910681614381200105784710870512,-1221240622926246526762336955977683365220475342810009899090472,155⟩,⟨-2225740576179624948794508927326294306055131277677989042164,5521382974499865344088888690081466622166643103601941779598,166⟩,⟨-14142667699860576693513247512677564937103524927323951514,14104230016645960860709133468668708137545077625040981254,504⟩,⟨105380817675403459969033999119690724459885090871074,-102592844389898886661249330166650092541516381599258,535⟩,⟨789292600234070467724587892679518273044115764,-276233926850026892964851730247870906524737392,5008⟩,⟨-18888878522491946559703258004007794,4897893001095082856994107141124849,6751⟩,⟨-360806915253788198298140,-86015153049661590332790,405178⟩,⟨0,0,402676⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell2Block0 : fourCells 0 23795 2 0 = fast16Blocks2 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell2Block1 : fourCells 0 23795 2 1 = fast16Blocks2 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell2Block2 : fourCells 0 23795 2 2 = fast16Blocks2 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell2Block3 : fourCells 0 23795 2 3 = fast16Blocks2 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell2Block4 : fourCells 0 23795 2 4 = fast16Blocks2 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell2Block5 : fourCells 0 23795 2 5 = fast16Blocks2 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell2Block6 : fourCells 0 23795 2 6 = fast16Blocks2 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell2Block7 : fourCells 0 23795 2 7 = fast16Blocks2 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell2Block8 : fourCells 0 23795 2 8 = fast16Blocks2 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell2Block9 : fourCells 0 23795 2 9 = fast16Blocks2 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell2Block10 : fourCells 0 23795 2 10 = fast16Blocks2 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell2Block11 : fourCells 0 23795 2 11 = fast16Blocks2 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell2 : weightedShellBall 0 23795 2 = fast16Shells 2 := by
  apply shell_from_blocks 0 23795 2 fast16Blocks2 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast16Shell2Block0
  · exact fast16Shell2Block1
  · exact fast16Shell2Block2
  · exact fast16Shell2Block3
  · exact fast16Shell2Block4
  · exact fast16Shell2Block5
  · exact fast16Shell2Block6
  · exact fast16Shell2Block7
  · exact fast16Shell2Block8
  · exact fast16Shell2Block9
  · exact fast16Shell2Block10
  · exact fast16Shell2Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell3 : weightedShellBall 0 23795 3 = fast16Shells 3 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast16Blocks4 : Fin 12 → Ball := ![⟨93269680184922470801651444947455669907034368675337294228216,212049471624949347087120919941787488864283291025642016919501,73⟩,⟨-412028634892015452292474651074943831860505012938122699065,-968359243651311798267814102756459976876192701312771534283,72⟩,⟨4537317919210262602610073123413835213824827017042025,-3530862568299581668905583027942930007971783830548638562,175⟩,⟨-346527926997773407866019216549880749738013238431,25996734075295745320521004196473263754627463606032,193⟩,⟨-64122247438307003448155995077965792876385577,133195672250216051087725148987083283290885389,1122⟩,⟨1748648013403567954963397029465549,-2973478874224316661215338568137123,1159⟩,⟨55850157127594213327845,-34353199910747124480440,70927⟩,⟨0,0,90351⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell4Block0 : fourCells 0 23795 4 0 = fast16Blocks4 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell4Block1 : fourCells 0 23795 4 1 = fast16Blocks4 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell4Block2 : fourCells 0 23795 4 2 = fast16Blocks4 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell4Block3 : fourCells 0 23795 4 3 = fast16Blocks4 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell4Block4 : fourCells 0 23795 4 4 = fast16Blocks4 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell4Block5 : fourCells 0 23795 4 5 = fast16Blocks4 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell4Block6 : fourCells 0 23795 4 6 = fast16Blocks4 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell4Block7 : fourCells 0 23795 4 7 = fast16Blocks4 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell4Block8 : fourCells 0 23795 4 8 = fast16Blocks4 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell4Block9 : fourCells 0 23795 4 9 = fast16Blocks4 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell4Block10 : fourCells 0 23795 4 10 = fast16Blocks4 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell4Block11 : fourCells 0 23795 4 11 = fast16Blocks4 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell4 : weightedShellBall 0 23795 4 = fast16Shells 4 := by
  apply shell_from_blocks 0 23795 4 fast16Blocks4 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast16Shell4Block0
  · exact fast16Shell4Block1
  · exact fast16Shell4Block2
  · exact fast16Shell4Block3
  · exact fast16Shell4Block4
  · exact fast16Shell4Block5
  · exact fast16Shell4Block6
  · exact fast16Shell4Block7
  · exact fast16Shell4Block8
  · exact fast16Shell4Block9
  · exact fast16Shell4Block10
  · exact fast16Shell4Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast16Blocks5 : Fin 12 → Ball := ![⟨4741561859243108610378069875448768462677078779830094655947,8170639065673407255861541993764922922590549422583275984196,75⟩,⟨-4293641609307658838148427648950743128710432155127204919,-7405633399733385472493936674938191047258239562140049278,75⟩,⟨-681182307798502604314298906201576959202341555419284,-5710268492514801070741565141459216076909788030678050,193⟩,⟨152907435136979480854026943651434435150249808,1752272115029408177483347945380156968870988699,215⟩,⟨-151783355711967276025984323636122310476,396062096813620701914123806944230209160,1936⟩,⟨8277388087561947697591225,-16205536936673994573599902,1968⟩,⟨530994540882,-361114122457,302792⟩,⟨0,0,84129⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell5Block0 : fourCells 0 23795 5 0 = fast16Blocks5 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell5Block1 : fourCells 0 23795 5 1 = fast16Blocks5 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell5Block2 : fourCells 0 23795 5 2 = fast16Blocks5 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell5Block3 : fourCells 0 23795 5 3 = fast16Blocks5 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell5Block4 : fourCells 0 23795 5 4 = fast16Blocks5 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell5Block5 : fourCells 0 23795 5 5 = fast16Blocks5 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell5Block6 : fourCells 0 23795 5 6 = fast16Blocks5 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell5Block7 : fourCells 0 23795 5 7 = fast16Blocks5 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell5Block8 : fourCells 0 23795 5 8 = fast16Blocks5 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell5Block9 : fourCells 0 23795 5 9 = fast16Blocks5 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell5Block10 : fourCells 0 23795 5 10 = fast16Blocks5 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell5Block11 : fourCells 0 23795 5 11 = fast16Blocks5 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell5 : weightedShellBall 0 23795 5 = fast16Shells 5 := by
  apply shell_from_blocks 0 23795 5 fast16Blocks5 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast16Shell5Block0
  · exact fast16Shell5Block1
  · exact fast16Shell5Block2
  · exact fast16Shell5Block3
  · exact fast16Shell5Block4
  · exact fast16Shell5Block5
  · exact fast16Shell5Block6
  · exact fast16Shell5Block7
  · exact fast16Shell5Block8
  · exact fast16Shell5Block9
  · exact fast16Shell5Block10
  · exact fast16Shell5Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell6 : weightedShellBall 0 23795 6 = fast16Shells 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell7 : weightedShellBall 0 23795 7 = fast16Shells 7 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast16Blocks8 : Fin 12 → Ball := ![⟨440824122046952486997371918056849679603873632170397772,441891603399595443328339057874827436708843753417774378,79⟩,⟨-3206525131502018131692797063502603330732912902580,-3292664929332048637778171561016920406384407343658,80⟩,⟨-8636045939396524723326010492122980779027735,-24664086023362676979225008937374943886377155,297⟩,⟨153148558042908380444686485063736,590254264693896766142287915169076,344⟩,⟨-2686265755999096374990,11275623093239418422489,13861⟩,⟨0,0,13430⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell8Block0 : fourCells 0 23795 8 0 = fast16Blocks8 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell8Block1 : fourCells 0 23795 8 1 = fast16Blocks8 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell8Block2 : fourCells 0 23795 8 2 = fast16Blocks8 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell8Block3 : fourCells 0 23795 8 3 = fast16Blocks8 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell8Block4 : fourCells 0 23795 8 4 = fast16Blocks8 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell8Block5 : fourCells 0 23795 8 5 = fast16Blocks8 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell8Block6 : fourCells 0 23795 8 6 = fast16Blocks8 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell8Block7 : fourCells 0 23795 8 7 = fast16Blocks8 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell8Block8 : fourCells 0 23795 8 8 = fast16Blocks8 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell8Block9 : fourCells 0 23795 8 9 = fast16Blocks8 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell8Block10 : fourCells 0 23795 8 10 = fast16Blocks8 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell8Block11 : fourCells 0 23795 8 11 = fast16Blocks8 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell8 : weightedShellBall 0 23795 8 = fast16Shells 8 := by
  apply shell_from_blocks 0 23795 8 fast16Blocks8 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast16Shell8Block0
  · exact fast16Shell8Block1
  · exact fast16Shell8Block2
  · exact fast16Shell8Block3
  · exact fast16Shell8Block4
  · exact fast16Shell8Block5
  · exact fast16Shell8Block6
  · exact fast16Shell8Block7
  · exact fast16Shell8Block8
  · exact fast16Shell8Block9
  · exact fast16Shell8Block10
  · exact fast16Shell8Block11

private def fast16Blocks9 : Fin 12 → Ball := ![⟨18887142693589841542275776577294152955312231799127237,16644218387909762492816296009231133135580670502340363,81⟩,⟨-27738089524439560639804495158565395825239903398,-25532281138039672774232485615833324405010916771,81⟩,⟨-16442632770744988771316710505827561034401,-40908786740673502041737947665138698784230,364⟩,⟨12458549635215602335819001743,42265407385282987425572648455,425⟩,⟨-7467641151578471,35289706216424608,28250⟩,⟨0,0,20338⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell9Block0 : fourCells 0 23795 9 0 = fast16Blocks9 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell9Block1 : fourCells 0 23795 9 1 = fast16Blocks9 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell9Block2 : fourCells 0 23795 9 2 = fast16Blocks9 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell9Block3 : fourCells 0 23795 9 3 = fast16Blocks9 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell9Block4 : fourCells 0 23795 9 4 = fast16Blocks9 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell9Block5 : fourCells 0 23795 9 5 = fast16Blocks9 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell9Block6 : fourCells 0 23795 9 6 = fast16Blocks9 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell9Block7 : fourCells 0 23795 9 7 = fast16Blocks9 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell9Block8 : fourCells 0 23795 9 8 = fast16Blocks9 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell9Block9 : fourCells 0 23795 9 9 = fast16Blocks9 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell9Block10 : fourCells 0 23795 9 10 = fast16Blocks9 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell9Block11 : fourCells 0 23795 9 11 = fast16Blocks9 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell9 : weightedShellBall 0 23795 9 = fast16Shells 9 := by
  apply shell_from_blocks 0 23795 9 fast16Blocks9 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast16Shell9Block0
  · exact fast16Shell9Block1
  · exact fast16Shell9Block2
  · exact fast16Shell9Block3
  · exact fast16Shell9Block4
  · exact fast16Shell9Block5
  · exact fast16Shell9Block6
  · exact fast16Shell9Block7
  · exact fast16Shell9Block8
  · exact fast16Shell9Block9
  · exact fast16Shell9Block10
  · exact fast16Shell9Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast16Blocks10 : Fin 12 → Ball := ![⟨798978954383969349604246919798513698537512196975736,628575268153925060460772620780840751703973705388924,84⟩,⟨-238162583089282581660197408254840302722624485,-199902549488924675210798525836232639206991469,84⟩,⟨-30540028597463515273235339163684229363,-68478368963331905479396595234853224839,460⟩,⟨991250365023156821979425,3060290569338066657597860,539⟩,⟨-21226607449,111515190808,58448⟩,⟨0,0,15127⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell10Block0 : fourCells 0 23795 10 0 = fast16Blocks10 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell10Block1 : fourCells 0 23795 10 1 = fast16Blocks10 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell10Block2 : fourCells 0 23795 10 2 = fast16Blocks10 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell10Block3 : fourCells 0 23795 10 3 = fast16Blocks10 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell10Block4 : fourCells 0 23795 10 4 = fast16Blocks10 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell10Block5 : fourCells 0 23795 10 5 = fast16Blocks10 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell10Block6 : fourCells 0 23795 10 6 = fast16Blocks10 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell10Block7 : fourCells 0 23795 10 7 = fast16Blocks10 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell10Block8 : fourCells 0 23795 10 8 = fast16Blocks10 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell10Block9 : fourCells 0 23795 10 9 = fast16Blocks10 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell10Block10 : fourCells 0 23795 10 10 = fast16Blocks10 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell10Block11 : fourCells 0 23795 10 11 = fast16Blocks10 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell10 : weightedShellBall 0 23795 10 = fast16Shells 10 := by
  apply shell_from_blocks 0 23795 10 fast16Blocks10 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast16Shell10Block0
  · exact fast16Shell10Block1
  · exact fast16Shell10Block2
  · exact fast16Shell10Block3
  · exact fast16Shell10Block4
  · exact fast16Shell10Block5
  · exact fast16Shell10Block6
  · exact fast16Shell10Block7
  · exact fast16Shell10Block8
  · exact fast16Shell10Block9
  · exact fast16Shell10Block10
  · exact fast16Shell10Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell11 : weightedShellBall 0 23795 11 = fast16Shells 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell12 : weightedShellBall 0 23795 12 = fast16Shells 12 := by decide +kernel

private def fast16Blocks13 : Fin 12 → Ball := ![⟨58222510313162258278198987268220147765424555124,34731430957272463986224042361344026173816051589,94⟩,⟨-148571097107918044200477781583698493502,-101158463458911769113260039428950422004,92⟩,⟨-183748395462397941315229670494,-336531719745430673667276840355,1056⟩,⟨473577088613,1223222676403,1240⟩,⟨0,0,273528⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell13Block0 : fourCells 0 23795 13 0 = fast16Blocks13 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell13Block1 : fourCells 0 23795 13 1 = fast16Blocks13 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell13Block2 : fourCells 0 23795 13 2 = fast16Blocks13 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell13Block3 : fourCells 0 23795 13 3 = fast16Blocks13 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell13Block4 : fourCells 0 23795 13 4 = fast16Blocks13 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell13Block5 : fourCells 0 23795 13 5 = fast16Blocks13 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell13Block6 : fourCells 0 23795 13 6 = fast16Blocks13 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell13Block7 : fourCells 0 23795 13 7 = fast16Blocks13 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell13Block8 : fourCells 0 23795 13 8 = fast16Blocks13 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell13Block9 : fourCells 0 23795 13 9 = fast16Blocks13 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell13Block10 : fourCells 0 23795 13 10 = fast16Blocks13 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell13Block11 : fourCells 0 23795 13 11 = fast16Blocks13 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell13 : weightedShellBall 0 23795 13 = fast16Shells 13 := by
  apply shell_from_blocks 0 23795 13 fast16Blocks13 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast16Shell13Block0
  · exact fast16Shell13Block1
  · exact fast16Shell13Block2
  · exact fast16Shell13Block3
  · exact fast16Shell13Block4
  · exact fast16Shell13Block5
  · exact fast16Shell13Block6
  · exact fast16Shell13Block7
  · exact fast16Shell13Block8
  · exact fast16Shell13Block9
  · exact fast16Shell13Block10
  · exact fast16Shell13Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell14 : weightedShellBall 0 23795 14 = fast16Shells 14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell15 : weightedShellBall 0 23795 15 = fast16Shells 15 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast16Blocks16 : Fin 12 → Ball := ![⟨4162668208998330942693425433023331111969992,2003189777054253548562872367890601166298727,110⟩,⟨-92929490331760344895901140919542,-54631175930533005708319493139125,108⟩,⟨-1073801830941689409668,-1745154792063302568915,2792⟩,⟨0,0,3267⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell16Block0 : fourCells 0 23795 16 0 = fast16Blocks16 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell16Block1 : fourCells 0 23795 16 1 = fast16Blocks16 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell16Block2 : fourCells 0 23795 16 2 = fast16Blocks16 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell16Block3 : fourCells 0 23795 16 3 = fast16Blocks16 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell16Block4 : fourCells 0 23795 16 4 = fast16Blocks16 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell16Block5 : fourCells 0 23795 16 5 = fast16Blocks16 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell16Block6 : fourCells 0 23795 16 6 = fast16Blocks16 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell16Block7 : fourCells 0 23795 16 7 = fast16Blocks16 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell16Block8 : fourCells 0 23795 16 8 = fast16Blocks16 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell16Block9 : fourCells 0 23795 16 9 = fast16Blocks16 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell16Block10 : fourCells 0 23795 16 10 = fast16Blocks16 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell16Block11 : fourCells 0 23795 16 11 = fast16Blocks16 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell16 : weightedShellBall 0 23795 16 = fast16Shells 16 := by
  apply shell_from_blocks 0 23795 16 fast16Blocks16 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast16Shell16Block0
  · exact fast16Shell16Block1
  · exact fast16Shell16Block2
  · exact fast16Shell16Block3
  · exact fast16Shell16Block4
  · exact fast16Shell16Block5
  · exact fast16Shell16Block6
  · exact fast16Shell16Block7
  · exact fast16Shell16Block8
  · exact fast16Shell16Block9
  · exact fast16Shell16Block10
  · exact fast16Shell16Block11

private def fast16Blocks17 : Fin 12 → Ball := ![⟨172712538372977599590080275353122506760771,78100878337169573737184867246377167831842,119⟩,⟨-796744546342555276043884321473,-450033493739630697871035164902,115⟩,⟨-1932319488510161076,-3048227618888445015,3938⟩,⟨0,0,4582⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell17Block0 : fourCells 0 23795 17 0 = fast16Blocks17 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell17Block1 : fourCells 0 23795 17 1 = fast16Blocks17 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell17Block2 : fourCells 0 23795 17 2 = fast16Blocks17 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell17Block3 : fourCells 0 23795 17 3 = fast16Blocks17 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell17Block4 : fourCells 0 23795 17 4 = fast16Blocks17 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell17Block5 : fourCells 0 23795 17 5 = fast16Blocks17 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell17Block6 : fourCells 0 23795 17 6 = fast16Blocks17 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell17Block7 : fourCells 0 23795 17 7 = fast16Blocks17 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell17Block8 : fourCells 0 23795 17 8 = fast16Blocks17 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell17Block9 : fourCells 0 23795 17 9 = fast16Blocks17 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell17Block10 : fourCells 0 23795 17 10 = fast16Blocks17 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell17Block11 : fourCells 0 23795 17 11 = fast16Blocks17 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell17 : weightedShellBall 0 23795 17 = fast16Shells 17 := by
  apply shell_from_blocks 0 23795 17 fast16Blocks17 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast16Shell17Block0
  · exact fast16Shell17Block1
  · exact fast16Shell17Block2
  · exact fast16Shell17Block3
  · exact fast16Shell17Block4
  · exact fast16Shell17Block5
  · exact fast16Shell17Block6
  · exact fast16Shell17Block7
  · exact fast16Shell17Block8
  · exact fast16Shell17Block9
  · exact fast16Shell17Block10
  · exact fast16Shell17Block11

private def fast16Blocks18 : Fin 12 → Ball := ![⟨7169159021337015744467098493001551848751,3057726334041499663094884261830046195056,129⟩,⟨-6840776767402654421736774882,-3725339176886764460205982952,123⟩,⟨-3478162875286536,-5344405034781780,5610⟩,⟨0,0,4752⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell18Block0 : fourCells 0 23795 18 0 = fast16Blocks18 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell18Block1 : fourCells 0 23795 18 1 = fast16Blocks18 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell18Block2 : fourCells 0 23795 18 2 = fast16Blocks18 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell18Block3 : fourCells 0 23795 18 3 = fast16Blocks18 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell18Block4 : fourCells 0 23795 18 4 = fast16Blocks18 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell18Block5 : fourCells 0 23795 18 5 = fast16Blocks18 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell18Block6 : fourCells 0 23795 18 6 = fast16Blocks18 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell18Block7 : fourCells 0 23795 18 7 = fast16Blocks18 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell18Block8 : fourCells 0 23795 18 8 = fast16Blocks18 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell18Block9 : fourCells 0 23795 18 9 = fast16Blocks18 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell18Block10 : fourCells 0 23795 18 10 = fast16Blocks18 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell18Block11 : fourCells 0 23795 18 11 = fast16Blocks18 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell18 : weightedShellBall 0 23795 18 = fast16Shells 18 := by
  apply shell_from_blocks 0 23795 18 fast16Blocks18 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast16Shell18Block0
  · exact fast16Shell18Block1
  · exact fast16Shell18Block2
  · exact fast16Shell18Block3
  · exact fast16Shell18Block4
  · exact fast16Shell18Block5
  · exact fast16Shell18Block6
  · exact fast16Shell18Block7
  · exact fast16Shell18Block8
  · exact fast16Shell18Block9
  · exact fast16Shell18Block10
  · exact fast16Shell18Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell19 : weightedShellBall 0 23795 19 = fast16Shells 19 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast16Blocks20 : Fin 12 → Ball := ![⟨12377658793788842065776924346438986838,4741355198270860763144900404681679691,152⟩,⟨-506462201414772528089593,-258591671859161853449527,145⟩,⟨-11287329522,-16591870008,11487⟩,⟨0,0,2963⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell20Block0 : fourCells 0 23795 20 0 = fast16Blocks20 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell20Block1 : fourCells 0 23795 20 1 = fast16Blocks20 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell20Block2 : fourCells 0 23795 20 2 = fast16Blocks20 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell20Block3 : fourCells 0 23795 20 3 = fast16Blocks20 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell20Block4 : fourCells 0 23795 20 4 = fast16Blocks20 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell20Block5 : fourCells 0 23795 20 5 = fast16Blocks20 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell20Block6 : fourCells 0 23795 20 6 = fast16Blocks20 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell20Block7 : fourCells 0 23795 20 7 = fast16Blocks20 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell20Block8 : fourCells 0 23795 20 8 = fast16Blocks20 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell20Block9 : fourCells 0 23795 20 9 = fast16Blocks20 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell20Block10 : fourCells 0 23795 20 10 = fast16Blocks20 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell20Block11 : fourCells 0 23795 20 11 = fast16Blocks20 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell20 : weightedShellBall 0 23795 20 = fast16Shells 20 := by
  apply shell_from_blocks 0 23795 20 fast16Blocks20 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast16Shell20Block0
  · exact fast16Shell20Block1
  · exact fast16Shell20Block2
  · exact fast16Shell20Block3
  · exact fast16Shell20Block4
  · exact fast16Shell20Block5
  · exact fast16Shell20Block6
  · exact fast16Shell20Block7
  · exact fast16Shell20Block8
  · exact fast16Shell20Block9
  · exact fast16Shell20Block10
  · exact fast16Shell20Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell21 : weightedShellBall 0 23795 21 = fast16Shells 21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell22 : weightedShellBall 0 23795 22 = fast16Shells 22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell23 : weightedShellBall 0 23795 23 = fast16Shells 23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell24 : weightedShellBall 0 23795 24 = fast16Shells 24 := by decide +kernel

private def fast16Blocks25 : Fin 12 → Ball := ![⟨1556315732686686190454010932006,475379880667270742891204016185,263⟩,⟨-24449207771291,-11020791354690,242⟩,⟨0,0,58336⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell25Block0 : fourCells 0 23795 25 0 = fast16Blocks25 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell25Block1 : fourCells 0 23795 25 1 = fast16Blocks25 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell25Block2 : fourCells 0 23795 25 2 = fast16Blocks25 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell25Block3 : fourCells 0 23795 25 3 = fast16Blocks25 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell25Block4 : fourCells 0 23795 25 4 = fast16Blocks25 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell25Block5 : fourCells 0 23795 25 5 = fast16Blocks25 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell25Block6 : fourCells 0 23795 25 6 = fast16Blocks25 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell25Block7 : fourCells 0 23795 25 7 = fast16Blocks25 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell25Block8 : fourCells 0 23795 25 8 = fast16Blocks25 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell25Block9 : fourCells 0 23795 25 9 = fast16Blocks25 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell25Block10 : fourCells 0 23795 25 10 = fast16Blocks25 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell25Block11 : fourCells 0 23795 25 11 = fast16Blocks25 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell25 : weightedShellBall 0 23795 25 = fast16Shells 25 := by
  apply shell_from_blocks 0 23795 25 fast16Blocks25 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast16Shell25Block0
  · exact fast16Shell25Block1
  · exact fast16Shell25Block2
  · exact fast16Shell25Block3
  · exact fast16Shell25Block4
  · exact fast16Shell25Block5
  · exact fast16Shell25Block6
  · exact fast16Shell25Block7
  · exact fast16Shell25Block8
  · exact fast16Shell25Block9
  · exact fast16Shell25Block10
  · exact fast16Shell25Block11

private def fast16Blocks26 : Fin 12 → Ball := ![⟨65036460501111119040643159592,19092990373940332179587313762,301⟩,⟨-212107066367,-93689635862,275⟩,⟨0,0,56875⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell26Block0 : fourCells 0 23795 26 0 = fast16Blocks26 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell26Block1 : fourCells 0 23795 26 1 = fast16Blocks26 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell26Block2 : fourCells 0 23795 26 2 = fast16Blocks26 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell26Block3 : fourCells 0 23795 26 3 = fast16Blocks26 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell26Block4 : fourCells 0 23795 26 4 = fast16Blocks26 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell26Block5 : fourCells 0 23795 26 5 = fast16Blocks26 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell26Block6 : fourCells 0 23795 26 6 = fast16Blocks26 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell26Block7 : fourCells 0 23795 26 7 = fast16Blocks26 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell26Block8 : fourCells 0 23795 26 8 = fast16Blocks26 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell26Block9 : fourCells 0 23795 26 9 = fast16Blocks26 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell26Block10 : fourCells 0 23795 26 10 = fast16Blocks26 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell26Block11 : fourCells 0 23795 26 11 = fast16Blocks26 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell26 : weightedShellBall 0 23795 26 = fast16Shells 26 := by
  apply shell_from_blocks 0 23795 26 fast16Blocks26 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast16Shell26Block0
  · exact fast16Shell26Block1
  · exact fast16Shell26Block2
  · exact fast16Shell26Block3
  · exact fast16Shell26Block4
  · exact fast16Shell26Block5
  · exact fast16Shell26Block6
  · exact fast16Shell26Block7
  · exact fast16Shell26Block8
  · exact fast16Shell26Block9
  · exact fast16Shell26Block10
  · exact fast16Shell26Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell27 : weightedShellBall 0 23795 27 = fast16Shells 27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell28 : weightedShellBall 0 23795 28 = fast16Shells 28 := by decide +kernel

private def fast16Blocks29 : Fin 12 → Ball := ![⟨4770289311965223685372848,1254200332025894197433877,460⟩,⟨-139350,-58311,412⟩,⟨0,0,100973⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell29Block0 : fourCells 0 23795 29 0 = fast16Blocks29 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell29Block1 : fourCells 0 23795 29 1 = fast16Blocks29 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell29Block2 : fourCells 0 23795 29 2 = fast16Blocks29 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell29Block3 : fourCells 0 23795 29 3 = fast16Blocks29 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell29Block4 : fourCells 0 23795 29 4 = fast16Blocks29 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell29Block5 : fourCells 0 23795 29 5 = fast16Blocks29 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell29Block6 : fourCells 0 23795 29 6 = fast16Blocks29 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell29Block7 : fourCells 0 23795 29 7 = fast16Blocks29 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell29Block8 : fourCells 0 23795 29 8 = fast16Blocks29 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell29Block9 : fourCells 0 23795 29 9 = fast16Blocks29 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell29Block10 : fourCells 0 23795 29 10 = fast16Blocks29 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell29Block11 : fourCells 0 23795 29 11 = fast16Blocks29 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell29 : weightedShellBall 0 23795 29 = fast16Shells 29 := by
  apply shell_from_blocks 0 23795 29 fast16Blocks29 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast16Shell29Block0
  · exact fast16Shell29Block1
  · exact fast16Shell29Block2
  · exact fast16Shell29Block3
  · exact fast16Shell29Block4
  · exact fast16Shell29Block5
  · exact fast16Shell29Block6
  · exact fast16Shell29Block7
  · exact fast16Shell29Block8
  · exact fast16Shell29Block9
  · exact fast16Shell29Block10
  · exact fast16Shell29Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell30 : weightedShellBall 0 23795 30 = fast16Shells 30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell31 : weightedShellBall 0 23795 31 = fast16Shells 31 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast16Blocks32 : Fin 12 → Ball := ![⟨352375932066660912483,83892434924151628529,727⟩,⟨0,0,646⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell32Block0 : fourCells 0 23795 32 0 = fast16Blocks32 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell32Block1 : fourCells 0 23795 32 1 = fast16Blocks32 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell32Block2 : fourCells 0 23795 32 2 = fast16Blocks32 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell32Block3 : fourCells 0 23795 32 3 = fast16Blocks32 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell32Block4 : fourCells 0 23795 32 4 = fast16Blocks32 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell32Block5 : fourCells 0 23795 32 5 = fast16Blocks32 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell32Block6 : fourCells 0 23795 32 6 = fast16Blocks32 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell32Block7 : fourCells 0 23795 32 7 = fast16Blocks32 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell32Block8 : fourCells 0 23795 32 8 = fast16Blocks32 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell32Block9 : fourCells 0 23795 32 9 = fast16Blocks32 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell32Block10 : fourCells 0 23795 32 10 = fast16Blocks32 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell32Block11 : fourCells 0 23795 32 11 = fast16Blocks32 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell32 : weightedShellBall 0 23795 32 = fast16Shells 32 := by
  apply shell_from_blocks 0 23795 32 fast16Blocks32 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast16Shell32Block0
  · exact fast16Shell32Block1
  · exact fast16Shell32Block2
  · exact fast16Shell32Block3
  · exact fast16Shell32Block4
  · exact fast16Shell32Block5
  · exact fast16Shell32Block6
  · exact fast16Shell32Block7
  · exact fast16Shell32Block8
  · exact fast16Shell32Block9
  · exact fast16Shell32Block10
  · exact fast16Shell32Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell33 : weightedShellBall 0 23795 33 = fast16Shells 33 := by decide +kernel

private def fast16Blocks34 : Fin 12 → Ball := ![⟨622578950115734240,139441368745049544,1006⟩,⟨0,0,887⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell34Block0 : fourCells 0 23795 34 0 = fast16Blocks34 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell34Block1 : fourCells 0 23795 34 1 = fast16Blocks34 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell34Block2 : fourCells 0 23795 34 2 = fast16Blocks34 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell34Block3 : fourCells 0 23795 34 3 = fast16Blocks34 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell34Block4 : fourCells 0 23795 34 4 = fast16Blocks34 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell34Block5 : fourCells 0 23795 34 5 = fast16Blocks34 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell34Block6 : fourCells 0 23795 34 6 = fast16Blocks34 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell34Block7 : fourCells 0 23795 34 7 = fast16Blocks34 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell34Block8 : fourCells 0 23795 34 8 = fast16Blocks34 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell34Block9 : fourCells 0 23795 34 9 = fast16Blocks34 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell34Block10 : fourCells 0 23795 34 10 = fast16Blocks34 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell34Block11 : fourCells 0 23795 34 11 = fast16Blocks34 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell34 : weightedShellBall 0 23795 34 = fast16Shells 34 := by
  apply shell_from_blocks 0 23795 34 fast16Blocks34 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast16Shell34Block0
  · exact fast16Shell34Block1
  · exact fast16Shell34Block2
  · exact fast16Shell34Block3
  · exact fast16Shell34Block4
  · exact fast16Shell34Block5
  · exact fast16Shell34Block6
  · exact fast16Shell34Block7
  · exact fast16Shell34Block8
  · exact fast16Shell34Block9
  · exact fast16Shell34Block10
  · exact fast16Shell34Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell35 : weightedShellBall 0 23795 35 = fast16Shells 35 := by decide +kernel

private def fast16Blocks36 : Fin 12 → Ball := ![⟨1102838651929040,233196752549123,1416⟩,⟨0,0,929⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell36Block0 : fourCells 0 23795 36 0 = fast16Blocks36 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell36Block1 : fourCells 0 23795 36 1 = fast16Blocks36 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell36Block2 : fourCells 0 23795 36 2 = fast16Blocks36 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell36Block3 : fourCells 0 23795 36 3 = fast16Blocks36 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell36Block4 : fourCells 0 23795 36 4 = fast16Blocks36 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell36Block5 : fourCells 0 23795 36 5 = fast16Blocks36 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell36Block6 : fourCells 0 23795 36 6 = fast16Blocks36 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell36Block7 : fourCells 0 23795 36 7 = fast16Blocks36 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell36Block8 : fourCells 0 23795 36 8 = fast16Blocks36 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell36Block9 : fourCells 0 23795 36 9 = fast16Blocks36 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell36Block10 : fourCells 0 23795 36 10 = fast16Blocks36 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell36Block11 : fourCells 0 23795 36 11 = fast16Blocks36 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell36 : weightedShellBall 0 23795 36 = fast16Shells 36 := by
  apply shell_from_blocks 0 23795 36 fast16Blocks36 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast16Shell36Block0
  · exact fast16Shell36Block1
  · exact fast16Shell36Block2
  · exact fast16Shell36Block3
  · exact fast16Shell36Block4
  · exact fast16Shell36Block5
  · exact fast16Shell36Block6
  · exact fast16Shell36Block7
  · exact fast16Shell36Block8
  · exact fast16Shell36Block9
  · exact fast16Shell36Block10
  · exact fast16Shell36Block11

private def fast16Blocks37 : Fin 12 → Ball := ![⟨46458696030852,9556640442522,1682⟩,⟨0,0,757⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell37Block0 : fourCells 0 23795 37 0 = fast16Blocks37 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell37Block1 : fourCells 0 23795 37 1 = fast16Blocks37 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell37Block2 : fourCells 0 23795 37 2 = fast16Blocks37 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell37Block3 : fourCells 0 23795 37 3 = fast16Blocks37 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell37Block4 : fourCells 0 23795 37 4 = fast16Blocks37 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell37Block5 : fourCells 0 23795 37 5 = fast16Blocks37 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell37Block6 : fourCells 0 23795 37 6 = fast16Blocks37 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell37Block7 : fourCells 0 23795 37 7 = fast16Blocks37 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell37Block8 : fourCells 0 23795 37 8 = fast16Blocks37 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell37Block9 : fourCells 0 23795 37 9 = fast16Blocks37 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell37Block10 : fourCells 0 23795 37 10 = fast16Blocks37 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell37Block11 : fourCells 0 23795 37 11 = fast16Blocks37 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell37 : weightedShellBall 0 23795 37 = fast16Shells 37 := by
  apply shell_from_blocks 0 23795 37 fast16Blocks37 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast16Shell37Block0
  · exact fast16Shell37Block1
  · exact fast16Shell37Block2
  · exact fast16Shell37Block3
  · exact fast16Shell37Block4
  · exact fast16Shell37Block5
  · exact fast16Shell37Block6
  · exact fast16Shell37Block7
  · exact fast16Shell37Block8
  · exact fast16Shell37Block9
  · exact fast16Shell37Block10
  · exact fast16Shell37Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell38 : weightedShellBall 0 23795 38 = fast16Shells 38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell39 : weightedShellBall 0 23795 39 = fast16Shells 39 := by decide +kernel

private def fast16Blocks40 : Fin 12 → Ball := ![⟨3484950121,662803668,2845⟩,⟨0,0,660⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell40Block0 : fourCells 0 23795 40 0 = fast16Blocks40 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell40Block1 : fourCells 0 23795 40 1 = fast16Blocks40 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell40Block2 : fourCells 0 23795 40 2 = fast16Blocks40 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell40Block3 : fourCells 0 23795 40 3 = fast16Blocks40 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell40Block4 : fourCells 0 23795 40 4 = fast16Blocks40 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell40Block5 : fourCells 0 23795 40 5 = fast16Blocks40 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell40Block6 : fourCells 0 23795 40 6 = fast16Blocks40 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell40Block7 : fourCells 0 23795 40 7 = fast16Blocks40 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell40Block8 : fourCells 0 23795 40 8 = fast16Blocks40 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell40Block9 : fourCells 0 23795 40 9 = fast16Blocks40 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell40Block10 : fourCells 0 23795 40 10 = fast16Blocks40 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell40Block11 : fourCells 0 23795 40 11 = fast16Blocks40 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell40 : weightedShellBall 0 23795 40 = fast16Shells 40 := by
  apply shell_from_blocks 0 23795 40 fast16Blocks40 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast16Shell40Block0
  · exact fast16Shell40Block1
  · exact fast16Shell40Block2
  · exact fast16Shell40Block3
  · exact fast16Shell40Block4
  · exact fast16Shell40Block5
  · exact fast16Shell40Block6
  · exact fast16Shell40Block7
  · exact fast16Shell40Block8
  · exact fast16Shell40Block9
  · exact fast16Shell40Block10
  · exact fast16Shell40Block11

private def fast16Blocks41 : Fin 12 → Ball := ![⟨147128517,27296399,3399⟩,⟨0,0,1143⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell41Block0 : fourCells 0 23795 41 0 = fast16Blocks41 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell41Block1 : fourCells 0 23795 41 1 = fast16Blocks41 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell41Block2 : fourCells 0 23795 41 2 = fast16Blocks41 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell41Block3 : fourCells 0 23795 41 3 = fast16Blocks41 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell41Block4 : fourCells 0 23795 41 4 = fast16Blocks41 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell41Block5 : fourCells 0 23795 41 5 = fast16Blocks41 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell41Block6 : fourCells 0 23795 41 6 = fast16Blocks41 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell41Block7 : fourCells 0 23795 41 7 = fast16Blocks41 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell41Block8 : fourCells 0 23795 41 8 = fast16Blocks41 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell41Block9 : fourCells 0 23795 41 9 = fast16Blocks41 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell41Block10 : fourCells 0 23795 41 10 = fast16Blocks41 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell41Block11 : fourCells 0 23795 41 11 = fast16Blocks41 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell41 : weightedShellBall 0 23795 41 = fast16Shells 41 := by
  apply shell_from_blocks 0 23795 41 fast16Blocks41 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast16Shell41Block0
  · exact fast16Shell41Block1
  · exact fast16Shell41Block2
  · exact fast16Shell41Block3
  · exact fast16Shell41Block4
  · exact fast16Shell41Block5
  · exact fast16Shell41Block6
  · exact fast16Shell41Block7
  · exact fast16Shell41Block8
  · exact fast16Shell41Block9
  · exact fast16Shell41Block10
  · exact fast16Shell41Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell42 : weightedShellBall 0 23795 42 = fast16Shells 42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell43 : weightedShellBall 0 23795 43 = fast16Shells 43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell44 : weightedShellBall 0 23795 44 = fast16Shells 44 := by decide +kernel

private def fast16Blocks45 : Fin 12 → Ball := ![⟨396,72,7020⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell45Block0 : fourCells 0 23795 45 0 = fast16Blocks45 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell45Block1 : fourCells 0 23795 45 1 = fast16Blocks45 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell45Block2 : fourCells 0 23795 45 2 = fast16Blocks45 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell45Block3 : fourCells 0 23795 45 3 = fast16Blocks45 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell45Block4 : fourCells 0 23795 45 4 = fast16Blocks45 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell45Block5 : fourCells 0 23795 45 5 = fast16Blocks45 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell45Block6 : fourCells 0 23795 45 6 = fast16Blocks45 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell45Block7 : fourCells 0 23795 45 7 = fast16Blocks45 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell45Block8 : fourCells 0 23795 45 8 = fast16Blocks45 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell45Block9 : fourCells 0 23795 45 9 = fast16Blocks45 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell45Block10 : fourCells 0 23795 45 10 = fast16Blocks45 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell45Block11 : fourCells 0 23795 45 11 = fast16Blocks45 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell45 : weightedShellBall 0 23795 45 = fast16Shells 45 := by
  apply shell_from_blocks 0 23795 45 fast16Blocks45 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast16Shell45Block0
  · exact fast16Shell45Block1
  · exact fast16Shell45Block2
  · exact fast16Shell45Block3
  · exact fast16Shell45Block4
  · exact fast16Shell45Block5
  · exact fast16Shell45Block6
  · exact fast16Shell45Block7
  · exact fast16Shell45Block8
  · exact fast16Shell45Block9
  · exact fast16Shell45Block10
  · exact fast16Shell45Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell46 : weightedShellBall 0 23795 46 = fast16Shells 46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell47 : weightedShellBall 0 23795 47 = fast16Shells 47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell48 : weightedShellBall 0 23795 48 = fast16Shells 48 := by decide +kernel

private def fast16Blocks49 : Fin 12 → Ball := ![⟨0,0,11723⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell49Block0 : fourCells 0 23795 49 0 = fast16Blocks49 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell49Block1 : fourCells 0 23795 49 1 = fast16Blocks49 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell49Block2 : fourCells 0 23795 49 2 = fast16Blocks49 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell49Block3 : fourCells 0 23795 49 3 = fast16Blocks49 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell49Block4 : fourCells 0 23795 49 4 = fast16Blocks49 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell49Block5 : fourCells 0 23795 49 5 = fast16Blocks49 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell49Block6 : fourCells 0 23795 49 6 = fast16Blocks49 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell49Block7 : fourCells 0 23795 49 7 = fast16Blocks49 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell49Block8 : fourCells 0 23795 49 8 = fast16Blocks49 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell49Block9 : fourCells 0 23795 49 9 = fast16Blocks49 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell49Block10 : fourCells 0 23795 49 10 = fast16Blocks49 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell49Block11 : fourCells 0 23795 49 11 = fast16Blocks49 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell49 : weightedShellBall 0 23795 49 = fast16Shells 49 := by
  apply shell_from_blocks 0 23795 49 fast16Blocks49 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast16Shell49Block0
  · exact fast16Shell49Block1
  · exact fast16Shell49Block2
  · exact fast16Shell49Block3
  · exact fast16Shell49Block4
  · exact fast16Shell49Block5
  · exact fast16Shell49Block6
  · exact fast16Shell49Block7
  · exact fast16Shell49Block8
  · exact fast16Shell49Block9
  · exact fast16Shell49Block10
  · exact fast16Shell49Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast16Blocks50 : Fin 12 → Ball := ![⟨0,0,13197⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell50Block0 : fourCells 0 23795 50 0 = fast16Blocks50 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell50Block1 : fourCells 0 23795 50 1 = fast16Blocks50 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell50Block2 : fourCells 0 23795 50 2 = fast16Blocks50 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell50Block3 : fourCells 0 23795 50 3 = fast16Blocks50 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell50Block4 : fourCells 0 23795 50 4 = fast16Blocks50 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell50Block5 : fourCells 0 23795 50 5 = fast16Blocks50 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell50Block6 : fourCells 0 23795 50 6 = fast16Blocks50 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell50Block7 : fourCells 0 23795 50 7 = fast16Blocks50 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell50Block8 : fourCells 0 23795 50 8 = fast16Blocks50 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell50Block9 : fourCells 0 23795 50 9 = fast16Blocks50 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell50Block10 : fourCells 0 23795 50 10 = fast16Blocks50 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell50Block11 : fourCells 0 23795 50 11 = fast16Blocks50 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell50 : weightedShellBall 0 23795 50 = fast16Shells 50 := by
  apply shell_from_blocks 0 23795 50 fast16Blocks50 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast16Shell50Block0
  · exact fast16Shell50Block1
  · exact fast16Shell50Block2
  · exact fast16Shell50Block3
  · exact fast16Shell50Block4
  · exact fast16Shell50Block5
  · exact fast16Shell50Block6
  · exact fast16Shell50Block7
  · exact fast16Shell50Block8
  · exact fast16Shell50Block9
  · exact fast16Shell50Block10
  · exact fast16Shell50Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell51 : weightedShellBall 0 23795 51 = fast16Shells 51 := by decide +kernel

private def fast16Blocks52 : Fin 12 → Ball := ![⟨0,0,13355⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell52Block0 : fourCells 0 23795 52 0 = fast16Blocks52 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell52Block1 : fourCells 0 23795 52 1 = fast16Blocks52 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell52Block2 : fourCells 0 23795 52 2 = fast16Blocks52 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell52Block3 : fourCells 0 23795 52 3 = fast16Blocks52 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell52Block4 : fourCells 0 23795 52 4 = fast16Blocks52 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell52Block5 : fourCells 0 23795 52 5 = fast16Blocks52 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell52Block6 : fourCells 0 23795 52 6 = fast16Blocks52 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell52Block7 : fourCells 0 23795 52 7 = fast16Blocks52 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell52Block8 : fourCells 0 23795 52 8 = fast16Blocks52 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell52Block9 : fourCells 0 23795 52 9 = fast16Blocks52 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell52Block10 : fourCells 0 23795 52 10 = fast16Blocks52 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell52Block11 : fourCells 0 23795 52 11 = fast16Blocks52 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell52 : weightedShellBall 0 23795 52 = fast16Shells 52 := by
  apply shell_from_blocks 0 23795 52 fast16Blocks52 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast16Shell52Block0
  · exact fast16Shell52Block1
  · exact fast16Shell52Block2
  · exact fast16Shell52Block3
  · exact fast16Shell52Block4
  · exact fast16Shell52Block5
  · exact fast16Shell52Block6
  · exact fast16Shell52Block7
  · exact fast16Shell52Block8
  · exact fast16Shell52Block9
  · exact fast16Shell52Block10
  · exact fast16Shell52Block11

private def fast16Blocks53 : Fin 12 → Ball := ![⟨0,0,16063⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell53Block0 : fourCells 0 23795 53 0 = fast16Blocks53 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell53Block1 : fourCells 0 23795 53 1 = fast16Blocks53 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell53Block2 : fourCells 0 23795 53 2 = fast16Blocks53 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell53Block3 : fourCells 0 23795 53 3 = fast16Blocks53 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell53Block4 : fourCells 0 23795 53 4 = fast16Blocks53 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell53Block5 : fourCells 0 23795 53 5 = fast16Blocks53 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell53Block6 : fourCells 0 23795 53 6 = fast16Blocks53 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell53Block7 : fourCells 0 23795 53 7 = fast16Blocks53 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell53Block8 : fourCells 0 23795 53 8 = fast16Blocks53 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell53Block9 : fourCells 0 23795 53 9 = fast16Blocks53 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell53Block10 : fourCells 0 23795 53 10 = fast16Blocks53 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell53Block11 : fourCells 0 23795 53 11 = fast16Blocks53 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell53 : weightedShellBall 0 23795 53 = fast16Shells 53 := by
  apply shell_from_blocks 0 23795 53 fast16Blocks53 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast16Shell53Block0
  · exact fast16Shell53Block1
  · exact fast16Shell53Block2
  · exact fast16Shell53Block3
  · exact fast16Shell53Block4
  · exact fast16Shell53Block5
  · exact fast16Shell53Block6
  · exact fast16Shell53Block7
  · exact fast16Shell53Block8
  · exact fast16Shell53Block9
  · exact fast16Shell53Block10
  · exact fast16Shell53Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell54 : weightedShellBall 0 23795 54 = fast16Shells 54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell55 : weightedShellBall 0 23795 55 = fast16Shells 55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell56 : weightedShellBall 0 23795 56 = fast16Shells 56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell57 : weightedShellBall 0 23795 57 = fast16Shells 57 := by decide +kernel

private def fast16Blocks58 : Fin 12 → Ball := ![⟨0,0,20088⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell58Block0 : fourCells 0 23795 58 0 = fast16Blocks58 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell58Block1 : fourCells 0 23795 58 1 = fast16Blocks58 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell58Block2 : fourCells 0 23795 58 2 = fast16Blocks58 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell58Block3 : fourCells 0 23795 58 3 = fast16Blocks58 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell58Block4 : fourCells 0 23795 58 4 = fast16Blocks58 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell58Block5 : fourCells 0 23795 58 5 = fast16Blocks58 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell58Block6 : fourCells 0 23795 58 6 = fast16Blocks58 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell58Block7 : fourCells 0 23795 58 7 = fast16Blocks58 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell58Block8 : fourCells 0 23795 58 8 = fast16Blocks58 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell58Block9 : fourCells 0 23795 58 9 = fast16Blocks58 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell58Block10 : fourCells 0 23795 58 10 = fast16Blocks58 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell58Block11 : fourCells 0 23795 58 11 = fast16Blocks58 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell58 : weightedShellBall 0 23795 58 = fast16Shells 58 := by
  apply shell_from_blocks 0 23795 58 fast16Blocks58 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast16Shell58Block0
  · exact fast16Shell58Block1
  · exact fast16Shell58Block2
  · exact fast16Shell58Block3
  · exact fast16Shell58Block4
  · exact fast16Shell58Block5
  · exact fast16Shell58Block6
  · exact fast16Shell58Block7
  · exact fast16Shell58Block8
  · exact fast16Shell58Block9
  · exact fast16Shell58Block10
  · exact fast16Shell58Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell59 : weightedShellBall 0 23795 59 = fast16Shells 59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shell60 : weightedShellBall 0 23795 60 = fast16Shells 60 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast16Shells_correct : ∀ n : Fin 61, weightedShellBall 0 23795 n.val = fast16Shells n := by
  intro n
  fin_cases n
  · exact fast16Shell0
  · exact fast16Shell1
  · exact fast16Shell2
  · exact fast16Shell3
  · exact fast16Shell4
  · exact fast16Shell5
  · exact fast16Shell6
  · exact fast16Shell7
  · exact fast16Shell8
  · exact fast16Shell9
  · exact fast16Shell10
  · exact fast16Shell11
  · exact fast16Shell12
  · exact fast16Shell13
  · exact fast16Shell14
  · exact fast16Shell15
  · exact fast16Shell16
  · exact fast16Shell17
  · exact fast16Shell18
  · exact fast16Shell19
  · exact fast16Shell20
  · exact fast16Shell21
  · exact fast16Shell22
  · exact fast16Shell23
  · exact fast16Shell24
  · exact fast16Shell25
  · exact fast16Shell26
  · exact fast16Shell27
  · exact fast16Shell28
  · exact fast16Shell29
  · exact fast16Shell30
  · exact fast16Shell31
  · exact fast16Shell32
  · exact fast16Shell33
  · exact fast16Shell34
  · exact fast16Shell35
  · exact fast16Shell36
  · exact fast16Shell37
  · exact fast16Shell38
  · exact fast16Shell39
  · exact fast16Shell40
  · exact fast16Shell41
  · exact fast16Shell42
  · exact fast16Shell43
  · exact fast16Shell44
  · exact fast16Shell45
  · exact fast16Shell46
  · exact fast16Shell47
  · exact fast16Shell48
  · exact fast16Shell49
  · exact fast16Shell50
  · exact fast16Shell51
  · exact fast16Shell52
  · exact fast16Shell53
  · exact fast16Shell54
  · exact fast16Shell55
  · exact fast16Shell56
  · exact fast16Shell57
  · exact fast16Shell58
  · exact fast16Shell59
  · exact fast16Shell60

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private def endpointCert16 : endpointGuard 0 8 false := by
  have h := endpointSum_eq_table 0 23795 fast16Shells fast16Shells_correct
  unfold endpointGuard
  rw [show endpointMilli 0 8 false = 23795 by decide, h]
  decide +kernel

end A263979EndpointRuntime
namespace A263979EndpointRuntime

def fast17Shells : Fin 61 → Ball := ![⟨0,0,0⟩,⟨332401540899825260268720148031695728299411126186099994875541980,12299991359234852142765784197673056200838771934344331498089859056,20395928⟩,⟨-338078615585133231573506698291714335539038819625126916594941216,-2084861695770370488269212004681505281025814635449956055115234976,13136368⟩,⟨0,0,0⟩,⟨5942450762241202743269776915796314414367179689744995088820608,13508574811036444749997514167554690870533360411023470517010240,10510016⟩,⟨-265269529802453869744736283583355211194653454209709612696144,-457131250064996612919644423980771613602207099282090255737968,21955248⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-112845293698905646034247712049917243389776224240599416064,-113123513563927468001325892100235771946695243327119688448,7191296⟩,⟨6119196875098401808712873374883146726663188809577296592,5392752819009212570167020157653302385438896448839096400,16051608⟩,⟨178965422143162119627871666299680563180411629443795168,140802356548971357315697013121795276958176352779352608,16742880⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-55426606870681797337028713303471343852604192954376,-33065009427376126725859240619084847480308376565296,262766280⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨4262505191796796099715707500989620090365674496,2051321317208833167115740288339515688794724352,6427648⟩,⟨222450592794916018134333739446054808395640304,100596775785826463292029993198365708560818176,11276440⟩,⟨-9291110645606466710036259085373557218756576,-3962930442681802252242286066040002912259952,13755744⟩,⟨0,0,0⟩,⟨-11090263853527238919711694692186774686208,-4248388677101112853072651772271975203840,13215104⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-2670618791037283327432907827907796,-815780485315713544300423390677036,100974588⟩,⟨247657202809700124645777635667584,72708692430655534973263331111072,218777216⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1564646456475094765849185352,411392823600124687491770288,33408112⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-1443325358753623718105088,-343636345141368267878400,5623808⟩,⟨0,0,0⟩,⟨-3207513965913660918368,-718429309688473408928,9752736⟩,⟨0,0,0⟩,⟨5717095150032371520,1208938523284326528,12156480⟩,⟨401773441846509904,82649024282364272,21092472⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨12490024816640,2375581322240,12561920⟩,⟨-1787900914240,-331718916200,55194384⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-1796256,-326592,31847256⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,112587692⟩,⟨0,0,90591072⟩,⟨0,0,0⟩,⟨0,0,203438592⟩,⟨0,0,159483392⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,26355456⟩,⟨0,0,0⟩,⟨0,0,0⟩]

end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell0 : weightedShellBall 0 23796 0 = fast17Shells 0 := by decide +kernel

private def fast17Blocks1 : Fin 12 → Ball := ![⟨-144606292388511123290311664186314713162224289864234898609023491,4820246625127968799277631517098477069447674110930608802067500119,1846⟩,⟨-209454699231501912866410219372610253787899192752592283803358702,-1139849651940441915326416891262095950097123440686357273111595948,794⟩,⟨494226969674361687601632740205421797474653045870291451413075785,-670688691241017640084985860460422347953404579493450712321859093,620⟩,⟨-50306744396319525166671030907571421575544341126174967466731918,62328722425961759266113040221266407853684897921640049912866952,188⟩,⟨-6789973883609441854744929959660670128320211211676827263150516,2973958719181394115193900173454414757813810219936963433650160,411⟩,⟨31012466754443792110672664748627924146864518577186609022229,-13123682662108293024426202718934046526724210397174489558679,424⟩,⟨112984614044044932887182946935742212546414597643880911793,399736047001946212276839152895926677031087824180371888,1848⟩,⟨-831852937182233097537619596545238874899888021389875,-13298200590474133080239317613633632719263078517789,2513⟩,⟨-4256176185616462192549876055309123313768429634,-2064420968349729701971767242180224728105898262,27068⟩,⟨94963441733156842748612695894818144,56274178639237931568120127289228776,28962⟩,⟨1092811133148199853141680,1791176117838258746276640,2198144⟩,⟨0,0,2836164⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell1Block0 : fourCells 0 23796 1 0 = fast17Blocks1 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell1Block1 : fourCells 0 23796 1 1 = fast17Blocks1 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell1Block2 : fourCells 0 23796 1 2 = fast17Blocks1 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell1Block3 : fourCells 0 23796 1 3 = fast17Blocks1 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell1Block4 : fourCells 0 23796 1 4 = fast17Blocks1 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell1Block5 : fourCells 0 23796 1 5 = fast17Blocks1 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell1Block6 : fourCells 0 23796 1 6 = fast17Blocks1 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell1Block7 : fourCells 0 23796 1 7 = fast17Blocks1 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell1Block8 : fourCells 0 23796 1 8 = fast17Blocks1 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell1Block9 : fourCells 0 23796 1 9 = fast17Blocks1 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell1Block10 : fourCells 0 23796 1 10 = fast17Blocks1 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell1Block11 : fourCells 0 23796 1 11 = fast17Blocks1 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell1 : weightedShellBall 0 23796 1 = fast17Shells 1 := by
  apply shell_from_blocks 0 23796 1 fast17Blocks1 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast17Shell1Block0
  · exact fast17Shell1Block1
  · exact fast17Shell1Block2
  · exact fast17Shell1Block3
  · exact fast17Shell1Block4
  · exact fast17Shell1Block5
  · exact fast17Shell1Block6
  · exact fast17Shell1Block7
  · exact fast17Shell1Block8
  · exact fast17Shell1Block9
  · exact fast17Shell1Block10
  · exact fast17Shell1Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast17Blocks2 : Fin 12 → Ball := ![⟨22169668309748801716554460219864744931825449913058179405936847,145597454898904670682786485356100769505231828675624722140423032,119⟩,⟨-1513572164558568165933791574230764316268745254932586066880967,-14078273763026184201927706089902428856928255537556299622572856,75⟩,⟨476063346434913882808995387929122584525251500159796923501034,-1220857970461903302044282799785506328800664803327974303286921,155⟩,⟨-2231855440807384189654991161433637055249633061214657571085,5518736331053385221078739167325980481061827161095330156894,166⟩,⟨-14162219079055746896761463372910213085785975559685990960,14084002919766374937996632115259312030166285972188258467,504⟩,⟨105565189987294492471648702477210402886449627409708,-102400539007971371411066690734766580413822800208619,535⟩,⟨789863761888723179163392572080296633913103332,-274576791543057820656025570582773957717637340,5018⟩,⟨-18900978547132911576433574830085819,4850691851664769968906490952066011,6751⟩,⟨-360565419427692342238264,-87018418283972722496482,405080⟩,⟨0,0,402620⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell2Block0 : fourCells 0 23796 2 0 = fast17Blocks2 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell2Block1 : fourCells 0 23796 2 1 = fast17Blocks2 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell2Block2 : fourCells 0 23796 2 2 = fast17Blocks2 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell2Block3 : fourCells 0 23796 2 3 = fast17Blocks2 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell2Block4 : fourCells 0 23796 2 4 = fast17Blocks2 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell2Block5 : fourCells 0 23796 2 5 = fast17Blocks2 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell2Block6 : fourCells 0 23796 2 6 = fast17Blocks2 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell2Block7 : fourCells 0 23796 2 7 = fast17Blocks2 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell2Block8 : fourCells 0 23796 2 8 = fast17Blocks2 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell2Block9 : fourCells 0 23796 2 9 = fast17Blocks2 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell2Block10 : fourCells 0 23796 2 10 = fast17Blocks2 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell2Block11 : fourCells 0 23796 2 11 = fast17Blocks2 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell2 : weightedShellBall 0 23796 2 = fast17Shells 2 := by
  apply shell_from_blocks 0 23796 2 fast17Blocks2 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast17Shell2Block0
  · exact fast17Shell2Block1
  · exact fast17Shell2Block2
  · exact fast17Shell2Block3
  · exact fast17Shell2Block4
  · exact fast17Shell2Block5
  · exact fast17Shell2Block6
  · exact fast17Shell2Block7
  · exact fast17Shell2Block8
  · exact fast17Shell2Block9
  · exact fast17Shell2Block10
  · exact fast17Shell2Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell3 : weightedShellBall 0 23796 3 = fast17Shells 3 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast17Blocks4 : Fin 12 → Ball := ![⟨93262390994593413886519776192219468442844213513596555050623,212043519964818851641555329570322064163521419722588886830805,73⟩,⟨-411604896481536601572571258975472309869748154334944280248,-968507784147016676229470346820136285400559136838261671388,72⟩,⟨7062282573629714055102343350606614310532895410084572,-3530784223531445095357069973565387177629141073904515422,175⟩,⟨-375593742521749910040065655510114782131597804584,25996012593926760713155923600308300618515182881249,193⟩,⟨-64308549247570232421538985663359043668551860,133104553898971666049167406073033960858439572,1122⟩,⟨1754002553123472512230703859564823,-2970308290372337466514035485672756,1159⟩,⟨55921672670579934199496,-34236382160875549463775,71073⟩,⟨0,0,90352⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell4Block0 : fourCells 0 23796 4 0 = fast17Blocks4 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell4Block1 : fourCells 0 23796 4 1 = fast17Blocks4 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell4Block2 : fourCells 0 23796 4 2 = fast17Blocks4 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell4Block3 : fourCells 0 23796 4 3 = fast17Blocks4 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell4Block4 : fourCells 0 23796 4 4 = fast17Blocks4 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell4Block5 : fourCells 0 23796 4 5 = fast17Blocks4 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell4Block6 : fourCells 0 23796 4 6 = fast17Blocks4 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell4Block7 : fourCells 0 23796 4 7 = fast17Blocks4 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell4Block8 : fourCells 0 23796 4 8 = fast17Blocks4 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell4Block9 : fourCells 0 23796 4 9 = fast17Blocks4 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell4Block10 : fourCells 0 23796 4 10 = fast17Blocks4 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell4Block11 : fourCells 0 23796 4 11 = fast17Blocks4 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell4 : weightedShellBall 0 23796 4 = fast17Shells 4 := by
  apply shell_from_blocks 0 23796 4 fast17Blocks4 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast17Shell4Block0
  · exact fast17Shell4Block1
  · exact fast17Shell4Block2
  · exact fast17Shell4Block3
  · exact fast17Shell4Block4
  · exact fast17Shell4Block5
  · exact fast17Shell4Block6
  · exact fast17Shell4Block7
  · exact fast17Shell4Block8
  · exact fast17Shell4Block9
  · exact fast17Shell4Block10
  · exact fast17Shell4Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast17Blocks5 : Fin 12 → Ball := ![⟨4741246946456090256700665569116124012195815736701284606130,8170471048224720903109755323423354243807381533213184912603,75⟩,⟨-4290380033839635335765329219009498746184098507758555479,-7407300688587037348661702539766797799800665261556947065,75⟩,⟨-677092868183512507195785260860881303341837584070909,-5710662946776315715683489920885648333373648323717238,193⟩,⟨150950598806225256893533046199610464468627260,1752426580996856380181786082682626996239543038,215⟩,⟨-152337062523126720834623485450331698764,395847063025660944153275102489746669959,1936⟩,⟨8306553192974700132142368,-16190555792736249102779465,1968⟩,⟨531746318968,-360004543654,303466⟩,⟨0,0,84130⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell5Block0 : fourCells 0 23796 5 0 = fast17Blocks5 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell5Block1 : fourCells 0 23796 5 1 = fast17Blocks5 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell5Block2 : fourCells 0 23796 5 2 = fast17Blocks5 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell5Block3 : fourCells 0 23796 5 3 = fast17Blocks5 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell5Block4 : fourCells 0 23796 5 4 = fast17Blocks5 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell5Block5 : fourCells 0 23796 5 5 = fast17Blocks5 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell5Block6 : fourCells 0 23796 5 6 = fast17Blocks5 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell5Block7 : fourCells 0 23796 5 7 = fast17Blocks5 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell5Block8 : fourCells 0 23796 5 8 = fast17Blocks5 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell5Block9 : fourCells 0 23796 5 9 = fast17Blocks5 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell5Block10 : fourCells 0 23796 5 10 = fast17Blocks5 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell5Block11 : fourCells 0 23796 5 11 = fast17Blocks5 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell5 : weightedShellBall 0 23796 5 = fast17Shells 5 := by
  apply shell_from_blocks 0 23796 5 fast17Blocks5 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast17Shell5Block0
  · exact fast17Shell5Block1
  · exact fast17Shell5Block2
  · exact fast17Shell5Block3
  · exact fast17Shell5Block4
  · exact fast17Shell5Block5
  · exact fast17Shell5Block6
  · exact fast17Shell5Block7
  · exact fast17Shell5Block8
  · exact fast17Shell5Block9
  · exact fast17Shell5Block10
  · exact fast17Shell5Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell6 : weightedShellBall 0 23796 6 = fast17Shells 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell7 : weightedShellBall 0 23796 7 = fast17Shells 7 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast17Blocks8 : Fin 12 → Ball := ![⟨440805133605944243361426312736711880235228978168615884,441892018871209929597839904882976494188240897972586239,79⟩,⟨-3205085975592196954631669916775514387535555766492,-3293987448239078780714867466492310059995151994276,80⟩,⟨-8618471343344048095870094250848600505660771,-24670018639470345781141178998041635257008556,297⟩,⟨152492224066923516774118145085374,590421782165889448950645249888879,344⟩,⟨-2701995453584312432526,11271837688381433088997,13861⟩,⟨0,0,13430⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell8Block0 : fourCells 0 23796 8 0 = fast17Blocks8 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell8Block1 : fourCells 0 23796 8 1 = fast17Blocks8 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell8Block2 : fourCells 0 23796 8 2 = fast17Blocks8 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell8Block3 : fourCells 0 23796 8 3 = fast17Blocks8 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell8Block4 : fourCells 0 23796 8 4 = fast17Blocks8 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell8Block5 : fourCells 0 23796 8 5 = fast17Blocks8 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell8Block6 : fourCells 0 23796 8 6 = fast17Blocks8 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell8Block7 : fourCells 0 23796 8 7 = fast17Blocks8 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell8Block8 : fourCells 0 23796 8 8 = fast17Blocks8 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell8Block9 : fourCells 0 23796 8 9 = fast17Blocks8 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell8Block10 : fourCells 0 23796 8 10 = fast17Blocks8 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell8Block11 : fourCells 0 23796 8 11 = fast17Blocks8 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell8 : weightedShellBall 0 23796 8 = fast17Shells 8 := by
  apply shell_from_blocks 0 23796 8 fast17Blocks8 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast17Shell8Block0
  · exact fast17Shell8Block1
  · exact fast17Shell8Block2
  · exact fast17Shell8Block3
  · exact fast17Shell8Block4
  · exact fast17Shell8Block5
  · exact fast17Shell8Block6
  · exact fast17Shell8Block7
  · exact fast17Shell8Block8
  · exact fast17Shell8Block9
  · exact fast17Shell8Block10
  · exact fast17Shell8Block11

private def fast17Blocks9 : Fin 12 → Ball := ![⟨18886437835325305892128435203232723482471101354167685,16644324367920824290049598383925553512398821671323047,81⟩,⟨-27726980491705057150874839691005347008992633768,-25543777396191118181103129532968391080668200893,81⟩,⟨-16413542895761632333539622176239016555455,-40920166317199814029486529917885378019235,364⟩,⟨12411604540259554140384110842,42279076991831615199213802870,425⟩,⟨-7516843082245796,35279193459980311,28251⟩,⟨0,0,20340⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell9Block0 : fourCells 0 23796 9 0 = fast17Blocks9 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell9Block1 : fourCells 0 23796 9 1 = fast17Blocks9 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell9Block2 : fourCells 0 23796 9 2 = fast17Blocks9 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell9Block3 : fourCells 0 23796 9 3 = fast17Blocks9 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell9Block4 : fourCells 0 23796 9 4 = fast17Blocks9 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell9Block5 : fourCells 0 23796 9 5 = fast17Blocks9 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell9Block6 : fourCells 0 23796 9 6 = fast17Blocks9 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell9Block7 : fourCells 0 23796 9 7 = fast17Blocks9 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell9Block8 : fourCells 0 23796 9 8 = fast17Blocks9 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell9Block9 : fourCells 0 23796 9 9 = fast17Blocks9 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell9Block10 : fourCells 0 23796 9 10 = fast17Blocks9 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell9Block11 : fourCells 0 23796 9 11 = fast17Blocks9 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell9 : weightedShellBall 0 23796 9 = fast17Shells 9 := by
  apply shell_from_blocks 0 23796 9 fast17Blocks9 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast17Shell9Block0
  · exact fast17Shell9Block1
  · exact fast17Shell9Block2
  · exact fast17Shell9Block3
  · exact fast17Shell9Block4
  · exact fast17Shell9Block5
  · exact fast17Shell9Block6
  · exact fast17Shell9Block7
  · exact fast17Shell9Block8
  · exact fast17Shell9Block9
  · exact fast17Shell9Block10
  · exact fast17Shell9Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast17Blocks10 : Fin 12 → Ball := ![⟨798953015500855824113184924681223461845973203277699,628582148880910607898053272394914406542460624054628,84⟩,⟨-238075994441490480498978580329880463419758399,-200001505691718341414630642901119354542275840,84⟩,⟨-30491426848773566923631382176014153075,-68499591778766531922579806594115996419,460⟩,⟨987854442186382386946265,3061379989375235266651557,539⟩,⟨-21382009833,111485331041,58450⟩,⟨0,0,15128⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell10Block0 : fourCells 0 23796 10 0 = fast17Blocks10 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell10Block1 : fourCells 0 23796 10 1 = fast17Blocks10 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell10Block2 : fourCells 0 23796 10 2 = fast17Blocks10 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell10Block3 : fourCells 0 23796 10 3 = fast17Blocks10 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell10Block4 : fourCells 0 23796 10 4 = fast17Blocks10 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell10Block5 : fourCells 0 23796 10 5 = fast17Blocks10 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell10Block6 : fourCells 0 23796 10 6 = fast17Blocks10 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell10Block7 : fourCells 0 23796 10 7 = fast17Blocks10 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell10Block8 : fourCells 0 23796 10 8 = fast17Blocks10 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell10Block9 : fourCells 0 23796 10 9 = fast17Blocks10 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell10Block10 : fourCells 0 23796 10 10 = fast17Blocks10 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell10Block11 : fourCells 0 23796 10 11 = fast17Blocks10 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell10 : weightedShellBall 0 23796 10 = fast17Shells 10 := by
  apply shell_from_blocks 0 23796 10 fast17Blocks10 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast17Shell10Block0
  · exact fast17Shell10Block1
  · exact fast17Shell10Block2
  · exact fast17Shell10Block3
  · exact fast17Shell10Block4
  · exact fast17Shell10Block5
  · exact fast17Shell10Block6
  · exact fast17Shell10Block7
  · exact fast17Shell10Block8
  · exact fast17Shell10Block9
  · exact fast17Shell10Block10
  · exact fast17Shell10Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell11 : weightedShellBall 0 23796 11 = fast17Shells 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell12 : weightedShellBall 0 23796 12 = fast17Shells 12 := by decide +kernel

private def fast17Blocks13 : Fin 12 → Ball := ![⟨58221225853025478616224495540157403822396771998,34732152861069152435474968706024085667390313032,94⟩,⟨-148527792154322342238336154690455934067,-101220279487618293200310638996661690548,92⟩,⟨-183510647730947989254789247806,-336659994183145330793308452843,1056⟩,⟨472222562138,1223744091457,1240⟩,⟨0,0,273533⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell13Block0 : fourCells 0 23796 13 0 = fast17Blocks13 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell13Block1 : fourCells 0 23796 13 1 = fast17Blocks13 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell13Block2 : fourCells 0 23796 13 2 = fast17Blocks13 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell13Block3 : fourCells 0 23796 13 3 = fast17Blocks13 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell13Block4 : fourCells 0 23796 13 4 = fast17Blocks13 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell13Block5 : fourCells 0 23796 13 5 = fast17Blocks13 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell13Block6 : fourCells 0 23796 13 6 = fast17Blocks13 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell13Block7 : fourCells 0 23796 13 7 = fast17Blocks13 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell13Block8 : fourCells 0 23796 13 8 = fast17Blocks13 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell13Block9 : fourCells 0 23796 13 9 = fast17Blocks13 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell13Block10 : fourCells 0 23796 13 10 = fast17Blocks13 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell13Block11 : fourCells 0 23796 13 11 = fast17Blocks13 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell13 : weightedShellBall 0 23796 13 = fast17Shells 13 := by
  apply shell_from_blocks 0 23796 13 fast17Blocks13 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast17Shell13Block0
  · exact fast17Shell13Block1
  · exact fast17Shell13Block2
  · exact fast17Shell13Block3
  · exact fast17Shell13Block4
  · exact fast17Shell13Block5
  · exact fast17Shell13Block6
  · exact fast17Shell13Block7
  · exact fast17Shell13Block8
  · exact fast17Shell13Block9
  · exact fast17Shell13Block10
  · exact fast17Shell13Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell14 : weightedShellBall 0 23796 14 = fast17Shells 14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell15 : weightedShellBall 0 23796 15 = fast17Shells 15 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast17Blocks16 : Fin 12 → Ball := ![⟨4162602726456965003714996622112898270565140,2003243473891420917141370976580552206292580,110⟩,⟨-92906312585303442694832052215181,-54669777378159946267075828533541,108⟩,⟨-1072572982890348852230,-1745904981918087920441,2792⟩,⟨0,0,3267⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell16Block0 : fourCells 0 23796 16 0 = fast17Blocks16 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell16Block1 : fourCells 0 23796 16 1 = fast17Blocks16 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell16Block2 : fourCells 0 23796 16 2 = fast17Blocks16 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell16Block3 : fourCells 0 23796 16 3 = fast17Blocks16 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell16Block4 : fourCells 0 23796 16 4 = fast17Blocks16 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell16Block5 : fourCells 0 23796 16 5 = fast17Blocks16 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell16Block6 : fourCells 0 23796 16 6 = fast17Blocks16 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell16Block7 : fourCells 0 23796 16 7 = fast17Blocks16 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell16Block8 : fourCells 0 23796 16 8 = fast17Blocks16 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell16Block9 : fourCells 0 23796 16 9 = fast17Blocks16 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell16Block10 : fourCells 0 23796 16 10 = fast17Blocks16 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell16Block11 : fourCells 0 23796 16 11 = fast17Blocks16 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell16 : weightedShellBall 0 23796 16 = fast17Shells 16 := by
  apply shell_from_blocks 0 23796 16 fast17Blocks16 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast17Shell16Block0
  · exact fast17Shell16Block1
  · exact fast17Shell16Block2
  · exact fast17Shell16Block3
  · exact fast17Shell16Block4
  · exact fast17Shell16Block5
  · exact fast17Shell16Block6
  · exact fast17Shell16Block7
  · exact fast17Shell16Block8
  · exact fast17Shell16Block9
  · exact fast17Shell16Block10
  · exact fast17Shell16Block11

private def fast17Blocks17 : Fin 12 → Ball := ![⟨172710087574489114751154948867981493594287,78103086790688301552418770580206832799940,119⟩,⟨-796554087850425955398348268008,-450364213883117587752443537534,115⟩,⟨-1930174962952472521,-3049577574180752454,3939⟩,⟨0,0,4582⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell17Block0 : fourCells 0 23796 17 0 = fast17Blocks17 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell17Block1 : fourCells 0 23796 17 1 = fast17Blocks17 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell17Block2 : fourCells 0 23796 17 2 = fast17Blocks17 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell17Block3 : fourCells 0 23796 17 3 = fast17Blocks17 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell17Block4 : fourCells 0 23796 17 4 = fast17Blocks17 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell17Block5 : fourCells 0 23796 17 5 = fast17Blocks17 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell17Block6 : fourCells 0 23796 17 6 = fast17Blocks17 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell17Block7 : fourCells 0 23796 17 7 = fast17Blocks17 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell17Block8 : fourCells 0 23796 17 8 = fast17Blocks17 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell17Block9 : fourCells 0 23796 17 9 = fast17Blocks17 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell17Block10 : fourCells 0 23796 17 10 = fast17Blocks17 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell17Block11 : fourCells 0 23796 17 11 = fast17Blocks17 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell17 : weightedShellBall 0 23796 17 = fast17Shells 17 := by
  apply shell_from_blocks 0 23796 17 fast17Blocks17 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast17Shell17Block0
  · exact fast17Shell17Block1
  · exact fast17Shell17Block2
  · exact fast17Shell17Block3
  · exact fast17Shell17Block4
  · exact fast17Shell17Block5
  · exact fast17Shell17Block6
  · exact fast17Shell17Block7
  · exact fast17Shell17Block8
  · exact fast17Shell17Block9
  · exact fast17Shell17Block10
  · exact fast17Shell17Block11

private def fast17Blocks18 : Fin 12 → Ball := ![⟨7169066856184668455294234325931298549435,3057816699603884235479685836481262824598,129⟩,⟨-6839203723043285650756756681,-3728176650756055973664248803,123⟩,⟨-3474405883444948,-5346834756822508,5610⟩,⟨0,0,4752⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell18Block0 : fourCells 0 23796 18 0 = fast17Blocks18 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell18Block1 : fourCells 0 23796 18 1 = fast17Blocks18 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell18Block2 : fourCells 0 23796 18 2 = fast17Blocks18 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell18Block3 : fourCells 0 23796 18 3 = fast17Blocks18 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell18Block4 : fourCells 0 23796 18 4 = fast17Blocks18 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell18Block5 : fourCells 0 23796 18 5 = fast17Blocks18 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell18Block6 : fourCells 0 23796 18 6 = fast17Blocks18 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell18Block7 : fourCells 0 23796 18 7 = fast17Blocks18 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell18Block8 : fourCells 0 23796 18 8 = fast17Blocks18 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell18Block9 : fourCells 0 23796 18 9 = fast17Blocks18 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell18Block10 : fourCells 0 23796 18 10 = fast17Blocks18 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell18Block11 : fourCells 0 23796 18 11 = fast17Blocks18 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell18 : weightedShellBall 0 23796 18 = fast17Shells 18 := by
  apply shell_from_blocks 0 23796 18 fast17Blocks18 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast17Shell18Block0
  · exact fast17Shell18Block1
  · exact fast17Shell18Block2
  · exact fast17Shell18Block3
  · exact fast17Shell18Block4
  · exact fast17Shell18Block5
  · exact fast17Shell18Block6
  · exact fast17Shell18Block7
  · exact fast17Shell18Block8
  · exact fast17Shell18Block9
  · exact fast17Shell18Block10
  · exact fast17Shell18Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell19 : weightedShellBall 0 23796 19 = fast17Shells 19 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast17Blocks20 : Fin 12 → Ball := ![⟨12377526622240728362046945161856386761,4741505219979179396393446431559407611,152⟩,⟨-506353440143038765108293,-258801446290419120396691,145⟩,⟨-11275681720,-16599752880,11488⟩,⟨0,0,2964⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell20Block0 : fourCells 0 23796 20 0 = fast17Blocks20 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell20Block1 : fourCells 0 23796 20 1 = fast17Blocks20 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell20Block2 : fourCells 0 23796 20 2 = fast17Blocks20 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell20Block3 : fourCells 0 23796 20 3 = fast17Blocks20 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell20Block4 : fourCells 0 23796 20 4 = fast17Blocks20 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell20Block5 : fourCells 0 23796 20 5 = fast17Blocks20 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell20Block6 : fourCells 0 23796 20 6 = fast17Blocks20 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell20Block7 : fourCells 0 23796 20 7 = fast17Blocks20 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell20Block8 : fourCells 0 23796 20 8 = fast17Blocks20 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell20Block9 : fourCells 0 23796 20 9 = fast17Blocks20 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell20Block10 : fourCells 0 23796 20 10 = fast17Blocks20 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell20Block11 : fourCells 0 23796 20 11 = fast17Blocks20 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell20 : weightedShellBall 0 23796 20 = fast17Shells 20 := by
  apply shell_from_blocks 0 23796 20 fast17Blocks20 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast17Shell20Block0
  · exact fast17Shell20Block1
  · exact fast17Shell20Block2
  · exact fast17Shell20Block3
  · exact fast17Shell20Block4
  · exact fast17Shell20Block5
  · exact fast17Shell20Block6
  · exact fast17Shell20Block7
  · exact fast17Shell20Block8
  · exact fast17Shell20Block9
  · exact fast17Shell20Block10
  · exact fast17Shell20Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell21 : weightedShellBall 0 23796 21 = fast17Shells 21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell22 : weightedShellBall 0 23796 22 = fast17Shells 22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell23 : weightedShellBall 0 23796 23 = fast17Shells 23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell24 : weightedShellBall 0 23796 24 = fast17Shells 24 := by decide +kernel

private def fast17Blocks25 : Fin 12 → Ball := ![⟨1556304656781633665139774447627,475396553214285293257240132986,263⟩,⟨-24444606715746,-11030886175715,242⟩,⟨0,0,58338⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell25Block0 : fourCells 0 23796 25 0 = fast17Blocks25 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell25Block1 : fourCells 0 23796 25 1 = fast17Blocks25 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell25Block2 : fourCells 0 23796 25 2 = fast17Blocks25 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell25Block3 : fourCells 0 23796 25 3 = fast17Blocks25 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell25Block4 : fourCells 0 23796 25 4 = fast17Blocks25 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell25Block5 : fourCells 0 23796 25 5 = fast17Blocks25 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell25Block6 : fourCells 0 23796 25 6 = fast17Blocks25 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell25Block7 : fourCells 0 23796 25 7 = fast17Blocks25 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell25Block8 : fourCells 0 23796 25 8 = fast17Blocks25 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell25Block9 : fourCells 0 23796 25 9 = fast17Blocks25 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell25Block10 : fourCells 0 23796 25 10 = fast17Blocks25 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell25Block11 : fourCells 0 23796 25 11 = fast17Blocks25 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell25 : weightedShellBall 0 23796 25 = fast17Shells 25 := by
  apply shell_from_blocks 0 23796 25 fast17Blocks25 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast17Shell25Block0
  · exact fast17Shell25Block1
  · exact fast17Shell25Block2
  · exact fast17Shell25Block3
  · exact fast17Shell25Block4
  · exact fast17Shell25Block5
  · exact fast17Shell25Block6
  · exact fast17Shell25Block7
  · exact fast17Shell25Block8
  · exact fast17Shell25Block9
  · exact fast17Shell25Block10
  · exact fast17Shell25Block11

private def fast17Blocks26 : Fin 12 → Ball := ![⟨65036030149606125381652460663,19093669230739373773730770501,301⟩,⟨-212067997515,-93777164642,275⟩,⟨0,0,56876⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell26Block0 : fourCells 0 23796 26 0 = fast17Blocks26 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell26Block1 : fourCells 0 23796 26 1 = fast17Blocks26 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell26Block2 : fourCells 0 23796 26 2 = fast17Blocks26 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell26Block3 : fourCells 0 23796 26 3 = fast17Blocks26 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell26Block4 : fourCells 0 23796 26 4 = fast17Blocks26 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell26Block5 : fourCells 0 23796 26 5 = fast17Blocks26 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell26Block6 : fourCells 0 23796 26 6 = fast17Blocks26 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell26Block7 : fourCells 0 23796 26 7 = fast17Blocks26 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell26Block8 : fourCells 0 23796 26 8 = fast17Blocks26 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell26Block9 : fourCells 0 23796 26 9 = fast17Blocks26 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell26Block10 : fourCells 0 23796 26 10 = fast17Blocks26 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell26Block11 : fourCells 0 23796 26 11 = fast17Blocks26 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell26 : weightedShellBall 0 23796 26 = fast17Shells 26 := by
  apply shell_from_blocks 0 23796 26 fast17Blocks26 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast17Shell26Block0
  · exact fast17Shell26Block1
  · exact fast17Shell26Block2
  · exact fast17Shell26Block3
  · exact fast17Shell26Block4
  · exact fast17Shell26Block5
  · exact fast17Shell26Block6
  · exact fast17Shell26Block7
  · exact fast17Shell26Block8
  · exact fast17Shell26Block9
  · exact fast17Shell26Block10
  · exact fast17Shell26Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell27 : weightedShellBall 0 23796 27 = fast17Shells 27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell28 : weightedShellBall 0 23796 28 = fast17Shells 28 := by decide +kernel

private def fast17Blocks29 : Fin 12 → Ball := ![⟨4770263586814313310655133,1254246413415014291191816,460⟩,⟨-139324,-58370,412⟩,⟨0,0,100982⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell29Block0 : fourCells 0 23796 29 0 = fast17Blocks29 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell29Block1 : fourCells 0 23796 29 1 = fast17Blocks29 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell29Block2 : fourCells 0 23796 29 2 = fast17Blocks29 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell29Block3 : fourCells 0 23796 29 3 = fast17Blocks29 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell29Block4 : fourCells 0 23796 29 4 = fast17Blocks29 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell29Block5 : fourCells 0 23796 29 5 = fast17Blocks29 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell29Block6 : fourCells 0 23796 29 6 = fast17Blocks29 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell29Block7 : fourCells 0 23796 29 7 = fast17Blocks29 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell29Block8 : fourCells 0 23796 29 8 = fast17Blocks29 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell29Block9 : fourCells 0 23796 29 9 = fast17Blocks29 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell29Block10 : fourCells 0 23796 29 10 = fast17Blocks29 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell29Block11 : fourCells 0 23796 29 11 = fast17Blocks29 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell29 : weightedShellBall 0 23796 29 = fast17Shells 29 := by
  apply shell_from_blocks 0 23796 29 fast17Blocks29 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast17Shell29Block0
  · exact fast17Shell29Block1
  · exact fast17Shell29Block2
  · exact fast17Shell29Block3
  · exact fast17Shell29Block4
  · exact fast17Shell29Block5
  · exact fast17Shell29Block6
  · exact fast17Shell29Block7
  · exact fast17Shell29Block8
  · exact fast17Shell29Block9
  · exact fast17Shell29Block10
  · exact fast17Shell29Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell30 : weightedShellBall 0 23796 30 = fast17Shells 30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell31 : weightedShellBall 0 23796 31 = fast17Shells 31 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast17Blocks32 : Fin 12 → Ball := ![⟨352374355164458915553,83895592075529362275,727⟩,⟨0,0,646⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell32Block0 : fourCells 0 23796 32 0 = fast17Blocks32 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell32Block1 : fourCells 0 23796 32 1 = fast17Blocks32 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell32Block2 : fourCells 0 23796 32 2 = fast17Blocks32 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell32Block3 : fourCells 0 23796 32 3 = fast17Blocks32 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell32Block4 : fourCells 0 23796 32 4 = fast17Blocks32 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell32Block5 : fourCells 0 23796 32 5 = fast17Blocks32 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell32Block6 : fourCells 0 23796 32 6 = fast17Blocks32 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell32Block7 : fourCells 0 23796 32 7 = fast17Blocks32 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell32Block8 : fourCells 0 23796 32 8 = fast17Blocks32 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell32Block9 : fourCells 0 23796 32 9 = fast17Blocks32 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell32Block10 : fourCells 0 23796 32 10 = fast17Blocks32 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell32Block11 : fourCells 0 23796 32 11 = fast17Blocks32 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell32 : weightedShellBall 0 23796 32 = fast17Shells 32 := by
  apply shell_from_blocks 0 23796 32 fast17Blocks32 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast17Shell32Block0
  · exact fast17Shell32Block1
  · exact fast17Shell32Block2
  · exact fast17Shell32Block3
  · exact fast17Shell32Block4
  · exact fast17Shell32Block5
  · exact fast17Shell32Block6
  · exact fast17Shell32Block7
  · exact fast17Shell32Block8
  · exact fast17Shell32Block9
  · exact fast17Shell32Block10
  · exact fast17Shell32Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell33 : weightedShellBall 0 23796 33 = fast17Shells 33 := by decide +kernel

private def fast17Blocks34 : Fin 12 → Ball := ![⟨622576468539142259,139446682781147789,1006⟩,⟨0,0,887⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell34Block0 : fourCells 0 23796 34 0 = fast17Blocks34 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell34Block1 : fourCells 0 23796 34 1 = fast17Blocks34 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell34Block2 : fourCells 0 23796 34 2 = fast17Blocks34 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell34Block3 : fourCells 0 23796 34 3 = fast17Blocks34 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell34Block4 : fourCells 0 23796 34 4 = fast17Blocks34 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell34Block5 : fourCells 0 23796 34 5 = fast17Blocks34 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell34Block6 : fourCells 0 23796 34 6 = fast17Blocks34 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell34Block7 : fourCells 0 23796 34 7 = fast17Blocks34 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell34Block8 : fourCells 0 23796 34 8 = fast17Blocks34 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell34Block9 : fourCells 0 23796 34 9 = fast17Blocks34 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell34Block10 : fourCells 0 23796 34 10 = fast17Blocks34 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell34Block11 : fourCells 0 23796 34 11 = fast17Blocks34 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell34 : weightedShellBall 0 23796 34 = fast17Shells 34 := by
  apply shell_from_blocks 0 23796 34 fast17Blocks34 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast17Shell34Block0
  · exact fast17Shell34Block1
  · exact fast17Shell34Block2
  · exact fast17Shell34Block3
  · exact fast17Shell34Block4
  · exact fast17Shell34Block5
  · exact fast17Shell34Block6
  · exact fast17Shell34Block7
  · exact fast17Shell34Block8
  · exact fast17Shell34Block9
  · exact fast17Shell34Block10
  · exact fast17Shell34Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell35 : weightedShellBall 0 23796 35 = fast17Shells 35 := by decide +kernel

private def fast17Blocks36 : Fin 12 → Ball := ![⟨1102834712583405,233205733658242,1416⟩,⟨0,0,929⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell36Block0 : fourCells 0 23796 36 0 = fast17Blocks36 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell36Block1 : fourCells 0 23796 36 1 = fast17Blocks36 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell36Block2 : fourCells 0 23796 36 2 = fast17Blocks36 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell36Block3 : fourCells 0 23796 36 3 = fast17Blocks36 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell36Block4 : fourCells 0 23796 36 4 = fast17Blocks36 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell36Block5 : fourCells 0 23796 36 5 = fast17Blocks36 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell36Block6 : fourCells 0 23796 36 6 = fast17Blocks36 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell36Block7 : fourCells 0 23796 36 7 = fast17Blocks36 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell36Block8 : fourCells 0 23796 36 8 = fast17Blocks36 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell36Block9 : fourCells 0 23796 36 9 = fast17Blocks36 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell36Block10 : fourCells 0 23796 36 10 = fast17Blocks36 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell36Block11 : fourCells 0 23796 36 11 = fast17Blocks36 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell36 : weightedShellBall 0 23796 36 = fast17Shells 36 := by
  apply shell_from_blocks 0 23796 36 fast17Blocks36 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast17Shell36Block0
  · exact fast17Shell36Block1
  · exact fast17Shell36Block2
  · exact fast17Shell36Block3
  · exact fast17Shell36Block4
  · exact fast17Shell36Block5
  · exact fast17Shell36Block6
  · exact fast17Shell36Block7
  · exact fast17Shell36Block8
  · exact fast17Shell36Block9
  · exact fast17Shell36Block10
  · exact fast17Shell36Block11

private def fast17Blocks37 : Fin 12 → Ball := ![⟨46458538603898,9557010208414,1682⟩,⟨0,0,757⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell37Block0 : fourCells 0 23796 37 0 = fast17Blocks37 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell37Block1 : fourCells 0 23796 37 1 = fast17Blocks37 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell37Block2 : fourCells 0 23796 37 2 = fast17Blocks37 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell37Block3 : fourCells 0 23796 37 3 = fast17Blocks37 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell37Block4 : fourCells 0 23796 37 4 = fast17Blocks37 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell37Block5 : fourCells 0 23796 37 5 = fast17Blocks37 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell37Block6 : fourCells 0 23796 37 6 = fast17Blocks37 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell37Block7 : fourCells 0 23796 37 7 = fast17Blocks37 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell37Block8 : fourCells 0 23796 37 8 = fast17Blocks37 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell37Block9 : fourCells 0 23796 37 9 = fast17Blocks37 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell37Block10 : fourCells 0 23796 37 10 = fast17Blocks37 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell37Block11 : fourCells 0 23796 37 11 = fast17Blocks37 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell37 : weightedShellBall 0 23796 37 = fast17Shells 37 := by
  apply shell_from_blocks 0 23796 37 fast17Blocks37 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast17Shell37Block0
  · exact fast17Shell37Block1
  · exact fast17Shell37Block2
  · exact fast17Shell37Block3
  · exact fast17Shell37Block4
  · exact fast17Shell37Block5
  · exact fast17Shell37Block6
  · exact fast17Shell37Block7
  · exact fast17Shell37Block8
  · exact fast17Shell37Block9
  · exact fast17Shell37Block10
  · exact fast17Shell37Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell38 : weightedShellBall 0 23796 38 = fast17Shells 38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell39 : weightedShellBall 0 23796 39 = fast17Shells 39 := by decide +kernel

private def fast17Blocks40 : Fin 12 → Ball := ![⟨3484939960,662829610,2845⟩,⟨0,0,660⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell40Block0 : fourCells 0 23796 40 0 = fast17Blocks40 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell40Block1 : fourCells 0 23796 40 1 = fast17Blocks40 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell40Block2 : fourCells 0 23796 40 2 = fast17Blocks40 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell40Block3 : fourCells 0 23796 40 3 = fast17Blocks40 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell40Block4 : fourCells 0 23796 40 4 = fast17Blocks40 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell40Block5 : fourCells 0 23796 40 5 = fast17Blocks40 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell40Block6 : fourCells 0 23796 40 6 = fast17Blocks40 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell40Block7 : fourCells 0 23796 40 7 = fast17Blocks40 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell40Block8 : fourCells 0 23796 40 8 = fast17Blocks40 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell40Block9 : fourCells 0 23796 40 9 = fast17Blocks40 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell40Block10 : fourCells 0 23796 40 10 = fast17Blocks40 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell40Block11 : fourCells 0 23796 40 11 = fast17Blocks40 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell40 : weightedShellBall 0 23796 40 = fast17Shells 40 := by
  apply shell_from_blocks 0 23796 40 fast17Blocks40 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast17Shell40Block0
  · exact fast17Shell40Block1
  · exact fast17Shell40Block2
  · exact fast17Shell40Block3
  · exact fast17Shell40Block4
  · exact fast17Shell40Block5
  · exact fast17Shell40Block6
  · exact fast17Shell40Block7
  · exact fast17Shell40Block8
  · exact fast17Shell40Block9
  · exact fast17Shell40Block10
  · exact fast17Shell40Block11

private def fast17Blocks41 : Fin 12 → Ball := ![⟨147128120,27297475,3399⟩,⟨0,0,1143⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell41Block0 : fourCells 0 23796 41 0 = fast17Blocks41 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell41Block1 : fourCells 0 23796 41 1 = fast17Blocks41 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell41Block2 : fourCells 0 23796 41 2 = fast17Blocks41 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell41Block3 : fourCells 0 23796 41 3 = fast17Blocks41 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell41Block4 : fourCells 0 23796 41 4 = fast17Blocks41 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell41Block5 : fourCells 0 23796 41 5 = fast17Blocks41 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell41Block6 : fourCells 0 23796 41 6 = fast17Blocks41 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell41Block7 : fourCells 0 23796 41 7 = fast17Blocks41 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell41Block8 : fourCells 0 23796 41 8 = fast17Blocks41 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell41Block9 : fourCells 0 23796 41 9 = fast17Blocks41 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell41Block10 : fourCells 0 23796 41 10 = fast17Blocks41 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell41Block11 : fourCells 0 23796 41 11 = fast17Blocks41 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell41 : weightedShellBall 0 23796 41 = fast17Shells 41 := by
  apply shell_from_blocks 0 23796 41 fast17Blocks41 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast17Shell41Block0
  · exact fast17Shell41Block1
  · exact fast17Shell41Block2
  · exact fast17Shell41Block3
  · exact fast17Shell41Block4
  · exact fast17Shell41Block5
  · exact fast17Shell41Block6
  · exact fast17Shell41Block7
  · exact fast17Shell41Block8
  · exact fast17Shell41Block9
  · exact fast17Shell41Block10
  · exact fast17Shell41Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell42 : weightedShellBall 0 23796 42 = fast17Shells 42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell43 : weightedShellBall 0 23796 43 = fast17Shells 43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell44 : weightedShellBall 0 23796 44 = fast17Shells 44 := by decide +kernel

private def fast17Blocks45 : Fin 12 → Ball := ![⟨396,72,7021⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell45Block0 : fourCells 0 23796 45 0 = fast17Blocks45 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell45Block1 : fourCells 0 23796 45 1 = fast17Blocks45 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell45Block2 : fourCells 0 23796 45 2 = fast17Blocks45 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell45Block3 : fourCells 0 23796 45 3 = fast17Blocks45 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell45Block4 : fourCells 0 23796 45 4 = fast17Blocks45 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell45Block5 : fourCells 0 23796 45 5 = fast17Blocks45 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell45Block6 : fourCells 0 23796 45 6 = fast17Blocks45 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell45Block7 : fourCells 0 23796 45 7 = fast17Blocks45 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell45Block8 : fourCells 0 23796 45 8 = fast17Blocks45 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell45Block9 : fourCells 0 23796 45 9 = fast17Blocks45 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell45Block10 : fourCells 0 23796 45 10 = fast17Blocks45 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell45Block11 : fourCells 0 23796 45 11 = fast17Blocks45 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell45 : weightedShellBall 0 23796 45 = fast17Shells 45 := by
  apply shell_from_blocks 0 23796 45 fast17Blocks45 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast17Shell45Block0
  · exact fast17Shell45Block1
  · exact fast17Shell45Block2
  · exact fast17Shell45Block3
  · exact fast17Shell45Block4
  · exact fast17Shell45Block5
  · exact fast17Shell45Block6
  · exact fast17Shell45Block7
  · exact fast17Shell45Block8
  · exact fast17Shell45Block9
  · exact fast17Shell45Block10
  · exact fast17Shell45Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell46 : weightedShellBall 0 23796 46 = fast17Shells 46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell47 : weightedShellBall 0 23796 47 = fast17Shells 47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell48 : weightedShellBall 0 23796 48 = fast17Shells 48 := by decide +kernel

private def fast17Blocks49 : Fin 12 → Ball := ![⟨0,0,11723⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell49Block0 : fourCells 0 23796 49 0 = fast17Blocks49 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell49Block1 : fourCells 0 23796 49 1 = fast17Blocks49 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell49Block2 : fourCells 0 23796 49 2 = fast17Blocks49 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell49Block3 : fourCells 0 23796 49 3 = fast17Blocks49 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell49Block4 : fourCells 0 23796 49 4 = fast17Blocks49 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell49Block5 : fourCells 0 23796 49 5 = fast17Blocks49 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell49Block6 : fourCells 0 23796 49 6 = fast17Blocks49 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell49Block7 : fourCells 0 23796 49 7 = fast17Blocks49 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell49Block8 : fourCells 0 23796 49 8 = fast17Blocks49 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell49Block9 : fourCells 0 23796 49 9 = fast17Blocks49 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell49Block10 : fourCells 0 23796 49 10 = fast17Blocks49 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell49Block11 : fourCells 0 23796 49 11 = fast17Blocks49 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell49 : weightedShellBall 0 23796 49 = fast17Shells 49 := by
  apply shell_from_blocks 0 23796 49 fast17Blocks49 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast17Shell49Block0
  · exact fast17Shell49Block1
  · exact fast17Shell49Block2
  · exact fast17Shell49Block3
  · exact fast17Shell49Block4
  · exact fast17Shell49Block5
  · exact fast17Shell49Block6
  · exact fast17Shell49Block7
  · exact fast17Shell49Block8
  · exact fast17Shell49Block9
  · exact fast17Shell49Block10
  · exact fast17Shell49Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast17Blocks50 : Fin 12 → Ball := ![⟨0,0,13198⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell50Block0 : fourCells 0 23796 50 0 = fast17Blocks50 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell50Block1 : fourCells 0 23796 50 1 = fast17Blocks50 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell50Block2 : fourCells 0 23796 50 2 = fast17Blocks50 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell50Block3 : fourCells 0 23796 50 3 = fast17Blocks50 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell50Block4 : fourCells 0 23796 50 4 = fast17Blocks50 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell50Block5 : fourCells 0 23796 50 5 = fast17Blocks50 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell50Block6 : fourCells 0 23796 50 6 = fast17Blocks50 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell50Block7 : fourCells 0 23796 50 7 = fast17Blocks50 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell50Block8 : fourCells 0 23796 50 8 = fast17Blocks50 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell50Block9 : fourCells 0 23796 50 9 = fast17Blocks50 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell50Block10 : fourCells 0 23796 50 10 = fast17Blocks50 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell50Block11 : fourCells 0 23796 50 11 = fast17Blocks50 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell50 : weightedShellBall 0 23796 50 = fast17Shells 50 := by
  apply shell_from_blocks 0 23796 50 fast17Blocks50 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast17Shell50Block0
  · exact fast17Shell50Block1
  · exact fast17Shell50Block2
  · exact fast17Shell50Block3
  · exact fast17Shell50Block4
  · exact fast17Shell50Block5
  · exact fast17Shell50Block6
  · exact fast17Shell50Block7
  · exact fast17Shell50Block8
  · exact fast17Shell50Block9
  · exact fast17Shell50Block10
  · exact fast17Shell50Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell51 : weightedShellBall 0 23796 51 = fast17Shells 51 := by decide +kernel

private def fast17Blocks52 : Fin 12 → Ball := ![⟨0,0,13356⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell52Block0 : fourCells 0 23796 52 0 = fast17Blocks52 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell52Block1 : fourCells 0 23796 52 1 = fast17Blocks52 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell52Block2 : fourCells 0 23796 52 2 = fast17Blocks52 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell52Block3 : fourCells 0 23796 52 3 = fast17Blocks52 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell52Block4 : fourCells 0 23796 52 4 = fast17Blocks52 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell52Block5 : fourCells 0 23796 52 5 = fast17Blocks52 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell52Block6 : fourCells 0 23796 52 6 = fast17Blocks52 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell52Block7 : fourCells 0 23796 52 7 = fast17Blocks52 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell52Block8 : fourCells 0 23796 52 8 = fast17Blocks52 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell52Block9 : fourCells 0 23796 52 9 = fast17Blocks52 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell52Block10 : fourCells 0 23796 52 10 = fast17Blocks52 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell52Block11 : fourCells 0 23796 52 11 = fast17Blocks52 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell52 : weightedShellBall 0 23796 52 = fast17Shells 52 := by
  apply shell_from_blocks 0 23796 52 fast17Blocks52 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast17Shell52Block0
  · exact fast17Shell52Block1
  · exact fast17Shell52Block2
  · exact fast17Shell52Block3
  · exact fast17Shell52Block4
  · exact fast17Shell52Block5
  · exact fast17Shell52Block6
  · exact fast17Shell52Block7
  · exact fast17Shell52Block8
  · exact fast17Shell52Block9
  · exact fast17Shell52Block10
  · exact fast17Shell52Block11

private def fast17Blocks53 : Fin 12 → Ball := ![⟨0,0,16064⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell53Block0 : fourCells 0 23796 53 0 = fast17Blocks53 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell53Block1 : fourCells 0 23796 53 1 = fast17Blocks53 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell53Block2 : fourCells 0 23796 53 2 = fast17Blocks53 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell53Block3 : fourCells 0 23796 53 3 = fast17Blocks53 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell53Block4 : fourCells 0 23796 53 4 = fast17Blocks53 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell53Block5 : fourCells 0 23796 53 5 = fast17Blocks53 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell53Block6 : fourCells 0 23796 53 6 = fast17Blocks53 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell53Block7 : fourCells 0 23796 53 7 = fast17Blocks53 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell53Block8 : fourCells 0 23796 53 8 = fast17Blocks53 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell53Block9 : fourCells 0 23796 53 9 = fast17Blocks53 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell53Block10 : fourCells 0 23796 53 10 = fast17Blocks53 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell53Block11 : fourCells 0 23796 53 11 = fast17Blocks53 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell53 : weightedShellBall 0 23796 53 = fast17Shells 53 := by
  apply shell_from_blocks 0 23796 53 fast17Blocks53 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast17Shell53Block0
  · exact fast17Shell53Block1
  · exact fast17Shell53Block2
  · exact fast17Shell53Block3
  · exact fast17Shell53Block4
  · exact fast17Shell53Block5
  · exact fast17Shell53Block6
  · exact fast17Shell53Block7
  · exact fast17Shell53Block8
  · exact fast17Shell53Block9
  · exact fast17Shell53Block10
  · exact fast17Shell53Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell54 : weightedShellBall 0 23796 54 = fast17Shells 54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell55 : weightedShellBall 0 23796 55 = fast17Shells 55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell56 : weightedShellBall 0 23796 56 = fast17Shells 56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell57 : weightedShellBall 0 23796 57 = fast17Shells 57 := by decide +kernel

private def fast17Blocks58 : Fin 12 → Ball := ![⟨0,0,20088⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell58Block0 : fourCells 0 23796 58 0 = fast17Blocks58 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell58Block1 : fourCells 0 23796 58 1 = fast17Blocks58 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell58Block2 : fourCells 0 23796 58 2 = fast17Blocks58 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell58Block3 : fourCells 0 23796 58 3 = fast17Blocks58 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell58Block4 : fourCells 0 23796 58 4 = fast17Blocks58 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell58Block5 : fourCells 0 23796 58 5 = fast17Blocks58 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell58Block6 : fourCells 0 23796 58 6 = fast17Blocks58 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell58Block7 : fourCells 0 23796 58 7 = fast17Blocks58 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell58Block8 : fourCells 0 23796 58 8 = fast17Blocks58 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell58Block9 : fourCells 0 23796 58 9 = fast17Blocks58 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell58Block10 : fourCells 0 23796 58 10 = fast17Blocks58 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell58Block11 : fourCells 0 23796 58 11 = fast17Blocks58 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell58 : weightedShellBall 0 23796 58 = fast17Shells 58 := by
  apply shell_from_blocks 0 23796 58 fast17Blocks58 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast17Shell58Block0
  · exact fast17Shell58Block1
  · exact fast17Shell58Block2
  · exact fast17Shell58Block3
  · exact fast17Shell58Block4
  · exact fast17Shell58Block5
  · exact fast17Shell58Block6
  · exact fast17Shell58Block7
  · exact fast17Shell58Block8
  · exact fast17Shell58Block9
  · exact fast17Shell58Block10
  · exact fast17Shell58Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell59 : weightedShellBall 0 23796 59 = fast17Shells 59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shell60 : weightedShellBall 0 23796 60 = fast17Shells 60 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast17Shells_correct : ∀ n : Fin 61, weightedShellBall 0 23796 n.val = fast17Shells n := by
  intro n
  fin_cases n
  · exact fast17Shell0
  · exact fast17Shell1
  · exact fast17Shell2
  · exact fast17Shell3
  · exact fast17Shell4
  · exact fast17Shell5
  · exact fast17Shell6
  · exact fast17Shell7
  · exact fast17Shell8
  · exact fast17Shell9
  · exact fast17Shell10
  · exact fast17Shell11
  · exact fast17Shell12
  · exact fast17Shell13
  · exact fast17Shell14
  · exact fast17Shell15
  · exact fast17Shell16
  · exact fast17Shell17
  · exact fast17Shell18
  · exact fast17Shell19
  · exact fast17Shell20
  · exact fast17Shell21
  · exact fast17Shell22
  · exact fast17Shell23
  · exact fast17Shell24
  · exact fast17Shell25
  · exact fast17Shell26
  · exact fast17Shell27
  · exact fast17Shell28
  · exact fast17Shell29
  · exact fast17Shell30
  · exact fast17Shell31
  · exact fast17Shell32
  · exact fast17Shell33
  · exact fast17Shell34
  · exact fast17Shell35
  · exact fast17Shell36
  · exact fast17Shell37
  · exact fast17Shell38
  · exact fast17Shell39
  · exact fast17Shell40
  · exact fast17Shell41
  · exact fast17Shell42
  · exact fast17Shell43
  · exact fast17Shell44
  · exact fast17Shell45
  · exact fast17Shell46
  · exact fast17Shell47
  · exact fast17Shell48
  · exact fast17Shell49
  · exact fast17Shell50
  · exact fast17Shell51
  · exact fast17Shell52
  · exact fast17Shell53
  · exact fast17Shell54
  · exact fast17Shell55
  · exact fast17Shell56
  · exact fast17Shell57
  · exact fast17Shell58
  · exact fast17Shell59
  · exact fast17Shell60

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private def endpointCert17 : endpointGuard 0 8 true := by
  have h := endpointSum_eq_table 0 23796 fast17Shells fast17Shells_correct
  unfold endpointGuard
  rw [show endpointMilli 0 8 true = 23796 by decide, h]
  decide +kernel

end A263979EndpointRuntime
namespace A263979EndpointRuntime

def fast18Shells : Fin 61 → Ball := ![⟨0,0,0⟩,⟨298425342742773973725118174334133903826566330970696012007819572,11652781129963151445120039085384905160571953105386248038812493160,20429380⟩,⟨-303586172228727828077748092151576392360930109269484603858144336,-1979206460440313568040358047554787282385507679010156432370074944,14695920⟩,⟨0,0,0⟩,⟨5404596847637119221101496586209370448052926078409981417878336,13009134957521221063693249583685604882101952793531815033945856,10632128⟩,⟨-243666709232801719237685841524311928986890059231890151001136,-444639053557532240705138317862846582710272954187052165892960,22823696⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-106649874595820680221728340539419618109763877837518158336,-113081098628422534269437715538006021570275387885322455040,8095232⟩,⟨5826010347130338053612643616087215064944793589653747968,5428429586353237004473784660602882712021158061459147424,17719884⟩,⟨171460902795587681432326346451005907531183186960989184,142575046588988404997797872256544911239306189315007488,17053120⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-53826810988265836365745847545569898600799976374224,-33913584080130647851367249590268460099807944114344,259543760⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨4174090077164365797541904661148068667668194304,2120705954236511991908871722967727605578660864,6666240⟩,⟨218280429773306573904031277121996060732334760,104201892479521092921386200154157055811149024,11686024⟩,⟨-9133051335444497382212449074020945704058736,-4111894548757386467232292240024890443022144,14313024⟩,⟨0,0,0⟩,⟨-10933129624635240470436589544578404781312,-4420311346718713381394959675204532650112,13766144⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-2645287438117940951869290294008328,-852678349843048554086959014498324,99981024⟩,⟨245471678687720234391968816802144,76046326128408454588499037676480,209855072⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1553376054381412745233626456,430959680686584023317890048,27356184⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-1434688044691031781810176,-360409955641988681822208,6262784⟩,⟨0,0,0⟩,⟨-3190406393682410652288,-753977572833224050528,10881024⟩,⟨0,0,0⟩,⟨5689754820160881984,1269443094300903744,13322880⟩,⟨399950337587249944,86806226856236024,22502096⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨12441242437120,2496619188224,13074432⟩,⟨-1781243173696,-348682403384,57503264⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-1759968,-385560,33852168⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,124342988⟩,⟨0,0,100283040⟩,⟨0,0,0⟩,⟨0,0,216431488⟩,⟨0,0,170572968⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,28236864⟩,⟨0,0,0⟩,⟨0,0,0⟩]

end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell0 : weightedShellBall 0 25105 0 = fast18Shells 0 := by decide +kernel

private def fast18Blocks1 : Fin 12 → Ball := ![⟨-955021550496347053811954623376169087542917389604802188403283583,4224936429532115107001550145700783852160606085780375848703313580,1959⟩,⟨321996775792534553204505957240083115496729129764788523286717018,-1290859127597306845511945400302859546863782099041591247469021850,887⟩,⟨775622951512470605166574079168486034229752020823472105475006922,25714058128530354048357485538746547247751993383370064153268668,523⟩,⟨-66950756137295162115293477811854933534541753175090876812805157,-39629876533983457763193368892237328051760954179910008745166624,189⟩,⟨-1028330802915466309303432451103158217534078219004462847799411,-6996170034163329998118970150557022660097078400563487785986795,408⟩,⟨-12652441812265895365683199919015716837056633808038243782251,29927407784264491607809786123757163956959227786573010258240,473⟩,⟨-101741750815501224341608101047663126096627464680013202103,41587687467213334606718205592661082067092852275079512685,1860⟩,⟨809096011538429759385695707774071040026533077357016,124297960663388115195530056609543944739790089790894,2490⟩,⟨2681802635862887564868724179002519960423062072,3837754074942651086495813224936916708999717340,27608⟩,⟨-161691672966329440786999296137594,-109826178065825967512860117240859380,34732⟩,⟨1584885812824126356821964,-1365498884554389091703468,2427944⟩,⟨0,0,2608272⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell1Block0 : fourCells 0 25105 1 0 = fast18Blocks1 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell1Block1 : fourCells 0 25105 1 1 = fast18Blocks1 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell1Block2 : fourCells 0 25105 1 2 = fast18Blocks1 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell1Block3 : fourCells 0 25105 1 3 = fast18Blocks1 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell1Block4 : fourCells 0 25105 1 4 = fast18Blocks1 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell1Block5 : fourCells 0 25105 1 5 = fast18Blocks1 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell1Block6 : fourCells 0 25105 1 6 = fast18Blocks1 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell1Block7 : fourCells 0 25105 1 7 = fast18Blocks1 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell1Block8 : fourCells 0 25105 1 8 = fast18Blocks1 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell1Block9 : fourCells 0 25105 1 9 = fast18Blocks1 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell1Block10 : fourCells 0 25105 1 10 = fast18Blocks1 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell1Block11 : fourCells 0 25105 1 11 = fast18Blocks1 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell1 : weightedShellBall 0 25105 1 = fast18Shells 1 := by
  apply shell_from_blocks 0 25105 1 fast18Blocks1 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast18Shell1Block0
  · exact fast18Shell1Block1
  · exact fast18Shell1Block2
  · exact fast18Shell1Block3
  · exact fast18Shell1Block4
  · exact fast18Shell1Block5
  · exact fast18Shell1Block6
  · exact fast18Shell1Block7
  · exact fast18Shell1Block8
  · exact fast18Shell1Block9
  · exact fast18Shell1Block10
  · exact fast18Shell1Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast18Blocks2 : Fin 12 → Ball := ![⟨12270047517284904830867806072500189421271303859814521574807405,136637573253103136747290492027537270592214391581405062182454027,123⟩,⟨5504409792256588010021493845561196036686241265667309204912552,-12603791582668997183889628437944522605240068000509143191592045,77⟩,⟨1205212396219608236941132110621284819923603323413796124667944,-331788616210710424876409091818391260453977366670456780480896,156⟩,⟨-5524443696618719050841220159878629228495123025875476384669,-1572326296754466417325591275458661616255967399913974518747,167⟩,⟨-9497764690451909537013504305665859068560174270780517056,-16950551720545038138451903215355476365842084574110635719,499⟩,⟨-4302036709855258217084390663531005862236641026945,144643321903093089341189830063263367479805128028561,609⟩,⟨-615300942796593122837707146683171482604423050,553550294430641920079616108492894379725623388,5090⟩,⟨19265245767861360314889225257884948,-2404587470261386627598979272329891,6728⟩,⟨273864437791801081212892,248520300618597316581006,417256⟩,⟨0,0,487790⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell2Block0 : fourCells 0 25105 2 0 = fast18Blocks2 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell2Block1 : fourCells 0 25105 2 1 = fast18Blocks2 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell2Block2 : fourCells 0 25105 2 2 = fast18Blocks2 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell2Block3 : fourCells 0 25105 2 3 = fast18Blocks2 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell2Block4 : fourCells 0 25105 2 4 = fast18Blocks2 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell2Block5 : fourCells 0 25105 2 5 = fast18Blocks2 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell2Block6 : fourCells 0 25105 2 6 = fast18Blocks2 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell2Block7 : fourCells 0 25105 2 7 = fast18Blocks2 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell2Block8 : fourCells 0 25105 2 8 = fast18Blocks2 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell2Block9 : fourCells 0 25105 2 9 = fast18Blocks2 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell2Block10 : fourCells 0 25105 2 10 = fast18Blocks2 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell2Block11 : fourCells 0 25105 2 11 = fast18Blocks2 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell2 : weightedShellBall 0 25105 2 = fast18Shells 2 := by
  apply shell_from_blocks 0 25105 2 fast18Blocks2 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast18Shell2Block0
  · exact fast18Shell2Block1
  · exact fast18Shell2Block2
  · exact fast18Shell2Block3
  · exact fast18Shell2Block4
  · exact fast18Shell2Block5
  · exact fast18Shell2Block6
  · exact fast18Shell2Block7
  · exact fast18Shell2Block8
  · exact fast18Shell2Block9
  · exact fast18Shell2Block10
  · exact fast18Shell2Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell3 : weightedShellBall 0 25105 3 = fast18Shells 3 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast18Blocks4 : Fin 12 → Ball := ![⟨84287724249645638208321734481430004232356120974154521458633,204273036579914470225371968163807231509379236698376159399614,74⟩,⟨156333081150313078716912949823930515772129120863512753795,-1003269765382694502985411942413362926565633897400075596625,75⟩,⟨2768439004556623389694975051198216467327229616777425659,-2033105637347488821236844928295345753479631260298613882,176⟩,⟨-25470409648860176126244654288888501511127334517067,2374746863028019161372628746214010148383688140680,194⟩,⟨-110431857282959244612058816161768243967857426,-95976386317120766511710114254508480851387472,1116⟩,⟨838705546671612976589022458992278,3328015885956257233124502463941091,1400⟩,⟨-37676920659130008601523,53425900464813524021998,72516⟩,⟨0,0,90576⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell4Block0 : fourCells 0 25105 4 0 = fast18Blocks4 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell4Block1 : fourCells 0 25105 4 1 = fast18Blocks4 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell4Block2 : fourCells 0 25105 4 2 = fast18Blocks4 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell4Block3 : fourCells 0 25105 4 3 = fast18Blocks4 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell4Block4 : fourCells 0 25105 4 4 = fast18Blocks4 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell4Block5 : fourCells 0 25105 4 5 = fast18Blocks4 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell4Block6 : fourCells 0 25105 4 6 = fast18Blocks4 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell4Block7 : fourCells 0 25105 4 7 = fast18Blocks4 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell4Block8 : fourCells 0 25105 4 8 = fast18Blocks4 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell4Block9 : fourCells 0 25105 4 9 = fast18Blocks4 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell4Block10 : fourCells 0 25105 4 10 = fast18Blocks4 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell4Block11 : fourCells 0 25105 4 11 = fast18Blocks4 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell4 : weightedShellBall 0 25105 4 = fast18Shells 4 := by
  apply shell_from_blocks 0 25105 4 fast18Blocks4 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast18Shell4Block0
  · exact fast18Shell4Block1
  · exact fast18Shell4Block2
  · exact fast18Shell4Block3
  · exact fast18Shell4Block4
  · exact fast18Shell4Block5
  · exact fast18Shell4Block6
  · exact fast18Shell4Block7
  · exact fast18Shell4Block8
  · exact fast18Shell4Block9
  · exact fast18Shell4Block10
  · exact fast18Shell4Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast18Blocks5 : Fin 12 → Ball := ![⟨4350908295268539674266188054983751555289281048138144419557,7948294077062562227168170607359886371730528117005809986515,76⟩,⟨278837572195237745434512193736968000372132845263332683,-8307121016358812150905820584566426163658350100965104423,76⟩,⟨4103461001311065317641250823638835786117623730957404,-3856804895232729052162022666151429138913269286054229,195⟩,⟨-1705522063561587510488114730595669526747563232,338973408686948158541494453250252534941419128,217⟩,⟨-340417165126545116985338018670873709640,-248001039646095017148889558897393276699,1930⟩,⟨5515784959733360861855829,17276955639776954773388859,2427⟩,⟨-343769453295,540908317509,309977⟩,⟨0,0,92668⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell5Block0 : fourCells 0 25105 5 0 = fast18Blocks5 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell5Block1 : fourCells 0 25105 5 1 = fast18Blocks5 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell5Block2 : fourCells 0 25105 5 2 = fast18Blocks5 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell5Block3 : fourCells 0 25105 5 3 = fast18Blocks5 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell5Block4 : fourCells 0 25105 5 4 = fast18Blocks5 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell5Block5 : fourCells 0 25105 5 5 = fast18Blocks5 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell5Block6 : fourCells 0 25105 5 6 = fast18Blocks5 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell5Block7 : fourCells 0 25105 5 7 = fast18Blocks5 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell5Block8 : fourCells 0 25105 5 8 = fast18Blocks5 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell5Block9 : fourCells 0 25105 5 9 = fast18Blocks5 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell5Block10 : fourCells 0 25105 5 10 = fast18Blocks5 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell5Block11 : fourCells 0 25105 5 11 = fast18Blocks5 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell5 : weightedShellBall 0 25105 5 = fast18Shells 5 := by
  apply shell_from_blocks 0 25105 5 fast18Blocks5 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast18Shell5Block0
  · exact fast18Shell5Block1
  · exact fast18Shell5Block2
  · exact fast18Shell5Block3
  · exact fast18Shell5Block4
  · exact fast18Shell5Block5
  · exact fast18Shell5Block6
  · exact fast18Shell5Block7
  · exact fast18Shell5Block8
  · exact fast18Shell5Block9
  · exact fast18Shell5Block10
  · exact fast18Shell5Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell6 : weightedShellBall 0 25105 6 = fast18Shells 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell7 : weightedShellBall 0 25105 7 = fast18Shells 7 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast18Blocks8 : Fin 12 → Ball := ![⟨416602040351605208413088332442572100375907557466401462,441727458881631514610990798970193375136033094550975936,80⟩,⟨-967726130183494202686487508969128423283580073291,-4417342904418522940254348001624287271525928274664,81⟩,⟨14449507197806430437578127051503169201891686,-21451571598278622767246521828464353639894685,305⟩,⟨-565746160523186424705173350564221,219154465396247133099657564903060,352⟩,⟨-10188633017121934850330,-5454394508638620668807,13847⟩,⟨0,0,16957⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell8Block0 : fourCells 0 25105 8 0 = fast18Blocks8 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell8Block1 : fourCells 0 25105 8 1 = fast18Blocks8 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell8Block2 : fourCells 0 25105 8 2 = fast18Blocks8 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell8Block3 : fourCells 0 25105 8 3 = fast18Blocks8 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell8Block4 : fourCells 0 25105 8 4 = fast18Blocks8 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell8Block5 : fourCells 0 25105 8 5 = fast18Blocks8 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell8Block6 : fourCells 0 25105 8 6 = fast18Blocks8 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell8Block7 : fourCells 0 25105 8 7 = fast18Blocks8 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell8Block8 : fourCells 0 25105 8 8 = fast18Blocks8 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell8Block9 : fourCells 0 25105 8 9 = fast18Blocks8 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell8Block10 : fourCells 0 25105 8 10 = fast18Blocks8 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell8Block11 : fourCells 0 25105 8 11 = fast18Blocks8 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell8 : weightedShellBall 0 25105 8 = fast18Shells 8 := by
  apply shell_from_blocks 0 25105 8 fast18Blocks8 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast18Shell8Block0
  · exact fast18Shell8Block1
  · exact fast18Shell8Block2
  · exact fast18Shell8Block3
  · exact fast18Shell8Block4
  · exact fast18Shell8Block5
  · exact fast18Shell8Block6
  · exact fast18Shell8Block7
  · exact fast18Shell8Block8
  · exact fast18Shell8Block9
  · exact fast18Shell8Block10
  · exact fast18Shell8Block11

private def fast18Blocks9 : Fin 12 → Ball := ![⟨17981523400016377268333622002881385422438824348279307,16754448131218094882883238881135483241400963559671773,82⟩,⟨-9982970124672241190698377037809723318457908761,-35827621353347035165510254273677987264955844564,84⟩,⟨22692013823175764807519729321431112145629,-37368065249989811874299081158140770734683,375⟩,⟨-40352993302294609271271654941,17245322974447523995438236061,434⟩,⟨-32165957120818802,-16134003698923811,28287⟩,⟨0,0,25429⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell9Block0 : fourCells 0 25105 9 0 = fast18Blocks9 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell9Block1 : fourCells 0 25105 9 1 = fast18Blocks9 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell9Block2 : fourCells 0 25105 9 2 = fast18Blocks9 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell9Block3 : fourCells 0 25105 9 3 = fast18Blocks9 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell9Block4 : fourCells 0 25105 9 4 = fast18Blocks9 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell9Block5 : fourCells 0 25105 9 5 = fast18Blocks9 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell9Block6 : fourCells 0 25105 9 6 = fast18Blocks9 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell9Block7 : fourCells 0 25105 9 7 = fast18Blocks9 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell9Block8 : fourCells 0 25105 9 8 = fast18Blocks9 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell9Block9 : fourCells 0 25105 9 9 = fast18Blocks9 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell9Block10 : fourCells 0 25105 9 10 = fast18Blocks9 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell9Block11 : fourCells 0 25105 9 11 = fast18Blocks9 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell9 : weightedShellBall 0 25105 9 = fast18Shells 9 := by
  apply shell_from_blocks 0 25105 9 fast18Blocks9 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast18Shell9Block0
  · exact fast18Shell9Block1
  · exact fast18Shell9Block2
  · exact fast18Shell9Block3
  · exact fast18Shell9Block4
  · exact fast18Shell9Block5
  · exact fast18Shell9Block6
  · exact fast18Shell9Block7
  · exact fast18Shell9Block8
  · exact fast18Shell9Block9
  · exact fast18Shell9Block10
  · exact fast18Shell9Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast18Blocks10 : Fin 12 → Ball := ![⟨765450555281907019860763733945232997589077304032284,636496035596643550745654202776771905526883669248641,84⟩,⟨-96373069587908580718510307121188212413839566,-291895737365820651976951812321032822770310175,87⟩,⟨36145870702462704639704484221665809821,-65091184833154592637184155680276937402,472⟩,⟨-2911860636549344989550242,1341538810551427762076935,550⟩,⟨-102338947881,-48610350287,58576⟩,⟨0,0,16361⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell10Block0 : fourCells 0 25105 10 0 = fast18Blocks10 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell10Block1 : fourCells 0 25105 10 1 = fast18Blocks10 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell10Block2 : fourCells 0 25105 10 2 = fast18Blocks10 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell10Block3 : fourCells 0 25105 10 3 = fast18Blocks10 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell10Block4 : fourCells 0 25105 10 4 = fast18Blocks10 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell10Block5 : fourCells 0 25105 10 5 = fast18Blocks10 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell10Block6 : fourCells 0 25105 10 6 = fast18Blocks10 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell10Block7 : fourCells 0 25105 10 7 = fast18Blocks10 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell10Block8 : fourCells 0 25105 10 8 = fast18Blocks10 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell10Block9 : fourCells 0 25105 10 9 = fast18Blocks10 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell10Block10 : fourCells 0 25105 10 10 = fast18Blocks10 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell10Block11 : fourCells 0 25105 10 11 = fast18Blocks10 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell10 : weightedShellBall 0 25105 10 = fast18Shells 10 := by
  apply shell_from_blocks 0 25105 10 fast18Blocks10 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast18Shell10Block0
  · exact fast18Shell10Block1
  · exact fast18Shell10Block2
  · exact fast18Shell10Block3
  · exact fast18Shell10Block4
  · exact fast18Shell10Block5
  · exact fast18Shell10Block6
  · exact fast18Shell10Block7
  · exact fast18Shell10Block8
  · exact fast18Shell10Block9
  · exact fast18Shell10Block10
  · exact fast18Shell10Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell11 : weightedShellBall 0 25105 11 = fast18Shells 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell12 : weightedShellBall 0 25105 12 = fast18Shells 12 := by decide +kernel

private def fast18Blocks13 : Fin 12 → Ball := ![⟨56540767918076764455551539027874855300777504081,35623512851900984723057238630520281005125776827,95⟩,⟨-73259709606265718976718406326712775412,-162688118984880921347083512173823335968,98⟩,⟨156749734093349748189766419085,-348084668554163176906310716779,1090⟩,⟨-1154587475092,616823343267,1280⟩,⟨0,0,270067⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell13Block0 : fourCells 0 25105 13 0 = fast18Blocks13 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell13Block1 : fourCells 0 25105 13 1 = fast18Blocks13 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell13Block2 : fourCells 0 25105 13 2 = fast18Blocks13 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell13Block3 : fourCells 0 25105 13 3 = fast18Blocks13 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell13Block4 : fourCells 0 25105 13 4 = fast18Blocks13 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell13Block5 : fourCells 0 25105 13 5 = fast18Blocks13 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell13Block6 : fourCells 0 25105 13 6 = fast18Blocks13 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell13Block7 : fourCells 0 25105 13 7 = fast18Blocks13 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell13Block8 : fourCells 0 25105 13 8 = fast18Blocks13 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell13Block9 : fourCells 0 25105 13 9 = fast18Blocks13 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell13Block10 : fourCells 0 25105 13 10 = fast18Blocks13 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell13Block11 : fourCells 0 25105 13 11 = fast18Blocks13 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell13 : weightedShellBall 0 25105 13 = fast18Shells 13 := by
  apply shell_from_blocks 0 25105 13 fast18Blocks13 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast18Shell13Block0
  · exact fast18Shell13Block1
  · exact fast18Shell13Block2
  · exact fast18Shell13Block3
  · exact fast18Shell13Block4
  · exact fast18Shell13Block5
  · exact fast18Shell13Block6
  · exact fast18Shell13Block7
  · exact fast18Shell13Block8
  · exact fast18Shell13Block9
  · exact fast18Shell13Block10
  · exact fast18Shell13Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell14 : weightedShellBall 0 25105 14 = fast18Shells 14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell15 : weightedShellBall 0 25105 15 = fast18Shells 15 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast18Blocks16 : Fin 12 → Ball := ![⟨4076259841031516694947637012740156611147763,2071001908528610907255569612617059323058072,114⟩,⟨-50690720786357259645840653179097,-94517165155156486735174063231482,115⟩,⟨736517558094850301055,-1905583921213770003679,2910⟩,⟨0,0,3371⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell16Block0 : fourCells 0 25105 16 0 = fast18Blocks16 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell16Block1 : fourCells 0 25105 16 1 = fast18Blocks16 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell16Block2 : fourCells 0 25105 16 2 = fast18Blocks16 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell16Block3 : fourCells 0 25105 16 3 = fast18Blocks16 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell16Block4 : fourCells 0 25105 16 4 = fast18Blocks16 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell16Block5 : fourCells 0 25105 16 5 = fast18Blocks16 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell16Block6 : fourCells 0 25105 16 6 = fast18Blocks16 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell16Block7 : fourCells 0 25105 16 7 = fast18Blocks16 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell16Block8 : fourCells 0 25105 16 8 = fast18Blocks16 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell16Block9 : fourCells 0 25105 16 9 = fast18Blocks16 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell16Block10 : fourCells 0 25105 16 10 = fast18Blocks16 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell16Block11 : fourCells 0 25105 16 11 = fast18Blocks16 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell16 : weightedShellBall 0 25105 16 = fast18Shells 16 := by
  apply shell_from_blocks 0 25105 16 fast18Blocks16 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast18Shell16Block0
  · exact fast18Shell16Block1
  · exact fast18Shell16Block2
  · exact fast18Shell16Block3
  · exact fast18Shell16Block4
  · exact fast18Shell16Block5
  · exact fast18Shell16Block6
  · exact fast18Shell16Block7
  · exact fast18Shell16Block8
  · exact fast18Shell16Block9
  · exact fast18Shell16Block10
  · exact fast18Shell16Block11

private def fast18Blocks17 : Fin 12 → Ball := ![⟨169472383364813425150264333356238770445532,80902090435205619954433142451528951969094,122⟩,⟨-444967150241300260267752623609,-794833524782096144952880991251,123⟩,⟨1250383839588336722,-3375379435499695895,4097⟩,⟨0,0,4731⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell17Block0 : fourCells 0 25105 17 0 = fast18Blocks17 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell17Block1 : fourCells 0 25105 17 1 = fast18Blocks17 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell17Block2 : fourCells 0 25105 17 2 = fast18Blocks17 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell17Block3 : fourCells 0 25105 17 3 = fast18Blocks17 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell17Block4 : fourCells 0 25105 17 4 = fast18Blocks17 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell17Block5 : fourCells 0 25105 17 5 = fast18Blocks17 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell17Block6 : fourCells 0 25105 17 6 = fast18Blocks17 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell17Block7 : fourCells 0 25105 17 7 = fast18Blocks17 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell17Block8 : fourCells 0 25105 17 8 = fast18Blocks17 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell17Block9 : fourCells 0 25105 17 9 = fast18Blocks17 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell17Block10 : fourCells 0 25105 17 10 = fast18Blocks17 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell17Block11 : fourCells 0 25105 17 11 = fast18Blocks17 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell17 : weightedShellBall 0 25105 17 = fast18Shells 17 := by
  apply shell_from_blocks 0 25105 17 fast18Blocks17 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast18Shell17Block0
  · exact fast18Shell17Block1
  · exact fast18Shell17Block2
  · exact fast18Shell17Block3
  · exact fast18Shell17Block4
  · exact fast18Shell17Block5
  · exact fast18Shell17Block6
  · exact fast18Shell17Block7
  · exact fast18Shell17Block8
  · exact fast18Shell17Block9
  · exact fast18Shell17Block10
  · exact fast18Shell17Block11

private def fast18Blocks18 : Fin 12 → Ball := ![⟨7047107511920949185178351597998021395037,3172758139479998741850364543373375245011,131⟩,⟨-3898735940352904002623827296,-6706714664947871822218445331,133⟩,⟨2134724467944650,-5992519605531916,5816⟩,⟨0,0,4964⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell18Block0 : fourCells 0 25105 18 0 = fast18Blocks18 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell18Block1 : fourCells 0 25105 18 1 = fast18Blocks18 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell18Block2 : fourCells 0 25105 18 2 = fast18Blocks18 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell18Block3 : fourCells 0 25105 18 3 = fast18Blocks18 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell18Block4 : fourCells 0 25105 18 4 = fast18Blocks18 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell18Block5 : fourCells 0 25105 18 5 = fast18Blocks18 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell18Block6 : fourCells 0 25105 18 6 = fast18Blocks18 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell18Block7 : fourCells 0 25105 18 7 = fast18Blocks18 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell18Block8 : fourCells 0 25105 18 8 = fast18Blocks18 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell18Block9 : fourCells 0 25105 18 9 = fast18Blocks18 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell18Block10 : fourCells 0 25105 18 10 = fast18Blocks18 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell18Block11 : fourCells 0 25105 18 11 = fast18Blocks18 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell18 : weightedShellBall 0 25105 18 = fast18Shells 18 := by
  apply shell_from_blocks 0 25105 18 fast18Blocks18 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast18Shell18Block0
  · exact fast18Shell18Block1
  · exact fast18Shell18Block2
  · exact fast18Shell18Block3
  · exact fast18Shell18Block4
  · exact fast18Shell18Block5
  · exact fast18Shell18Block6
  · exact fast18Shell18Block7
  · exact fast18Shell18Block8
  · exact fast18Shell18Block9
  · exact fast18Shell18Block10
  · exact fast18Shell18Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell19 : weightedShellBall 0 25105 19 = fast18Shells 19 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast18Blocks20 : Fin 12 → Ball := ![⟨12202153598923557824978757910067387823,4933383199463331609332343229570440687,157⟩,⟨-298371366492799664765583,-481853311182858772798084,158⟩,⟨6314347382,-19006869556,11932⟩,⟨0,0,3117⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell20Block0 : fourCells 0 25105 20 0 = fast18Blocks20 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell20Block1 : fourCells 0 25105 20 1 = fast18Blocks20 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell20Block2 : fourCells 0 25105 20 2 = fast18Blocks20 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell20Block3 : fourCells 0 25105 20 3 = fast18Blocks20 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell20Block4 : fourCells 0 25105 20 4 = fast18Blocks20 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell20Block5 : fourCells 0 25105 20 5 = fast18Blocks20 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell20Block6 : fourCells 0 25105 20 6 = fast18Blocks20 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell20Block7 : fourCells 0 25105 20 7 = fast18Blocks20 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell20Block8 : fourCells 0 25105 20 8 = fast18Blocks20 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell20Block9 : fourCells 0 25105 20 9 = fast18Blocks20 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell20Block10 : fourCells 0 25105 20 10 = fast18Blocks20 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell20Block11 : fourCells 0 25105 20 11 = fast18Blocks20 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell20 : weightedShellBall 0 25105 20 = fast18Shells 20 := by
  apply shell_from_blocks 0 25105 20 fast18Blocks20 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast18Shell20Block0
  · exact fast18Shell20Block1
  · exact fast18Shell20Block2
  · exact fast18Shell20Block3
  · exact fast18Shell20Block4
  · exact fast18Shell20Block5
  · exact fast18Shell20Block6
  · exact fast18Shell20Block7
  · exact fast18Shell20Block8
  · exact fast18Shell20Block9
  · exact fast18Shell20Block10
  · exact fast18Shell20Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell21 : weightedShellBall 0 25105 21 = fast18Shells 21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell22 : weightedShellBall 0 25105 22 = fast18Shells 22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell23 : weightedShellBall 0 25105 23 = fast18Shells 23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell24 : weightedShellBall 0 25105 24 = fast18Shells 24 := by decide +kernel

private def fast18Blocks25 : Fin 12 → Ball := ![⟨1541542796106026210957153019185,496898805269841836739132380324,276⟩,⟨-15229128372327,-22003142278635,275⟩,⟨0,0,57713⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell25Block0 : fourCells 0 25105 25 0 = fast18Blocks25 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell25Block1 : fourCells 0 25105 25 1 = fast18Blocks25 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell25Block2 : fourCells 0 25105 25 2 = fast18Blocks25 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell25Block3 : fourCells 0 25105 25 3 = fast18Blocks25 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell25Block4 : fourCells 0 25105 25 4 = fast18Blocks25 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell25Block5 : fourCells 0 25105 25 5 = fast18Blocks25 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell25Block6 : fourCells 0 25105 25 6 = fast18Blocks25 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell25Block7 : fourCells 0 25105 25 7 = fast18Blocks25 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell25Block8 : fourCells 0 25105 25 8 = fast18Blocks25 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell25Block9 : fourCells 0 25105 25 9 = fast18Blocks25 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell25Block10 : fourCells 0 25105 25 10 = fast18Blocks25 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell25Block11 : fourCells 0 25105 25 11 = fast18Blocks25 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell25 : weightedShellBall 0 25105 25 = fast18Shells 25 := by
  apply shell_from_blocks 0 25105 25 fast18Blocks25 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast18Shell25Block0
  · exact fast18Shell25Block1
  · exact fast18Shell25Block2
  · exact fast18Shell25Block3
  · exact fast18Shell25Block4
  · exact fast18Shell25Block5
  · exact fast18Shell25Block6
  · exact fast18Shell25Block7
  · exact fast18Shell25Block8
  · exact fast18Shell25Block9
  · exact fast18Shell25Block10
  · exact fast18Shell25Block11

private def fast18Blocks26 : Fin 12 → Ball := ![⟨64462100495724851601680271638,19970148668174489314355000373,314⟩,⟨-133201065545,-189223950563,313⟩,⟨0,0,54482⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell26Block0 : fourCells 0 25105 26 0 = fast18Blocks26 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell26Block1 : fourCells 0 25105 26 1 = fast18Blocks26 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell26Block2 : fourCells 0 25105 26 2 = fast18Blocks26 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell26Block3 : fourCells 0 25105 26 3 = fast18Blocks26 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell26Block4 : fourCells 0 25105 26 4 = fast18Blocks26 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell26Block5 : fourCells 0 25105 26 5 = fast18Blocks26 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell26Block6 : fourCells 0 25105 26 6 = fast18Blocks26 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell26Block7 : fourCells 0 25105 26 7 = fast18Blocks26 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell26Block8 : fourCells 0 25105 26 8 = fast18Blocks26 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell26Block9 : fourCells 0 25105 26 9 = fast18Blocks26 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell26Block10 : fourCells 0 25105 26 10 = fast18Blocks26 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell26Block11 : fourCells 0 25105 26 11 = fast18Blocks26 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell26 : weightedShellBall 0 25105 26 = fast18Shells 26 := by
  apply shell_from_blocks 0 25105 26 fast18Blocks26 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast18Shell26Block0
  · exact fast18Shell26Block1
  · exact fast18Shell26Block2
  · exact fast18Shell26Block3
  · exact fast18Shell26Block4
  · exact fast18Shell26Block5
  · exact fast18Shell26Block6
  · exact fast18Shell26Block7
  · exact fast18Shell26Block8
  · exact fast18Shell26Block9
  · exact fast18Shell26Block10
  · exact fast18Shell26Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell27 : weightedShellBall 0 25105 27 = fast18Shells 27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell28 : weightedShellBall 0 25105 28 = fast18Shells 28 := by decide +kernel

private def fast18Blocks29 : Fin 12 → Ball := ![⟨4735902604821380320923561,1313901465507878119993116,482⟩,⟨-89334,-121500,478⟩,⟨0,0,82443⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell29Block0 : fourCells 0 25105 29 0 = fast18Blocks29 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell29Block1 : fourCells 0 25105 29 1 = fast18Blocks29 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell29Block2 : fourCells 0 25105 29 2 = fast18Blocks29 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell29Block3 : fourCells 0 25105 29 3 = fast18Blocks29 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell29Block4 : fourCells 0 25105 29 4 = fast18Blocks29 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell29Block5 : fourCells 0 25105 29 5 = fast18Blocks29 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell29Block6 : fourCells 0 25105 29 6 = fast18Blocks29 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell29Block7 : fourCells 0 25105 29 7 = fast18Blocks29 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell29Block8 : fourCells 0 25105 29 8 = fast18Blocks29 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell29Block9 : fourCells 0 25105 29 9 = fast18Blocks29 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell29Block10 : fourCells 0 25105 29 10 = fast18Blocks29 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell29Block11 : fourCells 0 25105 29 11 = fast18Blocks29 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell29 : weightedShellBall 0 25105 29 = fast18Shells 29 := by
  apply shell_from_blocks 0 25105 29 fast18Blocks29 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast18Shell29Block0
  · exact fast18Shell29Block1
  · exact fast18Shell29Block2
  · exact fast18Shell29Block3
  · exact fast18Shell29Block4
  · exact fast18Shell29Block5
  · exact fast18Shell29Block6
  · exact fast18Shell29Block7
  · exact fast18Shell29Block8
  · exact fast18Shell29Block9
  · exact fast18Shell29Block10
  · exact fast18Shell29Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell30 : weightedShellBall 0 25105 30 = fast18Shells 30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell31 : weightedShellBall 0 25105 31 = fast18Shells 31 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast18Blocks32 : Fin 12 → Ball := ![⟨350265635910896431106,87990711826657393023,771⟩,⟨0,0,758⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell32Block0 : fourCells 0 25105 32 0 = fast18Blocks32 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell32Block1 : fourCells 0 25105 32 1 = fast18Blocks32 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell32Block2 : fourCells 0 25105 32 2 = fast18Blocks32 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell32Block3 : fourCells 0 25105 32 3 = fast18Blocks32 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell32Block4 : fourCells 0 25105 32 4 = fast18Blocks32 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell32Block5 : fourCells 0 25105 32 5 = fast18Blocks32 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell32Block6 : fourCells 0 25105 32 6 = fast18Blocks32 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell32Block7 : fourCells 0 25105 32 7 = fast18Blocks32 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell32Block8 : fourCells 0 25105 32 8 = fast18Blocks32 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell32Block9 : fourCells 0 25105 32 9 = fast18Blocks32 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell32Block10 : fourCells 0 25105 32 10 = fast18Blocks32 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell32Block11 : fourCells 0 25105 32 11 = fast18Blocks32 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell32 : weightedShellBall 0 25105 32 = fast18Shells 32 := by
  apply shell_from_blocks 0 25105 32 fast18Blocks32 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast18Shell32Block0
  · exact fast18Shell32Block1
  · exact fast18Shell32Block2
  · exact fast18Shell32Block3
  · exact fast18Shell32Block4
  · exact fast18Shell32Block5
  · exact fast18Shell32Block6
  · exact fast18Shell32Block7
  · exact fast18Shell32Block8
  · exact fast18Shell32Block9
  · exact fast18Shell32Block10
  · exact fast18Shell32Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell33 : weightedShellBall 0 25105 33 = fast18Shells 33 := by decide +kernel

private def fast18Blocks34 : Fin 12 → Ball := ![⟨619255899394877844,146346578577877339,1070⟩,⟨0,0,1042⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell34Block0 : fourCells 0 25105 34 0 = fast18Blocks34 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell34Block1 : fourCells 0 25105 34 1 = fast18Blocks34 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell34Block2 : fourCells 0 25105 34 2 = fast18Blocks34 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell34Block3 : fourCells 0 25105 34 3 = fast18Blocks34 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell34Block4 : fourCells 0 25105 34 4 = fast18Blocks34 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell34Block5 : fourCells 0 25105 34 5 = fast18Blocks34 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell34Block6 : fourCells 0 25105 34 6 = fast18Blocks34 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell34Block7 : fourCells 0 25105 34 7 = fast18Blocks34 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell34Block8 : fourCells 0 25105 34 8 = fast18Blocks34 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell34Block9 : fourCells 0 25105 34 9 = fast18Blocks34 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell34Block10 : fourCells 0 25105 34 10 = fast18Blocks34 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell34Block11 : fourCells 0 25105 34 11 = fast18Blocks34 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell34 : weightedShellBall 0 25105 34 = fast18Shells 34 := by
  apply shell_from_blocks 0 25105 34 fast18Blocks34 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast18Shell34Block0
  · exact fast18Shell34Block1
  · exact fast18Shell34Block2
  · exact fast18Shell34Block3
  · exact fast18Shell34Block4
  · exact fast18Shell34Block5
  · exact fast18Shell34Block6
  · exact fast18Shell34Block7
  · exact fast18Shell34Block8
  · exact fast18Shell34Block9
  · exact fast18Shell34Block10
  · exact fast18Shell34Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell35 : weightedShellBall 0 25105 35 = fast18Shells 35 := by decide +kernel

private def fast18Blocks36 : Fin 12 → Ball := ![⟨1097560729197701,244877140104341,1496⟩,⟨0,0,1074⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell36Block0 : fourCells 0 25105 36 0 = fast18Blocks36 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell36Block1 : fourCells 0 25105 36 1 = fast18Blocks36 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell36Block2 : fourCells 0 25105 36 2 = fast18Blocks36 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell36Block3 : fourCells 0 25105 36 3 = fast18Blocks36 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell36Block4 : fourCells 0 25105 36 4 = fast18Blocks36 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell36Block5 : fourCells 0 25105 36 5 = fast18Blocks36 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell36Block6 : fourCells 0 25105 36 6 = fast18Blocks36 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell36Block7 : fourCells 0 25105 36 7 = fast18Blocks36 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell36Block8 : fourCells 0 25105 36 8 = fast18Blocks36 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell36Block9 : fourCells 0 25105 36 9 = fast18Blocks36 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell36Block10 : fourCells 0 25105 36 10 = fast18Blocks36 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell36Block11 : fourCells 0 25105 36 11 = fast18Blocks36 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell36 : weightedShellBall 0 25105 36 = fast18Shells 36 := by
  apply shell_from_blocks 0 25105 36 fast18Blocks36 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast18Shell36Block0
  · exact fast18Shell36Block1
  · exact fast18Shell36Block2
  · exact fast18Shell36Block3
  · exact fast18Shell36Block4
  · exact fast18Shell36Block5
  · exact fast18Shell36Block6
  · exact fast18Shell36Block7
  · exact fast18Shell36Block8
  · exact fast18Shell36Block9
  · exact fast18Shell36Block10
  · exact fast18Shell36Block11

private def fast18Blocks37 : Fin 12 → Ball := ![⟨46247726363003,10037722809463,1783⟩,⟨0,0,819⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell37Block0 : fourCells 0 25105 37 0 = fast18Blocks37 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell37Block1 : fourCells 0 25105 37 1 = fast18Blocks37 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell37Block2 : fourCells 0 25105 37 2 = fast18Blocks37 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell37Block3 : fourCells 0 25105 37 3 = fast18Blocks37 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell37Block4 : fourCells 0 25105 37 4 = fast18Blocks37 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell37Block5 : fourCells 0 25105 37 5 = fast18Blocks37 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell37Block6 : fourCells 0 25105 37 6 = fast18Blocks37 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell37Block7 : fourCells 0 25105 37 7 = fast18Blocks37 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell37Block8 : fourCells 0 25105 37 8 = fast18Blocks37 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell37Block9 : fourCells 0 25105 37 9 = fast18Blocks37 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell37Block10 : fourCells 0 25105 37 10 = fast18Blocks37 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell37Block11 : fourCells 0 25105 37 11 = fast18Blocks37 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell37 : weightedShellBall 0 25105 37 = fast18Shells 37 := by
  apply shell_from_blocks 0 25105 37 fast18Blocks37 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast18Shell37Block0
  · exact fast18Shell37Block1
  · exact fast18Shell37Block2
  · exact fast18Shell37Block3
  · exact fast18Shell37Block4
  · exact fast18Shell37Block5
  · exact fast18Shell37Block6
  · exact fast18Shell37Block7
  · exact fast18Shell37Block8
  · exact fast18Shell37Block9
  · exact fast18Shell37Block10
  · exact fast18Shell37Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell38 : weightedShellBall 0 25105 38 = fast18Shells 38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell39 : weightedShellBall 0 25105 39 = fast18Shells 39 := by decide +kernel

private def fast18Blocks40 : Fin 12 → Ball := ![⟨3471328805,696601336,3017⟩,⟨0,0,631⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell40Block0 : fourCells 0 25105 40 0 = fast18Blocks40 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell40Block1 : fourCells 0 25105 40 1 = fast18Blocks40 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell40Block2 : fourCells 0 25105 40 2 = fast18Blocks40 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell40Block3 : fourCells 0 25105 40 3 = fast18Blocks40 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell40Block4 : fourCells 0 25105 40 4 = fast18Blocks40 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell40Block5 : fourCells 0 25105 40 5 = fast18Blocks40 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell40Block6 : fourCells 0 25105 40 6 = fast18Blocks40 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell40Block7 : fourCells 0 25105 40 7 = fast18Blocks40 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell40Block8 : fourCells 0 25105 40 8 = fast18Blocks40 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell40Block9 : fourCells 0 25105 40 9 = fast18Blocks40 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell40Block10 : fourCells 0 25105 40 10 = fast18Blocks40 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell40Block11 : fourCells 0 25105 40 11 = fast18Blocks40 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell40 : weightedShellBall 0 25105 40 = fast18Shells 40 := by
  apply shell_from_blocks 0 25105 40 fast18Blocks40 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast18Shell40Block0
  · exact fast18Shell40Block1
  · exact fast18Shell40Block2
  · exact fast18Shell40Block3
  · exact fast18Shell40Block4
  · exact fast18Shell40Block5
  · exact fast18Shell40Block6
  · exact fast18Shell40Block7
  · exact fast18Shell40Block8
  · exact fast18Shell40Block9
  · exact fast18Shell40Block10
  · exact fast18Shell40Block11

private def fast18Blocks41 : Fin 12 → Ball := ![⟨146580248,28693417,3615⟩,⟨0,0,1117⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell41Block0 : fourCells 0 25105 41 0 = fast18Blocks41 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell41Block1 : fourCells 0 25105 41 1 = fast18Blocks41 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell41Block2 : fourCells 0 25105 41 2 = fast18Blocks41 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell41Block3 : fourCells 0 25105 41 3 = fast18Blocks41 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell41Block4 : fourCells 0 25105 41 4 = fast18Blocks41 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell41Block5 : fourCells 0 25105 41 5 = fast18Blocks41 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell41Block6 : fourCells 0 25105 41 6 = fast18Blocks41 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell41Block7 : fourCells 0 25105 41 7 = fast18Blocks41 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell41Block8 : fourCells 0 25105 41 8 = fast18Blocks41 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell41Block9 : fourCells 0 25105 41 9 = fast18Blocks41 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell41Block10 : fourCells 0 25105 41 10 = fast18Blocks41 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell41Block11 : fourCells 0 25105 41 11 = fast18Blocks41 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell41 : weightedShellBall 0 25105 41 = fast18Shells 41 := by
  apply shell_from_blocks 0 25105 41 fast18Blocks41 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast18Shell41Block0
  · exact fast18Shell41Block1
  · exact fast18Shell41Block2
  · exact fast18Shell41Block3
  · exact fast18Shell41Block4
  · exact fast18Shell41Block5
  · exact fast18Shell41Block6
  · exact fast18Shell41Block7
  · exact fast18Shell41Block8
  · exact fast18Shell41Block9
  · exact fast18Shell41Block10
  · exact fast18Shell41Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell42 : weightedShellBall 0 25105 42 = fast18Shells 42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell43 : weightedShellBall 0 25105 43 = fast18Shells 43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell44 : weightedShellBall 0 25105 44 = fast18Shells 44 := by decide +kernel

private def fast18Blocks45 : Fin 12 → Ball := ![⟨388,85,7463⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell45Block0 : fourCells 0 25105 45 0 = fast18Blocks45 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell45Block1 : fourCells 0 25105 45 1 = fast18Blocks45 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell45Block2 : fourCells 0 25105 45 2 = fast18Blocks45 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell45Block3 : fourCells 0 25105 45 3 = fast18Blocks45 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell45Block4 : fourCells 0 25105 45 4 = fast18Blocks45 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell45Block5 : fourCells 0 25105 45 5 = fast18Blocks45 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell45Block6 : fourCells 0 25105 45 6 = fast18Blocks45 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell45Block7 : fourCells 0 25105 45 7 = fast18Blocks45 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell45Block8 : fourCells 0 25105 45 8 = fast18Blocks45 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell45Block9 : fourCells 0 25105 45 9 = fast18Blocks45 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell45Block10 : fourCells 0 25105 45 10 = fast18Blocks45 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell45Block11 : fourCells 0 25105 45 11 = fast18Blocks45 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell45 : weightedShellBall 0 25105 45 = fast18Shells 45 := by
  apply shell_from_blocks 0 25105 45 fast18Blocks45 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast18Shell45Block0
  · exact fast18Shell45Block1
  · exact fast18Shell45Block2
  · exact fast18Shell45Block3
  · exact fast18Shell45Block4
  · exact fast18Shell45Block5
  · exact fast18Shell45Block6
  · exact fast18Shell45Block7
  · exact fast18Shell45Block8
  · exact fast18Shell45Block9
  · exact fast18Shell45Block10
  · exact fast18Shell45Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell46 : weightedShellBall 0 25105 46 = fast18Shells 46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell47 : weightedShellBall 0 25105 47 = fast18Shells 47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell48 : weightedShellBall 0 25105 48 = fast18Shells 48 := by decide +kernel

private def fast18Blocks49 : Fin 12 → Ball := ![⟨0,0,12947⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell49Block0 : fourCells 0 25105 49 0 = fast18Blocks49 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell49Block1 : fourCells 0 25105 49 1 = fast18Blocks49 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell49Block2 : fourCells 0 25105 49 2 = fast18Blocks49 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell49Block3 : fourCells 0 25105 49 3 = fast18Blocks49 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell49Block4 : fourCells 0 25105 49 4 = fast18Blocks49 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell49Block5 : fourCells 0 25105 49 5 = fast18Blocks49 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell49Block6 : fourCells 0 25105 49 6 = fast18Blocks49 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell49Block7 : fourCells 0 25105 49 7 = fast18Blocks49 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell49Block8 : fourCells 0 25105 49 8 = fast18Blocks49 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell49Block9 : fourCells 0 25105 49 9 = fast18Blocks49 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell49Block10 : fourCells 0 25105 49 10 = fast18Blocks49 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell49Block11 : fourCells 0 25105 49 11 = fast18Blocks49 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell49 : weightedShellBall 0 25105 49 = fast18Shells 49 := by
  apply shell_from_blocks 0 25105 49 fast18Blocks49 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast18Shell49Block0
  · exact fast18Shell49Block1
  · exact fast18Shell49Block2
  · exact fast18Shell49Block3
  · exact fast18Shell49Block4
  · exact fast18Shell49Block5
  · exact fast18Shell49Block6
  · exact fast18Shell49Block7
  · exact fast18Shell49Block8
  · exact fast18Shell49Block9
  · exact fast18Shell49Block10
  · exact fast18Shell49Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast18Blocks50 : Fin 12 → Ball := ![⟨0,0,14610⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell50Block0 : fourCells 0 25105 50 0 = fast18Blocks50 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell50Block1 : fourCells 0 25105 50 1 = fast18Blocks50 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell50Block2 : fourCells 0 25105 50 2 = fast18Blocks50 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell50Block3 : fourCells 0 25105 50 3 = fast18Blocks50 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell50Block4 : fourCells 0 25105 50 4 = fast18Blocks50 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell50Block5 : fourCells 0 25105 50 5 = fast18Blocks50 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell50Block6 : fourCells 0 25105 50 6 = fast18Blocks50 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell50Block7 : fourCells 0 25105 50 7 = fast18Blocks50 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell50Block8 : fourCells 0 25105 50 8 = fast18Blocks50 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell50Block9 : fourCells 0 25105 50 9 = fast18Blocks50 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell50Block10 : fourCells 0 25105 50 10 = fast18Blocks50 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell50Block11 : fourCells 0 25105 50 11 = fast18Blocks50 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell50 : weightedShellBall 0 25105 50 = fast18Shells 50 := by
  apply shell_from_blocks 0 25105 50 fast18Blocks50 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast18Shell50Block0
  · exact fast18Shell50Block1
  · exact fast18Shell50Block2
  · exact fast18Shell50Block3
  · exact fast18Shell50Block4
  · exact fast18Shell50Block5
  · exact fast18Shell50Block6
  · exact fast18Shell50Block7
  · exact fast18Shell50Block8
  · exact fast18Shell50Block9
  · exact fast18Shell50Block10
  · exact fast18Shell50Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell51 : weightedShellBall 0 25105 51 = fast18Shells 51 := by decide +kernel

private def fast18Blocks52 : Fin 12 → Ball := ![⟨0,0,14209⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell52Block0 : fourCells 0 25105 52 0 = fast18Blocks52 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell52Block1 : fourCells 0 25105 52 1 = fast18Blocks52 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell52Block2 : fourCells 0 25105 52 2 = fast18Blocks52 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell52Block3 : fourCells 0 25105 52 3 = fast18Blocks52 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell52Block4 : fourCells 0 25105 52 4 = fast18Blocks52 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell52Block5 : fourCells 0 25105 52 5 = fast18Blocks52 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell52Block6 : fourCells 0 25105 52 6 = fast18Blocks52 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell52Block7 : fourCells 0 25105 52 7 = fast18Blocks52 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell52Block8 : fourCells 0 25105 52 8 = fast18Blocks52 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell52Block9 : fourCells 0 25105 52 9 = fast18Blocks52 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell52Block10 : fourCells 0 25105 52 10 = fast18Blocks52 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell52Block11 : fourCells 0 25105 52 11 = fast18Blocks52 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell52 : weightedShellBall 0 25105 52 = fast18Shells 52 := by
  apply shell_from_blocks 0 25105 52 fast18Blocks52 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast18Shell52Block0
  · exact fast18Shell52Block1
  · exact fast18Shell52Block2
  · exact fast18Shell52Block3
  · exact fast18Shell52Block4
  · exact fast18Shell52Block5
  · exact fast18Shell52Block6
  · exact fast18Shell52Block7
  · exact fast18Shell52Block8
  · exact fast18Shell52Block9
  · exact fast18Shell52Block10
  · exact fast18Shell52Block11

private def fast18Blocks53 : Fin 12 → Ball := ![⟨0,0,17181⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell53Block0 : fourCells 0 25105 53 0 = fast18Blocks53 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell53Block1 : fourCells 0 25105 53 1 = fast18Blocks53 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell53Block2 : fourCells 0 25105 53 2 = fast18Blocks53 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell53Block3 : fourCells 0 25105 53 3 = fast18Blocks53 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell53Block4 : fourCells 0 25105 53 4 = fast18Blocks53 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell53Block5 : fourCells 0 25105 53 5 = fast18Blocks53 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell53Block6 : fourCells 0 25105 53 6 = fast18Blocks53 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell53Block7 : fourCells 0 25105 53 7 = fast18Blocks53 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell53Block8 : fourCells 0 25105 53 8 = fast18Blocks53 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell53Block9 : fourCells 0 25105 53 9 = fast18Blocks53 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell53Block10 : fourCells 0 25105 53 10 = fast18Blocks53 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell53Block11 : fourCells 0 25105 53 11 = fast18Blocks53 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell53 : weightedShellBall 0 25105 53 = fast18Shells 53 := by
  apply shell_from_blocks 0 25105 53 fast18Blocks53 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast18Shell53Block0
  · exact fast18Shell53Block1
  · exact fast18Shell53Block2
  · exact fast18Shell53Block3
  · exact fast18Shell53Block4
  · exact fast18Shell53Block5
  · exact fast18Shell53Block6
  · exact fast18Shell53Block7
  · exact fast18Shell53Block8
  · exact fast18Shell53Block9
  · exact fast18Shell53Block10
  · exact fast18Shell53Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell54 : weightedShellBall 0 25105 54 = fast18Shells 54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell55 : weightedShellBall 0 25105 55 = fast18Shells 55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell56 : weightedShellBall 0 25105 56 = fast18Shells 56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell57 : weightedShellBall 0 25105 57 = fast18Shells 57 := by decide +kernel

private def fast18Blocks58 : Fin 12 → Ball := ![⟨0,0,21522⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell58Block0 : fourCells 0 25105 58 0 = fast18Blocks58 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell58Block1 : fourCells 0 25105 58 1 = fast18Blocks58 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell58Block2 : fourCells 0 25105 58 2 = fast18Blocks58 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell58Block3 : fourCells 0 25105 58 3 = fast18Blocks58 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell58Block4 : fourCells 0 25105 58 4 = fast18Blocks58 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell58Block5 : fourCells 0 25105 58 5 = fast18Blocks58 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell58Block6 : fourCells 0 25105 58 6 = fast18Blocks58 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell58Block7 : fourCells 0 25105 58 7 = fast18Blocks58 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell58Block8 : fourCells 0 25105 58 8 = fast18Blocks58 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell58Block9 : fourCells 0 25105 58 9 = fast18Blocks58 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell58Block10 : fourCells 0 25105 58 10 = fast18Blocks58 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell58Block11 : fourCells 0 25105 58 11 = fast18Blocks58 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell58 : weightedShellBall 0 25105 58 = fast18Shells 58 := by
  apply shell_from_blocks 0 25105 58 fast18Blocks58 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast18Shell58Block0
  · exact fast18Shell58Block1
  · exact fast18Shell58Block2
  · exact fast18Shell58Block3
  · exact fast18Shell58Block4
  · exact fast18Shell58Block5
  · exact fast18Shell58Block6
  · exact fast18Shell58Block7
  · exact fast18Shell58Block8
  · exact fast18Shell58Block9
  · exact fast18Shell58Block10
  · exact fast18Shell58Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell59 : weightedShellBall 0 25105 59 = fast18Shells 59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shell60 : weightedShellBall 0 25105 60 = fast18Shells 60 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast18Shells_correct : ∀ n : Fin 61, weightedShellBall 0 25105 n.val = fast18Shells n := by
  intro n
  fin_cases n
  · exact fast18Shell0
  · exact fast18Shell1
  · exact fast18Shell2
  · exact fast18Shell3
  · exact fast18Shell4
  · exact fast18Shell5
  · exact fast18Shell6
  · exact fast18Shell7
  · exact fast18Shell8
  · exact fast18Shell9
  · exact fast18Shell10
  · exact fast18Shell11
  · exact fast18Shell12
  · exact fast18Shell13
  · exact fast18Shell14
  · exact fast18Shell15
  · exact fast18Shell16
  · exact fast18Shell17
  · exact fast18Shell18
  · exact fast18Shell19
  · exact fast18Shell20
  · exact fast18Shell21
  · exact fast18Shell22
  · exact fast18Shell23
  · exact fast18Shell24
  · exact fast18Shell25
  · exact fast18Shell26
  · exact fast18Shell27
  · exact fast18Shell28
  · exact fast18Shell29
  · exact fast18Shell30
  · exact fast18Shell31
  · exact fast18Shell32
  · exact fast18Shell33
  · exact fast18Shell34
  · exact fast18Shell35
  · exact fast18Shell36
  · exact fast18Shell37
  · exact fast18Shell38
  · exact fast18Shell39
  · exact fast18Shell40
  · exact fast18Shell41
  · exact fast18Shell42
  · exact fast18Shell43
  · exact fast18Shell44
  · exact fast18Shell45
  · exact fast18Shell46
  · exact fast18Shell47
  · exact fast18Shell48
  · exact fast18Shell49
  · exact fast18Shell50
  · exact fast18Shell51
  · exact fast18Shell52
  · exact fast18Shell53
  · exact fast18Shell54
  · exact fast18Shell55
  · exact fast18Shell56
  · exact fast18Shell57
  · exact fast18Shell58
  · exact fast18Shell59
  · exact fast18Shell60

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private def endpointCert18 : endpointGuard 0 9 false := by
  have h := endpointSum_eq_table 0 25105 fast18Shells fast18Shells_correct
  unfold endpointGuard
  rw [show endpointMilli 0 9 false = 25105 by decide, h]
  decide +kernel

end A263979EndpointRuntime
namespace A263979EndpointRuntime

def fast19Shells : Fin 61 → Ball := ![⟨0,0,0⟩,⟨298401417381382991682481767164307831652761555183535282853260532,11652312853587239633614004981648603619683299508991389308182312356,20419696⟩,⟨-303561878402060183240202254596169500484742952422629888087138464,-1979129770186112439037286911966346872554677251327953597960663264,14699904⟩,⟨0,0,0⟩,⟨5404212785865607353103981713076734230199837122783429392747584,13008762485951979357380518308979398622954526701287278301891456,10639168⟩,⟨-243651117108663363069104173302109449866831991827466771764216,-444629495486867697485223863530364013144969971541696855742624,22871128⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-106645269984586471235006076592830225464227477339330082304,-113080935062939721417301182223146157535315218888953928192,8095488⟩,⟨5825790860432687514113991622998640518765290568645260088,5428450045372302370013004546881484105901118761954785792,17720208⟩,⟨171455250581371582214760649624190697683800462675175840,142576219570445684981816657018903852986207491699265184,17053568⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-53825590418856970408355478729020753203698353905032,-33914193894166740210233283878238504683571566777472,259556136⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨4174022089896880109859349381680091616406627328,2120756989287477787642655974524804914236316672,6667264⟩,⟨218277216968059285131343256190263092028265472,104204556397913074178939779354229513371330752,11686024⟩,⟨-9132929360231100257198250538471635261344496,-4112005036075094503124499713487178153560912,14314320⟩,⟨0,0,0⟩,⟨-10933008033841983723132045610284378933888,-4420439596711292623531411039544685038592,13766144⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-2645267748938920901991524003926680,-852706112114766717061238590247928,99984456⟩,⟨245469978885001679162634684929728,76048840258156957015383796097280,209984544⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1553367275178081780856873960,430974460169335498228810064,27357496⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-1434681308706800573657088,-360422650721225607905280,6262784⟩,⟨0,0,0⟩,⟨-3190393043669084023008,-754004505830935817696,10881024⟩,⟨0,0,0⟩,⟨5689733473645675776,1269488975877130176,13322880⟩,⟨399948913827108072,86809380557282056,22502096⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨12441204360704,2496711067648,13074432⟩,⟨-1781237936184,-348695357416,57503264⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-1759968,-385560,33861240⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,124429424⟩,⟨0,0,100283040⟩,⟨0,0,0⟩,⟨0,0,216446720⟩,⟨0,0,170572968⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,28236864⟩,⟨0,0,0⟩,⟨0,0,0⟩]

end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell0 : weightedShellBall 0 25106 0 = fast19Shells 0 := by decide +kernel

private def fast19Blocks1 : Fin 12 → Ball := ![⟨-955522709128524960047656710082403975535802715648140905509037775,4224345439305899816922828167369565317236124818233435565123494776,1958⟩,⟨322505613866227764103938673449140217689593422013434205463342049,-1290880890589443191423741501926161399239595575833357045970346573,887⟩,⟨775554973382969455338496128653729718584636054312330605207601863,26283394304451593768611621993996200178987347575189462534586627,523⟩,⟨-66906237709494294715098243163786067587359824192986745226217149,-39702319534034247728114818158524295674537748277547886319642436,189⟩,⟨-1018477970867467208471770234975292173664137450220142532342070,-6997355105554764767014980276366817782030008474115271443262767,407⟩,⟨-12706269049413735236898902667274061135945723104132165847038,29903642326592266161099008609620047998193758385992098887499,473⟩,⟨-101826724110596759923364627591377264914447108627202079864,41373037783612173538639921164421506013780803730620678298,1864⟩,⟨808772110341409304328057386192620660335055649208909,126321907410535577912764111436242711801541032266031,2487⟩,⟨2671067776132150496804470438931388855998004622,3845187583293024051581342742372741734117547882,27648⟩,⟨188668181935772464275011488964130,-109825699959047168857462064383063228,34700⟩,⟨1589617875680639541717456,-1359979742028430365568020,2430680⟩,⟨0,0,2603108⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell1Block0 : fourCells 0 25106 1 0 = fast19Blocks1 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell1Block1 : fourCells 0 25106 1 1 = fast19Blocks1 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell1Block2 : fourCells 0 25106 1 2 = fast19Blocks1 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell1Block3 : fourCells 0 25106 1 3 = fast19Blocks1 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell1Block4 : fourCells 0 25106 1 4 = fast19Blocks1 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell1Block5 : fourCells 0 25106 1 5 = fast19Blocks1 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell1Block6 : fourCells 0 25106 1 6 = fast19Blocks1 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell1Block7 : fourCells 0 25106 1 7 = fast19Blocks1 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell1Block8 : fourCells 0 25106 1 8 = fast19Blocks1 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell1Block9 : fourCells 0 25106 1 9 = fast19Blocks1 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell1Block10 : fourCells 0 25106 1 10 = fast19Blocks1 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell1Block11 : fourCells 0 25106 1 11 = fast19Blocks1 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell1 : weightedShellBall 0 25106 1 = fast19Shells 1 := by
  apply shell_from_blocks 0 25106 1 fast19Blocks1 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast19Shell1Block0
  · exact fast19Shell1Block1
  · exact fast19Shell1Block2
  · exact fast19Shell1Block3
  · exact fast19Shell1Block4
  · exact fast19Shell1Block5
  · exact fast19Shell1Block6
  · exact fast19Shell1Block7
  · exact fast19Shell1Block8
  · exact fast19Shell1Block9
  · exact fast19Shell1Block10
  · exact fast19Shell1Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast19Blocks2 : Fin 12 → Ball := ![⟨12263395328955410872266150666276921866880407867581520102204098,136629497395717715301757653078200065630735381160576548957179609,123⟩,⟨5509349674681665317566634753970445871505676634086709630016057,-12601370136329217195314584804121916273900596225375125632328480,77⟩,⟨1205404404348521177071356681877177121749361811960388906640873,-330921202556478413635480221281966887923885045924471348338355,156⟩,⟨-5522534148358599951531120592786811032740393235364472176609,-1578456802937512768075331666327931929069220943030387988114,167⟩,⟨-9473703912807789211103325590044821719393119928816366061,-16963541688775335464710108053610945347108345435069204027,499⟩,⟨-4563890196009277180848282755804460627748820205992,144633482871236169197121398555025732528442435513801,609⟩,⟨-616454749708035839527905314377262069871519159,552255147820034222807758368522358727042907261,5103⟩,⟨19271113586403395482230523943854363,-2356465597931830261885410731829593,6718⟩,⟨273171354800337402998584,249280655006854606629352,417878⟩,⟨0,0,487414⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell2Block0 : fourCells 0 25106 2 0 = fast19Blocks2 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell2Block1 : fourCells 0 25106 2 1 = fast19Blocks2 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell2Block2 : fourCells 0 25106 2 2 = fast19Blocks2 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell2Block3 : fourCells 0 25106 2 3 = fast19Blocks2 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell2Block4 : fourCells 0 25106 2 4 = fast19Blocks2 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell2Block5 : fourCells 0 25106 2 5 = fast19Blocks2 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell2Block6 : fourCells 0 25106 2 6 = fast19Blocks2 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell2Block7 : fourCells 0 25106 2 7 = fast19Blocks2 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell2Block8 : fourCells 0 25106 2 8 = fast19Blocks2 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell2Block9 : fourCells 0 25106 2 9 = fast19Blocks2 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell2Block10 : fourCells 0 25106 2 10 = fast19Blocks2 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell2Block11 : fourCells 0 25106 2 11 = fast19Blocks2 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell2 : weightedShellBall 0 25106 2 = fast19Shells 2 := by
  apply shell_from_blocks 0 25106 2 fast19Blocks2 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast19Shell2Block0
  · exact fast19Shell2Block1
  · exact fast19Shell2Block2
  · exact fast19Shell2Block3
  · exact fast19Shell2Block4
  · exact fast19Shell2Block5
  · exact fast19Shell2Block6
  · exact fast19Shell2Block7
  · exact fast19Shell2Block8
  · exact fast19Shell2Block9
  · exact fast19Shell2Block10
  · exact fast19Shell2Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell3 : weightedShellBall 0 25106 3 = fast19Shells 3 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast19Blocks4 : Fin 12 → Ball := ![⟨84281300304899907195657492877064974312921218975124624276945,204267121201743444339419256364788952739316346733192488980885,74⟩,⟨156754668251644397950936929911248480726883258630062873358,-1003176275417372465287817728272185216643817364672097080464,75⟩,⟨2769831471402341424284207550369758255403636392473583474,-2031085672547603793022618725239221481325964173664217412,176⟩,⟨-25472728746533148517556680180142421127756960372311,2346249319144791084156377358492853952615991037908,194⟩,⟨-110296249852062843615170878626559852230621501,-96130412611853654974490495955810645860565539,1116⟩,⟨832697675183778347362308774803810,3329510172261129420607329789067555,1400⟩,⟨-37788350501355660282094,53346957553967076244121,72735⟩,⟨0,0,90467⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell4Block0 : fourCells 0 25106 4 0 = fast19Blocks4 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell4Block1 : fourCells 0 25106 4 1 = fast19Blocks4 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell4Block2 : fourCells 0 25106 4 2 = fast19Blocks4 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell4Block3 : fourCells 0 25106 4 3 = fast19Blocks4 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell4Block4 : fourCells 0 25106 4 4 = fast19Blocks4 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell4Block5 : fourCells 0 25106 4 5 = fast19Blocks4 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell4Block6 : fourCells 0 25106 4 6 = fast19Blocks4 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell4Block7 : fourCells 0 25106 4 7 = fast19Blocks4 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell4Block8 : fourCells 0 25106 4 8 = fast19Blocks4 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell4Block9 : fourCells 0 25106 4 9 = fast19Blocks4 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell4Block10 : fourCells 0 25106 4 10 = fast19Blocks4 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell4Block11 : fourCells 0 25106 4 11 = fast19Blocks4 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell4 : weightedShellBall 0 25106 4 = fast19Shells 4 := by
  apply shell_from_blocks 0 25106 4 fast19Blocks4 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast19Shell4Block0
  · exact fast19Shell4Block1
  · exact fast19Shell4Block2
  · exact fast19Shell4Block3
  · exact fast19Shell4Block4
  · exact fast19Shell4Block5
  · exact fast19Shell4Block6
  · exact fast19Shell4Block7
  · exact fast19Shell4Block8
  · exact fast19Shell4Block9
  · exact fast19Shell4Block10
  · exact fast19Shell4Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast19Blocks5 : Fin 12 → Ball := ![⟨4350626328592894591963547304598531500572747481241934579135,7948123088201249082612447309938811131542600228462290612277,76⟩,⟨282370775479655038078014504842516655391491945353474583,-8306814978869194172600279194647637245703870946953134868,76⟩,⟨4106145177406407794101745312830248782248310571258519,-3853814365214954665214651420362418551797846701619941,195⟩,⟨-1705883978205763233701291023378229173347487849,337067570863275854732038014061681283032289463,217⟩,⟨-340067705791608007750154792562990675954,-248476100333849364838210610008452570417,1930⟩,⟨5484632897368930996903699,17286820268146046896593482,2427⟩,⟨-344897127772,540188825408,310820⟩,⟨0,0,92672⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell5Block0 : fourCells 0 25106 5 0 = fast19Blocks5 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell5Block1 : fourCells 0 25106 5 1 = fast19Blocks5 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell5Block2 : fourCells 0 25106 5 2 = fast19Blocks5 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell5Block3 : fourCells 0 25106 5 3 = fast19Blocks5 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell5Block4 : fourCells 0 25106 5 4 = fast19Blocks5 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell5Block5 : fourCells 0 25106 5 5 = fast19Blocks5 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell5Block6 : fourCells 0 25106 5 6 = fast19Blocks5 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell5Block7 : fourCells 0 25106 5 7 = fast19Blocks5 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell5Block8 : fourCells 0 25106 5 8 = fast19Blocks5 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell5Block9 : fourCells 0 25106 5 9 = fast19Blocks5 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell5Block10 : fourCells 0 25106 5 10 = fast19Blocks5 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell5Block11 : fourCells 0 25106 5 11 = fast19Blocks5 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell5 : weightedShellBall 0 25106 5 = fast19Shells 5 := by
  apply shell_from_blocks 0 25106 5 fast19Blocks5 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast19Shell5Block0
  · exact fast19Shell5Block1
  · exact fast19Shell5Block2
  · exact fast19Shell5Block3
  · exact fast19Shell5Block4
  · exact fast19Shell5Block5
  · exact fast19Shell5Block6
  · exact fast19Shell5Block7
  · exact fast19Shell5Block8
  · exact fast19Shell5Block9
  · exact fast19Shell5Block10
  · exact fast19Shell5Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell6 : weightedShellBall 0 25106 6 = fast19Shells 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell7 : weightedShellBall 0 25106 7 = fast19Shells 7 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast19Blocks8 : Fin 12 → Ball := ![⟨416584051701652628730519139312978709400789706954931208,441726820309004925632900665990351186515123932688763795,80⟩,⟨-965838826331851276789294877384889428615056218032,-4417697955495460902795799608503416920614773210623,81⟩,⟨14464606383066123655504642878369905601978624,-21441143385883652225466783811319652622784085,305⟩,⟨-565986982852718183518721825425983,218525093894247182468524905963172,352⟩,⟨-10180986573692318507683,-5468597027116413755977,13848⟩,⟨0,0,16957⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell8Block0 : fourCells 0 25106 8 0 = fast19Blocks8 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell8Block1 : fourCells 0 25106 8 1 = fast19Blocks8 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell8Block2 : fourCells 0 25106 8 2 = fast19Blocks8 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell8Block3 : fourCells 0 25106 8 3 = fast19Blocks8 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell8Block4 : fourCells 0 25106 8 4 = fast19Blocks8 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell8Block5 : fourCells 0 25106 8 5 = fast19Blocks8 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell8Block6 : fourCells 0 25106 8 6 = fast19Blocks8 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell8Block7 : fourCells 0 25106 8 7 = fast19Blocks8 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell8Block8 : fourCells 0 25106 8 8 = fast19Blocks8 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell8Block9 : fourCells 0 25106 8 9 = fast19Blocks8 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell8Block10 : fourCells 0 25106 8 10 = fast19Blocks8 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell8Block11 : fourCells 0 25106 8 11 = fast19Blocks8 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell8 : weightedShellBall 0 25106 8 = fast19Shells 8 := by
  apply shell_from_blocks 0 25106 8 fast19Blocks8 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast19Shell8Block0
  · exact fast19Shell8Block1
  · exact fast19Shell8Block2
  · exact fast19Shell8Block3
  · exact fast19Shell8Block4
  · exact fast19Shell8Block5
  · exact fast19Shell8Block6
  · exact fast19Shell8Block7
  · exact fast19Shell8Block8
  · exact fast19Shell8Block9
  · exact fast19Shell8Block10
  · exact fast19Shell8Block11

private def fast19Blocks9 : Fin 12 → Ball := ![⟨17980845956660290981292873585264824554263874715465996,16754511280186571182699807260225017311301345550011816,82⟩,⟨-9967693233026168036906153281958597253180151954,-35831469273856584191875434581331778107454927993,84⟩,⟨22718323004807467549847275647364656570037,-37351739655742008479183453515280878327554,375⟩,⟨-40371974227744216022894134432,17200483451520729873423159807,434⟩,⟨-32143362777239585,-16178822115364268,28288⟩,⟨0,0,25429⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell9Block0 : fourCells 0 25106 9 0 = fast19Blocks9 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell9Block1 : fourCells 0 25106 9 1 = fast19Blocks9 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell9Block2 : fourCells 0 25106 9 2 = fast19Blocks9 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell9Block3 : fourCells 0 25106 9 3 = fast19Blocks9 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell9Block4 : fourCells 0 25106 9 4 = fast19Blocks9 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell9Block5 : fourCells 0 25106 9 5 = fast19Blocks9 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell9Block6 : fourCells 0 25106 9 6 = fast19Blocks9 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell9Block7 : fourCells 0 25106 9 7 = fast19Blocks9 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell9Block8 : fourCells 0 25106 9 8 = fast19Blocks9 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell9Block9 : fourCells 0 25106 9 9 = fast19Blocks9 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell9Block10 : fourCells 0 25106 9 10 = fast19Blocks9 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell9Block11 : fourCells 0 25106 9 11 = fast19Blocks9 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell9 : weightedShellBall 0 25106 9 = fast19Shells 9 := by
  apply shell_from_blocks 0 25106 9 fast19Blocks9 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast19Shell9Block0
  · exact fast19Shell9Block1
  · exact fast19Shell9Block2
  · exact fast19Shell9Block3
  · exact fast19Shell9Block4
  · exact fast19Shell9Block5
  · exact fast19Shell9Block6
  · exact fast19Shell9Block7
  · exact fast19Shell9Block8
  · exact fast19Shell9Block9
  · exact fast19Shell9Block10
  · exact fast19Shell9Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast19Blocks10 : Fin 12 → Ball := ![⟨765425322058559867945658543841659645888671977923818,636501272159093986068521876974213683922736391181697,84⟩,⟨-96248901496175752672847203683661216669415702,-291933824970003529689428852486587149586639016,87⟩,⟨36191688847032026876654508445530250454,-65065253310684334989663369032237473817,472⟩,⟨-2913338430647403645170752,1338306381150491916619519,550⟩,⟨-102270930783,-48752888092,58577⟩,⟨0,0,16362⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell10Block0 : fourCells 0 25106 10 0 = fast19Blocks10 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell10Block1 : fourCells 0 25106 10 1 = fast19Blocks10 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell10Block2 : fourCells 0 25106 10 2 = fast19Blocks10 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell10Block3 : fourCells 0 25106 10 3 = fast19Blocks10 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell10Block4 : fourCells 0 25106 10 4 = fast19Blocks10 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell10Block5 : fourCells 0 25106 10 5 = fast19Blocks10 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell10Block6 : fourCells 0 25106 10 6 = fast19Blocks10 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell10Block7 : fourCells 0 25106 10 7 = fast19Blocks10 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell10Block8 : fourCells 0 25106 10 8 = fast19Blocks10 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell10Block9 : fourCells 0 25106 10 9 = fast19Blocks10 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell10Block10 : fourCells 0 25106 10 10 = fast19Blocks10 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell10Block11 : fourCells 0 25106 10 11 = fast19Blocks10 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell10 : weightedShellBall 0 25106 10 = fast19Shells 10 := by
  apply shell_from_blocks 0 25106 10 fast19Blocks10 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast19Shell10Block0
  · exact fast19Shell10Block1
  · exact fast19Shell10Block2
  · exact fast19Shell10Block3
  · exact fast19Shell10Block4
  · exact fast19Shell10Block5
  · exact fast19Shell10Block6
  · exact fast19Shell10Block7
  · exact fast19Shell10Block8
  · exact fast19Shell10Block9
  · exact fast19Shell10Block10
  · exact fast19Shell10Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell11 : weightedShellBall 0 25106 11 = fast19Shells 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell12 : weightedShellBall 0 25106 12 = fast19Shells 12 := by decide +kernel

private def fast19Blocks13 : Fin 12 → Ball := ![⟨56539485807284463297332605274487528978656353792,35624153412893065442295948563496333806053805614,95⟩,⟨-73191007143029199425373847669517657228,-162717917814666169028613024382724431153,98⟩,⟨156994365925067783295391712385,-347972968738414292514113771421,1090⟩,⟨-1155267432158,615544446096,1280⟩,⟨0,0,270080⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell13Block0 : fourCells 0 25106 13 0 = fast19Blocks13 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell13Block1 : fourCells 0 25106 13 1 = fast19Blocks13 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell13Block2 : fourCells 0 25106 13 2 = fast19Blocks13 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell13Block3 : fourCells 0 25106 13 3 = fast19Blocks13 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell13Block4 : fourCells 0 25106 13 4 = fast19Blocks13 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell13Block5 : fourCells 0 25106 13 5 = fast19Blocks13 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell13Block6 : fourCells 0 25106 13 6 = fast19Blocks13 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell13Block7 : fourCells 0 25106 13 7 = fast19Blocks13 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell13Block8 : fourCells 0 25106 13 8 = fast19Blocks13 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell13Block9 : fourCells 0 25106 13 9 = fast19Blocks13 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell13Block10 : fourCells 0 25106 13 10 = fast19Blocks13 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell13Block11 : fourCells 0 25106 13 11 = fast19Blocks13 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell13 : weightedShellBall 0 25106 13 = fast19Shells 13 := by
  apply shell_from_blocks 0 25106 13 fast19Blocks13 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast19Shell13Block0
  · exact fast19Shell13Block1
  · exact fast19Shell13Block2
  · exact fast19Shell13Block3
  · exact fast19Shell13Block4
  · exact fast19Shell13Block5
  · exact fast19Shell13Block6
  · exact fast19Shell13Block7
  · exact fast19Shell13Block8
  · exact fast19Shell13Block9
  · exact fast19Shell13Block10
  · exact fast19Shell13Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell14 : weightedShellBall 0 25106 14 = fast19Shells 14 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell15 : weightedShellBall 0 25106 15 = fast19Shells 15 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast19Blocks16 : Fin 12 → Ball := ![⟨4076193447215573032673257314240277522856728,2071051747445590475138290153454717245996065,114⟩,⟨-50651050389474288178952061387662,-94537948141603866774486523308880,115⟩,⟨737854485639007678031,-1905061558350923628282,2911⟩,⟨0,0,3371⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell16Block0 : fourCells 0 25106 16 0 = fast19Blocks16 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell16Block1 : fourCells 0 25106 16 1 = fast19Blocks16 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell16Block2 : fourCells 0 25106 16 2 = fast19Blocks16 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell16Block3 : fourCells 0 25106 16 3 = fast19Blocks16 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell16Block4 : fourCells 0 25106 16 4 = fast19Blocks16 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell16Block5 : fourCells 0 25106 16 5 = fast19Blocks16 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell16Block6 : fourCells 0 25106 16 6 = fast19Blocks16 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell16Block7 : fourCells 0 25106 16 7 = fast19Blocks16 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell16Block8 : fourCells 0 25106 16 8 = fast19Blocks16 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell16Block9 : fourCells 0 25106 16 9 = fast19Blocks16 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell16Block10 : fourCells 0 25106 16 10 = fast19Blocks16 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell16Block11 : fourCells 0 25106 16 11 = fast19Blocks16 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell16 : weightedShellBall 0 25106 16 = fast19Shells 16 := by
  apply shell_from_blocks 0 25106 16 fast19Blocks16 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast19Shell16Block0
  · exact fast19Shell16Block1
  · exact fast19Shell16Block2
  · exact fast19Shell16Block3
  · exact fast19Shell16Block4
  · exact fast19Shell16Block5
  · exact fast19Shell16Block6
  · exact fast19Shell16Block7
  · exact fast19Shell16Block8
  · exact fast19Shell16Block9
  · exact fast19Shell16Block10
  · exact fast19Shell16Block11

private def fast19Blocks17 : Fin 12 → Ball := ![⟨169469888950801221960301834019346300341446,80904158694826906056897801421094494564706,122⟩,⟨-444634125409254324206851932733,-795016166413231776557024351735,123⟩,⟨1252750716989501431,-3374493738158589267,4097⟩,⟨0,0,4731⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell17Block0 : fourCells 0 25106 17 0 = fast19Blocks17 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell17Block1 : fourCells 0 25106 17 1 = fast19Blocks17 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell17Block2 : fourCells 0 25106 17 2 = fast19Blocks17 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell17Block3 : fourCells 0 25106 17 3 = fast19Blocks17 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell17Block4 : fourCells 0 25106 17 4 = fast19Blocks17 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell17Block5 : fourCells 0 25106 17 5 = fast19Blocks17 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell17Block6 : fourCells 0 25106 17 6 = fast19Blocks17 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell17Block7 : fourCells 0 25106 17 7 = fast19Blocks17 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell17Block8 : fourCells 0 25106 17 8 = fast19Blocks17 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell17Block9 : fourCells 0 25106 17 9 = fast19Blocks17 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell17Block10 : fourCells 0 25106 17 10 = fast19Blocks17 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell17Block11 : fourCells 0 25106 17 11 = fast19Blocks17 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell17 : weightedShellBall 0 25106 17 = fast19Shells 17 := by
  apply shell_from_blocks 0 25106 17 fast19Blocks17 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast19Shell17Block0
  · exact fast19Shell17Block1
  · exact fast19Shell17Block2
  · exact fast19Shell17Block3
  · exact fast19Shell17Block4
  · exact fast19Shell17Block5
  · exact fast19Shell17Block6
  · exact fast19Shell17Block7
  · exact fast19Shell17Block8
  · exact fast19Shell17Block9
  · exact fast19Shell17Block10
  · exact fast19Shell17Block11

private def fast19Blocks18 : Fin 12 → Ball := ![⟨7047013395243942425164131175179465776978,3172843392039960247561400690016889024365,131⟩,⟨-3895930412396787505453602501,-6708316138169611440412830932,133⟩,⟨2138924471823474,-5991009209099636,5817⟩,⟨0,0,4964⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell18Block0 : fourCells 0 25106 18 0 = fast19Blocks18 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell18Block1 : fourCells 0 25106 18 1 = fast19Blocks18 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell18Block2 : fourCells 0 25106 18 2 = fast19Blocks18 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell18Block3 : fourCells 0 25106 18 3 = fast19Blocks18 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell18Block4 : fourCells 0 25106 18 4 = fast19Blocks18 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell18Block5 : fourCells 0 25106 18 5 = fast19Blocks18 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell18Block6 : fourCells 0 25106 18 6 = fast19Blocks18 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell18Block7 : fourCells 0 25106 18 7 = fast19Blocks18 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell18Block8 : fourCells 0 25106 18 8 = fast19Blocks18 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell18Block9 : fourCells 0 25106 18 9 = fast19Blocks18 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell18Block10 : fourCells 0 25106 18 10 = fast19Blocks18 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell18Block11 : fourCells 0 25106 18 11 = fast19Blocks18 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell18 : weightedShellBall 0 25106 18 = fast19Shells 18 := by
  apply shell_from_blocks 0 25106 18 fast19Blocks18 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast19Shell18Block0
  · exact fast19Shell18Block1
  · exact fast19Shell18Block2
  · exact fast19Shell18Block3
  · exact fast19Shell18Block4
  · exact fast19Shell18Block5
  · exact fast19Shell18Block6
  · exact fast19Shell18Block7
  · exact fast19Shell18Block8
  · exact fast19Shell18Block9
  · exact fast19Shell18Block10
  · exact fast19Shell18Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell19 : weightedShellBall 0 25106 19 = fast19Shells 19 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast19Blocks20 : Fin 12 → Ball := ![⟨12202017894913226432794231522639867514,4933526335615763921869543538707094748,157⟩,⟨-298170370073481775137294,-481975963950841641419527,158⟩,⟨6327656983,-19002410669,11932⟩,⟨0,0,3117⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell20Block0 : fourCells 0 25106 20 0 = fast19Blocks20 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell20Block1 : fourCells 0 25106 20 1 = fast19Blocks20 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell20Block2 : fourCells 0 25106 20 2 = fast19Blocks20 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell20Block3 : fourCells 0 25106 20 3 = fast19Blocks20 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell20Block4 : fourCells 0 25106 20 4 = fast19Blocks20 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell20Block5 : fourCells 0 25106 20 5 = fast19Blocks20 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell20Block6 : fourCells 0 25106 20 6 = fast19Blocks20 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell20Block7 : fourCells 0 25106 20 7 = fast19Blocks20 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell20Block8 : fourCells 0 25106 20 8 = fast19Blocks20 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell20Block9 : fourCells 0 25106 20 9 = fast19Blocks20 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell20Block10 : fourCells 0 25106 20 10 = fast19Blocks20 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell20Block11 : fourCells 0 25106 20 11 = fast19Blocks20 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell20 : weightedShellBall 0 25106 20 = fast19Shells 20 := by
  apply shell_from_blocks 0 25106 20 fast19Blocks20 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast19Shell20Block0
  · exact fast19Shell20Block1
  · exact fast19Shell20Block2
  · exact fast19Shell20Block3
  · exact fast19Shell20Block4
  · exact fast19Shell20Block5
  · exact fast19Shell20Block6
  · exact fast19Shell20Block7
  · exact fast19Shell20Block8
  · exact fast19Shell20Block9
  · exact fast19Shell20Block10
  · exact fast19Shell20Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell21 : weightedShellBall 0 25106 21 = fast19Shells 21 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell22 : weightedShellBall 0 25106 22 = fast19Shells 22 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell23 : weightedShellBall 0 25106 23 = fast19Shells 23 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell24 : weightedShellBall 0 25106 24 = fast19Shells 24 := by decide +kernel

private def fast19Blocks25 : Fin 12 → Ball := ![⟨1541531322225478396333941408915,496914983749864076240892802577,276⟩,⟨-15219999681685,-22009401782619,275⟩,⟨0,0,57715⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell25Block0 : fourCells 0 25106 25 0 = fast19Blocks25 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell25Block1 : fourCells 0 25106 25 1 = fast19Blocks25 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell25Block2 : fourCells 0 25106 25 2 = fast19Blocks25 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell25Block3 : fourCells 0 25106 25 3 = fast19Blocks25 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell25Block4 : fourCells 0 25106 25 4 = fast19Blocks25 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell25Block5 : fourCells 0 25106 25 5 = fast19Blocks25 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell25Block6 : fourCells 0 25106 25 6 = fast19Blocks25 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell25Block7 : fourCells 0 25106 25 7 = fast19Blocks25 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell25Block8 : fourCells 0 25106 25 8 = fast19Blocks25 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell25Block9 : fourCells 0 25106 25 9 = fast19Blocks25 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell25Block10 : fourCells 0 25106 25 10 = fast19Blocks25 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell25Block11 : fourCells 0 25106 25 11 = fast19Blocks25 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell25 : weightedShellBall 0 25106 25 = fast19Shells 25 := by
  apply shell_from_blocks 0 25106 25 fast19Blocks25 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast19Shell25Block0
  · exact fast19Shell25Block1
  · exact fast19Shell25Block2
  · exact fast19Shell25Block3
  · exact fast19Shell25Block4
  · exact fast19Shell25Block5
  · exact fast19Shell25Block6
  · exact fast19Shell25Block7
  · exact fast19Shell25Block8
  · exact fast19Shell25Block9
  · exact fast19Shell25Block10
  · exact fast19Shell25Block11

private def fast19Blocks26 : Fin 12 → Ball := ![⟨64461654118960525123310307547,19970808891322730497940400943,314⟩,⟨-133122627681,-189278689783,313⟩,⟨0,0,54516⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell26Block0 : fourCells 0 25106 26 0 = fast19Blocks26 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell26Block1 : fourCells 0 25106 26 1 = fast19Blocks26 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell26Block2 : fourCells 0 25106 26 2 = fast19Blocks26 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell26Block3 : fourCells 0 25106 26 3 = fast19Blocks26 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell26Block4 : fourCells 0 25106 26 4 = fast19Blocks26 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell26Block5 : fourCells 0 25106 26 5 = fast19Blocks26 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell26Block6 : fourCells 0 25106 26 6 = fast19Blocks26 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell26Block7 : fourCells 0 25106 26 7 = fast19Blocks26 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell26Block8 : fourCells 0 25106 26 8 = fast19Blocks26 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell26Block9 : fourCells 0 25106 26 9 = fast19Blocks26 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell26Block10 : fourCells 0 25106 26 10 = fast19Blocks26 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell26Block11 : fourCells 0 25106 26 11 = fast19Blocks26 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell26 : weightedShellBall 0 25106 26 = fast19Shells 26 := by
  apply shell_from_blocks 0 25106 26 fast19Blocks26 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast19Shell26Block0
  · exact fast19Shell26Block1
  · exact fast19Shell26Block2
  · exact fast19Shell26Block3
  · exact fast19Shell26Block4
  · exact fast19Shell26Block5
  · exact fast19Shell26Block6
  · exact fast19Shell26Block7
  · exact fast19Shell26Block8
  · exact fast19Shell26Block9
  · exact fast19Shell26Block10
  · exact fast19Shell26Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell27 : weightedShellBall 0 25106 27 = fast19Shells 27 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell28 : weightedShellBall 0 25106 28 = fast19Shells 28 := by decide +kernel

private def fast19Blocks29 : Fin 12 → Ball := ![⟨4735875838957566405140727,1313946524906510665453274,482⟩,⟨-89282,-121536,478⟩,⟨0,0,82447⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell29Block0 : fourCells 0 25106 29 0 = fast19Blocks29 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell29Block1 : fourCells 0 25106 29 1 = fast19Blocks29 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell29Block2 : fourCells 0 25106 29 2 = fast19Blocks29 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell29Block3 : fourCells 0 25106 29 3 = fast19Blocks29 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell29Block4 : fourCells 0 25106 29 4 = fast19Blocks29 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell29Block5 : fourCells 0 25106 29 5 = fast19Blocks29 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell29Block6 : fourCells 0 25106 29 6 = fast19Blocks29 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell29Block7 : fourCells 0 25106 29 7 = fast19Blocks29 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell29Block8 : fourCells 0 25106 29 8 = fast19Blocks29 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell29Block9 : fourCells 0 25106 29 9 = fast19Blocks29 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell29Block10 : fourCells 0 25106 29 10 = fast19Blocks29 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell29Block11 : fourCells 0 25106 29 11 = fast19Blocks29 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell29 : weightedShellBall 0 25106 29 = fast19Shells 29 := by
  apply shell_from_blocks 0 25106 29 fast19Blocks29 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast19Shell29Block0
  · exact fast19Shell29Block1
  · exact fast19Shell29Block2
  · exact fast19Shell29Block3
  · exact fast19Shell29Block4
  · exact fast19Shell29Block5
  · exact fast19Shell29Block6
  · exact fast19Shell29Block7
  · exact fast19Shell29Block8
  · exact fast19Shell29Block9
  · exact fast19Shell29Block10
  · exact fast19Shell29Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell30 : weightedShellBall 0 25106 30 = fast19Shells 30 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell31 : weightedShellBall 0 25106 31 = fast19Shells 31 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast19Blocks32 : Fin 12 → Ball := ![⟨350263991383496233803,87993811211236720680,771⟩,⟨0,0,758⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell32Block0 : fourCells 0 25106 32 0 = fast19Blocks32 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell32Block1 : fourCells 0 25106 32 1 = fast19Blocks32 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell32Block2 : fourCells 0 25106 32 2 = fast19Blocks32 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell32Block3 : fourCells 0 25106 32 3 = fast19Blocks32 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell32Block4 : fourCells 0 25106 32 4 = fast19Blocks32 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell32Block5 : fourCells 0 25106 32 5 = fast19Blocks32 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell32Block6 : fourCells 0 25106 32 6 = fast19Blocks32 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell32Block7 : fourCells 0 25106 32 7 = fast19Blocks32 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell32Block8 : fourCells 0 25106 32 8 = fast19Blocks32 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell32Block9 : fourCells 0 25106 32 9 = fast19Blocks32 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell32Block10 : fourCells 0 25106 32 10 = fast19Blocks32 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell32Block11 : fourCells 0 25106 32 11 = fast19Blocks32 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell32 : weightedShellBall 0 25106 32 = fast19Shells 32 := by
  apply shell_from_blocks 0 25106 32 fast19Blocks32 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast19Shell32Block0
  · exact fast19Shell32Block1
  · exact fast19Shell32Block2
  · exact fast19Shell32Block3
  · exact fast19Shell32Block4
  · exact fast19Shell32Block5
  · exact fast19Shell32Block6
  · exact fast19Shell32Block7
  · exact fast19Shell32Block8
  · exact fast19Shell32Block9
  · exact fast19Shell32Block10
  · exact fast19Shell32Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell33 : weightedShellBall 0 25106 33 = fast19Shells 33 := by decide +kernel

private def fast19Blocks34 : Fin 12 → Ball := ![⟨619253308165583079,146351806256004623,1070⟩,⟨0,0,1042⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell34Block0 : fourCells 0 25106 34 0 = fast19Blocks34 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell34Block1 : fourCells 0 25106 34 1 = fast19Blocks34 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell34Block2 : fourCells 0 25106 34 2 = fast19Blocks34 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell34Block3 : fourCells 0 25106 34 3 = fast19Blocks34 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell34Block4 : fourCells 0 25106 34 4 = fast19Blocks34 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell34Block5 : fourCells 0 25106 34 5 = fast19Blocks34 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell34Block6 : fourCells 0 25106 34 6 = fast19Blocks34 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell34Block7 : fourCells 0 25106 34 7 = fast19Blocks34 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell34Block8 : fourCells 0 25106 34 8 = fast19Blocks34 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell34Block9 : fourCells 0 25106 34 9 = fast19Blocks34 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell34Block10 : fourCells 0 25106 34 10 = fast19Blocks34 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell34Block11 : fourCells 0 25106 34 11 = fast19Blocks34 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell34 : weightedShellBall 0 25106 34 = fast19Shells 34 := by
  apply shell_from_blocks 0 25106 34 fast19Blocks34 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast19Shell34Block0
  · exact fast19Shell34Block1
  · exact fast19Shell34Block2
  · exact fast19Shell34Block3
  · exact fast19Shell34Block4
  · exact fast19Shell34Block5
  · exact fast19Shell34Block6
  · exact fast19Shell34Block7
  · exact fast19Shell34Block8
  · exact fast19Shell34Block9
  · exact fast19Shell34Block10
  · exact fast19Shell34Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell35 : weightedShellBall 0 25106 35 = fast19Shells 35 := by decide +kernel

private def fast19Blocks36 : Fin 12 → Ball := ![⟨1097556611428564,244885990717039,1496⟩,⟨0,0,1074⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell36Block0 : fourCells 0 25106 36 0 = fast19Blocks36 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell36Block1 : fourCells 0 25106 36 1 = fast19Blocks36 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell36Block2 : fourCells 0 25106 36 2 = fast19Blocks36 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell36Block3 : fourCells 0 25106 36 3 = fast19Blocks36 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell36Block4 : fourCells 0 25106 36 4 = fast19Blocks36 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell36Block5 : fourCells 0 25106 36 5 = fast19Blocks36 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell36Block6 : fourCells 0 25106 36 6 = fast19Blocks36 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell36Block7 : fourCells 0 25106 36 7 = fast19Blocks36 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell36Block8 : fourCells 0 25106 36 8 = fast19Blocks36 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell36Block9 : fourCells 0 25106 36 9 = fast19Blocks36 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell36Block10 : fourCells 0 25106 36 10 = fast19Blocks36 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell36Block11 : fourCells 0 25106 36 11 = fast19Blocks36 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell36 : weightedShellBall 0 25106 36 = fast19Shells 36 := by
  apply shell_from_blocks 0 25106 36 fast19Blocks36 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast19Shell36Block0
  · exact fast19Shell36Block1
  · exact fast19Shell36Block2
  · exact fast19Shell36Block3
  · exact fast19Shell36Block4
  · exact fast19Shell36Block5
  · exact fast19Shell36Block6
  · exact fast19Shell36Block7
  · exact fast19Shell36Block8
  · exact fast19Shell36Block9
  · exact fast19Shell36Block10
  · exact fast19Shell36Block11

private def fast19Blocks37 : Fin 12 → Ball := ![⟨46247561728389,10038087483497,1783⟩,⟨0,0,819⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell37Block0 : fourCells 0 25106 37 0 = fast19Blocks37 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell37Block1 : fourCells 0 25106 37 1 = fast19Blocks37 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell37Block2 : fourCells 0 25106 37 2 = fast19Blocks37 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell37Block3 : fourCells 0 25106 37 3 = fast19Blocks37 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell37Block4 : fourCells 0 25106 37 4 = fast19Blocks37 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell37Block5 : fourCells 0 25106 37 5 = fast19Blocks37 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell37Block6 : fourCells 0 25106 37 6 = fast19Blocks37 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell37Block7 : fourCells 0 25106 37 7 = fast19Blocks37 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell37Block8 : fourCells 0 25106 37 8 = fast19Blocks37 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell37Block9 : fourCells 0 25106 37 9 = fast19Blocks37 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell37Block10 : fourCells 0 25106 37 10 = fast19Blocks37 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell37Block11 : fourCells 0 25106 37 11 = fast19Blocks37 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell37 : weightedShellBall 0 25106 37 = fast19Shells 37 := by
  apply shell_from_blocks 0 25106 37 fast19Blocks37 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast19Shell37Block0
  · exact fast19Shell37Block1
  · exact fast19Shell37Block2
  · exact fast19Shell37Block3
  · exact fast19Shell37Block4
  · exact fast19Shell37Block5
  · exact fast19Shell37Block6
  · exact fast19Shell37Block7
  · exact fast19Shell37Block8
  · exact fast19Shell37Block9
  · exact fast19Shell37Block10
  · exact fast19Shell37Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell38 : weightedShellBall 0 25106 38 = fast19Shells 38 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell39 : weightedShellBall 0 25106 39 = fast19Shells 39 := by decide +kernel

private def fast19Blocks40 : Fin 12 → Ball := ![⟨3471318181,696626972,3017⟩,⟨0,0,631⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell40Block0 : fourCells 0 25106 40 0 = fast19Blocks40 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell40Block1 : fourCells 0 25106 40 1 = fast19Blocks40 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell40Block2 : fourCells 0 25106 40 2 = fast19Blocks40 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell40Block3 : fourCells 0 25106 40 3 = fast19Blocks40 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell40Block4 : fourCells 0 25106 40 4 = fast19Blocks40 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell40Block5 : fourCells 0 25106 40 5 = fast19Blocks40 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell40Block6 : fourCells 0 25106 40 6 = fast19Blocks40 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell40Block7 : fourCells 0 25106 40 7 = fast19Blocks40 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell40Block8 : fourCells 0 25106 40 8 = fast19Blocks40 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell40Block9 : fourCells 0 25106 40 9 = fast19Blocks40 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell40Block10 : fourCells 0 25106 40 10 = fast19Blocks40 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell40Block11 : fourCells 0 25106 40 11 = fast19Blocks40 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell40 : weightedShellBall 0 25106 40 = fast19Shells 40 := by
  apply shell_from_blocks 0 25106 40 fast19Blocks40 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast19Shell40Block0
  · exact fast19Shell40Block1
  · exact fast19Shell40Block2
  · exact fast19Shell40Block3
  · exact fast19Shell40Block4
  · exact fast19Shell40Block5
  · exact fast19Shell40Block6
  · exact fast19Shell40Block7
  · exact fast19Shell40Block8
  · exact fast19Shell40Block9
  · exact fast19Shell40Block10
  · exact fast19Shell40Block11

private def fast19Blocks41 : Fin 12 → Ball := ![⟨146579817,28694483,3615⟩,⟨0,0,1117⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell41Block0 : fourCells 0 25106 41 0 = fast19Blocks41 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell41Block1 : fourCells 0 25106 41 1 = fast19Blocks41 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell41Block2 : fourCells 0 25106 41 2 = fast19Blocks41 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell41Block3 : fourCells 0 25106 41 3 = fast19Blocks41 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell41Block4 : fourCells 0 25106 41 4 = fast19Blocks41 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell41Block5 : fourCells 0 25106 41 5 = fast19Blocks41 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell41Block6 : fourCells 0 25106 41 6 = fast19Blocks41 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell41Block7 : fourCells 0 25106 41 7 = fast19Blocks41 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell41Block8 : fourCells 0 25106 41 8 = fast19Blocks41 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell41Block9 : fourCells 0 25106 41 9 = fast19Blocks41 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell41Block10 : fourCells 0 25106 41 10 = fast19Blocks41 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell41Block11 : fourCells 0 25106 41 11 = fast19Blocks41 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell41 : weightedShellBall 0 25106 41 = fast19Shells 41 := by
  apply shell_from_blocks 0 25106 41 fast19Blocks41 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast19Shell41Block0
  · exact fast19Shell41Block1
  · exact fast19Shell41Block2
  · exact fast19Shell41Block3
  · exact fast19Shell41Block4
  · exact fast19Shell41Block5
  · exact fast19Shell41Block6
  · exact fast19Shell41Block7
  · exact fast19Shell41Block8
  · exact fast19Shell41Block9
  · exact fast19Shell41Block10
  · exact fast19Shell41Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell42 : weightedShellBall 0 25106 42 = fast19Shells 42 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell43 : weightedShellBall 0 25106 43 = fast19Shells 43 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell44 : weightedShellBall 0 25106 44 = fast19Shells 44 := by decide +kernel

private def fast19Blocks45 : Fin 12 → Ball := ![⟨388,85,7465⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell45Block0 : fourCells 0 25106 45 0 = fast19Blocks45 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell45Block1 : fourCells 0 25106 45 1 = fast19Blocks45 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell45Block2 : fourCells 0 25106 45 2 = fast19Blocks45 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell45Block3 : fourCells 0 25106 45 3 = fast19Blocks45 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell45Block4 : fourCells 0 25106 45 4 = fast19Blocks45 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell45Block5 : fourCells 0 25106 45 5 = fast19Blocks45 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell45Block6 : fourCells 0 25106 45 6 = fast19Blocks45 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell45Block7 : fourCells 0 25106 45 7 = fast19Blocks45 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell45Block8 : fourCells 0 25106 45 8 = fast19Blocks45 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell45Block9 : fourCells 0 25106 45 9 = fast19Blocks45 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell45Block10 : fourCells 0 25106 45 10 = fast19Blocks45 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell45Block11 : fourCells 0 25106 45 11 = fast19Blocks45 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell45 : weightedShellBall 0 25106 45 = fast19Shells 45 := by
  apply shell_from_blocks 0 25106 45 fast19Blocks45 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast19Shell45Block0
  · exact fast19Shell45Block1
  · exact fast19Shell45Block2
  · exact fast19Shell45Block3
  · exact fast19Shell45Block4
  · exact fast19Shell45Block5
  · exact fast19Shell45Block6
  · exact fast19Shell45Block7
  · exact fast19Shell45Block8
  · exact fast19Shell45Block9
  · exact fast19Shell45Block10
  · exact fast19Shell45Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell46 : weightedShellBall 0 25106 46 = fast19Shells 46 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell47 : weightedShellBall 0 25106 47 = fast19Shells 47 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell48 : weightedShellBall 0 25106 48 = fast19Shells 48 := by decide +kernel

private def fast19Blocks49 : Fin 12 → Ball := ![⟨0,0,12956⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell49Block0 : fourCells 0 25106 49 0 = fast19Blocks49 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell49Block1 : fourCells 0 25106 49 1 = fast19Blocks49 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell49Block2 : fourCells 0 25106 49 2 = fast19Blocks49 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell49Block3 : fourCells 0 25106 49 3 = fast19Blocks49 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell49Block4 : fourCells 0 25106 49 4 = fast19Blocks49 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell49Block5 : fourCells 0 25106 49 5 = fast19Blocks49 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell49Block6 : fourCells 0 25106 49 6 = fast19Blocks49 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell49Block7 : fourCells 0 25106 49 7 = fast19Blocks49 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell49Block8 : fourCells 0 25106 49 8 = fast19Blocks49 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell49Block9 : fourCells 0 25106 49 9 = fast19Blocks49 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell49Block10 : fourCells 0 25106 49 10 = fast19Blocks49 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell49Block11 : fourCells 0 25106 49 11 = fast19Blocks49 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell49 : weightedShellBall 0 25106 49 = fast19Shells 49 := by
  apply shell_from_blocks 0 25106 49 fast19Blocks49 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast19Shell49Block0
  · exact fast19Shell49Block1
  · exact fast19Shell49Block2
  · exact fast19Shell49Block3
  · exact fast19Shell49Block4
  · exact fast19Shell49Block5
  · exact fast19Shell49Block6
  · exact fast19Shell49Block7
  · exact fast19Shell49Block8
  · exact fast19Shell49Block9
  · exact fast19Shell49Block10
  · exact fast19Shell49Block11


end A263979EndpointRuntime
namespace A263979EndpointRuntime



private def fast19Blocks50 : Fin 12 → Ball := ![⟨0,0,14610⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell50Block0 : fourCells 0 25106 50 0 = fast19Blocks50 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell50Block1 : fourCells 0 25106 50 1 = fast19Blocks50 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell50Block2 : fourCells 0 25106 50 2 = fast19Blocks50 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell50Block3 : fourCells 0 25106 50 3 = fast19Blocks50 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell50Block4 : fourCells 0 25106 50 4 = fast19Blocks50 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell50Block5 : fourCells 0 25106 50 5 = fast19Blocks50 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell50Block6 : fourCells 0 25106 50 6 = fast19Blocks50 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell50Block7 : fourCells 0 25106 50 7 = fast19Blocks50 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell50Block8 : fourCells 0 25106 50 8 = fast19Blocks50 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell50Block9 : fourCells 0 25106 50 9 = fast19Blocks50 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell50Block10 : fourCells 0 25106 50 10 = fast19Blocks50 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell50Block11 : fourCells 0 25106 50 11 = fast19Blocks50 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell50 : weightedShellBall 0 25106 50 = fast19Shells 50 := by
  apply shell_from_blocks 0 25106 50 fast19Blocks50 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast19Shell50Block0
  · exact fast19Shell50Block1
  · exact fast19Shell50Block2
  · exact fast19Shell50Block3
  · exact fast19Shell50Block4
  · exact fast19Shell50Block5
  · exact fast19Shell50Block6
  · exact fast19Shell50Block7
  · exact fast19Shell50Block8
  · exact fast19Shell50Block9
  · exact fast19Shell50Block10
  · exact fast19Shell50Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell51 : weightedShellBall 0 25106 51 = fast19Shells 51 := by decide +kernel

private def fast19Blocks52 : Fin 12 → Ball := ![⟨0,0,14210⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell52Block0 : fourCells 0 25106 52 0 = fast19Blocks52 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell52Block1 : fourCells 0 25106 52 1 = fast19Blocks52 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell52Block2 : fourCells 0 25106 52 2 = fast19Blocks52 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell52Block3 : fourCells 0 25106 52 3 = fast19Blocks52 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell52Block4 : fourCells 0 25106 52 4 = fast19Blocks52 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell52Block5 : fourCells 0 25106 52 5 = fast19Blocks52 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell52Block6 : fourCells 0 25106 52 6 = fast19Blocks52 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell52Block7 : fourCells 0 25106 52 7 = fast19Blocks52 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell52Block8 : fourCells 0 25106 52 8 = fast19Blocks52 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell52Block9 : fourCells 0 25106 52 9 = fast19Blocks52 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell52Block10 : fourCells 0 25106 52 10 = fast19Blocks52 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell52Block11 : fourCells 0 25106 52 11 = fast19Blocks52 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell52 : weightedShellBall 0 25106 52 = fast19Shells 52 := by
  apply shell_from_blocks 0 25106 52 fast19Blocks52 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast19Shell52Block0
  · exact fast19Shell52Block1
  · exact fast19Shell52Block2
  · exact fast19Shell52Block3
  · exact fast19Shell52Block4
  · exact fast19Shell52Block5
  · exact fast19Shell52Block6
  · exact fast19Shell52Block7
  · exact fast19Shell52Block8
  · exact fast19Shell52Block9
  · exact fast19Shell52Block10
  · exact fast19Shell52Block11

private def fast19Blocks53 : Fin 12 → Ball := ![⟨0,0,17181⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell53Block0 : fourCells 0 25106 53 0 = fast19Blocks53 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell53Block1 : fourCells 0 25106 53 1 = fast19Blocks53 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell53Block2 : fourCells 0 25106 53 2 = fast19Blocks53 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell53Block3 : fourCells 0 25106 53 3 = fast19Blocks53 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell53Block4 : fourCells 0 25106 53 4 = fast19Blocks53 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell53Block5 : fourCells 0 25106 53 5 = fast19Blocks53 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell53Block6 : fourCells 0 25106 53 6 = fast19Blocks53 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell53Block7 : fourCells 0 25106 53 7 = fast19Blocks53 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell53Block8 : fourCells 0 25106 53 8 = fast19Blocks53 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell53Block9 : fourCells 0 25106 53 9 = fast19Blocks53 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell53Block10 : fourCells 0 25106 53 10 = fast19Blocks53 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell53Block11 : fourCells 0 25106 53 11 = fast19Blocks53 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell53 : weightedShellBall 0 25106 53 = fast19Shells 53 := by
  apply shell_from_blocks 0 25106 53 fast19Blocks53 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast19Shell53Block0
  · exact fast19Shell53Block1
  · exact fast19Shell53Block2
  · exact fast19Shell53Block3
  · exact fast19Shell53Block4
  · exact fast19Shell53Block5
  · exact fast19Shell53Block6
  · exact fast19Shell53Block7
  · exact fast19Shell53Block8
  · exact fast19Shell53Block9
  · exact fast19Shell53Block10
  · exact fast19Shell53Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell54 : weightedShellBall 0 25106 54 = fast19Shells 54 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell55 : weightedShellBall 0 25106 55 = fast19Shells 55 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell56 : weightedShellBall 0 25106 56 = fast19Shells 56 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell57 : weightedShellBall 0 25106 57 = fast19Shells 57 := by decide +kernel

private def fast19Blocks58 : Fin 12 → Ball := ![⟨0,0,21522⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell58Block0 : fourCells 0 25106 58 0 = fast19Blocks58 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell58Block1 : fourCells 0 25106 58 1 = fast19Blocks58 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell58Block2 : fourCells 0 25106 58 2 = fast19Blocks58 2 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell58Block3 : fourCells 0 25106 58 3 = fast19Blocks58 3 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell58Block4 : fourCells 0 25106 58 4 = fast19Blocks58 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell58Block5 : fourCells 0 25106 58 5 = fast19Blocks58 5 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell58Block6 : fourCells 0 25106 58 6 = fast19Blocks58 6 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell58Block7 : fourCells 0 25106 58 7 = fast19Blocks58 7 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell58Block8 : fourCells 0 25106 58 8 = fast19Blocks58 8 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell58Block9 : fourCells 0 25106 58 9 = fast19Blocks58 9 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell58Block10 : fourCells 0 25106 58 10 = fast19Blocks58 10 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell58Block11 : fourCells 0 25106 58 11 = fast19Blocks58 11 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell58 : weightedShellBall 0 25106 58 = fast19Shells 58 := by
  apply shell_from_blocks 0 25106 58 fast19Blocks58 _ _ (by decide +kernel) (by decide +kernel)
  intro b
  fin_cases b
  · exact fast19Shell58Block0
  · exact fast19Shell58Block1
  · exact fast19Shell58Block2
  · exact fast19Shell58Block3
  · exact fast19Shell58Block4
  · exact fast19Shell58Block5
  · exact fast19Shell58Block6
  · exact fast19Shell58Block7
  · exact fast19Shell58Block8
  · exact fast19Shell58Block9
  · exact fast19Shell58Block10
  · exact fast19Shell58Block11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell59 : weightedShellBall 0 25106 59 = fast19Shells 59 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shell60 : weightedShellBall 0 25106 60 = fast19Shells 60 := by decide +kernel


end A263979EndpointRuntime
namespace A263979EndpointRuntime



set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private abbrev fast19Shells_correct : ∀ n : Fin 61, weightedShellBall 0 25106 n.val = fast19Shells n := by
  intro n
  fin_cases n
  · exact fast19Shell0
  · exact fast19Shell1
  · exact fast19Shell2
  · exact fast19Shell3
  · exact fast19Shell4
  · exact fast19Shell5
  · exact fast19Shell6
  · exact fast19Shell7
  · exact fast19Shell8
  · exact fast19Shell9
  · exact fast19Shell10
  · exact fast19Shell11
  · exact fast19Shell12
  · exact fast19Shell13
  · exact fast19Shell14
  · exact fast19Shell15
  · exact fast19Shell16
  · exact fast19Shell17
  · exact fast19Shell18
  · exact fast19Shell19
  · exact fast19Shell20
  · exact fast19Shell21
  · exact fast19Shell22
  · exact fast19Shell23
  · exact fast19Shell24
  · exact fast19Shell25
  · exact fast19Shell26
  · exact fast19Shell27
  · exact fast19Shell28
  · exact fast19Shell29
  · exact fast19Shell30
  · exact fast19Shell31
  · exact fast19Shell32
  · exact fast19Shell33
  · exact fast19Shell34
  · exact fast19Shell35
  · exact fast19Shell36
  · exact fast19Shell37
  · exact fast19Shell38
  · exact fast19Shell39
  · exact fast19Shell40
  · exact fast19Shell41
  · exact fast19Shell42
  · exact fast19Shell43
  · exact fast19Shell44
  · exact fast19Shell45
  · exact fast19Shell46
  · exact fast19Shell47
  · exact fast19Shell48
  · exact fast19Shell49
  · exact fast19Shell50
  · exact fast19Shell51
  · exact fast19Shell52
  · exact fast19Shell53
  · exact fast19Shell54
  · exact fast19Shell55
  · exact fast19Shell56
  · exact fast19Shell57
  · exact fast19Shell58
  · exact fast19Shell59
  · exact fast19Shell60

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private def endpointCert19 : endpointGuard 0 9 true := by
  have h := endpointSum_eq_table 0 25106 fast19Shells fast19Shells_correct
  unfold endpointGuard
  rw [show endpointMilli 0 9 true = 25106 by decide, h]
  decide +kernel

end A263979EndpointRuntime
theorem OMA.solution : OMA.R_oeis_a263979_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro i hbounds
  have h (b : Bool) : A263979Quadrature.endpointGuard 0 i b := by
    apply (A263979EndpointRuntime.endpointGuard_agrees 0 i b).mp
    have ih : i=8 ∨ i=9 := by
      have e : i.val = 8 ∨ i.val = 9 := by omega
      rcases e with e|e
      · exact Or.inl (Fin.ext e)
      · exact Or.inr (Fin.ext e)
    rcases ih with rfl|rfl <;> cases b
    · exact A263979EndpointRuntime.endpointCert16
    · exact A263979EndpointRuntime.endpointCert17
    · exact A263979EndpointRuntime.endpointCert18
    · exact A263979EndpointRuntime.endpointCert19
  simpa [A263979Hecke.thetaUpper,A263979Hecke.harmonicTheta,
    A263979Hecke.thetaGeneratorTerm,A263979Known.left,A263979Known.right,
    A263979Known.upperMillis] using A263979Quadrature.sign_at 0 i h
