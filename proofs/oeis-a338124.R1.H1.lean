import OMAReductions.R_oeis_a338124_R1
import Mathlib
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Squarefree
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic


/- A338124. Subdivision of the ray traces gives the edge count from the
proper pair and triple crossings. Pair crossings are counted by lattice
triangles. Triple crossings satisfy a six-term relation between roots of
unity. The final coordinate homeomorphism identifies the geometric count
with the real coordinate pairs in the merged statement. Credit: @rongou. -/


/-!
# A338124: Edges formed by rays from three equally spaced points

Source: https://oeis.org/A338124, Lars Blomberg (CC BY-SA 4.0).
Drawing convention: https://oeis.org/A338122.
Credit: @rongou

The first ray from each vertex of an equilateral triangle points away from the
center. A ray stops upon reaching either of the other two starting points.
For the illustrated arrangements the outer polygon joins the unbounded rays
beyond all their intersections. Each unbounded edge contributes one polygon
side. The published initial values 3 and 9 count just the ray edges.
-/
namespace ThreeRays.Model

/-- Rotation by one of k equal angular steps about zero in the complex plane. -/
noncomputable def turn (j k : ℕ) : ℂ :=
  Complex.exp (((2 * Real.pi * (j : ℝ) / (k : ℝ) : ℝ) : ℂ) * Complex.I)

noncomputable def origin (s : Fin 3) : ℂ := turn s.val 3

abbrev Ray (n : ℕ) := Fin 3 × Fin n

noncomputable def direction {n : ℕ} (r : Ray n) : ℂ := origin r.1 * turn r.2.val n

noncomputable def point {n : ℕ} (r : Ray n) (t : ℝ) : ℂ :=
  origin r.1 + (t : ℂ) * direction r

/-- Another starting point stops the ray only after that point has been included. -/
def trace {n : ℕ} (r : Ray n) : Set ℂ :=
  {z | ∃ t : ℝ, 0 ≤ t ∧ z = point r t ∧
    ∀ (v : Fin 3) (u : ℝ), v ≠ r.1 → 0 < u → u < t → point r u ≠ origin v}

def drawing (n : ℕ) : Set ℂ := {z | ∃ r : Ray n, z ∈ trace r}

def vertex (n : ℕ) : Set ℂ :=
  Set.range origin ∪ {z | ∃ r s : Ray n, z ∈ trace r ∧ z ∈ trace s ∧
    (direction r).re * (direction s).im ≠ (direction r).im * (direction s).re}

def reachesBoundary {n : ℕ} (r : Ray n) : Prop :=
  ∀ (v : Fin 3) (t : ℝ), v ≠ r.1 → 0 < t → point r t ≠ origin v

/-- Removing all vertices leaves one connected component for each distinct ray edge,
including shared segments and half-infinite edges. The clipping polygon has one
side for each ray that reaches its boundary. -/
noncomputable def edgeCount (n : ℕ) : ℕ :=
  Nat.card (ConnectedComponents ↥(drawing n \ vertex n)) +
    if 3 ≤ n then Nat.card {r : Ray n // reachesBoundary r} else 0

/-- The numerator and denominator in Blomberg's residue table. -/
def quadraticRow (n : ℕ) : ℤ × ℤ :=
  let x : ℤ := n
  match n % 12 with
  | 1 | 5 => (6*x^2 + 21*x - 3, 4)
  | 2 | 10 => (3*x^2 + 3*x + 12, 2)
  | 3 => (6*x^2 + 9*x + 15, 4)
  | 6 => (3*x^2 - 6*x + 48, 2)
  | 7 => (6*x^2 + 21*x + 39, 4)
  | 9 => (6*x^2 + 9*x + 33, 4)
  | 11 => (6*x^2 + 21*x - 9, 4)
  | 4 | 8 =>
    match n % 24 with
    | 4 | 20 => (3*x^2 - 6*x + 48, 2)
    | _ => (3*x^2 - 6*x + 84, 2)
  | _ =>
    match n % 120 with
    | 0 => (3*x^2 - 33*x - 12, 2)
    | 12 | 36 | 84 | 108 => (3*x^2 - 33*x + 240, 2)
    | 60 => (3*x^2 - 33*x - 48, 2)
    | _ => (3*x^2 - 33*x + 276, 2)

def prediction : Prop :=
    (∀ n : ℕ, 78 < n →
      edgeCount n + edgeCount (n-4) + edgeCount (n-72) + edgeCount (n-76) =
      4320 + edgeCount (n-12) + edgeCount (n-16) + edgeCount (n-60) + edgeCount (n-64)) ∧
    (∀ n : ℕ, 3 ≤ n → n ≤ 800 →
      (quadraticRow n).2 * (edgeCount n : ℤ) = (quadraticRow n).1)

end ThreeRays.Model


namespace ThreeRays
open ThreeRays.Model
open Real

lemma turn_add (a b k : ℕ) : turn (a+b) k = turn a k * turn b k := by
  unfold turn
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma turn_norm (j k : ℕ) : ‖turn j k‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma turn_zero (k : ℕ) : turn 0 k = 1 := by simp [turn]

lemma full_turn {k : ℕ} (hk : k ≠ 0) : turn k k = 1 := by
  have ck : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  unfold turn
  rw [show 2*π*(k:ℝ)/(k:ℝ)=2*π by field_simp]
  push_cast
  exact Complex.exp_two_pi_mul_I

lemma turn_mod_three (j : ℕ) : turn (j%3) 3 = turn j 3 := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases small : j < 3
    · rw [Nat.mod_eq_of_lt small]
    obtain ⟨a,rfl⟩ : ∃ a, j=a+3 := ⟨j-3,by omega⟩
    rw [Nat.add_mod_right, turn_add, full_turn (by decide : 3≠0), mul_one, ih a (by omega)]

lemma next_origin (s : Fin 3) (k : Fin 3) :
    origin (s+k) = origin s * turn k.val 3 := by
  change turn ((s.val+k.val)%3) 3 = turn s.val 3 * turn k.val 3
  rw [turn_mod_three,turn_add]

lemma first_chord : turn 1 3 - 1 = (Real.sqrt 3 : ℂ) * turn 5 12 := by
  have ca : 2*π*(1:ℝ)/3=π-π/3 := by ring
  have cb : 2*π*(5:ℝ)/12=π-π/6 := by ring
  have rt := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  apply Complex.ext <;>
    simp only [turn, Nat.cast_one, Nat.cast_ofNat, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, ca, cb, Real.cos_pi_sub,
      Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three, Real.sin_pi_div_six,
      Real.cos_pi_div_six] <;> nlinarith

lemma second_chord : turn 2 3 - 1 = (Real.sqrt 3 : ℂ) * turn 7 12 := by
  have ca : 2*π*(2:ℝ)/3=π+π/3 := by ring
  have cb : 2*π*(7:ℝ)/12=π+π/6 := by ring
  have rt := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  apply Complex.ext <;>
    simp only [turn, Nat.cast_ofNat, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, ca, cb, Real.cos_add,
      Real.sin_add, Real.sin_pi, Real.cos_pi, Real.cos_pi_div_three, Real.sin_pi_div_three,
      Real.sin_pi_div_six, Real.cos_pi_div_six] <;> nlinarith

theorem chords_from (s : Fin 3) :
    origin (s+1) - origin s = origin s * ((Real.sqrt 3 : ℂ) * turn 5 12) ∧
    origin (s+2) - origin s = origin s * ((Real.sqrt 3 : ℂ) * turn 7 12) := by
  constructor
  · rw [next_origin, ←first_chord]
    change origin s * turn 1 3 - origin s = origin s * (turn 1 3 - 1)
    ring
  · rw [next_origin, ←second_chord]
    change origin s * turn 2 3 - origin s = origin s * (turn 2 3 - 1)
    ring

end ThreeRays


namespace ThreeRays.Edges
open ThreeRays.Model

def wedge (a b : ℂ) : ℝ := a.re*b.im - a.im*b.re

noncomputable def realSign (t : ℝ) : ℤ := if 0<t then 1 else if t<0 then -1 else 0

lemma realSign_ne_zero (t : ℝ) : realSign t≠0 ↔ t≠0 := by
  rcases lt_trichotomy t 0 with h|h|h
  · simp [realSign,h,h.ne,not_lt_of_gt h]
  · simp [h,realSign]
  · simp [realSign,h,h.ne',not_lt_of_gt h]

lemma positive_quotient {d x : ℝ} (hd : d≠0) : 0<x/d ↔ realSign x=realSign d := by
  rcases lt_or_gt_of_ne hd with hd|hd
  · rcases lt_trichotomy x 0 with hx|hx|hx <;>
      simp [div_pos_iff,realSign,hx,hd,not_lt_of_ge (le_of_lt hd)] <;> linarith
  · rcases lt_trichotomy x 0 with hx|hx|hx <;>
      simp [div_pos_iff,realSign,hx,hd,not_lt_of_ge (le_of_lt hd)] <;> linarith

lemma parameters_iff (p q a b : ℂ) (t u : ℝ) (hd : wedge a b≠0) :
    p+(t:ℂ)*a=q+(u:ℂ)*b ↔
    t*wedge a b=wedge (q-p) b ∧ u*wedge a b=wedge (q-p) a := by
  constructor
  · intro eq
    have x:=congrArg Complex.re eq
    have y:=congrArg Complex.im eq
    simp [Complex.mul_re,Complex.mul_im] at x y
    simp only [wedge,Complex.sub_re,Complex.sub_im]
    exact ⟨by linear_combination b.im*x-b.re*y,by linear_combination a.im*x-a.re*y⟩
  · rintro ⟨x,y⟩
    apply Complex.ext
    · apply mul_right_cancel₀ hd
      simp only [wedge,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
        Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero] at x y ⊢
      linear_combination a.re*x-b.re*y
    · apply mul_right_cancel₀ hd
      simp only [wedge,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
        Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero] at x y ⊢
      linear_combination a.im*x-b.im*y

/-- A proper crossing occurs precisely when the two oriented numerators and
the pair determinant all have the same nonzero sign. -/
theorem positive_intersection (p q a b : ℂ) :
    (wedge a b≠0 ∧ ∃ t u : ℝ, 0<t ∧ 0<u ∧ p+(t:ℂ)*a=q+(u:ℂ)*b) ↔
    realSign (wedge a b)≠0 ∧ realSign (wedge (q-p) a)=realSign (wedge a b) ∧
      realSign (wedge (q-p) b)=realSign (wedge a b) := by
  rw [realSign_ne_zero]
  constructor
  · rintro ⟨hd,t,u,ht,hu,eq⟩
    obtain ⟨x,y⟩:=(parameters_iff p q a b t u hd).1 eq
    exact ⟨hd,(positive_quotient hd).1 (by rwa [←y,mul_div_cancel_right₀ _ hd]),
      (positive_quotient hd).1 (by rwa [←x,mul_div_cancel_right₀ _ hd])⟩
  · rintro ⟨hd,hu,ht⟩
    refine ⟨hd,_,_,(positive_quotient hd).2 ht,(positive_quotient hd).2 hu,?_⟩
    apply (parameters_iff _ _ _ _ _ _ hd).2
    simp [hd]

end ThreeRays.Edges


namespace ThreeRays.PairCount

def angSign (n t : ℤ) : ℤ :=
  let x := t%(12*n)
  if x=0 ∨ x=6*n then 0 else if x<6*n then 1 else -1

lemma sign_pos {n x : ℤ} (hn : 0<n) :
    angSign n x=1 ↔ 0<x%(12*n) ∧ x%(12*n)<6*n := by
  have := Int.emod_nonneg x (show 12*n≠0 by omega)
  simp only [angSign]
  split_ifs <;> norm_num <;> omega

lemma sign_neg {n x : ℤ} (hn : 0<n) :
    angSign n x= -1 ↔ 6*n<x%(12*n) ∧ x%(12*n)<12*n := by
  have := Int.emod_lt_of_pos x (show 0<12*n by omega)
  have h₀ := Int.emod_nonneg x (show 12*n≠0 by omega)
  simp only [angSign]
  split_ifs <;> norm_num <;> omega

lemma sign_local {n x y : ℤ} (hn : 0<n) (hx : 0≤x) (hy : 0≤y)
    (dx : x<6*n) (dy : y<6*n) :
    (angSign n (y-x)=1 ↔ x<y) ∧ (angSign n (y-x)= -1 ↔ y<x) := by
  rw [sign_pos hn, sign_neg hn]
  by_cases h : 0≤y-x
  · rw [Int.emod_eq_of_lt h (by omega)]
    omega
  · have shifted : (y-x)%(12*n)=(y-x+12*n)%(12*n) := by simp
    rw [shifted,Int.emod_eq_of_lt (by omega) (by omega)]
    omega

def inOrder (n t w : ℤ) : Prop :=
  0<(t%(12*n)) ∧ (t%(12*n))<(w%(12*n)) ∧ (w%(12*n))<6*n

set_option maxHeartbeats 2500000 in
/-- The crossing test on the angular circle splits into the ordered positive
half and the reflected negative half. Here t and w are measured from the chord. -/
theorem cross_iff {n t w : ℤ} (hn : 0<n) :
    (angSign n (w-t)≠0 ∧ angSign n t=angSign n (w-t) ∧ angSign n w=angSign n (w-t)) ↔
    inOrder n t w ∨ inOrder n (-t) (-w) := by
  let m:=12*n
  let x:=t%m
  let y:=w%m
  have hm : 0 < m := by dsimp [m];omega
  have hx : 0≤x := Int.emod_nonneg _ (by omega)
  have hy : 0≤y := Int.emod_nonneg _ (by omega)
  have bx : x < m := Int.emod_lt_of_pos _ hm
  have by' : y < m := Int.emod_lt_of_pos _ hm
  have diff : (w-t)%m=(y-x)%m := Int.sub_emod _ _ _
  have neg (a : ℤ) : (-a)%m=(if a%m=0 then 0 else m-a%m) := by
    simp only [Int.neg_emod,Int.dvd_iff_emod_eq_zero,Int.natCast_natAbs,abs_of_pos hm]
  have dpos : (y-x)%m=(if x≤y then y-x else y-x+m) := by
    split_ifs with h
    · exact Int.emod_eq_of_lt (by omega) (by omega)
    · have sh : (y-x)%m=(y-x+m)%m := by simp
      rw [sh,Int.emod_eq_of_lt (by omega) (by omega)]
  let sgn := fun z : ℤ => if z=0 ∨ z=6*n then (0:ℤ) else if z<6*n then 1 else -1
  change (sgn ((w-t)%m)≠0 ∧ sgn x=sgn ((w-t)%m) ∧ sgn y=sgn ((w-t)%m)) ↔
    (0<x ∧ x<y ∧ y<6*n) ∨ (0<(-t)%m ∧ (-t)%m<(-w)%m ∧ (-w)%m<6*n)
  rw [diff,dpos,neg t,neg w]
  change _ ↔ (0<x ∧ x<y ∧ y<6*n) ∨
    (0<(if x=0 then 0 else m-x) ∧ (if x=0 then 0 else m-x)<(if y=0 then 0 else m-y) ∧ (if y=0 then 0 else m-y)<6*n)
  clear_value x y
  dsimp only [m,sgn] at *
  split_ifs <;> norm_num at * <;> omega

end ThreeRays.PairCount


namespace ThreeRays.Edges
open ThreeRays.Model Real

noncomputable def measure (n : ℕ) (j : ℤ) : ℝ := j*(π/(6*n))
noncomputable def vector (n : ℕ) (j : ℤ) : ℂ := Complex.exp ((measure n j:ℂ)*Complex.I)

lemma half_measure {n : ℕ} (hn : 0<n) : 6*(n:ℝ)*(π/(6*n))=π := by
  have h : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  field_simp

lemma vector_wedge (n : ℕ) (a b : ℤ) :
    wedge (vector n a) (vector n b)=sin (measure n (b-a)) := by
  simp only [vector,wedge,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
  rw [show measure n (b-a)=measure n b-measure n a by simp [measure,sub_mul],sin_sub]
  ring

lemma measure_sign {n : ℕ} (hn : 0<n) (j : ℤ) :
    realSign (sin (measure n j))=PairCount.angSign n j := by
  let d : ℤ:=12*n
  let r:=j%d
  let q:=j/d
  let c:ℝ:=π/(6*n)
  have nz : (0:ℤ)<n := by exact_mod_cast hn
  have dp : 0<d := by dsimp [d];omega
  have lo : 0≤r:=Int.emod_nonneg _ dp.ne'
  have hi : r<d:=Int.emod_lt_of_pos _ dp
  have cp : 0<c := by dsimp [c]; positivity
  have half : (6*(n:ℝ))*c=π := half_measure hn
  have period : (d:ℝ)*c=2*π := by dsimp [d];push_cast;linear_combination 2*half
  have decomp : r+d*q=j := Int.emod_add_mul_ediv j d
  have dr : (r:ℝ)+(d:ℝ)*(q:ℝ)=(j:ℝ) := by exact_mod_cast decomp
  have cyc : sin (measure n j)=sin ((r:ℝ)*c) := by
    change sin ((j:ℝ)*c)=_
    rw [←dr,add_mul,show (d:ℝ)*(q:ℝ)*c=(q:ℝ)*(2*π) by rw [←period];ring,
      sin_add_int_mul_two_pi]
  rw [cyc]
  change realSign (sin ((r:ℝ)*c))=if r=0 ∨ r=6*n then 0 else if r<6*n then 1 else -1
  by_cases zero : r=0
  · simp [zero,realSign]
  by_cases mid : r=6*n
  · simp [mid,half,realSign]
  rw [if_neg (not_or_intro zero mid)]
  by_cases lower : r<6*n
  · have p : (0:ℝ)<r := by exact_mod_cast (show 0<r by omega)
    have m : (r:ℝ)<6*n := by exact_mod_cast lower
    have s:=sin_pos_of_pos_of_lt_pi (mul_pos p cp) ((mul_lt_mul_of_pos_right m cp).trans_eq half)
    simp [lower,realSign,s]
  · have m : (6*(n:ℝ))<r := by exact_mod_cast (show 6*(n:ℤ)<r by omega)
    have h : (r:ℝ)<d := by exact_mod_cast hi
    have a:=mul_lt_mul_of_pos_right m cp
    have b:=mul_lt_mul_of_pos_right h cp
    rw [half] at a
    rw [period] at b
    have s:=sin_pos_of_pos_of_lt_pi (sub_pos.2 a) (show (r:ℝ)*c-π<π by linarith)
    rw [sin_sub_pi] at s
    have ne : sin ((r:ℝ)*c)<0:=by linarith
    simp [lower,realSign,ne,not_lt_of_gt ne]

lemma vector_add (n : ℕ) (a b : ℤ) : vector n (a+b)=vector n a*vector n b := by
  unfold vector
  rw [←Complex.exp_add]
  congr 1
  simp [measure,add_mul]

lemma vector_index {n : ℕ} (hn : 0<n) (j : ℕ) : vector n (12*j)=turn j n := by
  unfold vector measure turn
  congr 3
  push_cast
  ring

lemma vector_chord {n : ℕ} (hn : 0<n) (j : ℕ) : vector n (j*n)=turn j 12 := by
  have nz : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  unfold vector measure turn
  congr 3
  push_cast
  field_simp
  <;>ring

lemma vector_origin {n : ℕ} (hn : 0<n) (s : Fin 3) :
    vector n (4*(n:ℤ)*s.val)=origin s := by
  have nz : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  unfold vector measure origin turn
  congr 3
  push_cast
  field_simp
  <;>ring

lemma vector_ray {n : ℕ} (hn : 0<n) (r : Ray n) :
    vector n (4*(n:ℤ)*r.1.val+12*r.2.val)=direction r := by
  rw [vector_add,vector_origin hn,vector_index hn]
  rfl

end ThreeRays.Edges


namespace ThreeRays.PairCount

/-- Integer grid of circumference 12n, translated by a fixed phase. -/
def Grid (n : ℕ) (c : ℤ) := {x : ℤ // 0≤x ∧ x<12*(n:ℤ) ∧ x%12=c%12}

def pos (n : ℕ) (c : ℤ) (i : Fin n) : ℤ := (12*(i.val:ℤ)+c)%(12*(n:ℤ))

lemma mod_twelve (n : ℕ) (z : ℤ) : z%(12*(n:ℤ))%12=z%12 :=
  Int.emod_emod_of_dvd _ ⟨n,rfl⟩

lemma pos_phase (n : ℕ) (c : ℤ) (i : Fin n) : pos n c i%12=c%12 := by
  rw [pos,mod_twelve,Int.add_emod]
  simp

def gridEquiv (n : ℕ) (hn : 0<n) (c : ℤ) : Fin n ≃ Grid n c where
  toFun i := ⟨pos n c i,Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega),pos_phase n c i⟩
  invFun x :=
    let z:=(x.val-c)%(12*(n:ℤ))
    have h : 0≤z := Int.emod_nonneg _ (by omega)
    have l : z<12*(n:ℤ) := Int.emod_lt_of_pos _ (by omega)
    ⟨(z/12).toNat,by omega⟩
  left_inv i := by
    apply Fin.ext
    have hi : 0≤12*(i.val:ℤ) := by positivity
    have li : 12*(i.val:ℤ)<12*(n:ℤ) := by exact_mod_cast Nat.mul_lt_mul_of_pos_left i.isLt (by decide : 0<12)
    simp only [pos,Int.emod_sub_emod,add_sub_cancel_right,Int.emod_eq_of_lt hi li]
    omega
  right_inv x := by
    apply Subtype.ext
    have h0 := x.property.1
    have h1 := x.property.2.1
    have h2 := x.property.2.2
    let z:=(x.val-c)%(12*(n:ℤ))
    have hz : 0≤z := Int.emod_nonneg _ (by omega)
    have hdiv : z%12=0 := by
      dsimp [z]
      rw [mod_twelve,Int.sub_emod,h2,sub_self,Int.zero_emod]
    have hr : 12*((z/12).toNat:ℤ)=z := by omega
    change (12*((z/12).toNat:ℤ)+c)%(12*(n:ℤ))=x.val
    rw [hr]
    dsimp [z]
    rw [Int.emod_add_emod,sub_add_cancel,Int.emod_eq_of_lt h0 h1]

end ThreeRays.PairCount


namespace ThreeRays.PairCount

def flip {n : ℕ} (i : Fin n) : Fin n := if h : i.val=0 then i else ⟨n-i.val,by omega⟩

lemma flip_invol {n : ℕ} (i : Fin n) : flip (flip i)=i := by
  by_cases h : i.val=0
  · simp [flip,h]
  · have a:=i.isLt
    have k : n-i.val≠0 := by omega
    apply Fin.ext
    simp [flip,h,k]
    omega

def flipE (n : ℕ) : Fin n ≃ Fin n := ⟨flip,flip,flip_invol,flip_invol⟩

lemma flip_pos {n : ℕ} (i : Fin n) (c : ℤ) :
    pos n (-c) (flip i)=(-(12*(i.val:ℤ)+c))%(12*(n:ℤ)) := by
  by_cases h : i.val=0
  · simp [flip,pos,h]
  · have k : i.val≤n := le_of_lt i.isLt
    have fi : (flip i).val=n-i.val := by simp [flip,h]
    unfold pos
    rw [fi,Nat.cast_sub k]
    rw [show 12*((n:ℤ)-i.val)+ -c = -(12*(i.val:ℤ)+c)+12*n by ring]
    simp

def active (n i : ℕ) : Prop := 12*i≠5*n ∧ 12*i≠7*n

lemma one_turn {n t : ℤ} (hn : 0<n) (lo : -(12*n)<t) (hi : t<12*n) :
    t%(12*n) = if t<0 then t+12*n else t := by
  split_ifs with h
  · have e : t%(12*n)=(t+12*n)%(12*n) := by simp
    rw [e,Int.emod_eq_of_lt (by omega) (by omega)]
  · exact Int.emod_eq_of_lt (by omega) hi

def tdir {n : ℕ} (i : Fin n) : ℤ := 12*(i.val:ℤ)-5*n
def wdir {n : ℕ} (i : Fin n) : ℤ := 12*(i.val:ℤ)-n

lemma active_pos {n : ℕ} (i j : Fin n) (h : inOrder n (tdir i) (wdir j)) :
    (active n i.val ∧ active n j.val) ↔
       (tdir i)%(12*(n:ℤ))≠2*(n:ℤ) ∧ (wdir j)%(12*(n:ℤ))≠4*(n:ℤ) := by
  have hi:=i.isLt
  have hj:=j.isLt
  have hn : 0<(n:ℤ) := by omega
  unfold inOrder tdir wdir at h
  unfold tdir wdir active
  have e:=one_turn (t:=12*(i.val:ℤ)-5*n) hn (by omega) (by omega)
  have f:=one_turn (t:=12*(j.val:ℤ)-n) hn (by omega) (by omega)
  rw [e,f] at h ⊢
  split_ifs at * <;> omega

lemma active_neg {n : ℕ} (i j : Fin n) (h : inOrder n (-(tdir i)) (-(wdir j))) :
    active n i.val ∧ active n j.val := by
  have hi:=i.isLt
  have hj:=j.isLt
  have hn : 0<(n:ℤ) := by omega
  unfold inOrder tdir wdir at h
  unfold active
  have e:=one_turn (t:=-(12*(i.val:ℤ)-5*n)) hn (by omega) (by omega)
  have f:=one_turn (t:=-(12*(j.val:ℤ)-n)) hn (by omega) (by omega)
  rw [e,f] at h
  split_ifs at h <;> omega

end ThreeRays.PairCount


namespace ThreeRays
open ThreeRays.Model
open Real

/-- Directions making less than one full revolution agree just when
their angular fractions agree. -/
lemma turn_eq_iff {j n k m : ℕ} (jn : j < n) (km : k < m) :
    turn j n = turn k m ↔ m*j=k*n := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt jn)
  have hm : 0 < (m:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt km)
  have a : 0 ≤ (j:ℝ)/n := by positivity
  have b : 0 ≤ (k:ℝ)/m := by positivity
  have c : (j:ℝ)/n < 1 := (div_lt_one hn).2 (by exact_mod_cast jn)
  have d : (k:ℝ)/m < 1 := (div_lt_one hm).2 (by exact_mod_cast km)
  constructor
  · intro h
    obtain ⟨z,hz⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
    have y := congrArg Complex.im hz
    simp [Complex.mul_im] at y
    have frac : (j:ℝ)/n=(k:ℝ)/m+z := by
      apply mul_left_cancel₀ (a:=2*π) (by positivity)
      simpa only [mul_add,mul_div_assoc,mul_comm (2*π) (z:ℝ)] using y
    have zlo : (-1:ℝ) < z := by linarith
    have zhi : (z:ℝ) < 1 := by linarith
    norm_cast at zlo zhi
    have zero : z=0 := by omega
    rw [zero, Int.cast_zero, add_zero] at frac
    have prod := (div_eq_div_iff hn.ne' hm.ne').1 frac
    exact_mod_cast (show (m:ℝ)*j=k*n by linarith)
  · intro h
    have prod : (j:ℝ)*m=k*n := by exact_mod_cast (show j*m=k*n by simpa only [Nat.mul_comm j m] using h)
    have frac := (div_eq_div_iff hn.ne' hm.ne').2 prod
    unfold turn
    simp only [mul_div_assoc,frac]

theorem hits_chord {n k : ℕ} (r : Ray n) (v : Fin 3)
    (chord : origin v - origin r.1 = origin r.1 * ((Real.sqrt 3 : ℂ) * turn k 12)) :
    (∃ t : ℝ, 0 < t ∧ point r t = origin v) ↔ turn r.2.val n = turn k 12 := by
  have o : origin r.1 ≠ 0 := Complex.exp_ne_zero _
  have rt : (0:ℝ) < Real.sqrt 3 := by positivity
  have rc : (Real.sqrt 3 : ℂ) ≠ 0 := by exact_mod_cast rt.ne'
  constructor
  · rintro ⟨t,tp,hit⟩
    have eq : (t:ℂ) * turn r.2.val n = (Real.sqrt 3 : ℂ) * turn k 12 := by
      apply mul_left_cancel₀ (a:=origin r.1) o
      rw [←chord]
      unfold point direction at hit
      linear_combination hit
    have len := congrArg (fun z : ℂ => ‖z‖) eq
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos tp,abs_of_pos rt,
      turn_norm,mul_one] at len
    rw [len] at eq
    exact mul_left_cancel₀ rc eq
  · intro angle
    refine ⟨Real.sqrt 3,rt,?_⟩
    unfold point direction
    rw [angle]
    linear_combination -chord

theorem reaches_iff {n : ℕ} (r : Ray n) :
    reachesBoundary r ↔ 12*r.2.val ≠ 5*n ∧ 12*r.2.val ≠ 7*n := by
  have h₅ := (hits_chord r (r.1+1) (chords_from r.1).1).trans
                 (turn_eq_iff r.2.isLt (by decide : 5 < 12))
  have h₇ := (hits_chord r (r.1+2) (chords_from r.1).2).trans
                 (turn_eq_iff r.2.isLt (by decide : 7 < 12))
  have ne : ∀ s : Fin 3, s+1≠s ∧ s+2≠s := by decide
  have cases3 : ∀ s v : Fin 3, v≠s → v=s+1 ∨ v=s+2 := by decide
  constructor
  · intro safe
    constructor
    · intro eq
      obtain ⟨t,pos,hit⟩ := h₅.2 eq
      exact safe _ t (ne _).1 pos hit
    · intro eq
      obtain ⟨t,pos,hit⟩ := h₇.2 eq
      exact safe _ t (ne _).2 pos hit
  · rintro ⟨h₁,h₂⟩ v t distinct pos hit
    rcases cases3 r.1 v distinct with rfl | rfl
    · exact h₁ (h₅.1 ⟨t,pos,hit⟩)
    · exact h₂ (h₇.1 ⟨t,pos,hit⟩)

end ThreeRays


namespace ThreeRays
open ThreeRays.Model

def safeDir (n : ℕ) (j : Fin n) : Prop := 12*j.val ≠ 5*n ∧ 12*j.val ≠ 7*n

def boundaryEquiv (n : ℕ) :
    {r : Ray n // reachesBoundary r} ≃ (Fin 3 × {j : Fin n // safeDir n j}) where
  toFun r := (r.val.1, ⟨r.val.2,(reaches_iff r.val).1 r.prop⟩)
  invFun v := ⟨(v.1,v.2.val),(reaches_iff _).2 v.2.prop⟩
  left_inv r := by rfl
  right_inv v := by rfl

theorem no_stopped {n : ℕ} (h : ¬12 ∣ n) (j : Fin n) : safeDir n j := by
  unfold safeDir
  omega

theorem count_directions (n : ℕ) :
    Nat.card {j : Fin n // safeDir n j} = if 12 ∣ n then n-2 else n := by
  classical
  by_cases mult : 12 ∣ n
  · rw [if_pos mult]
    obtain ⟨k,rfl⟩ := mult
    by_cases hk : k=0
    · subst k
      simp [Nat.card_eq_fintype_card]
    let u : Fin (12*k) := ⟨5*k,by omega⟩
    let v : Fin (12*k) := ⟨7*k,by omega⟩
    have uv : u≠v := by
      intro eq
      have := congrArg Fin.val eq
      change 5*k=7*k at this
      omega
    have classify (j : Fin (12*k)) : safeDir (12*k) j ↔ ¬(j=u ∨ j=v) := by
      simp only [safeDir,Fin.ext_iff]
      change (12*j.val≠5*(12*k) ∧ 12*j.val≠7*(12*k)) ↔ ¬(j.val=5*k ∨ j.val=7*k)
      omega
    rw [Nat.card_congr (Equiv.subtypeEquivRight classify), Nat.card_eq_fintype_card,
      Fintype.card_subtype_compl, Fintype.card_fin]
    have pair : Fintype.card {j : Fin (12*k) // j=u ∨ j=v} = 2 := by
      have h := Fintype.card_of_subtype ({u,v} : Finset (Fin (12*k))) (p:=fun j => j=u ∨ j=v)
        (by intro j; simp)
      exact h.trans (Finset.card_pair uv)
    rw [pair]
  · rw [if_neg mult]
    let e : {j : Fin n // safeDir n j} ≃ Fin n :=
      { toFun := Subtype.val
        invFun := fun j => ⟨j,no_stopped mult j⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_fin]

/-- Every ray reaches the enclosing polygon unless twelve divides n. In that case
two directions from each starting point stop at another starting point. -/
theorem boundary_count (n : ℕ) :
    Nat.card {r : Ray n // reachesBoundary r} =
      if 12 ∣ n then 3*(n-2) else 3*n := by
  rw [Nat.card_congr (boundaryEquiv n),Nat.card_prod,Nat.card_fin,count_directions]
  split <;> rfl

end ThreeRays


namespace ThreeRays.Edges
open ThreeRays.Model

def rayAngle {n : ℕ} (r : Ray n) : ℤ := 4*(n:ℤ)*r.1.val+12*r.2.val

def offset (s v : Fin 3) : ℕ := if v.val=(s.val+1)%3 then 5 else 7

def chordAngle (n : ℕ) (s v : Fin 3) : ℤ := 4*(n:ℤ)*s.val+offset s v*(n:ℤ)

lemma chord_direction {n : ℕ} (hn : 0<n) (s v : Fin 3) (distinct : s≠v) :
    origin v-origin s=(Real.sqrt 3:ℂ)*vector n (chordAngle n s v) := by
  rw [chordAngle,vector_add,vector_origin hn,vector_chord hn]
  have cases3 : ∀ s v : Fin 3, s≠v → v=s+1 ∨ v=s+2 := by decide
  have first : ∀ s : Fin 3, offset s (s+1)=5 := by decide
  have second : ∀ s : Fin 3, offset s (s+2)=7 := by decide
  rcases cases3 s v distinct with rfl|rfl
  · rw [first,(chords_from s).1];ring
  · rw [second,(chords_from s).2];ring

lemma wedge_scale (r : ℝ) (a b : ℂ) : wedge ((r:ℂ)*a) b=r*wedge a b := by
  simp [wedge,Complex.mul_re,Complex.mul_im]
  ring

lemma realSign_scale {r : ℝ} (hr : 0<r) (a : ℝ) : realSign (r*a)=realSign a := by
  have en : r*a<0 ↔ a<0 := by
    constructor
    · intro h;by_contra! e;exact (not_lt_of_ge (mul_nonneg hr.le e)) h
    · exact mul_neg_of_pos_of_neg hr
  simp [realSign,mul_pos_iff_of_pos_left hr,en]

def hit {n : ℕ} (r s : Ray n) : Prop :=
  let a:=rayAngle r
  let b:=rayAngle s
  let c:=chordAngle n r.1 s.1
  let d:=PairCount.angSign n (b-a)
  PairCount.active n r.2.val ∧ PairCount.active n s.2.val ∧ d≠0 ∧
    PairCount.angSign n (a-c)=d ∧ PairCount.angSign n (b-c)=d

def crosses {n : ℕ} (r s : Ray n) : Prop :=
  wedge (direction r) (direction s)≠0 ∧
  ∃ t u : ℝ, 0<t ∧ 0<u ∧ point r t=point s u

theorem hit_geometric {n : ℕ} (hn : 0<n) (r s : Ray n) (distinct : r.1≠s.1) :
    hit r s ↔ reachesBoundary r ∧ reachesBoundary s ∧ crosses r s := by
  rw [reaches_iff,reaches_iff]
  unfold crosses point
  rw [positive_intersection]
  rw [chord_direction hn _ _ distinct,←vector_ray hn r,←vector_ray hn s]
  simp only [wedge_scale,realSign_scale (by positivity : (0:ℝ)<Real.sqrt 3),
    vector_wedge,measure_sign hn]
  rfl

lemma trace_of_active {n : ℕ} {r : Ray n} (h : reachesBoundary r) {z : ℂ} :
    z∈trace r ↔ ∃ t : ℝ, 0≤t ∧ z=point r t := by
  constructor
  · rintro ⟨t,hn,e,_⟩;exact ⟨t,hn,e⟩
  · rintro ⟨t,hn,e⟩;exact ⟨t,hn,e,fun v u d p _=>h v u d p⟩

lemma unique_parameters {n : ℕ} (r s : Ray n) (h : wedge (direction r) (direction s)≠0)
    {t u t' u' : ℝ} (a : point r t=point s u) (b : point r t'=point s u') :
    t=t' ∧ u=u' := by
  have e:=(parameters_iff _ _ _ _ _ _ h).1 a
  have f:=(parameters_iff _ _ _ _ _ _ h).1 b
  exact ⟨mul_right_cancel₀ h (e.1.trans f.1.symm),mul_right_cancel₀ h (e.2.trans f.2.symm)⟩

end ThreeRays.Edges


namespace ThreeRays.Edges
open ThreeRays.Model

lemma wedge_scale_right (r : ℝ) (a b : ℂ) : wedge a ((r:ℂ)*b)=r*wedge a b := by
  simp [wedge,Complex.mul_re,Complex.mul_im]
  ring

lemma wedge_add_left (a b c : ℂ) : wedge (a+b) c=wedge a c+wedge b c := by
  simp [wedge];ring

lemma wedge_add_right (a b c : ℂ) : wedge a (b+c)=wedge a b+wedge a c := by
  simp [wedge];ring

lemma wedge_self (a : ℂ) : wedge a a=0 := by unfold wedge;ring

lemma wedge_coordinates (a b d : ℂ) :
    (wedge d b:ℂ)*a+(wedge a d:ℂ)*b=(wedge a b:ℂ)*d := by
  apply Complex.ext <;> simp [wedge,Complex.mul_re,Complex.mul_im] <;> ring

/-- An open ray in a positive two-dimensional basis meets the open chord
joining the basis vectors precisely when both oriented areas are positive. -/
theorem open_chord_iff (a b d : ℂ) (ab : 0<wedge a b) :
    (∃ t v : ℝ, 0<t ∧ 0<v ∧ v<1 ∧ (t:ℂ)*d=((1-v:ℝ):ℂ)*a+(v:ℂ)*b) ↔
      0<wedge a d ∧ 0<wedge d b := by
  constructor
  · rintro ⟨t,v,ht,hv,hi,e⟩
    have ea:=congrArg (wedge a) e
    have eb:=congrArg (fun z=>wedge z b) e
    simp only [wedge_scale_right,wedge_add_right,wedge_self,mul_zero,zero_add] at ea
    simp only [wedge_scale,wedge_add_left,wedge_self,mul_zero,add_zero] at eb
    exact ⟨pos_of_mul_pos_right (ea ▸ mul_pos hv ab) ht.le,
      pos_of_mul_pos_right (eb ▸ mul_pos (sub_pos.2 hi) ab) ht.le⟩
  · rintro ⟨y,x⟩
    let w:=wedge d b+wedge a d
    have hw : 0<w:=add_pos x y
    have h : (w:ℂ)≠0 := by exact_mod_cast hw.ne'
    refine ⟨wedge a b/w,wedge a d/w,div_pos ab hw,div_pos y hw,(div_lt_one hw).2 (by dsimp [w];linarith),?_⟩
    push_cast
    apply mul_right_cancel₀ h
    field_simp
    have nw : (w:ℂ)=(wedge d b:ℂ)+(wedge a d:ℂ) := by dsimp [w];push_cast;rfl
    rw [nw]
    linear_combination -wedge_coordinates a b d

lemma realSign_pos (x : ℝ) : realSign x=1 ↔ 0<x := by
  by_cases h : 0<x
  · simp [realSign,h]
  · simp [realSign,h];split <;>decide

lemma positive_local {n x : ℤ} (hn : 0<n) (lo : -6*n≤x) (hi : x<12*n) :
    PairCount.angSign n x=1 ↔ 0<x ∧ x<6*n := by
  rw [PairCount.sign_pos hn]
  by_cases h : 0≤x
  · rw [Int.emod_eq_of_lt h hi]
  · have shift : x%(12*n)=(x+12*n)%(12*n):=by simp
    rw [shift,Int.emod_eq_of_lt (by omega) (by omega)]
    omega

lemma direction_cone {n : ℕ} (hn : 0<n) (i : Fin n) :
    (PairCount.angSign n (12*i.val-5*(n:ℤ))=1 ∧
      PairCount.angSign n (7*(n:ℤ)-12*i.val)=1) ↔
    5*n<12*i.val ∧ 12*i.val<7*n := by
  have pn : (0:ℤ)<n:=by omega
  have a:=i.isLt
  rw [positive_local pn (by omega) (by omega),positive_local pn (by omega) (by omega)]
  omega

end ThreeRays.Edges


namespace ThreeRays
open ThreeRays.Model
open ComplexConjugate

noncomputable def slope {n : ℕ} (r : Ray n) : ℂ := direction r ^ 2
noncomputable def intercept {n : ℕ} (r : Ray n) : ℂ :=
  origin r.1 - slope r * conj (origin r.1)

lemma dir_unit {n : ℕ} (r : Ray n) : direction r*conj (direction r) = 1 := by
  have norm : ‖direction r‖ = 1 := by rw [direction,norm_mul,origin,turn_norm,turn_norm,mul_one]
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm]
  norm_num

/-- The entire line through a ray is given by a single complex equation. -/
theorem support_iff {n : ℕ} (r : Ray n) (z : ℂ) :
    (∃ t : ℝ, z=point r t) ↔ z-slope r*conj z=intercept r := by
  have unit := dir_unit r
  constructor
  · rintro ⟨t,rfl⟩
    simp only [point,slope,intercept,map_add,map_mul,Complex.conj_ofReal]
    linear_combination -(t:ℂ)*direction r*unit
  · intro h
    let w := (z-origin r.1)*conj (direction r)
    have hz : z-origin r.1=slope r*(conj z-conj (origin r.1)) := by
      unfold intercept at h
      linear_combination h
    have weq : conj w=w := by
      dsimp [w]
      rw [map_mul,map_sub,starRingEnd_self_apply, hz]
      unfold slope
      linear_combination -direction r * (conj z-conj (origin r.1))*unit
    obtain ⟨t,tv⟩ := Complex.conj_eq_iff_real.mp weq
    refine ⟨t,?_⟩
    rw [point,←tv]
    dsimp [w]
    linear_combination -(z-origin r.1)*unit

noncomputable def determinant {n : ℕ} (a b c : Ray n) : ℂ :=
  intercept a*(slope b-slope c) + intercept b*(slope c-slope a) +
    intercept c*(slope a-slope b)

/-- Once two nonparallel rays meet, the third supporting line passes through
the same point precisely when this 12-term root-of-unity sum is zero. -/
theorem third_line_iff {n : ℕ} {a b c : Ray n} {z : ℂ} (ha : z ∈ trace a) (hb : z ∈ trace b)
    (nonparallel : slope a ≠ slope b) :
    (∃ t : ℝ, z=point c t) ↔ determinant a b c=0 := by
  obtain ⟨ra,_,ar,_⟩ := ha
  obtain ⟨rb,_,br,_⟩ := hb
  have ea := (support_iff a z).1 ⟨ra,ar⟩
  have eb := (support_iff b z).1 ⟨rb,br⟩
  rw [support_iff]
  unfold determinant
  rw [←ea,←eb]
  constructor
  · intro ec
    rw [←ec]
    ring
  · intro det
    have prod : (slope a-slope b)*(z-slope c*conj z-intercept c)=0 := by
      linear_combination -det
    exact sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left (sub_ne_zero.mpr nonparallel))

end ThreeRays


namespace ThreeRays.Edges
open Set

lemma partition_complement {X I : Type*} (U : I→Set X)
    (cover : ∀ x, ∃ i, x∈U i)
    (unique : ∀ x i j, x∈U i → x∈U j → i=j) (i : I) :
    (U i)ᶜ=⋃ j : {j : I // j≠i}, U j.val := by
  ext x
  constructor
  · intro h
    obtain ⟨j,hj⟩:=cover x
    have d : j≠i:=by rintro rfl;exact h hj
    exact mem_iUnion.mpr ⟨⟨j,d⟩,hj⟩
  · intro h hx
    obtain ⟨j,hj⟩:=mem_iUnion.mp h
    exact j.property (unique x j.val i hj hx)

lemma clopen_of_open_partition {X I : Type*} [TopologicalSpace X] (U : I→Set X)
    (cover : ∀ x, ∃ i, x∈U i) (unique : ∀ x i j, x∈U i → x∈U j → i=j)
    (op : ∀ i, IsOpen (U i)) (i : I) : IsClopen (U i) := by
  refine ⟨isOpen_compl_iff.mp ?_,op i⟩
  rw [partition_complement U cover unique]
  exact isOpen_iUnion (fun j=>op _)

lemma clopen_of_closed_partition {X I : Type*} [TopologicalSpace X] [Finite I] (U : I→Set X)
    (cover : ∀ x, ∃ i, x∈U i) (unique : ∀ x i j, x∈U i → x∈U j → i=j)
    (closed : ∀ i, IsClosed (U i)) (i : I) : IsClopen (U i) := by
  refine ⟨closed i,isClosed_compl_iff.mp ?_⟩
  rw [partition_complement U cover unique]
  exact isClosed_iUnion_of_finite (fun j=>closed _)

noncomputable def open_partition_components {X I : Type*} [TopologicalSpace X] (U : I→Set X)
    (cover : ∀ x, ∃ i, x∈U i) (unique : ∀ x i j, x∈U i → x∈U j → i=j)
    (op : ∀ i, IsOpen (U i)) (conn : ∀ i, IsConnected (U i)) :
    ConnectedComponents X ≃ I := by
  apply ConnectedComponents.equivOfIsClopenOfIsConnected (clopen_of_open_partition U cover unique op)
  · intro i j h;exact Set.disjoint_left.mpr (fun x hi hj=>h (unique x i j hi hj))
  · exact iUnion_eq_univ_iff.mpr cover
  · exact conn

end ThreeRays.Edges


namespace ThreeRays.Edges
open Set Topology

def aboveCuts (F : Finset ℝ) : Set ℝ := ⋂ y∈F, Ioi y

lemma mem_above (F : Finset ℝ) (x : ℝ) : x∈aboveCuts F ↔ ∀ y∈F, y<x := by simp [aboveCuts]

lemma above_open (F : Finset ℝ) : IsOpen (aboveCuts F) := isOpen_biInter_finset (fun _ _=>isOpen_Ioi)

noncomputable def gap (U : Set ℝ) (F : Finset ℝ) : Option ↥F → Set ℝ
  | none=>U∩aboveCuts F
  | some b=>(U∩aboveCuts (F.filter (·<b.val)))∩Iio b.val

lemma gap_none (U : Set ℝ) (F : Finset ℝ) (x : ℝ) :
    x∈gap U F none ↔ x∈U ∧ ∀ y∈F, y<x := by exact and_congr_right (fun _=>mem_above F x)

lemma gap_some (U : Set ℝ) (F : Finset ℝ) (x : ℝ) (b : ↥F) :
    x∈gap U F (some b) ↔ (x∈U ∧ ∀ y∈F, y<b.val → y<x) ∧ x<b.val := by
  simp [gap,mem_above,and_imp]

lemma gap_open (U : Set ℝ) (op : IsOpen U) (F : Finset ℝ) (k : Option ↥F) : IsOpen (gap U F k) := by
  cases k with
  | none=>exact op.inter (above_open F)
  | some b=>exact (op.inter (above_open _)).inter isOpen_Iio

lemma gap_connected (U : Set ℝ) (oc : OrdConnected U) (F : Finset ℝ) (k : Option ↥F) :
    IsPreconnected (gap U F k) := by
  have a (A : Finset ℝ) : OrdConnected (aboveCuts A) :=
    ordConnected_biInter (fun _ _=>ordConnected_Ioi)
  apply OrdConnected.isPreconnected
  cases k with
  | none=>exact oc.inter (a _)
  | some b=>exact (oc.inter (a _)).inter ordConnected_Iio

lemma gap_nonempty (U : Set ℝ) (ne : U.Nonempty) (op : IsOpen U) (F : Finset ℝ)
    (sub : (F:Set ℝ)⊆U) (k : Option ↥F) : (gap U F k).Nonempty := by
  classical
  cases k with
  | none=>
    by_cases h : F.Nonempty
    · let m:=F.max' h
      have mu : m∈U:=sub (F.max'_mem h)
      obtain ⟨x,hx,hx'⟩:=nonempty_nhds_inter_Ioi (op.mem_nhds mu) (not_isMax m)
      exact ⟨x,(gap_none U F x).2 ⟨hx,fun y hy=>(F.le_max' y hy).trans_lt hx'⟩⟩
    · obtain ⟨x,hx⟩:=ne
      exact ⟨x,(gap_none U F x).2 ⟨hx,fun y hy=>False.elim (h ⟨y,hy⟩)⟩⟩
  | some b=>
    let A:=F.filter (·<b.val)
    have bu : b.val∈U∩aboveCuts A :=
      ⟨sub b.property,(mem_above _ _).2 (fun _ h=>(Finset.mem_filter.mp h).2)⟩
    exact nonempty_nhds_inter_Iio ((op.inter (above_open A)).mem_nhds bu) (not_isMin b.val)

lemma gap_subset (U : Set ℝ) (F : Finset ℝ) (k : Option ↥F) : gap U F k⊆U\(F:Set ℝ) := by
  intro x hx
  cases k with
  | none=>
    obtain ⟨hu,above⟩:=(gap_none U F x).1 hx
    exact ⟨hu,fun h=>(lt_irrefl x) (above x h)⟩
  | some b=>
    obtain ⟨⟨hu,above⟩,hb⟩:=(gap_some U F x b).1 hx
    exact ⟨hu,fun h=>(lt_irrefl x) (above x h hb)⟩

lemma gap_cover (U : Set ℝ) (F : Finset ℝ) {x : ℝ} (hx : x∈U\(F:Set ℝ)) :
    ∃ k, x∈gap U F k := by
  classical
  let A:=F.filter (x<·)
  by_cases h : A.Nonempty
  · let b:=A.min' h
    have mb : b∈A:=A.min'_mem h
    have e:=Finset.mem_filter.mp mb
    let t : ↥F:=⟨b,e.1⟩
    refine ⟨some t,(gap_some U F x t).2 ⟨⟨hx.1,?_⟩,e.2⟩⟩
    intro y hy lt
    have ne : x≠y:=by rintro rfl;exact hx.2 hy
    by_contra! ge
    have ya : y∈A:=Finset.mem_filter.mpr ⟨hy,lt_of_le_of_ne ge ne⟩
    exact (not_lt_of_ge (A.min'_le y ya)) lt
  · refine ⟨none,(gap_none _ _ _).2 ⟨hx.1,?_⟩⟩
    intro y hy
    have ne : x≠y:=by rintro rfl;exact hx.2 hy
    by_contra! ge
    exact h ⟨y,Finset.mem_filter.mpr ⟨hy,lt_of_le_of_ne ge ne⟩⟩

lemma gap_unique (U : Set ℝ) (F : Finset ℝ) (x : ℝ) (i j : Option ↥F)
    (hi : x∈gap U F i) (hj : x∈gap U F j) : i=j := by
  cases i with
  | none=>cases j with
    | none=>rfl
    | some b=>exact False.elim ((not_lt_of_gt (((gap_none _ _ _).1 hi).2 b.val b.property)) ((gap_some _ _ _ _).1 hj).2)
  | some a=>cases j with
    | none=>exact False.elim ((not_lt_of_gt (((gap_none _ _ _).1 hj).2 a.val a.property)) ((gap_some _ _ _ _).1 hi).2)
    | some b=>
      obtain ⟨⟨_,al⟩,ah⟩:=(gap_some _ _ _ _).1 hi
      obtain ⟨⟨_,bl⟩,bh⟩:=(gap_some _ _ _ _).1 hj
      apply congrArg some
      apply Subtype.ext
      rcases lt_trichotomy a.val b.val with ab|ab|ab
      · exact False.elim ((not_lt_of_gt ah) (bl a.val a.property ab))
      · exact ab
      · exact False.elim ((not_lt_of_gt bh) (al b.val b.property ab))

/-- Removing finitely many interior points from an open interval gives one
component for each possible next cut, including its final gap. -/
noncomputable def cutComponents (U : Set ℝ) (ne : U.Nonempty) (op : IsOpen U)
    (oc : OrdConnected U) (F : Finset ℝ) (sub : (F:Set ℝ)⊆U) :
    ConnectedComponents ↥(U\(F:Set ℝ)) ≃ Option ↥F := by
  let V (k : Option ↥F) : Set ↥(U\(F:Set ℝ)):=Subtype.val ⁻¹' gap U F k
  apply open_partition_components V (fun x=>gap_cover _ _ x.property)
    (fun x=>gap_unique _ _ x.val) (fun k=>(gap_open U op F k).preimage continuous_subtype_val)
  intro k
  obtain ⟨x,hx⟩:=gap_nonempty U ne op F sub k
  refine ⟨⟨⟨x,gap_subset _ _ _ hx⟩,hx⟩,IsInducing.subtypeVal.isPreconnected_image.mp ?_⟩
  have im : Subtype.val '' V k=gap U F k := by
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩;exact hq
    · intro hp;exact ⟨⟨p,gap_subset _ _ _ hp⟩,hp,rfl⟩
  rw [im]
  exact gap_connected _ oc _ _

theorem cut_component_count (U : Set ℝ) (ne : U.Nonempty) (op : IsOpen U)
    (oc : OrdConnected U) (F : Finset ℝ) (sub : (F:Set ℝ)⊆U) :
    Nat.card (ConnectedComponents ↥(U\(F:Set ℝ)))=F.card+1 := by
  rw [Nat.card_congr (cutComponents U ne op oc F sub),Nat.card_eq_fintype_card,Fintype.card_option,Fintype.card_coe]

end ThreeRays.Edges


namespace ThreeRays.Edges
open ThreeRays.Model Set Topology ComplexConjugate

lemma direction_norm {n : ℕ} (r : Ray n) : ‖direction r‖=1 := by
  simp [direction,origin,norm_mul,turn_norm]

lemma chord_norm (s v : Fin 3) (h : s≠v) : ‖origin v-origin s‖=Real.sqrt 3 := by
  have poss : ∀ s v : Fin 3, s≠v → v=s+1 ∨ v=s+2 := by decide
  rcases poss s v h with rfl|rfl
  · rw [(chords_from s).1]
    simp [norm_mul,origin,turn_norm,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  · rw [(chords_from s).2]
    simp [norm_mul,origin,turn_norm,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]

lemma point_distance {n : ℕ} (r : Ray n) (t : ℝ) : ‖point r t-origin r.1‖=|t| := by
  simp [point,norm_mul,direction_norm,Complex.norm_real,Real.norm_eq_abs]

lemma origin_parameter {n : ℕ} (r : Ray n) (v : Fin 3) (d : v≠r.1) {t : ℝ}
    (ht : 0≤t) (h : point r t=origin v) : t=Real.sqrt 3 := by
  have e:=point_distance r t
  rw [h,chord_norm _ _ (Ne.symm d),abs_of_nonneg ht] at e
  exact e.symm

noncomputable def parameter {n : ℕ} (r : Ray n) (z : ℂ) : ℝ :=
  ((z-origin r.1)*conj (direction r)).re

lemma left_parameter {n : ℕ} (r : Ray n) : Function.LeftInverse (parameter r) (point r) := by
  intro t
  simp [point,parameter,mul_assoc,dir_unit]

lemma point_embedding {n : ℕ} (r : Ray n) : IsClosedEmbedding (point r) :=
  (left_parameter r).isClosedEmbedding (by unfold parameter;fun_prop) (by unfold point;fun_prop)

lemma trace_active_image {n : ℕ} (r : Ray n) (h : reachesBoundary r) :
    trace r=point r '' Ici 0 := by
  ext x
  rw [trace_of_active h]
  constructor <;> rintro ⟨t,p,e⟩ <;> exact ⟨t,p,e.symm⟩

lemma trace_stopped_image {n : ℕ} (r : Ray n) (h : ¬reachesBoundary r) :
    trace r=point r '' Icc 0 (Real.sqrt 3) := by
  unfold reachesBoundary at h
  push_neg at h
  obtain ⟨v,t,vd,ht,hv⟩:=h
  have time:=origin_parameter r v vd ht.le hv
  subst t
  ext x
  constructor
  · rintro ⟨u,hu,e,safe⟩
    refine ⟨u,⟨hu,?_⟩,e.symm⟩
    by_contra! gt
    exact safe v _ vd ht gt hv
  · rintro ⟨u,⟨lo,hi⟩,rfl⟩
    refine ⟨u,lo,rfl,?_⟩
    intro w a d pos lt e
    have gg:=origin_parameter r w d pos.le e
    linarith

theorem trace_closed {n : ℕ} (r : Ray n) : IsClosed (trace r) := by
  by_cases h : reachesBoundary r
  · rw [trace_active_image r h]
    exact (point_embedding r).isClosedMap _ isClosed_Ici
  · rw [trace_stopped_image r h]
    exact (point_embedding r).isClosedMap _ isClosed_Icc

end ThreeRays.Edges


namespace ThreeRays.Edges
open ThreeRays.Model ComplexConjugate

lemma origin_injective : Function.Injective origin := by
  intro a b h
  apply Fin.ext
  have eq:=(turn_eq_iff a.isLt b.isLt).1 h
  omega

lemma same_pencil {n : ℕ} {s : Fin 3} {i j : Fin n} {t u : ℝ} (ht : 0<t) (hu : 0<u)
    (eq : point (s,i) t=point (s,j) u) : i=j := by
  have a:=point_distance (s,i) t
  have b:=point_distance (s,j) u
  change ‖point (s,i) t-origin s‖=|t| at a
  rw [eq] at a
  have tu : t=u:=by rw [abs_of_pos ht] at a;rw [abs_of_pos hu] at b;exact a.symm.trans b
  subst u
  have o : origin s≠0 := Complex.exp_ne_zero _
  have cast : (t:ℂ)≠0 := by exact_mod_cast ht.ne'
  have dirs : turn i.val n=turn j.val n := by
    apply mul_left_cancel₀ o
    apply mul_left_cancel₀ cast
    exact add_left_cancel eq
  have e:=(turn_eq_iff i.isLt j.isLt).1 dirs
  apply Fin.ext
  rw [Nat.mul_comm j.val n] at e
  exact Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt i.isLt) e

lemma directions_parallel {n : ℕ} (a b : Ray n) (parallel : wedge (direction a) (direction b)=0) :
    direction a=direction b ∨ direction a= -direction b := by
  let z:=direction a*conj (direction b)
  have im : z.im=0 := by
    dsimp [z]
    simp only [Complex.mul_im,Complex.conj_re,Complex.conj_im]
    unfold wedge at parallel
    linarith
  have form : z=(z.re:ℂ) := Complex.ext (by simp) (by simp [im])
  have length : ‖z‖=1 := by simp [z,norm_mul,direction_norm]
  rw [form,Complex.norm_real,Real.norm_eq_abs] at length
  have choice : z.re=1 ∨ z.re= -1 := by
    rcases le_or_gt 0 z.re with h|h
    · left; simpa [abs_of_nonneg h] using length
    · right;rw [abs_of_neg h] at length;linarith
  have product : z*direction b=direction a := by
    dsimp [z]
    rw [mul_assoc,mul_comm (conj (direction b)),dir_unit,mul_one]
  rcases choice with h|h
  · left;rw [form,h] at product;simpa using product.symm
  · right;rw [form,h] at product;simpa using product.symm

theorem active_cross_nonparallel {n : ℕ} (r s : Ray n) (diff : r.1≠s.1)
    (hr : reachesBoundary r) (hs : reachesBoundary s) {t u : ℝ} (ht : 0<t) (hu : 0<u)
    (eq : point r t=point s u) : wedge (direction r) (direction s)≠0 := by
  intro par
  rcases directions_parallel r s par with same|neg
  · rcases lt_trichotomy t u with lt|e|lt
    · apply hs _ (u-t) diff (sub_pos.2 lt)
      unfold point at eq ⊢
      rw [same] at eq
      push_cast
      linear_combination -eq
    · subst u
      unfold point at eq
      rw [same] at eq
      exact diff (origin_injective (add_right_cancel eq))
    · apply hr _ (t-u) (Ne.symm diff) (sub_pos.2 lt)
      unfold point at eq ⊢
      rw [same] at eq ⊢
      push_cast
      linear_combination eq
  · apply hr _ (t+u) (Ne.symm diff) (add_pos ht hu)
    unfold point at eq ⊢
    rw [neg] at eq ⊢
    push_cast
    linear_combination eq

end ThreeRays.Edges


namespace ThreeRays.Edges
open ThreeRays.Model Set

abbrev Tracks (n : ℕ) := {r : Ray n // 12*r.2.val ≠ 7*n}

lemma forward_endpoint {n : ℕ} (r : Ray n) (h : 12*r.2.val=5*n) :
    point r (Real.sqrt 3)=origin (r.1+1) := by
  have a:=(turn_eq_iff r.2.isLt (by decide : 5<12)).2 h
  unfold point direction
  rw [a]
  linear_combination -(chords_from r.1).1

lemma backward_endpoint {n : ℕ} (r : Ray n) (h : 12*r.2.val=7*n) :
    point r (Real.sqrt 3)=origin (r.1+2) := by
  have a:=(turn_eq_iff r.2.isLt (by decide : 7<12)).2 h
  unfold point direction
  rw [a]
  linear_combination -(chords_from r.1).2

lemma reverse_points {n : ℕ} (r s : Ray n)
    (a : point r (Real.sqrt 3)=origin s.1) (b : point s (Real.sqrt 3)=origin r.1) (t : ℝ) :
    point r t=point s (Real.sqrt 3-t) := by
  have L : ((Real.sqrt 3:ℝ):ℂ)≠0:=by exact_mod_cast (show Real.sqrt (3:ℝ)≠0 by positivity)
  unfold point at a b ⊢
  have eq : direction r= -direction s := by
    apply mul_left_cancel₀ L
    linear_combination a+b
  rw [eq] at a ⊢
  push_cast
  linear_combination a

lemma equal_opposite_traces {n : ℕ} (r s : Ray n) (diff : r.1≠s.1)
    (a : point r (Real.sqrt 3)=origin s.1) (b : point s (Real.sqrt 3)=origin r.1) :
    trace r=trace s := by
  have rt : 0<Real.sqrt (3:ℝ):=by positivity
  have x : ¬reachesBoundary r:=fun h=>h _ _ (Ne.symm diff) rt a
  have y : ¬reachesBoundary s:=fun h=>h _ _ diff rt b
  rw [trace_stopped_image r x,trace_stopped_image s y]
  ext z
  constructor
  · rintro ⟨t,⟨lo,hi⟩,rfl⟩
    exact ⟨Real.sqrt 3-t,⟨by linarith,by linarith⟩,(reverse_points r s a b t).symm⟩
  · rintro ⟨t,⟨lo,hi⟩,rfl⟩
    exact ⟨Real.sqrt 3-t,⟨by linarith,by linarith⟩,(reverse_points s r b a t).symm⟩

theorem track_cover {n : ℕ} (r : Ray n) : ∃ s : Tracks n, trace r=trace s.val := by
  by_cases h : 12*r.2.val=7*n
  · have hn:=Nat.zero_lt_of_lt r.2.isLt
    have multiple : 12∣n:=by omega
    let i : Fin n:=⟨5*(n/12),by omega⟩
    have f : 12*i.val=5*n:=by dsimp [i];omega
    let s : Ray n:=(r.1+2,i)
    have rep : 12*s.2.val≠7*n:=by change 12*i.val≠7*n;omega
    refine ⟨⟨s,rep⟩,equal_opposite_traces r s ?_ (backward_endpoint r h) ?_⟩
    · have d : ∀ v : Fin 3, v≠v+2:=by decide
      exact d _
    · have b:=forward_endpoint s f
      have e : ∀ v : Fin 3, v+2+1=v:=by decide
      simpa only [s,e] using b
  · exact ⟨⟨r,h⟩,rfl⟩

lemma drawing_tracks (n : ℕ) : drawing n=⋃ s : Tracks n, trace s.val := by
  ext z
  constructor
  · rintro ⟨r,h⟩
    obtain ⟨s,e⟩:=track_cover r
    exact mem_iUnion.mpr ⟨s,e ▸ h⟩
  · intro h
    obtain ⟨s,hs⟩:=mem_iUnion.mp h
    exact ⟨s.val,hs⟩

end ThreeRays.Edges


namespace ThreeRays.Edges
open ThreeRays.Model Set

lemma track_target {n : ℕ} (r : Tracks n) (v : Fin 3) (diff : v≠r.val.1)
    {t : ℝ} (ht : 0<t) (eq : point r.val t=origin v) : v=r.val.1+1 := by
  have choices : ∀ a b : Fin 3, b≠a → b=a+1 ∨ b=a+2 := by decide
  rcases choices _ _ diff with h|h
  · exact h
  · subst v
    have qa := ((hits_chord r.val (r.val.1+2) (chords_from r.val.1).2).trans
      (turn_eq_iff r.val.2.isLt (by decide : 7<12))).1 ⟨t,ht,eq⟩
    exact False.elim (r.property qa)

lemma track_stopped_forward {n : ℕ} (r : Tracks n) (h : ¬reachesBoundary r.val) :
    12*r.val.2.val=5*n := by
  by_contra fail
  exact h ((reaches_iff _).2 ⟨fail,r.property⟩)

lemma no_parallel_crossing {n : ℕ} (r s : Tracks n) (diff : r.val.1≠s.val.1)
    {t u : ℝ} (ht : 0<t) (hu : 0<u) (eq : point r.val t=point s.val u)
    (rt : ∀ v a, v≠r.val.1 → 0<a → a<t → point r.val a≠origin v)
    (st : ∀ v a, v≠s.val.1 → 0<a → a<u → point s.val a≠origin v) :
    wedge (direction r.val) (direction s.val)≠0 := by
  intro h
  rcases directions_parallel _ _ h with same|opposite
  · rcases lt_trichotomy t u with lt|e|lt
    · apply st _ (u-t) diff (sub_pos.2 lt) (by linarith)
      unfold point at eq ⊢
      rw [same] at eq
      push_cast
      linear_combination -eq
    · subst u
      unfold point at eq
      rw [same] at eq
      exact diff (origin_injective (add_right_cancel eq))
    · apply rt _ (t-u) (Ne.symm diff) (sub_pos.2 lt) (by linarith)
      unfold point at eq ⊢
      rw [same] at eq ⊢
      push_cast
      linear_combination eq
  · have x : point r.val (t+u)=origin s.val.1 := by
      unfold point at eq ⊢
      rw [opposite] at eq ⊢
      push_cast;linear_combination eq
    have y : point s.val (t+u)=origin r.val.1 := by
      unfold point at eq ⊢
      rw [opposite] at eq
      push_cast;linear_combination -eq
    have c : ∀ a b : Fin 3, b=a+1 → a=b+1 → False := by decide
    exact c _ _ (track_target r _ (Ne.symm diff) (add_pos ht hu) x)
      (track_target s _ diff (add_pos ht hu) y)

theorem distinct_tracks_cross {n : ℕ} (r s : Tracks n) (d : r≠s) {z : ℂ}
    (external : z∉range origin) (a : z∈trace r.val) (b : z∈trace s.val) :
    r.val.1≠s.val.1 ∧ wedge (direction r.val) (direction s.val)≠0 := by
  obtain ⟨t,ht,eq,rt⟩:=a
  obtain ⟨u,hu,es,st⟩:=b
  have tp : 0<t := by
    rcases ht.lt_or_eq with h|e
    · exact h
    · subst t;exact False.elim (external ⟨r.val.1,by simpa [point] using eq.symm⟩)
  have up : 0<u := by
    rcases hu.lt_or_eq with h|e
    · exact h
    · subst u;exact False.elim (external ⟨s.val.1,by simpa [point] using es.symm⟩)
  have p:=eq.symm.trans es
  have diff : r.val.1≠s.val.1 := by
    intro e
    apply d
    apply Subtype.ext
    apply Prod.ext e
    obtain ⟨⟨a,i⟩,_⟩:=r
    obtain ⟨⟨b,j⟩,_⟩:=s
    change a=b at e
    subst b
    exact same_pencil tp up p
  exact ⟨diff,no_parallel_crossing r s diff tp up p rt st⟩

lemma unique_regular_track {n : ℕ} {z : ℂ} (h : z∉vertex n) (r s : Tracks n)
    (a : z∈trace r.val) (b : z∈trace s.val) : r=s := by
  by_contra d
  have w:= (distinct_tracks_cross r s d (fun e=>h (Or.inl e)) a b).2
  exact h (Or.inr ⟨r.val,s.val,a,b,sub_ne_zero.mp w⟩)

end ThreeRays.Edges


namespace ThreeRays.Edges
open ThreeRays.Model Set Topology

noncomputable def domain {n : ℕ} (r : Tracks n) : Set ℝ := by
  classical
  exact if reachesBoundary r.val then Ioi 0 else Ioo 0 (Real.sqrt 3)

lemma domain_open {n : ℕ} (r : Tracks n) : IsOpen (domain r) := by
  unfold domain;split <;> first | exact isOpen_Ioi | exact isOpen_Ioo

lemma domain_interval {n : ℕ} (r : Tracks n) : OrdConnected (domain r) := by
  unfold domain;split <;> infer_instance

lemma domain_nonempty {n : ℕ} (r : Tracks n) : (domain r).Nonempty := by
  unfold domain;split
  · exact nonempty_Ioi
  · exact nonempty_Ioo.mpr (by positivity)

lemma origin_zero {n : ℕ} (r : Ray n) {t : ℝ} (h : point r t=origin r.1) : t=0 := by
  apply (left_parameter r).injective
  simpa [point] using h

lemma initial_trace {n : ℕ} (r : Ray n) {t : ℝ} (lo : 0≤t) (hi : t≤Real.sqrt 3) :
    point r t∈trace r := by
  by_cases h : reachesBoundary r
  · exact (trace_of_active h).2 ⟨t,lo,rfl⟩
  · rw [trace_stopped_image r h];exact ⟨t,⟨lo,hi⟩,rfl⟩

theorem interior_iff {n : ℕ} (r : Tracks n) (t : ℝ) :
    t∈domain r ↔ point r.val t∈trace r.val ∧ point r.val t∉range origin := by
  classical
  have rt : 0<Real.sqrt (3:ℝ):=by positivity
  by_cases h : reachesBoundary r.val
  · rw [domain,if_pos h]
    constructor
    · intro ht
      refine ⟨(trace_of_active h).2 ⟨t,ht.le,rfl⟩,?_⟩
      rintro ⟨v,e⟩
      by_cases d : v=r.val.1
      · subst v;exact ht.ne' (origin_zero _ e.symm)
      · exact h v t d ht e.symm
    · rintro ⟨a,b⟩
      obtain ⟨u,hu,e⟩:=(trace_of_active h).1 a
      have tu:=(left_parameter r.val).injective e
      subst u
      rcases hu.lt_or_eq with lt|eq
      · exact lt
      · subst t;exact False.elim (b ⟨r.val.1,by simp [point]⟩)
  · rw [domain,if_neg h]
    constructor
    · rintro ⟨lo,hi⟩
      refine ⟨initial_trace _ lo.le hi.le,?_⟩
      rintro ⟨v,e⟩
      by_cases d : v=r.val.1
      · subst v;exact lo.ne' (origin_zero _ e.symm)
      · exact hi.ne (origin_parameter r.val v d lo.le e.symm)
    · rintro ⟨a,b⟩
      rw [trace_stopped_image r.val h] at a
      obtain ⟨u,⟨lo,hi⟩,e⟩:=a
      have tu:=(left_parameter r.val).injective e
      subst u
      constructor
      · rcases lo.lt_or_eq with lt|eq
        · exact lt
        · subst t;exact False.elim (b ⟨r.val.1,by simp [point]⟩)
      · rcases hi.lt_or_eq with lt|eq
        · exact lt
        · subst t;exact False.elim (b ⟨r.val.1+1,(forward_endpoint r.val (track_stopped_forward r h)).symm⟩)

lemma equal_trace_parallel {n : ℕ} {r s : Ray n} (e : trace r=trace s) :
    wedge (direction r) (direction s)=0 := by
  by_contra h
  let t:=Real.sqrt 3/2
  have rt : 0<Real.sqrt (3:ℝ):=by positivity
  have p : 0<t:=by dsimp [t];positivity
  have a:=initial_trace r (le_refl 0) rt.le
  have b:=initial_trace r p.le (show t≤Real.sqrt 3 by dsimp [t];linarith)
  rw [e] at a b
  obtain ⟨u,_,eq,_⟩:=a
  obtain ⟨v,_,eq',_⟩:=b
  exact p.ne (unique_parameters r s h eq eq').1

theorem vertex_neighbor {n : ℕ} {z : ℂ} (r : Tracks n) (away : z∉range origin) (a : z∈trace r.val) :
    z∈vertex n ↔ ∃ s : Tracks n, r≠s ∧ z∈trace s.val := by
  constructor
  · rintro (o|⟨i,j,hi,hj,transverse⟩)
    · exact False.elim (away o)
    obtain ⟨s,es⟩:=track_cover i
    obtain ⟨t,et⟩:=track_cover j
    by_cases d : r=s
    · subst s
      by_cases f : r=t
      · subst t
        exact False.elim (transverse (sub_eq_zero.mp (equal_trace_parallel (es.trans et.symm))))
      · exact ⟨t,f,et ▸ hj⟩
    · exact ⟨s,d,es ▸ hi⟩
  · rintro ⟨s,d,hs⟩
    exact Or.inr ⟨r.val,s.val,a,hs,sub_ne_zero.mp (distinct_tracks_cross r s d away a hs).2⟩

end ThreeRays.Edges


namespace ThreeRays.Edges
open ThreeRays.Model

lemma pos_vectors {n : ℕ} (hn : 0<n) (a b : ℤ) :
    0<wedge (vector n a) (vector n b) ↔ PairCount.angSign n (b-a)=1 := by
  rw [←realSign_pos,vector_wedge,measure_sign hn]

lemma left_arm {n : ℕ} (hn : 0<n) : origin 1-origin 0=(Real.sqrt 3:ℂ)*vector n (5*(n:ℤ)) := by
  simpa [chordAngle,offset] using chord_direction hn (0:Fin 3) 1 (by decide)
lemma right_arm {n : ℕ} (hn : 0<n) : origin 2-origin 0=(Real.sqrt 3:ℂ)*vector n (7*(n:ℤ)) := by
  simpa [chordAngle,offset] using chord_direction hn (0:Fin 3) 2 (by decide)

lemma sector_positive {n : ℕ} (hn : 0<n) :
    0<wedge (origin 1-origin 0) (origin 2-origin 0) := by
  have rt : 0<Real.sqrt (3:ℝ):=by positivity
  rw [left_arm hn,right_arm hn,wedge_scale,wedge_scale_right]
  apply mul_pos rt
  apply mul_pos rt
  rw [pos_vectors hn,positive_local (by exact_mod_cast hn) (by omega) (by omega)]
  omega

theorem opposite_side {n : ℕ} (hn : 0<n) (i : Fin n) :
    (∃ t v : ℝ, 0<t ∧ 0<v ∧ v<1 ∧
      point (0,i) t=origin 1+(v:ℂ)*(origin 2-origin 1)) ↔
    5*n<12*i.val ∧ 12*i.val<7*n := by
  have eqv (t v : ℝ) :
      point (0,i) t=origin 1+(v:ℂ)*(origin 2-origin 1) ↔
      (t:ℂ)*direction (0,i)=((1-v:ℝ):ℂ)*(origin 1-origin 0)+(v:ℂ)*(origin 2-origin 0) := by
    unfold point
    push_cast
    constructor <;>intro h <;>linear_combination h
  simp_rw [eqv]
  rw [open_chord_iff _ _ _ (sector_positive hn),left_arm hn,right_arm hn,
      wedge_scale,wedge_scale_right]
  have rt : 0<Real.sqrt (3:ℝ):=by positivity
  have ray : direction (0,i)=vector n (12*i.val) := by simpa using (vector_ray hn (0,i)).symm
  rw [ray,mul_pos_iff_of_pos_left rt,mul_pos_iff_of_pos_left rt,pos_vectors hn,pos_vectors hn]
  exact direction_cone hn i

lemma segment_parameter {n : ℕ} (r : Ray n) (s : Fin 3) (e : point r (Real.sqrt 3)=origin s) (v : ℝ) :
    point r (v*Real.sqrt 3)=origin r.1+(v:ℂ)*(origin s-origin r.1) := by
  unfold point at e ⊢
  push_cast
  linear_combination (v:ℂ)*e

end ThreeRays.Edges


namespace ThreeRays.Edges
open Set Topology

noncomputable def componentsHomeo {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : ConnectedComponents X ≃ ConnectedComponents Y where
  toFun:=e.continuous.connectedComponentsMap
  invFun:=e.symm.continuous.connectedComponentsMap
  left_inv x:=by
    obtain ⟨x,rfl⟩:=ConnectedComponents.surjective_coe x
    change ConnectedComponents.mk (e.symm (e x))=_
    rw [e.symm_apply_apply]
  right_inv y:=by
    obtain ⟨y,rfl⟩:=ConnectedComponents.surjective_coe y
    change ConnectedComponents.mk (e (e.symm y))=_
    rw [e.apply_symm_apply]

/-- For a finite collection of closed traces, each surviving point belongs to
one trace after the vertices are deleted. A trace with k interior cuts gives
k+1 connected components. -/
noncomputable def trackComponents {I : Type*} [Finite I] (X : Set ℂ) (B : I→Set ℂ)
    (closed : ∀ i, IsClosed (B i)) (cover : ∀ z∈X, ∃ i, z∈B i)
    (unique : ∀ z∈X, ∀ i j, z∈B i → z∈B j → i=j)
    (f : I→ℝ→ℂ) (emb : ∀ i, IsEmbedding (f i)) (U : I→Set ℝ) (F : I→Finset ℝ)
    (op : ∀ i, IsOpen (U i)) (oc : ∀ i, OrdConnected (U i)) (ne : ∀ i, (U i).Nonempty)
    (inside : ∀ i, (F i:Set ℝ)⊆U i)
    (image : ∀ i, f i '' (U i\(F i:Set ℝ))=B i∩X) :
    ConnectedComponents ↥X ≃ (i : I) × Option ↥(F i) := by
  let V (i : I) : Set ↥X:=Subtype.val ⁻¹' B i
  have cv : ∀ x, ∃ i, x∈V i:=fun x=>cover x.val x.property
  have uq : ∀ x i j, x∈V i → x∈V j → i=j:=fun x=>unique x.val x.property
  have cl:=clopen_of_closed_partition V cv uq (fun i=>(closed i).preimage continuous_subtype_val)
  have dj : Pairwise (Function.onFun Disjoint V) := by
    intro i j ij;exact disjoint_left.mpr (fun x a b=>ij (uq x i j a b))
  apply (ConnectedComponents.equivOfIsClopen cl dj (iUnion_eq_univ_iff.mpr cv)).trans
  apply Equiv.sigmaCongrRight
  intro i
  have e : Subtype.val '' V i=B i∩X := by
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩;exact ⟨hy,y.property⟩
    · rintro ⟨hy,hx⟩;exact ⟨⟨z,hx⟩,hy,rfl⟩
  let A := (IsEmbedding.subtypeVal.homeomorphImage (V i)).trans (Homeomorph.setCongr e)
  let P := ((emb i).homeomorphImage (U i\(F i:Set ℝ))).trans (Homeomorph.setCongr (image i))
  exact (componentsHomeo (A.trans P.symm)).trans (cutComponents _ (ne i) (op i) (oc i) _ (inside i))

theorem subdivision_count {I : Type*} [Fintype I] (X : Set ℂ) (B : I→Set ℂ)
    (closed : ∀ i, IsClosed (B i)) (cover : ∀ z∈X, ∃ i, z∈B i)
    (unique : ∀ z∈X, ∀ i j, z∈B i → z∈B j → i=j)
    (f : I→ℝ→ℂ) (emb : ∀ i, IsEmbedding (f i)) (U : I→Set ℝ) (F : I→Finset ℝ)
    (op : ∀ i, IsOpen (U i)) (oc : ∀ i, OrdConnected (U i)) (ne : ∀ i, (U i).Nonempty)
    (inside : ∀ i, (F i:Set ℝ)⊆U i)
    (image : ∀ i, f i '' (U i\(F i:Set ℝ))=B i∩X) :
    Nat.card (ConnectedComponents ↥X)=(∑ i, (F i).card)+Fintype.card I := by
  rw [Nat.card_congr (trackComponents X B closed cover unique f emb U F op oc ne inside image),Nat.card_sigma]
  simp [Nat.card_eq_fintype_card,Finset.sum_add_distrib]

end ThreeRays.Edges


namespace ThreeRays.Edges
open ThreeRays.Model Set Topology

noncomputable def crossTime {n : ℕ} (r s : Tracks n) : ℝ :=
  wedge (origin s.val.1-origin r.val.1) (direction s.val) / wedge (direction r.val) (direction s.val)

def touches {n : ℕ} (r s : Tracks n) : Prop :=
  r≠s ∧ ∃ z : ℂ, z∉range origin ∧ z∈trace r.val ∧ z∈trace s.val

lemma touching_position {n : ℕ} {r s : Tracks n} (d : r≠s) {z : ℂ}
    (away : z∉range origin) (a : z∈trace r.val) (b : z∈trace s.val) :
    point r.val (crossTime r s)=z := by
  have h:=(distinct_tracks_cross r s d away a b).2
  obtain ⟨t,_,eq,_⟩:=a
  obtain ⟨u,_,es,_⟩:=b
  have p:=(parameters_iff _ _ _ _ _ _ h).1 (eq.symm.trans es)
  have te : t=crossTime r s := (eq_div_iff h).2 p.1
  rw [←te,←eq]

noncomputable def cuts {n : ℕ} (r : Tracks n) : Finset ℝ := by
  classical
  exact (Finset.univ.filter (touches r)).image (crossTime r)

lemma mem_cuts {n : ℕ} (r : Tracks n) (t : ℝ) :
    t∈cuts r ↔ ∃ s : Tracks n, touches r s ∧ crossTime r s=t := by
  classical
  simp [cuts]

theorem cuts_inside {n : ℕ} (r : Tracks n) : (cuts r:Set ℝ)⊆domain r := by
  intro t h
  obtain ⟨s,⟨d,z,away,a,b⟩,e⟩:=(mem_cuts r t).1 h
  subst t
  apply (interior_iff r _).2
  rw [touching_position d away a b]
  exact ⟨a,away⟩

lemma cut_iff_vertex {n : ℕ} (r : Tracks n) (t : ℝ) (ht : t∈domain r) :
    t∈cuts r ↔ point r.val t∈vertex n := by
  obtain ⟨a,away⟩:=(interior_iff r t).1 ht
  rw [mem_cuts,vertex_neighbor r away a]
  constructor
  · rintro ⟨s,⟨d,z,zo,hr,hs⟩,e⟩
    have p:=touching_position d zo hr hs
    rw [e] at p
    exact ⟨s,d,p ▸ hs⟩
  · rintro ⟨s,d,b⟩
    exact ⟨s,⟨d,_,away,a,b⟩,(left_parameter r.val).injective (touching_position d away a b)⟩

lemma surviving_image {n : ℕ} (r : Tracks n) :
    point r.val '' (domain r\(cuts r:Set ℝ))=trace r.val∩(drawing n\vertex n) := by
  ext z
  constructor
  · rintro ⟨t,⟨ht,hf⟩,rfl⟩
    have a:=((interior_iff r t).1 ht).1
    exact ⟨a,⟨r.val,a⟩,fun v=>hf ((cut_iff_vertex r t ht).2 v)⟩
  · rintro ⟨a,_,reg⟩
    have aa:=a
    obtain ⟨t,_,eq,_⟩:=aa
    subst z
    have on:=((interior_iff r t).2 ⟨a,fun o=>reg (Or.inl o)⟩)
    exact ⟨t,⟨on,fun h=>reg ((cut_iff_vertex r t on).1 h)⟩,rfl⟩

theorem actual_subdivision (n : ℕ) :
    Nat.card (ConnectedComponents ↥(drawing n\vertex n)) =
      (∑ r : Tracks n, (cuts r).card)+Fintype.card (Tracks n) := by
  classical
  apply subdivision_count (drawing n\vertex n) (fun r : Tracks n=>trace r.val)
    (fun r=>trace_closed r.val) ?_ (fun z hz=>unique_regular_track hz.2)
    (fun r=>point r.val) (fun r=>(point_embedding r.val).isEmbedding)
    domain cuts domain_open domain_interval domain_nonempty cuts_inside surviving_image
  intro z hz
  have p:=hz.1
  rw [drawing_tracks] at p
  exact mem_iUnion.mp p

end ThreeRays.Edges


namespace ThreeRays.Edges
open ThreeRays.Model Set

abbrev DirectionIndex (n : ℕ) := {i : Fin n // 12*i.val≠7*n}

def bundle {n : ℕ} (a : Fin 3) (i : DirectionIndex n) : Tracks n := ⟨(a,i.val),i.property⟩

def trackCoordinates (n : ℕ) : Tracks n ≃ Fin 3 × DirectionIndex n where
  toFun r := (r.val.1,⟨r.val.2,r.property⟩)
  invFun p := bundle p.1 p.2
  left_inv _:=rfl
  right_inv _:=rfl

lemma direction_count (n : ℕ) (hn : 0<n) :
    Nat.card (DirectionIndex n)=if 12∣n then n-1 else n := by
  classical
  by_cases h : 12∣n
  · rw [if_pos h]
    obtain ⟨k,rfl⟩:=h
    let b : Fin (12*k):=⟨7*k,by omega⟩
    have iff (i : Fin (12*k)) : (12*i.val≠7*(12*k)) ↔ i≠b := by
      apply not_congr
      rw [Fin.ext_iff]
      change 12*i.val=7*(12*k) ↔ i.val=7*k
      omega
    rw [Nat.card_congr (Equiv.subtypeEquivRight iff),Nat.card_eq_fintype_card,Fintype.card_subtype_compl]
    simp
  · rw [if_neg h]
    let e : DirectionIndex n ≃ Fin n :=
      {toFun:=Subtype.val,invFun:=fun i=>⟨i,by omega⟩,left_inv:=fun _=>rfl,right_inv:=fun _=>rfl}
    rw [Nat.card_congr e,Nat.card_fin]

lemma track_count (n : ℕ) (hn : 0<n) :
    Fintype.card (Tracks n)=if 12∣n then 3*(n-1) else 3*n := by
  rw [←Nat.card_eq_fintype_card,Nat.card_congr (trackCoordinates n),Nat.card_prod,Nat.card_fin,direction_count n hn]
  split <;> rfl

def rotateTrack {n : ℕ} (k : Fin 3) : Tracks n ≃ Tracks n where
  toFun r:=⟨(r.val.1+k,r.val.2),r.property⟩
  invFun r:=⟨(r.val.1-k,r.val.2),r.property⟩
  left_inv r:=by apply Subtype.ext;apply Prod.ext <;>simp
  right_inv r:=by apply Subtype.ext;apply Prod.ext <;>simp

lemma rotate_origin (s k : Fin 3) : origin k*origin s=origin (s+k) := by
  rw [next_origin,mul_comm];rfl

lemma rotate_point {n : ℕ} (k : Fin 3) (r : Tracks n) (t : ℝ) :
    point (rotateTrack k r).val t=origin k*point r.val t := by
  change origin (r.val.1+k)+(t:ℂ)*(origin (r.val.1+k)*turn r.val.2.val n)=
    origin k*(origin r.val.1+(t:ℂ)*(origin r.val.1*turn r.val.2.val n))
  rw [←rotate_origin];ring

lemma rotate_origins (k : Fin 3) (z : ℂ) : origin k*z∈range origin ↔ z∈range origin := by
  have nz : origin k≠0:=Complex.exp_ne_zero _
  constructor
  · rintro ⟨b,h⟩
    refine ⟨b-k,mul_left_cancel₀ nz ?_⟩
    simpa only [rotate_origin,sub_add_cancel] using (show origin (b-k+k)=origin k*z by simpa using h)
  · rintro ⟨b,rfl⟩
    exact ⟨b+k,(rotate_origin b k).symm⟩

lemma rotate_trace {n : ℕ} (k : Fin 3) (r : Tracks n) (z : ℂ) :
    origin k*z∈trace (rotateTrack k r).val ↔ z∈trace r.val := by
  have ne : origin k≠0:=Complex.exp_ne_zero _
  have h : reachesBoundary (rotateTrack k r).val ↔ reachesBoundary r.val := by
    rw [reaches_iff,reaches_iff];rfl
  have f (I : Set ℝ) : origin k*z∈point (rotateTrack k r).val '' I ↔ z∈point r.val '' I := by
    constructor
    · rintro ⟨t,ht,e⟩;rw [rotate_point] at e;exact ⟨t,ht,mul_left_cancel₀ ne e⟩
    · rintro ⟨t,ht,e⟩;exact ⟨t,ht,by rw [rotate_point,e]⟩
  by_cases hr : reachesBoundary r.val
  · rw [trace_active_image _ hr,trace_active_image _ (h.2 hr)];exact f _
  · rw [trace_stopped_image _ hr,trace_stopped_image _ (mt h.1 hr)];exact f _

lemma rotate_touches {n : ℕ} (k : Fin 3) (r s : Tracks n) :
    touches (rotateTrack k r) (rotateTrack k s) ↔ touches r s := by
  have ne : origin k≠0:=Complex.exp_ne_zero _
  unfold touches
  rw [(rotateTrack k).injective.ne_iff]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨z,away,a,b⟩
    let w:=z/origin k
    have e : origin k*w=z:=by dsimp [w];field_simp
    rw [←e] at away a b
    exact ⟨w,fun h=>away ((rotate_origins k w).2 h),(rotate_trace k r w).1 a,(rotate_trace k s w).1 b⟩
  · rintro ⟨z,away,a,b⟩
    exact ⟨origin k*z,fun e=>away ((rotate_origins k z).1 e),(rotate_trace _ _ _).2 a,(rotate_trace _ _ _).2 b⟩

end ThreeRays.Edges


namespace ThreeRays.Edges
open ThreeRays.Model Set

noncomputable def neighbors {n : ℕ} (r : Tracks n) (a : Fin 3) : Finset (Tracks n) := by
  classical
  exact Finset.univ.filter (fun s=>s.val.1=a ∧ touches r s)

lemma mem_neighbors {n : ℕ} (r s : Tracks n) (a : Fin 3) :
    s∈neighbors r a ↔ s.val.1=a ∧ touches r s := by
  classical
  simp [neighbors]

noncomputable def timesOf {n : ℕ} (r : Tracks n) (a : Fin 3) :=
  (neighbors r a).image (crossTime r)

lemma mem_times {n : ℕ} (r : Tracks n) (a : Fin 3) (t : ℝ) :
    t∈timesOf r a ↔ ∃ s, s∈neighbors r a ∧ crossTime r s=t := Finset.mem_image

lemma touch_point {n : ℕ} {r s : Tracks n} (h : touches r s) :
    let z:=point r.val (crossTime r s)
    z∉range origin ∧ z∈trace r.val ∧ z∈trace s.val := by
  obtain ⟨d,z,hz,a,b⟩:=h
  dsimp only
  rw [touching_position d hz a b];exact ⟨hz,a,b⟩

lemma time_injective {n : ℕ} (r : Tracks n) (a : Fin 3) :
    (↑(neighbors r a):Set (Tracks n)).InjOn (crossTime r) := by
  intro s hs t ht eq
  obtain ⟨sl,sh⟩:=(mem_neighbors _ _ _).1 hs
  obtain ⟨tl,th⟩:=(mem_neighbors _ _ _).1 ht
  have js:=touch_point sh
  have jt:=touch_point th
  dsimp only at js jt
  rw [eq] at js
  by_contra d
  exact ((distinct_tracks_cross _ _ d js.1 js.2.2 jt.2.2).1) (sl.trans tl.symm)

lemma time_count {n : ℕ} (r : Tracks n) (a : Fin 3) :
    (timesOf r a).card=(neighbors r a).card := Finset.card_image_of_injOn (time_injective r a)

def nextPencil {n : ℕ} (r : Tracks n) := r.val.1+1
def lastPencil {n : ℕ} (r : Tracks n) := r.val.1+2

lemma cuts_union {n : ℕ} (r : Tracks n) :
    cuts r=timesOf r (nextPencil r)∪timesOf r (lastPencil r) := by
  ext t
  rw [mem_cuts,Finset.mem_union,mem_times,mem_times]
  constructor
  · rintro ⟨s,h,e⟩
    have w:=touch_point h
    dsimp only at w
    have d:=(distinct_tracks_cross r s h.1 w.1 w.2.1 w.2.2).1
    have opts : ∀ a b : Fin 3, a≠b → b=a+1 ∨ b=a+2:=by decide
    rcases opts _ _ d with a|b
    · exact Or.inl ⟨s,(mem_neighbors _ _ _).2 ⟨a,h⟩,e⟩
    · exact Or.inr ⟨s,(mem_neighbors _ _ _).2 ⟨b,h⟩,e⟩
  · rintro (⟨s,hs,e⟩|⟨s,hs,e⟩) <;> exact ⟨s,((mem_neighbors _ _ _).1 hs).2,e⟩

abbrev Companions {n : ℕ} (r : Tracks n) := {p : Tracks n × Tracks n //
  p.1∈neighbors r (nextPencil r) ∧ p.2∈neighbors r (lastPencil r) ∧
    crossTime r p.1=crossTime r p.2}

noncomputable def sharedTime {n : ℕ} (r : Tracks n) (p : Companions r) :
    ↥(timesOf r (nextPencil r) ∩ timesOf r (lastPencil r)) :=
  ⟨crossTime r p.val.1,Finset.mem_inter.mpr
    ⟨(mem_times _ _ _).2 ⟨_,p.property.1,rfl⟩,(mem_times _ _ _).2 ⟨_,p.property.2.1,p.property.2.2.symm⟩⟩⟩

noncomputable def sharedEquiv {n : ℕ} (r : Tracks n) :
    Companions r ≃ ↥(timesOf r (nextPencil r) ∩ timesOf r (lastPencil r)) := by
  apply Equiv.ofBijective (sharedTime r)
  constructor
  · intro x y e
    have eq:=congrArg Subtype.val e
    change crossTime r x.val.1=crossTime r y.val.1 at eq
    exact Subtype.ext (Prod.ext (time_injective _ _ x.property.1 y.property.1 eq)
      (time_injective _ _ x.property.2.1 y.property.2.1 (x.property.2.2.symm.trans (eq.trans y.property.2.2))))
  · rintro ⟨t,ht⟩
    obtain ⟨a,b⟩:=Finset.mem_inter.mp ht
    obtain ⟨s,hs,se⟩:=(mem_times _ _ _).1 a
    obtain ⟨u,hu,ue⟩:=(mem_times _ _ _).1 b
    exact ⟨⟨(s,u),hs,hu,se.trans ue.symm⟩,Subtype.ext se⟩

theorem cuts_and_companions {n : ℕ} (r : Tracks n) :
    (cuts r).card+Nat.card (Companions r)=(neighbors r (nextPencil r)).card+(neighbors r (lastPencil r)).card := by
  rw [cuts_union,Nat.card_congr (sharedEquiv r),Nat.card_eq_finsetCard,Finset.card_union_add_card_inter,
    time_count,time_count]

end ThreeRays.Edges


namespace ThreeRays.Edges
open ThreeRays.Model Set

lemma touches_symm {n : ℕ} (r s : Tracks n) : touches r s ↔ touches s r := by
  constructor <;>rintro ⟨d,z,out,a,b⟩ <;>exact ⟨Ne.symm d,z,out,b,a⟩

lemma positive_parameter {n : ℕ} {r : Ray n} {t : ℝ} (ht : 0≤t) (away : point r t∉range origin) : 0<t := by
  rcases ht.lt_or_eq with h|h
  · exact h
  · subst t;exact False.elim (away ⟨r.1,by simp [point]⟩)

lemma active_from_next {n : ℕ} {r s : Tracks n} (e : s.val.1=r.val.1+1) (touch : touches r s) :
    reachesBoundary r.val := by
  by_contra stopped
  obtain ⟨d,z,away,a,b⟩:=touch
  have wedge:=(distinct_tracks_cross r s d away a b).2
  obtain ⟨t,_,eq,_⟩:=a
  obtain ⟨u,hu,es,_⟩:=b
  have pos:=positive_parameter hu (es ▸ away)
  have bound : point r.val (Real.sqrt 3)=point s.val 0 := by
    rw [forward_endpoint r.val (track_stopped_forward r stopped)]
    simp [point,e]
  exact pos.ne' (unique_parameters r.val s.val wedge (eq.symm.trans es) bound).2

lemma touch_active_iff {n : ℕ} (r s : Tracks n) (diff : r.val.1≠s.val.1)
    (ar : reachesBoundary r.val) (as : reachesBoundary s.val) : touches r s ↔ crosses r.val s.val := by
  constructor
  · rintro ⟨d,z,away,a,b⟩
    have w:=(distinct_tracks_cross r s d away a b).2
    obtain ⟨t,ht,eq,_⟩:=a
    have bb:=b
    obtain ⟨u,hu,es,_⟩:=bb
    exact ⟨w,t,u,positive_parameter ht (eq ▸ away),positive_parameter hu (es ▸ away),eq.symm.trans es⟩
  · rintro ⟨_,t,u,ht,hu,e⟩
    have on:t∈domain r:=by rw [domain,if_pos ar];exact ht
    obtain ⟨a,away⟩:=(interior_iff r t).1 on
    exact ⟨fun h=>diff (congrArg (fun q : Tracks n=>q.val.1) h),_,away,a,(trace_of_active as).2 ⟨u,hu.le,e⟩⟩

lemma forward_side_touch {n : ℕ} (hn : 0<n) (i j : DirectionIndex n) (side : 12*j.val.val=5*n) :
    touches (bundle 0 i) (bundle 1 j) ↔ 5*n<12*i.val.val ∧ 12*i.val.val<7*n := by
  let r:=bundle 0 i
  let s:=bundle 1 j
  have endp : point s.val (Real.sqrt 3)=origin 2:=forward_endpoint s.val side
  have stop : ¬reachesBoundary s.val:=fun h=>(reaches_iff s.val).1 h |>.1 <| side
  have rt : 0<Real.sqrt (3:ℝ):=by positivity
  constructor
  · intro h
    obtain ⟨d,z,away,a,b⟩:=h
    obtain ⟨t,ht,eq,_⟩:=a
    have bb:=b
    obtain ⟨u,hu,es,_⟩:=bb
    have v : u∈domain s:=(interior_iff s u).2 ⟨es ▸ b,es ▸ away⟩
    rw [domain,if_neg stop] at v
    have ep:=segment_parameter s.val 2 endp (u/Real.sqrt 3)
    rw [div_mul_cancel₀ _ rt.ne'] at ep
    exact (opposite_side hn i.val).1 ⟨t,u/Real.sqrt 3,positive_parameter ht (eq ▸ away),div_pos v.1 rt,
      (div_lt_one rt).2 v.2,eq.symm.trans (es.trans ep)⟩
  · intro h
    obtain ⟨t,v,ht,lo,hi,e⟩:=(opposite_side hn i.val).2 h
    let u:=v*Real.sqrt 3
    have su : u∈domain s:=by
      rw [domain,if_neg stop]
      exact ⟨mul_pos lo rt,by simpa [u] using mul_lt_mul_of_pos_right hi rt⟩
    have z:=((interior_iff s u).1 su)
    have ep : point r.val t=point s.val u:=e.trans (segment_parameter s.val 2 endp v).symm
    have ra : reachesBoundary r.val:= (reaches_iff _).2 ⟨fun bad=>by change 12*i.val.val=5*n at bad;omega,
      fun bad=>by change 12*i.val.val=7*n at bad;omega⟩
    change touches r s
    refine ⟨fun h=>?_,_,z.2,(trace_of_active ra).2 ⟨t,ht.le,ep.symm⟩,z.1⟩
    have impossible:=congrArg (fun x : Tracks n=>x.val.1) h
    exact (by decide : (0:Fin 3)≠1) impossible

end ThreeRays.Edges


namespace ThreeRays.Edges
open ThreeRays.Model

def localIndex {n : ℕ} (r : Tracks n) : DirectionIndex n := ⟨r.val.2,r.property⟩

lemma bundle_rotate {n : ℕ} (k a : Fin 3) (i : DirectionIndex n) :
    rotateTrack k (bundle a i)=bundle (a+k) i := rfl

lemma between {n : ℕ} (a : Fin 3) (i j : DirectionIndex n) :
    touches (bundle a i) (bundle (a+1) j) ↔ touches (bundle 0 i) (bundle 1 j) := by
  simpa only [bundle_rotate,zero_add,add_comm 1 a] using rotate_touches a (bundle 0 i) (bundle 1 j)

abbrev BasePair (n : ℕ) := {ij : DirectionIndex n × DirectionIndex n // touches (bundle 0 ij.1) (bundle 1 ij.2)}
abbrev NextIncidences (n : ℕ) := (r : Tracks n) × ↥(neighbors r (nextPencil r))
abbrev LastIncidences (n : ℕ) := (r : Tracks n) × ↥(neighbors r (lastPencil r))

lemma next_touch {n : ℕ} (r s : Tracks n) (h : s∈neighbors r (nextPencil r)) :
    touches (bundle 0 (localIndex r)) (bundle 1 (localIndex s)) := by
  obtain ⟨e,t⟩:=(mem_neighbors _ _ _).1 h
  apply (between r.val.1 _ _).1
  have es : bundle (r.val.1+1) (localIndex s)=s:=Subtype.ext (Prod.ext e.symm rfl)
  rwa [es]

noncomputable def nextEquiv (n : ℕ) : NextIncidences n ≃ Fin 3 × BasePair n where
  toFun p:=(p.1.val.1,⟨(localIndex p.1,localIndex p.2.val),next_touch _ _ p.2.property⟩)
  invFun p:=⟨bundle p.1 p.2.val.1,bundle (p.1+1) p.2.val.2,
    (mem_neighbors _ _ _).2 ⟨rfl,(between p.1 _ _).2 p.2.property⟩⟩
  left_inv p:=by
    rcases p with ⟨⟨⟨a,i⟩,hi⟩,⟨⟨⟨b,j⟩,hj⟩,h⟩⟩
    have e:=(mem_neighbors _ _ _).1 h |>.1
    change b=a+1 at e
    subst b;rfl
  right_inv p:=rfl

lemma reverse_neighbor {n : ℕ} (r s : Tracks n) :
    s∈neighbors r (lastPencil r) ↔ r∈neighbors s (nextPencil s) := by
  rw [mem_neighbors,mem_neighbors,touches_symm r s]
  have eq : ∀ a b : Fin 3, b=a+2 ↔ a=b+1:=by decide
  exact and_congr_left (fun _=>eq _ _)

noncomputable def swapNeighbors (n : ℕ) : LastIncidences n ≃ NextIncidences n where
  toFun p:=⟨p.2.val,p.1,(reverse_neighbor _ _).1 p.2.property⟩
  invFun p:=⟨p.2.val,p.1,(reverse_neighbor _ _).2 p.2.property⟩
  left_inv p:=rfl
  right_inv p:=rfl

theorem next_pair_count (n : ℕ) :
    (∑ r : Tracks n, (neighbors r (nextPencil r)).card)=3*Nat.card (BasePair n) := by
  have e:=Nat.card_congr (nextEquiv n)
  change Nat.card ((r : Tracks n) × ↥(neighbors r (nextPencil r)))=_ at e
  simpa only [Nat.card_sigma,Nat.card_eq_finsetCard,Nat.card_prod,Nat.card_fin] using e

theorem last_pair_count (n : ℕ) :
    (∑ r : Tracks n, (neighbors r (lastPencil r)).card)=3*Nat.card (BasePair n) := by
  have e:=Nat.card_congr ((swapNeighbors n).trans (nextEquiv n))
  change Nat.card ((r : Tracks n) × ↥(neighbors r (lastPencil r)))=_ at e
  simpa only [Nat.card_sigma,Nat.card_eq_finsetCard,Nat.card_prod,Nat.card_fin] using e

end ThreeRays.Edges


namespace ThreeRays.Edges
open ThreeRays.Model Set

def common {n : ℕ} (r s t : Tracks n) : Prop :=
  ∃ z : ℂ, z∉range origin ∧ z∈trace r.val ∧ z∈trace s.val ∧ z∈trace t.val

lemma rotate_common {n : ℕ} (k : Fin 3) (r s t : Tracks n) :
    common (rotateTrack k r) (rotateTrack k s) (rotateTrack k t) ↔ common r s t := by
  have ne : origin k≠0:=Complex.exp_ne_zero _
  constructor
  · rintro ⟨z,away,a,b,c⟩
    let w:=z/origin k
    have e : origin k*w=z:=by dsimp [w];field_simp
    rw [←e] at away a b c
    exact ⟨w,fun h=>away ((rotate_origins k w).2 h),(rotate_trace k r w).1 a,
      (rotate_trace k s w).1 b,(rotate_trace k t w).1 c⟩
  · rintro ⟨z,away,a,b,c⟩
    exact ⟨origin k*z,fun e=>away ((rotate_origins k z).1 e),
      (rotate_trace _ _ _).2 a,(rotate_trace _ _ _).2 b,(rotate_trace _ _ _).2 c⟩

lemma cyclic_common {n : ℕ} (a : Fin 3) (i j k : DirectionIndex n) :
    common (bundle a i) (bundle (a+1) j) (bundle (a+2) k) ↔
    common (bundle 0 i) (bundle 1 j) (bundle 2 k) := by
  simpa only [bundle_rotate,zero_add,add_comm 1 a,add_comm 2 a] using
    rotate_common a (bundle 0 i) (bundle 1 j) (bundle 2 k)

lemma pair_companion {n : ℕ} (r s t : Tracks n) :
    (s∈neighbors r (nextPencil r) ∧ t∈neighbors r (lastPencil r) ∧ crossTime r s=crossTime r t) ↔
    s.val.1=nextPencil r ∧ t.val.1=lastPencil r ∧ common r s t := by
  rw [mem_neighbors,mem_neighbors]
  constructor
  · rintro ⟨⟨a,hs⟩,⟨b,ht⟩,e⟩
    have sp:=touch_point hs
    have tp:=touch_point ht
    dsimp only at sp tp
    rw [e] at sp
    exact ⟨a,b,_,sp.1,sp.2.1,sp.2.2,tp.2.2⟩
  · rintro ⟨a,b,z,away,hr,hs,ht⟩
    have ne : ∀ x : Fin 3, x≠x+1 ∧ x≠x+2:=by decide
    have rs : r≠s:=fun e=>(ne r.val.1).1 ((congrArg (fun p : Tracks n=>p.val.1) e).trans a)
    have rt : r≠t:=fun e=>(ne r.val.1).2 ((congrArg (fun p : Tracks n=>p.val.1) e).trans b)
    exact ⟨⟨a,rs,z,away,hr,hs⟩,⟨b,rt,z,away,hr,ht⟩,(left_parameter r.val).injective
      ((touching_position rs away hr hs).trans (touching_position rt away hr ht).symm)⟩

abbrev BaseTriple (n : ℕ) := {p : DirectionIndex n × DirectionIndex n × DirectionIndex n //
  common (bundle 0 p.1) (bundle 1 p.2.1) (bundle 2 p.2.2)}

lemma companion_common {n : ℕ} (r : Tracks n) (p : Companions r) :
    common (bundle 0 (localIndex r)) (bundle 1 (localIndex p.val.1)) (bundle 2 (localIndex p.val.2)) := by
  obtain ⟨a,b,h⟩:=(pair_companion _ _ _).1 p.property
  apply (cyclic_common r.val.1 _ _ _).1
  have e : bundle (r.val.1+1) (localIndex p.val.1)=p.val.1:=Subtype.ext (Prod.ext a.symm rfl)
  have f : bundle (r.val.1+2) (localIndex p.val.2)=p.val.2:=Subtype.ext (Prod.ext b.symm rfl)
  rwa [e,f]

noncomputable def tripleEquiv (n : ℕ) : ((r : Tracks n) × Companions r) ≃ Fin 3 × BaseTriple n where
  toFun p:=(p.1.val.1,⟨(localIndex p.1,localIndex p.2.val.1,localIndex p.2.val.2),companion_common _ _⟩)
  invFun p:=⟨bundle p.1 p.2.val.1,⟨(bundle (p.1+1) p.2.val.2.1,bundle (p.1+2) p.2.val.2.2),
    (pair_companion _ _ _).2 ⟨rfl,rfl,(cyclic_common p.1 _ _ _).2 p.2.property⟩⟩⟩
  left_inv p:=by
    rcases p with ⟨⟨⟨a,i⟩,hi⟩,⟨⟨⟨⟨b,j⟩,hj⟩,⟨⟨c,k⟩,hk⟩⟩,h⟩⟩
    obtain ⟨u,v,_⟩:=(pair_companion _ _ _).1 h
    change b=a+1 at u
    change c=a+2 at v
    subst b;subst c;rfl
  right_inv p:=rfl

theorem all_companions (n : ℕ) :
    (∑ r : Tracks n, Nat.card (Companions r))=3*Nat.card (BaseTriple n) := by
  have e:=Nat.card_congr (tripleEquiv n)
  simpa only [Nat.card_sigma,Nat.card_prod,Nat.card_fin] using e

theorem geometric_subdivision (n : ℕ) :
    (Nat.card (ConnectedComponents ↥(drawing n\vertex n)):ℤ) =
      Fintype.card (Tracks n)+6*(Nat.card (BasePair n):ℤ)-3*(Nat.card (BaseTriple n):ℤ) := by
  have sums:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun (r : Tracks n) _=>cuts_and_companions r)
  simp only [Finset.sum_add_distrib,next_pair_count,last_pair_count,all_companions] at sums
  rw [actual_subdivision]
  omega

end ThreeRays.Edges


namespace ThreeRays.Edges
open ThreeRays.Model Set

abbrev ProperPairs (n : ℕ) := {p : Fin n × Fin n // hit (0,p.1) (1,p.2)}
abbrev Sector (n : ℕ) := {i : Fin n // 5*n<12*i.val ∧ 12*i.val<7*n}
abbrev Forward (n : ℕ) := {j : Fin n // 12*j.val=5*n}

lemma base_pair_cases {n : ℕ} (hn : 0<n) (i j : DirectionIndex n) :
    touches (bundle 0 i) (bundle 1 j) ↔
    hit (0,i.val) (1,j.val) ∨ ((5*n<12*i.val.val ∧ 12*i.val.val<7*n) ∧ 12*j.val.val=5*n) := by
  have geom:=hit_geometric hn (bundle 0 i).val (bundle 1 j).val (by decide : (0:Fin 3)≠1)
  constructor
  · intro h
    by_cases f : 12*j.val.val=5*n
    · exact Or.inr ⟨(forward_side_touch hn i j f).1 h,f⟩
    · have x:=active_from_next (by rfl) h
      have y : reachesBoundary (bundle 1 j).val:=(reaches_iff _).2 ⟨f,j.property⟩
      exact Or.inl (geom.2 ⟨x,y,(touch_active_iff _ _ (by decide : (0:Fin 3)≠1) x y).1 h⟩)
  · rintro (proper|⟨sector,forward⟩)
    · obtain ⟨x,y,cp⟩:=geom.1 proper
      exact (touch_active_iff _ _ (by decide : (0:Fin 3)≠1) x y).2 cp
    · exact (forward_side_touch hn _ _ forward).2 sector

def active_indices {n : ℕ} (p : ProperPairs n) :
    PairCount.active n p.val.1.val ∧ PairCount.active n p.val.2.val := ⟨p.property.1,p.property.2.1⟩

def regularPair {n : ℕ} (hn : 0<n) (p : ProperPairs n) : BasePair n :=
  ⟨(⟨p.val.1,(active_indices p).1.2⟩,⟨p.val.2,(active_indices p).2.2⟩),
    (base_pair_cases hn _ _).2 (Or.inl p.property)⟩

def trianglePair {n : ℕ} (hn : 0<n) (p : Sector n × Forward n) : BasePair n :=
  ⟨(⟨p.1.val,p.1.property.2.ne⟩,⟨p.2.val,by have h:=p.2.property;omega⟩),
    (base_pair_cases hn _ _).2 (Or.inr ⟨p.1.property,p.2.property⟩)⟩

noncomputable def splitBasePair (n : ℕ) (hn : 0<n) : BasePair n ≃ ProperPairs n ⊕ (Sector n × Forward n) := by
  classical
  exact {
    toFun := fun p=>if h : 12*p.val.2.val.val=5*n
      then Sum.inr (⟨p.val.1.val,(forward_side_touch hn _ _ h).1 p.property⟩,⟨p.val.2.val,h⟩)
      else Sum.inl ⟨(p.val.1.val,p.val.2.val),((base_pair_cases hn _ _).1 p.property).resolve_right (fun e=>h e.2)⟩
    invFun := Sum.elim (regularPair hn) (trianglePair hn)
    left_inv := by
      intro p
      by_cases h : 12*p.val.2.val.val=5*n <;>simp [h,regularPair,trianglePair]
    right_inv := by
      rintro (p|p)
      · have h:= (active_indices p).2.1
        simpa [regularPair,h]
      · simp [trianglePair,p.2.property]
  }

lemma sector_count (k : ℕ) :
    Nat.card (Sector (12*k))=2*k-1 := by
  let e : Sector (12*k) ≃ ↥(Finset.Ioo (5*k) (7*k)) :=
    {toFun:=fun x=>⟨x.val.val,Finset.mem_Ioo.mpr (by have h:=x.property;omega)⟩
     invFun:=fun x=>⟨⟨x.val,by have h:=Finset.mem_Ioo.mp x.property;omega⟩,by change 5*(12*k)<12*x.val ∧ 12*x.val<7*(12*k);have h:=Finset.mem_Ioo.mp x.property;omega⟩
     left_inv:=fun _=>rfl,right_inv:=fun _=>rfl}
  rw [Nat.card_congr e,Nat.card_eq_finsetCard,Nat.card_Ioo]
  omega

lemma forward_count (n : ℕ) (hn : 0<n) : Nat.card (Forward n)=if 12∣n then 1 else 0 := by
  by_cases h : 12∣n
  · obtain ⟨k,rfl⟩:=h
    let b : Forward (12*k):=⟨⟨5*k,by omega⟩,by dsimp;omega⟩
    letI : Unique (Forward (12*k)):=⟨⟨b⟩,fun x=>by
      apply Subtype.ext;apply Fin.ext
      change x.val.val=5*k
      have H:=x.property;omega⟩
    simp [Nat.card_eq_one_iff_unique]
  · letI : IsEmpty (Forward n):=⟨fun x=>by have e:=x.property;omega⟩
    simp [h,Nat.card_of_isEmpty]

lemma corrected_pair_count (n : ℕ) (hn : 3≤n) :
    (Nat.card (BasePair n):ℤ)=Nat.card (ProperPairs n)+
      (if 12∣n then (n:ℤ)/6-1 else 0) := by
  have positive : 0<n:=by omega
  letI : Finite (ProperPairs n):=Finite.of_injective _ Subtype.val_injective
  have e:=Nat.card_congr (splitBasePair n positive)
  rw [Nat.card_sum,Nat.card_prod,forward_count n positive] at e
  by_cases h : 12∣n
  · obtain ⟨k,rfl⟩:=h
    rw [sector_count] at e
    simp at e ⊢
    omega
  · simp [h] at e ⊢;exact_mod_cast e

end ThreeRays.Edges


namespace ThreeRays
open ThreeRays.Model
open ComplexConjugate

noncomputable def radial {n : ℕ} (i : Fin n) := turn i.val n ^ 2
noncomputable def rotation := turn 1 3

lemma rotation_sq : rotation^2=origin 2 := by
  change turn 1 3 ^ 2 = turn 2 3
  rw [pow_two,←turn_add]
lemma rotation_cube : rotation^3=1 := by
  calc
    rotation^3 = turn 3 3 := by
      change turn 1 3 ^ 3 = turn 3 3
      rw [pow_succ,pow_two,←turn_add,←turn_add]
    _ = 1 := full_turn (by decide)
lemma rotation_ne_one : rotation≠1 := by
  intro h
  have e : turn 1 3=turn 0 3 := by rw [turn_zero]; exact h
  exact (by decide : ¬3*1=0*3) ((turn_eq_iff (by decide : 1 < 3) (by decide : 0 < 3)).1 e)

lemma origin_data {n : ℕ} (s : Fin 3) (i : Fin n) :
    slope (s,i)=origin s^2*radial i ∧ intercept (s,i)=origin s*(1-radial i) := by
  have unit : origin s*conj (origin s)=1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, origin,turn_norm]
    norm_num
  constructor
  · simp only [slope,direction,radial,mul_pow]
  · unfold intercept slope direction radial
    linear_combination -(origin s * turn i.val n^2)*unit

lemma radial_determinant {n : ℕ} (i j k : Fin n) :
    determinant (0,i) (1,j) (2,k) = (rotation^2-rotation) *
      (radial i+radial j+radial k-radial i*radial j-radial j*radial k-radial k*radial i) := by
  have o0 : origin 0=1 := turn_zero 3
  have o1 : origin 1=rotation := rfl
  have z4 : rotation^4=rotation := by rw [pow_succ,rotation_cube,one_mul]
  have z5 : rotation^5=rotation^2 := by rw [pow_succ,z4,pow_two]
  unfold determinant
  simp only [(origin_data 0 i).1,(origin_data 0 i).2,(origin_data 1 j).1,(origin_data 1 j).2,
    (origin_data 2 k).1,(origin_data 2 k).2,o0,o1,←rotation_sq]
  ring_nf
  simp only [z4,z5]
  ring

/-- For three distinct pencils of rays, line concurrency reduces to one symmetric
vanishing sum of six roots of unity whose exponents are linear in the ray indices. -/
theorem six_root_criterion {n : ℕ} (i j k : Fin n) :
    determinant (0,i) (1,j) (2,k) = 0 ↔
      radial i+radial j+radial k = radial i*radial j+radial j*radial k+radial k*radial i := by
  have nonzero : rotation^2-rotation≠0 := by
    rw [show rotation^2-rotation=rotation*(rotation-1) by ring]
    exact mul_ne_zero (Complex.exp_ne_zero _) (sub_ne_zero.mpr rotation_ne_one)
  rw [radial_determinant,mul_eq_zero]
  constructor
  · intro h
    have := h.resolve_left nonzero
    linear_combination this
  · intro h
    right
    linear_combination h

end ThreeRays


namespace ThreeRays.Edges
open ThreeRays.Model Set

lemma unequal_slopes {n : ℕ} {r s : Ray n} (w : wedge (direction r) (direction s)≠0) : slope r≠slope s := by
  intro e
  apply w
  unfold slope at e
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with h|h
  · rw [h,wedge_self]
  · rw [h];simp [wedge];ring

lemma distinct_origins {n : ℕ} {r s : Tracks n} (d : r.val.1≠s.val.1) : r≠s :=
  fun e=>d (congrArg (fun x:Tracks n=>x.val.1) e)

theorem common_criterion {n : ℕ} (r s t : Tracks n) (rs : r≠s) (rt : r≠t) (st : s≠t) :
    common r s t ↔ touches r s ∧ touches r t ∧ touches s t ∧ determinant r.val s.val t.val=0 := by
  constructor
  · rintro ⟨z,away,a,b,c⟩
    have wedge:=(distinct_tracks_cross r s rs away a b).2
    refine ⟨⟨rs,z,away,a,b⟩,⟨rt,z,away,a,c⟩,⟨st,z,away,b,c⟩,(third_line_iff a b (unequal_slopes wedge)).1 ?_⟩
    obtain ⟨u,_,e,_⟩:=c
    exact ⟨u,e⟩
  · rintro ⟨⟨_,z,away,a,b⟩,⟨_,w,wo,wa,wt⟩,_,det⟩
    have wedge:=(distinct_tracks_cross r s rs away a b).2
    have ac:=(distinct_tracks_cross r t rt wo wa wt).2
    obtain ⟨u,ez⟩:=(third_line_iff a b (unequal_slopes wedge)).2 det
    have a':=a
    have b':=wt
    obtain ⟨v,_,ezr,_⟩:=a'
    obtain ⟨p,_,ewr,_⟩:=wa
    obtain ⟨q,_,ewt,_⟩:=b'
    have same:=(unique_parameters r.val t.val ac (ezr.symm.trans ez) (ewr.symm.trans ewt)).1
    have zw:z=w:=ezr.trans ((congrArg (point r.val) same).trans ewr.symm)
    exact ⟨z,away,a,b,zw ▸ wt⟩

def tripleHit {n : ℕ} (p : Fin n × Fin n × Fin n) : Prop :=
  let i:=p.1
  let j:=p.2.1
  let k:=p.2.2
  hit (0,i) (1,j) ∧ hit (0,i) (2,k) ∧ hit (1,j) (2,k) ∧
    radial i+radial j+radial k=radial i*radial j+radial j*radial k+radial k*radial i

abbrev ProperTriples (n : ℕ) := {p : Fin n × Fin n × Fin n // tripleHit p}

theorem base_triple_test {n : ℕ} (hn : 0<n) (i j k : DirectionIndex n) :
    common (bundle 0 i) (bundle 1 j) (bundle 2 k) ↔ tripleHit (i.val,j.val,k.val) := by
  let r:=bundle 0 i
  let s:=bundle 1 j
  let t:=bundle 2 k
  have d : r.val.1≠s.val.1:=(by decide : (0:Fin 3)≠1)
  have e : r.val.1≠t.val.1:=(by decide : (0:Fin 3)≠2)
  have f : s.val.1≠t.val.1:=(by decide : (1:Fin 3)≠2)
  have A:=hit_geometric hn r.val s.val d
  have B:=hit_geometric hn r.val t.val e
  have C:=hit_geometric hn s.val t.val f
  have E:=common_criterion r s t (distinct_origins d) (distinct_origins e) (distinct_origins f)
  change common r s t ↔ hit r.val s.val ∧ hit r.val t.val ∧ hit s.val t.val ∧ _
  rw [E,A,B,C,←six_root_criterion i.val j.val k.val]
  constructor
  · rintro ⟨ab,ac,bc,det⟩
    have ar:=active_from_next (by rfl) ab
    have bs:=active_from_next (by rfl) bc
    have ct:=active_from_next (by change (0:Fin 3)=2+1;decide) ((touches_symm r t).1 ac)
    exact ⟨⟨ar,bs,(touch_active_iff _ _ d ar bs).1 ab⟩,⟨ar,ct,(touch_active_iff _ _ e ar ct).1 ac⟩,
      ⟨bs,ct,(touch_active_iff _ _ f bs ct).1 bc⟩,det⟩
  · rintro ⟨⟨ar,bs,ab⟩,⟨_,ct,ac⟩,⟨_,_,bc⟩,det⟩
    exact ⟨(touch_active_iff _ _ d ar bs).2 ab,(touch_active_iff _ _ e ar ct).2 ac,
      (touch_active_iff _ _ f bs ct).2 bc,det⟩

def restrictTriple {n : ℕ} (p : ProperTriples n) : DirectionIndex n × DirectionIndex n × DirectionIndex n :=
  (⟨p.val.1,p.property.1.1.2⟩,⟨p.val.2.1,p.property.1.2.1.2⟩,⟨p.val.2.2,p.property.2.1.2.1.2⟩)

def tripleCountEquiv (n : ℕ) (hn : 0<n) : BaseTriple n ≃ ProperTriples n where
  toFun p:=⟨(p.val.1.val,p.val.2.1.val,p.val.2.2.val),(base_triple_test hn _ _ _).1 p.property⟩
  invFun p:=⟨restrictTriple p,(base_triple_test hn _ _ _).2 p.property⟩
  left_inv _:=rfl
  right_inv _:=rfl

end ThreeRays.Edges


/- The directions are represented on a circle of 12n angle units. A proper
intersection between two unbounded rays is determined by the signs of three
sines. For a triple, equilateral rotation symmetry gives the six-root relation.
The finite boundary correction at multiples of twelve includes the three
segments joining the origins. -/
namespace ThreeRays.Reduction
open ThreeRays.Model

/- Graph subdivision in terms of the proper pair and triple crossings. -/
def H1 : Prop := ∀ n : ℕ, 3 ≤ n →
  let sign := fun t : ℤ =>
    let x := t % (12*(n:ℤ))
    if x=0 ∨ x=6*(n:ℤ) then (0:ℤ) else if x<6*(n:ℤ) then 1 else -1
  let active := fun i : ℕ => 12*i≠5*n ∧ 12*i≠7*n
  let hit := fun (s i v j : ℕ) =>
    let a : ℤ := 4*(n:ℤ)*s+12*i
    let b : ℤ := 4*(n:ℤ)*v+12*j
    let c : ℤ := 4*(n:ℤ)*s+(if v=(s+1)%3 then 5 else 7)*(n:ℤ)
    active i ∧ active j ∧ sign (b-a)≠0 ∧ sign (a-c)=sign (b-a) ∧ sign (b-c)=sign (b-a)
  let P := Nat.card {ij : Fin n × Fin n // hit 0 ij.1.val 1 ij.2.val}
  let u := fun i : Fin n => turn i.val n ^ 2
  let T := Nat.card {ijk : Fin n × Fin n × Fin n //
    let (i,j,k) := ijk
    hit 0 i.val 1 j.val ∧ hit 0 i.val 2 k.val ∧ hit 1 j.val 2 k.val ∧
      u i+u j+u k=u i*u j+u j*u k+u k*u i}
  (edgeCount n : ℤ) = (if n%12=0 then 7*(n:ℤ)-15 else 6*(n:ℤ)) + 6*(P:ℤ)-3*(T:ℤ)

/- Pair crossings between the first two pencils of unbounded rays. -/
def H2 : Prop := ∀ n : ℕ, 3 ≤ n →
  let sign := fun t : ℤ =>
    let x := t % (12*(n:ℤ))
    if x=0 ∨ x=6*(n:ℤ) then (0:ℤ) else if x<6*(n:ℤ) then 1 else -1
  let active := fun i : ℕ => 12*i≠5*n ∧ 12*i≠7*n
  let hit := fun (s i v j : ℕ) =>
    let a : ℤ := 4*(n:ℤ)*s+12*i
    let b : ℤ := 4*(n:ℤ)*v+12*j
    let c : ℤ := 4*(n:ℤ)*s+(if v=(s+1)%3 then 5 else 7)*(n:ℤ)
    active i ∧ active j ∧ sign (b-a)≠0 ∧ sign (a-c)=sign (b-a) ∧ sign (b-c)=sign (b-a)
  let P := Nat.card {ij : Fin n × Fin n // hit 0 ij.1.val 1 ij.2.val}
  12*(P:ℤ) = (let x : ℤ := n
   match n%12 with
   | 0 => 3*x^2-26*x+60
   | 1 | 11 => 3*x^2-3
   | 3 | 9 => 3*x^2-6*x+3
   | 5 | 7 => 3*x^2+9
   | 6 => 3*x^2-6*x
   | _ => 3*x^2)

/- Exact triple crossings from three ray pencils, with the unbounded directions selected. -/
def H3 : Prop := ∀ n : ℕ, 3 ≤ n →
  let sign := fun t : ℤ =>
    let x := t % (12*(n:ℤ))
    if x=0 ∨ x=6*(n:ℤ) then (0:ℤ) else if x<6*(n:ℤ) then 1 else -1
  let active := fun i : ℕ => 12*i≠5*n ∧ 12*i≠7*n
  let hit := fun (s i v j : ℕ) =>
    let a : ℤ := 4*(n:ℤ)*s+12*i
    let b : ℤ := 4*(n:ℤ)*v+12*j
    let c : ℤ := 4*(n:ℤ)*s+(if v=(s+1)%3 then 5 else 7)*(n:ℤ)
    active i ∧ active j ∧ sign (b-a)≠0 ∧ sign (a-c)=sign (b-a) ∧ sign (b-c)=sign (b-a)
  let u := fun i : Fin n => turn i.val n ^ 2
  let T := Nat.card {ijk : Fin n × Fin n × Fin n //
    let (i,j,k) := ijk
    hit 0 i.val 1 j.val ∧ hit 0 i.val 2 k.val ∧ hit 1 j.val 2 k.val ∧
      u i+u j+u k=u i*u j+u j*u k+u k*u i}
  4*(T:ℤ) = (let x : ℤ := n
   match n%12 with
   | 1 => x-1
   | 2 | 10 => 6*x-8
   | 3 => x-3
   | 5 => x+7
   | 6 => 8*x-32
   | 7 => x-7
   | 9 => x-9
   | 11 => x+1
   | 4 | 8 => if n%24=4 ∨ n%24=20 then 12*x-32 else 12*x-56
   | _ => match n%120 with
      | 0 => 14*x+28
      | 12 | 36 | 84 | 108 => 14*x-140
      | 60 => 14*x+52
      | _ => 14*x-164)

section

set_option maxHeartbeats 5000000 in
private lemma counts_to_row (n : ℕ) (E P T : ℤ)
    (edges : E = (if n%12=0 then 7*(n:ℤ)-15 else 6*(n:ℤ)) + 6*(P:ℤ)-3*(T:ℤ))
    (pairs : 12*P = (let x : ℤ := n
   match n%12 with
   | 0 => 3*x^2-26*x+60
   | 1 | 11 => 3*x^2-3
   | 3 | 9 => 3*x^2-6*x+3
   | 5 | 7 => 3*x^2+9
   | 6 => 3*x^2-6*x
   | _ => 3*x^2))
    (triples : 4*T = (let x : ℤ := n
   match n%12 with
   | 1 => x-1
   | 2 | 10 => 6*x-8
   | 3 => x-3
   | 5 => x+7
   | 6 => 8*x-32
   | 7 => x-7
   | 9 => x-9
   | 11 => x+1
   | 4 | 8 => if n%24=4 ∨ n%24=20 then 12*x-32 else 12*x-56
   | _ => match n%120 with
      | 0 => 14*x+28
      | 12 | 36 | 84 | 108 => 14*x-140
      | 60 => 14*x+52
      | _ => 14*x-164)) :
    (quadraticRow n).2 * E = (quadraticRow n).1 := by
  have hz12 : n%12=(n%120)%12 := by omega
  have hz24 : n%24=(n%120)%24 := by omega
  unfold quadraticRow
  simp only [hz12,hz24] at edges pairs triples ⊢
  generalize hz : n%120=j at edges pairs triples ⊢
  have bounded : j < 120 := hz ▸ Nat.mod_lt n (by decide)
  interval_cases j <;> norm_num at edges pairs triples ⊢ <;> linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 7000000 in
private lemma recurrence_of_rows (f : ℕ → ℕ)
    (data : ∀ n, 3 ≤ n → (quadraticRow n).2 * (f n : ℤ) = (quadraticRow n).1) (n : ℕ) (hn : 78 < n) :
    f n + f (n-4) + f (n-72) + f (n-76) =
    4320 + f (n-12) + f (n-16) + f (n-60) + f (n-64) := by
  let scaled := fun n : ℕ => (4 / (quadraticRow n).2) * (quadraticRow n).1
  have scale_iff (n v : ℕ) :
      (quadraticRow n).2 * (v : ℤ) = (quadraticRow n).1 ↔ 4*(v : ℤ) = scaled n := by
    unfold scaled quadraticRow
    repeat' first | split | (norm_num <;> omega)
  have third_difference (n : ℕ) :
      scaled (n+360) - 3*scaled (n+240) + 3*scaled (n+120) - scaled n = 0 := by
    unfold scaled quadraticRow
    simp only [show (n+120)%12=n%12 by omega,
      show (n+120)%24=n%24 by omega,
      show (n+120)%120=n%120 by omega,
      show (n+240)%12=n%12 by omega,
      show (n+240)%24=n%24 by omega,
      show (n+240)%120=n%120 by omega,
      show (n+360)%12=n%12 by omega,
      show (n+360)%24=n%24 by omega,
      show (n+360)%120=n%120 by omega, Nat.cast_add, Nat.cast_ofNat]
    repeat' first | split | (norm_num <;> ring)
  let defect := fun j : ℕ =>
    scaled (j+79) + scaled (j+75) + scaled (j+7) + scaled (j+3) -
        scaled (j+67) - scaled (j+63) - scaled (j+19) - scaled (j+15) - 17280
  have defect_difference (j : ℕ) :
      defect (j+360) - 3*defect (j+240) + 3*defect (j+120) - defect j = 0 := by
    have a := third_difference (j+79)
    have b := third_difference (j+75)
    have c := third_difference (j+7)
    have d := third_difference (j+3)
    have e := third_difference (j+67)
    have f := third_difference (j+63)
    have g := third_difference (j+19)
    have h := third_difference (j+15)
    unfold defect
    simp only [Nat.add_assoc, Nat.reduceAdd] at *
    linear_combination a + b + c + d - e - f - g - h
  have initial_defects: (List.range 360).all (fun j => decide (defect j = 0)) = true := by
    dsimp only [defect,scaled]
    decide +kernel
  have defect_zero (j : ℕ) : defect j = 0 := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      by_cases small : j < 360
      · exact of_decide_eq_true (List.all_eq_true.mp initial_defects j (List.mem_range.mpr small))
      · have h := defect_difference (j-360)
        rw [show j-360+360=j by omega, ih (j-360+240) (by omega), ih (j-360+120) (by omega),
          ih (j-360) (by omega)] at h
        omega
  obtain ⟨j,rfl⟩ : ∃ j, n=j+79 := ⟨n-79, by omega⟩
  have zeros := defect_zero j
  unfold defect at zeros
  have s79 := (scale_iff (j+79) (f (j+79))).1 (data (j+79) (by omega))
  have s75 := (scale_iff (j+75) (f (j+75))).1 (data (j+75) (by omega))
  have s7 := (scale_iff (j+7) (f (j+7))).1 (data (j+7) (by omega))
  have s3 := (scale_iff (j+3) (f (j+3))).1 (data (j+3) (by omega))
  have s67 := (scale_iff (j+67) (f (j+67))).1 (data (j+67) (by omega))
  have s63 := (scale_iff (j+63) (f (j+63))).1 (data (j+63) (by omega))
  have s19 := (scale_iff (j+19) (f (j+19))).1 (data (j+19) (by omega))
  have s15 := (scale_iff (j+15) (f (j+15))).1 (data (j+15) (by omega))
  simp only [show j+79-4=j+75 by omega, show j+79-72=j+7 by omega, show j+79-76=j+3 by omega, show j+79-12=j+67 by omega, show j+79-16=j+63 by omega, show j+79-60=j+19 by omega, show j+79-64=j+15 by omega]
  exact_mod_cast (show (f (j+79) : ℤ) + f (j+75) + f (j+7) + f (j+3) =
      4320 + f (j+67) + f (j+63) + f (j+19) + f (j+15) by linarith)

end

theorem main : H1 → H2 → H3 → ThreeRays.Model.prediction := by
  intro h₁ h₂ h₃
  have rows (n : ℕ) (hn : 3 ≤ n) :
      (quadraticRow n).2*(edgeCount n : ℤ)=(quadraticRow n).1 :=
    counts_to_row n _ _ _ (h₁ n hn) (h₂ n hn) (h₃ n hn)
  exact ⟨recurrence_of_rows edgeCount rows, fun n hn _ => rows n hn⟩

end ThreeRays.Reduction



namespace ThreeRays.Edges
open ThreeRays.Model

theorem edge_formula (n : ℕ) (hn : 3≤n) :
    (edgeCount n:ℤ)=(if n%12=0 then 7*(n:ℤ)-15 else 6*(n:ℤ))+
      6*(Nat.card (ProperPairs n):ℤ)-3*(Nat.card (ProperTriples n):ℤ) := by
  have pos : 0<n:=by omega
  unfold edgeCount
  rw [if_pos hn,Nat.cast_add,geometric_subdivision,track_count n pos,boundary_count,
    corrected_pair_count n hn,Nat.card_congr (tripleCountEquiv n pos)]
  by_cases h : 12∣n
  · obtain ⟨k,rfl⟩:=h
    simp
    omega
  · have ne : n%12≠0:=fun e=>h (Nat.dvd_of_mod_eq_zero e)
    simp [h,ne];omega

theorem edge_crossing_formula : ThreeRays.Reduction.H1 := by
  intro n hn
  convert edge_formula n hn using 2 <;> try rfl

end ThreeRays.Edges
namespace ThreeRays.Coordinates
open OMA.S_oeis_a338124

noncomputable abbrev coordinates := Complex.equivRealProdCLM

private theorem polar (x : ℝ) :
    coordinates (Complex.exp ((x : ℂ) * Complex.I)) = unitVector x :=
  Prod.ext (Complex.exp_ofReal_mul_I_re x) (Complex.exp_ofReal_mul_I_im x)

private theorem mapped_origin (s : Fin 3) : coordinates (Model.origin s) = startPoint s := by
  unfold Model.origin Model.turn startPoint
  rw [polar]
  congr 1
  ring

private theorem mapped_direction {n : ℕ} (r : Ray n) :
    coordinates (Model.direction r) = direction r := by
  unfold Model.direction Model.origin Model.turn direction
  rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, polar]
  congr 1
  ring

private theorem mapped_point {n : ℕ} (r : Ray n) (t : ℝ) :
    coordinates (Model.point r t) = pointAt r t := by
  unfold Model.point pointAt
  rw [← Complex.real_smul, map_add, map_smul, mapped_origin, mapped_direction]

private theorem mapped_hit {n : ℕ} (r : Ray n) (t : ℝ) (s : Fin 3) :
    pointAt r t = startPoint s ↔ Model.point r t = Model.origin s := by
  rw [← mapped_point, ← mapped_origin, coordinates.injective.eq_iff]

private theorem mapped_trace {n : ℕ} (r : Ray n) (z : ℂ) :
    z ∈ Model.trace r ↔ coordinates z ∈ rayTrace r := by
  constructor
  · rintro ⟨t, ht, rfl, tail⟩
    refine ⟨t, ht, (mapped_point r t).symm, ?_⟩
    rintro u hut ⟨hu, i, hi, hit⟩
    exact tail i u hi hu hut ((mapped_hit r u i).mp hit)
  · rintro ⟨t, ht, hz, tail⟩
    refine ⟨t, ht, coordinates.injective (hz.symm.trans (mapped_point r t).symm), ?_⟩
    rintro i u hi hu hut hit
    exact tail u hut ⟨hu, i, hi, (mapped_hit r u i).mpr hit⟩

private theorem mapped_drawing (n : ℕ) (z : ℂ) :
    z ∈ Model.drawing n ↔ coordinates z ∈ rayDrawing n := by
  simp only [Model.drawing, Set.mem_setOf_eq, rayDrawing, Set.mem_iUnion]
  exact exists_congr (fun r => mapped_trace r z)

private theorem mapped_nonparallel {n : ℕ} (r s : Ray n) :
    (Model.direction r).re * (Model.direction s).im ≠
      (Model.direction r).im * (Model.direction s).re ↔ nonparallel r s := by
  rw [nonparallel, ← mapped_direction r, ← mapped_direction s]
  rfl

private theorem mapped_vertex (n : ℕ) (z : ℂ) :
    z ∈ Model.vertex n ↔ coordinates z ∈ vertices n := by
  constructor
  · rintro (⟨i, rfl⟩ | ⟨r, s, hr, hs, nonpar⟩)
    · exact Or.inl ⟨i, (mapped_origin i).symm⟩
    · exact Or.inr ⟨r, s, (mapped_nonparallel r s).mp nonpar,
        (mapped_trace r z).mp hr, (mapped_trace s z).mp hs⟩
  · rintro (⟨i, hi⟩ | ⟨r, s, nonpar, hr, hs⟩)
    · exact Or.inl ⟨i, coordinates.injective ((mapped_origin i).trans hi)⟩
    · exact Or.inr ⟨r, s, (mapped_trace r z).mpr hr, (mapped_trace s z).mpr hs,
        (mapped_nonparallel r s).mpr nonpar⟩

private theorem mapped_boundary {n : ℕ} (r : Ray n) :
    Model.reachesBoundary r ↔ ∀ t : ℝ, ¬ hitsOtherStart r t := by
  constructor
  · rintro h t ⟨ht, i, hi, hit⟩
    exact h i t hi ht ((mapped_hit r t i).mp hit)
  · rintro h i t hi ht hit
    exact h t ⟨ht, i, hi, (mapped_hit r t i).mpr hit⟩

/-- The coordinate homeomorphism preserves every edge, including the sides of the clipping polygon. -/
theorem coordinates_preserve_edges (n : ℕ) : Model.edgeCount n = edgeCount n := by
  let e : ↥(Model.drawing n \ Model.vertex n) ≃ₜ ↥(rayDrawing n \ vertices n) :=
    coordinates.toHomeomorph.subtype (fun z =>
      and_congr (mapped_drawing n z) (not_congr (mapped_vertex n z)))
  have pieces := Nat.card_congr (ThreeRays.Edges.componentsHomeo e)
  have boundary : Nat.card {r : Ray n // Model.reachesBoundary r} = boundaryEdgeCount n :=
    Nat.card_congr (Equiv.subtypeEquivRight (fun r => mapped_boundary r))
  simp only [Model.edgeCount, edgeCount, pieces, boundary]

theorem coordinates_preserve_boundary (n : ℕ) :
    Nat.card {r : Ray n // Model.reachesBoundary r} = boundaryEdgeCount n :=
  Nat.card_congr (Equiv.subtypeEquivRight (fun r => mapped_boundary r))

end ThreeRays.Coordinates

namespace A338124Bridge
open Polynomial ThreeRays.Model

private def redSign (n : ℕ) (t : ℤ) : ℤ :=
  let x := t % (12 * (n : ℤ))
  if x = 0 ∨ x = 6 * (n : ℤ) then 0 else if x < 6 * (n : ℤ) then 1 else -1

private def redHit (n s i v j : ℕ) : Prop :=
  let a : ℤ := 4 * (n : ℤ) * s + 12 * i
  let b : ℤ := 4 * (n : ℤ) * v + 12 * j
  let c : ℤ := 4 * (n : ℤ) * s + (if v = (s + 1) % 3 then 5 else 7) * (n : ℤ)
  (12 * i ≠ 5 * n ∧ 12 * i ≠ 7 * n) ∧ (12 * j ≠ 5 * n ∧ 12 * j ≠ 7 * n) ∧
    redSign n (b - a) ≠ 0 ∧ redSign n (a - c) = redSign n (b - a) ∧
    redSign n (b - c) = redSign n (b - a)

private def r1Meet (n a b : ℕ) : Prop :=
  let x := (12 * a + 7 * n) % (12 * n)
  let y := (12 * b + 11 * n) % (12 * n)
  (12 * a ≠ 5 * n ∧ 12 * a ≠ 7 * n) ∧ (12 * b ≠ 5 * n ∧ 12 * b ≠ 7 * n) ∧
    ((0 < x ∧ x < y ∧ y < 6 * n) ∨ (6 * n < y ∧ y < x))

private lemma redSign_mod_eq (n : ℕ) (t u : ℤ) (h : t % (12 * (n : ℤ)) = u % (12 * (n : ℤ))) :
    redSign n t = redSign n u := by
  simp only [redSign, h]

private lemma redSign_of_lt {n : ℕ} {z : ℤ} (hz0 : 0 ≤ z) (hz1 : z < 12 * (n : ℤ)) :
    redSign n z = if z = 0 ∨ z = 6 * (n : ℤ) then 0 else if z < 6 * (n : ℤ) then 1 else -1 := by
  unfold redSign
  dsimp only
  rw [Int.emod_eq_of_lt hz0 hz1]

private lemma redSign_add_six (n : ℕ) (hn : 0 < n) (t : ℤ) :
    redSign n (t + 6 * (n : ℤ)) = -redSign n t := by
  have hm : (0 : ℤ) < 12 * (n : ℤ) := by omega
  set r := t % (12 * (n : ℤ))
  have hr0 : 0 ≤ r := Int.emod_nonneg t hm.ne'
  have hr1 : r < 12 * (n : ℤ) := Int.emod_lt_of_pos t hm
  have hmod : (t + 6 * (n : ℤ)) % (12 * (n : ℤ)) =
      if r < 6 * (n : ℤ) then r + 6 * (n : ℤ) else r - 6 * (n : ℤ) := by
    have h1 : (t + 6 * (n : ℤ)) % (12 * (n : ℤ)) = (r + 6 * (n : ℤ)) % (12 * (n : ℤ)) := by
      simp only [Int.add_emod, Int.emod_emod, r]
    rw [h1]
    split_ifs with hlt
    · exact Int.emod_eq_of_lt (by omega) (by omega)
    · have : r + 6 * (n : ℤ) = (r - 6 * (n : ℤ)) + 12 * (n : ℤ) := by ring
      rw [this, Int.add_emod_right]
      exact Int.emod_eq_of_lt (by omega) (by omega)
  have ht_eq : redSign n t = redSign n r := redSign_mod_eq n t r (Int.emod_eq_of_lt hr0 hr1).symm
  rw [ht_eq, redSign_of_lt hr0 hr1]
  split_ifs at hmod with hlt
  · rw [redSign_mod_eq n (t + 6 * (n : ℤ)) (r + 6 * (n : ℤ)) (hmod.trans (Int.emod_eq_of_lt (by omega) (by omega)).symm),
        redSign_of_lt (by omega) (by omega)]
    split_ifs <;> omega
  · rw [redSign_mod_eq n (t + 6 * (n : ℤ)) (r - 6 * (n : ℤ)) (hmod.trans (Int.emod_eq_of_lt (by omega) (by omega)).symm),
        redSign_of_lt (by omega) (by omega)]
    split_ifs <;> omega

private lemma redSign_neg (n : ℕ) (hn : 0 < n) (t : ℤ) :
    redSign n (-t) = -redSign n t := by
  have hm : (0 : ℤ) < 12 * (n : ℤ) := by omega
  set r := t % (12 * (n : ℤ))
  have hr0 : 0 ≤ r := Int.emod_nonneg t hm.ne'
  have hr1 : r < 12 * (n : ℤ) := Int.emod_lt_of_pos t hm
  have hq : 12 * (n : ℤ) * (t / (12 * (n : ℤ))) + r = t := Int.mul_ediv_add_emod t (12 * (n : ℤ))
  have ht_eq : redSign n t = redSign n r := redSign_mod_eq n t r (Int.emod_eq_of_lt hr0 hr1).symm
  rw [ht_eq, redSign_of_lt hr0 hr1]
  by_cases hr : r = 0
  · have hnt : (-t) % (12 * (n : ℤ)) = 0 := by
      have : -t = (12 * (n : ℤ)) * (-(t / (12 * (n : ℤ)))) := by linear_combination hq - hr
      rw [this, Int.mul_emod_right]
    rw [redSign_mod_eq n (-t) 0 (hnt.trans (Int.emod_eq_of_lt le_rfl hm).symm),
        redSign_of_lt le_rfl hm]
    simp [hr]
  · have hnt : (-t) % (12 * (n : ℤ)) = (12 * (n : ℤ) - r) % (12 * (n : ℤ)) := by
      have : -t = (12 * (n : ℤ) - r) + (12 * (n : ℤ)) * (-(t / (12 * (n : ℤ))) - 1) := by
        linear_combination hq
      rw [this, Int.add_mul_emod_self_left]
    rw [redSign_mod_eq n (-t) (12 * (n : ℤ) - r) hnt, redSign_of_lt (by omega) (by omega)]
    split_ifs <;> omega

private lemma redSign_eq_one_iff {n : ℕ} {z : ℤ} (hz0 : 0 ≤ z) (hz1 : z < 12 * (n : ℤ)) :
    redSign n z = 1 ↔ 0 < z ∧ z < 6 * (n : ℤ) := by
  rw [redSign_of_lt hz0 hz1]
  split_ifs with h1 h2
  · constructor
    · intro h; norm_num at h
    · intro ⟨h3, h4⟩; rcases h1 with rfl | rfl <;> omega
  · constructor
    · intro _; exact ⟨by omega, h2⟩
    · intro _; rfl
  · constructor
    · intro h; norm_num at h
    · intro ⟨_, h4⟩; omega

private lemma redSign_eq_neg_one_iff {n : ℕ} {z : ℤ} (hz0 : 0 ≤ z) (hz1 : z < 12 * (n : ℤ)) :
    redSign n z = -1 ↔ 6 * (n : ℤ) < z ∧ z < 12 * (n : ℤ) := by
  rw [redSign_of_lt hz0 hz1]
  split_ifs with h1 h2
  · constructor
    · intro h; norm_num at h
    · intro ⟨h3, _⟩; rcases h1 with rfl | rfl <;> omega
  · constructor
    · intro h; norm_num at h
    · intro ⟨h3, _⟩; omega
  · constructor
    · intro _; exact ⟨by omega, hz1⟩
    · intro _; rfl

private lemma redSign_ne_zero_iff {n : ℕ} {z : ℤ} (hz0 : 0 ≤ z) (hz1 : z < 12 * (n : ℤ)) :
    redSign n z ≠ 0 ↔ redSign n z = 1 ∨ redSign n z = -1 := by
  rw [redSign_of_lt hz0 hz1]
  split_ifs <;> simp

private lemma sign_triple_iff (n : ℕ) (hn : 0 < n) (x y : ℕ)
    (hx : x < 12 * n) (hy : y < 12 * n) :
    (redSign n ((y : ℤ) - (x : ℤ)) ≠ 0 ∧
      redSign n (x : ℤ) = redSign n ((y : ℤ) - (x : ℤ)) ∧
      redSign n (y : ℤ) = redSign n ((y : ℤ) - (x : ℤ))) ↔
    ((0 < x ∧ x < y ∧ y < 6 * n) ∨ (6 * n < y ∧ y < x)) := by
  have hx0 : (0 : ℤ) ≤ (x : ℤ) := by omega
  have hx1 : (x : ℤ) < 12 * (n : ℤ) := by omega
  have hy0 : (0 : ℤ) ≤ (y : ℤ) := by omega
  have hy1 : (y : ℤ) < 12 * (n : ℤ) := by omega
  by_cases hle : x ≤ y
  · have hd0 : (0 : ℤ) ≤ (y : ℤ) - (x : ℤ) := by omega
    have hd1 : (y : ℤ) - (x : ℤ) < 12 * (n : ℤ) := by omega
    constructor
    · rintro ⟨hne, hrx, hry⟩
      rcases (redSign_ne_zero_iff hd0 hd1).mp hne with h1 | hm1
      · rw [h1] at hrx hry
        have := (redSign_eq_one_iff hd0 hd1).mp h1
        have := (redSign_eq_one_iff hx0 hx1).mp hrx
        have := (redSign_eq_one_iff hy0 hy1).mp hry
        left; omega
      · rw [hm1] at hrx hry
        have := (redSign_eq_neg_one_iff hd0 hd1).mp hm1
        have := (redSign_eq_neg_one_iff hx0 hx1).mp hrx
        have := (redSign_eq_neg_one_iff hy0 hy1).mp hry
        omega
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2⟩)
      · have hdx : redSign n ((y : ℤ) - (x : ℤ)) = 1 := (redSign_eq_one_iff hd0 hd1).mpr (by omega)
        have hrx : redSign n (x : ℤ) = 1 := (redSign_eq_one_iff hx0 hx1).mpr (by omega)
        have hry : redSign n (y : ℤ) = 1 := (redSign_eq_one_iff hy0 hy1).mpr (by omega)
        rw [hdx, hrx, hry]; decide
      · omega
  · set d := (y : ℤ) - (x : ℤ) + 12 * (n : ℤ)
    have hdeq : redSign n ((y : ℤ) - (x : ℤ)) = redSign n d :=
      redSign_mod_eq n _ d (Int.add_emod_right _ _).symm
    have hd0 : (0 : ℤ) ≤ d := by omega
    have hd1 : d < 12 * (n : ℤ) := by omega
    rw [hdeq]
    constructor
    · rintro ⟨hne, hrx, hry⟩
      rcases (redSign_ne_zero_iff hd0 hd1).mp hne with h1 | hm1
      · rw [h1] at hrx hry
        have := (redSign_eq_one_iff hd0 hd1).mp h1
        have := (redSign_eq_one_iff hx0 hx1).mp hrx
        have := (redSign_eq_one_iff hy0 hy1).mp hry
        omega
      · rw [hm1] at hrx hry
        have := (redSign_eq_neg_one_iff hd0 hd1).mp hm1
        have := (redSign_eq_neg_one_iff hx0 hx1).mp hrx
        have := (redSign_eq_neg_one_iff hy0 hy1).mp hry
        right; omega
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2⟩)
      · omega
      · have hdx : redSign n d = -1 := (redSign_eq_neg_one_iff hd0 hd1).mpr (by omega)
        have hrx : redSign n (x : ℤ) = -1 := (redSign_eq_neg_one_iff hx0 hx1).mpr (by omega)
        have hry : redSign n (y : ℤ) = -1 := (redSign_eq_neg_one_iff hy0 hy1).mpr (by omega)
        rw [hdx, hrx, hry]; decide

private lemma hit01_iff_meet (n : ℕ) (hn : 0 < n) (a b : ℕ) :
    redHit n 0 a 1 b ↔ r1Meet n a b := by
  unfold redHit r1Meet
  dsimp only
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  set x := (12 * a + 7 * n) % (12 * n)
  set y := (12 * b + 11 * n) % (12 * n)
  have hx : x < 12 * n := Nat.mod_lt _ (by omega)
  have hy : y < 12 * n := Nat.mod_lt _ (by omega)
  have h1 : ((4 * (n : ℤ) * (0 : ℕ) + 12 * (a : ℤ)) -
      (4 * (n : ℤ) * (0 : ℕ) + (if (1 : ℕ) = (0 + 1) % 3 then 5 else 7) * (n : ℤ))) % (12 * (n : ℤ)) =
      (x : ℤ) % (12 * (n : ℤ)) := by
    have heq : (4 * (n : ℤ) * (0 : ℕ) + 12 * (a : ℤ)) -
        (4 * (n : ℤ) * (0 : ℕ) + (if (1 : ℕ) = (0 + 1) % 3 then 5 else 7) * (n : ℤ)) =
        (12 * (a : ℤ) + 7 * (n : ℤ)) + (-1) * (12 * (n : ℤ)) := by norm_num; ring
    rw [heq, Int.add_mul_emod_self_right]
    have hcast : ((x : ℤ) % (12 * (n : ℤ))) = (((12 * a + 7 * n : ℕ) : ℤ) % (12 * (n : ℤ))) := by
      rw [Int.emod_eq_of_lt (by omega) (by omega)]
      exact_mod_cast (rfl : x = (12 * a + 7 * n) % (12 * n))
    rw [hcast]; push_cast; rfl
  have h2 : ((4 * (n : ℤ) * (1 : ℕ) + 12 * (b : ℤ)) -
      (4 * (n : ℤ) * (0 : ℕ) + (if (1 : ℕ) = (0 + 1) % 3 then 5 else 7) * (n : ℤ))) % (12 * (n : ℤ)) =
      (y : ℤ) % (12 * (n : ℤ)) := by
    have heq : (4 * (n : ℤ) * (1 : ℕ) + 12 * (b : ℤ)) -
        (4 * (n : ℤ) * (0 : ℕ) + (if (1 : ℕ) = (0 + 1) % 3 then 5 else 7) * (n : ℤ)) =
        (12 * (b : ℤ) + 11 * (n : ℤ)) + (-1) * (12 * (n : ℤ)) := by norm_num; ring
    rw [heq, Int.add_mul_emod_self_right]
    have hcast : ((y : ℤ) % (12 * (n : ℤ))) = (((12 * b + 11 * n : ℕ) : ℤ) % (12 * (n : ℤ))) := by
      rw [Int.emod_eq_of_lt (by omega) (by omega)]
      exact_mod_cast (rfl : y = (12 * b + 11 * n) % (12 * n))
    rw [hcast]; push_cast; rfl
  have h3 : ((4 * (n : ℤ) * (1 : ℕ) + 12 * (b : ℤ)) - (4 * (n : ℤ) * (0 : ℕ) + 12 * (a : ℤ))) % (12 * (n : ℤ)) =
      ((y : ℤ) - (x : ℤ)) % (12 * (n : ℤ)) := by
    have hsub : (4 * (n : ℤ) * (1 : ℕ) + 12 * (b : ℤ)) - (4 * (n : ℤ) * (0 : ℕ) + 12 * (a : ℤ)) =
        ((4 * (n : ℤ) * (1 : ℕ) + 12 * (b : ℤ)) -
          (4 * (n : ℤ) * (0 : ℕ) + (if (1 : ℕ) = (0 + 1) % 3 then 5 else 7) * (n : ℤ))) -
        ((4 * (n : ℤ) * (0 : ℕ) + 12 * (a : ℤ)) -
          (4 * (n : ℤ) * (0 : ℕ) + (if (1 : ℕ) = (0 + 1) % 3 then 5 else 7) * (n : ℤ))) := by ring
    rw [hsub, Int.sub_emod, h1, h2, ← Int.sub_emod]
  rw [redSign_mod_eq n _ _ h1, redSign_mod_eq n _ _ h2, redSign_mod_eq n _ _ h3]
  exact sign_triple_iff n hn x y hx hy

private lemma hit12_iff_meet (n : ℕ) (hn : 0 < n) (b c : ℕ) :
    redHit n 1 b 2 c ↔ r1Meet n b c := by
  rw [← hit01_iff_meet n hn b c]
  unfold redHit
  dsimp only
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  have e1 : (4 * (n : ℤ) * (2 : ℕ) + 12 * (c : ℤ)) - (4 * (n : ℤ) * (1 : ℕ) + 12 * (b : ℤ)) =
      (4 * (n : ℤ) * (1 : ℕ) + 12 * (c : ℤ)) - (4 * (n : ℤ) * (0 : ℕ) + 12 * (b : ℤ)) := by
    norm_num; try ring
  have e2 : (4 * (n : ℤ) * (1 : ℕ) + 12 * (b : ℤ)) -
      (4 * (n : ℤ) * (1 : ℕ) + (if (2 : ℕ) = (1 + 1) % 3 then 5 else 7) * (n : ℤ)) =
      (4 * (n : ℤ) * (0 : ℕ) + 12 * (b : ℤ)) -
      (4 * (n : ℤ) * (0 : ℕ) + (if (1 : ℕ) = (0 + 1) % 3 then 5 else 7) * (n : ℤ)) := by
    norm_num; try ring
  have e3 : (4 * (n : ℤ) * (2 : ℕ) + 12 * (c : ℤ)) -
      (4 * (n : ℤ) * (1 : ℕ) + (if (2 : ℕ) = (1 + 1) % 3 then 5 else 7) * (n : ℤ)) =
      (4 * (n : ℤ) * (1 : ℕ) + 12 * (c : ℤ)) -
      (4 * (n : ℤ) * (0 : ℕ) + (if (1 : ℕ) = (0 + 1) % 3 then 5 else 7) * (n : ℤ)) := by
    norm_num; try ring
  rw [e1, e2, e3]

private lemma hit02_iff_meet (n : ℕ) (hn : 0 < n) (a c : ℕ) :
    redHit n 0 a 2 c ↔ r1Meet n c a := by
  rw [← hit01_iff_meet n hn c a]
  unfold redHit
  dsimp only
  have hcomm : ((12 * a ≠ 5 * n ∧ 12 * a ≠ 7 * n) ∧ (12 * c ≠ 5 * n ∧ 12 * c ≠ 7 * n)) ↔
      ((12 * c ≠ 5 * n ∧ 12 * c ≠ 7 * n) ∧ (12 * a ≠ 5 * n ∧ 12 * a ≠ 7 * n)) := and_comm
  conv_lhs => rw [← and_assoc]
  conv_rhs => rw [← and_assoc]
  rw [hcomm]
  apply and_congr_right; intro _
  have ha : ((4 * (n : ℤ) * (0 : ℕ) + 12 * (a : ℤ)) -
      (4 * (n : ℤ) * (0 : ℕ) + (if (2 : ℕ) = (0 + 1) % 3 then 5 else 7) * (n : ℤ))) % (12 * (n : ℤ)) =
      (((4 * (n : ℤ) * (1 : ℕ) + 12 * (a : ℤ)) -
        (4 * (n : ℤ) * (0 : ℕ) + (if (1 : ℕ) = (0 + 1) % 3 then 5 else 7) * (n : ℤ))) + 6 * (n : ℤ)) % (12 * (n : ℤ)) := by
    have heq : (4 * (n : ℤ) * (0 : ℕ) + 12 * (a : ℤ)) -
        (4 * (n : ℤ) * (0 : ℕ) + (if (2 : ℕ) = (0 + 1) % 3 then 5 else 7) * (n : ℤ)) =
        (((4 * (n : ℤ) * (1 : ℕ) + 12 * (a : ℤ)) -
          (4 * (n : ℤ) * (0 : ℕ) + (if (1 : ℕ) = (0 + 1) % 3 then 5 else 7) * (n : ℤ))) + 6 * (n : ℤ)) +
        (-1) * (12 * (n : ℤ)) := by norm_num; try ring
    rw [heq, Int.add_mul_emod_self_right]
  have hb : ((4 * (n : ℤ) * (2 : ℕ) + 12 * (c : ℤ)) -
      (4 * (n : ℤ) * (0 : ℕ) + (if (2 : ℕ) = (0 + 1) % 3 then 5 else 7) * (n : ℤ))) % (12 * (n : ℤ)) =
      (((4 * (n : ℤ) * (0 : ℕ) + 12 * (c : ℤ)) -
        (4 * (n : ℤ) * (0 : ℕ) + (if (1 : ℕ) = (0 + 1) % 3 then 5 else 7) * (n : ℤ))) + 6 * (n : ℤ)) % (12 * (n : ℤ)) := by
    have heq : (4 * (n : ℤ) * (2 : ℕ) + 12 * (c : ℤ)) -
        (4 * (n : ℤ) * (0 : ℕ) + (if (2 : ℕ) = (0 + 1) % 3 then 5 else 7) * (n : ℤ)) =
        (((4 * (n : ℤ) * (0 : ℕ) + 12 * (c : ℤ)) -
          (4 * (n : ℤ) * (0 : ℕ) + (if (1 : ℕ) = (0 + 1) % 3 then 5 else 7) * (n : ℤ))) + 6 * (n : ℤ)) := by
      norm_num; try ring
    rw [heq]
  have hd : ((4 * (n : ℤ) * (2 : ℕ) + 12 * (c : ℤ)) - (4 * (n : ℤ) * (0 : ℕ) + 12 * (a : ℤ))) % (12 * (n : ℤ)) =
      (-((4 * (n : ℤ) * (1 : ℕ) + 12 * (a : ℤ)) - (4 * (n : ℤ) * (0 : ℕ) + 12 * (c : ℤ)))) % (12 * (n : ℤ)) := by
    have heq : (4 * (n : ℤ) * (2 : ℕ) + 12 * (c : ℤ)) - (4 * (n : ℤ) * (0 : ℕ) + 12 * (a : ℤ)) =
        -((4 * (n : ℤ) * (1 : ℕ) + 12 * (a : ℤ)) - (4 * (n : ℤ) * (0 : ℕ) + 12 * (c : ℤ))) +
        1 * (12 * (n : ℤ)) := by norm_num; try ring
    rw [heq, Int.add_mul_emod_self_right]
  rw [redSign_mod_eq n _ _ ha, redSign_mod_eq n _ _ hb, redSign_mod_eq n _ _ hd,
      redSign_add_six n hn, redSign_add_six n hn, redSign_neg n hn]
  omega

private lemma turn_pow_eq (n j : ℕ) : turn j n = (turn 1 n) ^ j := by
  unfold turn
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma turn_isPrimitiveRoot {n : ℕ} (hn : 0 < n) : IsPrimitiveRoot (turn 1 n) n := by
  have h := Complex.isPrimitiveRoot_exp n hn.ne'
  convert h using 1
  unfold turn
  congr 1
  push_cast
  ring

private lemma six_iff_cyclotomic {n : ℕ} (hn : 0 < n) (a b c : ℕ) :
    (turn a n ^ 2 + turn b n ^ 2 + turn c n ^ 2 =
      turn a n ^ 2 * turn b n ^ 2 + turn b n ^ 2 * turn c n ^ 2 + turn c n ^ 2 * turn a n ^ 2) ↔
    cyclotomic n ℚ ∣
      (X ^ (2 * a) + X ^ (2 * b) + X ^ (2 * c) -
        (X ^ (2 * (a + b)) + X ^ (2 * (b + c)) + X ^ (2 * (c + a)))) := by
  have hprim := turn_isPrimitiveRoot hn
  rw [cyclotomic_eq_minpoly_rat hprim hn, minpoly.dvd_iff]
  simp only [map_sub, map_add, map_pow, aeval_X, sub_eq_zero]
  have h1 : ∀ k : ℕ, turn k n ^ 2 = (turn 1 n) ^ (2 * k) := fun k => by
    rw [turn_pow_eq, ← pow_mul, mul_comm]
  rw [h1 a, h1 b, h1 c]
  have hm : ∀ x y : ℕ, (turn 1 n) ^ (2 * x) * (turn 1 n) ^ (2 * y) = (turn 1 n) ^ (2 * (x + y)) := by
    intro x y; rw [← pow_add, mul_add]
  rw [hm a b, hm b c, hm c a]

end A338124Bridge

open Polynomial ThreeRays ThreeRays.Model ThreeRays.Edges ThreeRays.Coordinates A338124Bridge in
theorem OMA.solution : OMA.R_oeis_a338124_R1.H1 := by
  intro n hn
  have hpos : 0 < n := by omega
  have hf := edge_crossing_formula n hn
  dsimp only [ThreeRays.Reduction.H1] at hf
  have hpres := coordinates_preserve_edges n
  have hbd : Nat.card {r : Ray n // reachesBoundary r} = OMA.S_oeis_a338124.boundaryEdgeCount n :=
    coordinates_preserve_boundary n
  have hcc : Nat.card (ConnectedComponents ↥(OMA.S_oeis_a338124.rayDrawing n \ OMA.S_oeis_a338124.vertices n)) =
      ThreeRays.Model.edgeCount n - Nat.card {r : Ray n // reachesBoundary r} := by
    have h1 : OMA.S_oeis_a338124.edgeCount n = ThreeRays.Model.edgeCount n := hpres.symm
    simp only [OMA.S_oeis_a338124.edgeCount, if_pos hn] at h1
    omega
  have hbd_val : Nat.card {r : Ray n // reachesBoundary r} = if 12 ∣ n then 3 * (n - 2) else 3 * n :=
    ThreeRays.boundary_count n
  have hP_eq : Nat.card {p : Fin n × Fin n // r1Meet n p.1.val p.2.val} =
      Nat.card {ij : Fin n × Fin n // redHit n 0 ij.1.val 1 ij.2.val} :=
    Nat.card_congr (Equiv.subtypeEquivRight (fun p => (hit01_iff_meet n hpos p.1.val p.2.val).symm))
  have hT_eq : Nat.card {p : Fin n × Fin n × Fin n //
        r1Meet n p.1.val p.2.1.val ∧ r1Meet n p.2.1.val p.2.2.val ∧ r1Meet n p.2.2.val p.1.val ∧
        cyclotomic n ℚ ∣ (X ^ (2 * p.1.val) + X ^ (2 * p.2.1.val) + X ^ (2 * p.2.2.val) -
          (X ^ (2 * (p.1.val + p.2.1.val)) + X ^ (2 * (p.2.1.val + p.2.2.val)) + X ^ (2 * (p.2.2.val + p.1.val))))} =
      Nat.card {ijk : Fin n × Fin n × Fin n //
        redHit n 0 ijk.1.val 1 ijk.2.1.val ∧ redHit n 0 ijk.1.val 2 ijk.2.2.val ∧
        redHit n 1 ijk.2.1.val 2 ijk.2.2.val ∧
        turn ijk.1.val n ^ 2 + turn ijk.2.1.val n ^ 2 + turn ijk.2.2.val n ^ 2 =
          turn ijk.1.val n ^ 2 * turn ijk.2.1.val n ^ 2 +
          turn ijk.2.1.val n ^ 2 * turn ijk.2.2.val n ^ 2 +
          turn ijk.2.2.val n ^ 2 * turn ijk.1.val n ^ 2} := by
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    rintro ⟨a, b, c⟩
    rw [hit01_iff_meet n hpos a.val b.val, hit02_iff_meet n hpos a.val c.val,
        hit12_iff_meet n hpos b.val c.val, six_iff_cyclotomic hpos a.val b.val c.val]
    tauto
  change (Nat.card (ConnectedComponents ↥(OMA.S_oeis_a338124.rayDrawing n \ OMA.S_oeis_a338124.vertices n)) : ℤ) =
    (OMA.S_oeis_a338124.boundaryEdgeCount n : ℤ) +
    3 * (if (n % 120) % 12 = 0 then (1 : ℤ) else 0) +
    6 * (Nat.card {p : Fin n × Fin n // r1Meet n p.1.val p.2.val} : ℤ) +
    (if (n % 120) % 12 = 0 then (1 : ℤ) else 0) * ((n : ℤ) - 6) -
    3 * (Nat.card {p : Fin n × Fin n × Fin n //
      r1Meet n p.1.val p.2.1.val ∧ r1Meet n p.2.1.val p.2.2.val ∧ r1Meet n p.2.2.val p.1.val ∧
      cyclotomic n ℚ ∣ (X ^ (2 * p.1.val) + X ^ (2 * p.2.1.val) + X ^ (2 * p.2.2.val) -
        (X ^ (2 * (p.1.val + p.2.1.val)) + X ^ (2 * (p.2.1.val + p.2.2.val)) + X ^ (2 * (p.2.2.val + p.1.val))))} : ℤ)
  rw [hP_eq, hT_eq, ← hbd]
  have hccZ : (Nat.card (ConnectedComponents ↥(OMA.S_oeis_a338124.rayDrawing n \ OMA.S_oeis_a338124.vertices n)) : ℤ) =
      (ThreeRays.Model.edgeCount n : ℤ) - (Nat.card {r : Ray n // reachesBoundary r} : ℤ) := by
    have hle : Nat.card {r : Ray n // reachesBoundary r} ≤ ThreeRays.Model.edgeCount n := by
      simp only [ThreeRays.Model.edgeCount, if_pos hn]; omega
    rw [hcc, Nat.cast_sub hle]
  rw [hccZ, hbd_val]
  have h12 : (n % 120) % 12 = n % 12 := by omega
  rw [h12]
  change (ThreeRays.Model.edgeCount n : ℤ) = (if n % 12 = 0 then 7 * (n : ℤ) - 15 else 6 * (n : ℤ)) +
    6 * (Nat.card {ij : Fin n × Fin n // redHit n 0 ij.1.val 1 ij.2.val} : ℤ) -
    3 * (Nat.card {ijk : Fin n × Fin n × Fin n //
      redHit n 0 ijk.1.val 1 ijk.2.1.val ∧ redHit n 0 ijk.1.val 2 ijk.2.2.val ∧
      redHit n 1 ijk.2.1.val 2 ijk.2.2.val ∧
      turn ijk.1.val n ^ 2 + turn ijk.2.1.val n ^ 2 + turn ijk.2.2.val n ^ 2 =
        turn ijk.1.val n ^ 2 * turn ijk.2.1.val n ^ 2 +
        turn ijk.2.1.val n ^ 2 * turn ijk.2.2.val n ^ 2 +
        turn ijk.2.2.val n ^ 2 * turn ijk.1.val n ^ 2} : ℤ) at hf
  rw [hf]
  by_cases hdiv : 12 ∣ n
  · have hm0 : n % 12 = 0 := Nat.mod_eq_zero_of_dvd hdiv
    simp only [if_pos hdiv, if_pos hm0]
    have h2 : 2 ≤ n := by omega
    rw [Nat.cast_mul, Nat.cast_sub h2]
    push_cast; ring
  · have hm0 : n % 12 ≠ 0 := fun h => hdiv (Nat.dvd_of_mod_eq_zero h)
    simp only [if_neg hdiv, if_neg hm0]
    push_cast; ring
