import OMAReductions.R_oeis_a338122_R1
import Mathlib

-- Credit: @treybeathard-jpg
/-!
The open sector-tally shift follows from the vertical-fibre Euler identity.
The ray subdivisions and pair/triple catalogues are due to @rongou.
The vertex identity is due to @muhuuh (A338123, PR #255032).
Credit for the exact sector data is @i-qedaudit (reduction R1).
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d7d882fb1218fafa7c020c73c99e7e6c19c686b8/proofs/oeis-a338123.lean#L6-L8907 (via LTS Wiki)


/-!
# A338123: vertices of the three-point ray drawing

Source: https://oeis.org/A338123 (Lars Blomberg). Statement by @hulkholden.

The vertex count is derived from the merged proof of the edge count A338124 for the same
drawing (by @rongou, PR via https://lefttosolve.com/r/35812), copied below through the LTS Wiki.
That proof classifies the crossings: tracks (rays, with the three triangle sides counted
once), proper pair crossings and triple crossings, and counts both kinds exactly.
New here: away from the starting points every vertex lies on at most one track of each pencil
and on tracks of at least two pencils, so inclusion and exclusion over the three pencil pairs
gives `#vertices + 2 * #triples = 3 + 3 * #pairs`; the transfer to the real-coordinate
statement; Blomberg's residue table and the order-78 recurrence for the vertex count.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2ab47da9483e122a089f0cecc6fafd1566dbedaf/proofs/oeis-a338124.lean#L9-L8675 (via LTS Wiki)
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


namespace ThreeRays.PairCount

def Triangle (n a b : ℤ) := {p : ℤ × ℤ //
  0<p.1 ∧ p.1<p.2 ∧ p.2<6*n ∧ p.1%12=a%12 ∧ p.2%12=b%12}

def first (a : ℤ) : ℤ := (a-1)%12+1

def slots (n b : ℤ) : ℕ := ((6*n-1-first b)/12+1).toNat

def extra (a b : ℤ) : ℕ := if first a<first b then 1 else 0

lemma first_props (a : ℤ) : 1≤first a ∧ first a≤12 ∧ first a%12=a%12 := by
  unfold first
  omega

lemma reconstruct {x a : ℤ} (hx : 0<x) (ha : x%12=a%12) :
    first a+12*(((x-first a)/12).toNat:ℤ)=x := by
  have h := first_props a
  have hz : (x-first a)%12=0 := by rw [Int.sub_emod,ha,h.2.2,sub_self,Int.zero_emod]
  omega

def triangleEquiv (n a b : ℤ) (hn : 3≤n) :
    Triangle n a b ≃ (j : Fin (slots n b)) × Fin (j.val+extra a b) where
  toFun p :=
    let x:=p.val.1
    let y:=p.val.2
    have h1:=p.property.1
    have h2:=p.property.2.1
    have h3:=p.property.2.2.1
    have h4:=p.property.2.2.2.1
    have h5:=p.property.2.2.2.2
    have xx := reconstruct h1 h4
    have yy := reconstruct (by omega : 0<p.val.2) h5
    have aa := first_props a
    have bb := first_props b
    ⟨⟨((y-first b)/12).toNat, by dsimp [slots,y];omega⟩,
      ⟨((x-first a)/12).toNat, by dsimp [x,y,extra];split_ifs <;> omega⟩⟩
  invFun p :=
    let x:=first a+12*(p.2.val:ℤ)
    let y:=first b+12*(p.1.val:ℤ)
    have l:=p.1.isLt
    have k:=p.2.isLt
    have aa:=first_props a
    have bb:=first_props b
    ⟨(x,y),by
      dsimp only [x,y]
      dsimp [slots] at l
      dsimp [extra] at k
      split_ifs at k <;> refine ⟨by omega,by omega,by omega,?_,?_⟩ <;> omega⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · exact reconstruct p.property.1 p.property.2.2.2.1
    · exact reconstruct (lt_trans p.property.1 p.property.2.1) p.property.2.2.2.2
  right_inv p := by
    rcases p with ⟨⟨j,hj⟩,⟨k,hk⟩⟩
    apply Sigma.ext
    · apply Fin.ext
      dsimp
      omega
    · apply (Fin.heq_ext_iff (by dsimp;omega)).2
      dsimp
      omega

end ThreeRays.PairCount


namespace ThreeRays.PairCount

def Ordered (n : ℕ) (a b : ℤ) := {p : Fin n × Fin n //
  inOrder (n:ℤ) (12*(p.1.val:ℤ)+a) (12*(p.2.val:ℤ)+b)}

def orderedEquiv (n : ℕ) (hn : 0<n) (a b : ℤ) :
    Ordered n a b ≃ Triangle n a b where
  toFun p :=
    let x:=pos n a p.val.1
    let y:=pos n b p.val.2
    ⟨(x,y),p.property.1,p.property.2.1,p.property.2.2,pos_phase n a _,pos_phase n b _⟩
  invFun p :=
    let x : Grid n a := ⟨p.val.1,le_of_lt p.property.1,by linarith [p.property.2.1,p.property.2.2.1],p.property.2.2.2.1⟩
    let y : Grid n b := ⟨p.val.2,by linarith [p.property.1,p.property.2.1],by linarith [p.property.2.2.1],p.property.2.2.2.2⟩
    let i:=(gridEquiv n hn a).symm x
    let j:=(gridEquiv n hn b).symm y
    have ix : pos n a i=p.val.1 := congrArg Subtype.val ((gridEquiv n hn a).apply_symm_apply x)
    have jy : pos n b j=p.val.2 := congrArg Subtype.val ((gridEquiv n hn b).apply_symm_apply y)
    ⟨(i,j),by
      change 0<pos n a i ∧ pos n a i<pos n b j ∧ pos n b j<6*(n:ℤ)
      rw [ix,jy]
      exact ⟨p.property.1,p.property.2.1,p.property.2.2.1⟩⟩
  left_inv p := by
    apply Subtype.ext
    exact Prod.ext ((gridEquiv n hn a).symm_apply_apply p.val.1) ((gridEquiv n hn b).symm_apply_apply p.val.2)
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg Subtype.val ((gridEquiv n hn a).apply_symm_apply _)
    · exact congrArg Subtype.val ((gridEquiv n hn b).apply_symm_apply _)

end ThreeRays.PairCount


namespace ThreeRays.PairCount

def GoodTriangle (n a b : ℤ) := {p : Triangle n a b // p.val.1≠2*n ∧ p.val.2≠4*n}
def PosGood (n : ℕ) := {p : Fin n × Fin n // inOrder n (tdir p.1) (wdir p.2) ∧
  active n p.1.val ∧ active n p.2.val}
def Neg (n : ℕ) := {p : Fin n × Fin n // inOrder n (-(tdir p.1)) (-(wdir p.2))}
def Both (n : ℕ) := {p : Fin n × Fin n // (active n p.1.val ∧ active n p.2.val) ∧
  (inOrder n (tdir p.1) (wdir p.2) ∨ inOrder n (-(tdir p.1)) (-(wdir p.2)))}

lemma disjoint_halves {n a b : ℤ} (hn : 0<n) (hp : inOrder n a b) :
    ¬inOrder n (-a) (-b) := by
  intro h
  have hh:=hp.1
  have e : (-a)%(12*n)=12*n-a%(12*n) := by
    have u : ¬ (12*n ∣ a) := fun z => by have:=Int.emod_eq_zero_of_dvd z;omega
    simp [Int.neg_emod,u,Int.natCast_natAbs,abs_of_pos (by omega : 0<12*n)]
  have h1:=hp.1
  have h2:=hp.2.1
  have h3:=hp.2.2
  have h4:=h.2.1
  have h5:=h.2.2
  rw [e] at h4
  omega

noncomputable def splitBoth (n : ℕ) (hn : 0<n) : Both n ≃ PosGood n ⊕ Neg n := by
  classical
  exact {
    toFun := fun p => if h : inOrder n (tdir p.val.1) (wdir p.val.2) then
      Sum.inl ⟨p.val,h,p.property.1⟩ else Sum.inr ⟨p.val,p.property.2.resolve_left h⟩
    invFun := fun p => match p with
      | Sum.inl x => ⟨x.val,x.property.2,Or.inl x.property.1⟩
      | Sum.inr x => ⟨x.val,active_neg _ _ x.property,Or.inr x.property⟩
    left_inv := fun p => by
      by_cases h : inOrder n (tdir p.val.1) (wdir p.val.2) <;> simp [h] <;> rfl
    right_inv := fun p => by
      cases p with
      | inl z => simp [z.property.1] <;> rfl
      | inr z =>
        have h : ¬inOrder n (tdir z.val.1) (wdir z.val.2) :=
          fun h => disjoint_halves (by exact_mod_cast hn) h z.property
        simp [h] <;> rfl }

def posGoodEquiv (n : ℕ) (hn : 0<n) : PosGood n ≃ GoodTriangle n (-(5*n)) (-n) where
  toFun p :=
    let ij : Ordered n (-(5*n)) (-n) := ⟨p.val,by simpa [inOrder,tdir,wdir,sub_eq_add_neg] using p.property.1⟩
    let coords:=(orderedEquiv n hn (-(5*n)) (-n)) ij
    ⟨coords,by
      have a:=(active_pos p.val.1 p.val.2 p.property.1).1 p.property.2
      change pos n (-(5*n)) p.val.1≠2*(n:ℤ) ∧ pos n (-n) p.val.2≠4*(n:ℤ)
      simpa only [pos,tdir,wdir,sub_eq_add_neg] using a⟩
  invFun p :=
    let ij:=(orderedEquiv n hn (-(5*n)) (-n)).symm p.val
    have hp : inOrder n (tdir ij.val.1) (wdir ij.val.2) := by
      simpa [tdir,wdir,sub_eq_add_neg] using ij.property
    have hcoords:=congrArg Subtype.val ((orderedEquiv n hn (-(5*n)) (-n)).apply_symm_apply p.val)
    have hx:=congrArg Prod.fst hcoords
    have hy:=congrArg Prod.snd hcoords
    have hx' : (tdir ij.val.1)%(12*(n:ℤ))=p.val.val.1 := by
      change pos n (-(5*n)) ij.val.1=p.val.val.1 at hx
      simpa only [tdir,pos,sub_eq_add_neg] using hx
    have hy' : (wdir ij.val.2)%(12*(n:ℤ))=p.val.val.2 := by
      change pos n (-(n:ℤ)) ij.val.2=p.val.val.2 at hy
      simpa only [wdir,pos,sub_eq_add_neg] using hy
    ⟨ij.val,hp,(active_pos _ _ hp).2 (by rw [hx',hy'];exact p.property)⟩
  left_inv p := by
    let ij : Ordered n (-(5*n)) (-n) := ⟨p.val,by simpa [inOrder,tdir,wdir,sub_eq_add_neg] using p.property.1⟩
    have e:=(orderedEquiv n hn (-(5*n)) (-n)).symm_apply_apply ij
    exact Subtype.ext (congrArg (fun z : Ordered n (-(5*n)) (-n) => z.val) e)
  right_inv p := by
    apply Subtype.ext
    exact (orderedEquiv n hn (-(5*n)) (-n)).apply_symm_apply _

end ThreeRays.PairCount


namespace ThreeRays.PairCount

noncomputable def partition3 {α : Type*} (P Q : α→Prop) : α ≃
  {x // ¬P x ∧ ¬Q x} ⊕ {x // P x} ⊕ {x // ¬P x ∧ Q x} := by
  classical
  exact {
    toFun := fun x => if h : P x then Sum.inr (Sum.inl ⟨x,h⟩) else
      if k : Q x then Sum.inr (Sum.inr ⟨x,h,k⟩) else Sum.inl ⟨x,h,k⟩
    invFun := fun p => match p with
      | Sum.inl x => x.val
      | Sum.inr (Sum.inl x) => x.val
      | Sum.inr (Sum.inr x) => x.val
    left_inv := fun x => by by_cases h : P x <;> by_cases k : Q x <;> simp [h,k]
    right_inv := fun p => by
      rcases p with x | x | x
      · simp [x.property.1,x.property.2]
      · simp [x.property]
      · simp [x.property.1,x.property.2] }

def CutX (n : ℤ) := {p : Triangle n (-5*n) (-n) // p.val.1=2*n}
def CutY (n : ℤ) := {p : Triangle n (-5*n) (-n) // p.val.1≠2*n ∧ p.val.2=4*n}

def cutXEquiv (q : ℕ) (hq : 0<q) :
    CutX (12*(q:ℤ)) ≃ Fin (4*q-1) where
  toFun p :=
    let y:=p.val.val.2
    have a:=p.val.property.2.1
    have b:=p.val.property.2.2.1
    have c:=p.val.property.2.2.2.2
    have d:=p.property
    ⟨((y-24*q)/12-1).toNat,by dsimp [y];omega⟩
  invFun j :=
    let p : ℤ×ℤ := (24*(q:ℤ),24*(q:ℤ)+12*(j.val+1:ℕ))
    have l:=j.isLt
    ⟨⟨p,by dsimp [p];push_cast;refine ⟨by omega,by omega,by omega,by omega,by omega⟩⟩,by dsimp [p];ring⟩
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · have h:=p.property
      dsimp
      omega
    · have h:=p.property
      have h1:=p.val.property.2.1
      have h2:=p.val.property.2.2.2.2
      dsimp
      omega
  right_inv j := by
    apply Fin.ext
    dsimp
    omega

/-- Points on y=4n in the positive half, after the previous x=2n slice has
been removed. The omitted index separates the two contiguous integer ranges. -/
def cutYEquiv (q : ℕ) (hq : 0<q) :
    CutY (12*(q:ℤ)) ≃ Fin (4*q-2) where
  toFun p :=
    let x:=p.val.val.1
    have a:=p.val.property.1
    have b:=p.val.property.2.1
    have c:=p.val.property.2.2.2.1
    have d:=p.property.1
    have e:=p.property.2
    ⟨(if x<24*q then x/12-1 else x/12-2).toNat,by dsimp [x];split_ifs <;> omega⟩
  invFun j :=
    let x:ℤ:=if (j.val:ℤ)<2*q-1 then 12*(j.val+1:ℕ) else 12*(j.val+2:ℕ)
    let p : ℤ×ℤ := (x,48*(q:ℤ))
    have l:=j.isLt
    ⟨⟨p,by dsimp [p,x];split_ifs <;> push_cast <;> refine ⟨by omega,by omega,by omega,by omega,by omega⟩⟩,
      by dsimp [p,x];split_ifs <;> push_cast <;> omega⟩
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · have a:=p.val.property.1
      have b:=p.val.property.2.1
      have c:=p.val.property.2.2.2.1
      have d:=p.property.1
      have e:=p.property.2
      dsimp
      split_ifs <;> push_cast <;> omega
    · have h:=p.property.2
      dsimp
      omega
  right_inv j := by
    have h:=j.isLt
    apply Fin.ext
    dsimp
    split_ifs <;> push_cast <;> omega

end ThreeRays.PairCount


namespace ThreeRays.PairCount

theorem complement_cards (n : ℕ) (hn : 3≤n) :
    Nat.card (Triangle n (-5*n) (-n)) =
     Nat.card (GoodTriangle n (-5*n) (-n))+Nat.card (CutX n)+Nat.card (CutY n) := by
  letI : Finite (Triangle n (-5*n) (-n)) :=
    Finite.of_equiv _ (triangleEquiv n (-5*n) (-n) (by exact_mod_cast hn)).symm
  have e := partition3 (α:=Triangle n (-5*n) (-n)) (fun p=>p.val.1=2*n) (fun p=>p.val.2=4*n)
  have h:=Nat.card_congr e
  rw [Nat.card_sum,Nat.card_sum] at h
  exact h.trans (Nat.add_assoc _ _ _).symm

lemma cut_cards (n : ℕ) (hn : 3≤n) :
    (Nat.card (CutX n):ℤ)+(Nat.card (CutY n):ℤ)=
    if n%12=0 then 8*((n/12:ℕ):ℤ)-3 else 0 := by
  by_cases h : n%12=0
  · rw [if_pos h]
    let q:=n/12
    have hq : 0<q := by dsimp [q];omega
    have hnq : (n:ℤ)=12*(q:ℤ) := by dsimp [q];omega
    rw [hnq,Nat.card_congr (cutXEquiv q hq),Nat.card_congr (cutYEquiv q hq)]
    simp only [Nat.card_fin]
    dsimp [q] at *
    omega
  · rw [if_neg h]
    have hx : IsEmpty (CutX n) := ⟨fun p => by
      have c:=p.val.property.2.2.2.1
      have v:=p.property
      rw [v] at c
      omega⟩
    have hy : IsEmpty (CutY n) := ⟨fun p => by
      have c:=p.val.property.2.2.2.2
      have v:=p.property.2
      rw [v] at c
      omega⟩
    simp

end ThreeRays.PairCount


namespace ThreeRays.PairCount

open scoped BigOperators
open Finset

lemma sum_linear (K e : ℕ) :
    2*(∑ j ∈ range K,((j+e:ℕ):ℤ))=(K:ℤ)*((K:ℤ)-1)+2*(e:ℤ)*K := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    push_cast at *
    linarith only [ih]

theorem triangle_card (n a b : ℤ) (hn : 3≤n) :
    2*(Nat.card (Triangle n a b):ℤ) =
    (slots n b:ℤ)*((slots n b:ℤ)-1)+2*(extra a b:ℤ)*(slots n b) := by
  rw [Nat.card_congr (triangleEquiv n a b hn),Nat.card_sigma]
  simp only [Nat.card_fin,Nat.cast_sum]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => ((j+extra a b:ℕ):ℤ))]
  exact sum_linear _ _

end ThreeRays.PairCount


namespace ThreeRays.PairCount

def NegatedPair (n : ℕ) := {p : Fin n × Fin n // inOrder n (-(tdir p.1)) (-(wdir p.2))}

lemma flip_t {n : ℕ} (i : Fin n) :
    pos n (5*(n:ℤ)) (flip i)=(-(tdir i))%(12*(n:ℤ)) := by
  simpa [tdir,sub_eq_add_neg] using flip_pos i (-5*n)
lemma flip_w {n : ℕ} (j : Fin n) :
    pos n n (flip j)=(-(wdir j))%(12*(n:ℤ)) := by
  simpa [wdir,sub_eq_add_neg] using flip_pos j (-(n:ℤ))

def flipOrdered (n : ℕ) : NegatedPair n ≃ Ordered n (5*n) n where
  toFun p := ⟨(flip p.val.1,flip p.val.2), by
    change 0<pos n (5*n) _ ∧ pos n (5*n) _<pos n n _ ∧ pos n n _<6*(n:ℤ)
    rw [flip_t,flip_w]
    exact p.property⟩
  invFun p := ⟨(flip p.val.1,flip p.val.2),by
    unfold inOrder
    rw [←flip_t,←flip_w,flip_invol,flip_invol]
    exact p.property⟩
  left_inv p := by apply Subtype.ext;apply Prod.ext <;> exact flip_invol _
  right_inv p := by apply Subtype.ext;apply Prod.ext <;> exact flip_invol _

end ThreeRays.PairCount


namespace ThreeRays.PairCount

def twiceTri (n a b : ℤ) : ℤ :=
  (slots n b:ℤ)*((slots n b:ℤ)-1)+2*(extra a b:ℤ)*(slots n b)

def twelvePairRow (n : ℕ) : ℤ :=
  let x : ℤ := n
  match n%12 with
  | 0 => 3*x^2-26*x+60
  | 1 | 11 => 3*x^2-3
  | 3 | 9 => 3*x^2-6*x+3
  | 5 | 7 => 3*x^2+9
  | 6 => 3*x^2-6*x
  | _ => 3*x^2

set_option maxHeartbeats 1800000 in
theorem pair_residues (n : ℕ) (hn : 3≤n) :
    6*(twiceTri n (-5*n) (-n)+twiceTri n (5*n) n -
      if n%12=0 then 16*((n/12:ℕ):ℤ)-6 else 0) = twelvePairRow n := by
  let k:=n/12
  have h : n=12*k+n%12 := by dsimp [k];omega
  unfold twelvePairRow twiceTri
  generalize hb : n%12=r at h ⊢
  have hr : r<12 := by omega
  have hd : n/12=k := rfl
  rw [hd]
  have ez : (n:ℤ)=12*(k:ℤ)+r := by exact_mod_cast h
  interval_cases r
  · have s0 : (slots (n:ℤ) (-n):ℤ)=6*(k:ℤ)+(-1) := by unfold slots first;omega
    have s1 : (slots (n:ℤ) n:ℤ)=6*(k:ℤ)+(-1) := by unfold slots first;omega
    have e0 : extra (-5*(n:ℤ)) (-n)=0 := by unfold extra first;split_ifs <;> omega
    have e1 : extra (5*(n:ℤ)) n=0 := by unfold extra first;split_ifs <;> omega
    rw [s0,s1,e0,e1,ez]
    norm_num <;> ring
  · have s0 : (slots (n:ℤ) (-n):ℤ)=6*(k:ℤ)+(0) := by unfold slots first;omega
    have s1 : (slots (n:ℤ) n:ℤ)=6*(k:ℤ)+(1) := by unfold slots first;omega
    have e0 : extra (-5*(n:ℤ)) (-n)=1 := by unfold extra first;split_ifs <;> omega
    have e1 : extra (5*(n:ℤ)) n=0 := by unfold extra first;split_ifs <;> omega
    rw [s0,s1,e0,e1,ez]
    norm_num <;> ring
  · have s0 : (slots (n:ℤ) (-n):ℤ)=6*(k:ℤ)+(1) := by unfold slots first;omega
    have s1 : (slots (n:ℤ) n:ℤ)=6*(k:ℤ)+(1) := by unfold slots first;omega
    have e0 : extra (-5*(n:ℤ)) (-n)=1 := by unfold extra first;split_ifs <;> omega
    have e1 : extra (5*(n:ℤ)) n=0 := by unfold extra first;split_ifs <;> omega
    rw [s0,s1,e0,e1,ez]
    norm_num <;> ring
  · have s0 : (slots (n:ℤ) (-n):ℤ)=6*(k:ℤ)+(1) := by unfold slots first;omega
    have s1 : (slots (n:ℤ) n:ℤ)=6*(k:ℤ)+(2) := by unfold slots first;omega
    have e0 : extra (-5*(n:ℤ)) (-n)=0 := by unfold extra first;split_ifs <;> omega
    have e1 : extra (5*(n:ℤ)) n=0 := by unfold extra first;split_ifs <;> omega
    rw [s0,s1,e0,e1,ez]
    norm_num <;> ring
  · have s0 : (slots (n:ℤ) (-n):ℤ)=6*(k:ℤ)+(2) := by unfold slots first;omega
    have s1 : (slots (n:ℤ) n:ℤ)=6*(k:ℤ)+(2) := by unfold slots first;omega
    have e0 : extra (-5*(n:ℤ)) (-n)=1 := by unfold extra first;split_ifs <;> omega
    have e1 : extra (5*(n:ℤ)) n=0 := by unfold extra first;split_ifs <;> omega
    rw [s0,s1,e0,e1,ez]
    norm_num <;> ring
  · have s0 : (slots (n:ℤ) (-n):ℤ)=6*(k:ℤ)+(2) := by unfold slots first;omega
    have s1 : (slots (n:ℤ) n:ℤ)=6*(k:ℤ)+(3) := by unfold slots first;omega
    have e0 : extra (-5*(n:ℤ)) (-n)=0 := by unfold extra first;split_ifs <;> omega
    have e1 : extra (5*(n:ℤ)) n=1 := by unfold extra first;split_ifs <;> omega
    rw [s0,s1,e0,e1,ez]
    norm_num <;> ring
  · have s0 : (slots (n:ℤ) (-n):ℤ)=6*(k:ℤ)+(3) := by unfold slots first;omega
    have s1 : (slots (n:ℤ) n:ℤ)=6*(k:ℤ)+(3) := by unfold slots first;omega
    have e0 : extra (-5*(n:ℤ)) (-n)=0 := by unfold extra first;split_ifs <;> omega
    have e1 : extra (5*(n:ℤ)) n=0 := by unfold extra first;split_ifs <;> omega
    rw [s0,s1,e0,e1,ez]
    norm_num <;> ring
  · have s0 : (slots (n:ℤ) (-n):ℤ)=6*(k:ℤ)+(4) := by unfold slots first;omega
    have s1 : (slots (n:ℤ) n:ℤ)=6*(k:ℤ)+(3) := by unfold slots first;omega
    have e0 : extra (-5*(n:ℤ)) (-n)=1 := by unfold extra first;split_ifs <;> omega
    have e1 : extra (5*(n:ℤ)) n=0 := by unfold extra first;split_ifs <;> omega
    rw [s0,s1,e0,e1,ez]
    norm_num <;> ring
  · have s0 : (slots (n:ℤ) (-n):ℤ)=6*(k:ℤ)+(4) := by unfold slots first;omega
    have s1 : (slots (n:ℤ) n:ℤ)=6*(k:ℤ)+(4) := by unfold slots first;omega
    have e0 : extra (-5*(n:ℤ)) (-n)=0 := by unfold extra first;split_ifs <;> omega
    have e1 : extra (5*(n:ℤ)) n=1 := by unfold extra first;split_ifs <;> omega
    rw [s0,s1,e0,e1,ez]
    norm_num <;> ring
  · have s0 : (slots (n:ℤ) (-n):ℤ)=6*(k:ℤ)+(5) := by unfold slots first;omega
    have s1 : (slots (n:ℤ) n:ℤ)=6*(k:ℤ)+(4) := by unfold slots first;omega
    have e0 : extra (-5*(n:ℤ)) (-n)=0 := by unfold extra first;split_ifs <;> omega
    have e1 : extra (5*(n:ℤ)) n=0 := by unfold extra first;split_ifs <;> omega
    rw [s0,s1,e0,e1,ez]
    norm_num <;> ring
  · have s0 : (slots (n:ℤ) (-n):ℤ)=6*(k:ℤ)+(5) := by unfold slots first;omega
    have s1 : (slots (n:ℤ) n:ℤ)=6*(k:ℤ)+(5) := by unfold slots first;omega
    have e0 : extra (-5*(n:ℤ)) (-n)=0 := by unfold extra first;split_ifs <;> omega
    have e1 : extra (5*(n:ℤ)) n=1 := by unfold extra first;split_ifs <;> omega
    rw [s0,s1,e0,e1,ez]
    norm_num <;> ring
  · have s0 : (slots (n:ℤ) (-n):ℤ)=6*(k:ℤ)+(6) := by unfold slots first;omega
    have s1 : (slots (n:ℤ) n:ℤ)=6*(k:ℤ)+(5) := by unfold slots first;omega
    have e0 : extra (-5*(n:ℤ)) (-n)=0 := by unfold extra first;split_ifs <;> omega
    have e1 : extra (5*(n:ℤ)) n=1 := by unfold extra first;split_ifs <;> omega
    rw [s0,s1,e0,e1,ez]
    norm_num <;> ring

end ThreeRays.PairCount


namespace ThreeRays.PairCount

theorem both_card (n : ℕ) (hn : 3≤n) :
    12*(Nat.card (Both n):ℤ)=twelvePairRow n := by
  have hn' : 0<n := by omega
  have e:=Nat.card_congr (splitBoth n hn')
  have hx := Nat.card_congr (posGoodEquiv n hn')
  have hy : Nat.card (Neg n)=Nat.card (Triangle n (5*n) n) :=
    Nat.card_congr ((flipOrdered n).trans (orderedEquiv n hn' (5*n) n))
  letI : Finite (PosGood n) := Finite.of_injective (fun p : PosGood n => p.val) Subtype.val_injective
  letI : Finite (Neg n) := Finite.of_injective (fun p : Neg n => p.val) Subtype.val_injective
  rw [Nat.card_sum,hx,hy] at e
  have split:=complement_cards n hn
  have cut:=cut_cards n hn
  have pos:=triangle_card n (-5*n) (-n) (by exact_mod_cast hn)
  have neg:=triangle_card n (5*n) n (by exact_mod_cast hn)
  have residue:=pair_residues n hn
  simp only [neg_mul] at split pos
  change 2*(Nat.card (Triangle n (-(5*n)) (-n)):ℤ)=twiceTri n (-(5*n)) (-n) at pos
  change 2*(Nat.card (Triangle n (5*n) n):ℤ)=twiceTri n (5*n) n at neg
  simp only [neg_mul] at residue
  by_cases h : n%12=0 <;> simp [h] at cut residue <;> omega

def raw (n : ℕ) (ij : Fin n × Fin n) : Prop :=
  let i := ij.1
  let j := ij.2
  let d := angSign n (wdir j-tdir i)
  active n i.val ∧ active n j.val ∧ d≠0 ∧ angSign n (tdir i)=d ∧ angSign n (wdir j)=d

lemma raw_iff (n : ℕ) (hn : 0<n) (p : Fin n × Fin n) :
    raw n p ↔ (active n p.1.val ∧ active n p.2.val) ∧
    (inOrder n (tdir p.1) (wdir p.2) ∨ inOrder n (-(tdir p.1)) (-(wdir p.2))) := by
  simp only [raw]
  rw [←cross_iff (by exact_mod_cast hn)]
  tauto

theorem pair_crossing_formula : ThreeRays.Reduction.H2 := by
  intro n hn
  let P := {ij : Fin n × Fin n // raw n ij}
  have e : P ≃ Both n := Equiv.subtypeEquivRight (fun p => raw_iff n (by omega) p)
  have h := both_card n hn
  rw [←Nat.card_congr e] at h
  dsimp only [ThreeRays.Reduction.H2]
  change 12*(_ :ℤ)=twelvePairRow n
  convert h using 2
  apply congrArg (fun k : ℕ => (k:ℤ))
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro p
  norm_num [P,raw,active,angSign,tdir,wdir]
  ring_nf
  simp

end ThreeRays.PairCount


namespace ThreeRays.Charts.Small
open PairCount

def density : ℤ := 24
def phase (n u : ℤ) : ℤ :=
  let X:=density*u
  2*(X/n)+(if X%n=0 then 0 else 1)

/-- The half-step sample identifies both open intervals and their endpoints
for every rational cut with denominator 24. -/
lemma phase_cut (n u k : ℤ) (hn : 0<n) :
    (density*u<k*n ↔ phase n u<2*k) ∧ (density*u=k*n ↔ phase n u=2*k) := by
  let X:=density*u
  have hl:=Int.emod_nonneg X hn.ne'
  have hu:=Int.emod_lt_of_pos X hn
  have d:=Int.emod_add_ediv_mul X n
  change (X<k*n ↔ 2*(X/n)+(if X%n=0 then 0 else 1)<2*k) ∧
    (X=k*n ↔ 2*(X/n)+(if X%n=0 then 0 else 1)=2*k)
  have lt : X<k*n ↔ X/n<k := (Int.ediv_lt_iff_lt_mul hn).symm
  have eq : X=k*n ↔ X/n=k ∧ X%n=0 := by
    constructor
    · intro h
      simp [h,Int.mul_ediv_cancel _ hn.ne']
    · rintro ⟨e,r⟩
      rw [e,r,zero_add] at d
      exact d.symm
  rw [lt,eq]
  split_ifs <;> omega


theorem affine_phase (n u a b : ℤ) (hn : 0<n) (hd : a=0 ∨ a∣density*b) :
    (a*u+b*n<0 ↔ a*phase n u+b*(2*density)<0) ∧
    (a*u+b*n=0 ↔ a*phase n u+b*(2*density)=0) := by
  rcases hd with rfl|⟨v,hv⟩
  · simp only [zero_mul,zero_add,density]
    constructor
    · rw [mul_neg_iff,mul_neg_iff]
      norm_num [hn,not_lt_of_ge hn.le]
    · simp [mul_eq_zero,hn.ne']
  · by_cases az : a=0
    · subst a
      have b0 : b=0 := by norm_num [density] at hv;omega
      simp [b0]
    have cut:=phase_cut n u (-v) hn
    let X:=density*u+v*n
    let Y:=phase n u+2*v
    have lo : X<0 ↔ Y<0 := by dsimp [X,Y];simp only [neg_mul,mul_neg] at cut;omega
    have ze : X=0 ↔ Y=0 := by dsimp [X,Y];simp only [neg_mul,mul_neg] at cut;omega
    have hi : 0<X ↔ 0<Y := by omega
    have e : density*(a*u+b*n)=a*X := by dsimp [X];linear_combination n*hv
    have f : a*phase n u+b*(2*density)=a*Y := by dsimp [Y];linear_combination 2*hv
    have pos : 0<density := by decide
    have eq : density*(a*u+b*n)=0 ↔ a*phase n u+b*(2*density)=0 := by rw [e,f];simp [mul_eq_zero,az,ze]
    have lt : density*(a*u+b*n)<0 ↔ a*phase n u+b*(2*density)<0 := by
      rw [e,f];simp only [mul_neg_iff,lo,hi]
    simpa only [mul_eq_zero,pos.ne',false_or,mul_neg_iff,pos,not_lt_of_ge pos.le,true_and,false_and,or_false] using And.intro lt eq

end ThreeRays.Charts.Small


namespace ThreeRays.Roots
open Finset Polynomial
open scoped BigOperators

lemma powers_equal_iff {p : ℕ} {z : ℂ} (hp : 0<p) (h : IsPrimitiveRoot z p) (a b : ℕ) :
    z^a=z^b ↔ a%p=b%p := by
  have red (k : ℕ) : z^k=z^(k%p) := by
    conv_lhs => rw [←Nat.mod_add_div k p,pow_add,pow_mul,h.pow_eq_one,one_pow,mul_one]
  rw [red a,red b]
  constructor
  · exact h.pow_inj (Nat.mod_lt _ hp) (Nat.mod_lt _ hp)
  · exact congrArg (fun k : ℕ => z^k)

lemma character_sum {p : ℕ} {z : ℂ} (hp : 0<p) (h : IsPrimitiveRoot z p) (a b : ℕ) :
    (∑ t ∈ range p, (z^a/z^b)^t) = if a%p=b%p then (p:ℂ) else 0 := by
  have nz:=h.ne_zero hp.ne'
  by_cases eql : a%p=b%p
  · rw [if_pos eql,(powers_equal_iff hp h a b).2 eql,div_self (pow_ne_zero _ nz)]
    simp
  · rw [if_neg eql]
    have neq : z^a/z^b≠1 := fun e => eql ((powers_equal_iff hp h a b).1 ((div_eq_one_iff_eq (pow_ne_zero _ nz)).1 e))
    have eqn : (z^a/z^b)^p=1 := by
      rw [div_pow,←pow_mul,←pow_mul,Nat.mul_comm a p,Nat.mul_comm b p,pow_mul,pow_mul,h.pow_eq_one];simp
    have zero := geom_sum_mul (z^a/z^b) p
    rw [eqn,sub_self] at zero
    exact (mul_eq_zero.mp zero).resolve_right (sub_ne_zero.mpr neq)

def twisted {k : ℕ} (base z : ℂ) (e : Fin k → ℕ) (t : ℕ) :=
  ∑ i, base^(e i)*(z^(e i))^t

def residueSum {k : ℕ} (base : ℂ) (e : Fin k → ℕ) (p r : ℕ) :=
  ∑ i, if e i%p=r%p then base^(e i) else 0

/-- Fourier projection onto a single residue class of a vanishing sum. -/
theorem project_residue {k p : ℕ} (base z : ℂ) (e : Fin k→ℕ)
    (hp : 0<p) (h : IsPrimitiveRoot z p) (r : ℕ) :
    (∑ t ∈ range p, twisted base z e t/(z^r)^t) = (p:ℂ)*residueSum base e p r := by
  unfold twisted residueSum
  simp_rw [Finset.sum_div, mul_div_assoc,←div_pow]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [←Finset.mul_sum,character_sum hp h]
  split_ifs <;> ring

/-- A rational relation among powers of a primitive root persists after
raising it to any exponent coprime to its order. -/
theorem coprime_conjugate {k N : ℕ} (z : ℂ) (e : Fin k→ℕ)
    (hn : 0<N) (h : IsPrimitiveRoot z N) (zero : (∑ i, z^(e i))=0)
    (t : ℕ) (cop : t.Coprime N) : (∑ i, (z^t)^(e i))=0 := by
  let f : ℚ[X] := ∑ i, X^(e i)
  have hz : aeval z f=0 := by simpa [f] using zero
  have ht:=h.pow_of_coprime t cop
  have d : minpoly ℚ z ∣ f := minpoly.dvd ℚ z hz
  have eqmin : minpoly ℚ (z^t)=minpoly ℚ z := by
    rw [←cyclotomic_eq_minpoly_rat h hn,←cyclotomic_eq_minpoly_rat ht hn]
  rw [←eqmin] at d
  have out := (minpoly.dvd_iff.mp d)
  simpa [f] using out

end ThreeRays.Roots


namespace ThreeRays.Roots
open Finset
open scoped BigOperators

lemma good_exponent {p m t : ℕ} (hp : p.Prime) (h : ¬p∣1+t*m) :
    (1+t*m).Coprime (m*p) := by
  apply Nat.coprime_mul_iff_right.mpr
  constructor
  · simpa [Nat.add_comm] using (Nat.coprime_mul_right_add_right m 1 t).2 (Nat.coprime_one_right m) |>.symm
  · exact (hp.coprime_iff_not_dvd.mpr h).symm

lemma unique_bad {p m t s : ℕ} (hp : p.Prime) (m_not : ¬p∣m)
    (ht : t<p) (hs : s<p) (bt : p∣1+t*m) (bs : p∣1+s*m) : t=s := by
  letI : Fact p.Prime := ⟨hp⟩
  have zero (j : ℕ) (b : p∣1+j*m) : (1:ZMod p)+(j:ZMod p)*m=0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff (1+j*m) p).2 b
  have h : ((t:ZMod p)-s)*m=0 := by linear_combination zero t bt-zero s bs
  have mn : (m:ZMod p)≠0 := fun e => m_not ((ZMod.natCast_eq_zero_iff m p).1 e)
  have elt := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right mn)
  have eqmod := (ZMod.natCast_eq_natCast_iff t s p).1 elt
  exact eqmod.eq_of_lt_of_lt ht hs

lemma twist_zero_of_good {k m p : ℕ} (base : ℂ) (e : Fin k → ℕ)
    (hn : 0 < m*p) (pr : IsPrimitiveRoot base (m*p)) (zero : (∑ i,base^(e i))=0)
    (t : ℕ) (good : (1+t*m).Coprime (m*p)) : twisted base (base^m) e t=0 := by
  have z:=coprime_conjugate base e hn pr zero _ good
  rw [←z]
  unfold twisted
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_add,pow_one,mul_pow,←pow_mul,←pow_mul,←pow_mul]
  congr 2
  ring

lemma absent_residue {k p : ℕ} (less : k<p) (e : Fin k→ℕ) :
    ∃ r : Fin p, ∀ i, e i%p≠r.val := by
  classical
  let f : Fin k→Fin p := fun i=>⟨e i%p,Nat.mod_lt _ (by omega)⟩
  by_contra! h
  have sur : Function.Surjective f := by
    intro r
    obtain ⟨i,hi⟩ := h r
    exact ⟨i,Fin.ext hi⟩
  have := Fintype.card_le_of_surjective f sur
  simp only [Fintype.card_fin] at this
  omega

/-- When one residue is missing and all nonzero Fourier modes are concentrated
at one frequency, evaluation at that missing residue forces every mode to vanish. -/
lemma no_lone_mode {k p : ℕ} (base z : ℂ) (e : Fin k→ℕ) (hp : 0<p)
    (pr : IsPrimitiveRoot z p) (absent : ∃ r : Fin p, ∀ i, e i%p≠r.val)
    (unique : ∀ t s, t<p → s<p → twisted base z e t≠0 → twisted base z e s≠0 → t=s)
    (t : ℕ) (ht : t<p) : twisted base z e t=0 := by
  classical
  by_contra hn
  obtain ⟨r,hr⟩:=absent
  have total:=project_residue base z e hp pr r.val
  have miss : residueSum base e p r.val=0 := by
    simp [residueSum,Nat.mod_eq_of_lt r.isLt,hr]
  rw [miss,mul_zero,Finset.sum_eq_single t] at total
  · exact hn ((div_eq_zero_iff.mp total).resolve_right (pow_ne_zero _ (pow_ne_zero _ (pr.ne_zero hp.ne'))))
  · intro j hj ne
    have h : twisted base z e j=0 := by
      by_contra h
      exact ne (unique j t (Finset.mem_range.mp hj) ht h hn)
    simp [h]
  · simp [ht]

end ThreeRays.Roots


namespace ThreeRays.Roots
open Finset
open scoped BigOperators

def minimal {k : ℕ} (f : Fin k→ℂ) :=
  ∀ s : Finset (Fin k), s.Nonempty → (∑ i ∈ s, f i)=0 → s=univ

/-- A repeated prime factor of the common order may be removed from every
exponent of a minimal normalized relation. The same holds for primes larger
than the number of terms. -/
theorem strip_prime {k m p : ℕ} (base : ℂ) (e : Fin k→ℕ)
    (hm : 0 < m) (hp : p.Prime) (pr : IsPrimitiveRoot base (m*p))
    (zero : (∑ i,base^(e i))=0) (minim : minimal fun i=>base^(e i))
    (first : ∃ i, e i=0) (factor : p∣m ∨ k<p) : ∀ i, p∣e i := by
  classical
  let z:=base^m
  have hz : IsPrimitiveRoot z p := by
    have a:=pr.pow_of_dvd hm.ne' (dvd_mul_right m p)
    simpa [z,Nat.mul_div_cancel_left _ hm] using a
  have orderPos := Nat.mul_pos hm hp.pos
  have good (t : ℕ) (h : ¬p∣1+t*m) : twisted base z e t=0 :=
    twist_zero_of_good base e orderPos pr zero t (good_exponent hp h)
  have modes (t : ℕ) (ht : t<p) : twisted base z e t=0 := by
    by_cases sub : p∣m
    · apply good t
      intro bad
      have h := Nat.dvd_sub bad (dvd_mul_of_dvd_right sub t)
      exact hp.not_dvd_one (by simpa using h)
    · apply no_lone_mode base z e hp.pos hz (absent_residue (factor.resolve_left sub) e) _ t ht
      intro a b ha hb za zb
      apply unique_bad hp sub ha hb
      · by_contra ng
        exact za (good a ng)
      · by_contra ng
        exact zb (good b ng)
  have proj:=project_residue base z e hp.pos hz 0
  have lhs : (∑ t ∈ range p, twisted base z e t/(z^0)^t)=0 :=
    Finset.sum_eq_zero (fun t h => by rw [modes t (mem_range.mp h)];simp)
  rw [lhs] at proj
  have zp : (p:ℂ)≠0 := by exact_mod_cast hp.ne_zero
  have sum0 := (mul_eq_zero.mp proj.symm).resolve_left zp
  let S := univ.filter fun i=>e i%p=0
  obtain ⟨i,hi⟩:=first
  have nonempty : S.Nonempty := ⟨i,by simp [S,hi]⟩
  have van : (∑ i ∈ S,base^(e i))=0 := by
    calc
      _ = residueSum base e p 0 := by
        unfold S residueSum
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro a _
        by_cases h:e a%p=0 <;> simp [h]
      _ = 0 := sum0
  have all := minim S nonempty van
  intro j
  have mem : j∈S := all ▸ mem_univ j
  have modzero : e j%p=0 := (mem_filter.mp mem).2
  exact Nat.dvd_of_mod_eq_zero modzero

end ThreeRays.Roots


namespace ThreeRays.Roots

theorem bad_prime {n : ℕ} (hn : 0<n) (not_small : ¬n∣30) :
    ∃ p, p.Prime ∧ p∣n ∧ (p∣n/p ∨ 6<p) := by
  by_contra! h
  have sf : Squarefree n := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hd
    obtain ⟨b,hb⟩:=hd
    have dp : p∣n := hb ▸ dvd_mul_of_dvd_left (dvd_mul_right p p) b
    have b' : n/p=p*b := by
      rw [hb,Nat.mul_assoc,Nat.mul_div_cancel_left _ hp.pos]
    exact (h p hp dp).1 (b' ▸ dvd_mul_right p b)
  apply not_small
  rw [←Nat.prod_primeFactors_of_squarefree sf,Nat.prod_primeFactors_dvd_iff (by decide : (30:ℕ)≠0)]
  intro p hp
  obtain ⟨prime,div,_⟩:=Nat.mem_primeFactors.mp hp
  have bound:=(h p prime div).2
  apply Nat.mem_primeFactors.mpr
  refine ⟨prime,?_,by decide⟩
  interval_cases p <;> first | decide | norm_num at prime

end ThreeRays.Roots


namespace ThreeRays.Roots
open Finset
open scoped BigOperators

/-- Mann's order bound for an irreducible six-term vanishing sum, normalized
to contain 1. Every term is a thirtieth root of unity. -/
theorem mann_six (N : ℕ) (z : ℂ) (e : Fin 6→ℕ) (hn : 0<N)
    (pr : IsPrimitiveRoot z N) (zero : (∑ i,z^(e i))=0)
    (mn : minimal fun i=>z^(e i)) (first : ∃ i, e i=0) : ∀i,(z^(e i))^30=1 := by
  induction N using Nat.strong_induction_on generalizing z e with
  | h N ih =>
    intro i
    by_cases d : N∣30
    · obtain ⟨t,ht⟩:=d
      calc
        (z^(e i))^30=(z^N)^(e i*t) := by rw [←pow_mul,←pow_mul,ht];congr 1;ring
        _ = 1 := by rw [pr.pow_eq_one,one_pow]
    · obtain ⟨p,prime,dp,factor⟩:=bad_prime hn d
      let m:=N/p
      have eq : m*p=N := Nat.div_mul_cancel dp
      have mpos : 0 < m := Nat.div_pos (Nat.le_of_dvd hn dp) prime.pos
      have mlt : m<N := Nat.div_lt_self hn prime.one_lt
      have all:=strip_prime z e mpos prime (eq.symm ▸ pr) zero mn first factor
      let next:=fun i=>e i/p
      have rep (j : Fin 6) : (z^p)^(next j)=z^(e j) := by
        rw [←pow_mul,Nat.mul_comm]
        dsimp only [next]
        rw [Nat.div_mul_cancel (all j)]
      have z0 : (∑ j,(z^p)^(next j))=0 := by simp only [rep];exact zero
      have min' : minimal fun j=>(z^p)^(next j) := by simpa only [rep] using mn
      have first' : ∃ j,next j=0 := by obtain ⟨j,hj⟩:=first;exact ⟨j,by simp [next,hj]⟩
      rw [←rep i]
      exact ih m mlt (z^p) next mpos (pr.pow_of_dvd prime.ne_zero dp) z0 min' first' i

end ThreeRays.Roots


namespace ThreeRays.Roots
open ComplexConjugate

def unit (x : ℂ) := x*conj x=1
def sumEquation (u v w : ℂ) := u+v+w=u*v+v*w+w*u
def inversePair (a b : ℂ) := a+b=1 ∧ a*b=1
def fixedSixths (u v w : ℂ) := inversePair u v ∨ inversePair v w ∨ inversePair w u

lemma unit_ne {x : ℂ} (h : unit x) : x≠0 := by
  intro e
  simp [unit,e] at h

lemma unit_mul {x y : ℂ} (u : unit x) (v : unit y) : unit (x*y) := by
  unfold unit at *
  rw [map_mul]
  linear_combination (y*conj y)*u+v

/-- Two unit vectors whose sum also has length one are separated by 120 degrees. -/
lemma equilateral {x y : ℂ} (hx : unit x) (hy : unit y) (hs : unit (x+y)) :
    x^2+x*y+y^2=0 := by
  unfold unit at *
  rw [map_add] at hs
  linear_combination (x*y)*hs - (x*y+y^2)*hx - (x^2+x*y)*hy

lemma shared_product {u v : ℂ} (hu : unit u) (hv : unit v) (h : u+v=u*v) :
    inversePair u v := by
  have c:=congrArg (fun z:ℂ=>conj z) h
  simp only [map_add,map_mul] at c
  unfold unit at hu hv
  have h1 : u+v=1 := by
    linear_combination (u*v)*c - v*hu - u*hv + (v*conj v)*hu + hv
  exact ⟨h1,h ▸ h1⟩

lemma mixed_product {u v w : ℂ} (hu : unit u) (hv : unit v) (hw : unit w)
    (eq : sumEquation u v w) (tri : u+v=v*w) : fixedSixths u v w := by
  have cv := congrArg (fun z:ℂ=>conj z) tri
  simp only [map_add,map_mul] at cv
  have uv : u=v*(w-1) := by linear_combination tri
  have sw : unit (v+w) := by
    have comp : w=u*(v+w) := by unfold sumEquation at eq;linear_combination eq-tri
    unfold unit at hu hw ⊢
    rw [comp,map_mul] at hw
    linear_combination hw-((v+w)*conj (v+w))*hu
  have q := equilateral hv hw sw
  have wq : w^2-w+1=0 := by
    have ss : unit (u+v) := tri ▸ unit_mul hv hw
    have e := equilateral hu hv ss
    rw [uv] at e
    have p : v^2*(w^2-w+1)=0 := by linear_combination e
    exact (mul_eq_zero.mp p).resolve_left (pow_ne_zero _ (unit_ne hv))
  have f : (v+1)*(v+w-1)=0 := by linear_combination q-wq
  rcases mul_eq_zero.mp f with one|other
  · right;right
    constructor
    · linear_combination uv+(w-1)*one
    · linear_combination w*uv+w*(w-1)*one-wq
  · right;left
    constructor
    · linear_combination other
    · linear_combination w*other-wq

end ThreeRays.Roots


namespace ThreeRays.Roots

/-- The three one-parameter families coming from an opposite pair of terms. -/
def inverseTriple (u v w : ℂ) :=
  (u=1 ∧ v*w=1) ∨ (v=1 ∧ w*u=1) ∨ (w=1 ∧ u*v=1)
def negativeTriple (u v w : ℂ) :=
  (u+v=0 ∧ w=u*v) ∨ (v+w=0 ∧ u=v*w) ∨ (w+u=0 ∧ v=w*u)
def cancels (u v w : ℂ) :=
  u+v=0 ∨ v+w=0 ∨ w+u=0 ∨ u*v+v*w=0 ∨ v*w+w*u=0 ∨ w*u+u*v=0 ∨
  u=u*v ∨ u=v*w ∨ u=w*u ∨ v=u*v ∨ v=v*w ∨ v=w*u ∨ w=u*v ∨ w=v*w ∨ w=w*u

lemma rotating (u v w : ℂ) : sumEquation u v w ↔ sumEquation v w u := by
  unfold sumEquation
  constructor <;> intro h <;> linear_combination h
lemma rotClass (u v w : ℂ) :
    (inverseTriple u v w ∨ negativeTriple u v w) ↔ (inverseTriple v w u ∨ negativeTriple v w u) := by
  unfold inverseTriple negativeTriple
  tauto

lemma oppositeSingles {u v w : ℂ} (eq : sumEquation u v w) (h : u+v=0) :
    inverseTriple u v w ∨ negativeTriple u v w := by
  right;left;refine ⟨h,?_⟩
  unfold sumEquation at eq
  linear_combination eq+(w-1)*h

lemma diagonal {u v w : ℂ} (eq : sumEquation u v w) (h : u=v*w) :
    inverseTriple u v w ∨ negativeTriple u v w := by
  have f : (v+w)*(1-u)=0 := by unfold sumEquation at eq;linear_combination eq-h
  rcases mul_eq_zero.mp f with z|z
  · right;right;left;exact ⟨z,h⟩
  · left;left;exact ⟨by linear_combination -z,by linear_combination -z-h⟩

lemma fixed_one {u v w : ℂ} (eq : sumEquation u v w) (h : u=1) :
    inverseTriple u v w ∨ negativeTriple u v w := by
  left;left;refine ⟨h,?_⟩
  unfold sumEquation at eq
  linear_combination -eq+(1-v-w)*h

lemma distinct_factor {u v : ℂ} (h : u=u*v) (nz : u≠0) : v=1 := by
  have e : u*(1-v)=0 := by linear_combination h
  have b:=(mul_eq_zero.mp e).resolve_left nz
  linear_combination -b

theorem classify_opposite {u v w : ℂ} (hu : unit u) (hv : unit v) (hw : unit w)
    (eq : sumEquation u v w) (c : cancels u v w) : inverseTriple u v w ∨ negativeTriple u v w := by
  have e1:=(rotating u v w).1 eq
  have e2:=(rotating v w u).1 e1
  have r1:=(rotClass u v w).2
  have r2:=fun h => r1 ((rotClass v w u).2 h)
  have nz:=unit_ne hu
  have nv:=unit_ne hv
  have nw:=unit_ne hw
  rcases c with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact oppositeSingles eq h
  · exact r1 (oppositeSingles e1 h)
  · exact r2 (oppositeSingles e2 h)
  · have f : v*(w+u)=0 := by linear_combination h
    exact r2 (oppositeSingles e2 ((mul_eq_zero.mp f).resolve_left nv))
  · have f : w*(u+v)=0 := by linear_combination h
    exact oppositeSingles eq ((mul_eq_zero.mp f).resolve_left nw)
  · have f : u*(v+w)=0 := by linear_combination h
    exact r1 (oppositeSingles e1 ((mul_eq_zero.mp f).resolve_left nz))
  · exact r1 (fixed_one e1 (distinct_factor h nz))
  · exact diagonal eq h
  · exact r2 (fixed_one e2 (distinct_factor (mul_comm w u ▸ h) nz))
  · exact fixed_one eq (distinct_factor (mul_comm u v ▸ h) nv)
  · exact r2 (fixed_one e2 (distinct_factor h nv))
  · exact r1 (diagonal e1 h)
  · exact r2 (diagonal e2 h)
  · exact r1 (fixed_one e1 (distinct_factor (mul_comm v w ▸ h) nw))
  · exact fixed_one eq (distinct_factor h nw)

end ThreeRays.Roots


namespace ThreeRays.Roots

def regular (u v w : ℂ) := u+v+w=0 ∧ u^3=v^3 ∧ v^3=w^3 ∧ u≠v ∧ v≠w ∧ w≠u

lemma rotateEq (u v w : ℂ) : sumEquation u v w ↔ sumEquation v w u := by
  unfold sumEquation;constructor <;> intro h <;> linear_combination h

lemma swapEq (u v w : ℂ) : sumEquation u v w ↔ sumEquation v u w := by
  unfold sumEquation;constructor <;> intro h <;> linear_combination h

lemma rotateFixed (u v w : ℂ) : fixedSixths u v w ↔ fixedSixths v w u := by
  unfold fixedSixths;tauto

lemma oppositeOrder (u v : ℂ) : inversePair u v ↔ inversePair v u := by
  unfold inversePair;rw [add_comm,mul_comm]

lemma swapFixed (u v w : ℂ) : fixedSixths u v w ↔ fixedSixths v u w := by
  unfold fixedSixths
  rw [oppositeOrder u v,oppositeOrder v w,oppositeOrder w u]
  tauto

lemma pureTriangle {u v w : ℂ} (hu : unit u) (hv : unit v) (hw : unit w)
    (eq : sumEquation u v w) (tri : u+v+w=0) : regular u v w := by
  have product : u*v+v*w+w*u=0 := by unfold sumEquation at eq;linear_combination tri-eq
  have pair {a b c : ℂ} (ha : a≠0) (s : a+b+c=0) (p : a*b+b*c+c*a=0) :
      a^3=b^3 ∧ a≠b := by
    have q : a^2+a*b+b^2=0 := by linear_combination (a+b)*s-p
    constructor
    · linear_combination (a-b)*q
    · intro e
      rw [←e] at q
      exact (pow_ne_zero 2 ha) (by linear_combination (1/3:ℂ)*q)
  have p:=pair (unit_ne hu) tri product
  have q:=pair (a:=v) (b:=w) (c:=u) (unit_ne hv) (by linear_combination tri) (by linear_combination product)
  have r:=pair (a:=w) (b:=u) (c:=v) (unit_ne hw) (by linear_combination tri) (by linear_combination product)
  exact ⟨tri,p.1,q.1,p.2,q.2,r.2⟩

/-- Up to exchanging a zero triangle with its complement, three signed terms
sum either as three originals or as two originals equal to one product. -/
def triangleCut (u v w : ℂ) :=
  u+v+w=0 ∨ u+v=u*v ∨ u+v=v*w ∨ u+v=w*u ∨
  v+w=v*w ∨ v+w=w*u ∨ v+w=u*v ∨ w+u=w*u ∨ w+u=u*v ∨ w+u=v*w

theorem classify_triangle {u v w : ℂ} (hu : unit u) (hv : unit v) (hw : unit w)
    (eq : sumEquation u v w) (tri : triangleCut u v w) : regular u v w ∨ fixedSixths u v w := by
  have e1:=(rotateEq u v w).1 eq
  have e2:=(rotateEq v w u).1 e1
  have shared {a b c : ℂ} (ha : unit a) (hb : unit b) (hc : unit c)
      (he : sumEquation a b c) (h : a+b=c*a) : fixedSixths a b c := by
    apply (swapFixed a b c).2
    apply mixed_product hb ha hc ((swapEq a b c).1 he)
    linear_combination h
  rcases tri with h|h|h|h|h|h|h|h|h|h
  · exact Or.inl (pureTriangle hu hv hw eq h)
  · exact Or.inr (Or.inl (shared_product hu hv h))
  · exact Or.inr (mixed_product hu hv hw eq h)
  · exact Or.inr (shared hu hv hw eq h)
  · exact Or.inr (Or.inr (Or.inl (shared_product hv hw h)))
  · exact Or.inr ((rotateFixed u v w).2 (mixed_product hv hw hu e1 h))
  · exact Or.inr ((rotateFixed u v w).2 (shared hv hw hu e1 h))
  · exact Or.inr (Or.inr (Or.inr (shared_product hw hu h)))
  · exact Or.inr ((rotateFixed u v w).2 ((rotateFixed v w u).2 (mixed_product hw hu hv e2 h)))
  · exact Or.inr ((rotateFixed u v w).2 ((rotateFixed v w u).2 (shared hw hu hv e2 h)))

end ThreeRays.Roots


namespace ThreeRays.Roots

def terms (u v w : ℂ) : Fin 6 → ℂ := ![u,v,w,-(u*v),-(v*w),-(w*u)]

def subsum (u v w : ℂ) (s : Finset (Fin 6)) := ∑ i ∈ s,terms u v w i

def decomposable (u v w : ℂ) :=
  ∃ s : Finset (Fin 6), s.Nonempty ∧ s≠Finset.univ ∧ subsum u v w s=0

/-- A mask states a particular finite vanishing relation between these six terms. -/
def maskSum (u v w : ℂ) (mask : ℕ) : ℂ :=
  ∑ i : Fin 6, if mask.testBit i.val then terms u v w i else 0

def mask (s : Finset (Fin 6)) : ℕ :=
  (if 0∈s then 1 else 0)+(if 1∈s then 2 else 0)+(if 2∈s then 4 else 0)+
  (if 3∈s then 8 else 0)+(if 4∈s then 16 else 0)+(if 5∈s then 32 else 0)

lemma mask_correct (s : Finset (Fin 6)) :
    (∀ i : Fin 6, (mask s).testBit i.val=true ↔ i∈s) ∧ mask s < 64 ∧
    (mask s=0 ↔ s=∅) ∧ (mask s=63 ↔ s=Finset.univ) := by
  revert s
  decide +kernel

lemma subsum_mask (u v w : ℂ) (s : Finset (Fin 6)) :
    subsum u v w s=maskSum u v w (mask s) := by
  unfold subsum maskSum
  simp_rw [(mask_correct s).1]
  rw [←Finset.sum_filter]
  simp

end ThreeRays.Roots


namespace ThreeRays.Roots

set_option maxHeartbeats 2500000 in
theorem classify_decomposable {u v w : ℂ} (hu : unit u) (hv : unit v) (hw : unit w)
    (he : sumEquation u v w) (de : decomposable u v w) :
    (inverseTriple u v w ∨ negativeTriple u v w) ∨ (regular u v w ∨ fixedSixths u v w) := by
  obtain ⟨s,hs,hsu,hz⟩:=de
  rw [subsum_mask] at hz
  have hl : 0 < mask s := Nat.pos_of_ne_zero (fun e => hs.ne_empty ((mask_correct s).2.2.1.1 e))
  have hh : mask s<63 := by
    have a:=(mask_correct s).2.1
    have b : mask s ≠ 63 := fun e => hsu ((mask_correct s).2.2.2.1 e)
    omega
  generalize e : mask s=k at hz hl hh
  unfold sumEquation at he
  have nu:=unit_ne hu
  have nv:=unit_ne hv
  have nw:=unit_ne hw
  interval_cases k
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 1 0=true by decide,show Nat.testBit 1 1=false by decide,show Nat.testBit 1 2=false by decide,show Nat.testBit 1 3=false by decide,show Nat.testBit 1 4=false by decide,show Nat.testBit 1 5=false by decide] at hz
    exact False.elim (nu (by linear_combination hz))
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 2 0=false by decide,show Nat.testBit 2 1=true by decide,show Nat.testBit 2 2=false by decide,show Nat.testBit 2 3=false by decide,show Nat.testBit 2 4=false by decide,show Nat.testBit 2 5=false by decide] at hz
    exact False.elim (nv (by linear_combination hz))
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 3 0=true by decide,show Nat.testBit 3 1=true by decide,show Nat.testBit 3 2=false by decide,show Nat.testBit 3 3=false by decide,show Nat.testBit 3 4=false by decide,show Nat.testBit 3 5=false by decide] at hz
    left
    apply classify_opposite hu hv hw he
    unfold cancels
    left
    linear_combination hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 4 0=false by decide,show Nat.testBit 4 1=false by decide,show Nat.testBit 4 2=true by decide,show Nat.testBit 4 3=false by decide,show Nat.testBit 4 4=false by decide,show Nat.testBit 4 5=false by decide] at hz
    exact False.elim (nw (by linear_combination hz))
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 5 0=true by decide,show Nat.testBit 5 1=false by decide,show Nat.testBit 5 2=true by decide,show Nat.testBit 5 3=false by decide,show Nat.testBit 5 4=false by decide,show Nat.testBit 5 5=false by decide] at hz
    left
    apply classify_opposite hu hv hw he
    unfold cancels
    right
    right
    left
    linear_combination hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 6 0=false by decide,show Nat.testBit 6 1=true by decide,show Nat.testBit 6 2=true by decide,show Nat.testBit 6 3=false by decide,show Nat.testBit 6 4=false by decide,show Nat.testBit 6 5=false by decide] at hz
    left
    apply classify_opposite hu hv hw he
    unfold cancels
    right
    left
    linear_combination hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 7 0=true by decide,show Nat.testBit 7 1=true by decide,show Nat.testBit 7 2=true by decide,show Nat.testBit 7 3=false by decide,show Nat.testBit 7 4=false by decide,show Nat.testBit 7 5=false by decide] at hz
    right
    apply classify_triangle hu hv hw he
    unfold triangleCut
    left
    linear_combination hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 8 0=false by decide,show Nat.testBit 8 1=false by decide,show Nat.testBit 8 2=false by decide,show Nat.testBit 8 3=true by decide,show Nat.testBit 8 4=false by decide,show Nat.testBit 8 5=false by decide] at hz
    tauto
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 9 0=true by decide,show Nat.testBit 9 1=false by decide,show Nat.testBit 9 2=false by decide,show Nat.testBit 9 3=true by decide,show Nat.testBit 9 4=false by decide,show Nat.testBit 9 5=false by decide] at hz
    left
    apply classify_opposite hu hv hw he
    unfold cancels
    right
    right
    right
    right
    right
    right
    left
    linear_combination hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 10 0=false by decide,show Nat.testBit 10 1=true by decide,show Nat.testBit 10 2=false by decide,show Nat.testBit 10 3=true by decide,show Nat.testBit 10 4=false by decide,show Nat.testBit 10 5=false by decide] at hz
    left
    apply classify_opposite hu hv hw he
    unfold cancels
    right
    right
    right
    right
    right
    right
    right
    right
    right
    left
    linear_combination hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 11 0=true by decide,show Nat.testBit 11 1=true by decide,show Nat.testBit 11 2=false by decide,show Nat.testBit 11 3=true by decide,show Nat.testBit 11 4=false by decide,show Nat.testBit 11 5=false by decide] at hz
    right
    apply classify_triangle hu hv hw he
    unfold triangleCut
    right
    left
    linear_combination hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 12 0=false by decide,show Nat.testBit 12 1=false by decide,show Nat.testBit 12 2=true by decide,show Nat.testBit 12 3=true by decide,show Nat.testBit 12 4=false by decide,show Nat.testBit 12 5=false by decide] at hz
    left
    apply classify_opposite hu hv hw he
    unfold cancels
    right
    right
    right
    right
    right
    right
    right
    right
    right
    right
    right
    right
    left
    linear_combination hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 13 0=true by decide,show Nat.testBit 13 1=false by decide,show Nat.testBit 13 2=true by decide,show Nat.testBit 13 3=true by decide,show Nat.testBit 13 4=false by decide,show Nat.testBit 13 5=false by decide] at hz
    right
    apply classify_triangle hu hv hw he
    unfold triangleCut
    right
    right
    right
    right
    right
    right
    right
    right
    left
    linear_combination hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 14 0=false by decide,show Nat.testBit 14 1=true by decide,show Nat.testBit 14 2=true by decide,show Nat.testBit 14 3=true by decide,show Nat.testBit 14 4=false by decide,show Nat.testBit 14 5=false by decide] at hz
    right
    apply classify_triangle hu hv hw he
    unfold triangleCut
    right
    right
    right
    right
    right
    right
    left
    linear_combination hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 15 0=true by decide,show Nat.testBit 15 1=true by decide,show Nat.testBit 15 2=true by decide,show Nat.testBit 15 3=true by decide,show Nat.testBit 15 4=false by decide,show Nat.testBit 15 5=false by decide] at hz
    left
    apply classify_opposite hu hv hw he
    unfold cancels
    right
    right
    right
    right
    left
    linear_combination -(he-hz)
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 16 0=false by decide,show Nat.testBit 16 1=false by decide,show Nat.testBit 16 2=false by decide,show Nat.testBit 16 3=false by decide,show Nat.testBit 16 4=true by decide,show Nat.testBit 16 5=false by decide] at hz
    tauto
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 17 0=true by decide,show Nat.testBit 17 1=false by decide,show Nat.testBit 17 2=false by decide,show Nat.testBit 17 3=false by decide,show Nat.testBit 17 4=true by decide,show Nat.testBit 17 5=false by decide] at hz
    left
    apply classify_opposite hu hv hw he
    unfold cancels
    right
    right
    right
    right
    right
    right
    right
    left
    linear_combination hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 18 0=false by decide,show Nat.testBit 18 1=true by decide,show Nat.testBit 18 2=false by decide,show Nat.testBit 18 3=false by decide,show Nat.testBit 18 4=true by decide,show Nat.testBit 18 5=false by decide] at hz
    left
    apply classify_opposite hu hv hw he
    unfold cancels
    right
    right
    right
    right
    right
    right
    right
    right
    right
    right
    left
    linear_combination hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 19 0=true by decide,show Nat.testBit 19 1=true by decide,show Nat.testBit 19 2=false by decide,show Nat.testBit 19 3=false by decide,show Nat.testBit 19 4=true by decide,show Nat.testBit 19 5=false by decide] at hz
    right
    apply classify_triangle hu hv hw he
    unfold triangleCut
    right
    right
    left
    linear_combination hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 20 0=false by decide,show Nat.testBit 20 1=false by decide,show Nat.testBit 20 2=true by decide,show Nat.testBit 20 3=false by decide,show Nat.testBit 20 4=true by decide,show Nat.testBit 20 5=false by decide] at hz
    left
    apply classify_opposite hu hv hw he
    unfold cancels
    right
    right
    right
    right
    right
    right
    right
    right
    right
    right
    right
    right
    right
    left
    linear_combination hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 21 0=true by decide,show Nat.testBit 21 1=false by decide,show Nat.testBit 21 2=true by decide,show Nat.testBit 21 3=false by decide,show Nat.testBit 21 4=true by decide,show Nat.testBit 21 5=false by decide] at hz
    right
    apply classify_triangle hu hv hw he
    unfold triangleCut
    right
    right
    right
    right
    right
    right
    right
    right
    right
    linear_combination hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 22 0=false by decide,show Nat.testBit 22 1=true by decide,show Nat.testBit 22 2=true by decide,show Nat.testBit 22 3=false by decide,show Nat.testBit 22 4=true by decide,show Nat.testBit 22 5=false by decide] at hz
    right
    apply classify_triangle hu hv hw he
    unfold triangleCut
    right
    right
    right
    right
    left
    linear_combination hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 23 0=true by decide,show Nat.testBit 23 1=true by decide,show Nat.testBit 23 2=true by decide,show Nat.testBit 23 3=false by decide,show Nat.testBit 23 4=true by decide,show Nat.testBit 23 5=false by decide] at hz
    left
    apply classify_opposite hu hv hw he
    unfold cancels
    right
    right
    right
    right
    right
    left
    linear_combination -(he-hz)
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 24 0=false by decide,show Nat.testBit 24 1=false by decide,show Nat.testBit 24 2=false by decide,show Nat.testBit 24 3=true by decide,show Nat.testBit 24 4=true by decide,show Nat.testBit 24 5=false by decide] at hz
    left
    apply classify_opposite hu hv hw he
    unfold cancels
    right
    right
    right
    left
    linear_combination -(hz)
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 25 0=true by decide,show Nat.testBit 25 1=false by decide,show Nat.testBit 25 2=false by decide,show Nat.testBit 25 3=true by decide,show Nat.testBit 25 4=true by decide,show Nat.testBit 25 5=false by decide] at hz
    right
    apply classify_triangle hu hv hw he
    unfold triangleCut
    right
    right
    right
    right
    right
    left
    linear_combination he-hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 26 0=false by decide,show Nat.testBit 26 1=true by decide,show Nat.testBit 26 2=false by decide,show Nat.testBit 26 3=true by decide,show Nat.testBit 26 4=true by decide,show Nat.testBit 26 5=false by decide] at hz
    right
    apply classify_triangle hu hv hw he
    unfold triangleCut
    right
    right
    right
    right
    right
    right
    right
    left
    linear_combination he-hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 27 0=true by decide,show Nat.testBit 27 1=true by decide,show Nat.testBit 27 2=false by decide,show Nat.testBit 27 3=true by decide,show Nat.testBit 27 4=true by decide,show Nat.testBit 27 5=false by decide] at hz
    left
    apply classify_opposite hu hv hw he
    unfold cancels
    right
    right
    right
    right
    right
    right
    right
    right
    right
    right
    right
    right
    right
    right
    linear_combination he-hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 28 0=false by decide,show Nat.testBit 28 1=false by decide,show Nat.testBit 28 2=true by decide,show Nat.testBit 28 3=true by decide,show Nat.testBit 28 4=true by decide,show Nat.testBit 28 5=false by decide] at hz
    right
    apply classify_triangle hu hv hw he
    unfold triangleCut
    right
    right
    right
    left
    linear_combination he-hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 29 0=true by decide,show Nat.testBit 29 1=false by decide,show Nat.testBit 29 2=true by decide,show Nat.testBit 29 3=true by decide,show Nat.testBit 29 4=true by decide,show Nat.testBit 29 5=false by decide] at hz
    left
    apply classify_opposite hu hv hw he
    unfold cancels
    right
    right
    right
    right
    right
    right
    right
    right
    right
    right
    right
    left
    linear_combination he-hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 30 0=false by decide,show Nat.testBit 30 1=true by decide,show Nat.testBit 30 2=true by decide,show Nat.testBit 30 3=true by decide,show Nat.testBit 30 4=true by decide,show Nat.testBit 30 5=false by decide] at hz
    left
    apply classify_opposite hu hv hw he
    unfold cancels
    right
    right
    right
    right
    right
    right
    right
    right
    left
    linear_combination he-hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 31 0=true by decide,show Nat.testBit 31 1=true by decide,show Nat.testBit 31 2=true by decide,show Nat.testBit 31 3=true by decide,show Nat.testBit 31 4=true by decide,show Nat.testBit 31 5=false by decide] at hz
    exact False.elim ((mul_ne_zero nw nu) (by linear_combination -(he-hz)))
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 32 0=false by decide,show Nat.testBit 32 1=false by decide,show Nat.testBit 32 2=false by decide,show Nat.testBit 32 3=false by decide,show Nat.testBit 32 4=false by decide,show Nat.testBit 32 5=true by decide] at hz
    tauto
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 33 0=true by decide,show Nat.testBit 33 1=false by decide,show Nat.testBit 33 2=false by decide,show Nat.testBit 33 3=false by decide,show Nat.testBit 33 4=false by decide,show Nat.testBit 33 5=true by decide] at hz
    left
    apply classify_opposite hu hv hw he
    unfold cancels
    right
    right
    right
    right
    right
    right
    right
    right
    left
    linear_combination hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 34 0=false by decide,show Nat.testBit 34 1=true by decide,show Nat.testBit 34 2=false by decide,show Nat.testBit 34 3=false by decide,show Nat.testBit 34 4=false by decide,show Nat.testBit 34 5=true by decide] at hz
    left
    apply classify_opposite hu hv hw he
    unfold cancels
    right
    right
    right
    right
    right
    right
    right
    right
    right
    right
    right
    left
    linear_combination hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 35 0=true by decide,show Nat.testBit 35 1=true by decide,show Nat.testBit 35 2=false by decide,show Nat.testBit 35 3=false by decide,show Nat.testBit 35 4=false by decide,show Nat.testBit 35 5=true by decide] at hz
    right
    apply classify_triangle hu hv hw he
    unfold triangleCut
    right
    right
    right
    left
    linear_combination hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 36 0=false by decide,show Nat.testBit 36 1=false by decide,show Nat.testBit 36 2=true by decide,show Nat.testBit 36 3=false by decide,show Nat.testBit 36 4=false by decide,show Nat.testBit 36 5=true by decide] at hz
    left
    apply classify_opposite hu hv hw he
    unfold cancels
    right
    right
    right
    right
    right
    right
    right
    right
    right
    right
    right
    right
    right
    right
    linear_combination hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 37 0=true by decide,show Nat.testBit 37 1=false by decide,show Nat.testBit 37 2=true by decide,show Nat.testBit 37 3=false by decide,show Nat.testBit 37 4=false by decide,show Nat.testBit 37 5=true by decide] at hz
    right
    apply classify_triangle hu hv hw he
    unfold triangleCut
    right
    right
    right
    right
    right
    right
    right
    left
    linear_combination hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 38 0=false by decide,show Nat.testBit 38 1=true by decide,show Nat.testBit 38 2=true by decide,show Nat.testBit 38 3=false by decide,show Nat.testBit 38 4=false by decide,show Nat.testBit 38 5=true by decide] at hz
    right
    apply classify_triangle hu hv hw he
    unfold triangleCut
    right
    right
    right
    right
    right
    left
    linear_combination hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 39 0=true by decide,show Nat.testBit 39 1=true by decide,show Nat.testBit 39 2=true by decide,show Nat.testBit 39 3=false by decide,show Nat.testBit 39 4=false by decide,show Nat.testBit 39 5=true by decide] at hz
    left
    apply classify_opposite hu hv hw he
    unfold cancels
    right
    right
    right
    left
    linear_combination -(he-hz)
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 40 0=false by decide,show Nat.testBit 40 1=false by decide,show Nat.testBit 40 2=false by decide,show Nat.testBit 40 3=true by decide,show Nat.testBit 40 4=false by decide,show Nat.testBit 40 5=true by decide] at hz
    left
    apply classify_opposite hu hv hw he
    unfold cancels
    right
    right
    right
    right
    right
    left
    linear_combination -(hz)
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 41 0=true by decide,show Nat.testBit 41 1=false by decide,show Nat.testBit 41 2=false by decide,show Nat.testBit 41 3=true by decide,show Nat.testBit 41 4=false by decide,show Nat.testBit 41 5=true by decide] at hz
    right
    apply classify_triangle hu hv hw he
    unfold triangleCut
    right
    right
    right
    right
    left
    linear_combination he-hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 42 0=false by decide,show Nat.testBit 42 1=true by decide,show Nat.testBit 42 2=false by decide,show Nat.testBit 42 3=true by decide,show Nat.testBit 42 4=false by decide,show Nat.testBit 42 5=true by decide] at hz
    right
    apply classify_triangle hu hv hw he
    unfold triangleCut
    right
    right
    right
    right
    right
    right
    right
    right
    right
    linear_combination he-hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 43 0=true by decide,show Nat.testBit 43 1=true by decide,show Nat.testBit 43 2=false by decide,show Nat.testBit 43 3=true by decide,show Nat.testBit 43 4=false by decide,show Nat.testBit 43 5=true by decide] at hz
    left
    apply classify_opposite hu hv hw he
    unfold cancels
    right
    right
    right
    right
    right
    right
    right
    right
    right
    right
    right
    right
    right
    left
    linear_combination he-hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 44 0=false by decide,show Nat.testBit 44 1=false by decide,show Nat.testBit 44 2=true by decide,show Nat.testBit 44 3=true by decide,show Nat.testBit 44 4=false by decide,show Nat.testBit 44 5=true by decide] at hz
    right
    apply classify_triangle hu hv hw he
    unfold triangleCut
    right
    right
    left
    linear_combination he-hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 45 0=true by decide,show Nat.testBit 45 1=false by decide,show Nat.testBit 45 2=true by decide,show Nat.testBit 45 3=true by decide,show Nat.testBit 45 4=false by decide,show Nat.testBit 45 5=true by decide] at hz
    left
    apply classify_opposite hu hv hw he
    unfold cancels
    right
    right
    right
    right
    right
    right
    right
    right
    right
    right
    left
    linear_combination he-hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 46 0=false by decide,show Nat.testBit 46 1=true by decide,show Nat.testBit 46 2=true by decide,show Nat.testBit 46 3=true by decide,show Nat.testBit 46 4=false by decide,show Nat.testBit 46 5=true by decide] at hz
    left
    apply classify_opposite hu hv hw he
    unfold cancels
    right
    right
    right
    right
    right
    right
    right
    left
    linear_combination he-hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 47 0=true by decide,show Nat.testBit 47 1=true by decide,show Nat.testBit 47 2=true by decide,show Nat.testBit 47 3=true by decide,show Nat.testBit 47 4=false by decide,show Nat.testBit 47 5=true by decide] at hz
    exact False.elim ((mul_ne_zero nv nw) (by linear_combination -(he-hz)))
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 48 0=false by decide,show Nat.testBit 48 1=false by decide,show Nat.testBit 48 2=false by decide,show Nat.testBit 48 3=false by decide,show Nat.testBit 48 4=true by decide,show Nat.testBit 48 5=true by decide] at hz
    left
    apply classify_opposite hu hv hw he
    unfold cancels
    right
    right
    right
    right
    left
    linear_combination -(hz)
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 49 0=true by decide,show Nat.testBit 49 1=false by decide,show Nat.testBit 49 2=false by decide,show Nat.testBit 49 3=false by decide,show Nat.testBit 49 4=true by decide,show Nat.testBit 49 5=true by decide] at hz
    right
    apply classify_triangle hu hv hw he
    unfold triangleCut
    right
    right
    right
    right
    right
    right
    left
    linear_combination he-hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 50 0=false by decide,show Nat.testBit 50 1=true by decide,show Nat.testBit 50 2=false by decide,show Nat.testBit 50 3=false by decide,show Nat.testBit 50 4=true by decide,show Nat.testBit 50 5=true by decide] at hz
    right
    apply classify_triangle hu hv hw he
    unfold triangleCut
    right
    right
    right
    right
    right
    right
    right
    right
    left
    linear_combination he-hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 51 0=true by decide,show Nat.testBit 51 1=true by decide,show Nat.testBit 51 2=false by decide,show Nat.testBit 51 3=false by decide,show Nat.testBit 51 4=true by decide,show Nat.testBit 51 5=true by decide] at hz
    left
    apply classify_opposite hu hv hw he
    unfold cancels
    right
    right
    right
    right
    right
    right
    right
    right
    right
    right
    right
    right
    left
    linear_combination he-hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 52 0=false by decide,show Nat.testBit 52 1=false by decide,show Nat.testBit 52 2=true by decide,show Nat.testBit 52 3=false by decide,show Nat.testBit 52 4=true by decide,show Nat.testBit 52 5=true by decide] at hz
    right
    apply classify_triangle hu hv hw he
    unfold triangleCut
    right
    left
    linear_combination he-hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 53 0=true by decide,show Nat.testBit 53 1=false by decide,show Nat.testBit 53 2=true by decide,show Nat.testBit 53 3=false by decide,show Nat.testBit 53 4=true by decide,show Nat.testBit 53 5=true by decide] at hz
    left
    apply classify_opposite hu hv hw he
    unfold cancels
    right
    right
    right
    right
    right
    right
    right
    right
    right
    left
    linear_combination he-hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 54 0=false by decide,show Nat.testBit 54 1=true by decide,show Nat.testBit 54 2=true by decide,show Nat.testBit 54 3=false by decide,show Nat.testBit 54 4=true by decide,show Nat.testBit 54 5=true by decide] at hz
    left
    apply classify_opposite hu hv hw he
    unfold cancels
    right
    right
    right
    right
    right
    right
    left
    linear_combination he-hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 55 0=true by decide,show Nat.testBit 55 1=true by decide,show Nat.testBit 55 2=true by decide,show Nat.testBit 55 3=false by decide,show Nat.testBit 55 4=true by decide,show Nat.testBit 55 5=true by decide] at hz
    exact False.elim ((mul_ne_zero nu nv) (by linear_combination -(he-hz)))
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 56 0=false by decide,show Nat.testBit 56 1=false by decide,show Nat.testBit 56 2=false by decide,show Nat.testBit 56 3=true by decide,show Nat.testBit 56 4=true by decide,show Nat.testBit 56 5=true by decide] at hz
    right
    apply classify_triangle hu hv hw he
    unfold triangleCut
    left
    linear_combination he-hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 57 0=true by decide,show Nat.testBit 57 1=false by decide,show Nat.testBit 57 2=false by decide,show Nat.testBit 57 3=true by decide,show Nat.testBit 57 4=true by decide,show Nat.testBit 57 5=true by decide] at hz
    left
    apply classify_opposite hu hv hw he
    unfold cancels
    right
    left
    linear_combination he-hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 58 0=false by decide,show Nat.testBit 58 1=true by decide,show Nat.testBit 58 2=false by decide,show Nat.testBit 58 3=true by decide,show Nat.testBit 58 4=true by decide,show Nat.testBit 58 5=true by decide] at hz
    left
    apply classify_opposite hu hv hw he
    unfold cancels
    right
    right
    left
    linear_combination he-hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 59 0=true by decide,show Nat.testBit 59 1=true by decide,show Nat.testBit 59 2=false by decide,show Nat.testBit 59 3=true by decide,show Nat.testBit 59 4=true by decide,show Nat.testBit 59 5=true by decide] at hz
    exact False.elim (nw (by linear_combination he-hz))
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 60 0=false by decide,show Nat.testBit 60 1=false by decide,show Nat.testBit 60 2=true by decide,show Nat.testBit 60 3=true by decide,show Nat.testBit 60 4=true by decide,show Nat.testBit 60 5=true by decide] at hz
    left
    apply classify_opposite hu hv hw he
    unfold cancels
    left
    linear_combination he-hz
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 61 0=true by decide,show Nat.testBit 61 1=false by decide,show Nat.testBit 61 2=true by decide,show Nat.testBit 61 3=true by decide,show Nat.testBit 61 4=true by decide,show Nat.testBit 61 5=true by decide] at hz
    exact False.elim (nv (by linear_combination he-hz))
  · norm_num [maskSum,Fin.sum_univ_succ,terms,show Nat.testBit 62 0=false by decide,show Nat.testBit 62 1=true by decide,show Nat.testBit 62 2=true by decide,show Nat.testBit 62 3=true by decide,show Nat.testBit 62 4=true by decide,show Nat.testBit 62 5=true by decide] at hz
    exact False.elim (nu (by linear_combination he-hz))

end ThreeRays.Roots


namespace ThreeRays.Roots
open Finset
open scoped BigOperators

theorem ratio_order {N : ℕ} (f : Fin 6→ℂ) (hn : 0<N)
    (root : ∀ i,(f i)^N=1) (zero : (∑ i,f i)=0) (minim : minimal f) (a b : Fin 6) :
    (f a/f b)^30=1 := by
  classical
  letI : NeZero N := ⟨hn.ne'⟩
  let z:=Complex.exp (2*Real.pi*Complex.I/N)
  have pr : IsPrimitiveRoot z N := Complex.isPrimitiveRoot_exp N hn.ne'
  have nz (i : Fin 6) : f i≠0 := by
    intro h
    have h1:=root i
    rw [h,zero_pow hn.ne'] at h1
    exact zero_ne_one h1
  have rr (i : Fin 6) : (f i/f b)^N=1 := by rw [div_pow,root,root,div_one]
  choose e es rep using fun i=>pr.eq_pow_of_pow_eq_one (rr i)
  have base0 : e b=0 := pr.pow_inj (es b) hn (by rw [rep b,div_self (nz b),pow_zero])
  have sum0 : (∑ i,z^(e i))=0 := by
    simp only [rep,←Finset.sum_div,zero,zero_div]
  have small : minimal fun i=>z^(e i) := by
    intro S nS v
    apply minim S nS
    simp only [rep,←Finset.sum_div] at v
    exact (div_eq_zero_iff.mp v).resolve_right (nz b)
  rw [←rep a]
  exact mann_six N z e hn pr sum0 small ⟨b,base0⟩ a

lemma even_order {n : ℕ} {u : ℂ} (h : u^n=1) :
    u^(2*n)=1 ∧ (-u)^(2*n)=1 := by
  have h1 : u^(2*n)=1 := by rw [Nat.mul_comm,pow_mul,h,one_pow]
  refine ⟨h1,?_⟩
  simpa only [pow_mul,neg_sq] using h1

theorem bounded_or_family {n : ℕ} (hn : 0<n) {u v w : ℂ}
    (hu : unit u) (hv : unit v) (hw : unit w)
    (ru : u^n=1) (rv : v^n=1) (rw' : w^n=1) (eq : sumEquation u v w) :
    ((inverseTriple u v w ∨ negativeTriple u v w) ∨ (regular u v w ∨ fixedSixths u v w)) ∨
     (u^30=1 ∧ v^30=1 ∧ w^30=1) := by
  classical
  by_cases de : decomposable u v w
  · exact Or.inl (classify_decomposable hu hv hw eq de)
  right
  have minimal' : minimal (terms u v w) := by
    intro s hs z
    by_contra h
    exact de ⟨s,hs,h,z⟩
  have total : (∑ i,terms u v w i)=0 := by
    simp only [Fin.sum_univ_succ,terms,Matrix.cons_val_zero,Matrix.cons_val_succ,Finset.univ_unique,Finset.sum_singleton,Fin.default_eq_zero]
    change u+(v+(w+(-(u*v)+(-(v*w)+ -(w*u)))))=0
    unfold sumEquation at eq
    linear_combination eq
  have ru1:=even_order ru
  have rv1:=even_order rv
  have rw1:=even_order rw'
  have prod {x y : ℂ} (hx:x^n=1) (hy:y^n=1) : (-(x*y))^(2*n)=1 :=
    (even_order (by rw [mul_pow,hx,hy,one_mul] : (x*y)^n=1)).2
  have roots (i : Fin 6) : terms u v w i^(2*n)=1 := by
    fin_cases i
    · exact ru1.1
    · exact rv1.1
    · exact rw1.1
    · exact prod ru rv
    · exact prod rv rw'
    · exact prod rw' ru
  have get:=ratio_order (N:=2*n) (terms u v w) (show 0<2*n by omega) roots total minimal'
  have nz:=unit_ne hu
  have nv:=unit_ne hv
  have nw:=unit_ne hw
  have x:=get 5 2
  have y:=get 3 0
  have z:=get 4 1
  change (-(w*u)/w)^30=1 at x
  change (-(u*v)/u)^30=1 at y
  change (-(v*w)/v)^30=1 at z
  have clean (r s : ℂ) (ne : r≠0) : (-(r*s)/r)^30=s^30 := by
    rw [show -(r*s)/r = -s by field_simp]
    ring
  rw [clean _ _ nw] at x
  rw [clean _ _ nz] at y
  rw [clean _ _ nv] at z
  exact ⟨x,y,z⟩

end ThreeRays.Roots


namespace ThreeRays
open ThreeRays.Model

lemma powers_of_turn (j n : ℕ) : (turn 1 n)^j = turn j n := by
  induction j with
  | zero => simp [turn_zero]
  | succ j ih => rw [pow_succ,ih,←turn_add]

lemma turn_primitive {n : ℕ} (hn : 0<n) : IsPrimitiveRoot (turn 1 n) n := by
  convert Complex.isPrimitiveRoot_exp n hn.ne' using 1
  unfold turn
  congr 1
  push_cast
  ring

theorem radial_finite {n : ℕ} (hn : 0<n) (i : Fin n) : (radial i)^n=1 := by
  unfold radial
  rw [←powers_of_turn,←pow_mul,←pow_mul]
  have e : i.val*(2*n)=n*(2*i.val) := by ring
  rw [e,pow_mul,(turn_primitive hn).pow_eq_one,one_pow]

theorem radial_order_30_iff {n : ℕ} (hn : 0<n) (i : Fin n) :
    (radial i)^30=1 ↔ n∣60*i.val := by
  unfold radial
  rw [←powers_of_turn,←pow_mul,←pow_mul,(turn_primitive hn).pow_eq_one_iff_dvd]
  congr 1
  ring

end ThreeRays


namespace ThreeRays
open ThreeRays.Model

lemma radial_unit {n : ℕ} (i : Fin n) : Roots.unit (radial i) := by
  unfold Roots.unit
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  simp [radial,norm_pow,turn_norm]

/-- Every concurrent triple belongs to the four explicitly parametrized
families, or to the finite angular grid with denominator sixty. -/
theorem classified_directions {n : ℕ} (hn : 0<n) (i j k : Fin n)
    (concurrent : determinant (0,i) (1,j) (2,k)=0) :
    ((Roots.inverseTriple (radial i) (radial j) (radial k) ∨
       Roots.negativeTriple (radial i) (radial j) (radial k)) ∨
     (Roots.regular (radial i) (radial j) (radial k) ∨
       Roots.fixedSixths (radial i) (radial j) (radial k))) ∨
    (n∣60*i.val ∧ n∣60*j.val ∧ n∣60*k.val) := by
  have eq:=(six_root_criterion i j k).1 concurrent
  have out:=Roots.bounded_or_family hn (radial_unit i) (radial_unit j) (radial_unit k)
    (radial_finite hn i) (radial_finite hn j) (radial_finite hn k) eq
  simpa only [radial_order_30_iff hn] using out

end ThreeRays


namespace ThreeRays
open ThreeRays.Model

noncomputable def zeta (n : ℕ) := turn 1 (12*n)
noncomputable def omega3 (n : ℕ) := (zeta n)^(4*n)
noncomputable def alpha6 (n : ℕ) := (zeta n)^(2*n)

lemma sector_primitive {n : ℕ} (hn : 0<n) : IsPrimitiveRoot (zeta n) (12*n) :=
  turn_primitive (by omega)

lemma primitive3 {n : ℕ} (hn : 0<n) : IsPrimitiveRoot (omega3 n) 3 := by
  have p:=sector_primitive hn
  have eq : 12*n=4*n*3 := by ring
  have d : 4*n∣12*n := ⟨3,eq⟩
  have h:=p.pow_of_dvd (show 4*n≠0 by omega) d
  simpa [omega3,eq,Nat.mul_div_cancel_left _ (show 0<4*n by omega)] using h

lemma primitive6 {n : ℕ} (hn : 0<n) : IsPrimitiveRoot (alpha6 n) 6 := by
  have p:=sector_primitive hn
  have eq : 12*n=2*n*6 := by ring
  have d : 2*n∣12*n := ⟨6,eq⟩
  have h:=p.pow_of_dvd (show 2*n≠0 by omega) d
  simpa [alpha6,eq,Nat.mul_div_cancel_left _ (show 0<2*n by omega)] using h

lemma omega_polynomial {n : ℕ} (hn : 0<n) :
    (omega3 n)^2 + omega3 n + 1=0 := by
  have s:=(primitive3 hn).geom_sum_eq_zero (by decide)
  simpa [Finset.sum_range_succ,add_comm,add_left_comm,add_assoc] using s

lemma half_turn_negative {n : ℕ} (hn : 0<n) : (zeta n)^(6*n)= -1 := by
  let t:=(zeta n)^(6*n)
  have sq:t^2=1 := by
    change ((zeta n)^(6*n))^2=1
    rw [←pow_mul,show 6*n*2=12*n by ring,(sector_primitive hn).pow_eq_one]
  have ne:t≠1:= (sector_primitive hn).pow_ne_one_of_pos_of_lt (by omega) (by omega)
  linear_combination ((mul_eq_zero.mp (show (t-1)*(t+1)=0 by linear_combination sq)).resolve_left (sub_ne_zero.mpr ne))

lemma alpha_polynomial {n : ℕ} (hn : 0<n) : (alpha6 n)^2-alpha6 n+1=0 := by
  let a:=alpha6 n
  have cube:a^3= -1 := by
    change ((zeta n)^(2*n))^3= -1
    rw [←pow_mul,show 2*n*3=6*n by ring,half_turn_negative hn]
  have ne:a≠ -1 := by
    intro h
    have sq:a^2=1 := by rw [h];norm_num
    exact (by decide : ¬6∣2) ((primitive6 hn).dvd_of_pow_eq_one _ sq)
  have f : (a+1)*(a^2-a+1)=0 := by linear_combination cube
  exact (mul_eq_zero.mp f).resolve_left (by simpa [add_eq_zero_iff_eq_neg] using ne)

lemma alpha_fifth {n : ℕ} (hn : 0<n) : (alpha6 n)^5=1-alpha6 n := by
  have h:=alpha_polynomial hn
  linear_combination ((alpha6 n)^3+(alpha6 n)^2-1)*h

lemma radial_sector {n : ℕ} (hn : 0<n) (i : Fin n) : radial i=(zeta n)^(24*i.val) := by
  have n0:(n:ℝ)≠0 := by exact_mod_cast hn.ne'
  rw [zeta,powers_of_turn,radial,pow_two,←turn_add]
  unfold turn
  congr 1
  push_cast
  field_simp
  ring

end ThreeRays


namespace ThreeRays
open Roots

lemma linear_regular {n : ℕ} (hn : 0<n) {u v w : ℂ} (nu : unit u)
    (h : regular u v w) :
    (v=u*omega3 n ∧ w=u*(omega3 n)^2) ∨ (w=u*omega3 n ∧ v=u*(omega3 n)^2) := by
  obtain ⟨total,cubes,_,neq,_,_⟩:=h
  have q:(u-v)*(u^2+u*v+v^2)=0 := by linear_combination cubes
  have quadratic:=(mul_eq_zero.mp q).resolve_left (sub_ne_zero.mpr neq)
  let o:=omega3 n
  have o3 : o^3=1 := (primitive3 hn).pow_eq_one
  have o2 : o^2+o+1=0 := omega_polynomial hn
  have split:(v-u*o)*(v-u*o^2)=0 := by
    linear_combination quadratic - u*v*o2+u^2*o3
  rcases mul_eq_zero.mp split with a|a
  · left;exact ⟨sub_eq_zero.mp a,by linear_combination total-a-u*o2⟩
  · right;exact ⟨by linear_combination total-a-u*o2,sub_eq_zero.mp a⟩

lemma linear_fixed {n : ℕ} (hn : 0<n) {u v : ℂ} (h : inversePair u v) :
    (u=alpha6 n ∧ v=(alpha6 n)^5) ∨ (v=alpha6 n ∧ u=(alpha6 n)^5) := by
  let a:=alpha6 n
  have q : a^2-a+1=0 := alpha_polynomial hn
  have r:=alpha_fifth hn
  obtain ⟨add,mul⟩:=h
  have split:(u-a)*(u-(1-a))=0 := by linear_combination u*add-mul-q
  rw [r]
  rcases mul_eq_zero.mp split with l|l
  · left;exact ⟨sub_eq_zero.mp l,by linear_combination add-l⟩
  · right;exact ⟨by linear_combination add-l,sub_eq_zero.mp l⟩

end ThreeRays


namespace ThreeRays
open Roots

def symmetric3 (p : ℂ→ℂ→ℂ→Prop) (u v w : ℂ) := p u v w ∨ p v w u ∨ p w u v

noncomputable def equilateralParam (n : ℕ) (u v w : ℂ) :=
  (v=u*omega3 n ∧ w=u*(omega3 n)^2) ∨ (w=u*omega3 n ∧ v=u*(omega3 n)^2)
noncomputable def sixthParam (n : ℕ) (u v : ℂ) :=
  (u=alpha6 n ∧ v=(alpha6 n)^5) ∨ (v=alpha6 n ∧ u=(alpha6 n)^5)
noncomputable def parameter (n : ℕ) (u v w : ℂ) :=
  inverseTriple u v w ∨ negativeTriple u v w ∨ equilateralParam n u v w ∨
  symmetric3 (fun a b _=>sixthParam n a b) u v w

lemma parameterized {n : ℕ} (hn : 0<n) {u v w : ℂ} (hu : unit u)
    (families : ((inverseTriple u v w ∨ negativeTriple u v w) ∨ (regular u v w ∨ fixedSixths u v w))) :
    parameter n u v w := by
  rcases families with (a|b)|(c|d)
  · exact Or.inl a
  · exact Or.inr (Or.inl b)
  · exact Or.inr (Or.inr (Or.inl (linear_regular hn hu c)))
  · right;right;right
    rcases d with p|p|p
    · exact Or.inl (linear_fixed hn p)
    · exact Or.inr (Or.inl (linear_fixed hn p))
    · exact Or.inr (Or.inr (linear_fixed hn p))

lemma parameter_equation {n : ℕ} (hn : 0<n) {u v w : ℂ} (h : parameter n u v w) :
    sumEquation u v w := by
  have inverse {a b c : ℂ} (p : a=1 ∧ b*c=1) : sumEquation a b c := by
    rcases p with ⟨rfl,eq⟩
    unfold sumEquation
    linear_combination -eq
  have negative {a b c : ℂ} (p : a+b=0 ∧ c=a*b) : sumEquation a b c := by
    rcases p with ⟨eq,h⟩
    unfold sumEquation
    linear_combination (1-c)*eq+h
  have fixed {a b c : ℂ} (p : sixthParam n a b) : sumEquation a b c := by
    have f:=alpha_fifth hn
    have f2:=alpha_polynomial hn
    rcases p with p|p <;> obtain ⟨rfl,rfl⟩:=p <;> unfold sumEquation <;> rw [f] <;> linear_combination f2
  have regular' {a b c : ℂ} (p : b=a*omega3 n) (q : c=a*(omega3 n)^2) : sumEquation a b c := by
    let o:=omega3 n
    have h3:o^3=1 := (primitive3 hn).pow_eq_one
    have h2:o^2+o+1=0 := omega_polynomial hn
    subst b;subst c
    unfold sumEquation
    change a+a*o+a*o^2=a*(a*o)+(a*o)*(a*o^2)+(a*o^2)*a
    linear_combination (a-a^2)*h2-a^2*h3
  rcases h with (a|b|c)|(a|b|c)|(a|a)|(a|b|c)
  · exact inverse a
  · exact (rotateEq u v w).2 (inverse b)
  · exact (rotateEq u v w).2 ((rotateEq v w u).2 (inverse c))
  · exact negative a
  · exact (rotateEq u v w).2 (negative b)
  · exact (rotateEq u v w).2 ((rotateEq v w u).2 (negative c))
  · exact regular' a.1 a.2
  · have z:=regular' a.1 a.2
    unfold sumEquation at z ⊢
    linear_combination z
  · exact fixed a
  · exact (rotateEq u v w).2 (fixed b)
  · exact (rotateEq u v w).2 ((rotateEq v w u).2 (fixed c))

end ThreeRays


namespace ThreeRays

def eqAngle (n a b : ℕ) := a%(12*n)=b%(12*n)
def liftIndices (n a b c : ℕ) :=
  let E:=eqAngle n
  let ordinary:=fun x y z=>E x 0 ∧ E (y+z) 0
  let opposite:=fun x y z=>E x (y+6*n) ∧ E z (x+y)
  let rotation:=fun x y z=>E y (x+4*n) ∧ E z (x+8*n)
  let sixth:=fun x y=>E x (2*n) ∧ E y (10*n)
  (ordinary a b c ∨ ordinary b c a ∨ ordinary c a b) ∨
  (opposite a b c ∨ opposite b c a ∨ opposite c a b) ∨
  (rotation a b c ∨ rotation a c b) ∨
  ((sixth a b ∨ sixth b a) ∨ (sixth b c ∨ sixth c b) ∨ (sixth c a ∨ sixth a c))

lemma eq_angle_iff {n : ℕ} (hn:0<n) (a b : ℕ) : (zeta n)^a=(zeta n)^b ↔ eqAngle n a b :=
  Roots.powers_equal_iff (by omega) (sector_primitive hn) a b

theorem angular_parameters {n : ℕ} (hn : 0<n) (a b c : ℕ) :
    parameter n ((zeta n)^a) ((zeta n)^b) ((zeta n)^c) ↔ liftIndices n a b c := by
  let z:=zeta n
  have equal := eq_angle_iff hn
  have one (k : ℕ) : z^k=1 ↔ eqAngle n k 0 := by simpa [z] using equal k 0
  have prodOne (i j : ℕ) : z^i*z^j=1 ↔ eqAngle n (i+j) 0 := by rw [←pow_add,one]
  have opposite (i j : ℕ) : z^i+z^j=0 ↔ eqAngle n i (j+6*n) := by
    rw [←equal,pow_add,half_turn_negative hn]
    simp [z,eq_neg_iff_add_eq_zero]
  have prodEq (i j k : ℕ) : z^k=z^i*z^j ↔ eqAngle n k (i+j) := by rw [←pow_add];exact equal k _
  have rot1 (i j : ℕ) : z^j=z^i*omega3 n ↔ eqAngle n j (i+4*n) := by
    unfold omega3;change z^j=z^i*z^(4*n) ↔ _;rw [←pow_add];exact equal _ _
  have rot2 (i j : ℕ) : z^j=z^i*(omega3 n)^2 ↔ eqAngle n j (i+8*n) := by
    unfold omega3
    change z^j=z^i*(z^(4*n))^2 ↔ _
    rw [←pow_mul,show 4*n*2=8*n by ring,←pow_add]
    exact equal _ _
  have a1 (i : ℕ) : z^i=alpha6 n ↔ eqAngle n i (2*n) := equal _ _
  have a5 (i : ℕ) : z^i=(alpha6 n)^5 ↔ eqAngle n i (10*n) := by
    change z^i=(z^(2*n))^5 ↔ _
    rw [←pow_mul,show 2*n*5=10*n by ring]
    exact equal _ _
  change parameter n (z^a) (z^b) (z^c) ↔ _
  simp only [parameter,Roots.inverseTriple,Roots.negativeTriple,equilateralParam,symmetric3,sixthParam,
    one,prodOne,opposite,prodEq,rot1,rot2,a1,a5,liftIndices]

end ThreeRays


namespace ThreeRays.Charts

/-- The angular moduli grow with n, but each unreduced angle here is less
than four turns. The congruence is therefore a bounded linear equation. -/
def shifts (n a b : ℤ) : Prop :=
  ∃ k : ℤ, -3≤k ∧ k≤3 ∧ a-b=k*(12*n)

theorem angle_shifts {n a b : ℕ} (hn : 0<n) (ha : a<4*(12*n)) (hb : b<4*(12*n)) :
    eqAngle n a b ↔ shifts n a b := by
  let m:=12*n
  have hm : 0 < m := by dsimp [m];omega
  have qa : a/m<4 := (Nat.div_lt_iff_lt_mul hm).2 (by simpa [m] using ha)
  have qb : b/m<4 := (Nat.div_lt_iff_lt_mul hm).2 (by simpa [m] using hb)
  have pqa : (0:ℤ)≤((a/m:ℕ):ℤ) := Int.natCast_nonneg _
  have pqb : (0:ℤ)≤((b/m:ℕ):ℤ) := Int.natCast_nonneg _
  have ma:=Nat.mod_add_div a m
  have mb:=Nat.mod_add_div b m
  have za : ((a%m:ℕ):ℤ)+(m:ℤ)*(a/m:ℕ)=a := by exact_mod_cast ma
  have zb : ((b%m:ℕ):ℤ)+(m:ℤ)*(b/m:ℕ)=b := by exact_mod_cast mb
  change a%m=b%m ↔ _
  constructor
  · intro h
    refine ⟨((a/m:ℕ):ℤ)-((b/m:ℕ):ℤ),by omega,by omega,?_⟩
    change (a:ℤ)-b=_*(12*(n:ℤ))
    have h' : ((a%m:ℕ):ℤ)=(b%m:ℕ) := by exact_mod_cast h
    have zm : (m:ℤ)=12*(n:ℤ) := by simp [m]
    rw [←zm]
    linear_combination -za+zb+h'
  · rintro ⟨k,_,_,e⟩
    have castm : (12*(n:ℤ))=(m:ℤ) := by simp [m]
    rw [castm] at e
    have d : (m:ℤ)∣(a:ℤ)-b := ⟨k,by linear_combination e⟩
    have h : (a:ℤ) ≡ (b:ℤ) [ZMOD (m:ℤ)] := (Int.modEq_iff_dvd).2 (by obtain ⟨l,h⟩:=d; exact ⟨-l,by linear_combination -h⟩)
    exact_mod_cast h.eq

/-- The four root families as linear equations in the actual ray indices. -/
def rawCharts (n i j k : ℤ) : Prop :=
  let A:=fun x y z=>shifts n (24*x) 0 ∧ shifts n (24*(y+z)) 0
  let B:=fun x y z=>shifts n (24*x) (24*y+6*n) ∧ shifts n (24*z) (24*(x+y))
  let C:=fun x y z=>shifts n (24*y) (24*x+4*n) ∧ shifts n (24*z) (24*x+8*n)
  let D:=fun x y=>shifts n (24*x) (2*n) ∧ shifts n (24*y) (10*n)
  (A i j k ∨ A j k i ∨ A k i j) ∨ (B i j k ∨ B j k i ∨ B k i j) ∨
    (C i j k ∨ C i k j) ∨ ((D i j ∨ D j i) ∨ (D j k ∨ D k j) ∨ (D k i ∨ D i k))

theorem linear_chart_iff {n : ℕ} (hn : 0<n) (i j k : Fin n) :
    liftIndices n (24*i.val) (24*j.val) (24*k.val) ↔ rawCharts n i.val j.val k.val := by
  have hi:=i.isLt
  have hj:=j.isLt
  have hk:=k.isLt
  simp (disch := omega) only [liftIndices,rawCharts,angle_shifts hn,Nat.cast_add,Nat.cast_mul,
    Nat.cast_ofNat,Nat.cast_zero,mul_add]

end ThreeRays.Charts

namespace ThreeRays.Charts
def onChart (n i j k : ℤ) (id : ℕ) : Prop :=
  match id with
  | 0 => 12*j=(-12)*i+(0)*n ∧ 12*k=(0)*i+(0)*n
  | 1 => 12*j=(-12)*i+(0)*n ∧ 12*k=(0)*i+(6)*n
  | 2 => 12*j=(-12)*i+(6)*n ∧ 12*k=(0)*i+(0)*n
  | 3 => 12*j=(-12)*i+(6)*n ∧ 12*k=(0)*i+(6)*n
  | 4 => 12*j=(-12)*i+(12)*n ∧ 12*k=(0)*i+(0)*n
  | 5 => 12*j=(-12)*i+(12)*n ∧ 12*k=(0)*i+(6)*n
  | 6 => 12*j=(-12)*i+(18)*n ∧ 12*k=(0)*i+(0)*n
  | 7 => 12*j=(-12)*i+(18)*n ∧ 12*k=(0)*i+(6)*n
  | 8 => 12*j=(0)*i+(0)*n ∧ 12*k=(-12)*i+(0)*n
  | 9 => 12*j=(0)*i+(0)*n ∧ 12*k=(-12)*i+(6)*n
  | 10 => 12*j=(0)*i+(0)*n ∧ 12*k=(-12)*i+(12)*n
  | 11 => 12*j=(0)*i+(0)*n ∧ 12*k=(-12)*i+(18)*n
  | 12 => 12*j=(0)*i+(6)*n ∧ 12*k=(-12)*i+(0)*n
  | 13 => 12*j=(0)*i+(6)*n ∧ 12*k=(-12)*i+(6)*n
  | 14 => 12*j=(0)*i+(6)*n ∧ 12*k=(-12)*i+(12)*n
  | 15 => 12*j=(0)*i+(6)*n ∧ 12*k=(-12)*i+(18)*n
  | 16 => 12*j=(0)*i+(1)*n ∧ 12*k=(0)*i+(5)*n
  | 17 => 12*j=(0)*i+(1)*n ∧ 12*k=(0)*i+(11)*n
  | 18 => 12*j=(0)*i+(5)*n ∧ 12*k=(0)*i+(1)*n
  | 19 => 12*j=(0)*i+(5)*n ∧ 12*k=(0)*i+(7)*n
  | 20 => 12*j=(0)*i+(7)*n ∧ 12*k=(0)*i+(5)*n
  | 21 => 12*j=(0)*i+(7)*n ∧ 12*k=(0)*i+(11)*n
  | 22 => 12*j=(0)*i+(11)*n ∧ 12*k=(0)*i+(1)*n
  | 23 => 12*j=(0)*i+(11)*n ∧ 12*k=(0)*i+(7)*n
  | 24 => 12*j=(12)*i+(-10)*n ∧ 12*k=(12)*i+(-8)*n
  | 25 => 12*j=(12)*i+(-10)*n ∧ 12*k=(12)*i+(-2)*n
  | 26 => 12*j=(12)*i+(-8)*n ∧ 12*k=(12)*i+(-10)*n
  | 27 => 12*j=(12)*i+(-8)*n ∧ 12*k=(12)*i+(-4)*n
  | 28 => 12*j=(12)*i+(-8)*n ∧ 12*k=(12)*i+(2)*n
  | 29 => 12*j=(12)*i+(-4)*n ∧ 12*k=(12)*i+(-8)*n
  | 30 => 12*j=(12)*i+(-4)*n ∧ 12*k=(12)*i+(-2)*n
  | 31 => 12*j=(12)*i+(-4)*n ∧ 12*k=(12)*i+(4)*n
  | 32 => 12*j=(12)*i+(-2)*n ∧ 12*k=(12)*i+(-10)*n
  | 33 => 12*j=(12)*i+(-2)*n ∧ 12*k=(12)*i+(-4)*n
  | 34 => 12*j=(12)*i+(-2)*n ∧ 12*k=(12)*i+(2)*n
  | 35 => 12*j=(12)*i+(-2)*n ∧ 12*k=(12)*i+(8)*n
  | 36 => 12*j=(12)*i+(2)*n ∧ 12*k=(12)*i+(-8)*n
  | 37 => 12*j=(12)*i+(2)*n ∧ 12*k=(12)*i+(-2)*n
  | 38 => 12*j=(12)*i+(2)*n ∧ 12*k=(12)*i+(4)*n
  | 39 => 12*j=(12)*i+(2)*n ∧ 12*k=(12)*i+(10)*n
  | 40 => 12*j=(12)*i+(4)*n ∧ 12*k=(12)*i+(-4)*n
  | 41 => 12*j=(12)*i+(4)*n ∧ 12*k=(12)*i+(2)*n
  | 42 => 12*j=(12)*i+(4)*n ∧ 12*k=(12)*i+(8)*n
  | 43 => 12*j=(12)*i+(8)*n ∧ 12*k=(12)*i+(-2)*n
  | 44 => 12*j=(12)*i+(8)*n ∧ 12*k=(12)*i+(4)*n
  | 45 => 12*j=(12)*i+(8)*n ∧ 12*k=(12)*i+(10)*n
  | 46 => 12*j=(12)*i+(10)*n ∧ 12*k=(12)*i+(2)*n
  | 47 => 12*j=(12)*i+(10)*n ∧ 12*k=(12)*i+(8)*n
  | 48 => 12*j=(12)*i+(-9)*n ∧ 12*k=(24)*i+(-21)*n
  | 49 => 12*j=(12)*i+(-9)*n ∧ 12*k=(24)*i+(-15)*n
  | 50 => 12*j=(12)*i+(-9)*n ∧ 12*k=(24)*i+(-9)*n
  | 51 => 12*j=(12)*i+(-3)*n ∧ 12*k=(24)*i+(-21)*n
  | 52 => 12*j=(12)*i+(-3)*n ∧ 12*k=(24)*i+(-15)*n
  | 53 => 12*j=(12)*i+(-3)*n ∧ 12*k=(24)*i+(-9)*n
  | 54 => 12*j=(12)*i+(-3)*n ∧ 12*k=(24)*i+(-3)*n
  | 55 => 12*j=(12)*i+(-3)*n ∧ 12*k=(24)*i+(3)*n
  | 56 => 12*j=(12)*i+(3)*n ∧ 12*k=(24)*i+(-15)*n
  | 57 => 12*j=(12)*i+(3)*n ∧ 12*k=(24)*i+(-9)*n
  | 58 => 12*j=(12)*i+(3)*n ∧ 12*k=(24)*i+(-3)*n
  | 59 => 12*j=(12)*i+(3)*n ∧ 12*k=(24)*i+(3)*n
  | 60 => 12*j=(12)*i+(3)*n ∧ 12*k=(24)*i+(9)*n
  | 61 => 12*j=(12)*i+(9)*n ∧ 12*k=(24)*i+(-3)*n
  | 62 => 12*j=(12)*i+(9)*n ∧ 12*k=(24)*i+(3)*n
  | 63 => 12*j=(12)*i+(9)*n ∧ 12*k=(24)*i+(9)*n
  | 64 => 12*j=(24)*i+(-21)*n ∧ 12*k=(12)*i+(-9)*n
  | 65 => 12*j=(24)*i+(-21)*n ∧ 12*k=(12)*i+(-3)*n
  | 66 => 12*j=(24)*i+(-15)*n ∧ 12*k=(12)*i+(-9)*n
  | 67 => 12*j=(24)*i+(-15)*n ∧ 12*k=(12)*i+(-3)*n
  | 68 => 12*j=(24)*i+(-15)*n ∧ 12*k=(12)*i+(3)*n
  | 69 => 12*j=(24)*i+(-9)*n ∧ 12*k=(12)*i+(-9)*n
  | 70 => 12*j=(24)*i+(-9)*n ∧ 12*k=(12)*i+(-3)*n
  | 71 => 12*j=(24)*i+(-9)*n ∧ 12*k=(12)*i+(3)*n
  | 72 => 12*j=(24)*i+(-3)*n ∧ 12*k=(12)*i+(-3)*n
  | 73 => 12*j=(24)*i+(-3)*n ∧ 12*k=(12)*i+(3)*n
  | 74 => 12*j=(24)*i+(-3)*n ∧ 12*k=(12)*i+(9)*n
  | 75 => 12*j=(24)*i+(3)*n ∧ 12*k=(12)*i+(-3)*n
  | 76 => 12*j=(24)*i+(3)*n ∧ 12*k=(12)*i+(3)*n
  | 77 => 12*j=(24)*i+(3)*n ∧ 12*k=(12)*i+(9)*n
  | 78 => 12*j=(24)*i+(9)*n ∧ 12*k=(12)*i+(3)*n
  | 79 => 12*j=(24)*i+(9)*n ∧ 12*k=(12)*i+(9)*n
  | 80 => 12*i=(0)*j+(0)*n ∧ 12*k=(-12)*j+(0)*n
  | 81 => 12*i=(0)*j+(0)*n ∧ 12*k=(-12)*j+(6)*n
  | 82 => 12*i=(0)*j+(0)*n ∧ 12*k=(-12)*j+(12)*n
  | 83 => 12*i=(0)*j+(0)*n ∧ 12*k=(-12)*j+(18)*n
  | 84 => 12*i=(0)*j+(6)*n ∧ 12*k=(-12)*j+(0)*n
  | 85 => 12*i=(0)*j+(6)*n ∧ 12*k=(-12)*j+(6)*n
  | 86 => 12*i=(0)*j+(6)*n ∧ 12*k=(-12)*j+(12)*n
  | 87 => 12*i=(0)*j+(6)*n ∧ 12*k=(-12)*j+(18)*n
  | 88 => 12*i=(0)*j+(1)*n ∧ 12*k=(0)*j+(5)*n
  | 89 => 12*i=(0)*j+(1)*n ∧ 12*k=(0)*j+(11)*n
  | 90 => 12*i=(0)*j+(5)*n ∧ 12*k=(0)*j+(1)*n
  | 91 => 12*i=(0)*j+(5)*n ∧ 12*k=(0)*j+(7)*n
  | 92 => 12*i=(0)*j+(7)*n ∧ 12*k=(0)*j+(5)*n
  | 93 => 12*i=(0)*j+(7)*n ∧ 12*k=(0)*j+(11)*n
  | 94 => 12*i=(0)*j+(11)*n ∧ 12*k=(0)*j+(1)*n
  | 95 => 12*i=(0)*j+(11)*n ∧ 12*k=(0)*j+(7)*n
  | 96 => 12*i=(24)*j+(-21)*n ∧ 12*k=(12)*j+(-9)*n
  | 97 => 12*i=(24)*j+(-21)*n ∧ 12*k=(12)*j+(-3)*n
  | 98 => 12*i=(24)*j+(-15)*n ∧ 12*k=(12)*j+(-9)*n
  | 99 => 12*i=(24)*j+(-15)*n ∧ 12*k=(12)*j+(-3)*n
  | 100 => 12*i=(24)*j+(-15)*n ∧ 12*k=(12)*j+(3)*n
  | 101 => 12*i=(24)*j+(-9)*n ∧ 12*k=(12)*j+(-9)*n
  | 102 => 12*i=(24)*j+(-9)*n ∧ 12*k=(12)*j+(-3)*n
  | 103 => 12*i=(24)*j+(-9)*n ∧ 12*k=(12)*j+(3)*n
  | 104 => 12*i=(24)*j+(-3)*n ∧ 12*k=(12)*j+(-3)*n
  | 105 => 12*i=(24)*j+(-3)*n ∧ 12*k=(12)*j+(3)*n
  | 106 => 12*i=(24)*j+(-3)*n ∧ 12*k=(12)*j+(9)*n
  | 107 => 12*i=(24)*j+(3)*n ∧ 12*k=(12)*j+(-3)*n
  | 108 => 12*i=(24)*j+(3)*n ∧ 12*k=(12)*j+(3)*n
  | 109 => 12*i=(24)*j+(3)*n ∧ 12*k=(12)*j+(9)*n
  | 110 => 12*i=(24)*j+(9)*n ∧ 12*k=(12)*j+(3)*n
  | 111 => 12*i=(24)*j+(9)*n ∧ 12*k=(12)*j+(9)*n
  | 112 => 12*i=(0)*k+(1)*n ∧ 12*j=(0)*k+(5)*n
  | 113 => 12*i=(0)*k+(1)*n ∧ 12*j=(0)*k+(11)*n
  | 114 => 12*i=(0)*k+(5)*n ∧ 12*j=(0)*k+(1)*n
  | 115 => 12*i=(0)*k+(5)*n ∧ 12*j=(0)*k+(7)*n
  | 116 => 12*i=(0)*k+(7)*n ∧ 12*j=(0)*k+(5)*n
  | 117 => 12*i=(0)*k+(7)*n ∧ 12*j=(0)*k+(11)*n
  | 118 => 12*i=(0)*k+(11)*n ∧ 12*j=(0)*k+(1)*n
  | 119 => 12*i=(0)*k+(11)*n ∧ 12*j=(0)*k+(7)*n
  | _ => False
def covered (n i j k : ℤ) : Prop := ∃ l : Fin 120, onChart n i j k l.val
end ThreeRays.Charts

namespace ThreeRays.Charts
theorem select0 (n i j k : ℤ) (hn : 0 < n) (a0 : 0 ≤ i) (a1 : i < n) (b0 : 0 ≤ j) (b1 : j < n) (c0 : 0 ≤ k) (c1 : k < n) (h : shifts n (24*i) 0 ∧ shifts n (24*(j+k)) 0) : covered n i j k := by
  obtain ⟨⟨r,ra,rb,er⟩,⟨t,ta,tb,et⟩⟩:=h
  interval_cases r <;> interval_cases t
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · refine ⟨⟨80,by decide⟩,?_⟩
    change 12*i=(0)*j+(0)*n ∧ 12*k=(-12)*j+(0)*n
    constructor <;> omega
  · refine ⟨⟨81,by decide⟩,?_⟩
    change 12*i=(0)*j+(0)*n ∧ 12*k=(-12)*j+(6)*n
    constructor <;> omega
  · refine ⟨⟨82,by decide⟩,?_⟩
    change 12*i=(0)*j+(0)*n ∧ 12*k=(-12)*j+(12)*n
    constructor <;> omega
  · refine ⟨⟨83,by decide⟩,?_⟩
    change 12*i=(0)*j+(0)*n ∧ 12*k=(-12)*j+(18)*n
    constructor <;> omega
  · omega
  · omega
  · omega
  · refine ⟨⟨84,by decide⟩,?_⟩
    change 12*i=(0)*j+(6)*n ∧ 12*k=(-12)*j+(0)*n
    constructor <;> omega
  · refine ⟨⟨85,by decide⟩,?_⟩
    change 12*i=(0)*j+(6)*n ∧ 12*k=(-12)*j+(6)*n
    constructor <;> omega
  · refine ⟨⟨86,by decide⟩,?_⟩
    change 12*i=(0)*j+(6)*n ∧ 12*k=(-12)*j+(12)*n
    constructor <;> omega
  · refine ⟨⟨87,by decide⟩,?_⟩
    change 12*i=(0)*j+(6)*n ∧ 12*k=(-12)*j+(18)*n
    constructor <;> omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
end ThreeRays.Charts

namespace ThreeRays.Charts
theorem select1 (n i j k : ℤ) (hn : 0 < n) (a0 : 0 ≤ i) (a1 : i < n) (b0 : 0 ≤ j) (b1 : j < n) (c0 : 0 ≤ k) (c1 : k < n) (h : shifts n (24*j) 0 ∧ shifts n (24*(k+i)) 0) : covered n i j k := by
  obtain ⟨⟨r,ra,rb,er⟩,⟨t,ta,tb,et⟩⟩:=h
  interval_cases r <;> interval_cases t
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · refine ⟨⟨8,by decide⟩,?_⟩
    change 12*j=(0)*i+(0)*n ∧ 12*k=(-12)*i+(0)*n
    constructor <;> omega
  · refine ⟨⟨9,by decide⟩,?_⟩
    change 12*j=(0)*i+(0)*n ∧ 12*k=(-12)*i+(6)*n
    constructor <;> omega
  · refine ⟨⟨10,by decide⟩,?_⟩
    change 12*j=(0)*i+(0)*n ∧ 12*k=(-12)*i+(12)*n
    constructor <;> omega
  · refine ⟨⟨11,by decide⟩,?_⟩
    change 12*j=(0)*i+(0)*n ∧ 12*k=(-12)*i+(18)*n
    constructor <;> omega
  · omega
  · omega
  · omega
  · refine ⟨⟨12,by decide⟩,?_⟩
    change 12*j=(0)*i+(6)*n ∧ 12*k=(-12)*i+(0)*n
    constructor <;> omega
  · refine ⟨⟨13,by decide⟩,?_⟩
    change 12*j=(0)*i+(6)*n ∧ 12*k=(-12)*i+(6)*n
    constructor <;> omega
  · refine ⟨⟨14,by decide⟩,?_⟩
    change 12*j=(0)*i+(6)*n ∧ 12*k=(-12)*i+(12)*n
    constructor <;> omega
  · refine ⟨⟨15,by decide⟩,?_⟩
    change 12*j=(0)*i+(6)*n ∧ 12*k=(-12)*i+(18)*n
    constructor <;> omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
end ThreeRays.Charts

namespace ThreeRays.Charts
theorem select2 (n i j k : ℤ) (hn : 0 < n) (a0 : 0 ≤ i) (a1 : i < n) (b0 : 0 ≤ j) (b1 : j < n) (c0 : 0 ≤ k) (c1 : k < n) (h : shifts n (24*k) 0 ∧ shifts n (24*(i+j)) 0) : covered n i j k := by
  obtain ⟨⟨r,ra,rb,er⟩,⟨t,ta,tb,et⟩⟩:=h
  interval_cases r <;> interval_cases t
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · refine ⟨⟨0,by decide⟩,?_⟩
    change 12*j=(-12)*i+(0)*n ∧ 12*k=(0)*i+(0)*n
    constructor <;> omega
  · refine ⟨⟨2,by decide⟩,?_⟩
    change 12*j=(-12)*i+(6)*n ∧ 12*k=(0)*i+(0)*n
    constructor <;> omega
  · refine ⟨⟨4,by decide⟩,?_⟩
    change 12*j=(-12)*i+(12)*n ∧ 12*k=(0)*i+(0)*n
    constructor <;> omega
  · refine ⟨⟨6,by decide⟩,?_⟩
    change 12*j=(-12)*i+(18)*n ∧ 12*k=(0)*i+(0)*n
    constructor <;> omega
  · omega
  · omega
  · omega
  · refine ⟨⟨1,by decide⟩,?_⟩
    change 12*j=(-12)*i+(0)*n ∧ 12*k=(0)*i+(6)*n
    constructor <;> omega
  · refine ⟨⟨3,by decide⟩,?_⟩
    change 12*j=(-12)*i+(6)*n ∧ 12*k=(0)*i+(6)*n
    constructor <;> omega
  · refine ⟨⟨5,by decide⟩,?_⟩
    change 12*j=(-12)*i+(12)*n ∧ 12*k=(0)*i+(6)*n
    constructor <;> omega
  · refine ⟨⟨7,by decide⟩,?_⟩
    change 12*j=(-12)*i+(18)*n ∧ 12*k=(0)*i+(6)*n
    constructor <;> omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
end ThreeRays.Charts

namespace ThreeRays.Charts
theorem select3 (n i j k : ℤ) (hn : 0 < n) (a0 : 0 ≤ i) (a1 : i < n) (b0 : 0 ≤ j) (b1 : j < n) (c0 : 0 ≤ k) (c1 : k < n) (h : shifts n (24*i) (24*j+6*n) ∧ shifts n (24*k) (24*(i+j))) : covered n i j k := by
  obtain ⟨⟨r,ra,rb,er⟩,⟨t,ta,tb,et⟩⟩:=h
  interval_cases r <;> interval_cases t
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · refine ⟨⟨61,by decide⟩,?_⟩
    change 12*j=(12)*i+(9)*n ∧ 12*k=(24)*i+(-3)*n
    constructor <;> omega
  · refine ⟨⟨62,by decide⟩,?_⟩
    change 12*j=(12)*i+(9)*n ∧ 12*k=(24)*i+(3)*n
    constructor <;> omega
  · refine ⟨⟨63,by decide⟩,?_⟩
    change 12*j=(12)*i+(9)*n ∧ 12*k=(24)*i+(9)*n
    constructor <;> omega
  · omega
  · omega
  · omega
  · refine ⟨⟨56,by decide⟩,?_⟩
    change 12*j=(12)*i+(3)*n ∧ 12*k=(24)*i+(-15)*n
    constructor <;> omega
  · refine ⟨⟨57,by decide⟩,?_⟩
    change 12*j=(12)*i+(3)*n ∧ 12*k=(24)*i+(-9)*n
    constructor <;> omega
  · refine ⟨⟨58,by decide⟩,?_⟩
    change 12*j=(12)*i+(3)*n ∧ 12*k=(24)*i+(-3)*n
    constructor <;> omega
  · refine ⟨⟨59,by decide⟩,?_⟩
    change 12*j=(12)*i+(3)*n ∧ 12*k=(24)*i+(3)*n
    constructor <;> omega
  · refine ⟨⟨60,by decide⟩,?_⟩
    change 12*j=(12)*i+(3)*n ∧ 12*k=(24)*i+(9)*n
    constructor <;> omega
  · omega
  · omega
  · refine ⟨⟨51,by decide⟩,?_⟩
    change 12*j=(12)*i+(-3)*n ∧ 12*k=(24)*i+(-21)*n
    constructor <;> omega
  · refine ⟨⟨52,by decide⟩,?_⟩
    change 12*j=(12)*i+(-3)*n ∧ 12*k=(24)*i+(-15)*n
    constructor <;> omega
  · refine ⟨⟨53,by decide⟩,?_⟩
    change 12*j=(12)*i+(-3)*n ∧ 12*k=(24)*i+(-9)*n
    constructor <;> omega
  · refine ⟨⟨54,by decide⟩,?_⟩
    change 12*j=(12)*i+(-3)*n ∧ 12*k=(24)*i+(-3)*n
    constructor <;> omega
  · refine ⟨⟨55,by decide⟩,?_⟩
    change 12*j=(12)*i+(-3)*n ∧ 12*k=(24)*i+(3)*n
    constructor <;> omega
  · omega
  · omega
  · omega
  · refine ⟨⟨48,by decide⟩,?_⟩
    change 12*j=(12)*i+(-9)*n ∧ 12*k=(24)*i+(-21)*n
    constructor <;> omega
  · refine ⟨⟨49,by decide⟩,?_⟩
    change 12*j=(12)*i+(-9)*n ∧ 12*k=(24)*i+(-15)*n
    constructor <;> omega
  · refine ⟨⟨50,by decide⟩,?_⟩
    change 12*j=(12)*i+(-9)*n ∧ 12*k=(24)*i+(-9)*n
    constructor <;> omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
end ThreeRays.Charts

namespace ThreeRays.Charts
theorem select4 (n i j k : ℤ) (hn : 0 < n) (a0 : 0 ≤ i) (a1 : i < n) (b0 : 0 ≤ j) (b1 : j < n) (c0 : 0 ≤ k) (c1 : k < n) (h : shifts n (24*j) (24*k+6*n) ∧ shifts n (24*i) (24*(j+k))) : covered n i j k := by
  obtain ⟨⟨r,ra,rb,er⟩,⟨t,ta,tb,et⟩⟩:=h
  interval_cases r <;> interval_cases t
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · refine ⟨⟨106,by decide⟩,?_⟩
    change 12*i=(24)*j+(-3)*n ∧ 12*k=(12)*j+(9)*n
    constructor <;> omega
  · refine ⟨⟨109,by decide⟩,?_⟩
    change 12*i=(24)*j+(3)*n ∧ 12*k=(12)*j+(9)*n
    constructor <;> omega
  · refine ⟨⟨111,by decide⟩,?_⟩
    change 12*i=(24)*j+(9)*n ∧ 12*k=(12)*j+(9)*n
    constructor <;> omega
  · omega
  · omega
  · omega
  · refine ⟨⟨100,by decide⟩,?_⟩
    change 12*i=(24)*j+(-15)*n ∧ 12*k=(12)*j+(3)*n
    constructor <;> omega
  · refine ⟨⟨103,by decide⟩,?_⟩
    change 12*i=(24)*j+(-9)*n ∧ 12*k=(12)*j+(3)*n
    constructor <;> omega
  · refine ⟨⟨105,by decide⟩,?_⟩
    change 12*i=(24)*j+(-3)*n ∧ 12*k=(12)*j+(3)*n
    constructor <;> omega
  · refine ⟨⟨108,by decide⟩,?_⟩
    change 12*i=(24)*j+(3)*n ∧ 12*k=(12)*j+(3)*n
    constructor <;> omega
  · refine ⟨⟨110,by decide⟩,?_⟩
    change 12*i=(24)*j+(9)*n ∧ 12*k=(12)*j+(3)*n
    constructor <;> omega
  · omega
  · omega
  · refine ⟨⟨97,by decide⟩,?_⟩
    change 12*i=(24)*j+(-21)*n ∧ 12*k=(12)*j+(-3)*n
    constructor <;> omega
  · refine ⟨⟨99,by decide⟩,?_⟩
    change 12*i=(24)*j+(-15)*n ∧ 12*k=(12)*j+(-3)*n
    constructor <;> omega
  · refine ⟨⟨102,by decide⟩,?_⟩
    change 12*i=(24)*j+(-9)*n ∧ 12*k=(12)*j+(-3)*n
    constructor <;> omega
  · refine ⟨⟨104,by decide⟩,?_⟩
    change 12*i=(24)*j+(-3)*n ∧ 12*k=(12)*j+(-3)*n
    constructor <;> omega
  · refine ⟨⟨107,by decide⟩,?_⟩
    change 12*i=(24)*j+(3)*n ∧ 12*k=(12)*j+(-3)*n
    constructor <;> omega
  · omega
  · omega
  · omega
  · refine ⟨⟨96,by decide⟩,?_⟩
    change 12*i=(24)*j+(-21)*n ∧ 12*k=(12)*j+(-9)*n
    constructor <;> omega
  · refine ⟨⟨98,by decide⟩,?_⟩
    change 12*i=(24)*j+(-15)*n ∧ 12*k=(12)*j+(-9)*n
    constructor <;> omega
  · refine ⟨⟨101,by decide⟩,?_⟩
    change 12*i=(24)*j+(-9)*n ∧ 12*k=(12)*j+(-9)*n
    constructor <;> omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
end ThreeRays.Charts

namespace ThreeRays.Charts
theorem select5 (n i j k : ℤ) (hn : 0 < n) (a0 : 0 ≤ i) (a1 : i < n) (b0 : 0 ≤ j) (b1 : j < n) (c0 : 0 ≤ k) (c1 : k < n) (h : shifts n (24*k) (24*i+6*n) ∧ shifts n (24*j) (24*(k+i))) : covered n i j k := by
  obtain ⟨⟨r,ra,rb,er⟩,⟨t,ta,tb,et⟩⟩:=h
  interval_cases r <;> interval_cases t
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · refine ⟨⟨64,by decide⟩,?_⟩
    change 12*j=(24)*i+(-21)*n ∧ 12*k=(12)*i+(-9)*n
    constructor <;> omega
  · refine ⟨⟨66,by decide⟩,?_⟩
    change 12*j=(24)*i+(-15)*n ∧ 12*k=(12)*i+(-9)*n
    constructor <;> omega
  · refine ⟨⟨69,by decide⟩,?_⟩
    change 12*j=(24)*i+(-9)*n ∧ 12*k=(12)*i+(-9)*n
    constructor <;> omega
  · omega
  · omega
  · omega
  · refine ⟨⟨65,by decide⟩,?_⟩
    change 12*j=(24)*i+(-21)*n ∧ 12*k=(12)*i+(-3)*n
    constructor <;> omega
  · refine ⟨⟨67,by decide⟩,?_⟩
    change 12*j=(24)*i+(-15)*n ∧ 12*k=(12)*i+(-3)*n
    constructor <;> omega
  · refine ⟨⟨70,by decide⟩,?_⟩
    change 12*j=(24)*i+(-9)*n ∧ 12*k=(12)*i+(-3)*n
    constructor <;> omega
  · refine ⟨⟨72,by decide⟩,?_⟩
    change 12*j=(24)*i+(-3)*n ∧ 12*k=(12)*i+(-3)*n
    constructor <;> omega
  · refine ⟨⟨75,by decide⟩,?_⟩
    change 12*j=(24)*i+(3)*n ∧ 12*k=(12)*i+(-3)*n
    constructor <;> omega
  · omega
  · omega
  · refine ⟨⟨68,by decide⟩,?_⟩
    change 12*j=(24)*i+(-15)*n ∧ 12*k=(12)*i+(3)*n
    constructor <;> omega
  · refine ⟨⟨71,by decide⟩,?_⟩
    change 12*j=(24)*i+(-9)*n ∧ 12*k=(12)*i+(3)*n
    constructor <;> omega
  · refine ⟨⟨73,by decide⟩,?_⟩
    change 12*j=(24)*i+(-3)*n ∧ 12*k=(12)*i+(3)*n
    constructor <;> omega
  · refine ⟨⟨76,by decide⟩,?_⟩
    change 12*j=(24)*i+(3)*n ∧ 12*k=(12)*i+(3)*n
    constructor <;> omega
  · refine ⟨⟨78,by decide⟩,?_⟩
    change 12*j=(24)*i+(9)*n ∧ 12*k=(12)*i+(3)*n
    constructor <;> omega
  · omega
  · omega
  · omega
  · refine ⟨⟨74,by decide⟩,?_⟩
    change 12*j=(24)*i+(-3)*n ∧ 12*k=(12)*i+(9)*n
    constructor <;> omega
  · refine ⟨⟨77,by decide⟩,?_⟩
    change 12*j=(24)*i+(3)*n ∧ 12*k=(12)*i+(9)*n
    constructor <;> omega
  · refine ⟨⟨79,by decide⟩,?_⟩
    change 12*j=(24)*i+(9)*n ∧ 12*k=(12)*i+(9)*n
    constructor <;> omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
end ThreeRays.Charts

namespace ThreeRays.Charts
theorem select6 (n i j k : ℤ) (hn : 0 < n) (a0 : 0 ≤ i) (a1 : i < n) (b0 : 0 ≤ j) (b1 : j < n) (c0 : 0 ≤ k) (c1 : k < n) (h : shifts n (24*j) (24*i+4*n) ∧ shifts n (24*k) (24*i+8*n)) : covered n i j k := by
  obtain ⟨⟨r,ra,rb,er⟩,⟨t,ta,tb,et⟩⟩:=h
  interval_cases r <;> interval_cases t
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · refine ⟨⟨24,by decide⟩,?_⟩
    change 12*j=(12)*i+(-10)*n ∧ 12*k=(12)*i+(-8)*n
    constructor <;> omega
  · refine ⟨⟨25,by decide⟩,?_⟩
    change 12*j=(12)*i+(-10)*n ∧ 12*k=(12)*i+(-2)*n
    constructor <;> omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · refine ⟨⟨29,by decide⟩,?_⟩
    change 12*j=(12)*i+(-4)*n ∧ 12*k=(12)*i+(-8)*n
    constructor <;> omega
  · refine ⟨⟨30,by decide⟩,?_⟩
    change 12*j=(12)*i+(-4)*n ∧ 12*k=(12)*i+(-2)*n
    constructor <;> omega
  · refine ⟨⟨31,by decide⟩,?_⟩
    change 12*j=(12)*i+(-4)*n ∧ 12*k=(12)*i+(4)*n
    constructor <;> omega
  · omega
  · omega
  · omega
  · omega
  · refine ⟨⟨36,by decide⟩,?_⟩
    change 12*j=(12)*i+(2)*n ∧ 12*k=(12)*i+(-8)*n
    constructor <;> omega
  · refine ⟨⟨37,by decide⟩,?_⟩
    change 12*j=(12)*i+(2)*n ∧ 12*k=(12)*i+(-2)*n
    constructor <;> omega
  · refine ⟨⟨38,by decide⟩,?_⟩
    change 12*j=(12)*i+(2)*n ∧ 12*k=(12)*i+(4)*n
    constructor <;> omega
  · refine ⟨⟨39,by decide⟩,?_⟩
    change 12*j=(12)*i+(2)*n ∧ 12*k=(12)*i+(10)*n
    constructor <;> omega
  · omega
  · omega
  · omega
  · omega
  · refine ⟨⟨43,by decide⟩,?_⟩
    change 12*j=(12)*i+(8)*n ∧ 12*k=(12)*i+(-2)*n
    constructor <;> omega
  · refine ⟨⟨44,by decide⟩,?_⟩
    change 12*j=(12)*i+(8)*n ∧ 12*k=(12)*i+(4)*n
    constructor <;> omega
  · refine ⟨⟨45,by decide⟩,?_⟩
    change 12*j=(12)*i+(8)*n ∧ 12*k=(12)*i+(10)*n
    constructor <;> omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
end ThreeRays.Charts

namespace ThreeRays.Charts
theorem select7 (n i j k : ℤ) (hn : 0 < n) (a0 : 0 ≤ i) (a1 : i < n) (b0 : 0 ≤ j) (b1 : j < n) (c0 : 0 ≤ k) (c1 : k < n) (h : shifts n (24*k) (24*i+4*n) ∧ shifts n (24*j) (24*i+8*n)) : covered n i j k := by
  obtain ⟨⟨r,ra,rb,er⟩,⟨t,ta,tb,et⟩⟩:=h
  interval_cases r <;> interval_cases t
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · refine ⟨⟨26,by decide⟩,?_⟩
    change 12*j=(12)*i+(-8)*n ∧ 12*k=(12)*i+(-10)*n
    constructor <;> omega
  · refine ⟨⟨32,by decide⟩,?_⟩
    change 12*j=(12)*i+(-2)*n ∧ 12*k=(12)*i+(-10)*n
    constructor <;> omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · refine ⟨⟨27,by decide⟩,?_⟩
    change 12*j=(12)*i+(-8)*n ∧ 12*k=(12)*i+(-4)*n
    constructor <;> omega
  · refine ⟨⟨33,by decide⟩,?_⟩
    change 12*j=(12)*i+(-2)*n ∧ 12*k=(12)*i+(-4)*n
    constructor <;> omega
  · refine ⟨⟨40,by decide⟩,?_⟩
    change 12*j=(12)*i+(4)*n ∧ 12*k=(12)*i+(-4)*n
    constructor <;> omega
  · omega
  · omega
  · omega
  · omega
  · refine ⟨⟨28,by decide⟩,?_⟩
    change 12*j=(12)*i+(-8)*n ∧ 12*k=(12)*i+(2)*n
    constructor <;> omega
  · refine ⟨⟨34,by decide⟩,?_⟩
    change 12*j=(12)*i+(-2)*n ∧ 12*k=(12)*i+(2)*n
    constructor <;> omega
  · refine ⟨⟨41,by decide⟩,?_⟩
    change 12*j=(12)*i+(4)*n ∧ 12*k=(12)*i+(2)*n
    constructor <;> omega
  · refine ⟨⟨46,by decide⟩,?_⟩
    change 12*j=(12)*i+(10)*n ∧ 12*k=(12)*i+(2)*n
    constructor <;> omega
  · omega
  · omega
  · omega
  · omega
  · refine ⟨⟨35,by decide⟩,?_⟩
    change 12*j=(12)*i+(-2)*n ∧ 12*k=(12)*i+(8)*n
    constructor <;> omega
  · refine ⟨⟨42,by decide⟩,?_⟩
    change 12*j=(12)*i+(4)*n ∧ 12*k=(12)*i+(8)*n
    constructor <;> omega
  · refine ⟨⟨47,by decide⟩,?_⟩
    change 12*j=(12)*i+(10)*n ∧ 12*k=(12)*i+(8)*n
    constructor <;> omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
end ThreeRays.Charts

namespace ThreeRays.Charts
theorem select8 (n i j k : ℤ) (hn : 0 < n) (a0 : 0 ≤ i) (a1 : i < n) (b0 : 0 ≤ j) (b1 : j < n) (c0 : 0 ≤ k) (c1 : k < n) (h : shifts n (24*i) (2*n) ∧ shifts n (24*j) (10*n)) : covered n i j k := by
  obtain ⟨⟨r,ra,rb,er⟩,⟨t,ta,tb,et⟩⟩:=h
  interval_cases r <;> interval_cases t
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · refine ⟨⟨112,by decide⟩,?_⟩
    change 12*i=(0)*k+(1)*n ∧ 12*j=(0)*k+(5)*n
    constructor <;> omega
  · refine ⟨⟨113,by decide⟩,?_⟩
    change 12*i=(0)*k+(1)*n ∧ 12*j=(0)*k+(11)*n
    constructor <;> omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · refine ⟨⟨116,by decide⟩,?_⟩
    change 12*i=(0)*k+(7)*n ∧ 12*j=(0)*k+(5)*n
    constructor <;> omega
  · refine ⟨⟨117,by decide⟩,?_⟩
    change 12*i=(0)*k+(7)*n ∧ 12*j=(0)*k+(11)*n
    constructor <;> omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
end ThreeRays.Charts

namespace ThreeRays.Charts
theorem select9 (n i j k : ℤ) (hn : 0 < n) (a0 : 0 ≤ i) (a1 : i < n) (b0 : 0 ≤ j) (b1 : j < n) (c0 : 0 ≤ k) (c1 : k < n) (h : shifts n (24*j) (2*n) ∧ shifts n (24*i) (10*n)) : covered n i j k := by
  obtain ⟨⟨r,ra,rb,er⟩,⟨t,ta,tb,et⟩⟩:=h
  interval_cases r <;> interval_cases t
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · refine ⟨⟨114,by decide⟩,?_⟩
    change 12*i=(0)*k+(5)*n ∧ 12*j=(0)*k+(1)*n
    constructor <;> omega
  · refine ⟨⟨118,by decide⟩,?_⟩
    change 12*i=(0)*k+(11)*n ∧ 12*j=(0)*k+(1)*n
    constructor <;> omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · refine ⟨⟨115,by decide⟩,?_⟩
    change 12*i=(0)*k+(5)*n ∧ 12*j=(0)*k+(7)*n
    constructor <;> omega
  · refine ⟨⟨119,by decide⟩,?_⟩
    change 12*i=(0)*k+(11)*n ∧ 12*j=(0)*k+(7)*n
    constructor <;> omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
end ThreeRays.Charts

namespace ThreeRays.Charts
theorem select10 (n i j k : ℤ) (hn : 0 < n) (a0 : 0 ≤ i) (a1 : i < n) (b0 : 0 ≤ j) (b1 : j < n) (c0 : 0 ≤ k) (c1 : k < n) (h : shifts n (24*j) (2*n) ∧ shifts n (24*k) (10*n)) : covered n i j k := by
  obtain ⟨⟨r,ra,rb,er⟩,⟨t,ta,tb,et⟩⟩:=h
  interval_cases r <;> interval_cases t
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · refine ⟨⟨16,by decide⟩,?_⟩
    change 12*j=(0)*i+(1)*n ∧ 12*k=(0)*i+(5)*n
    constructor <;> omega
  · refine ⟨⟨17,by decide⟩,?_⟩
    change 12*j=(0)*i+(1)*n ∧ 12*k=(0)*i+(11)*n
    constructor <;> omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · refine ⟨⟨20,by decide⟩,?_⟩
    change 12*j=(0)*i+(7)*n ∧ 12*k=(0)*i+(5)*n
    constructor <;> omega
  · refine ⟨⟨21,by decide⟩,?_⟩
    change 12*j=(0)*i+(7)*n ∧ 12*k=(0)*i+(11)*n
    constructor <;> omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
end ThreeRays.Charts

namespace ThreeRays.Charts
theorem select11 (n i j k : ℤ) (hn : 0 < n) (a0 : 0 ≤ i) (a1 : i < n) (b0 : 0 ≤ j) (b1 : j < n) (c0 : 0 ≤ k) (c1 : k < n) (h : shifts n (24*k) (2*n) ∧ shifts n (24*j) (10*n)) : covered n i j k := by
  obtain ⟨⟨r,ra,rb,er⟩,⟨t,ta,tb,et⟩⟩:=h
  interval_cases r <;> interval_cases t
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · refine ⟨⟨18,by decide⟩,?_⟩
    change 12*j=(0)*i+(5)*n ∧ 12*k=(0)*i+(1)*n
    constructor <;> omega
  · refine ⟨⟨22,by decide⟩,?_⟩
    change 12*j=(0)*i+(11)*n ∧ 12*k=(0)*i+(1)*n
    constructor <;> omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · refine ⟨⟨19,by decide⟩,?_⟩
    change 12*j=(0)*i+(5)*n ∧ 12*k=(0)*i+(7)*n
    constructor <;> omega
  · refine ⟨⟨23,by decide⟩,?_⟩
    change 12*j=(0)*i+(11)*n ∧ 12*k=(0)*i+(7)*n
    constructor <;> omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
end ThreeRays.Charts

namespace ThreeRays.Charts
theorem select12 (n i j k : ℤ) (hn : 0 < n) (a0 : 0 ≤ i) (a1 : i < n) (b0 : 0 ≤ j) (b1 : j < n) (c0 : 0 ≤ k) (c1 : k < n) (h : shifts n (24*k) (2*n) ∧ shifts n (24*i) (10*n)) : covered n i j k := by
  obtain ⟨⟨r,ra,rb,er⟩,⟨t,ta,tb,et⟩⟩:=h
  interval_cases r <;> interval_cases t
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · refine ⟨⟨90,by decide⟩,?_⟩
    change 12*i=(0)*j+(5)*n ∧ 12*k=(0)*j+(1)*n
    constructor <;> omega
  · refine ⟨⟨94,by decide⟩,?_⟩
    change 12*i=(0)*j+(11)*n ∧ 12*k=(0)*j+(1)*n
    constructor <;> omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · refine ⟨⟨91,by decide⟩,?_⟩
    change 12*i=(0)*j+(5)*n ∧ 12*k=(0)*j+(7)*n
    constructor <;> omega
  · refine ⟨⟨95,by decide⟩,?_⟩
    change 12*i=(0)*j+(11)*n ∧ 12*k=(0)*j+(7)*n
    constructor <;> omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
end ThreeRays.Charts

namespace ThreeRays.Charts
theorem select13 (n i j k : ℤ) (hn : 0 < n) (a0 : 0 ≤ i) (a1 : i < n) (b0 : 0 ≤ j) (b1 : j < n) (c0 : 0 ≤ k) (c1 : k < n) (h : shifts n (24*i) (2*n) ∧ shifts n (24*k) (10*n)) : covered n i j k := by
  obtain ⟨⟨r,ra,rb,er⟩,⟨t,ta,tb,et⟩⟩:=h
  interval_cases r <;> interval_cases t
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · refine ⟨⟨88,by decide⟩,?_⟩
    change 12*i=(0)*j+(1)*n ∧ 12*k=(0)*j+(5)*n
    constructor <;> omega
  · refine ⟨⟨89,by decide⟩,?_⟩
    change 12*i=(0)*j+(1)*n ∧ 12*k=(0)*j+(11)*n
    constructor <;> omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · refine ⟨⟨92,by decide⟩,?_⟩
    change 12*i=(0)*j+(7)*n ∧ 12*k=(0)*j+(5)*n
    constructor <;> omega
  · refine ⟨⟨93,by decide⟩,?_⟩
    change 12*i=(0)*j+(7)*n ∧ 12*k=(0)*j+(11)*n
    constructor <;> omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
end ThreeRays.Charts

namespace ThreeRays.Charts
private lemma put0 (n i j k : ℤ) (h : shifts n (24*i) 0 ∧ shifts n (24*(j+k)) 0) : rawCharts n i j k := Or.inl (Or.inl (h))
private lemma put1 (n i j k : ℤ) (h : shifts n (24*j) 0 ∧ shifts n (24*(k+i)) 0) : rawCharts n i j k := Or.inl (Or.inr (Or.inl (h)))
private lemma put2 (n i j k : ℤ) (h : shifts n (24*k) 0 ∧ shifts n (24*(i+j)) 0) : rawCharts n i j k := Or.inl (Or.inr (Or.inr (h)))
private lemma put3 (n i j k : ℤ) (h : shifts n (24*i) (24*j+6*n) ∧ shifts n (24*k) (24*(i+j))) : rawCharts n i j k := Or.inr (Or.inl (Or.inl (h)))
private lemma put4 (n i j k : ℤ) (h : shifts n (24*j) (24*k+6*n) ∧ shifts n (24*i) (24*(j+k))) : rawCharts n i j k := Or.inr (Or.inl (Or.inr (Or.inl (h))))
private lemma put5 (n i j k : ℤ) (h : shifts n (24*k) (24*i+6*n) ∧ shifts n (24*j) (24*(k+i))) : rawCharts n i j k := Or.inr (Or.inl (Or.inr (Or.inr (h))))
private lemma put6 (n i j k : ℤ) (h : shifts n (24*j) (24*i+4*n) ∧ shifts n (24*k) (24*i+8*n)) : rawCharts n i j k := Or.inr (Or.inr (Or.inl (Or.inl (h))))
private lemma put7 (n i j k : ℤ) (h : shifts n (24*k) (24*i+4*n) ∧ shifts n (24*j) (24*i+8*n)) : rawCharts n i j k := Or.inr (Or.inr (Or.inl (Or.inr (h))))
private lemma put8 (n i j k : ℤ) (h : shifts n (24*i) (2*n) ∧ shifts n (24*j) (10*n)) : rawCharts n i j k := Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (h)))))
private lemma put9 (n i j k : ℤ) (h : shifts n (24*j) (2*n) ∧ shifts n (24*i) (10*n)) : rawCharts n i j k := Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (h)))))
private lemma put10 (n i j k : ℤ) (h : shifts n (24*j) (2*n) ∧ shifts n (24*k) (10*n)) : rawCharts n i j k := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (h))))))
private lemma put11 (n i j k : ℤ) (h : shifts n (24*k) (2*n) ∧ shifts n (24*j) (10*n)) : rawCharts n i j k := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (h))))))
private lemma put12 (n i j k : ℤ) (h : shifts n (24*k) (2*n) ∧ shifts n (24*i) (10*n)) : rawCharts n i j k := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h))))))
private lemma put13 (n i j k : ℤ) (h : shifts n (24*i) (2*n) ∧ shifts n (24*k) (10*n)) : rawCharts n i j k := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h))))))
set_option maxHeartbeats 3500000 in
theorem chart_sound (n i j k : ℤ) (h : covered n i j k) : rawCharts n i j k := by
  obtain ⟨⟨l,hl⟩,h⟩:=h
  interval_cases l
  · change 12*j=(-12)*i+(0)*n ∧ 12*k=(0)*i+(0)*n at h
    obtain ⟨a,b⟩:=h
    apply put2
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨0,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(-12)*i+(0)*n ∧ 12*k=(0)*i+(6)*n at h
    obtain ⟨a,b⟩:=h
    apply put2
    refine ⟨⟨1,by decide,by decide,?_⟩,⟨0,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(-12)*i+(6)*n ∧ 12*k=(0)*i+(0)*n at h
    obtain ⟨a,b⟩:=h
    apply put2
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(-12)*i+(6)*n ∧ 12*k=(0)*i+(6)*n at h
    obtain ⟨a,b⟩:=h
    apply put2
    refine ⟨⟨1,by decide,by decide,?_⟩,⟨1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(-12)*i+(12)*n ∧ 12*k=(0)*i+(0)*n at h
    obtain ⟨a,b⟩:=h
    apply put2
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨2,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(-12)*i+(12)*n ∧ 12*k=(0)*i+(6)*n at h
    obtain ⟨a,b⟩:=h
    apply put2
    refine ⟨⟨1,by decide,by decide,?_⟩,⟨2,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(-12)*i+(18)*n ∧ 12*k=(0)*i+(0)*n at h
    obtain ⟨a,b⟩:=h
    apply put2
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨3,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(-12)*i+(18)*n ∧ 12*k=(0)*i+(6)*n at h
    obtain ⟨a,b⟩:=h
    apply put2
    refine ⟨⟨1,by decide,by decide,?_⟩,⟨3,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(0)*i+(0)*n ∧ 12*k=(-12)*i+(0)*n at h
    obtain ⟨a,b⟩:=h
    apply put1
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨0,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(0)*i+(0)*n ∧ 12*k=(-12)*i+(6)*n at h
    obtain ⟨a,b⟩:=h
    apply put1
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(0)*i+(0)*n ∧ 12*k=(-12)*i+(12)*n at h
    obtain ⟨a,b⟩:=h
    apply put1
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨2,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(0)*i+(0)*n ∧ 12*k=(-12)*i+(18)*n at h
    obtain ⟨a,b⟩:=h
    apply put1
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨3,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(0)*i+(6)*n ∧ 12*k=(-12)*i+(0)*n at h
    obtain ⟨a,b⟩:=h
    apply put1
    refine ⟨⟨1,by decide,by decide,?_⟩,⟨0,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(0)*i+(6)*n ∧ 12*k=(-12)*i+(6)*n at h
    obtain ⟨a,b⟩:=h
    apply put1
    refine ⟨⟨1,by decide,by decide,?_⟩,⟨1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(0)*i+(6)*n ∧ 12*k=(-12)*i+(12)*n at h
    obtain ⟨a,b⟩:=h
    apply put1
    refine ⟨⟨1,by decide,by decide,?_⟩,⟨2,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(0)*i+(6)*n ∧ 12*k=(-12)*i+(18)*n at h
    obtain ⟨a,b⟩:=h
    apply put1
    refine ⟨⟨1,by decide,by decide,?_⟩,⟨3,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(0)*i+(1)*n ∧ 12*k=(0)*i+(5)*n at h
    obtain ⟨a,b⟩:=h
    apply put10
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨0,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(0)*i+(1)*n ∧ 12*k=(0)*i+(11)*n at h
    obtain ⟨a,b⟩:=h
    apply put10
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(0)*i+(5)*n ∧ 12*k=(0)*i+(1)*n at h
    obtain ⟨a,b⟩:=h
    apply put11
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨0,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(0)*i+(5)*n ∧ 12*k=(0)*i+(7)*n at h
    obtain ⟨a,b⟩:=h
    apply put11
    refine ⟨⟨1,by decide,by decide,?_⟩,⟨0,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(0)*i+(7)*n ∧ 12*k=(0)*i+(5)*n at h
    obtain ⟨a,b⟩:=h
    apply put10
    refine ⟨⟨1,by decide,by decide,?_⟩,⟨0,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(0)*i+(7)*n ∧ 12*k=(0)*i+(11)*n at h
    obtain ⟨a,b⟩:=h
    apply put10
    refine ⟨⟨1,by decide,by decide,?_⟩,⟨1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(0)*i+(11)*n ∧ 12*k=(0)*i+(1)*n at h
    obtain ⟨a,b⟩:=h
    apply put11
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(0)*i+(11)*n ∧ 12*k=(0)*i+(7)*n at h
    obtain ⟨a,b⟩:=h
    apply put11
    refine ⟨⟨1,by decide,by decide,?_⟩,⟨1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(12)*i+(-10)*n ∧ 12*k=(12)*i+(-8)*n at h
    obtain ⟨a,b⟩:=h
    apply put6
    refine ⟨⟨-2,by decide,by decide,?_⟩,⟨-2,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(12)*i+(-10)*n ∧ 12*k=(12)*i+(-2)*n at h
    obtain ⟨a,b⟩:=h
    apply put6
    refine ⟨⟨-2,by decide,by decide,?_⟩,⟨-1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(12)*i+(-8)*n ∧ 12*k=(12)*i+(-10)*n at h
    obtain ⟨a,b⟩:=h
    apply put7
    refine ⟨⟨-2,by decide,by decide,?_⟩,⟨-2,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(12)*i+(-8)*n ∧ 12*k=(12)*i+(-4)*n at h
    obtain ⟨a,b⟩:=h
    apply put7
    refine ⟨⟨-1,by decide,by decide,?_⟩,⟨-2,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(12)*i+(-8)*n ∧ 12*k=(12)*i+(2)*n at h
    obtain ⟨a,b⟩:=h
    apply put7
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨-2,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(12)*i+(-4)*n ∧ 12*k=(12)*i+(-8)*n at h
    obtain ⟨a,b⟩:=h
    apply put6
    refine ⟨⟨-1,by decide,by decide,?_⟩,⟨-2,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(12)*i+(-4)*n ∧ 12*k=(12)*i+(-2)*n at h
    obtain ⟨a,b⟩:=h
    apply put6
    refine ⟨⟨-1,by decide,by decide,?_⟩,⟨-1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(12)*i+(-4)*n ∧ 12*k=(12)*i+(4)*n at h
    obtain ⟨a,b⟩:=h
    apply put6
    refine ⟨⟨-1,by decide,by decide,?_⟩,⟨0,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(12)*i+(-2)*n ∧ 12*k=(12)*i+(-10)*n at h
    obtain ⟨a,b⟩:=h
    apply put7
    refine ⟨⟨-2,by decide,by decide,?_⟩,⟨-1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(12)*i+(-2)*n ∧ 12*k=(12)*i+(-4)*n at h
    obtain ⟨a,b⟩:=h
    apply put7
    refine ⟨⟨-1,by decide,by decide,?_⟩,⟨-1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(12)*i+(-2)*n ∧ 12*k=(12)*i+(2)*n at h
    obtain ⟨a,b⟩:=h
    apply put7
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨-1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(12)*i+(-2)*n ∧ 12*k=(12)*i+(8)*n at h
    obtain ⟨a,b⟩:=h
    apply put7
    refine ⟨⟨1,by decide,by decide,?_⟩,⟨-1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(12)*i+(2)*n ∧ 12*k=(12)*i+(-8)*n at h
    obtain ⟨a,b⟩:=h
    apply put6
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨-2,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(12)*i+(2)*n ∧ 12*k=(12)*i+(-2)*n at h
    obtain ⟨a,b⟩:=h
    apply put6
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨-1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(12)*i+(2)*n ∧ 12*k=(12)*i+(4)*n at h
    obtain ⟨a,b⟩:=h
    apply put6
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨0,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(12)*i+(2)*n ∧ 12*k=(12)*i+(10)*n at h
    obtain ⟨a,b⟩:=h
    apply put6
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(12)*i+(4)*n ∧ 12*k=(12)*i+(-4)*n at h
    obtain ⟨a,b⟩:=h
    apply put7
    refine ⟨⟨-1,by decide,by decide,?_⟩,⟨0,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(12)*i+(4)*n ∧ 12*k=(12)*i+(2)*n at h
    obtain ⟨a,b⟩:=h
    apply put7
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨0,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(12)*i+(4)*n ∧ 12*k=(12)*i+(8)*n at h
    obtain ⟨a,b⟩:=h
    apply put7
    refine ⟨⟨1,by decide,by decide,?_⟩,⟨0,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(12)*i+(8)*n ∧ 12*k=(12)*i+(-2)*n at h
    obtain ⟨a,b⟩:=h
    apply put6
    refine ⟨⟨1,by decide,by decide,?_⟩,⟨-1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(12)*i+(8)*n ∧ 12*k=(12)*i+(4)*n at h
    obtain ⟨a,b⟩:=h
    apply put6
    refine ⟨⟨1,by decide,by decide,?_⟩,⟨0,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(12)*i+(8)*n ∧ 12*k=(12)*i+(10)*n at h
    obtain ⟨a,b⟩:=h
    apply put6
    refine ⟨⟨1,by decide,by decide,?_⟩,⟨1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(12)*i+(10)*n ∧ 12*k=(12)*i+(2)*n at h
    obtain ⟨a,b⟩:=h
    apply put7
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(12)*i+(10)*n ∧ 12*k=(12)*i+(8)*n at h
    obtain ⟨a,b⟩:=h
    apply put7
    refine ⟨⟨1,by decide,by decide,?_⟩,⟨1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(12)*i+(-9)*n ∧ 12*k=(24)*i+(-21)*n at h
    obtain ⟨a,b⟩:=h
    apply put3
    refine ⟨⟨1,by decide,by decide,?_⟩,⟨-2,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(12)*i+(-9)*n ∧ 12*k=(24)*i+(-15)*n at h
    obtain ⟨a,b⟩:=h
    apply put3
    refine ⟨⟨1,by decide,by decide,?_⟩,⟨-1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(12)*i+(-9)*n ∧ 12*k=(24)*i+(-9)*n at h
    obtain ⟨a,b⟩:=h
    apply put3
    refine ⟨⟨1,by decide,by decide,?_⟩,⟨0,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(12)*i+(-3)*n ∧ 12*k=(24)*i+(-21)*n at h
    obtain ⟨a,b⟩:=h
    apply put3
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨-3,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(12)*i+(-3)*n ∧ 12*k=(24)*i+(-15)*n at h
    obtain ⟨a,b⟩:=h
    apply put3
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨-2,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(12)*i+(-3)*n ∧ 12*k=(24)*i+(-9)*n at h
    obtain ⟨a,b⟩:=h
    apply put3
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨-1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(12)*i+(-3)*n ∧ 12*k=(24)*i+(-3)*n at h
    obtain ⟨a,b⟩:=h
    apply put3
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨0,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(12)*i+(-3)*n ∧ 12*k=(24)*i+(3)*n at h
    obtain ⟨a,b⟩:=h
    apply put3
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(12)*i+(3)*n ∧ 12*k=(24)*i+(-15)*n at h
    obtain ⟨a,b⟩:=h
    apply put3
    refine ⟨⟨-1,by decide,by decide,?_⟩,⟨-3,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(12)*i+(3)*n ∧ 12*k=(24)*i+(-9)*n at h
    obtain ⟨a,b⟩:=h
    apply put3
    refine ⟨⟨-1,by decide,by decide,?_⟩,⟨-2,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(12)*i+(3)*n ∧ 12*k=(24)*i+(-3)*n at h
    obtain ⟨a,b⟩:=h
    apply put3
    refine ⟨⟨-1,by decide,by decide,?_⟩,⟨-1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(12)*i+(3)*n ∧ 12*k=(24)*i+(3)*n at h
    obtain ⟨a,b⟩:=h
    apply put3
    refine ⟨⟨-1,by decide,by decide,?_⟩,⟨0,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(12)*i+(3)*n ∧ 12*k=(24)*i+(9)*n at h
    obtain ⟨a,b⟩:=h
    apply put3
    refine ⟨⟨-1,by decide,by decide,?_⟩,⟨1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(12)*i+(9)*n ∧ 12*k=(24)*i+(-3)*n at h
    obtain ⟨a,b⟩:=h
    apply put3
    refine ⟨⟨-2,by decide,by decide,?_⟩,⟨-2,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(12)*i+(9)*n ∧ 12*k=(24)*i+(3)*n at h
    obtain ⟨a,b⟩:=h
    apply put3
    refine ⟨⟨-2,by decide,by decide,?_⟩,⟨-1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(12)*i+(9)*n ∧ 12*k=(24)*i+(9)*n at h
    obtain ⟨a,b⟩:=h
    apply put3
    refine ⟨⟨-2,by decide,by decide,?_⟩,⟨0,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(24)*i+(-21)*n ∧ 12*k=(12)*i+(-9)*n at h
    obtain ⟨a,b⟩:=h
    apply put5
    refine ⟨⟨-2,by decide,by decide,?_⟩,⟨-2,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(24)*i+(-21)*n ∧ 12*k=(12)*i+(-3)*n at h
    obtain ⟨a,b⟩:=h
    apply put5
    refine ⟨⟨-1,by decide,by decide,?_⟩,⟨-3,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(24)*i+(-15)*n ∧ 12*k=(12)*i+(-9)*n at h
    obtain ⟨a,b⟩:=h
    apply put5
    refine ⟨⟨-2,by decide,by decide,?_⟩,⟨-1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(24)*i+(-15)*n ∧ 12*k=(12)*i+(-3)*n at h
    obtain ⟨a,b⟩:=h
    apply put5
    refine ⟨⟨-1,by decide,by decide,?_⟩,⟨-2,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(24)*i+(-15)*n ∧ 12*k=(12)*i+(3)*n at h
    obtain ⟨a,b⟩:=h
    apply put5
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨-3,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(24)*i+(-9)*n ∧ 12*k=(12)*i+(-9)*n at h
    obtain ⟨a,b⟩:=h
    apply put5
    refine ⟨⟨-2,by decide,by decide,?_⟩,⟨0,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(24)*i+(-9)*n ∧ 12*k=(12)*i+(-3)*n at h
    obtain ⟨a,b⟩:=h
    apply put5
    refine ⟨⟨-1,by decide,by decide,?_⟩,⟨-1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(24)*i+(-9)*n ∧ 12*k=(12)*i+(3)*n at h
    obtain ⟨a,b⟩:=h
    apply put5
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨-2,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(24)*i+(-3)*n ∧ 12*k=(12)*i+(-3)*n at h
    obtain ⟨a,b⟩:=h
    apply put5
    refine ⟨⟨-1,by decide,by decide,?_⟩,⟨0,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(24)*i+(-3)*n ∧ 12*k=(12)*i+(3)*n at h
    obtain ⟨a,b⟩:=h
    apply put5
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨-1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(24)*i+(-3)*n ∧ 12*k=(12)*i+(9)*n at h
    obtain ⟨a,b⟩:=h
    apply put5
    refine ⟨⟨1,by decide,by decide,?_⟩,⟨-2,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(24)*i+(3)*n ∧ 12*k=(12)*i+(-3)*n at h
    obtain ⟨a,b⟩:=h
    apply put5
    refine ⟨⟨-1,by decide,by decide,?_⟩,⟨1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(24)*i+(3)*n ∧ 12*k=(12)*i+(3)*n at h
    obtain ⟨a,b⟩:=h
    apply put5
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨0,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(24)*i+(3)*n ∧ 12*k=(12)*i+(9)*n at h
    obtain ⟨a,b⟩:=h
    apply put5
    refine ⟨⟨1,by decide,by decide,?_⟩,⟨-1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(24)*i+(9)*n ∧ 12*k=(12)*i+(3)*n at h
    obtain ⟨a,b⟩:=h
    apply put5
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*j=(24)*i+(9)*n ∧ 12*k=(12)*i+(9)*n at h
    obtain ⟨a,b⟩:=h
    apply put5
    refine ⟨⟨1,by decide,by decide,?_⟩,⟨0,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*i=(0)*j+(0)*n ∧ 12*k=(-12)*j+(0)*n at h
    obtain ⟨a,b⟩:=h
    apply put0
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨0,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*i=(0)*j+(0)*n ∧ 12*k=(-12)*j+(6)*n at h
    obtain ⟨a,b⟩:=h
    apply put0
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*i=(0)*j+(0)*n ∧ 12*k=(-12)*j+(12)*n at h
    obtain ⟨a,b⟩:=h
    apply put0
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨2,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*i=(0)*j+(0)*n ∧ 12*k=(-12)*j+(18)*n at h
    obtain ⟨a,b⟩:=h
    apply put0
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨3,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*i=(0)*j+(6)*n ∧ 12*k=(-12)*j+(0)*n at h
    obtain ⟨a,b⟩:=h
    apply put0
    refine ⟨⟨1,by decide,by decide,?_⟩,⟨0,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*i=(0)*j+(6)*n ∧ 12*k=(-12)*j+(6)*n at h
    obtain ⟨a,b⟩:=h
    apply put0
    refine ⟨⟨1,by decide,by decide,?_⟩,⟨1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*i=(0)*j+(6)*n ∧ 12*k=(-12)*j+(12)*n at h
    obtain ⟨a,b⟩:=h
    apply put0
    refine ⟨⟨1,by decide,by decide,?_⟩,⟨2,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*i=(0)*j+(6)*n ∧ 12*k=(-12)*j+(18)*n at h
    obtain ⟨a,b⟩:=h
    apply put0
    refine ⟨⟨1,by decide,by decide,?_⟩,⟨3,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*i=(0)*j+(1)*n ∧ 12*k=(0)*j+(5)*n at h
    obtain ⟨a,b⟩:=h
    apply put13
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨0,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*i=(0)*j+(1)*n ∧ 12*k=(0)*j+(11)*n at h
    obtain ⟨a,b⟩:=h
    apply put13
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*i=(0)*j+(5)*n ∧ 12*k=(0)*j+(1)*n at h
    obtain ⟨a,b⟩:=h
    apply put12
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨0,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*i=(0)*j+(5)*n ∧ 12*k=(0)*j+(7)*n at h
    obtain ⟨a,b⟩:=h
    apply put12
    refine ⟨⟨1,by decide,by decide,?_⟩,⟨0,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*i=(0)*j+(7)*n ∧ 12*k=(0)*j+(5)*n at h
    obtain ⟨a,b⟩:=h
    apply put13
    refine ⟨⟨1,by decide,by decide,?_⟩,⟨0,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*i=(0)*j+(7)*n ∧ 12*k=(0)*j+(11)*n at h
    obtain ⟨a,b⟩:=h
    apply put13
    refine ⟨⟨1,by decide,by decide,?_⟩,⟨1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*i=(0)*j+(11)*n ∧ 12*k=(0)*j+(1)*n at h
    obtain ⟨a,b⟩:=h
    apply put12
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*i=(0)*j+(11)*n ∧ 12*k=(0)*j+(7)*n at h
    obtain ⟨a,b⟩:=h
    apply put12
    refine ⟨⟨1,by decide,by decide,?_⟩,⟨1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*i=(24)*j+(-21)*n ∧ 12*k=(12)*j+(-9)*n at h
    obtain ⟨a,b⟩:=h
    apply put4
    refine ⟨⟨1,by decide,by decide,?_⟩,⟨-2,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*i=(24)*j+(-21)*n ∧ 12*k=(12)*j+(-3)*n at h
    obtain ⟨a,b⟩:=h
    apply put4
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨-3,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*i=(24)*j+(-15)*n ∧ 12*k=(12)*j+(-9)*n at h
    obtain ⟨a,b⟩:=h
    apply put4
    refine ⟨⟨1,by decide,by decide,?_⟩,⟨-1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*i=(24)*j+(-15)*n ∧ 12*k=(12)*j+(-3)*n at h
    obtain ⟨a,b⟩:=h
    apply put4
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨-2,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*i=(24)*j+(-15)*n ∧ 12*k=(12)*j+(3)*n at h
    obtain ⟨a,b⟩:=h
    apply put4
    refine ⟨⟨-1,by decide,by decide,?_⟩,⟨-3,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*i=(24)*j+(-9)*n ∧ 12*k=(12)*j+(-9)*n at h
    obtain ⟨a,b⟩:=h
    apply put4
    refine ⟨⟨1,by decide,by decide,?_⟩,⟨0,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*i=(24)*j+(-9)*n ∧ 12*k=(12)*j+(-3)*n at h
    obtain ⟨a,b⟩:=h
    apply put4
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨-1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*i=(24)*j+(-9)*n ∧ 12*k=(12)*j+(3)*n at h
    obtain ⟨a,b⟩:=h
    apply put4
    refine ⟨⟨-1,by decide,by decide,?_⟩,⟨-2,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*i=(24)*j+(-3)*n ∧ 12*k=(12)*j+(-3)*n at h
    obtain ⟨a,b⟩:=h
    apply put4
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨0,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*i=(24)*j+(-3)*n ∧ 12*k=(12)*j+(3)*n at h
    obtain ⟨a,b⟩:=h
    apply put4
    refine ⟨⟨-1,by decide,by decide,?_⟩,⟨-1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*i=(24)*j+(-3)*n ∧ 12*k=(12)*j+(9)*n at h
    obtain ⟨a,b⟩:=h
    apply put4
    refine ⟨⟨-2,by decide,by decide,?_⟩,⟨-2,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*i=(24)*j+(3)*n ∧ 12*k=(12)*j+(-3)*n at h
    obtain ⟨a,b⟩:=h
    apply put4
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*i=(24)*j+(3)*n ∧ 12*k=(12)*j+(3)*n at h
    obtain ⟨a,b⟩:=h
    apply put4
    refine ⟨⟨-1,by decide,by decide,?_⟩,⟨0,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*i=(24)*j+(3)*n ∧ 12*k=(12)*j+(9)*n at h
    obtain ⟨a,b⟩:=h
    apply put4
    refine ⟨⟨-2,by decide,by decide,?_⟩,⟨-1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*i=(24)*j+(9)*n ∧ 12*k=(12)*j+(3)*n at h
    obtain ⟨a,b⟩:=h
    apply put4
    refine ⟨⟨-1,by decide,by decide,?_⟩,⟨1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*i=(24)*j+(9)*n ∧ 12*k=(12)*j+(9)*n at h
    obtain ⟨a,b⟩:=h
    apply put4
    refine ⟨⟨-2,by decide,by decide,?_⟩,⟨0,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*i=(0)*k+(1)*n ∧ 12*j=(0)*k+(5)*n at h
    obtain ⟨a,b⟩:=h
    apply put8
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨0,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*i=(0)*k+(1)*n ∧ 12*j=(0)*k+(11)*n at h
    obtain ⟨a,b⟩:=h
    apply put8
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*i=(0)*k+(5)*n ∧ 12*j=(0)*k+(1)*n at h
    obtain ⟨a,b⟩:=h
    apply put9
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨0,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*i=(0)*k+(5)*n ∧ 12*j=(0)*k+(7)*n at h
    obtain ⟨a,b⟩:=h
    apply put9
    refine ⟨⟨1,by decide,by decide,?_⟩,⟨0,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*i=(0)*k+(7)*n ∧ 12*j=(0)*k+(5)*n at h
    obtain ⟨a,b⟩:=h
    apply put8
    refine ⟨⟨1,by decide,by decide,?_⟩,⟨0,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*i=(0)*k+(7)*n ∧ 12*j=(0)*k+(11)*n at h
    obtain ⟨a,b⟩:=h
    apply put8
    refine ⟨⟨1,by decide,by decide,?_⟩,⟨1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*i=(0)*k+(11)*n ∧ 12*j=(0)*k+(1)*n at h
    obtain ⟨a,b⟩:=h
    apply put9
    refine ⟨⟨0,by decide,by decide,?_⟩,⟨1,by decide,by decide,?_⟩⟩ <;> omega
  · change 12*i=(0)*k+(11)*n ∧ 12*j=(0)*k+(7)*n at h
    obtain ⟨a,b⟩:=h
    apply put9
    refine ⟨⟨1,by decide,by decide,?_⟩,⟨1,by decide,by decide,?_⟩⟩ <;> omega
end ThreeRays.Charts

namespace ThreeRays.Charts
theorem chart_complete (n i j k : ℤ) (hn : 0 < n) (a0 : 0 ≤ i) (a1 : i < n) (b0 : 0 ≤ j) (b1 : j < n) (c0 : 0 ≤ k) (c1 : k < n) (h : rawCharts n i j k) : covered n i j k := by
  rcases h with (h|h|h)|(h|h|h)|(h|h)|((h|h)|(h|h)|(h|h))
  · exact select0 n i j k hn a0 a1 b0 b1 c0 c1 h
  · exact select1 n i j k hn a0 a1 b0 b1 c0 c1 h
  · exact select2 n i j k hn a0 a1 b0 b1 c0 c1 h
  · exact select3 n i j k hn a0 a1 b0 b1 c0 c1 h
  · exact select4 n i j k hn a0 a1 b0 b1 c0 c1 h
  · exact select5 n i j k hn a0 a1 b0 b1 c0 c1 h
  · exact select6 n i j k hn a0 a1 b0 b1 c0 c1 h
  · exact select7 n i j k hn a0 a1 b0 b1 c0 c1 h
  · exact select8 n i j k hn a0 a1 b0 b1 c0 c1 h
  · exact select9 n i j k hn a0 a1 b0 b1 c0 c1 h
  · exact select10 n i j k hn a0 a1 b0 b1 c0 c1 h
  · exact select11 n i j k hn a0 a1 b0 b1 c0 c1 h
  · exact select12 n i j k hn a0 a1 b0 b1 c0 c1 h
  · exact select13 n i j k hn a0 a1 b0 b1 c0 c1 h
theorem indexed_coverage {n : ℕ} (hn : 0<n) (i j k : Fin n) :
    liftIndices n (24*i.val) (24*j.val) (24*k.val) ↔ covered n i.val j.val k.val := by
  rw [linear_chart_iff hn]
  exact ⟨chart_complete _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),chart_sound _ _ _ _⟩
end ThreeRays.Charts

namespace ThreeRays.Charts
structure Chart where
  anchor : Fin 3
  velocity : Fin 3 → ℤ
  intercept : Fin 3 → ℤ
deriving Inhabited

def atlas : Array Chart := #[
  ⟨0,![1,-1,0],![0,0,0]⟩,
  ⟨0,![1,-1,0],![0,0,6]⟩,
  ⟨0,![1,-1,0],![0,6,0]⟩,
  ⟨0,![1,-1,0],![0,6,6]⟩,
  ⟨0,![1,-1,0],![0,12,0]⟩,
  ⟨0,![1,-1,0],![0,12,6]⟩,
  ⟨0,![1,-1,0],![0,18,0]⟩,
  ⟨0,![1,-1,0],![0,18,6]⟩,
  ⟨0,![1,0,-1],![0,0,0]⟩,
  ⟨0,![1,0,-1],![0,0,6]⟩,
  ⟨0,![1,0,-1],![0,0,12]⟩,
  ⟨0,![1,0,-1],![0,0,18]⟩,
  ⟨0,![1,0,-1],![0,6,0]⟩,
  ⟨0,![1,0,-1],![0,6,6]⟩,
  ⟨0,![1,0,-1],![0,6,12]⟩,
  ⟨0,![1,0,-1],![0,6,18]⟩,
  ⟨0,![1,0,0],![0,1,5]⟩,
  ⟨0,![1,0,0],![0,1,11]⟩,
  ⟨0,![1,0,0],![0,5,1]⟩,
  ⟨0,![1,0,0],![0,5,7]⟩,
  ⟨0,![1,0,0],![0,7,5]⟩,
  ⟨0,![1,0,0],![0,7,11]⟩,
  ⟨0,![1,0,0],![0,11,1]⟩,
  ⟨0,![1,0,0],![0,11,7]⟩,
  ⟨0,![1,1,1],![0,-10,-8]⟩,
  ⟨0,![1,1,1],![0,-10,-2]⟩,
  ⟨0,![1,1,1],![0,-8,-10]⟩,
  ⟨0,![1,1,1],![0,-8,-4]⟩,
  ⟨0,![1,1,1],![0,-8,2]⟩,
  ⟨0,![1,1,1],![0,-4,-8]⟩,
  ⟨0,![1,1,1],![0,-4,-2]⟩,
  ⟨0,![1,1,1],![0,-4,4]⟩,
  ⟨0,![1,1,1],![0,-2,-10]⟩,
  ⟨0,![1,1,1],![0,-2,-4]⟩,
  ⟨0,![1,1,1],![0,-2,2]⟩,
  ⟨0,![1,1,1],![0,-2,8]⟩,
  ⟨0,![1,1,1],![0,2,-8]⟩,
  ⟨0,![1,1,1],![0,2,-2]⟩,
  ⟨0,![1,1,1],![0,2,4]⟩,
  ⟨0,![1,1,1],![0,2,10]⟩,
  ⟨0,![1,1,1],![0,4,-4]⟩,
  ⟨0,![1,1,1],![0,4,2]⟩,
  ⟨0,![1,1,1],![0,4,8]⟩,
  ⟨0,![1,1,1],![0,8,-2]⟩,
  ⟨0,![1,1,1],![0,8,4]⟩,
  ⟨0,![1,1,1],![0,8,10]⟩,
  ⟨0,![1,1,1],![0,10,2]⟩,
  ⟨0,![1,1,1],![0,10,8]⟩,
  ⟨0,![1,1,2],![0,-9,-21]⟩,
  ⟨0,![1,1,2],![0,-9,-15]⟩,
  ⟨0,![1,1,2],![0,-9,-9]⟩,
  ⟨0,![1,1,2],![0,-3,-21]⟩,
  ⟨0,![1,1,2],![0,-3,-15]⟩,
  ⟨0,![1,1,2],![0,-3,-9]⟩,
  ⟨0,![1,1,2],![0,-3,-3]⟩,
  ⟨0,![1,1,2],![0,-3,3]⟩,
  ⟨0,![1,1,2],![0,3,-15]⟩,
  ⟨0,![1,1,2],![0,3,-9]⟩,
  ⟨0,![1,1,2],![0,3,-3]⟩,
  ⟨0,![1,1,2],![0,3,3]⟩,
  ⟨0,![1,1,2],![0,3,9]⟩,
  ⟨0,![1,1,2],![0,9,-3]⟩,
  ⟨0,![1,1,2],![0,9,3]⟩,
  ⟨0,![1,1,2],![0,9,9]⟩,
  ⟨0,![1,2,1],![0,-21,-9]⟩,
  ⟨0,![1,2,1],![0,-21,-3]⟩,
  ⟨0,![1,2,1],![0,-15,-9]⟩,
  ⟨0,![1,2,1],![0,-15,-3]⟩,
  ⟨0,![1,2,1],![0,-15,3]⟩,
  ⟨0,![1,2,1],![0,-9,-9]⟩,
  ⟨0,![1,2,1],![0,-9,-3]⟩,
  ⟨0,![1,2,1],![0,-9,3]⟩,
  ⟨0,![1,2,1],![0,-3,-3]⟩,
  ⟨0,![1,2,1],![0,-3,3]⟩,
  ⟨0,![1,2,1],![0,-3,9]⟩,
  ⟨0,![1,2,1],![0,3,-3]⟩,
  ⟨0,![1,2,1],![0,3,3]⟩,
  ⟨0,![1,2,1],![0,3,9]⟩,
  ⟨0,![1,2,1],![0,9,3]⟩,
  ⟨0,![1,2,1],![0,9,9]⟩,
  ⟨1,![0,1,-1],![0,0,0]⟩,
  ⟨1,![0,1,-1],![0,0,6]⟩,
  ⟨1,![0,1,-1],![0,0,12]⟩,
  ⟨1,![0,1,-1],![0,0,18]⟩,
  ⟨1,![0,1,-1],![6,0,0]⟩,
  ⟨1,![0,1,-1],![6,0,6]⟩,
  ⟨1,![0,1,-1],![6,0,12]⟩,
  ⟨1,![0,1,-1],![6,0,18]⟩,
  ⟨1,![0,1,0],![1,0,5]⟩,
  ⟨1,![0,1,0],![1,0,11]⟩,
  ⟨1,![0,1,0],![5,0,1]⟩,
  ⟨1,![0,1,0],![5,0,7]⟩,
  ⟨1,![0,1,0],![7,0,5]⟩,
  ⟨1,![0,1,0],![7,0,11]⟩,
  ⟨1,![0,1,0],![11,0,1]⟩,
  ⟨1,![0,1,0],![11,0,7]⟩,
  ⟨1,![2,1,1],![-21,0,-9]⟩,
  ⟨1,![2,1,1],![-21,0,-3]⟩,
  ⟨1,![2,1,1],![-15,0,-9]⟩,
  ⟨1,![2,1,1],![-15,0,-3]⟩,
  ⟨1,![2,1,1],![-15,0,3]⟩,
  ⟨1,![2,1,1],![-9,0,-9]⟩,
  ⟨1,![2,1,1],![-9,0,-3]⟩,
  ⟨1,![2,1,1],![-9,0,3]⟩,
  ⟨1,![2,1,1],![-3,0,-3]⟩,
  ⟨1,![2,1,1],![-3,0,3]⟩,
  ⟨1,![2,1,1],![-3,0,9]⟩,
  ⟨1,![2,1,1],![3,0,-3]⟩,
  ⟨1,![2,1,1],![3,0,3]⟩,
  ⟨1,![2,1,1],![3,0,9]⟩,
  ⟨1,![2,1,1],![9,0,3]⟩,
  ⟨1,![2,1,1],![9,0,9]⟩,
  ⟨2,![0,0,1],![1,5,0]⟩,
  ⟨2,![0,0,1],![1,11,0]⟩,
  ⟨2,![0,0,1],![5,1,0]⟩,
  ⟨2,![0,0,1],![5,7,0]⟩,
  ⟨2,![0,0,1],![7,5,0]⟩,
  ⟨2,![0,0,1],![7,11,0]⟩,
  ⟨2,![0,0,1],![11,1,0]⟩,
  ⟨2,![0,0,1],![11,7,0]⟩]

def chart (l : Fin 120) := atlas[l.val]!
def coordinates (i j k : ℤ) : Fin 3 → ℤ := ![12*i,12*j,12*k]

def lies (c : Chart) (n : ℤ) (x : Fin 3 → ℤ) : Prop :=
  ∀ t, x t=c.velocity t*x c.anchor+c.intercept t*n

lemma anchor_data : ∀ l : Fin 120, (chart l).velocity (chart l).anchor=1 ∧
    (chart l).intercept (chart l).anchor=0 := by decide +kernel

lemma velocity_bounds : ∀ l : Fin 120, ∀ t : Fin 3,
    -2≤(chart l).velocity t ∧ (chart l).velocity t≤2 := by decide +kernel

set_option maxRecDepth 55000 in
set_option maxHeartbeats 8000000 in
theorem param_chart (l : Fin 120) (n i j k : ℤ) :
    onChart n i j k l.val ↔ lies (chart l) n (coordinates i j k) := by
  obtain ⟨l,hl⟩:=l
  interval_cases l
  · change (12*j=(-12)*i+(0)*n ∧ 12*k=(0)*i+(0)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,-1,0] : Fin 3 → ℤ) t*(12*i)+(![0,0,0] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(-12)*i+(0)*n ∧ 12*k=(0)*i+(6)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,-1,0] : Fin 3 → ℤ) t*(12*i)+(![0,0,6] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(-12)*i+(6)*n ∧ 12*k=(0)*i+(0)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,-1,0] : Fin 3 → ℤ) t*(12*i)+(![0,6,0] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(-12)*i+(6)*n ∧ 12*k=(0)*i+(6)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,-1,0] : Fin 3 → ℤ) t*(12*i)+(![0,6,6] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(-12)*i+(12)*n ∧ 12*k=(0)*i+(0)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,-1,0] : Fin 3 → ℤ) t*(12*i)+(![0,12,0] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(-12)*i+(12)*n ∧ 12*k=(0)*i+(6)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,-1,0] : Fin 3 → ℤ) t*(12*i)+(![0,12,6] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(-12)*i+(18)*n ∧ 12*k=(0)*i+(0)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,-1,0] : Fin 3 → ℤ) t*(12*i)+(![0,18,0] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(-12)*i+(18)*n ∧ 12*k=(0)*i+(6)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,-1,0] : Fin 3 → ℤ) t*(12*i)+(![0,18,6] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(0)*i+(0)*n ∧ 12*k=(-12)*i+(0)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,0,-1] : Fin 3 → ℤ) t*(12*i)+(![0,0,0] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(0)*i+(0)*n ∧ 12*k=(-12)*i+(6)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,0,-1] : Fin 3 → ℤ) t*(12*i)+(![0,0,6] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(0)*i+(0)*n ∧ 12*k=(-12)*i+(12)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,0,-1] : Fin 3 → ℤ) t*(12*i)+(![0,0,12] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(0)*i+(0)*n ∧ 12*k=(-12)*i+(18)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,0,-1] : Fin 3 → ℤ) t*(12*i)+(![0,0,18] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(0)*i+(6)*n ∧ 12*k=(-12)*i+(0)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,0,-1] : Fin 3 → ℤ) t*(12*i)+(![0,6,0] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(0)*i+(6)*n ∧ 12*k=(-12)*i+(6)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,0,-1] : Fin 3 → ℤ) t*(12*i)+(![0,6,6] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(0)*i+(6)*n ∧ 12*k=(-12)*i+(12)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,0,-1] : Fin 3 → ℤ) t*(12*i)+(![0,6,12] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(0)*i+(6)*n ∧ 12*k=(-12)*i+(18)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,0,-1] : Fin 3 → ℤ) t*(12*i)+(![0,6,18] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(0)*i+(1)*n ∧ 12*k=(0)*i+(5)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,0,0] : Fin 3 → ℤ) t*(12*i)+(![0,1,5] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(0)*i+(1)*n ∧ 12*k=(0)*i+(11)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,0,0] : Fin 3 → ℤ) t*(12*i)+(![0,1,11] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(0)*i+(5)*n ∧ 12*k=(0)*i+(1)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,0,0] : Fin 3 → ℤ) t*(12*i)+(![0,5,1] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(0)*i+(5)*n ∧ 12*k=(0)*i+(7)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,0,0] : Fin 3 → ℤ) t*(12*i)+(![0,5,7] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(0)*i+(7)*n ∧ 12*k=(0)*i+(5)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,0,0] : Fin 3 → ℤ) t*(12*i)+(![0,7,5] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(0)*i+(7)*n ∧ 12*k=(0)*i+(11)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,0,0] : Fin 3 → ℤ) t*(12*i)+(![0,7,11] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(0)*i+(11)*n ∧ 12*k=(0)*i+(1)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,0,0] : Fin 3 → ℤ) t*(12*i)+(![0,11,1] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(0)*i+(11)*n ∧ 12*k=(0)*i+(7)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,0,0] : Fin 3 → ℤ) t*(12*i)+(![0,11,7] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(12)*i+(-10)*n ∧ 12*k=(12)*i+(-8)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,1,1] : Fin 3 → ℤ) t*(12*i)+(![0,-10,-8] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(12)*i+(-10)*n ∧ 12*k=(12)*i+(-2)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,1,1] : Fin 3 → ℤ) t*(12*i)+(![0,-10,-2] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(12)*i+(-8)*n ∧ 12*k=(12)*i+(-10)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,1,1] : Fin 3 → ℤ) t*(12*i)+(![0,-8,-10] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(12)*i+(-8)*n ∧ 12*k=(12)*i+(-4)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,1,1] : Fin 3 → ℤ) t*(12*i)+(![0,-8,-4] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(12)*i+(-8)*n ∧ 12*k=(12)*i+(2)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,1,1] : Fin 3 → ℤ) t*(12*i)+(![0,-8,2] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(12)*i+(-4)*n ∧ 12*k=(12)*i+(-8)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,1,1] : Fin 3 → ℤ) t*(12*i)+(![0,-4,-8] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(12)*i+(-4)*n ∧ 12*k=(12)*i+(-2)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,1,1] : Fin 3 → ℤ) t*(12*i)+(![0,-4,-2] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(12)*i+(-4)*n ∧ 12*k=(12)*i+(4)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,1,1] : Fin 3 → ℤ) t*(12*i)+(![0,-4,4] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(12)*i+(-2)*n ∧ 12*k=(12)*i+(-10)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,1,1] : Fin 3 → ℤ) t*(12*i)+(![0,-2,-10] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(12)*i+(-2)*n ∧ 12*k=(12)*i+(-4)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,1,1] : Fin 3 → ℤ) t*(12*i)+(![0,-2,-4] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(12)*i+(-2)*n ∧ 12*k=(12)*i+(2)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,1,1] : Fin 3 → ℤ) t*(12*i)+(![0,-2,2] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(12)*i+(-2)*n ∧ 12*k=(12)*i+(8)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,1,1] : Fin 3 → ℤ) t*(12*i)+(![0,-2,8] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(12)*i+(2)*n ∧ 12*k=(12)*i+(-8)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,1,1] : Fin 3 → ℤ) t*(12*i)+(![0,2,-8] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(12)*i+(2)*n ∧ 12*k=(12)*i+(-2)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,1,1] : Fin 3 → ℤ) t*(12*i)+(![0,2,-2] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(12)*i+(2)*n ∧ 12*k=(12)*i+(4)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,1,1] : Fin 3 → ℤ) t*(12*i)+(![0,2,4] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(12)*i+(2)*n ∧ 12*k=(12)*i+(10)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,1,1] : Fin 3 → ℤ) t*(12*i)+(![0,2,10] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(12)*i+(4)*n ∧ 12*k=(12)*i+(-4)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,1,1] : Fin 3 → ℤ) t*(12*i)+(![0,4,-4] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(12)*i+(4)*n ∧ 12*k=(12)*i+(2)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,1,1] : Fin 3 → ℤ) t*(12*i)+(![0,4,2] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(12)*i+(4)*n ∧ 12*k=(12)*i+(8)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,1,1] : Fin 3 → ℤ) t*(12*i)+(![0,4,8] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(12)*i+(8)*n ∧ 12*k=(12)*i+(-2)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,1,1] : Fin 3 → ℤ) t*(12*i)+(![0,8,-2] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(12)*i+(8)*n ∧ 12*k=(12)*i+(4)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,1,1] : Fin 3 → ℤ) t*(12*i)+(![0,8,4] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(12)*i+(8)*n ∧ 12*k=(12)*i+(10)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,1,1] : Fin 3 → ℤ) t*(12*i)+(![0,8,10] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(12)*i+(10)*n ∧ 12*k=(12)*i+(2)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,1,1] : Fin 3 → ℤ) t*(12*i)+(![0,10,2] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(12)*i+(10)*n ∧ 12*k=(12)*i+(8)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,1,1] : Fin 3 → ℤ) t*(12*i)+(![0,10,8] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(12)*i+(-9)*n ∧ 12*k=(24)*i+(-21)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,1,2] : Fin 3 → ℤ) t*(12*i)+(![0,-9,-21] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(12)*i+(-9)*n ∧ 12*k=(24)*i+(-15)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,1,2] : Fin 3 → ℤ) t*(12*i)+(![0,-9,-15] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(12)*i+(-9)*n ∧ 12*k=(24)*i+(-9)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,1,2] : Fin 3 → ℤ) t*(12*i)+(![0,-9,-9] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(12)*i+(-3)*n ∧ 12*k=(24)*i+(-21)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,1,2] : Fin 3 → ℤ) t*(12*i)+(![0,-3,-21] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(12)*i+(-3)*n ∧ 12*k=(24)*i+(-15)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,1,2] : Fin 3 → ℤ) t*(12*i)+(![0,-3,-15] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(12)*i+(-3)*n ∧ 12*k=(24)*i+(-9)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,1,2] : Fin 3 → ℤ) t*(12*i)+(![0,-3,-9] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(12)*i+(-3)*n ∧ 12*k=(24)*i+(-3)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,1,2] : Fin 3 → ℤ) t*(12*i)+(![0,-3,-3] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(12)*i+(-3)*n ∧ 12*k=(24)*i+(3)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,1,2] : Fin 3 → ℤ) t*(12*i)+(![0,-3,3] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(12)*i+(3)*n ∧ 12*k=(24)*i+(-15)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,1,2] : Fin 3 → ℤ) t*(12*i)+(![0,3,-15] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(12)*i+(3)*n ∧ 12*k=(24)*i+(-9)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,1,2] : Fin 3 → ℤ) t*(12*i)+(![0,3,-9] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(12)*i+(3)*n ∧ 12*k=(24)*i+(-3)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,1,2] : Fin 3 → ℤ) t*(12*i)+(![0,3,-3] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(12)*i+(3)*n ∧ 12*k=(24)*i+(3)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,1,2] : Fin 3 → ℤ) t*(12*i)+(![0,3,3] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(12)*i+(3)*n ∧ 12*k=(24)*i+(9)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,1,2] : Fin 3 → ℤ) t*(12*i)+(![0,3,9] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(12)*i+(9)*n ∧ 12*k=(24)*i+(-3)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,1,2] : Fin 3 → ℤ) t*(12*i)+(![0,9,-3] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(12)*i+(9)*n ∧ 12*k=(24)*i+(3)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,1,2] : Fin 3 → ℤ) t*(12*i)+(![0,9,3] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(12)*i+(9)*n ∧ 12*k=(24)*i+(9)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,1,2] : Fin 3 → ℤ) t*(12*i)+(![0,9,9] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(24)*i+(-21)*n ∧ 12*k=(12)*i+(-9)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,2,1] : Fin 3 → ℤ) t*(12*i)+(![0,-21,-9] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(24)*i+(-21)*n ∧ 12*k=(12)*i+(-3)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,2,1] : Fin 3 → ℤ) t*(12*i)+(![0,-21,-3] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(24)*i+(-15)*n ∧ 12*k=(12)*i+(-9)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,2,1] : Fin 3 → ℤ) t*(12*i)+(![0,-15,-9] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(24)*i+(-15)*n ∧ 12*k=(12)*i+(-3)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,2,1] : Fin 3 → ℤ) t*(12*i)+(![0,-15,-3] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(24)*i+(-15)*n ∧ 12*k=(12)*i+(3)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,2,1] : Fin 3 → ℤ) t*(12*i)+(![0,-15,3] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(24)*i+(-9)*n ∧ 12*k=(12)*i+(-9)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,2,1] : Fin 3 → ℤ) t*(12*i)+(![0,-9,-9] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(24)*i+(-9)*n ∧ 12*k=(12)*i+(-3)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,2,1] : Fin 3 → ℤ) t*(12*i)+(![0,-9,-3] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(24)*i+(-9)*n ∧ 12*k=(12)*i+(3)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,2,1] : Fin 3 → ℤ) t*(12*i)+(![0,-9,3] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(24)*i+(-3)*n ∧ 12*k=(12)*i+(-3)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,2,1] : Fin 3 → ℤ) t*(12*i)+(![0,-3,-3] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(24)*i+(-3)*n ∧ 12*k=(12)*i+(3)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,2,1] : Fin 3 → ℤ) t*(12*i)+(![0,-3,3] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(24)*i+(-3)*n ∧ 12*k=(12)*i+(9)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,2,1] : Fin 3 → ℤ) t*(12*i)+(![0,-3,9] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(24)*i+(3)*n ∧ 12*k=(12)*i+(-3)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,2,1] : Fin 3 → ℤ) t*(12*i)+(![0,3,-3] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(24)*i+(3)*n ∧ 12*k=(12)*i+(3)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,2,1] : Fin 3 → ℤ) t*(12*i)+(![0,3,3] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(24)*i+(3)*n ∧ 12*k=(12)*i+(9)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,2,1] : Fin 3 → ℤ) t*(12*i)+(![0,3,9] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(24)*i+(9)*n ∧ 12*k=(12)*i+(3)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,2,1] : Fin 3 → ℤ) t*(12*i)+(![0,9,3] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*j=(24)*i+(9)*n ∧ 12*k=(12)*i+(9)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![1,2,1] : Fin 3 → ℤ) t*(12*i)+(![0,9,9] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*i=(0)*j+(0)*n ∧ 12*k=(-12)*j+(0)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![0,1,-1] : Fin 3 → ℤ) t*(12*j)+(![0,0,0] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*i=(0)*j+(0)*n ∧ 12*k=(-12)*j+(6)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![0,1,-1] : Fin 3 → ℤ) t*(12*j)+(![0,0,6] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*i=(0)*j+(0)*n ∧ 12*k=(-12)*j+(12)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![0,1,-1] : Fin 3 → ℤ) t*(12*j)+(![0,0,12] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*i=(0)*j+(0)*n ∧ 12*k=(-12)*j+(18)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![0,1,-1] : Fin 3 → ℤ) t*(12*j)+(![0,0,18] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*i=(0)*j+(6)*n ∧ 12*k=(-12)*j+(0)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![0,1,-1] : Fin 3 → ℤ) t*(12*j)+(![6,0,0] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*i=(0)*j+(6)*n ∧ 12*k=(-12)*j+(6)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![0,1,-1] : Fin 3 → ℤ) t*(12*j)+(![6,0,6] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*i=(0)*j+(6)*n ∧ 12*k=(-12)*j+(12)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![0,1,-1] : Fin 3 → ℤ) t*(12*j)+(![6,0,12] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*i=(0)*j+(6)*n ∧ 12*k=(-12)*j+(18)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![0,1,-1] : Fin 3 → ℤ) t*(12*j)+(![6,0,18] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*i=(0)*j+(1)*n ∧ 12*k=(0)*j+(5)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![0,1,0] : Fin 3 → ℤ) t*(12*j)+(![1,0,5] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*i=(0)*j+(1)*n ∧ 12*k=(0)*j+(11)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![0,1,0] : Fin 3 → ℤ) t*(12*j)+(![1,0,11] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*i=(0)*j+(5)*n ∧ 12*k=(0)*j+(1)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![0,1,0] : Fin 3 → ℤ) t*(12*j)+(![5,0,1] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*i=(0)*j+(5)*n ∧ 12*k=(0)*j+(7)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![0,1,0] : Fin 3 → ℤ) t*(12*j)+(![5,0,7] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*i=(0)*j+(7)*n ∧ 12*k=(0)*j+(5)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![0,1,0] : Fin 3 → ℤ) t*(12*j)+(![7,0,5] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*i=(0)*j+(7)*n ∧ 12*k=(0)*j+(11)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![0,1,0] : Fin 3 → ℤ) t*(12*j)+(![7,0,11] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*i=(0)*j+(11)*n ∧ 12*k=(0)*j+(1)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![0,1,0] : Fin 3 → ℤ) t*(12*j)+(![11,0,1] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*i=(0)*j+(11)*n ∧ 12*k=(0)*j+(7)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![0,1,0] : Fin 3 → ℤ) t*(12*j)+(![11,0,7] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*i=(24)*j+(-21)*n ∧ 12*k=(12)*j+(-9)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![2,1,1] : Fin 3 → ℤ) t*(12*j)+(![-21,0,-9] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*i=(24)*j+(-21)*n ∧ 12*k=(12)*j+(-3)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![2,1,1] : Fin 3 → ℤ) t*(12*j)+(![-21,0,-3] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*i=(24)*j+(-15)*n ∧ 12*k=(12)*j+(-9)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![2,1,1] : Fin 3 → ℤ) t*(12*j)+(![-15,0,-9] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*i=(24)*j+(-15)*n ∧ 12*k=(12)*j+(-3)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![2,1,1] : Fin 3 → ℤ) t*(12*j)+(![-15,0,-3] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*i=(24)*j+(-15)*n ∧ 12*k=(12)*j+(3)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![2,1,1] : Fin 3 → ℤ) t*(12*j)+(![-15,0,3] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*i=(24)*j+(-9)*n ∧ 12*k=(12)*j+(-9)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![2,1,1] : Fin 3 → ℤ) t*(12*j)+(![-9,0,-9] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*i=(24)*j+(-9)*n ∧ 12*k=(12)*j+(-3)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![2,1,1] : Fin 3 → ℤ) t*(12*j)+(![-9,0,-3] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*i=(24)*j+(-9)*n ∧ 12*k=(12)*j+(3)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![2,1,1] : Fin 3 → ℤ) t*(12*j)+(![-9,0,3] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*i=(24)*j+(-3)*n ∧ 12*k=(12)*j+(-3)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![2,1,1] : Fin 3 → ℤ) t*(12*j)+(![-3,0,-3] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*i=(24)*j+(-3)*n ∧ 12*k=(12)*j+(3)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![2,1,1] : Fin 3 → ℤ) t*(12*j)+(![-3,0,3] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*i=(24)*j+(-3)*n ∧ 12*k=(12)*j+(9)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![2,1,1] : Fin 3 → ℤ) t*(12*j)+(![-3,0,9] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*i=(24)*j+(3)*n ∧ 12*k=(12)*j+(-3)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![2,1,1] : Fin 3 → ℤ) t*(12*j)+(![3,0,-3] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*i=(24)*j+(3)*n ∧ 12*k=(12)*j+(3)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![2,1,1] : Fin 3 → ℤ) t*(12*j)+(![3,0,3] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*i=(24)*j+(3)*n ∧ 12*k=(12)*j+(9)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![2,1,1] : Fin 3 → ℤ) t*(12*j)+(![3,0,9] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*i=(24)*j+(9)*n ∧ 12*k=(12)*j+(3)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![2,1,1] : Fin 3 → ℤ) t*(12*j)+(![9,0,3] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*i=(24)*j+(9)*n ∧ 12*k=(12)*j+(9)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![2,1,1] : Fin 3 → ℤ) t*(12*j)+(![9,0,9] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*i=(0)*k+(1)*n ∧ 12*j=(0)*k+(5)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![0,0,1] : Fin 3 → ℤ) t*(12*k)+(![1,5,0] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*i=(0)*k+(1)*n ∧ 12*j=(0)*k+(11)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![0,0,1] : Fin 3 → ℤ) t*(12*k)+(![1,11,0] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*i=(0)*k+(5)*n ∧ 12*j=(0)*k+(1)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![0,0,1] : Fin 3 → ℤ) t*(12*k)+(![5,1,0] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*i=(0)*k+(5)*n ∧ 12*j=(0)*k+(7)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![0,0,1] : Fin 3 → ℤ) t*(12*k)+(![5,7,0] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*i=(0)*k+(7)*n ∧ 12*j=(0)*k+(5)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![0,0,1] : Fin 3 → ℤ) t*(12*k)+(![7,5,0] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*i=(0)*k+(7)*n ∧ 12*j=(0)*k+(11)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![0,0,1] : Fin 3 → ℤ) t*(12*k)+(![7,11,0] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*i=(0)*k+(11)*n ∧ 12*j=(0)*k+(1)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![0,0,1] : Fin 3 → ℤ) t*(12*k)+(![11,1,0] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
  · change (12*i=(0)*k+(11)*n ∧ 12*j=(0)*k+(7)*n) ↔ ∀ t : Fin 3, coordinates i j k t=(![0,0,1] : Fin 3 → ℤ) t*(12*k)+(![11,7,0] : Fin 3 → ℤ) t*n
    simp [Fin.forall_fin_succ,coordinates,Matrix.cons_val_succ] <;> omega
end ThreeRays.Charts


namespace ThreeRays.Charts.Small

def integralCut (a b : ℤ) : Prop := a=0 ∨ a∣24*b
instance (a b : ℤ) : Decidable (integralCut a b) := by unfold integralCut;infer_instance

def chartCut (l p : Fin 120) (t : Fin 3) : Prop :=
  let c:=chart l
  let q:=chart p
  integralCut (12*(c.velocity t-q.velocity t*c.velocity q.anchor))
    (c.intercept t-q.velocity t*c.intercept q.anchor-q.intercept t)
instance (l p : Fin 120) (t : Fin 3) : Decidable (chartCut l p t) := by unfold chartCut;infer_instance

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 32000 in
theorem chart_cuts : ∀ l p t, chartCut l p t := by decide +kernel

def pairCut (l : Fin 120) (s v : Fin 3) : Prop :=
  let c:=chart l
  let A:=12*(c.velocity v-c.velocity s)
  integralCut A (c.intercept v-c.intercept s+(4*v.val-4*(s.val:ℤ))) ∧ integralCut A 6
instance (l : Fin 120) (s v : Fin 3) : Decidable (pairCut l s v) := by unfold pairCut;infer_instance

theorem pair_cuts : ∀ l s v, pairCut l s v := by decide +kernel

end ThreeRays.Charts.Small


namespace ThreeRays

/-- A denominator-sixty point of the ray-index torus has a unique integer
coordinate in the range 0,...,59. -/
def grid60 {n : ℕ} (i : Fin n) : Fin 60 :=
  ⟨60*i.val/n, by
    have h:=i.isLt
    exact (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)⟩

theorem grid_exact {n : ℕ} (i : Fin n) (h : n∣60*i.val) :
    (grid60 i).val*n=60*i.val := Nat.div_mul_cancel h

theorem radial_grid {n : ℕ} (hn : 0<n) (i : Fin n) (h : n∣60*i.val) :
    radial i=ThreeRays.Model.turn (grid60 i).val 30 := by
  have e:=grid_exact i h
  have eq : (((grid60 i).val:ℕ):ℝ)*n=60*(i.val:ℝ) := by exact_mod_cast e
  have ne:(n:ℝ)≠0:=by exact_mod_cast hn.ne'
  open ThreeRays.Model in
  rw [radial,pow_two,←turn_add]
  unfold ThreeRays.Model.turn
  have ratio : (2*Real.pi*((i.val:ℝ)+i.val)/n) = 2*Real.pi*((grid60 i).val:ℝ)/30 := by
    field_simp
    linear_combination -eq
  simp only [Nat.cast_add]
  rw [ratio]
  norm_num

end ThreeRays


namespace ThreeRays.AngularGrid
open Polynomial ThreeRays.Model

abbrev fieldOrder := 65521
abbrev F := ZMod fieldOrder
abbrev g : F := 14778
noncomputable abbrev z : ℂ := turn 1 30

lemma gen_complex : IsPrimitiveRoot z 30 := turn_primitive (by decide)

instance primeField : Fact (Nat.Prime fieldOrder) := ⟨by norm_num [fieldOrder]⟩

lemma gen_finite : IsPrimitiveRoot g 30 := by
  apply IsPrimitiveRoot.mk_of_lt g (by decide) (by decide +kernel)
  have h : ∀ r : Fin 30, r.val≠0 → g^r.val≠1 := by decide +kernel
  intro r hr lt
  exact h ⟨r,lt⟩ hr.ne'

/-- An integral polynomial relation at the primitive complex root survives
specialization at the chosen primitive root in the finite field. -/
theorem specialize (p : ℤ[X]) (h : aeval z p=0) : aeval g p=0 := by
  have d:=minpoly.isIntegrallyClosed_dvd (gen_complex.isIntegral (by decide)) h
  rw [←cyclotomic_eq_minpoly gen_complex (by decide)] at d
  obtain ⟨q,eq⟩:=d
  rw [eq,map_mul]
  suffices aeval g (cyclotomic 30 ℤ)=0 by simp [this]
  rw [aeval_def,eval₂_eq_eval_map,map_cyclotomic]
  letI : NeZero (30 : F) := ⟨by decide +kernel⟩
  exact (isRoot_cyclotomic_iff).2 gen_finite

def six {K : Type*} [CommRing K] (x : K) (a b c : ℕ) : Prop :=
  x^a+x^b+x^c=x^a*x^b+x^b*x^c+x^c*x^a

theorem six_specialize (a b c : ℕ) (h : six z a b c) : six g a b c := by
  let p : ℤ[X] := X^a+X^b+X^c-(X^a*X^b+X^b*X^c+X^c*X^a)
  have hz : aeval z p=0 := by simpa [p,sub_eq_zero,six] using h
  have hf:=specialize p hz
  simpa [p,sub_eq_zero,six] using hf

lemma phi_zero : z^8+z^7-z^5-z^4-z^3+z+1=0 := by
  have p:=gen_complex
  have nz (k : ℕ) (hk : 0<2*k) (lt : 2*k<30) : z^k+1≠0 := by
    intro h
    apply p.pow_ne_one_of_pos_of_lt hk.ne' lt
    rw [Nat.mul_comm,pow_mul,show z^k=(-1:ℂ) by linear_combination h]
    norm_num
  have hs : (z^15-1)*(z^15+1)=0 := by linear_combination p.pow_eq_one
  have h15: z^15+1=0 := (mul_eq_zero.mp hs).resolve_left (sub_ne_zero.mpr (p.pow_ne_one_of_pos_of_lt (by decide) (by decide)))
  apply (mul_eq_zero.mp (show ((z^5+1)*(z^3+1))*(z^8+z^7-z^5-z^4-z^3+z+1)=0 by
    linear_combination (z+1)*h15)).resolve_left
  exact mul_ne_zero (nz 5 (by decide) (by decide)) (nz 3 (by decide) (by decide))

end ThreeRays.AngularGrid


namespace ThreeRays.AngularGrid
abbrev V := Fin 8 → ℤ

/-- Reduced coefficients of X^r modulo the thirtieth cyclotomic polynomial. -/
def coeff (r : ℕ) (k : Fin 8) : ℤ :=
  let tab : Array (Array ℤ) := #[
    #[1,0,0,0,0,0,0,0],
    #[0,1,0,0,0,0,0,0],
    #[0,0,1,0,0,0,0,0],
    #[0,0,0,1,0,0,0,0],
    #[0,0,0,0,1,0,0,0],
    #[0,0,0,0,0,1,0,0],
    #[0,0,0,0,0,0,1,0],
    #[0,0,0,0,0,0,0,1],
    #[-1,-1,0,1,1,1,0,-1],
    #[1,0,-1,-1,0,0,1,1],
    #[-1,0,0,0,0,1,0,0],
    #[0,-1,0,0,0,0,1,0],
    #[0,0,-1,0,0,0,0,1],
    #[-1,-1,0,0,1,1,0,-1],
    #[1,0,-1,-1,-1,0,1,1],
    #[-1,0,0,0,0,0,0,0],
    #[0,-1,0,0,0,0,0,0],
    #[0,0,-1,0,0,0,0,0],
    #[0,0,0,-1,0,0,0,0],
    #[0,0,0,0,-1,0,0,0],
    #[0,0,0,0,0,-1,0,0],
    #[0,0,0,0,0,0,-1,0],
    #[0,0,0,0,0,0,0,-1],
    #[1,1,0,-1,-1,-1,0,1],
    #[-1,0,1,1,0,0,-1,-1],
    #[1,0,0,0,0,-1,0,0],
    #[0,1,0,0,0,0,-1,0],
    #[0,0,1,0,0,0,0,-1],
    #[1,1,0,0,-1,-1,0,1],
    #[-1,0,1,1,1,0,-1,-1]]
  let entry:=tab[r%30]!
  entry[k.val]!

def shift (v : V) : V :=
  ![-v 7,v 0-v 7,v 1,v 2+v 7,v 3+v 7,v 4+v 7,v 5,v 6-v 7]

noncomputable def value (v : V) : ℂ :=
  (v 0:ℂ)+(v 1:ℂ)*z+(v 2:ℂ)*z^2+(v 3:ℂ)*z^3+(v 4:ℂ)*z^4+(v 5:ℂ)*z^5+(v 6:ℂ)*z^6+(v 7:ℂ)*z^7

lemma value_shift (v : V) : value (shift v)=value v*z := by
  simp [value,shift,Matrix.cons_val_succ]
  push_cast
  linear_combination -(v 7:ℂ)*phi_zero

lemma value_add (v w : V) : value (v+w)=value v+value w := by
  simp [value,Pi.add_apply]
  ring

lemma coeff_mod (r : ℕ) : coeff (r%30)=coeff r := by
  funext k
  simp [coeff,Nat.mod_mod]

lemma shift_coeff (r : ℕ) : shift (coeff r) = coeff (r+1) := by
  have finite : ∀ i : Fin 30, ∀ k : Fin 8, shift (coeff i.val) k=coeff (i.val+1) k := by decide +kernel
  have e:=funext (finite ⟨r%30,Nat.mod_lt r (by decide)⟩)
  change shift (coeff (r%30))=coeff (r%30+1) at e
  rw [coeff_mod] at e
  rw [e,←coeff_mod (r%30+1),←coeff_mod (r+1)]
  congr 1
  omega

lemma pow_value (r : ℕ) : z^r=value (coeff r) := by
  induction r with
  | zero => norm_num [value,coeff]
  | succ r ih => rw [pow_succ,ih,←shift_coeff,value_shift]

end ThreeRays.AngularGrid


namespace ThreeRays
open ThreeRays.Model

def gridDirections (a b c : Fin 60) : Prop :=
  Roots.sumEquation (turn a.val 30) (turn b.val 30) (turn c.val 30)

/-- Concurrency on arbitrary n is characterized by linear congruences and one
fixed grid of directions, independent of n. -/
theorem concurrency_iff_grid {n : ℕ} (hn : 0<n) (i j k : Fin n) :
    determinant (0,i) (1,j) (2,k)=0 ↔
    liftIndices n (24*i.val) (24*j.val) (24*k.val) ∨
    (n∣60*i.val ∧ n∣60*j.val ∧ n∣60*k.val ∧ gridDirections (grid60 i) (grid60 j) (grid60 k)) := by
  have equiv : parameter n (radial i) (radial j) (radial k) ↔ liftIndices n (24*i.val) (24*j.val) (24*k.val) := by
    rw [radial_sector hn i,radial_sector hn j,radial_sector hn k]
    exact angular_parameters hn _ _ _
  constructor
  · intro h
    rcases classified_directions hn i j k h with e | ⟨a,b,c⟩
    · exact Or.inl (equiv.1 (parameterized hn (radial_unit i) e))
    · right
      refine ⟨a,b,c,?_⟩
      rw [gridDirections,←radial_grid hn i a,←radial_grid hn j b,←radial_grid hn k c]
      exact (six_root_criterion i j k).1 h
  · intro h
    apply (six_root_criterion i j k).2
    rcases h with e | ⟨a,b,c,e⟩
    · exact parameter_equation hn (equiv.2 e)
    · change Roots.sumEquation _ _ _
      rwa [radial_grid hn i a,radial_grid hn j b,radial_grid hn k c]

end ThreeRays


namespace ThreeRays.AngularGrid

def fieldPower (i : Fin 30) : F :=
  ((#[1,14778,7791,15001,27235,48848,30887,28800,47505,36896,48847,16109,21009,32504,9661,65520,50743,57730,50520,38286,16673,34634,36721,18016,28625,16674,49412,44512,33017,55860] : Array ℕ)[i.val]! : ℕ)

lemma field_powers : ∀ i : Fin 30, g^i.val=fieldPower i := by decide +kernel

def gridTest (a b c : Fin 30) : Bool :=
  let x:=fieldPower a
  let y:=fieldPower b
  let w:=fieldPower c
  decide (x+y+w=x*y+y*w+w*x)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
lemma test_coefficients : ∀ a b c : Fin 30, gridTest a b c=true → ∀ k : Fin 8,
    coeff a.val k+coeff b.val k+coeff c.val k=
      coeff (a.val+b.val) k+coeff (b.val+c.val) k+coeff (c.val+a.val) k := by decide +kernel

theorem test_iff (a b c : Fin 30) : gridTest a b c=true ↔ six z a.val b.val c.val := by
  constructor
  · intro h
    have eq : coeff a.val+coeff b.val+coeff c.val =
        coeff (a.val+b.val)+coeff (b.val+c.val)+coeff (c.val+a.val) :=
      funext (test_coefficients a b c h)
    unfold six
    rw [←pow_add,←pow_add,←pow_add]
    simp only [pow_value]
    simpa only [value_add] using congrArg value eq
  · intro h
    have hg:=six_specialize _ _ _ h
    simpa [gridTest,←field_powers,six] using hg

def residue (r : ℕ) : Fin 30 := ⟨r%30,Nat.mod_lt _ (by decide)⟩

lemma reduce_turn (a : ℕ) : ThreeRays.Model.turn a 30=z^(residue a).val := by
  rw [←powers_of_turn]
  change z^a=z^(a%30)
  conv_lhs => rw [←Nat.mod_add_div a 30,pow_add,pow_mul,gen_complex.pow_eq_one,one_pow,mul_one]

theorem grid_directions_iff (a b c : Fin 60) :
    ThreeRays.gridDirections a b c ↔ gridTest (residue a.val) (residue b.val) (residue c.val)=true := by
  rw [test_iff]
  unfold ThreeRays.gridDirections Roots.sumEquation six
  rw [reduce_turn a.val,reduce_turn b.val,reduce_turn c.val]

end ThreeRays.AngularGrid


namespace ThreeRays.AngularGrid
open PairCount

def hit (n s i v j : ℕ) : Prop :=
  let a : ℤ := 4*(n:ℤ)*s+12*i
  let b : ℤ := 4*(n:ℤ)*v+12*j
  let c : ℤ := 4*(n:ℤ)*s+(if v=(s+1)%3 then 5 else 7)*(n:ℤ)
  active n i ∧ active n j ∧ angSign n (b-a)≠0 ∧ angSign n (a-c)=angSign n (b-a) ∧
    angSign n (b-c)=angSign n (b-a)

def proper (n i j k : ℕ) : Prop := hit n 0 i 1 j ∧ hit n 0 i 2 k ∧ hit n 1 j 2 k
instance (n s i v j : ℕ) : Decidable (hit n s i v j) := by unfold hit active; infer_instance
instance (n i j k : ℕ) : Decidable (proper n i j k) := by unfold proper; infer_instance
instance (n a b c : ℕ) : Decidable (liftIndices n a b c) := by unfold liftIndices eqAngle; infer_instance

lemma rescale_sign (m n t : ℤ) (hm : 0 < m) :
    angSign (m*n) (m*t)=angSign n t := by
  simp only [angSign,show 12*(m*n)=m*(12*n) by ring,show 6*(m*n)=m*(6*n) by ring,
    Int.mul_emod_mul_of_pos _ _ hm,mul_eq_zero,ne_of_gt hm,false_or,
    mul_right_inj' hm.ne',mul_lt_mul_iff_right₀ hm]

lemma rescale_hit (m n s i v j : ℕ) (hm : 0 < m) :
    hit (m*n) s (m*i) v (m*j) ↔ hit n s i v j := by
  have hz : (0:ℤ) < m := by exact_mod_cast hm
  have flag (t : ℕ) : active (m*n) (m*t) ↔ active n t := by
    unfold active
    rw [show 12*(m*t)=m*(12*t) by ring,show 5*(m*n)=m*(5*n) by ring,show 7*(m*n)=m*(7*n) by ring]
    simp [hm.ne']
  unfold hit
  rw [flag,flag]
  push_cast
  generalize (if v=(s+1)%3 then (5:ℤ) else 7)=u
  have ang (a b : ℤ) : angSign ((m:ℤ)*n) (m*a-m*b)=angSign n (a-b) := by
    rw [←mul_sub,rescale_sign _ _ _ hz]
  rw [show 4*((m:ℤ)*n)*v+12*(m*j)=m*(4*(n:ℤ)*v+12*j) by ring,
    show 4*((m:ℤ)*n)*s+12*(m*i)=m*(4*(n:ℤ)*s+12*i) by ring,
    show 4*((m:ℤ)*n)*s+u*(m*n)=m*(4*(n:ℤ)*s+u*n) by ring]
  simp only [ang]

lemma rescale_proper (m n i j k : ℕ) (hm : 0 < m) :
    proper (m*n) (m*i) (m*j) (m*k) ↔ proper n i j k := by
  simp only [proper,rescale_hit _ _ _ _ _ _ hm]

lemma rescale_parameter (m n a b c : ℕ) (hm : 0 < m) :
    liftIndices (m*n) (m*a) (m*b) (m*c) ↔ liftIndices n a b c := by
  have E (x y : ℕ) : eqAngle (m*n) (m*x) (m*y) ↔ eqAngle n x y := by
    unfold eqAngle
    rw [show 12*(m*n)=m*(12*n) by ring,Nat.mul_mod_mul_left,Nat.mul_mod_mul_left,Nat.mul_right_inj hm.ne']
  simp only [liftIndices,show 6*(m*n)=m*(6*n) by ring,show 4*(m*n)=m*(4*n) by ring,
    show 8*(m*n)=m*(8*n) by ring,show 2*(m*n)=m*(2*n) by ring,show 10*(m*n)=m*(10*n) by ring,
    ←Nat.mul_add,E,show ∀ t, eqAngle (m*n) (m*t) 0 ↔ eqAngle n t 0 by intro t; simpa using E t 0]

end ThreeRays.AngularGrid


namespace ThreeRays.Charts.Small
open PairCount

/-- Matching comparisons with every integer angular cut preserve the signs
used by the ray intersection predicate. -/
theorem sign_cuts {n m z w : ℤ} (hn : 0<n) (hm : 0 < m)
    (cuts : ∀ k : ℤ, 6∣k → (z<k*n ↔ w<k*m) ∧ (z=k*n ↔ w=k*m)) :
    angSign n z=angSign m w := by
  let q:=z/(12*n)
  have base:=Int.emod_add_ediv_mul z (12*n)
  have lo:=Int.emod_nonneg z (show 12*n≠0 by omega)
  have hi:=Int.emod_lt_of_pos z (show 0<12*n by omega)
  have eq : z%(12*n)=z-(12*q)*n := by dsimp [q];linear_combination base
  rw [eq] at lo hi
  have lower : (12*q)*m≤w := by
    apply le_of_not_gt
    intro h
    have h':=(cuts (12*q) (by omega)).1.2 h
    omega
  have upper : w<(12*q+12)*m := (cuts (12*q+12) (by omega)).1.1 (by nlinarith)
  have yw : w%(12*m)=w-(12*q)*m := by
    have r : (w-q*(12*m))%(12*m)=w%(12*m) := by simp
    rw [←r,Int.emod_eq_of_lt (by nlinarith) (by nlinarith)]
    ring
  have bottom: (z-(12*q)*n=0 ↔ w-(12*q)*m=0) := by simpa only [sub_eq_zero] using (cuts (12*q) (by omega)).2
  have mid0 :(z-(12*q)*n=6*n ↔ w-(12*q)*m=6*m) := by
    have h:=(cuts (12*q+6) (by omega)).2
    simp only [add_mul] at h
    omega
  have mid :(z-(12*q)*n<6*n ↔ w-(12*q)*m<6*m) := by
    have h:=(cuts (12*q+6) (by omega)).1
    simp only [add_mul] at h
    omega
  simp only [angSign,eq,yw,bottom,mid0,mid]

theorem sign_phase (n u a b : ℤ) (hn : 0<n) (ad : ∀ k : ℤ, 6∣k → integralCut a (b-k)) :
    angSign n (a*u+b*n)=angSign (2*density) (a*phase n u+b*(2*density)) := by
  apply sign_cuts hn (by decide)
  intro k hk
  have h:=affine_phase n u a (b-k) hn (ad k hk)
  rw [sub_mul,←add_sub_assoc,sub_mul,←add_sub_assoc,sub_neg,sub_neg,sub_eq_zero,sub_eq_zero] at h
  exact h

end ThreeRays.Charts.Small


namespace ThreeRays.Charts
open PairCount

def density : ℤ := 720
def phase (n u : ℤ) : ℤ :=
  let X:=density*u
  2*(X/n)+(if X%n=0 then 0 else 1)

/-- The half-step sample identifies both open intervals and their endpoints
for every rational cut with denominator 720. -/
lemma phase_cut (n u k : ℤ) (hn : 0<n) :
    (density*u<k*n ↔ phase n u<2*k) ∧ (density*u=k*n ↔ phase n u=2*k) := by
  let X:=density*u
  have hl:=Int.emod_nonneg X hn.ne'
  have hu:=Int.emod_lt_of_pos X hn
  have d:=Int.emod_add_ediv_mul X n
  change (X<k*n ↔ 2*(X/n)+(if X%n=0 then 0 else 1)<2*k) ∧
    (X=k*n ↔ 2*(X/n)+(if X%n=0 then 0 else 1)=2*k)
  have lt : X<k*n ↔ X/n<k := (Int.ediv_lt_iff_lt_mul hn).symm
  have eq : X=k*n ↔ X/n=k ∧ X%n=0 := by
    constructor
    · intro h
      simp [h,Int.mul_ediv_cancel _ hn.ne']
    · rintro ⟨e,r⟩
      rw [e,r,zero_add] at d
      exact d.symm
  rw [lt,eq]
  split_ifs <;> omega

/-- The sign and the zero set of an affine expression persist at the sampled
point whenever the slope's absolute value divides the subdivision density. -/
theorem affine_phase (n u a b : ℤ) (hn : 0<n) (hd : a=0 ∨ a∣density) :
    (a*u+b*n<0 ↔ a*phase n u+b*(2*density)<0) ∧
    (a*u+b*n=0 ↔ a*phase n u+b*(2*density)=0) := by
  rcases hd with rfl|⟨v,hv⟩
  · simp only [zero_mul,zero_add,density]
    constructor
    · rw [mul_neg_iff,mul_neg_iff]
      norm_num [hn,not_lt_of_ge hn.le]
    · simp [mul_eq_zero,hn.ne']
  · have nv : v≠0 := by intro h;rw [h,mul_zero] at hv;norm_num [density] at hv
    have cut:=phase_cut n u (-(b*v)) hn
    let A:=a*u+b*n
    let B:=a*phase n u+b*(2*density)
    have p : v*A=density*u-(-(b*v))*n := by dsimp [A];rw [hv];ring
    have q : v*B=density*(phase n u-2*(-(b*v))) := by dsimp [B];rw [hv];ring
    have pos : 0<density := by decide
    have zeq : v*A=0 ↔ v*B=0 := by
      rw [p,q,mul_eq_zero,or_iff_right pos.ne',sub_eq_zero,sub_eq_zero]
      exact cut.2
    have neg : v*A<0 ↔ v*B<0 := by
      rw [p,q,sub_neg,mul_neg_iff,sub_neg]
      simpa only [pos,not_lt_of_ge pos.le,true_and,false_and,or_false,false_or] using cut.1
    have zero : A=0 ↔ B=0 := by simpa only [mul_eq_zero,nv,false_or] using zeq
    refine ⟨?_,zero⟩
    change A<0 ↔ B<0
    by_cases up : 0<v
    · simpa only [mul_neg_iff,up,not_lt_of_ge up.le,true_and,false_and,or_false,false_or] using neg
    · have down : v<0 := by omega
      have posAB : 0<A ↔ 0<B := by
        simpa only [mul_neg_iff,down,up,true_and,false_and,or_false,false_or] using neg
      omega

end ThreeRays.Charts


namespace ThreeRays.Charts
open PairCount

/-- Matching comparisons with every integer angular cut preserve the signs
used by the ray intersection predicate. -/
theorem sign_cuts {n m z w : ℤ} (hn : 0<n) (hm : 0 < m)
    (cuts : ∀ k : ℤ, (z<k*n ↔ w<k*m) ∧ (z=k*n ↔ w=k*m)) :
    angSign n z=angSign m w := by
  let q:=z/(12*n)
  have base:=Int.emod_add_ediv_mul z (12*n)
  have lo:=Int.emod_nonneg z (show 12*n≠0 by omega)
  have hi:=Int.emod_lt_of_pos z (show 0<12*n by omega)
  have eq : z%(12*n)=z-(12*q)*n := by dsimp [q];linear_combination base
  rw [eq] at lo hi
  have lower : (12*q)*m≤w := by
    apply le_of_not_gt
    intro h
    have h':=(cuts (12*q)).1.2 h
    omega
  have upper : w<(12*q+12)*m := (cuts (12*q+12)).1.1 (by nlinarith)
  have yw : w%(12*m)=w-(12*q)*m := by
    have r : (w-q*(12*m))%(12*m)=w%(12*m) := by simp
    rw [←r,Int.emod_eq_of_lt (by nlinarith) (by nlinarith)]
    ring
  have bottom: (z-(12*q)*n=0 ↔ w-(12*q)*m=0) := by simpa only [sub_eq_zero] using (cuts (12*q)).2
  have mid0 :(z-(12*q)*n=6*n ↔ w-(12*q)*m=6*m) := by
    have h:=(cuts (12*q+6)).2
    simp only [add_mul] at h
    omega
  have mid :(z-(12*q)*n<6*n ↔ w-(12*q)*m<6*m) := by
    have h:=(cuts (12*q+6)).1
    simp only [add_mul] at h
    omega
  simp only [angSign,eq,yw,bottom,mid0,mid]

theorem sign_phase (n u a b : ℤ) (hn : 0<n) (ad : a=0 ∨ a∣density) :
    angSign n (a*u+b*n)=angSign (2*density) (a*phase n u+b*(2*density)) := by
  apply sign_cuts hn (by decide)
  intro k
  have h:=affine_phase n u a (b-k) hn ad
  rw [sub_mul,←add_sub_assoc,sub_mul,←add_sub_assoc,sub_neg,sub_neg,sub_eq_zero,sub_eq_zero] at h
  exact h

end ThreeRays.Charts


namespace ThreeRays.Charts
open PairCount

def lineValue (n u v b : ℤ) := 12*v*u+b*n
def world (c : Chart) (n u : ℤ) (t : Fin 3) := lineValue n u (c.velocity t) (c.intercept t)

lemma bounded_slope {a : ℤ} (lo : -6≤a) (hi : a≤6) : 12*a=0 ∨ 12*a∣density := by
  interval_cases a <;> decide

lemma bounded_difference {a b c : ℤ} (ha : -2≤a ∧ a≤2) (hb : -2≤b ∧ b≤2) (hc : -2≤c ∧ c≤2) :
    -6≤a-b*c ∧ a-b*c≤6 := by
  have bound:=abs_mul b c
  have bb : |b|≤2:=abs_le.2 hb
  have bc : |c|≤2:=abs_le.2 hc
  have le : |b*c|≤4 := by rw [bound]; nlinarith [mul_nonneg (sub_nonneg.mpr bb) (abs_nonneg c)]
  have h:=abs_le.1 le
  omega

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1100000 in
theorem lies_phase (l p : Fin 120) (n u : ℤ) (hn : 0<n) :
    lies (chart p) n (world (chart l) n u) ↔
      lies (chart p) (2*density) (world (chart l) (2*density) (phase n u)) := by
  apply forall_congr'
  intro t
  let q:=chart p
  let c:=chart l
  let a:=c.velocity t-q.velocity t*c.velocity q.anchor
  let b:=c.intercept t-q.velocity t*c.intercept q.anchor-q.intercept t
  have bounds:=bounded_difference (velocity_bounds l t) (velocity_bounds p t) (velocity_bounds l q.anchor)
  have H:=(affine_phase n u (12*a) b hn (bounded_slope bounds.1 bounds.2)).2
  have diff (n u : ℤ) : world c n u t-(q.velocity t*world c n u q.anchor+q.intercept t*n)=12*a*u+b*n := by
    dsimp [world,lineValue,a,b]
    ring
  change world c n u t=q.velocity t*world c n u q.anchor+q.intercept t*n ↔ _
  simpa only [←diff n u,←diff (2*density) (phase n u),sub_eq_zero] using H

def rayPair (n x y : ℤ) (s v : ℕ) : Prop :=
  let o : ℤ:=if v=(s+1)%3 then 5 else 7
  let delta : ℤ:=4*v-4*s
  let a:=x-o*n
  let b:=y+(delta-o)*n
  let d:=y-x+delta*n
  angSign n d≠0 ∧ angSign n a=angSign n d ∧ angSign n b=angSign n d

def goodWorld (n : ℤ) (x : Fin 3→ℤ) : Prop :=
  (∀ t, 0≤x t ∧ x t<12*n ∧ x t≠5*n ∧ x t≠7*n) ∧
    rayPair n (x 0) (x 1) 0 1 ∧ rayPair n (x 0) (x 2) 0 2 ∧ rayPair n (x 1) (x 2) 1 2

lemma bound_phase (l : Fin 120) (t : Fin 3) (n u k : ℤ) (hn : 0<n) :
    (world (chart l) n u t<k*n ↔ world (chart l) (2*density) (phase n u) t<k*(2*density)) ∧
    (world (chart l) n u t=k*n ↔ world (chart l) (2*density) (phase n u) t=k*(2*density)) := by
  have bounds:=velocity_bounds l t
  have H:=affine_phase n u (12*(chart l).velocity t) ((chart l).intercept t-k) hn (bounded_slope (by omega) (by omega))
  unfold world lineValue
  rw [sub_mul,←add_sub_assoc,sub_mul,←add_sub_assoc,sub_neg,sub_neg,sub_eq_zero,sub_eq_zero] at H
  exact H

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1100000 in
theorem pair_phase (l : Fin 120) (s v : Fin 3) (n u : ℤ) (hn : 0<n) :
    rayPair n (world (chart l) n u s) (world (chart l) n u v) s.val v.val ↔
      rayPair (2*density) (world (chart l) (2*density) (phase n u) s)
        (world (chart l) (2*density) (phase n u) v) s.val v.val := by
  let d : ℤ:=4*v.val-4*s.val
  let o : ℤ:=if v.val=(s.val+1)%3 then 5 else 7
  let c:=chart l
  let X:=fun n u=>world c n u s
  let Y:=fun n u=>world c n u v
  have e1 (n u : ℤ) : X n u-o*n=12*c.velocity s*u+(c.intercept s-o)*n := by dsimp [X,world,lineValue];ring
  have e2 (n u : ℤ) : Y n u+(d-o)*n=12*c.velocity v*u+(c.intercept v+d-o)*n := by dsimp [Y,world,lineValue];ring
  have e3 (n u : ℤ) : Y n u-X n u+d*n=12*(c.velocity v-c.velocity s)*u+(c.intercept v-c.intercept s+d)*n := by dsimp [X,Y,world,lineValue];ring
  let B (n u : ℤ) := angSign n (Y n u-X n u+d*n)≠0 ∧
    angSign n (X n u-o*n)=angSign n (Y n u-X n u+d*n) ∧
    angSign n (Y n u+(d-o)*n)=angSign n (Y n u-X n u+d*n)
  change B n u ↔ B (2*density) (phase n u)
  have vs : -2≤c.velocity s ∧ c.velocity s≤2:=velocity_bounds l s
  have vv : -2≤c.velocity v ∧ c.velocity v≤2:=velocity_bounds l v
  dsimp only [B]
  simp only [e1,e2,e3]
  rw [sign_phase _ _ _ _ hn (bounded_slope (by omega) (by omega)),
      sign_phase _ _ _ _ hn (bounded_slope (by omega) (by omega)),
      sign_phase _ _ _ _ hn (bounded_slope (by omega) (by omega))]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1100000 in
theorem good_phase (l : Fin 120) (n u : ℤ) (hn : 0<n) :
    goodWorld n (world (chart l) n u) ↔
    goodWorld (2*density) (world (chart l) (2*density) (phase n u)) := by
  have bound (t : Fin 3) :=
    And.intro (bound_phase l t n u 0 hn).1
      (And.intro (bound_phase l t n u 12 hn).1 (And.intro (bound_phase l t n u 5 hn).2 (bound_phase l t n u 7 hn).2))
  unfold goodWorld
  refine and_congr ?_ (and_congr (pair_phase l 0 1 n u hn) (and_congr (pair_phase l 0 2 n u hn) (pair_phase l 1 2 n u hn)))
  apply forall_congr'
  intro t
  have h:=bound t
  simp only [zero_mul] at h
  omega

end ThreeRays.Charts


namespace ThreeRays.Charts

structure Arc where
  id : ℕ
  divisor : ℕ
  lo : ℤ
  lowAdjustment : ℤ
  hi : ℤ
  highAdjustment : ℤ
deriving DecidableEq, Inhabited

def arcs : List Arc := [
  ⟨4,1,14,0,16,1⟩,
  ⟨5,2,4,0,10,1⟩,
  ⟨5,2,10,0,14,1⟩,
  ⟨10,1,8,0,10,1⟩,
  ⟨14,2,10,0,12,1⟩,
  ⟨14,2,12,0,14,1⟩,
  ⟨14,2,14,0,20,1⟩,
  ⟨33,6,14,0,16,1⟩,
  ⟨33,6,16,0,18,1⟩,
  ⟨34,6,10,0,14,1⟩,
  ⟨41,6,6,0,8,1⟩,
  ⟨41,6,8,0,10,1⟩,
  ⟨52,4,15,0,16,1⟩,
  ⟨52,4,16,0,18,1⟩,
  ⟨52,4,18,0,20,1⟩,
  ⟨54,4,10,0,14,1⟩,
  ⟨54,4,14,0,15,1⟩,
  ⟨58,4,8,0,9,1⟩,
  ⟨58,4,9,0,10,1⟩,
  ⟨70,4,14,0,15,1⟩,
  ⟨70,4,15,0,16,1⟩,
  ⟨71,4,9,0,10,1⟩,
  ⟨71,4,10,0,12,1⟩,
  ⟨71,4,12,0,14,1⟩,
  ⟨76,4,4,0,6,1⟩,
  ⟨76,4,6,0,8,1⟩,
  ⟨76,4,8,0,9,1⟩,
  ⟨82,1,14,0,16,1⟩,
  ⟨86,2,4,0,6,1⟩,
  ⟨86,2,6,0,8,1⟩,
  ⟨86,2,8,0,10,1⟩,
  ⟨86,2,10,0,12,1⟩,
  ⟨86,2,12,0,14,1⟩,
  ⟨99,4,15,0,16,1⟩,
  ⟨99,4,16,0,18,1⟩,
  ⟨99,4,18,0,20,1⟩,
  ⟨104,4,10,0,12,1⟩,
  ⟨104,4,12,0,14,1⟩,
  ⟨104,4,14,0,15,1⟩,
  ⟨105,4,8,0,9,1⟩,
  ⟨105,4,9,0,10,1⟩]

def countArc (r : Arc) (n : ℕ) : ℤ :=
  if n%r.divisor=0 then
    (r.hi*n-r.highAdjustment)/24-(r.lo*n-r.lowAdjustment)/24
  else 0

def increment (r : Arc) (n : ℕ) : ℤ :=
  if n%r.divisor=0 then 5*(r.hi-r.lo) else 0

def ordinaryCount (n : ℕ) := (arcs.map (fun r=>countArc r n)).sum
def slope (n : ℕ) := (arcs.map (fun r=>increment r n)).sum
def extraCount (n : ℕ) : ℤ := if n%60=0 then 48 else 0

def tripleRow (n : ℕ) : ℤ×ℤ :=
  match n%12 with
  | 1 => (1,-1)
  | 2 | 10 => (6,-8)
  | 3 => (1,-3)
  | 5 => (1,7)
  | 6 => (8,-32)
  | 7 => (1,-7)
  | 9 => (1,-9)
  | 11 => (1,1)
  | 4 | 8 => (12, if n%24=4 ∨ n%24=20 then -32 else -56)
  | _ => (14, match n%120 with
      | 0 => 28
      | 12 | 36 | 84 | 108 => -140
      | 60 => 52
      | _ => -164)

lemma divisors : ∀ r ∈ arcs, r.divisor∣120 := by decide +kernel

lemma shifted_div (x e k n : ℤ) :
    (x*(120*k+n)-e)/24=(x*n-e)/24+5*x*k := by
  rw [show x*(120*k+n)-e=x*n-e+5*x*k*24 by ring,Int.add_mul_ediv_right _ _ (by decide)]

lemma shift_arc (r : Arc) (hd : r.divisor∣120) (k n : ℕ) :
    countArc r (120*k+n) = countArc r n+increment r n*k := by
  have e : (120*k+n)%r.divisor=n%r.divisor := by
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hd _),Nat.zero_add,Nat.mod_mod]
  simp only [countArc,increment,e,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  split_ifs
  · rw [shifted_div,shifted_div];ring
  · ring

lemma sum_shift (ls : List Arc) (hs : ∀ r∈ls,r.divisor∣120) (k n : ℕ) :
    (ls.map (fun r=>countArc r (120*k+n))).sum =
    (ls.map (fun r=>countArc r n)).sum+(ls.map (fun r=>increment r n)).sum*k := by
  induction ls with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [shift_arc r (hs r (by simp)) k n,ih (by intro u hu;exact hs u (by simp [hu]))]
    ring

set_option maxRecDepth 5000 in
lemma base_rows : ∀ x : Fin 120,
    (4*(ordinaryCount x.val+extraCount x.val)=(tripleRow x.val).1*x.val+(tripleRow x.val).2) ∧
    (4*slope x.val=120*(tripleRow x.val).1) := by decide +kernel

lemma row_mod (n : ℕ) : tripleRow n=tripleRow (n%120) := by
  have a : n%12=(n%120)%12 := by omega
  have b : n%24=(n%120)%24 := by omega
  unfold tripleRow
  rw [←a,←b,Nat.mod_mod]

theorem arc_formula (n : ℕ) :
    4*(ordinaryCount n+extraCount n)=(tripleRow n).1*n+(tripleRow n).2 := by
  let r:=n%120
  let k:=n/120
  have decomp : 120*k+r=n := by dsimp [k,r];omega
  have base:=base_rows ⟨r,Nat.mod_lt n (by decide)⟩
  change (4*(ordinaryCount r+extraCount r)=(tripleRow r).1*r+(tripleRow r).2) ∧
    (4*slope r=120*(tripleRow r).1) at base
  have shift:=sum_shift arcs divisors k r
  change ordinaryCount (120*k+r)=ordinaryCount r+slope r*k at shift
  rw [decomp] at shift
  have extra : extraCount n=extraCount r := by
    have eq : n%60=r%60 := by dsimp [r];omega
    simp only [extraCount,eq]
  have row:=row_mod n
  change tripleRow n=tripleRow r at row
  have cast : (120:ℤ)*k+r=n := by exact_mod_cast decomp
  rw [shift,extra,row,←cast]
  linear_combination base.1+(k:ℤ)*base.2

end ThreeRays.Charts


namespace ThreeRays.Charts

instance (n x y : ℤ) (s v : ℕ) : Decidable (rayPair n x y s v) := by unfold rayPair;infer_instance
instance (n : ℤ) (x : Fin 3→ℤ) : Decidable (goodWorld n x) := by unfold goodWorld;infer_instance
instance (c : Chart) (n : ℤ) (x : Fin 3→ℤ) : Decidable (lies c n x) := by unfold lies;infer_instance

def chosen (l : Fin 120) (n u : ℤ) : Prop :=
  goodWorld n (world (chart l) n u) ∧
    ∀ p : Fin 120, p.val<l.val → ¬lies (chart p) n (world (chart l) n u)

instance (l : Fin 120) (n u : ℤ) : Decidable (chosen l n u) := by unfold chosen;infer_instance

lemma chosen_phase (l : Fin 120) (n u : ℤ) (hn : 0<n) :
    chosen l n u ↔ chosen l (2*density) (phase n u) := by
  unfold chosen
  rw [good_phase l n u hn]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro p
  rw [lies_phase l p n u hn]

def sampleRange (r : Arc) (s : ℤ) : Bool :=
  (if r.lowAdjustment=0 then 60*r.lo < s else 60*r.lo ≤ s) &&
  (if r.highAdjustment=0 then s ≤ 60*r.hi else s < 60*r.hi)

def inCatalog (l : Fin 120) (s : ℤ) : Bool :=
  arcs.any (fun r=>r.id==l.val && sampleRange r s)

end ThreeRays.Charts


namespace ThreeRays.Charts.Small
open PairCount

lemma small_cut {v : ℤ} (h : -2≤v ∧ v≤2) (b : ℤ) : integralCut (12*v) b := by
  have slope : 12*v=0 ∨ 12*v∣24 := by
    obtain ⟨lo,hi⟩:=h
    interval_cases v <;>decide
  rcases slope with z|d
  · exact Or.inl z
  · exact Or.inr (dvd_mul_of_dvd_left d _)

lemma all_cuts {a b : ℤ} (h : integralCut a b ∧ integralCut a 6) (k : ℤ) (hk : 6∣k) :
    integralCut a (b-k) := by
  rcases h.1 with z|b'
  · exact Or.inl z
  rcases h.2 with z|six
  · exact Or.inl z
  obtain ⟨v,rfl⟩:=hk
  right
  rw [mul_sub,←mul_assoc]
  exact dvd_sub b' (dvd_mul_of_dvd_left six v)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1100000 in
theorem lies_phase (l p : Fin 120) (n u : ℤ) (hn : 0<n) :
    lies (chart p) n (world (chart l) n u) ↔
      lies (chart p) (2*density) (world (chart l) (2*density) (phase n u)) := by
  apply forall_congr'
  intro t
  let q:=chart p
  let c:=chart l
  let a:=c.velocity t-q.velocity t*c.velocity q.anchor
  let b:=c.intercept t-q.velocity t*c.intercept q.anchor-q.intercept t
  have H:=(affine_phase n u (12*a) b hn (chart_cuts l p t)).2
  have diff (n u : ℤ) : world c n u t-(q.velocity t*world c n u q.anchor+q.intercept t*n)=12*a*u+b*n := by
    dsimp [world,lineValue,a,b]
    ring
  change world c n u t=q.velocity t*world c n u q.anchor+q.intercept t*n ↔ _
  simpa only [←diff n u,←diff (2*density) (phase n u),sub_eq_zero] using H

lemma bound_phase (l : Fin 120) (t : Fin 3) (n u k : ℤ) (hn : 0<n) :
    (world (chart l) n u t<k*n ↔ world (chart l) (2*density) (phase n u) t<k*(2*density)) ∧
    (world (chart l) n u t=k*n ↔ world (chart l) (2*density) (phase n u) t=k*(2*density)) := by
  have bounds:=velocity_bounds l t
  have H:=affine_phase n u (12*(chart l).velocity t) ((chart l).intercept t-k) hn (small_cut bounds _)
  unfold world lineValue
  rw [sub_mul,←add_sub_assoc,sub_mul,←add_sub_assoc,sub_neg,sub_neg,sub_eq_zero,sub_eq_zero] at H
  exact H

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1100000 in
theorem pair_phase (l : Fin 120) (s v : Fin 3) (n u : ℤ) (hn : 0<n) :
    rayPair n (world (chart l) n u s) (world (chart l) n u v) s.val v.val ↔
      rayPair (2*density) (world (chart l) (2*density) (phase n u) s)
        (world (chart l) (2*density) (phase n u) v) s.val v.val := by
  let d : ℤ:=4*v.val-4*s.val
  let o : ℤ:=if v.val=(s.val+1)%3 then 5 else 7
  let c:=chart l
  let X:=fun n u=>world c n u s
  let Y:=fun n u=>world c n u v
  have e1 (n u : ℤ) : X n u-o*n=12*c.velocity s*u+(c.intercept s-o)*n := by dsimp [X,world,lineValue];ring
  have e2 (n u : ℤ) : Y n u+(d-o)*n=12*c.velocity v*u+(c.intercept v+d-o)*n := by dsimp [Y,world,lineValue];ring
  have e3 (n u : ℤ) : Y n u-X n u+d*n=12*(c.velocity v-c.velocity s)*u+(c.intercept v-c.intercept s+d)*n := by dsimp [X,Y,world,lineValue];ring
  let B (n u : ℤ) := angSign n (Y n u-X n u+d*n)≠0 ∧
    angSign n (X n u-o*n)=angSign n (Y n u-X n u+d*n) ∧
    angSign n (Y n u+(d-o)*n)=angSign n (Y n u-X n u+d*n)
  change B n u ↔ B (2*density) (phase n u)
  have vs : -2≤c.velocity s ∧ c.velocity s≤2:=velocity_bounds l s
  have vv : -2≤c.velocity v ∧ c.velocity v≤2:=velocity_bounds l v
  dsimp only [B]
  simp only [e1,e2,e3]
  rw [sign_phase _ _ _ _ hn (fun k _=>small_cut vs _),
      sign_phase _ _ _ _ hn (all_cuts (pair_cuts l s v)),
      sign_phase _ _ _ _ hn (fun k _=>small_cut vv _)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1100000 in
theorem good_phase (l : Fin 120) (n u : ℤ) (hn : 0<n) :
    goodWorld n (world (chart l) n u) ↔
    goodWorld (2*density) (world (chart l) (2*density) (phase n u)) := by
  have bound (t : Fin 3) :=
    And.intro (bound_phase l t n u 0 hn).1
      (And.intro (bound_phase l t n u 12 hn).1 (And.intro (bound_phase l t n u 5 hn).2 (bound_phase l t n u 7 hn).2))
  unfold goodWorld
  refine and_congr ?_ (and_congr (pair_phase l 0 1 n u hn) (and_congr (pair_phase l 0 2 n u hn) (pair_phase l 1 2 n u hn)))
  apply forall_congr'
  intro t
  have h:=bound t
  simp only [zero_mul] at h
  omega

lemma chosen_phase (l : Fin 120) (n u : ℤ) (hn : 0<n) :
    chosen l n u ↔ chosen l (2*density) (phase n u) := by
  unfold chosen
  rw [good_phase l n u hn]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro p
  rw [lies_phase l p n u hn]

end ThreeRays.Charts.Small

namespace ThreeRays.Charts.Small
set_option maxRecDepth 12000 in
private theorem p0 : ∀ s : Fin 48, decide (chosen 0 48 s.val)=inCatalog 0 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p1 : ∀ s : Fin 48, decide (chosen 1 48 s.val)=inCatalog 1 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p2 : ∀ s : Fin 48, decide (chosen 2 48 s.val)=inCatalog 2 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p3 : ∀ s : Fin 48, decide (chosen 3 48 s.val)=inCatalog 3 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p4 : ∀ s : Fin 48, decide (chosen 4 48 s.val)=inCatalog 4 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p5 : ∀ s : Fin 48, decide (chosen 5 48 s.val)=inCatalog 5 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p6 : ∀ s : Fin 48, decide (chosen 6 48 s.val)=inCatalog 6 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p7 : ∀ s : Fin 48, decide (chosen 7 48 s.val)=inCatalog 7 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p8 : ∀ s : Fin 48, decide (chosen 8 48 s.val)=inCatalog 8 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p9 : ∀ s : Fin 48, decide (chosen 9 48 s.val)=inCatalog 9 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p10 : ∀ s : Fin 48, decide (chosen 10 48 s.val)=inCatalog 10 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p11 : ∀ s : Fin 48, decide (chosen 11 48 s.val)=inCatalog 11 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p12 : ∀ s : Fin 48, decide (chosen 12 48 s.val)=inCatalog 12 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p13 : ∀ s : Fin 48, decide (chosen 13 48 s.val)=inCatalog 13 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p14 : ∀ s : Fin 48, decide (chosen 14 48 s.val)=inCatalog 14 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p15 : ∀ s : Fin 48, decide (chosen 15 48 s.val)=inCatalog 15 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p16 : ∀ s : Fin 48, decide (chosen 16 48 s.val)=inCatalog 16 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p17 : ∀ s : Fin 48, decide (chosen 17 48 s.val)=inCatalog 17 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p18 : ∀ s : Fin 48, decide (chosen 18 48 s.val)=inCatalog 18 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p19 : ∀ s : Fin 48, decide (chosen 19 48 s.val)=inCatalog 19 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p20 : ∀ s : Fin 48, decide (chosen 20 48 s.val)=inCatalog 20 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p21 : ∀ s : Fin 48, decide (chosen 21 48 s.val)=inCatalog 21 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p22 : ∀ s : Fin 48, decide (chosen 22 48 s.val)=inCatalog 22 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p23 : ∀ s : Fin 48, decide (chosen 23 48 s.val)=inCatalog 23 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p24 : ∀ s : Fin 48, decide (chosen 24 48 s.val)=inCatalog 24 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p25 : ∀ s : Fin 48, decide (chosen 25 48 s.val)=inCatalog 25 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p26 : ∀ s : Fin 48, decide (chosen 26 48 s.val)=inCatalog 26 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p27 : ∀ s : Fin 48, decide (chosen 27 48 s.val)=inCatalog 27 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p28 : ∀ s : Fin 48, decide (chosen 28 48 s.val)=inCatalog 28 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p29 : ∀ s : Fin 48, decide (chosen 29 48 s.val)=inCatalog 29 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p30 : ∀ s : Fin 48, decide (chosen 30 48 s.val)=inCatalog 30 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p31 : ∀ s : Fin 48, decide (chosen 31 48 s.val)=inCatalog 31 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p32 : ∀ s : Fin 48, decide (chosen 32 48 s.val)=inCatalog 32 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p33 : ∀ s : Fin 48, decide (chosen 33 48 s.val)=inCatalog 33 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p34 : ∀ s : Fin 48, decide (chosen 34 48 s.val)=inCatalog 34 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p35 : ∀ s : Fin 48, decide (chosen 35 48 s.val)=inCatalog 35 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p36 : ∀ s : Fin 48, decide (chosen 36 48 s.val)=inCatalog 36 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p37 : ∀ s : Fin 48, decide (chosen 37 48 s.val)=inCatalog 37 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p38 : ∀ s : Fin 48, decide (chosen 38 48 s.val)=inCatalog 38 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p39 : ∀ s : Fin 48, decide (chosen 39 48 s.val)=inCatalog 39 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p40 : ∀ s : Fin 48, decide (chosen 40 48 s.val)=inCatalog 40 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p41 : ∀ s : Fin 48, decide (chosen 41 48 s.val)=inCatalog 41 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p42 : ∀ s : Fin 48, decide (chosen 42 48 s.val)=inCatalog 42 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p43 : ∀ s : Fin 48, decide (chosen 43 48 s.val)=inCatalog 43 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p44 : ∀ s : Fin 48, decide (chosen 44 48 s.val)=inCatalog 44 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p45 : ∀ s : Fin 48, decide (chosen 45 48 s.val)=inCatalog 45 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p46 : ∀ s : Fin 48, decide (chosen 46 48 s.val)=inCatalog 46 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p47 : ∀ s : Fin 48, decide (chosen 47 48 s.val)=inCatalog 47 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p48 : ∀ s : Fin 48, decide (chosen 48 48 s.val)=inCatalog 48 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p49 : ∀ s : Fin 48, decide (chosen 49 48 s.val)=inCatalog 49 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p50 : ∀ s : Fin 48, decide (chosen 50 48 s.val)=inCatalog 50 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p51 : ∀ s : Fin 48, decide (chosen 51 48 s.val)=inCatalog 51 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p52 : ∀ s : Fin 48, decide (chosen 52 48 s.val)=inCatalog 52 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p53 : ∀ s : Fin 48, decide (chosen 53 48 s.val)=inCatalog 53 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p54 : ∀ s : Fin 48, decide (chosen 54 48 s.val)=inCatalog 54 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p55 : ∀ s : Fin 48, decide (chosen 55 48 s.val)=inCatalog 55 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p56 : ∀ s : Fin 48, decide (chosen 56 48 s.val)=inCatalog 56 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p57 : ∀ s : Fin 48, decide (chosen 57 48 s.val)=inCatalog 57 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p58 : ∀ s : Fin 48, decide (chosen 58 48 s.val)=inCatalog 58 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p59 : ∀ s : Fin 48, decide (chosen 59 48 s.val)=inCatalog 59 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p60 : ∀ s : Fin 48, decide (chosen 60 48 s.val)=inCatalog 60 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p61 : ∀ s : Fin 48, decide (chosen 61 48 s.val)=inCatalog 61 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p62 : ∀ s : Fin 48, decide (chosen 62 48 s.val)=inCatalog 62 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p63 : ∀ s : Fin 48, decide (chosen 63 48 s.val)=inCatalog 63 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p64 : ∀ s : Fin 48, decide (chosen 64 48 s.val)=inCatalog 64 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p65 : ∀ s : Fin 48, decide (chosen 65 48 s.val)=inCatalog 65 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p66 : ∀ s : Fin 48, decide (chosen 66 48 s.val)=inCatalog 66 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p67 : ∀ s : Fin 48, decide (chosen 67 48 s.val)=inCatalog 67 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p68 : ∀ s : Fin 48, decide (chosen 68 48 s.val)=inCatalog 68 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p69 : ∀ s : Fin 48, decide (chosen 69 48 s.val)=inCatalog 69 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p70 : ∀ s : Fin 48, decide (chosen 70 48 s.val)=inCatalog 70 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p71 : ∀ s : Fin 48, decide (chosen 71 48 s.val)=inCatalog 71 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p72 : ∀ s : Fin 48, decide (chosen 72 48 s.val)=inCatalog 72 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p73 : ∀ s : Fin 48, decide (chosen 73 48 s.val)=inCatalog 73 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p74 : ∀ s : Fin 48, decide (chosen 74 48 s.val)=inCatalog 74 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p75 : ∀ s : Fin 48, decide (chosen 75 48 s.val)=inCatalog 75 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p76 : ∀ s : Fin 48, decide (chosen 76 48 s.val)=inCatalog 76 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p77 : ∀ s : Fin 48, decide (chosen 77 48 s.val)=inCatalog 77 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p78 : ∀ s : Fin 48, decide (chosen 78 48 s.val)=inCatalog 78 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p79 : ∀ s : Fin 48, decide (chosen 79 48 s.val)=inCatalog 79 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p80 : ∀ s : Fin 48, decide (chosen 80 48 s.val)=inCatalog 80 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p81 : ∀ s : Fin 48, decide (chosen 81 48 s.val)=inCatalog 81 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p82 : ∀ s : Fin 48, decide (chosen 82 48 s.val)=inCatalog 82 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p83 : ∀ s : Fin 48, decide (chosen 83 48 s.val)=inCatalog 83 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p84 : ∀ s : Fin 48, decide (chosen 84 48 s.val)=inCatalog 84 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p85 : ∀ s : Fin 48, decide (chosen 85 48 s.val)=inCatalog 85 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p86 : ∀ s : Fin 48, decide (chosen 86 48 s.val)=inCatalog 86 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p87 : ∀ s : Fin 48, decide (chosen 87 48 s.val)=inCatalog 87 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p88 : ∀ s : Fin 48, decide (chosen 88 48 s.val)=inCatalog 88 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p89 : ∀ s : Fin 48, decide (chosen 89 48 s.val)=inCatalog 89 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p90 : ∀ s : Fin 48, decide (chosen 90 48 s.val)=inCatalog 90 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p91 : ∀ s : Fin 48, decide (chosen 91 48 s.val)=inCatalog 91 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p92 : ∀ s : Fin 48, decide (chosen 92 48 s.val)=inCatalog 92 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p93 : ∀ s : Fin 48, decide (chosen 93 48 s.val)=inCatalog 93 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p94 : ∀ s : Fin 48, decide (chosen 94 48 s.val)=inCatalog 94 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p95 : ∀ s : Fin 48, decide (chosen 95 48 s.val)=inCatalog 95 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p96 : ∀ s : Fin 48, decide (chosen 96 48 s.val)=inCatalog 96 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p97 : ∀ s : Fin 48, decide (chosen 97 48 s.val)=inCatalog 97 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p98 : ∀ s : Fin 48, decide (chosen 98 48 s.val)=inCatalog 98 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p99 : ∀ s : Fin 48, decide (chosen 99 48 s.val)=inCatalog 99 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p100 : ∀ s : Fin 48, decide (chosen 100 48 s.val)=inCatalog 100 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p101 : ∀ s : Fin 48, decide (chosen 101 48 s.val)=inCatalog 101 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p102 : ∀ s : Fin 48, decide (chosen 102 48 s.val)=inCatalog 102 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p103 : ∀ s : Fin 48, decide (chosen 103 48 s.val)=inCatalog 103 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p104 : ∀ s : Fin 48, decide (chosen 104 48 s.val)=inCatalog 104 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p105 : ∀ s : Fin 48, decide (chosen 105 48 s.val)=inCatalog 105 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p106 : ∀ s : Fin 48, decide (chosen 106 48 s.val)=inCatalog 106 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p107 : ∀ s : Fin 48, decide (chosen 107 48 s.val)=inCatalog 107 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p108 : ∀ s : Fin 48, decide (chosen 108 48 s.val)=inCatalog 108 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p109 : ∀ s : Fin 48, decide (chosen 109 48 s.val)=inCatalog 109 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p110 : ∀ s : Fin 48, decide (chosen 110 48 s.val)=inCatalog 110 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p111 : ∀ s : Fin 48, decide (chosen 111 48 s.val)=inCatalog 111 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p112 : ∀ s : Fin 48, decide (chosen 112 48 s.val)=inCatalog 112 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p113 : ∀ s : Fin 48, decide (chosen 113 48 s.val)=inCatalog 113 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p114 : ∀ s : Fin 48, decide (chosen 114 48 s.val)=inCatalog 114 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p115 : ∀ s : Fin 48, decide (chosen 115 48 s.val)=inCatalog 115 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p116 : ∀ s : Fin 48, decide (chosen 116 48 s.val)=inCatalog 116 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p117 : ∀ s : Fin 48, decide (chosen 117 48 s.val)=inCatalog 117 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p118 : ∀ s : Fin 48, decide (chosen 118 48 s.val)=inCatalog 118 (30*(s.val:ℤ)) := by decide +kernel
set_option maxRecDepth 12000 in
private theorem p119 : ∀ s : Fin 48, decide (chosen 119 48 s.val)=inCatalog 119 (30*(s.val:ℤ)) := by decide +kernel
theorem sample48 (l : Fin 120) (s : Fin 48) : decide (chosen l 48 s.val)=inCatalog l (30*(s.val:ℤ)) := by
  obtain ⟨l,hl⟩:=l
  interval_cases l
  · exact p0 s
  · exact p1 s
  · exact p2 s
  · exact p3 s
  · exact p4 s
  · exact p5 s
  · exact p6 s
  · exact p7 s
  · exact p8 s
  · exact p9 s
  · exact p10 s
  · exact p11 s
  · exact p12 s
  · exact p13 s
  · exact p14 s
  · exact p15 s
  · exact p16 s
  · exact p17 s
  · exact p18 s
  · exact p19 s
  · exact p20 s
  · exact p21 s
  · exact p22 s
  · exact p23 s
  · exact p24 s
  · exact p25 s
  · exact p26 s
  · exact p27 s
  · exact p28 s
  · exact p29 s
  · exact p30 s
  · exact p31 s
  · exact p32 s
  · exact p33 s
  · exact p34 s
  · exact p35 s
  · exact p36 s
  · exact p37 s
  · exact p38 s
  · exact p39 s
  · exact p40 s
  · exact p41 s
  · exact p42 s
  · exact p43 s
  · exact p44 s
  · exact p45 s
  · exact p46 s
  · exact p47 s
  · exact p48 s
  · exact p49 s
  · exact p50 s
  · exact p51 s
  · exact p52 s
  · exact p53 s
  · exact p54 s
  · exact p55 s
  · exact p56 s
  · exact p57 s
  · exact p58 s
  · exact p59 s
  · exact p60 s
  · exact p61 s
  · exact p62 s
  · exact p63 s
  · exact p64 s
  · exact p65 s
  · exact p66 s
  · exact p67 s
  · exact p68 s
  · exact p69 s
  · exact p70 s
  · exact p71 s
  · exact p72 s
  · exact p73 s
  · exact p74 s
  · exact p75 s
  · exact p76 s
  · exact p77 s
  · exact p78 s
  · exact p79 s
  · exact p80 s
  · exact p81 s
  · exact p82 s
  · exact p83 s
  · exact p84 s
  · exact p85 s
  · exact p86 s
  · exact p87 s
  · exact p88 s
  · exact p89 s
  · exact p90 s
  · exact p91 s
  · exact p92 s
  · exact p93 s
  · exact p94 s
  · exact p95 s
  · exact p96 s
  · exact p97 s
  · exact p98 s
  · exact p99 s
  · exact p100 s
  · exact p101 s
  · exact p102 s
  · exact p103 s
  · exact p104 s
  · exact p105 s
  · exact p106 s
  · exact p107 s
  · exact p108 s
  · exact p109 s
  · exact p110 s
  · exact p111 s
  · exact p112 s
  · exact p113 s
  · exact p114 s
  · exact p115 s
  · exact p116 s
  · exact p117 s
  · exact p118 s
  · exact p119 s
end ThreeRays.Charts.Small


namespace ThreeRays.Charts

abbrev Grid (n : ℕ) := Fin 3 → Fin n
def position {n : ℕ} (p : Grid n) (t : Fin 3) : ℤ := 12*((p t).val:ℤ)
def lattice (c : Chart) (n : ℕ) : Prop := ∀ t, (12:ℤ)∣c.intercept t*n

theorem anchor_world (l : Fin 120) (n u : ℤ) :
    world (chart l) n u (chart l).anchor=12*u := by
  obtain ⟨v,b⟩:=anchor_data l
  simp only [world,lineValue,v,b,mul_one,zero_mul,add_zero]

theorem world_lies (l : Fin 120) (n u : ℤ) : lies (chart l) n (world (chart l) n u) := by
  intro t
  rw [anchor_world]
  unfold world lineValue
  ring

theorem position_world {n : ℕ} (p : Grid n) (l : Fin 120) (h : lies (chart l) n (position p)) :
    position p=world (chart l) n ((p (chart l).anchor).val:ℤ) := by
  funext t
  have e:=h t
  unfold world lineValue
  rw [e]
  unfold position
  ring

theorem lattice_of_position {n : ℕ} (p : Grid n) (l : Fin 120) (h : lies (chart l) n (position p)) :
    lattice (chart l) n := by
  intro t
  use (p t).val-(chart l).velocity t*((p (chart l).anchor).val:ℤ)
  have e:=h t
  unfold position at e
  linear_combination -e

theorem divides_world {n : ℕ} (c : Chart) (u : ℤ) (h : lattice c n) (t : Fin 3) :
    (12:ℤ)∣world c n u t := by
  unfold world lineValue
  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (h t)

def unscale {n : ℕ} (x : Fin 3→ℤ) (good : goodWorld n x) : Grid n :=
  fun t=>⟨(x t/12).toNat,by have h:=good.1 t;omega⟩

lemma unscale_eq {n : ℕ} (x : Fin 3→ℤ) (good : goodWorld n x) (hd : ∀t, (12:ℤ)∣x t) :
    position (unscale x good)=x := by
  funext t
  have lo:= (good.1 t).1
  change 12*((x t/12).toNat:ℤ)=x t
  rw [Int.toNat_of_nonneg (Int.ediv_nonneg lo (by decide))]
  exact Int.mul_ediv_cancel_of_dvd (hd t)

theorem position_injective {n : ℕ} : Function.Injective (position (n:=n)) := by
  intro p q h
  funext t
  apply Fin.ext
  have e:=congrFun h t
  unfold position at e
  omega

lemma pair_condition (n s i v j : ℕ) : AngularGrid.hit n s i v j ↔
    PairCount.active n i ∧ PairCount.active n j ∧ rayPair n (12*(i:ℤ)) (12*(j:ℤ)) s v := by
  unfold AngularGrid.hit rayPair
  dsimp only
  set o : ℤ:=if v=(s+1)%3 then 5 else 7
  rw [show 4*(n:ℤ)*v+12*j-(4*n*s+12*i)=12*j-12*i+(4*v-4*(s:ℤ))*n by ring,
      show 4*(n:ℤ)*s+12*i-(4*n*s+o*n)=12*i-o*n by ring,
      show 4*(n:ℤ)*v+12*j-(4*n*s+o*n)=12*j+(4*v-4*(s:ℤ)-o)*n by ring]

theorem geometric_conditions {n : ℕ} (p : Grid n) :
    goodWorld n (position p) ↔ AngularGrid.proper n (p 0).val (p 1).val (p 2).val := by
  have active (t : Fin 3) : (0≤position p t ∧ position p t<12*n ∧ position p t≠5*n ∧ position p t≠7*n) ↔
      PairCount.active n (p t).val := by
    have bound:=(p t).isLt
    unfold position PairCount.active
    omega
  have all : (∀ t, PairCount.active n (p t).val) ↔
      PairCount.active n (p 0).val ∧ PairCount.active n (p 1).val ∧ PairCount.active n (p 2).val := by
    constructor
    · intro h;exact ⟨h 0,h 1,h 2⟩
    · intro h t;fin_cases t <;> tauto
  unfold goodWorld AngularGrid.proper
  rw [forall_congr' active,all]
  simp only [pair_condition,position]
  tauto

end ThreeRays.Charts


namespace ThreeRays.Charts

abbrev ArcIndex := Fin arcs.length
def arc (j : ArcIndex) := arcs.get j

lemma arc_mem (i : ArcIndex) : arc i∈arcs := List.get_mem _ _

lemma id_bounds : ∀ i : ArcIndex, (arc i).id<120 := by decide +kernel
def arcChart (i : ArcIndex) : Fin 120 := ⟨(arc i).id,id_bounds i⟩

def separate (a b : Arc) : Prop :=
  a.hi<b.lo ∨ (a.hi=b.lo ∧ (a.highAdjustment≠0 ∨ b.lowAdjustment=0))
instance (a b : Arc) : Decidable (separate a b) := by unfold separate;infer_instance

set_option maxRecDepth 5000 in
lemma ordered_arcs : ∀ i j : ArcIndex, i.val<j.val → (arc i).id=(arc j).id → separate (arc i) (arc j) := by decide +kernel

lemma separate_excludes (a b : Arc) (s : ℤ) (h : separate a b) :
    sampleRange a s=true → sampleRange b s=true → False := by
  unfold separate at h
  unfold sampleRange
  split_ifs <;> simp <;> omega

lemma unique_arc {i j : ArcIndex} {s : ℤ} (id : (arc i).id=(arc j).id)
    (hi : sampleRange (arc i) s=true) (hj : sampleRange (arc j) s=true) : i=j := by
  by_contra neq
  rcases lt_or_gt_of_ne neq with lt|gt
  · exact separate_excludes _ _ _ (ordered_arcs _ _ lt id) hi hj
  · exact separate_excludes _ _ _ (ordered_arcs _ _ gt id.symm) hj hi

lemma catalog_iff (l : Fin 120) (s : ℤ) : inCatalog l s=true ↔
    ∃ i : ArcIndex, arcChart i=l ∧ sampleRange (arc i) s=true := by
  simp only [inCatalog,List.any_eq_true,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨r,mem,h,e⟩
    obtain ⟨i,rfl⟩:=List.mem_iff_get.mp mem
    exact ⟨i,Fin.ext h,e⟩
  · rintro ⟨i,eq,e⟩
    exact ⟨arc i,arc_mem i,congrArg Fin.val eq,e⟩

instance (c : Chart) (n : ℕ) : Decidable (lattice c n) := by unfold lattice;infer_instance

lemma lattice_period (c : Chart) (n : ℕ) : lattice c n ↔ lattice c (n%12) := by
  apply forall_congr'
  intro t
  have e : (12:ℤ)∣(n:ℤ)-(n%12:ℕ) := by
    use (n/12:ℕ)
    have h:=Nat.mod_add_div n 12
    omega
  have d : (12:ℤ)∣c.intercept t*(n:ℤ)-c.intercept t*(n%12:ℕ) := by
    rw [←mul_sub]
    exact dvd_mul_of_dvd_right e _
  exact (dvd_iff_dvd_of_dvd_sub d)

set_option maxRecDepth 5000 in
lemma lattice_residue : ∀ i : ArcIndex, ∀ r : Fin 12, lattice (chart (arcChart i)) r.val ↔ (arc i).divisor∣r.val := by decide +kernel

lemma div12 : ∀ i : ArcIndex, (arc i).divisor∣12 := by decide +kernel

lemma lattice_arc (i : ArcIndex) (n : ℕ) : lattice (chart (arcChart i)) n ↔ (arc i).divisor∣n := by
  rw [lattice_period]
  have h:=lattice_residue i ⟨n%12,Nat.mod_lt n (by decide)⟩
  change lattice (chart (arcChart i)) (n%12) ↔ (arc i).divisor∣n%12 at h
  rw [h]
  exact Nat.dvd_mod_iff (div12 i)

end ThreeRays.Charts


namespace ThreeRays.Charts

def lowerCut (r : Arc) (n : ℕ) := (r.lo*n-r.lowAdjustment)/24
def upperCut (r : Arc) (n : ℕ) := (r.hi*n-r.highAdjustment)/24
def window (r : Arc) (n : ℕ) (i : ℤ) := lowerCut r n < i ∧ i≤upperCut r n

def wellFormed (r : Arc) : Prop :=
  0<r.lo ∧ r.lo<r.hi ∧ r.hi<24 ∧ (r.lowAdjustment=0 ∨ r.lowAdjustment=1) ∧
  (r.highAdjustment=0 ∨ r.highAdjustment=1)
instance (r : Arc) : Decidable (wellFormed r) := by unfold wellFormed;infer_instance
lemma arc_bounds : ∀ r∈arcs, wellFormed r := by decide +kernel

lemma phase24 (n u k : ℤ) (hn : 0<n) :
    (24*u < k*n ↔ phase n u<60*k) ∧ (24*u=k*n ↔ phase n u=60*k) := by
  have h:=phase_cut n u (30*k) hn
  change (720*u < 30*k*n ↔ phase n u<2*(30*k)) ∧
    (720*u=30*k*n ↔ phase n u=2*(30*k)) at h
  rw [show 720*u=30*(24*u) by ring,show 30*k*n=30*(k*n) by ring,
    mul_lt_mul_iff_right₀ (show (0:ℤ)<30 by decide),mul_right_inj' (show (30:ℤ)≠0 by decide),
    show 2*(30*k)=60*k by ring] at h
  exact h

lemma phase_bounded (n : ℕ) (hn : 0<n) (i : Fin n) :
    0≤phase n i.val ∧ phase n i.val<1440 := by
  have a:=phase_cut n i.val 0 (show (0:ℤ)<n by omega)
  have b:=phase_cut n i.val 720 (show (0:ℤ)<n by omega)
  have hi:=i.isLt
  norm_num [density] at a b
  omega

lemma window_sample (r : Arc) (wr : wellFormed r) (n : ℕ) (hn : 0<n) (i : ℤ) :
    window r n i ↔ sampleRange r (phase n i)=true := by
  have lo:=phase24 n i r.lo (by omega)
  have hi:=phase24 n i r.hi (by omega)
  rcases wr with ⟨_,_,_,a,b⟩
  unfold window lowerCut upperCut sampleRange
  rcases a with a|a <;> rcases b with b|b <;> simp [a,b] <;> omega

lemma endpoints (r : Arc) (wr : wellFormed r) (n : ℕ) (hn : 0<n) :
    -1≤lowerCut r n ∧ lowerCut r n≤upperCut r n ∧ upperCut r n<(n:ℤ) := by
  rcases wr with ⟨a,b,c,d,e⟩
  have nh : (0:ℤ)<n := by exact_mod_cast hn
  have left : 0≤r.lo*n := by positivity
  have mid : r.lo*n+1≤r.hi*n := by nlinarith [mul_nonneg (show 0≤r.hi-r.lo-1 by omega) nh.le]
  have right : r.hi*n<24*(n:ℤ) := by nlinarith [mul_nonneg (show 0≤24-r.hi-1 by omega) nh.le]
  unfold lowerCut upperCut
  omega

abbrev Window (r : Arc) (n : ℕ) := {u : Fin n // window r n u.val}

def windowEquiv (r : Arc) (wr : wellFormed r) (n : ℕ) (hn : 0<n) :
    Window r n ≃ ↥(Finset.Ioc (lowerCut r n) (upperCut r n)) where
  toFun u:=⟨u.val.val,Finset.mem_Ioc.mpr u.property⟩
  invFun k:=by
    have h:=Finset.mem_Ioc.mp k.property
    have bound:=endpoints r wr n hn
    refine ⟨⟨k.val.toNat,by omega⟩,?_⟩
    change lowerCut r n < (k.val.toNat:ℤ) ∧ (k.val.toNat:ℤ)≤upperCut r n
    omega
  left_inv x:=by apply Subtype.ext;apply Fin.ext; simp
  right_inv x:=by
    apply Subtype.ext
    have b:=endpoints r wr n hn
    have h:=Finset.mem_Ioc.mp x.property
    change (x.val.toNat:ℤ)=x.val
    omega

theorem window_card (r : Arc) (wr : wellFormed r) (n : ℕ) (hn : 0<n) :
    (Nat.card (Window r n):ℤ)=upperCut r n-lowerCut r n := by
  rw [Nat.card_congr (windowEquiv r wr n hn),Nat.card_eq_finsetCard,Int.card_Ioc]
  have h:=endpoints r wr n hn
  omega

end ThreeRays.Charts


namespace ThreeRays.Charts

abbrev Ordinary (n : ℕ) := {p : Grid n //
  goodWorld n (position p) ∧ ∃ l : Fin 120, lies (chart l) n (position p)}

abbrev Allowed (n : ℕ) (l : Fin 120) := {u : Fin n //
  lattice (chart l) n ∧ chosen l n u.val}

abbrev Tagged (n : ℕ) := (l : Fin 120) × Allowed n l

def fromParameter {n : ℕ} (t : Tagged n) : Ordinary n :=
  let l:=t.1
  let u:ℤ:=t.2.val.val
  let x:=world (chart l) n u
  let good:=t.2.property.2.1
  let hd:=divides_world (chart l) u t.2.property.1
  ⟨unscale x good, by
    rw [unscale_eq x good hd]
    exact ⟨good,l,world_lies l _ _⟩⟩

lemma read_parameter {n : ℕ} (t : Tagged n) :
    position (fromParameter t).val=world (chart t.1) n t.2.val.val :=
  unscale_eq _ t.2.property.2.1 (divides_world _ _ t.2.property.1)

lemma first_unique {n : ℕ} (s t : Tagged n) (e : fromParameter s=fromParameter t) : s.1=t.1 := by
  have h:=congrArg (fun p : Ordinary n=>position p.val) e
  change position (fromParameter s).val=position (fromParameter t).val at h
  rw [read_parameter,read_parameter] at h
  apply le_antisymm
  · apply le_of_not_gt
    intro lt
    apply s.2.property.2.2 t.1 lt
    rw [h]
    exact world_lies _ _ _
  · apply le_of_not_gt
    intro lt
    apply t.2.property.2.2 s.1 lt
    rw [←h]
    exact world_lies _ _ _

theorem fromParameter_injective (n : ℕ) : Function.Injective (fromParameter (n:=n)) := by
  intro s t e
  have id:=first_unique s t e
  have h:=congrArg (fun p : Ordinary n=>position p.val) e
  change position (fromParameter s).val=position (fromParameter t).val at h
  rw [read_parameter,read_parameter] at h
  obtain ⟨l,u⟩:=s
  obtain ⟨q,v⟩:=t
  change l=q at id
  subst q
  have h':=congrFun h (chart l).anchor
  change world (chart l) n u.val.val (chart l).anchor=world (chart l) n v.val.val (chart l).anchor at h'
  rw [anchor_world,anchor_world] at h'
  have same : u=v := by apply Subtype.ext;apply Fin.ext;omega
  rw [same]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 1200000 in
theorem fromParameter_surjective (n : ℕ) : Function.Surjective (fromParameter (n:=n)) := by
  classical
  intro p
  let S:=Finset.univ.filter (fun l : Fin 120=>lies (chart l) n (position p.val))
  have nonempty : S.Nonempty := by
    obtain ⟨l,hl⟩:=p.property.2
    exact ⟨l,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl⟩⟩
  let l:=S.min' nonempty
  have member : l∈S:=Finset.min'_mem _ _
  have lives:lies (chart l) n (position p.val):=(Finset.mem_filter.mp member).2
  let u:=p.val (chart l).anchor
  have e : position p.val=world (chart l) n u.val:=position_world p.val l lives
  have ch : chosen l n u.val := by
    refine ⟨e ▸ p.property.1,?_⟩
    intro q hq eq
    have mem : q∈S:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,e ▸ eq⟩
    exact (not_le_of_gt hq) (Finset.min'_le _ _ mem)
  let t : Tagged n:=⟨l,⟨u,lattice_of_position p.val l lives,ch⟩⟩
  refine ⟨t,Subtype.ext (position_injective ?_)⟩
  rw [read_parameter]
  exact e.symm

noncomputable def ordinaryEquiv (n : ℕ) : Tagged n ≃ Ordinary n :=
  Equiv.ofBijective fromParameter ⟨fromParameter_injective n,fromParameter_surjective n⟩

end ThreeRays.Charts


namespace ThreeRays.Charts

def SampleCertificate : Prop :=
  ∀ l : Fin 120, ∀ s : Fin 1440, decide (chosen l (2*density) s.val)=inCatalog l s.val

theorem chosen_ranges (cert : SampleCertificate) {n : ℕ} (hn : 0<n) (l : Fin 120) (u : Fin n) :
    chosen l n u.val ↔ ∃ i : ArcIndex, arcChart i=l ∧ window (arc i) n u.val := by
  have bound:=phase_bounded n hn u
  let s : Fin 1440:=⟨(phase n u.val).toNat,by omega⟩
  have e:=(cert l s)
  have cast : (s.val:ℤ)=phase n u.val := by dsimp [s];omega
  rw [cast] at e
  rw [chosen_phase l n u.val (by omega)]
  have d : chosen l (2*density) (phase n u.val) ↔ inCatalog l (phase n u.val)=true := by
    rw [←e,decide_eq_true_eq]
  rw [d,catalog_iff]
  apply exists_congr
  intro i
  rw [window_sample _ (arc_bounds _ (arc_mem i)) _ hn]

abbrev IntervalParam (n : ℕ) (i : ArcIndex) := {u : Fin n // (arc i).divisor∣n ∧ window (arc i) n u.val}
abbrev IntervalTags (n : ℕ) := (i : ArcIndex) × IntervalParam n i

def toChart (cert : SampleCertificate) {n : ℕ} (hn : 0<n) (k : IntervalTags n) : Tagged n :=
  ⟨arcChart k.1,k.2.val,(lattice_arc k.1 n).2 k.2.property.1,
    (chosen_ranges cert hn _ _).2 ⟨k.1,rfl,k.2.property.2⟩⟩

theorem byRange_inj (cert : SampleCertificate) {n : ℕ} (hn : 0<n) : Function.Injective (toChart cert hn) := by
  intro k j h
  have same:=congrArg (fun t : Tagged n=>t.1.val) h
  have point:=congrArg (fun t : Tagged n=>t.2.val) h
  change (arc k.1).id=(arc j.1).id at same
  change k.2.val=j.2.val at point
  have a:=(window_sample _ (arc_bounds _ (arc_mem k.1)) n hn _).1 k.2.property.2
  have b:=(window_sample _ (arc_bounds _ (arc_mem j.1)) n hn _).1 j.2.property.2
  rw [point] at a
  have id:=unique_arc same a b
  obtain ⟨ki,u⟩:=k
  obtain ⟨ji,v⟩:=j
  change ki=ji at id
  subst ji
  have uv : u=v:=Subtype.ext point
  rw [uv]

theorem byRange_surj (cert : SampleCertificate) {n : ℕ} (hn : 0<n) : Function.Surjective (toChart cert hn) := by
  rintro ⟨l,⟨u,ad,ch⟩⟩
  obtain ⟨i,h,w⟩:=(chosen_ranges cert hn l u).1 ch
  subst l
  exact ⟨⟨i,u,(lattice_arc i n).1 ad,w⟩,rfl⟩

noncomputable def byRange (cert : SampleCertificate) {n : ℕ} (hn : 0<n) : IntervalTags n ≃ Ordinary n :=
  (Equiv.ofBijective (toChart cert hn) ⟨byRange_inj cert hn,byRange_surj cert hn⟩).trans (ordinaryEquiv n)

lemma interval_card (n : ℕ) (hn : 0<n) (i : ArcIndex) :
    (Nat.card (IntervalParam n i):ℤ)=countArc (arc i) n := by
  by_cases h : (arc i).divisor∣n
  · let e : IntervalParam n i ≃ Window (arc i) n :=
      Equiv.subtypeEquivRight (fun _=>and_iff_right h)
    rw [Nat.card_congr e,window_card _ (arc_bounds _ (arc_mem i)) n hn]
    simp [countArc,upperCut,lowerCut,Nat.mod_eq_zero_of_dvd h]
  · letI : IsEmpty (IntervalParam n i) := ⟨fun u=>h u.property.1⟩
    rw [Nat.card_of_isEmpty]
    simp [countArc,show n%(arc i).divisor≠0 from fun e=>h (Nat.dvd_of_mod_eq_zero e)]

theorem ordinary_card (cert : SampleCertificate) (n : ℕ) (hn : 0<n) :
    (Nat.card (Ordinary n):ℤ)=ordinaryCount n := by
  rw [←Nat.card_congr (byRange cert hn)]
  change (Nat.card ((i : ArcIndex) × IntervalParam n i):ℤ)=_
  rw [Nat.card_sigma,Nat.cast_sum]
  simp_rw [interval_card n hn]
  unfold ordinaryCount
  rw [←List.sum_ofFn]
  congr 1

end ThreeRays.Charts


namespace ThreeRays.AngularGrid

/-- For a fixed pair of thirtieth roots the six-root test is linear in the
third root. Codes thirty and thirty-one denote every root and no root. -/
def solutionRows : Array ℕ := #[0x22190a63a12a5b1ae7c2329d2b6be33adf3a0,0x1fffcbf47d7fffe11fffffafff7fff3fffffd,0x3e0f8cbffb1df8fe7ffd7f6ffffffff3fd7ffc,0x3ff008a96c25ffd7f6ffefffff1ffff3ffebfb,0x3fbe00ae9d6dfbfffffe3ffffffffff3fffffa,0x339ce7d9ce739ce739ce739ce739ce739ce739,0x3ffac0a0fff7fffffafffffffffffff3fffff8,0x2df8acbf077fffff7ffffffd7ffffff3fffff7,0x3f2724bf083ffff3fffeffffff5ffff3fffef6,0x270620a3ffc1fefffcffffbffffafff3fc7ff5,0x3ffffcbffffe0ffffffffffffffffff3fffff4,0x3edf9cbfffc3f07ffffff9ffffffd7f3fffeb3,0x3ff4fcbff8bfff83ffffffffff7ffff3ffdbf2,0x1cbffcbf1ffffffc1fff7ffe7ffffff3fbfff1,0x1bf47ca4ffc5ffffe0fffbfffffbfff38fd7f0,0x3ffffcbfffffffffff07fffffffffff3ffffef,0x3e9f98bff8fffffc3ff83fffff9ffeb3fb7e2e,0x3ff3fcbffffff17fe1ffc1ffffffdff3ffce0d,0x3e8ffcbfffc7fffffffffe0ffffcfff3faffec,0x13fffcbf27fffffc5ffffff07fbffff37fc7eb,0x3ffffcbfffffffffffffffff83fffff3ffffea,0x3ff37cbff93fff8ffff8bff0fc1ffef3693969,0xffffcbfffc9ffffe3fffe2fffe0eff35833e8,0x3ffffcbffffff27fffffc7ffffe107f336fd07,0x3ffffcbffffffffffff93ffffc7ff832e4ffe6,0xa5294a5294a5294a5294a5294a5297c5294a5,0x3ffffcbfffffffffe6fffff3fd095c32010fe4,0x3e4ffcbfffcdfffcfffa3e9ffd8e8d73c07fe3,0x3ff27cbfffffffa3e9ffd7f6fe12fff3bf83e2,0x3ffffcbff9fff4fffffb5dfffe7fb7f3fffc01]
def fastGrid (a b c : Fin 30) : Bool :=
  let k:=(solutionRows[a.val]! >>> (5*b.val))%32
  k==30 || k==c.val

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 17000 in
theorem fast_grid_exact : ∀ a b c : Fin 30, gridTest a b c=fastGrid a b c := by decide +kernel

end ThreeRays.AngularGrid


namespace ThreeRays.AngularGrid

def listed (a b c : ℕ) : Bool :=
  match a with
  | 8 => (b==39 && c==26) || (b==44 && c==27)
  | 9 => (b==38 && c==26) || (b==46 && c==28)
  | 14 => (b==38 && c==27) || (b==51 && c==32)
  | 16 => (b==39 && c==28) || (b==52 && c==33)
  | 21 => (b==44 && c==32) || (b==52 && c==34)
  | 22 => (b==46 && c==33) || (b==51 && c==34)
  | 26 => (b==8 && c==39) || (b==9 && c==38) || (b==32 && c==33) || (b==33 && c==32)
  | 27 => (b==8 && c==44) || (b==14 && c==38) || (b==28 && c==34) || (b==34 && c==28)
  | 28 => (b==9 && c==46) || (b==16 && c==39) || (b==27 && c==34) || (b==34 && c==27)
  | 32 => (b==14 && c==51) || (b==21 && c==44) || (b==26 && c==33) || (b==33 && c==26)
  | 33 => (b==16 && c==52) || (b==22 && c==46) || (b==26 && c==32) || (b==32 && c==26)
  | 34 => (b==21 && c==52) || (b==22 && c==51) || (b==27 && c==28) || (b==28 && c==27)
  | 38 => (b==26 && c==9) || (b==27 && c==14)
  | 39 => (b==26 && c==8) || (b==28 && c==16)
  | 44 => (b==27 && c==8) || (b==32 && c==21)
  | 46 => (b==28 && c==9) || (b==33 && c==22)
  | 51 => (b==32 && c==14) || (b==34 && c==22)
  | 52 => (b==33 && c==16) || (b==34 && c==21)
  | _ => false

def exceptional (a b c : Fin 60) : Bool :=
  gridTest (residue a.val) (residue b.val) (residue c.val) &&
    !decide (liftIndices 60 (24*a.val) (24*b.val) (24*c.val)) &&
    decide (proper 60 a.val b.val c.val)

/-- Every exceptional proper intersection on the sixty-grid, including the
ordering imposed by the three different vertices. -/
def points : List (Fin 60 × Fin 60 × Fin 60) := [(8,39,26),(8,44,27),(9,38,26),(9,46,28),(14,38,27),(14,51,32),(16,39,28),(16,52,33),(21,44,32),(21,52,34),(22,46,33),(22,51,34),(26,8,39),(26,9,38),(26,32,33),(26,33,32),(27,8,44),(27,14,38),(27,28,34),(27,34,28),(28,9,46),(28,16,39),(28,27,34),(28,34,27),(32,14,51),(32,21,44),(32,26,33),(32,33,26),(33,16,52),(33,22,46),(33,26,32),(33,32,26),(34,21,52),(34,22,51),(34,27,28),(34,28,27),(38,26,9),(38,27,14),(39,26,8),(39,28,16),(44,27,8),(44,32,21),(46,28,9),(46,33,22),(51,32,14),(51,34,22),(52,33,16),(52,34,21)]

lemma points_card : points.length=48 ∧ points.Nodup := by decide +kernel

set_option maxHeartbeats 2800000 in
lemma point_membership (a b c : Fin 60) :
    listed a.val b.val c.val=true ↔ (a,b,c)∈points := by
  obtain ⟨a,ha⟩:=a
  interval_cases a <;> norm_num [listed,points,Prod.mk.injEq,Fin.ext_iff] <;> tauto


/-- There is a single possible residue modulo thirty, except when every
choice or no choice solves the linear equation for the third direction. -/
def bucket (a b : Fin 60) : ℕ :=
  (solutionRows[(residue a.val).val]! >>> (5*(residue b.val).val))%32

def possible (a b : Fin 60) : List (Fin 60) :=
  let k:=bucket a b
  if k=30 then List.finRange 60
  else if hk : k<30 then [⟨k,by omega⟩,⟨k+30,by omega⟩] else []

lemma possible_iff (a b c : Fin 60) :
    fastGrid (residue a.val) (residue b.val) (residue c.val)=true ↔ c∈possible a b := by
  change ((bucket a b==30) || (bucket a b==c.val%30))=true ↔ _
  unfold possible
  by_cases all : bucket a b=30
  · simp [all]
  by_cases small : bucket a b<30
  · simp [all,small,Fin.ext_iff]
    have h:=c.isLt
    omega
  · simp [all,small]
    omega

def testPossible (a b : Fin 60) : Bool :=
  (possible a b).all (fun c=>decide (exceptional a b c=true → listed a.val b.val c.val=true))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
lemma checked_possible : ∀ a b, testPossible a b=true := by decide +kernel

def primitivePoint (p : Fin 60 × Fin 60 × Fin 60) : Bool :=
  exceptional p.1 p.2.1 p.2.2 && decide (Nat.gcd 60 (Nat.gcd p.1.val (Nat.gcd p.2.1.val p.2.2.val))=1)

lemma primitive_table : points.all primitivePoint=true := by decide +kernel

lemma checked_points (p : Fin 60 × Fin 60 × Fin 60) (hp : p∈points) :
    exceptional p.1 p.2.1 p.2.2=true ∧ Nat.gcd 60 (Nat.gcd p.1.val (Nat.gcd p.2.1.val p.2.2.val))=1 := by
  have e:=List.all_eq_true.mp primitive_table p hp
  simpa only [primitivePoint,Bool.and_eq_true,decide_eq_true_eq] using e

lemma full_grid (a b c : Fin 60) : exceptional a b c=listed a.val b.val c.val := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    have g : gridTest (residue a.val) (residue b.val) (residue c.val)=true := by
      have hh:=h
      simp only [exceptional,Bool.and_eq_true] at hh
      exact hh.1.1
    rw [fast_grid_exact] at g
    have e:=checked_possible a b
    unfold testPossible at e
    have p:=List.all_eq_true.mp e c ((possible_iff a b c).1 g)
    exact (of_decide_eq_true p) h
  · intro h
    exact (checked_points _ ((point_membership _ _ _).1 h)).1

lemma full_coordinates (a b c : Fin 60) :
    listed a.val b.val c.val=true → Nat.gcd 60 (Nat.gcd a.val (Nat.gcd b.val c.val))=1 :=
  fun h=>(checked_points _ ((point_membership _ _ _).1 h)).2

end ThreeRays.AngularGrid


namespace ThreeRays.AngularGrid

lemma exact_scale {n : ℕ} (i : Fin n) (h : n∣60*i.val) :
    60*i.val=n*(grid60 i).val := by rw [Nat.mul_comm n,grid_exact i h]

lemma exact_scale24 {n : ℕ} (i : Fin n) (h : n∣60*i.val) :
    60*(24*i.val)=n*(24*(grid60 i).val) := by
  calc 60*(24*i.val)=24*(60*i.val) := by ring
       _=24*(n*(grid60 i).val) := by rw [exact_scale i h]
       _=_ := by ring

theorem proper_transfer {n : ℕ} (hn : 0<n) (i j k : Fin n)
    (hi : n∣60*i.val) (hj : n∣60*j.val) (hk : n∣60*k.val) :
    proper n i.val j.val k.val ↔ proper 60 (grid60 i).val (grid60 j).val (grid60 k).val := by
  rw [←rescale_proper 60 n _ _ _ (by decide),←rescale_proper n 60 _ _ _ hn,
    exact_scale i hi,exact_scale j hj,exact_scale k hk,Nat.mul_comm 60 n]

theorem family_transfer {n : ℕ} (hn : 0<n) (i j k : Fin n)
    (hi : n∣60*i.val) (hj : n∣60*j.val) (hk : n∣60*k.val) :
    liftIndices n (24*i.val) (24*j.val) (24*k.val) ↔
      liftIndices 60 (24*(grid60 i).val) (24*(grid60 j).val) (24*(grid60 k).val) := by
  rw [←rescale_parameter 60 n _ _ _ (by decide),←rescale_parameter n 60 _ _ _ hn,
    exact_scale24 i hi,exact_scale24 j hj,exact_scale24 k hk,Nat.mul_comm 60 n]

theorem full_denominator {n a b c : ℕ} (primitive : Nat.gcd 60 (Nat.gcd a (Nat.gcd b c))=1)
    (ha : 60∣n*a) (hb : 60∣n*b) (hc : 60∣n*c) : 60∣n := by
  have d:=Nat.dvd_gcd (show 60∣n*60 from dvd_mul_left _ _) (Nat.dvd_gcd ha (Nat.dvd_gcd hb hc))
  simpa only [Nat.gcd_mul_left,primitive,Nat.mul_one] using d

def lift60 {n : ℕ} (hn : 0<n) (hd : 60∣n) (i : Fin 60) : Fin n :=
  ⟨(n/60)*i.val,by
    have bound:=Nat.mul_lt_mul_of_pos_left i.isLt (show 0<n/60 by omega)
    rwa [Nat.div_mul_cancel hd] at bound⟩

lemma lift_exact {n : ℕ} (hn : 0<n) (hd : 60∣n) (i : Fin 60) :
    60*(lift60 hn hd i).val=n*i.val := by
  change 60*((n/60)*i.val)=n*i.val
  rw [←Nat.mul_assoc,Nat.mul_comm 60,Nat.div_mul_cancel hd]

lemma lift_divides {n : ℕ} (hn : 0<n) (hd : 60∣n) (i : Fin 60) :
    n∣60*(lift60 hn hd i).val := ⟨i.val,lift_exact hn hd i⟩

lemma grid_lift {n : ℕ} (hn : 0<n) (hd : 60∣n) (i : Fin 60) :
    grid60 (lift60 hn hd i)=i := by
  apply Fin.ext
  change 60*(lift60 hn hd i).val/n=i.val
  rw [lift_exact,Nat.mul_div_cancel_left _ hn]

lemma lift_grid {n : ℕ} (hn : 0<n) (hd : 60∣n) (i : Fin n) (h : n∣60*i.val) :
    lift60 hn hd (grid60 i)=i := by
  apply Fin.ext
  apply Nat.eq_of_mul_eq_mul_left (show 0<60 by decide)
  rw [lift_exact,exact_scale i h]

end ThreeRays.AngularGrid


namespace ThreeRays.AngularGrid
open ThreeRays.Model

def independent {n : ℕ} (i j k : Fin n) : Prop :=
  proper n i.val j.val k.val ∧ ¬liftIndices n (24*i.val) (24*j.val) (24*k.val) ∧
    determinant (0,i) (1,j) (2,k)=0

theorem independent_iff {n : ℕ} (hn : 0<n) (i j k : Fin n) :
    independent i j k ↔ (n∣60*i.val ∧ n∣60*j.val ∧ n∣60*k.val ∧
      listed (grid60 i).val (grid60 j).val (grid60 k).val=true) := by
  rw [independent,concurrency_iff_grid hn]
  constructor
  · rintro ⟨pr,np,h⟩
    obtain ⟨a,b,c,g⟩:=h.resolve_left np
    refine ⟨a,b,c,?_⟩
    rw [←full_grid,exceptional,Bool.and_eq_true,Bool.and_eq_true]
    exact ⟨⟨(grid_directions_iff _ _ _).1 g,by simpa using np ∘ (family_transfer hn i j k a b c).2⟩,
      by simpa using (proper_transfer hn i j k a b c).1 pr⟩
  · rintro ⟨a,b,c,h⟩
    rw [←full_grid,exceptional,Bool.and_eq_true,Bool.and_eq_true] at h
    obtain ⟨⟨g,np⟩,pr⟩:=h
    exact ⟨(proper_transfer hn i j k a b c).2 (by simpa using pr),
      fun e=> (show ¬_ from by simpa using np) ((family_transfer hn i j k a b c).1 e),
      Or.inr ⟨a,b,c,(grid_directions_iff _ _ _).2 g⟩⟩

abbrev T (n : ℕ) := Fin n × Fin n × Fin n
abbrev Exceptional (n : ℕ) := {t : T n // independent t.1 t.2.1 t.2.2}
abbrev OnList := {t : T 60 // listed t.1.val t.2.1.val t.2.2.val=true}

theorem forces_sixty {n : ℕ} (hn : 0<n) (p : Exceptional n) : 60∣n := by
  obtain ⟨a,b,c,h⟩:=(independent_iff hn _ _ _).1 p.property
  exact full_denominator (full_coordinates _ _ _ h)
    (by rw [←exact_scale _ a];exact dvd_mul_right _ _)
    (by rw [←exact_scale _ b];exact dvd_mul_right _ _)
    (by rw [←exact_scale _ c];exact dvd_mul_right _ _)

noncomputable def listedEquiv (n : ℕ) (hn : 0<n) (hd : 60∣n) : Exceptional n ≃ OnList where
  toFun p:=⟨(grid60 p.val.1,grid60 p.val.2.1,grid60 p.val.2.2),
      ((independent_iff hn _ _ _).1 p.property).2.2.2⟩
  invFun p:=⟨(lift60 hn hd p.val.1,lift60 hn hd p.val.2.1,lift60 hn hd p.val.2.2),
    (independent_iff hn _ _ _).2 ⟨lift_divides hn hd _,lift_divides hn hd _,lift_divides hn hd _,
      by simpa only [grid_lift] using p.property⟩⟩
  left_inv p:=by
    obtain ⟨⟨i,j,k⟩,pr⟩:=p
    obtain ⟨a,b,c,_⟩:=(independent_iff hn i j k).1 pr
    apply Subtype.ext
    change (lift60 hn hd (grid60 i),lift60 hn hd (grid60 j),lift60 hn hd (grid60 k))=(i,j,k)
    rw [lift_grid hn hd i a,lift_grid hn hd j b,lift_grid hn hd k c]
  right_inv p:=by
    obtain ⟨⟨i,j,k⟩,pr⟩:=p
    apply Subtype.ext
    change (grid60 (lift60 hn hd i),grid60 (lift60 hn hd j),grid60 (lift60 hn hd k))=(i,j,k)
    rw [grid_lift,grid_lift,grid_lift]

lemma listed_membership (a b c : Fin 60) :
    listed a.val b.val c.val=true ↔ (a,b,c)∈points := point_membership a b c

theorem listed_card : Nat.card OnList=48 := by
  let U : Finset (T 60):=points.toFinset
  have eqv : OnList ≃ ↥U := Equiv.subtypeEquivRight (fun p=>by
    simp only [U,List.mem_toFinset]
    exact listed_membership _ _ _)
  rw [Nat.card_congr eqv,Nat.card_eq_finsetCard]
  exact (List.toFinset_card_of_nodup points_card.2).trans points_card.1

/-- The exceptional proper triples contribute exactly forty-eight when the
ray order is divisible by sixty and zero at every other order. -/
theorem exceptional_card (n : ℕ) (hn : 0<n) : Nat.card (Exceptional n)=(if 60∣n then 48 else 0) := by
  split_ifs with h
  · exact (Nat.card_congr (listedEquiv n hn h)).trans listed_card
  · letI : IsEmpty (Exceptional n) := ⟨fun p=>h (forces_sixty hn p)⟩
    exact Nat.card_of_isEmpty

end ThreeRays.AngularGrid


namespace ThreeRays.Charts
open ThreeRays.Model AngularGrid

def productGrid (n : ℕ) : T n ≃ Grid n where
  toFun p:=![p.1,p.2.1,p.2.2]
  invFun p:=(p 0,p 1,p 2)
  left_inv p:=rfl
  right_inv p:=by funext t;fin_cases t <;>rfl

def aligned {n : ℕ} (p : T n) : Prop := liftIndices n (24*p.1.val) (24*p.2.1.val) (24*p.2.2.val)

abbrev FamilyTriples (n : ℕ) := {p : T n // proper n p.1.val p.2.1.val p.2.2.val ∧ aligned p}
abbrev Crossings (n : ℕ) := {p : T n // proper n p.1.val p.2.1.val p.2.2.val ∧
  determinant (0,p.1) (1,p.2.1) (2,p.2.2)=0}

lemma product_position {n : ℕ} (p : T n) :
    position (productGrid n p)=coordinates p.1.val p.2.1.val p.2.2.val := by
  funext t;fin_cases t <;>rfl

def familyChart (n : ℕ) (hn : 0<n) : FamilyTriples n ≃ Ordinary n := by
  apply Equiv.subtypeEquiv (productGrid n)
  intro p
  rw [geometric_conditions,product_position]
  change (_ ∧ liftIndices n _ _ _) ↔ (_ ∧ ∃ l : Fin 120, _)
  rw [indexed_coverage hn p.1 p.2.1 p.2.2]
  apply and_congr_right
  intro _
  apply exists_congr
  intro l
  exact param_chart _ _ _ _ _

lemma concurrent_of_aligned {n : ℕ} (hn : 0<n) {p : T n} (h : aligned p) :
    determinant (0,p.1) (1,p.2.1) (2,p.2.2)=0 :=
  (concurrency_iff_grid hn _ _ _).2 (Or.inl h)

noncomputable def splitCrossings (n : ℕ) (hn : 0<n) :
    Crossings n ≃ FamilyTriples n ⊕ Exceptional n := by
  classical
  exact {
    toFun := fun p=>if h : aligned p.val
      then Sum.inl ⟨p.val,p.property.1,h⟩
      else Sum.inr ⟨p.val,p.property.1,h,p.property.2⟩
    invFun := fun x=>match x with
      | Sum.inl p=>⟨p.val,p.property.1,concurrent_of_aligned hn p.property.2⟩
      | Sum.inr p=>⟨p.val,p.property.1,p.property.2.2⟩
    left_inv := by
      intro p
      by_cases h : aligned p.val <;> simp [h]
    right_inv := by
      intro x
      rcases x with p|p
      · exact dif_pos p.property.2
      · exact dif_neg p.property.2.1
  }

theorem crossings_count (cert : SampleCertificate) (n : ℕ) (hn : 0<n) :
    4*(Nat.card (Crossings n):ℤ)=(tripleRow n).1*n+(tripleRow n).2 := by
  letI : Finite (FamilyTriples n) := Finite.of_injective _ Subtype.val_injective
  letI : Finite (Exceptional n) := Finite.of_injective _ Subtype.val_injective
  have e:=Nat.card_congr (splitCrossings n hn)
  rw [Nat.card_sum,Nat.card_congr (familyChart n hn),exceptional_card n hn] at e
  rw [e,Nat.cast_add,ordinary_card cert n hn]
  have c : ((if 60∣n then 48 else 0 : ℕ):ℤ)=extraCount n := by
    unfold extraCount
    by_cases h : n%60=0
    · simp [h,Nat.dvd_of_mod_eq_zero h]
    · simp [h,show ¬60∣n from fun d=>h (Nat.mod_eq_zero_of_dvd d)]
  rw [c]
  exact arc_formula n

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2200000 in
theorem triple_from_certificate (cert : SampleCertificate) : ThreeRays.Reduction.H3 := by
  intro n hn
  dsimp only [ThreeRays.Reduction.H3]
  trans 4*(Nat.card (Crossings n):ℤ)
  · apply congrArg (fun v : ℕ=>4*(v:ℤ))
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    rintro ⟨i,j,k⟩
    change (_ ∧ _ ∧ _ ∧ _) ↔ proper n i.val j.val k.val ∧ _
    rw [six_root_criterion,proper]
    change (AngularGrid.hit n 0 i.val 1 j.val ∧ AngularGrid.hit n 0 i.val 2 k.val ∧ AngularGrid.hit n 1 j.val 2 k.val ∧ _) ↔ _
    tauto
  · rw [crossings_count cert n (by omega)]
    unfold tripleRow
    have a : n%12=(n%120)%12 := by omega
    have b : n%24=(n%120)%24 := by omega
    rw [a,b]
    generalize h : n%120=r
    have hr : r<120 := h ▸ Nat.mod_lt n (by decide)
    interval_cases r <;> norm_num [sub_eq_add_neg]

end ThreeRays.Charts


namespace ThreeRays.Charts.Small

lemma scaled_range (r : Arc) (u : ℤ) : sampleRange r u=sampleRange r (30*phase 1440 u) := by
  have lo:=phase_cut 1440 u r.lo (by decide)
  have hi:=phase_cut 1440 u r.hi (by decide)
  change (24*u<r.lo*1440 ↔ phase 1440 u<2*r.lo) ∧ (24*u=r.lo*1440 ↔ phase 1440 u=2*r.lo) at lo
  change (24*u<r.hi*1440 ↔ phase 1440 u<2*r.hi) ∧ (24*u=r.hi*1440 ↔ phase 1440 u=2*r.hi) at hi
  apply Bool.eq_iff_iff.mpr
  unfold sampleRange
  split_ifs <;> simp <;> omega

lemma scaled_catalog (l : Fin 120) (u : ℤ) : inCatalog l u=inCatalog l (30*phase 1440 u) := by
  unfold inCatalog
  congr 1
  funext r
  rw [scaled_range r u]

lemma complete_short : SampleCertificate := by
  intro l s
  have lower:=phase_cut 1440 s.val 0 (by decide)
  have upper:=phase_cut 1440 s.val 24 (by decide)
  have bound:=s.isLt
  norm_num [density] at lower upper
  let j : Fin 48:=⟨(phase 1440 s.val).toNat,by omega⟩
  have val : (j.val:ℤ)=phase 1440 s.val := by dsimp [j];omega
  have sam:= sample48 l j
  rw [val] at sam
  have eq : decide (chosen l 1440 s.val)=decide (chosen l 48 (phase 1440 s.val)) :=
    Bool.decide_congr (chosen_phase l 1440 s.val (by decide))
  change decide (chosen l 1440 s.val)=inCatalog l s.val
  exact eq.trans (sam.trans (scaled_catalog l s.val).symm)

/-- After cancellation, every chart boundary has denominator dividing twenty-four. -/
theorem triple_count : ThreeRays.Reduction.H3 := triple_from_certificate complete_short

end ThreeRays.Charts.Small


namespace ThreeRays

/-- The edge-count recurrence and the residue table for the equilateral ray arrangement. -/
theorem complete_drawing : ThreeRays.Model.prediction :=
  ThreeRays.Reduction.main Edges.edge_crossing_formula PairCount.pair_crossing_formula Charts.Small.triple_count

end ThreeRays


/-! ## Vertex count (new for A338123)

Every vertex away from the three starting points lies on exactly one track of each pencil
through it, and on tracks of at least two pencils. Pencils `a` and `a+1` meet in a set of
points in bijection with the base pairs, and all three pencils meet in a set in bijection with
the base triples. Inclusion and exclusion over the three pencil pairs gives
`#vertices + 2 * #triples = 3 + 3 * #pairs`. -/
namespace ThreeRays.Vertices
open ThreeRays.Model ThreeRays.Edges Set

def onPencil (n : ℕ) (a : Fin 3) (z : ℂ) : Prop := ∃ r : Tracks n, r.val.1 = a ∧ z ∈ trace r.val

def pairSet (n : ℕ) (a : Fin 3) : Set ℂ :=
  {z | z ∉ range origin ∧ onPencil n a z ∧ onPencil n (a+1) z}

def tripleSet (n : ℕ) : Set ℂ := {z | z ∉ range origin ∧ ∀ a, onPencil n a z}

theorem same_track {n : ℕ} {z : ℂ} (away : z ∉ range origin) {r s : Tracks n}
    (hr : z ∈ trace r.val) (hs : z ∈ trace s.val) (e : r.val.1 = s.val.1) : r = s := by
  by_contra d
  exact (distinct_tracks_cross r s d away hr hs).1 e

theorem bundle_self {n : ℕ} (r : Tracks n) : bundle r.val.1 (localIndex r) = r := rfl

theorem bundle_of_pencil {n : ℕ} {a : Fin 3} {r : Tracks n} (h : r.val.1 = a) :
    bundle a (localIndex r) = r := by
  subst h
  rfl

theorem bundle_injective {n : ℕ} (a : Fin 3) : Function.Injective (bundle (n := n) a) := by
  intro i j h
  have := congrArg (fun r : Tracks n => r.val.2) h
  exact Subtype.ext this

theorem bundle_pencil {n : ℕ} (a : Fin 3) (i : DirectionIndex n) : (bundle a i).val.1 = a := rfl

/-- The non-origin vertices are the points on two pencils. -/
theorem vertex_split (n : ℕ) :
    vertex n = range origin ∪ (pairSet n 0 ∪ pairSet n 1 ∪ pairSet n 2) := by
  ext z
  by_cases away : z ∈ range origin
  · exact ⟨fun _ => Or.inl away, fun _ => Or.inl away⟩
  constructor
  · intro hz
    right
    rcases hz with o | ⟨r0, s0, hr0, hs0, _⟩
    · exact absurd o away
    obtain ⟨r, er⟩ := track_cover r0
    have hr : z ∈ trace r.val := er ▸ hr0
    obtain ⟨s, rs, hs⟩ := (vertex_neighbor r away hr).1 (Or.inr ⟨r0, s0, hr0, hs0, by assumption⟩)
    have d := (distinct_tracks_cross r s rs away hr hs).1
    have cases3 : ∀ a b : Fin 3, a ≠ b → b = a+1 ∨ a = b+1 := by decide
    have mem : ∀ a : Fin 3, z ∈ pairSet n a → z ∈ pairSet n 0 ∪ pairSet n 1 ∪ pairSet n 2 := by
      intro a h
      fin_cases a
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    rcases cases3 _ _ d with e | e
    · exact mem r.val.1 ⟨away, ⟨r, rfl, hr⟩, ⟨s, e, hs⟩⟩
    · exact mem s.val.1 ⟨away, ⟨s, rfl, hs⟩, ⟨r, e, hr⟩⟩
  · rintro (o | h)
    · exact absurd o away
    have pair : ∀ a : Fin 3, z ∈ pairSet n a → z ∈ vertex n := by
      rintro a ⟨_, ⟨r, er, hr⟩, ⟨s, es, hs⟩⟩
      have rs : r ≠ s := by
        intro e
        rw [e, es] at er
        exact (by decide : ∀ b : Fin 3, b+1 ≠ b) a er
      exact (vertex_neighbor r away hr).2 ⟨s, rs, hs⟩
    rcases h with (h | h) | h
    · exact pair 0 h
    · exact pair 1 h
    · exact pair 2 h

theorem pair_inter {n : ℕ} {a b : Fin 3} (hab : a ≠ b) :
    pairSet n a ∩ pairSet n b = tripleSet n := by
  ext z
  constructor
  · rintro ⟨⟨away, ha, ha1⟩, ⟨_, hb, hb1⟩⟩
    refine ⟨away, fun c => ?_⟩
    have cover : ∀ a b c : Fin 3, a ≠ b → c = a ∨ c = a+1 ∨ c = b ∨ c = b+1 := by decide
    rcases cover a b c hab with rfl | rfl | rfl | rfl
    · exact ha
    · exact ha1
    · exact hb
    · exact hb1
  · rintro ⟨away, h⟩
    exact ⟨⟨away, h a, h (a+1)⟩, ⟨away, h b, h (b+1)⟩⟩

/-- The touching point of a base pair, placed on pencils `a` and `a+1`. -/
noncomputable def pairPoint {n : ℕ} (a : Fin 3) (p : BasePair n) : ℂ :=
  point (bundle a p.val.1).val (crossTime (bundle a p.val.1) (bundle (a+1) p.val.2))

theorem pairPoint_spec {n : ℕ} (a : Fin 3) (p : BasePair n) :
    pairPoint a p ∉ range origin ∧ pairPoint a p ∈ trace (bundle a p.val.1).val ∧
      pairPoint a p ∈ trace (bundle (a+1) p.val.2).val :=
  touch_point ((between a _ _).2 p.property)

theorem pairPoint_injective {n : ℕ} (a : Fin 3) : Function.Injective (pairPoint (n := n) a) := by
  intro p q h
  have hp := pairPoint_spec a p
  have hq := pairPoint_spec a q
  rw [h] at hp
  have e1 := same_track hp.1 hp.2.1 hq.2.1 rfl
  have e2 := same_track hp.1 hp.2.2 hq.2.2 rfl
  exact Subtype.ext (Prod.ext (bundle_injective a e1) (bundle_injective (a+1) e2))

theorem pairPoint_range {n : ℕ} (a : Fin 3) : range (pairPoint (n := n) a) = pairSet n a := by
  ext z
  constructor
  · rintro ⟨p, rfl⟩
    have hp := pairPoint_spec a p
    exact ⟨hp.1, ⟨_, rfl, hp.2.1⟩, ⟨_, rfl, hp.2.2⟩⟩
  · rintro ⟨away, ⟨r, er, hr⟩, ⟨s, es, hs⟩⟩
    have rs : r ≠ s := by
      intro e
      rw [e, es] at er
      exact (by decide : ∀ b : Fin 3, b+1 ≠ b) a er
    have t : touches r s := ⟨rs, z, away, hr, hs⟩
    rw [← bundle_of_pencil er, ← bundle_of_pencil es] at t
    refine ⟨⟨(localIndex r, localIndex s), (between a _ _).1 t⟩, ?_⟩
    change point (bundle a (localIndex r)).val
      (crossTime (bundle a (localIndex r)) (bundle (a+1) (localIndex s))) = z
    rw [bundle_of_pencil er, bundle_of_pencil es]
    exact touching_position rs away hr hs

/-- The common point of a base triple. -/
noncomputable def triplePoint {n : ℕ} (p : BaseTriple n) : ℂ :=
  point (bundle 0 p.val.1).val (crossTime (bundle 0 p.val.1) (bundle 1 p.val.2.1))

theorem triplePoint_spec {n : ℕ} (p : BaseTriple n) :
    triplePoint p ∉ range origin ∧ triplePoint p ∈ trace (bundle 0 p.val.1).val ∧
      triplePoint p ∈ trace (bundle 1 p.val.2.1).val ∧
      triplePoint p ∈ trace (bundle 2 p.val.2.2).val := by
  obtain ⟨z, away, h0, h1, h2⟩ := p.property
  have d : bundle (n := n) 0 p.val.1 ≠ bundle 1 p.val.2.1 := by
    intro e
    exact (by decide : (0 : Fin 3) ≠ 1) (congrArg (fun r : Tracks n => r.val.1) e)
  have e := touching_position d away h0 h1
  unfold triplePoint
  rw [e]
  exact ⟨away, h0, h1, h2⟩

theorem triplePoint_injective {n : ℕ} : Function.Injective (triplePoint (n := n)) := by
  intro p q h
  have hp := triplePoint_spec p
  have hq := triplePoint_spec q
  rw [h] at hp
  have e0 := same_track hp.1 hp.2.1 hq.2.1 rfl
  have e1 := same_track hp.1 hp.2.2.1 hq.2.2.1 rfl
  have e2 := same_track hp.1 hp.2.2.2 hq.2.2.2 rfl
  exact Subtype.ext (Prod.ext (bundle_injective 0 e0)
    (Prod.ext (bundle_injective 1 e1) (bundle_injective 2 e2)))

theorem triplePoint_range {n : ℕ} : range (triplePoint (n := n)) = tripleSet n := by
  ext z
  constructor
  · rintro ⟨p, rfl⟩
    have hp := triplePoint_spec p
    refine ⟨hp.1, fun c => ?_⟩
    fin_cases c
    · exact ⟨_, rfl, hp.2.1⟩
    · exact ⟨_, rfl, hp.2.2.1⟩
    · exact ⟨_, rfl, hp.2.2.2⟩
  · rintro ⟨away, h⟩
    obtain ⟨r, er, hr⟩ := h 0
    obtain ⟨s, es, hs⟩ := h 1
    obtain ⟨t, et, ht⟩ := h 2
    have c : common (bundle 0 (localIndex r)) (bundle 1 (localIndex s)) (bundle 2 (localIndex t)) := by
      rw [bundle_of_pencil er, bundle_of_pencil es, bundle_of_pencil et]
      exact ⟨z, away, hr, hs, ht⟩
    refine ⟨⟨(localIndex r, localIndex s, localIndex t), c⟩, ?_⟩
    have d : r ≠ s := by
      intro e
      rw [e, es] at er
      exact (by decide : (1 : Fin 3) ≠ 0) er
    change point (bundle 0 (localIndex r)).val
      (crossTime (bundle 0 (localIndex r)) (bundle 1 (localIndex s))) = z
    rw [bundle_of_pencil er, bundle_of_pencil es]
    exact touching_position d away hr hs

instance {n : ℕ} : Finite (BasePair n) := Subtype.finite
instance {n : ℕ} : Finite (BaseTriple n) := Subtype.finite

theorem pair_ncard (n : ℕ) (a : Fin 3) : (pairSet n a).ncard = Nat.card (BasePair n) := by
  rw [← pairPoint_range a, ← Nat.card_coe_set_eq, Nat.card_range_of_injective (pairPoint_injective a)]

theorem triple_ncard (n : ℕ) : (tripleSet n).ncard = Nat.card (BaseTriple n) := by
  rw [← triplePoint_range, ← Nat.card_coe_set_eq, Nat.card_range_of_injective triplePoint_injective]

theorem pair_finite (n : ℕ) (a : Fin 3) : (pairSet n a).Finite := by
  rw [← pairPoint_range a]
  exact Set.finite_range _

theorem triple_finite (n : ℕ) : (tripleSet n).Finite := by
  rw [← triplePoint_range]
  exact Set.finite_range _

theorem vertex_count (n : ℕ) :
    Nat.card (vertex n) + 2 * Nat.card (BaseTriple n) = 3 + 3 * Nat.card (BasePair n) := by
  have hA := pair_finite n 0
  have hB := pair_finite n 1
  have hC := pair_finite n 2
  have AB := Set.ncard_union_add_ncard_inter _ _ hA hB
  rw [pair_inter (by decide), pair_ncard, pair_ncard, triple_ncard] at AB
  have ABC := Set.ncard_union_add_ncard_inter _ _ (hA.union hB) hC
  rw [Set.union_inter_distrib_right, pair_inter (by decide), pair_inter (by decide),
    Set.union_self, pair_ncard, triple_ncard] at ABC
  have disj : Disjoint (range origin) (pairSet n 0 ∪ pairSet n 1 ∪ pairSet n 2) := by
    rw [Set.disjoint_left]
    rintro z hz ((h | h) | h) <;> exact h.1 hz
  have hO : (range origin).ncard = 3 := by
    rw [← Nat.card_coe_set_eq, Nat.card_range_of_injective origin_injective, Nat.card_fin]
  have total := Set.ncard_union_eq disj (Set.finite_range origin) ((hA.union hB).union hC)
  rw [Nat.card_coe_set_eq, vertex_split, total, hO]
  omega

end ThreeRays.Vertices




namespace A338122Sweep
open Set Topology ThreeRays.Edges

noncomputable def sample (F : Finset ℝ) (g : Option ↥F) : ℝ :=
  (gap_nonempty univ univ_nonempty isOpen_univ F (subset_univ _) g).choose

theorem sample_mem (F : Finset ℝ) (g : Option ↥F) : sample F g ∈ gap univ F g :=
  (gap_nonempty univ univ_nonempty isOpen_univ F (subset_univ _) g).choose_spec

def Stable (F : Finset ℝ) (U : Set ℝ) : Prop :=
  ∀ g : Option ↥F, ∀ x y, x ∈ gap univ F g → y ∈ gap univ F g → (x ∈ U ↔ y ∈ U)

noncomputable def indicator (p : Prop) : ℤ := by
  classical
  exact if p then 1 else 0

theorem sum_indicator (α : Type) [Fintype α] (P : α → Prop) :
    ∑ i : α, indicator (P i) = (Nat.card {i // P i} : ℤ) := by
  classical
  simp only [indicator, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    mul_one, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- A stable open interval contributes one more sample than critical points. -/
theorem intervalWeight (F : Finset ℝ) {U : Set ℝ} (hne : U.Nonempty)
    (hop : IsOpen U) (hconv : OrdConnected U) (hst : Stable F U) :
    (∑ i : Option ↥F, indicator (sample F i ∈ U)) -
      (∑ i : ↥F, indicator ((i : ℝ) ∈ U)) = 1 := by
  classical
  let B := F.filter (· ∈ U)
  have same : U \ (F : Set ℝ) = U \ (B : Set ℝ) := by
    ext x
    simp only [mem_sdiff, Finset.mem_coe, B, Finset.mem_filter]
    tauto
  let I := {i : Option ↥F // sample F i ∈ U}
  let D := U \ (F : Set ℝ)
  let C (i : I) : Set D := Subtype.val ⁻¹' gap univ F i.val
  have hcover (x : D) : ∃ i, x ∈ C i := by
    obtain ⟨i, hi⟩ := gap_cover univ F (show x.val ∈ univ \ (F : Set ℝ)
      from ⟨mem_univ _, x.property.2⟩)
    exact ⟨⟨i, (hst i _ _ hi (sample_mem F i)).mp x.property.1⟩, hi⟩
  have huniq (x : D) (i j : I) (hi : x ∈ C i) (hj : x ∈ C j) : i = j :=
    Subtype.ext (gap_unique _ _ _ _ _ hi hj)
  have hopen (i : I) : IsOpen (C i) :=
    (gap_open _ isOpen_univ _ _).preimage continuous_subtype_val
  have hconn (i : I) : IsConnected (C i) := by
    have him : Subtype.val '' C i = gap univ F i.val := by
      ext x
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact hx
      · intro hx
        have hU := (hst i.val _ _ (sample_mem F i.val) hx).mp i.property
        have hxF := (gap_subset _ _ _ hx).2
        exact ⟨⟨x,hU,hxF⟩,hx,rfl⟩
    have hmem := sample_mem F i.val
    refine ⟨⟨⟨_,i.property,(gap_subset _ _ _ hmem).2⟩,hmem⟩, ?_⟩
    apply IsInducing.subtypeVal.isPreconnected_image.mp
    rw [him]
    exact gap_connected _ ordConnected_univ _ _
  let e : ConnectedComponents D ≃ I := open_partition_components C hcover huniq hopen hconn
  have hB : (B : Set ℝ) ⊆ U := fun _ hx => (Finset.mem_filter.mp hx).2
  have hcard : Nat.card I = B.card + 1 := by
    rw [← Nat.card_congr e]
    exact (congrArg (fun S : Set ℝ => Nat.card (ConnectedComponents ↥S)) same).trans
      (cut_component_count U hne hop hconv B hB)
  let ee : {i : ↥F // (i : ℝ) ∈ U} ≃ ↥B :=
    { toFun := fun i => ⟨i.val.val, Finset.mem_filter.mpr ⟨i.val.property,i.property⟩⟩
      invFun := fun b => ⟨⟨b.val,(Finset.mem_filter.mp b.property).1⟩,
        (Finset.mem_filter.mp b.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [sum_indicator, sum_indicator, Nat.card_congr ee, Nat.card_eq_finsetCard]
  change (Nat.card I : ℤ) - (B.card : ℤ) = 1
  push_cast [hcard]
  omega

/-- At a projected vertex, the cut point contributes one and no open gap does. -/
theorem pointWeight (F : Finset ℝ) {a : ℝ} (ha : a ∈ F) :
    (∑ i : Option ↥F, indicator (sample F i = a)) -
      (∑ i : ↥F, indicator ((i : ℝ) = a)) = -1 := by
  classical
  have hs (i : Option ↥F) : sample F i ≠ a := by
    intro he
    exact (gap_subset _ _ _ (sample_mem F i)).2 (he.symm ▸ ha)
  have hs' : (∑ i : Option ↥F, indicator (sample F i = a)) = 0 := by
    simp [indicator,hs]
  have hs'' : (∑ i : ↥F, indicator ((i : ℝ) = a)) = 1 := by
    rw [Finset.sum_eq_single (⟨a,ha⟩ : ↥F)]
    · simp [indicator]
    · intro b _ hb
      have hn : b.val ≠ a := fun e => hb (Subtype.ext e)
      simp [indicator,hn]
    · simp
  rw [hs',hs'']
  norm_num

/-- Evaluate at every open slab and subtract the evaluations at its cut coordinates. -/
noncomputable def weight (F : Finset ℝ) : (ℝ → ℤ) →+ ℤ where
  toFun f := (∑ i : Option ↥F, f (sample F i)) - ∑ i : ↥F, f i.val
  map_zero' := by simp
  map_add' f g := by simp only [Pi.add_apply, Finset.sum_add_distrib]; ring

/-- The fibre count gives the Euler characteristic after summing each interval once. -/
theorem eulerBySweep {Face Edge Vertex : Type} [Fintype Face] [Fintype Edge] [Fintype Vertex]
    (F : Finset ℝ) (face : Face → Set ℝ) (edge : Edge → Set ℝ) (vertex : Vertex → ℝ)
    (hf : ∀ i, (face i).Nonempty ∧ IsOpen (face i) ∧
      OrdConnected (face i) ∧ Stable F (face i))
    (he : ∀ i, (edge i).Nonempty ∧ IsOpen (edge i) ∧
      OrdConnected (edge i) ∧ Stable F (edge i))
    (hv : ∀ i, vertex i ∈ F)
    (slices : ∀ x, (∑ i : Face, indicator (x ∈ face i)) =
      (∑ i : Edge, indicator (x ∈ edge i)) +
      (∑ i : Vertex, indicator (x = vertex i)) + 1) :
    (Fintype.card Face : ℤ) - (Fintype.card Edge : ℤ) + Fintype.card Vertex = 1 := by
  classical
  have eq : (∑ i : Face, (fun x => indicator (x ∈ face i))) =
      (∑ i : Edge, (fun x => indicator (x ∈ edge i))) +
      (∑ i : Vertex, (fun x => indicator (x = vertex i))) + (fun _ => 1) := by
    funext x
    simpa using slices x
  have fact := congrArg (weight F) eq
  have faceWt (i : Face) : weight F (fun x => indicator (x ∈ face i)) = 1 :=
    intervalWeight F (hf i).1 (hf i).2.1 (hf i).2.2.1 (hf i).2.2.2
  have edgeWt (i : Edge) : weight F (fun x => indicator (x ∈ edge i)) = 1 :=
    intervalWeight F (he i).1 (he i).2.1 (he i).2.2.1 (he i).2.2.2
  have vertWt (i : Vertex) : weight F (fun x => indicator (x = vertex i)) = -1 :=
    pointWeight F (hv i)
  have oneWt : weight F (fun _ => 1) = 1 := by
    change (∑ _ : Option ↥F, (1 : ℤ)) - (∑ _ : ↥F, (1 : ℤ)) = 1
    simp [Fintype.card_option]
  simp only [map_add, map_sum, faceWt, edgeWt, vertWt, oneWt, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one, mul_neg] at fact
  linarith


/-- Disjoint nonempty open interval labels count the gaps between the blocked points. -/
theorem fibreCount {I : Type} (B : Finset ℝ) (U : I → Set ℝ)
    (op : ∀ i, IsOpen (U i)) (oc : ∀ i, OrdConnected (U i))
    (cov : ∀ y : ℝ, y ∉ B ↔ ∃ i, y ∈ U i)
    (unique : ∀ i j y, y ∈ U i → y ∈ U j → i = j) :
    Nat.card {i // (U i).Nonempty} = B.card + 1 := by
  classical
  let D : Set ℝ := Set.univ \ (B : Set ℝ)
  let V (j : {i // (U i).Nonempty}) : Set D := Subtype.val ⁻¹' U j.val
  let eq : ConnectedComponents D ≃ {i // (U i).Nonempty} := by
    apply open_partition_components V
    · intro x
      obtain ⟨i,hi⟩ := (cov x.val).mp x.property.2
      exact ⟨⟨i,x.val,hi⟩,hi⟩
    · intro x i j hi hj
      exact Subtype.ext (unique i.val j.val x.val hi hj)
    · intro i
      exact (op i.val).preimage continuous_subtype_val
    · intro i
      have eq : Subtype.val '' V i = U i.val := by
        ext y
        constructor
        · rintro ⟨x,hx,rfl⟩
          exact hx
        · intro hy
          exact ⟨⟨y,mem_univ _, (cov y).mpr ⟨i.val,hy⟩⟩,hy,rfl⟩
      obtain ⟨y,hy⟩ := i.property
      refine ⟨⟨⟨y,mem_univ _, (cov y).mpr ⟨i.val,hy⟩⟩,hy⟩, ?_⟩
      apply IsInducing.subtypeVal.isPreconnected_image.mp
      rw [eq]
      exact (oc i.val).isPreconnected
  rw [← Nat.card_congr eq]
  exact cut_component_count univ univ_nonempty isOpen_univ ordConnected_univ B (subset_univ _)


end A338122Sweep

namespace A338122Sweep
open Set Topology ThreeRays.Edges

theorem gapSign {F : Finset ℝ} (g : Option ↥F) {x y r : ℝ}
    (hx : x ∈ gap univ F g) (hy : y ∈ gap univ F g) (hr : r ∈ F) :
    (r < x ↔ r < y) ∧ (x < r ↔ y < r) := by
  cases g with
  | none =>
    have hx' := ((gap_none _ _ _).mp hx).2 r hr
    have hy' := ((gap_none _ _ _).mp hy).2 r hr
    exact ⟨iff_of_true hx' hy', iff_of_false (not_lt_of_gt hx') (not_lt_of_gt hy')⟩
  | some b =>
    obtain ⟨⟨_,hx₁⟩,hx₂⟩ := (gap_some _ _ _ _).mp hx
    obtain ⟨⟨_,hy₁⟩,hy₂⟩ := (gap_some _ _ _ _).mp hy
    by_cases h : r < b.val
    · exact ⟨iff_of_true (hx₁ r hr h) (hy₁ r hr h), iff_of_false
        (not_lt_of_gt (hx₁ r hr h)) (not_lt_of_gt (hy₁ r hr h))⟩
    · have hx' := hx₂.trans_le (not_lt.mp h)
      have hy' := hy₂.trans_le (not_lt.mp h)
      exact ⟨iff_of_false (not_lt_of_gt hx') (not_lt_of_gt hy'), iff_of_true hx' hy'⟩

/-- The sign of an affine expression changes only at its root. -/
theorem affineStable {F : Finset ℝ} (a b : ℝ) (h : a ≠ 0 → -b / a ∈ F) :
    Stable F {x | 0 < a * x + b} := by
  intro g x y hx hy
  change (0 < a*x+b ↔ 0 < a*y+b)
  rcases lt_trichotomy a 0 with hn | rfl | hp
  · have he (r : ℝ) : (0 < a*r+b) ↔ r < -b/a := by
      rw [lt_div_iff_of_neg hn]
      constructor <;> intro hh <;> linarith
    rw [he,he]
    exact (gapSign g hx hy (h hn.ne)).2
  · simp
  · have he (r : ℝ) : (0 < a*r+b) ↔ -b/a < r := by
      rw [div_lt_iff₀ hp]
      constructor <;> intro hh <;> linarith
    rw [he,he]
    exact (gapSign g hx hy (h hp.ne')).1

theorem finiteBetween (L U : Finset ℝ) (h : ∀ a ∈ L, ∀ b ∈ U, a < b) :
    ∃ t : ℝ, (∀ a ∈ L, a < t) ∧ (∀ b ∈ U, t < b) := by
  by_cases hl : L.Nonempty
  · by_cases hu : U.Nonempty
    · obtain ⟨t,hat,hbt⟩ := exists_between (h _ (L.max'_mem hl) _ (U.min'_mem hu))
      exact ⟨t,fun a ha => (L.le_max' a ha).trans_lt hat,
        fun b hb => hbt.trans_le (U.min'_le b hb)⟩
    · refine ⟨L.max' hl + 1, fun a ha => ?_, fun b hb => (hu ⟨b,hb⟩).elim⟩
      linarith [L.le_max' a ha]
  · by_cases hu : U.Nonempty
    · refine ⟨U.min' hu - 1, fun a ha => (hl ⟨a,ha⟩).elim, fun b hb => ?_⟩
      linarith [U.min'_le b hb]
    · exact ⟨0,fun a ha => (hl ⟨a,ha⟩).elim, fun b hb => (hu ⟨b,hb⟩).elim⟩

theorem betweenLines {L U : Type} [Fintype L] [Fintype U]
    (lo : L → ℝ) (hi : U → ℝ) :
    (∃ y, (∀ l, lo l < y) ∧ (∀ u, y < hi u)) ↔ (∀ l u, lo l < hi u) := by
  classical
  constructor
  · rintro ⟨y,hl,hu⟩ l u
    exact (hl l).trans (hu u)
  · intro h
    obtain ⟨y,hl,hu⟩ := finiteBetween (Finset.univ.image lo) (Finset.univ.image hi) (by
      rintro a ha b hb
      obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hb
      exact h l u)
    exact ⟨y,fun l => hl (lo l) (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
      fun u => hu (hi u) (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩

/-- Feasibility of a vertical section only changes at crossings of its bounds. -/
theorem stableBetweenLines {L U : Type} [Fintype L] [Fintype U]
    (F : Finset ℝ) (a b : L → ℝ) (c d : U → ℝ)
    (cross : ∀ l u, c u - a l ≠ 0 → -(d u-b l)/(c u-a l) ∈ F) :
    Stable F {x | ∃ y, (∀ l, a l*x+b l < y) ∧ (∀ u, y < c u*x+d u)} := by
  intro g x y hx hy
  simp only [mem_ofPred_eq, betweenLines]
  have h (l : L) (u : U) (r : ℝ) :
      (a l*r+b l < c u*r+d u) ↔ (0 < (c u-a l)*r + (d u-b l)) := by
    constructor <;> intro hh <;> linarith
  exact forall_congr' (fun l => forall_congr' fun u => by
    rw [h,h]
    exact affineStable (c u-a l) (d u-b l) (cross l u) g x y hx hy)


end A338122Sweep

namespace A338122Sweep
open Set

/-- A shear avoids all finitely many forbidden slopes. -/
theorem chooseShear {I : Type} [Fintype I] (a b : I → ℝ)
    (nonzero : ∀ i, a i ≠ 0 ∨ b i ≠ 0) :
    ∃ t : ℝ, ∀ i, b i - t*a i ≠ 0 := by
  classical
  let K := (Finset.univ : Finset I).image (fun i => b i / a i)
  obtain ⟨t,ht⟩ := K.bddAbove
  refine ⟨t+1,fun i he => ?_⟩
  by_cases ha : a i = 0
  · exact ((nonzero i).resolve_left (not_not.mpr ha)) (by simpa only [ha,mul_zero,sub_zero] using he)
  · have eq : b i / a i = t + 1 := (div_eq_iff ha).mpr (sub_eq_zero.mp he)
    have hmem : b i/a i ∈ K := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hle := ht (show b i/a i ∈ (K : Set ℝ) from hmem)
    linarith

/-- Oppositely signed coefficients define lower and upper affine heights. -/
theorem fibreInequalities {I : Type} (a b c : I → ℝ) (hb : ∀ i, b i ≠ 0)
    (x y : ℝ) :
    (∀ i, 0 < a i*x+b i*y+c i) ↔
      (∀ i : {i // 0 < b i}, (-a i / b i)*x + (-c i / b i) < y) ∧
      (∀ i : {i // b i < 0}, y < (-a i / b i)*x + (-c i / b i)) := by
  have form (i : I) : (-a i / b i)*x + (-c i / b i) = -(a i*x+c i) / b i := by
    field_simp [hb i]
    ring
  constructor
  · intro h
    constructor
    · intro ⟨i,hi⟩
      rw [form,div_lt_iff₀ hi]
      linarith [h i]
    · intro ⟨i,hi⟩
      rw [form,lt_div_iff_of_neg hi]
      linarith [h i]
  · rintro ⟨hl,hu⟩ i
    rcases lt_or_gt_of_ne (hb i) with hi|hi
    · have h := hu ⟨i,hi⟩
      rw [form,lt_div_iff_of_neg hi] at h
      linarith
    · have h := hl ⟨i,hi⟩
      rw [form,div_lt_iff₀ hi] at h
      linarith

theorem projectionStable {I : Type} [Fintype I]
    (F : Finset ℝ) (a b c : I → ℝ) (hb : ∀ i, b i ≠ 0)
    (cross : ∀ i j, -a j / b j - (-a i / b i) ≠ 0 →
      -(-c j / b j - (-c i / b i)) / (-a j / b j - (-a i / b i)) ∈ F) :
    Stable F {x | ∃ y, ∀ i, 0 < a i*x+b i*y+c i} := by
  classical
  simp only [fibreInequalities a b c hb]
  exact stableBetweenLines F (fun i : {i // 0 < b i} => -a i / b i)
    (fun i : {i // 0 < b i} => -c i / b i)
    (fun i : {i // b i < 0} => -a i / b i)
    (fun i : {i // b i < 0} => -c i / b i) (fun i j => cross i j)


end A338122Sweep

namespace A338122Sweep
open Set Topology

noncomputable def shearX (s : ℝ) : ℂ →ₗ[ℝ] ℝ where
  toFun z := z.re + s*z.im
  map_add' x y := by simp [Complex.add_re,Complex.add_im]; ring
  map_smul' k x := by simp [Complex.smul_re,Complex.smul_im]; ring

def unshear (s x y : ℝ) : ℂ := ⟨x-s*y,y⟩

@[simp] theorem unshear_im (s x y : ℝ) : (unshear s x y).im = y := rfl

@[simp] theorem shear_unshear (s x y : ℝ) : shearX s (unshear s x y) = x := by
  change x-s*y+s*y=x
  ring

@[simp] theorem unshear_shear (s : ℝ) (z : ℂ) : unshear s (shearX s z) z.im = z := by
  apply Complex.ext
  · change z.re+s*z.im-s*z.im=z.re
    ring
  · rfl

def slice (s : ℝ) (S : Set ℂ) (x : ℝ) : Set ℝ := {y | unshear s x y ∈ S}

theorem continuous_unshear_x (s y : ℝ) : Continuous fun x => unshear s x y := by
  exact Complex.equivRealProdCLM.symm.continuous.comp
    (show Continuous (fun x : ℝ => (x-s*y,y)) from by fun_prop)

theorem continuous_unshear_y (s x : ℝ) : Continuous fun y => unshear s x y := by
  exact Complex.equivRealProdCLM.symm.continuous.comp
    (show Continuous (fun y : ℝ => (x-s*y,y)) from by fun_prop)

theorem mem_project_iff (s : ℝ) (S : Set ℂ) (x : ℝ) :
    x ∈ shearX s '' S ↔ (slice s S x).Nonempty := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨z.im,by simpa [slice] using hz⟩
  · rintro ⟨y,hy⟩
    exact ⟨unshear s x y,hy,shear_unshear s x y⟩

theorem projectOpen (s : ℝ) {S : Set ℂ} (h : IsOpen S) :
    IsOpen (shearX s '' S) := by
  have e : shearX s '' S = ⋃ y : ℝ, {x | unshear s x y ∈ S} := by
    ext x
    rw [mem_project_iff, mem_iUnion]
    rfl
  rw [e]
  exact isOpen_iUnion (fun y => h.preimage (continuous_unshear_x s y))

theorem sliceOrdConnected (s x : ℝ) {S : Set ℂ} (h : Convex ℝ S) :
    OrdConnected (slice s S x) := by
  apply Convex.ordConnected
  intro a ha b hb k l hk hl he
  have hm := h ha hb hk hl he
  have eq : unshear s x (k • a + l • b) =
      k • unshear s x a + l • unshear s x b := by
    apply Complex.ext
    · change x-s*(k*a+l*b) = _
      simp only [Complex.add_re,Complex.smul_re,unshear]
      linear_combination -x*he
    · simp [Complex.add_im,Complex.smul_im]
  change unshear s x (k • a + l • b) ∈ S
  rw [eq]
  exact hm

theorem fibreOpen (s x : ℝ) {S : Set ℂ} (h : IsOpen S) :
    IsOpen (slice s S x) := h.preimage (continuous_unshear_y s x)


end A338122Sweep

namespace A338122Sweep
open Set Topology

/-- The y-coordinate identifies the blocked points in a fibre with the unique
edge or vertex label that contains them. -/
theorem sweepSlices {Face Edge Vertex : Type} [Fintype Face] [Fintype Edge] [Fintype Vertex]
    (s : ℝ) (C : Face → Set ℂ) (E : Edge → Set ℂ) (V : Vertex → ℂ)
    (ho : ∀ i, IsOpen (C i)) (hc : ∀ i, Convex ℝ (C i))
    (ec : ∀ i, ∀ z w, z ∈ E i → w ∈ E i → shearX s z = shearX s w → z = w)
    (hdC : ∀ i j z, z ∈ C i → z ∈ C j → i = j)
    (hdE : ∀ i j z, z ∈ E i → z ∈ E j → i = j)
    (hv : Function.Injective V)
    (hdEV : ∀ i j, V j ∉ E i)
    (cover : ∀ z, (∃ i, z ∈ C i) ↔ ¬ ((∃ i, z ∈ E i) ∨ ∃ j, z = V j))
    (x : ℝ) :
    (∑ i : Face, indicator (x ∈ shearX s '' C i)) =
      (∑ i : Edge, indicator (x ∈ shearX s '' E i)) +
      (∑ i : Vertex, indicator (x = shearX s (V i))) + 1 := by
  classical
  let A := {i : Edge // x ∈ shearX s '' E i}
  let D := {j : Vertex // x = shearX s (V j)}
  let Y : A ⊕ D → ℝ
    | .inl i => (i.property.choose).im
    | .inr j => (V j.val).im
  have he (i : A) : unshear s x (Y (.inl i)) ∈ E i.val := by
    have eq : unshear s x (Y (.inl i)) = i.property.choose :=
      (congrArg (fun u => unshear s u (Y (.inl i))) i.property.choose_spec.2.symm).trans
        (unshear_shear _ _)
    rw [eq]
    exact i.property.choose_spec.1
  have hv' (j : D) : unshear s x (Y (.inr j)) = V j.val := by
    exact (congrArg (fun u => unshear s u (Y (.inr j))) j.property).trans
      (unshear_shear _ _)
  have inj : Function.Injective Y := by
    intro i j eq
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        have hi := he i
        rw [eq] at hi
        exact congrArg Sum.inl (Subtype.ext (hdE _ _ _ hi (he j)))
      | inr j =>
        exact False.elim (hdEV i.val j.val (by simpa only [eq,hv'] using he i))
    | inr i =>
      cases j with
      | inl j =>
        exact False.elim (hdEV j.val i.val (by simpa only [← eq,hv'] using he j))
      | inr j =>
        apply congrArg Sum.inr
        apply Subtype.ext
        apply hv
        rw [← hv' i, ← hv' j, eq]
  let B := (Finset.univ : Finset (A ⊕ D)).image Y
  have blocked (y : ℝ) :
      y ∈ B ↔ ((∃ i, unshear s x y ∈ E i) ∨ ∃ j, unshear s x y = V j) := by
    constructor
    · intro h
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      cases i with
      | inl i => exact Or.inl ⟨i.val,he i⟩
      | inr j => exact Or.inr ⟨j.val,hv' j⟩
    · intro h
      rcases h with ⟨i,hi⟩ | ⟨j,hj⟩
      · let a : A := ⟨i, (mem_project_iff s (E i) x).mpr ⟨y,hi⟩⟩
        have eq : unshear s x (Y (.inl a)) = unshear s x y :=
          ec i _ _ (he a) hi (by simp)
        exact Finset.mem_image.mpr ⟨.inl a,Finset.mem_univ _,
          congrArg Complex.im eq⟩
      · let d : D := ⟨j, (shear_unshear s x y).symm.trans (congrArg (shearX s) hj)⟩
        exact Finset.mem_image.mpr ⟨.inr d,Finset.mem_univ _,
          (congrArg Complex.im hj).symm⟩
  have hB : B.card = Nat.card A + Nat.card D := by
    rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_sum,
      Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  have hcov (y : ℝ) : y ∉ B ↔ ∃ i, y ∈ slice s (C i) x := by
    rw [blocked, ← cover]
    rfl
  have count := fibreCount B (fun i => slice s (C i) x)
    (fun i => fibreOpen s x (ho i)) (fun i => sliceOrdConnected s x (hc i))
    hcov (fun i j _ hi hj => hdC i j _ hi hj)
  rw [sum_indicator,sum_indicator,sum_indicator]
  rw [Nat.card_congr (Equiv.subtypeEquivRight (fun i => mem_project_iff s (C i) x))]
  change (Nat.card {i // (slice s (C i) x).Nonempty} : ℤ) =
    (Nat.card A : ℤ) + (Nat.card D : ℤ) + 1
  rw [count,hB]
  push_cast
  rfl


end A338122Sweep

namespace A338122Sweep
open Set

theorem affineParam (s : ℝ) (p v : ℂ) (u : ℝ) :
    shearX s (p + (u : ℂ)*v) = shearX s p + u * shearX s v := by
  rw [map_add,← Complex.real_smul,map_smul]
  rfl

theorem projectParam {J : Set ℝ} {s : ℝ} {p v : ℂ} (hv : shearX s v ≠ 0) (x : ℝ) :
    x ∈ shearX s '' ((fun t : ℝ => p+(t:ℂ)*v) '' J) ↔
      (x-shearX s p) / shearX s v ∈ J := by
  constructor
  · rintro ⟨_,⟨t,ht,rfl⟩,hx⟩
    rw [affineParam] at hx
    have e : (x-shearX s p) / shearX s v = t := (div_eq_iff hv).mpr (by linarith)
    rwa [e]
  · intro ht
    refine ⟨_,⟨_,ht,rfl⟩,?_⟩
    rw [affineParam,div_mul_cancel₀ _ hv]
    ring

theorem affineStabilityOfThreshold (F : Finset ℝ) {p v : ℝ} (hv : v ≠ 0)
    {t : ℝ} (ht : p+t*v ∈ F) (g : Option ↥F) {x y : ℝ}
    (hx : x ∈ ThreeRays.Edges.gap univ F g) (hy : y ∈ ThreeRays.Edges.gap univ F g) :
    (t < (x-p)/v ↔ t < (y-p)/v) ∧ ((x-p)/v < t ↔ (y-p)/v < t) := by
  have hs := gapSign g hx hy ht
  rcases hv.lt_or_gt with hn | hp
  · have one (w : ℝ) : t < (w-p)/v ↔ w < p+t*v := by
      rw [lt_div_iff_of_neg hn]
      constructor <;> intro hh <;> linarith
    have two (w : ℝ) : (w-p)/v < t ↔ p+t*v < w := by
      rw [div_lt_iff_of_neg hn]
      constructor <;> intro hh <;> linarith
    simpa only [one,two] using And.intro hs.2 hs.1
  · have one (w : ℝ) : t < (w-p)/v ↔ p+t*v < w := by
      rw [lt_div_iff₀ hp]
      constructor <;> intro hh <;> linarith
    have two (w : ℝ) : (w-p)/v < t ↔ w < p+t*v := by
      rw [div_lt_iff₀ hp]
      constructor <;> intro hh <;> linarith
    simpa only [one,two] using hs

end A338122Sweep


namespace A338122Edges
open Set Topology ThreeRays.Model ThreeRays.Edges A338122Sweep

abbrev Label (n : ℕ) := (r : Tracks n) × Option ↥(cuts r)

def edge {n : ℕ} (i : Label n) : Set ℂ :=
  point i.1.val '' gap (domain i.1) (cuts i.1) i.2

theorem edge_subset {n : ℕ} (i : Label n) :
    edge i ⊆ trace i.1.val ∩ (drawing n \ vertex n) := by
  unfold edge
  rw [← surviving_image]
  exact image_mono (gap_subset _ _ _)

theorem edge_cover {n : ℕ} (z : ℂ) :
    z ∈ drawing n \ vertex n ↔ ∃ i : Label n, z ∈ edge i := by
  constructor
  · intro h
    obtain ⟨r,hr⟩ : ∃ r : Tracks n, z ∈ trace r.val := by
      have hdraw := h.1
      rw [drawing_tracks] at hdraw
      exact mem_iUnion.mp hdraw
    have hh : z ∈ point r.val '' (domain r \ (cuts r : Set ℝ)) := by
      rw [surviving_image]
      exact ⟨hr,h⟩
    obtain ⟨u,hu,rfl⟩ := hh
    obtain ⟨k,hk⟩ := gap_cover _ _ hu
    exact ⟨⟨r,k⟩,u,hk,rfl⟩
  · rintro ⟨i,hi⟩
    exact (edge_subset i hi).2

theorem edge_disjoint {n : ℕ} (i j : Label n) (z : ℂ) (hi : z ∈ edge i)
    (hj : z ∈ edge j) : i = j := by
  rcases i with ⟨r,k⟩
  rcases j with ⟨r',k'⟩
  have hs := edge_subset ⟨r,k⟩ hi
  have ht := edge_subset ⟨r',k'⟩ hj
  have e : r = r' := unique_regular_track hs.2.2 r r' hs.1 ht.1
  subst r'
  obtain ⟨u,hu,hz⟩ := hi
  obtain ⟨v,hv,hv'⟩ := hj
  have e' := (left_parameter r.val).injective (hz.trans hv'.symm)
  subst v
  have e'' := gap_unique _ _ u k k' hu hv
  subst k'
  rfl

theorem edge_count (n : ℕ) :
    Fintype.card (Label n) = Nat.card (ConnectedComponents ↥(drawing n \ vertex n)) := by
  rw [actual_subdivision,Fintype.card_sigma]
  simp [Finset.sum_add_distrib,Fintype.card_option]

theorem project_inj {n : ℕ} {s : ℝ} (hdir : ∀ r : Ray n, shearX s (direction r) ≠ 0)
    (i : Label n) (z w : ℂ) (hz : z ∈ edge i) (hw : w ∈ edge i)
    (h : shearX s z = shearX s w) : z = w := by
  obtain ⟨u,_,rfl⟩ := hz
  obtain ⟨v,_,rfl⟩ := hw
  unfold point at h
  rw [affineParam,affineParam,add_right_inj] at h
  rw [mul_right_cancel₀ (hdir i.1.val) h]

theorem projected_open {n : ℕ} {s : ℝ} (hdir : ∀ r : Ray n, shearX s (direction r) ≠ 0)
    (i : Label n) : IsOpen (shearX s '' edge i) := by
  have e : shearX s '' edge i =
      (fun x => (x - shearX s (origin i.1.val.1)) / shearX s (direction i.1.val)) ⁻¹'
        gap (domain i.1) (cuts i.1) i.2 := by
    ext x
    exact projectParam (hdir i.1.val) x
  rw [e]
  exact (gap_open _ (domain_open _) _ _).preimage (by fun_prop)

theorem projected_ordConnected {n : ℕ} {s : ℝ}
    (hdir : ∀ r : Ray n, shearX s (direction r) ≠ 0)
    (i : Label n) : OrdConnected (shearX s '' edge i) := by
  apply Convex.ordConnected
  let r := i.1.val
  have hcv : Convex ℝ (gap (domain i.1) (cuts i.1) i.2) :=
    (gap_connected _ (domain_interval _) _ _).ordConnected.convex
  intro x hx y hy a b ha hb hab
  have ht := hcv ((projectParam (hdir r) x).mp hx) ((projectParam (hdir r) y).mp hy) ha hb hab
  apply (projectParam (hdir r) _).mpr
  convert ht using 1
  simp only [smul_eq_mul]
  linear_combination (shearX s (origin r.1) / shearX s (direction r))*hab

theorem projected_nonempty {n : ℕ} (s : ℝ) (i : Label n) :
    (shearX s '' edge i).Nonempty :=
  ((gap_nonempty _ (domain_nonempty _) (domain_open _) _ (cuts_inside _) _).image _).image _

theorem projected_stable {n : ℕ} {s : ℝ} (hdir : ∀ r : Ray n, shearX s (direction r) ≠ 0)
    (F : Finset ℝ) (hF : ∀ z ∈ vertex n, shearX s z ∈ F)
    (i : Label n) : Stable F (shearX s '' edge i) := by
  let r := i.1.val
  have ha : shearX s (point r 0) ∈ F := by
    apply hF
    exact Or.inl ⟨r.1,by simp [point]⟩
  have hb (h : ¬ reachesBoundary r) : shearX s (point r (Real.sqrt 3)) ∈ F := by
    apply hF
    unfold reachesBoundary at h
    push_neg at h
    obtain ⟨v,t,hv,ht,he⟩ := h
    obtain rfl := origin_parameter r v hv ht.le he
    exact Or.inl ⟨v,he.symm⟩
  have hc (u : ℝ) (hu : u ∈ cuts i.1) : shearX s (point r u) ∈ F := by
    apply hF
    exact (cut_iff_vertex i.1 u (cuts_inside i.1 hu)).mp hu
  intro g x y hx hy
  unfold edge point
  rw [projectParam (hdir r),projectParam (hdir r)]
  have thresh (u : ℝ) (hu : shearX s (point r u) ∈ F) :=
    affineStabilityOfThreshold F (hdir r) (by simpa only [point,affineParam] using hu) g hx hy
  have domainStable :
      (x - shearX s (origin r.1)) / shearX s (direction r) ∈ domain i.1 ↔
      (y - shearX s (origin r.1)) / shearX s (direction r) ∈ domain i.1 := by
    classical
    unfold domain
    by_cases h : reachesBoundary r
    · rw [if_pos h]
      exact (thresh 0 ha).1
    · rw [if_neg h]
      exact and_congr (thresh 0 ha).1 (thresh _ (hb h)).2
  generalize hi : i.2 = k
  cases k with
  | none =>
    simp only [gap_none]
    exact and_congr domainStable (forall_congr' fun u => forall_congr' fun hu => (thresh u (hc u hu)).1)
  | some b =>
    simp only [gap_some]
    exact and_congr (and_congr domainStable (forall_congr' fun u => forall_congr' fun hu =>
      forall_congr' fun _ => (thresh u (hc u hu)).1)) (thresh b.val (hc _ b.property)).2

end A338122Edges


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/65786f4d96b340d0cf5f48bf1c452ce724574d0b/reductions/oeis-a338122.R1.lean#L162-L449 (via LTS Wiki)

namespace A338122Faces
open Set Topology Real OMA.S_oeis_a338122 OMA.R_oeis_a338122_R1

def face {n : ℕ} (f : Fin 3 → Fin n) : Set ℂ := {z | ∀ i : Fin 3,
  let w := (z - rootPoint 3 i) / rootPoint 3 i
  0 < (w / rootPoint n (f i).val).im ∧ (w / rootPoint n ((f i).val+1)).im < 0}

-- Sector decomposition is extracted from the accepted A338122.R1 argument by @i-qedaudit.
theorem faceData (n : ℕ) (hn : 2 ≤ n) :
    (∀ z : ℂ, z ∈ (trace n)ᶜ ↔ ∃ f : Fin 3 → Fin n, z ∈ face f) ∧
    (∀ (f g : Fin 3 → Fin n) (z : ℂ), z ∈ face f → z ∈ face g → f = g) ∧
    (∀ f : Fin 3 → Fin n, IsOpen (face f) ∧ Convex ℝ (face f)) ∧
    regionCount n = (Nat.card {f : Fin 3 → Fin n // (face f).Nonempty} : ℤ) := by
  classical
  have root_ne_zero (m i : ℕ) : rootPoint m i ≠ 0 := Complex.exp_ne_zero _
  -- Use the signs of the two bounding lines to identify each open angular sector.
  let phase (x : ℝ) : ℂ := Complex.exp ((x:ℂ)*Complex.I)
  let step (n : ℕ) : ℝ := 2*π/n

  have root_eq_phase (n j : ℕ) : rootPoint n j = phase (step n * j) := by
    unfold rootPoint phase step
    congr 3
    ring

  have phase_sub (x y : ℝ) : phase (x-y) = phase x / phase y := by
    unfold phase
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub]

  have phase_period (x : ℝ) : phase (x + 2*π) = phase x := by
    unfold phase
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

  have phase_im (x : ℝ) : (phase x).im = sin x := by
    simp [phase, Complex.exp_mul_I, ← Complex.ofReal_sin]

  have polar {z : ℂ} (h : z ≠ 0) : ∃ r θ : ℝ,
      0 < r ∧ 0 ≤ θ ∧ θ < 2*π ∧ z = (r:ℂ) * phase θ := by
    have hpos := norm_pos_iff.mpr h
    have e := (Complex.norm_mul_exp_arg_mul_I z).symm
    by_cases hθ : 0 ≤ z.arg
    · exact ⟨‖z‖, z.arg, hpos, hθ, by linarith [Complex.arg_le_pi z, Real.pi_pos], e⟩
    · exact ⟨‖z‖, z.arg + 2*π, hpos, by linarith [Complex.neg_pi_lt_arg z, Real.pi_pos],
        by linarith, by rw [phase_period]; exact e⟩

  let side (n j : ℕ) (y : ℂ) : ℝ := (y / rootPoint n j).im

  have side_polar (n j : ℕ) (r θ : ℝ) :
      side n j ((r:ℂ) * phase θ) = r * sin (θ - step n * j) := by
    dsimp only [side]
    rw [root_eq_phase, mul_div_assoc, ← phase_sub]
    simp [Complex.mul_im, phase_im]

  have sine_wedge {θ a b : ℝ} (ht : 0 ≤ θ) (htu : θ < 2*π)
      (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 2*π) (hw : b-a ≤ π) :
      (0 < sin (θ-a) ∧ sin (θ-b) < 0) ↔ a < θ ∧ θ < b := by
    constructor
    · rintro ⟨hl,hr⟩
      constructor
      · by_contra! h
        have hm : θ-a < -π := by
          by_contra! h'
          exact (not_lt_of_ge (sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) h')) hl
        have hh : 0 ≤ sin (θ-b + 2*π) :=
          sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
        rw [Real.sin_add_two_pi] at hh
        linarith
      · by_contra! h
        have hm : π < θ-b := by
          by_contra! h'
          exact (not_lt_of_ge (sin_nonneg_of_nonneg_of_le_pi (by linarith) h')) hr
        have hh : sin (θ-a - 2*π) ≤ 0 :=
          sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
        rw [Real.sin_sub_two_pi] at hh
        linarith
    · rintro ⟨hl,hr⟩
      exact ⟨sin_pos_of_pos_of_lt_pi (by linarith) (by linarith),
        sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)⟩

  let inWedge {n : ℕ} (j : Fin n) (y : ℂ) : Prop :=
    0 < side n j y ∧ side n (j.val+1) y < 0

  let onFan (n : ℕ) (y : ℂ) : Prop :=
    ∃ j < n, ∃ t : ℝ, 0 ≤ t ∧ y = (t:ℂ)*rootPoint n j

  have step_pos {n : ℕ} (hn : 0 < n) : 0 < step n := by
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    unfold step
    positivity

  have step_total {n : ℕ} (hn : 0 < n) : step n * n = 2*π := by
    unfold step
    exact div_mul_cancel₀ _ (by exact_mod_cast hn.ne')

  have inWedge_polar {n : ℕ} (hn : 2 ≤ n) (j : Fin n) {r θ : ℝ}
      (hr : 0 < r) (ht : 0 ≤ θ) (htu : θ < 2*π) :
      inWedge j ((r:ℂ)*phase θ) ↔ step n * j.val < θ ∧ θ < step n * (j.val+1) := by
    have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
    have hs := step_pos (by omega : 0 < n)
    have hj' : (j.val:ℝ) + 1 ≤ n := by exact_mod_cast (Nat.succ_le_of_lt j.isLt)
    have hmax := step_total (by omega : 0 < n)
    unfold inWedge
    rw [side_polar, side_polar]
    push_cast
    have neg_iff (x : ℝ) : r*x < 0 ↔ x < 0 :=
      ⟨fun h => lt_of_not_ge (fun hx => (not_lt_of_ge (mul_nonneg hr.le hx)) h),
        mul_neg_of_pos_of_neg hr⟩
    rw [mul_pos_iff_of_pos_left hr, neg_iff]
    apply sine_wedge ht htu (by positivity)
    · nlinarith
    · nlinarith [mul_le_mul_of_nonneg_left hj' hs.le]
    · nlinarith [mul_le_mul_of_nonneg_left hn' hs.le]

  have not_onFan_of_wedge {n : ℕ} (hn : 2 ≤ n) {j : Fin n} {y : ℂ} (hy : inWedge j y) :
      ¬ onFan n y := by
    rintro ⟨k,hk,t,ht,rfl⟩
    have hpos : 0 < t := by
      rcases ht.eq_or_lt with h|h
      · subst t
        simp [inWedge, side] at hy
      · exact h
    rw [root_eq_phase] at hy
    have hs := step_pos (by omega : 0 < n)
    have hk' : (k:ℝ) < n := by exact_mod_cast hk
    have htop : step n * k < 2*π := by
      rw [←step_total (by omega : 0 < n)]
      exact mul_lt_mul_of_pos_left hk' hs
    obtain ⟨h₁,h₂⟩ := (inWedge_polar hn j hpos (by positivity) htop).1 hy
    have h₁' : j.val < k := by exact_mod_cast (lt_of_mul_lt_mul_left h₁ hs.le)
    have h₂' : k < j.val+1 := by exact_mod_cast (lt_of_mul_lt_mul_left h₂ hs.le)
    omega

  have unique_wedge {n : ℕ} (hn : 2 ≤ n) {y : ℂ} (hy : ¬onFan n y) :
      ∃! j : Fin n, inWedge j y := by
    have hy' : y ≠ 0 := by
      rintro rfl
      exact hy ⟨0,by omega,0,le_rfl,by simp⟩
    obtain ⟨r,θ,hr,ht,htu,e⟩ := polar hy'
    have hs := step_pos (by omega : 0 < n)
    have hx : 0 ≤ θ / step n := div_nonneg ht hs.le
    let k := ⌊θ / step n⌋₊
    have hk : k < n := by
      apply (Nat.floor_lt hx).2
      apply (div_lt_iff₀ hs).2
      rwa [mul_comm, step_total (by omega : 0 < n)]
    have lower : step n * k ≤ θ := by
      have := (le_div_iff₀ hs).1 (Nat.floor_le hx)
      simpa [k,mul_comm] using this
    have strict : step n * k < θ := by
      refine lt_of_le_of_ne lower ?_
      intro eq
      apply hy
      exact ⟨k,hk,r,hr.le,by rw [root_eq_phase,eq]; exact e⟩
    have upper : θ < step n * (k+1) := by
      have := (div_lt_iff₀ hs).1 (Nat.lt_floor_add_one (θ / step n))
      simpa [k,mul_comm] using this
    refine ⟨⟨k,hk⟩, (e ▸ (inWedge_polar hn _ hr ht htu).2 ⟨strict,upper⟩ : _), ?_⟩
    intro j hj
    rw [e] at hj
    obtain ⟨h₁,h₂⟩ := (inWedge_polar hn j hr ht htu).1 hj
    have a : j.val < k+1 := by exact_mod_cast (lt_of_mul_lt_mul_left (h₁.trans upper) hs.le)
    have b : k < j.val+1 := by exact_mod_cast (lt_of_mul_lt_mul_left (strict.trans h₂) hs.le)
    apply Fin.ext
    change j.val = k
    omega

  -- A disjoint partition by connected open sets labels the connected components.
  let componentsOfCells {X I : Type} [TopologicalSpace X]
      (S : Set X) (C : I → Set X)
      (hcov : ∀ x, x ∈ S ↔ ∃ i, x ∈ C i)
      (hd : ∀ {i j x}, x ∈ C i → x ∈ C j → i = j)
      (ho : ∀ i, IsOpen (C i)) (hc : ∀ i, IsPreconnected (C i)) :
      ConnectedComponents S ≃ {i : I // (C i).Nonempty} := by
    let J := {i : I // (C i).Nonempty}
    let U (j : J) : Set S := Subtype.val ⁻¹' C j.1
    have openU (j : J) : IsOpen (U j) := (ho _).preimage continuous_subtype_val
    have cover (x : S) : ∃ j : J, x ∈ U j := by
      obtain ⟨i,hi⟩ := (hcov x).1 x.2
      exact ⟨⟨i,x.val,hi⟩, hi⟩
    have uniqueU {i j : J} {x : S} (hi : x ∈ U i) (hj : x ∈ U j) : i = j :=
      Subtype.ext (hd hi hj)
    have allClopen (j : J) : IsClopen (U j) := by
      have he : (U j)ᶜ = ⋃ k : {k : J // k ≠ j}, U k.1 := by
        ext x
        constructor
        · intro hx
          obtain ⟨k,hk⟩ := cover x
          have hne : k ≠ j := fun e => hx (e ▸ hk)
          exact Set.mem_iUnion.2 ⟨⟨k,hne⟩,hk⟩
        · intro hx hj
          obtain ⟨k,hk⟩ := Set.mem_iUnion.1 hx
          exact k.2 (uniqueU hk hj)
      have hcomp : IsOpen (U j)ᶜ := he ▸ isOpen_iUnion fun k => openU k.1
      exact ⟨isOpen_compl_iff.mp hcomp, openU j⟩
    apply ConnectedComponents.equivOfIsClopenOfIsConnected allClopen
    · intro i j hne
      exact Set.disjoint_left.2 fun _ hi hj => hne (uniqueU hi hj)
    · exact Set.iUnion_eq_univ_iff.2 cover
    · intro j
      have hs : C j.1 ⊆ S := fun x hx => (hcov x).2 ⟨j.1,hx⟩
      have he : Subtype.val '' U j = C j.1 := by
        ext x
        exact ⟨fun ⟨y,hy,ey⟩ => ey ▸ hy, fun hx => ⟨⟨x,hs hx⟩,hx,rfl⟩⟩
      obtain ⟨x,hx⟩ := j.2
      refine ⟨⟨⟨x,hs hx⟩,hx⟩, Topology.IsInducing.subtypeVal.isPreconnected_image.mp ?_⟩
      rw [he]
      exact hc _

  -- Each triple of sectors is an intersection of six open half-planes.
  let localCoord (i : Fin 3) (z : ℂ) : ℂ :=
    (z - rootPoint 3 i) / rootPoint 3 i

  have mem_trace_iff (n : ℕ) (z : ℂ) :
      z ∈ trace n ↔ ∃ i : Fin 3, onFan n (localCoord i z) := by
    rw [(regions_by_sectors.2.2 n)]
    constructor
    · rintro ⟨i,hi,j,hj,t,ht,ez⟩
      refine ⟨⟨i,hi⟩,j,hj,t,ht,?_⟩
      unfold localCoord
      simp only [ez, add_sub_cancel_left]
      field_simp [root_ne_zero]
    · rintro ⟨i,j,hj,t,ht,ez⟩
      refine ⟨i.val,i.isLt,j,hj,t,ht,?_⟩
      have e := (div_eq_iff (root_ne_zero 3 i)).1 ez
      linear_combination e

  let cell {n : ℕ} (js : Fin 3 → Fin n) : Set ℂ :=
    {z | ∀ i : Fin 3, inWedge (js i) (localCoord i z)}

  have cover_iff {n : ℕ} (hn : 2 ≤ n) (z : ℂ) :
      z ∈ (trace n)ᶜ ↔ ∃ js : Fin 3 → Fin n, z ∈ cell js := by
    classical
    constructor
    · intro hz
      have h (i : Fin 3) : ∃ j : Fin n, inWedge j (localCoord i z) :=
        (unique_wedge hn (fun he => hz ((mem_trace_iff n z).2 ⟨i,he⟩))).exists
      exact ⟨fun i => (h i).choose, fun i => (h i).choose_spec⟩
    · rintro ⟨js,hj⟩ hz
      obtain ⟨i,hi⟩ := (mem_trace_iff n z).1 hz
      exact not_onFan_of_wedge hn (hj i) hi

  have cell_disjoint {n : ℕ} (hn : 2 ≤ n) {a b : Fin 3 → Fin n} {z : ℂ}
      (ha : z ∈ cell a) (hb : z ∈ cell b) : a = b := by
    funext i
    exact (unique_wedge hn (not_onFan_of_wedge hn (ha i))).unique (ha i) (hb i)

  have open_cell {n : ℕ} (js : Fin 3 → Fin n) : IsOpen (cell js) := by
    have he : cell js = ⋂ i : Fin 3, {z | 0 < side n (js i) (localCoord i z)} ∩
        {z | side n ((js i).val+1) (localCoord i z) < 0} := by
      ext z
      simp [cell, inWedge]
    rw [he]
    apply isOpen_iInter_of_finite
    intro i
    apply IsOpen.inter
    · apply isOpen_lt continuous_const
      unfold side localCoord
      fun_prop
    · apply isOpen_lt _ continuous_const
      unfold side localCoord
      fun_prop

  have side_combo {i : Fin 3} {n j : ℕ} (x y : ℂ) (a b : ℝ) (hab : a+b=1) :
      side n j (localCoord i (a • x + b • y)) =
        a * side n j (localCoord i x) + b * side n j (localCoord i y) := by
    have hc : (a:ℂ)+(b:ℂ)=1 := by exact_mod_cast hab
    have e : localCoord i (a • x + b • y) / rootPoint n j =
        (a:ℂ) * (localCoord i x / rootPoint n j) +
        (b:ℂ) * (localCoord i y / rootPoint n j) := by
      simp only [localCoord, Complex.real_smul, div_eq_mul_inv]
      linear_combination (rootPoint 3 i) * (rootPoint 3 i)⁻¹ * (rootPoint n j)⁻¹ * hc
    simpa [side, Complex.mul_im] using congrArg Complex.im e

  have combo_pos {a b u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
      (hu : 0 < u) (hv : 0 < v) : 0 < a*u+b*v := by
    rcases ha.eq_or_lt with h | h
    · obtain rfl : a = 0 := h.symm
      have : b=1 := by linarith
      simpa [this] using hv
    · exact add_pos_of_pos_of_nonneg (mul_pos h hu) (mul_nonneg hb hv.le)

  have convex_cell {n : ℕ} (js : Fin 3 → Fin n) : Convex ℝ (cell js) := by
    intro x hx y hy a b ha hb hab i
    obtain ⟨hxl,hxr⟩ := hx i
    obtain ⟨hyl,hyr⟩ := hy i
    constructor
    · rw [side_combo x y a b hab]
      exact combo_pos ha hb hab hxl hyl
    · rw [side_combo x y a b hab]
      have := combo_pos ha hb hab (neg_pos.mpr hxr) (neg_pos.mpr hyr)
      linarith


  let sectorEquiv (n : ℕ) (hn : 2 ≤ n) :
      ConnectedComponents (↥((trace n)ᶜ)) ≃ {js : Fin 3 → Fin n // (cell js).Nonempty} :=
    componentsOfCells _ cell (cover_iff hn) (cell_disjoint hn) open_cell
      fun js => (convex_cell js).isPreconnected

  have region_eq_sectorCount (n : ℕ) (hn : 2 ≤ n) :
      regionCount n = (Nat.card {js : Fin 3 → Fin n // (cell js).Nonempty} : ℤ) := by
    unfold regionCount
    exact_mod_cast Nat.card_congr (sectorEquiv n hn)


  exact ⟨cover_iff hn, fun _ _ _ => cell_disjoint hn,
    fun f => ⟨open_cell f,convex_cell f⟩,region_eq_sectorCount n hn⟩

end A338122Faces


namespace A338122Geometry
open Set Topology A338122Sweep A338122Faces
open ThreeRays.Model ThreeRays.Edges

theorem drawing_eq_trace (n : ℕ) : drawing n = OMA.S_oeis_a338122.trace n := by
  ext z
  constructor
  · rintro ⟨r,t,ht,he,hs⟩
    refine ⟨r.1.val,r.1.isLt,r.2.val,r.2.isLt,t,ht,he,?_⟩
    intro k hk hki u hu hz
    let v : Fin 3 := ⟨k,hk⟩
    have hv : v ≠ r.1 := fun e => hki (congrArg Fin.val e)
    by_contra! hlt
    have eq : point r u = origin v := hz.symm
    have hp : 0 < u := by
      by_contra! h'
      have h0 : u = 0 := le_antisymm h' hu
      subst u
      apply hv
      apply origin_injective
      simpa [point] using eq.symm
    exact hs v u hv hp hlt eq
  · rintro ⟨i,hi,j,hj,t,ht,eq,hs⟩
    let r : Ray n := (⟨i,hi⟩,⟨j,hj⟩)
    refine ⟨r,t,ht,eq,?_⟩
    intro v u hv hu ht' he
    exact (not_le_of_gt ht') (hs v.val v.isLt (fun h => hv (Fin.ext h)) u hu.le he.symm)

noncomputable def aCoeff {n : ℕ} (r : Ray n) : ℝ := -(direction r).im
noncomputable def bCoeff {n : ℕ} (s : ℝ) (r : Ray n) : ℝ := shearX s (direction r)
noncomputable def cCoeff {n : ℕ} (r : Ray n) : ℝ :=
  (direction r).im * (origin r.1).re - (direction r).re * (origin r.1).im

theorem chooseX (n : ℕ) : ∃ s : ℝ, ∀ r : Ray n, bCoeff s r ≠ 0 := by
  obtain ⟨s,hs⟩ := chooseShear (fun r : Ray n => aCoeff r) (fun r => (direction r).re) (by
    intro r
    by_contra! h
    have nz := ThreeRays.dir_unit r
    have e : direction r = 0 := by
      apply Complex.ext
      · simpa using h.2
      · simpa [aCoeff] using h.1
    rw [e,zero_mul] at nz
    norm_num at nz)
  refine ⟨s, fun r h => hs r ?_⟩
  change (direction r).re - s * (-(direction r).im) = 0
  change (direction r).re+s*(direction r).im = 0 at h
  linarith

theorem lineValue {n : ℕ} (s x y : ℝ) (r : Ray n) :
    ((unshear s x y - origin r.1) / direction r).im =
      aCoeff r*x + bCoeff s r*y+cCoeff r := by
  have u := ThreeRays.dir_unit r
  have ei : (direction r)⁻¹ = star (direction r) := (inv_eq_of_mul_eq_one_right u)
  rw [div_eq_mul_inv,ei]
  simp only [Complex.mul_im, Complex.sub_re,Complex.sub_im,Complex.star_def,
    Complex.conj_re,Complex.conj_im]
  change (x-s*y-(origin r.1).re)* (-(direction r).im) +
    (y-(origin r.1).im)*(direction r).re = _
  change _ = -(direction r).im*x +
    ((direction r).re+s*(direction r).im)*y+cCoeff r
  unfold cCoeff
  ring

def stepRay {n : ℕ} (hn : 0 < n) (r : Ray n) : Ray n :=
  (r.1,⟨(r.2.val+1)%n,Nat.mod_lt _ hn⟩)

theorem step_direction {n : ℕ} (hn : 0 < n) (r : Ray n) :
    direction (stepRay hn r) = origin r.1 * turn (r.2.val+1) n := by
  change origin r.1 * turn ((r.2.val+1)%n) n = _
  congr 1
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt r.2.isLt) with h|h
  · rw [Nat.mod_eq_of_lt h]
  · change r.2.val + 1 = n at h
    rw [h,Nat.mod_self,ThreeRays.turn_zero,ThreeRays.full_turn hn.ne']

abbrev Bound := Fin 3 × Bool

def boundRay {n : ℕ} (hn : 0 < n) (f : Fin 3 → Fin n) (k : Bound) : Ray n :=
  if k.2 then stepRay hn (k.1,f k.1) else (k.1,f k.1)

def boundSign (k : Bound) : ℝ := if k.2 then -1 else 1

theorem boundSign_ne (k : Bound) : boundSign k ≠ 0 := by
  rcases k with ⟨i,b⟩
  cases b <;> simp [boundSign]

theorem face_fibre {n : ℕ} (hn : 0 < n) (f : Fin 3 → Fin n) (s x y : ℝ) :
    unshear s x y ∈ face f ↔
      ∀ k : Bound, 0 < (boundSign k*aCoeff (boundRay hn f k))*x +
        (boundSign k*bCoeff s (boundRay hn f k))*y + boundSign k*cCoeff (boundRay hn f k) := by
  have lhs (i : Fin 3) : (((unshear s x y - OMA.S_oeis_a338122.rootPoint 3 i) /
      OMA.S_oeis_a338122.rootPoint 3 i) / OMA.S_oeis_a338122.rootPoint n (f i).val).im =
      aCoeff (i,f i)*x+bCoeff s (i,f i)*y+cCoeff (i,f i) := by
    rw [div_div]
    exact lineValue s x y (i,f i)
  have rhs (i : Fin 3) : (((unshear s x y - OMA.S_oeis_a338122.rootPoint 3 i) /
      OMA.S_oeis_a338122.rootPoint 3 i) / OMA.S_oeis_a338122.rootPoint n ((f i).val+1)).im =
      aCoeff (stepRay hn (i,f i))*x+bCoeff s (stepRay hn (i,f i))*y+cCoeff (stepRay hn (i,f i)) := by
    rw [div_div, ← lineValue,step_direction]
    rfl
  constructor
  · intro h ⟨i,b⟩
    obtain ⟨hl,hr⟩ := h i
    rw [lhs] at hl
    rw [rhs] at hr
    cases b <;> simp only [boundRay,boundSign,Bool.false_eq_true,if_false,if_true,one_mul,
      neg_one_mul] <;> linarith
  · intro h i
    have hl := h (i,false)
    have hr := h (i,true)
    simp only [boundRay,boundSign,Bool.false_eq_true,if_false,if_true,one_mul,neg_one_mul] at hl hr
    dsimp only
    rw [lhs,rhs]
    constructor <;> linarith

noncomputable def xOfLines {n : ℕ} (s : ℝ) (r q : Ray n) : ℝ :=
  -(-cCoeff q/bCoeff s q - (-cCoeff r/bCoeff s r)) /
    (-aCoeff q/bCoeff s q - (-aCoeff r/bCoeff s r))

theorem projected_face_stable {n : ℕ} (hn : 0 < n) (s : ℝ)
    (hdir : ∀ r : Ray n, bCoeff s r ≠ 0) (F : Finset ℝ)
    (hF : ∀ r q : Ray n, xOfLines s r q ∈ F) (f : Fin 3 → Fin n) :
    Stable F (shearX s '' face f) := by
  have eq : shearX s '' face f =
      {x | ∃ y, ∀ k : Bound, 0 < (boundSign k*aCoeff (boundRay hn f k))*x +
        (boundSign k*bCoeff s (boundRay hn f k))*y + boundSign k*cCoeff (boundRay hn f k)} := by
    ext x
    rw [mem_project_iff]
    exact exists_congr (face_fibre hn f s x)
  rw [eq]
  apply projectionStable
  · intro i
    exact mul_ne_zero (boundSign_ne i) (hdir _)
  · intro i j _
    have cancel (k : Bound) (a b : ℝ) :
        -(boundSign k*a) / (boundSign k*b) = -a/b := by
      rw [← mul_neg, mul_div_mul_left _ _ (boundSign_ne k)]
    simp only [cancel]
    exact hF _ _

end A338122Geometry

namespace A338122Geometry
open Set Topology A338122Sweep A338122Faces
open ThreeRays.Model ThreeRays.Edges

theorem vertex_drawn {n : ℕ} (hn : 0 < n) : vertex n ⊆ drawing n := by
  intro z hz
  rcases hz with ⟨i,rfl⟩ | ⟨r,_,hr,_,_⟩
  · refine ⟨(i,⟨0,hn⟩),0,le_rfl,by simp [point], ?_⟩
    intro v u hv hu ht
    linarith
  · exact ⟨r,hr⟩

noncomputable def sweepGrid (n : ℕ) (s : ℝ) [Fintype ↥(vertex n)] : Finset ℝ := by
  classical
  exact ((Finset.univ : Finset (Ray n × Ray n)).image (fun p => xOfLines s p.1 p.2)) ∪
    ((Finset.univ : Finset ↥(vertex n)).image (fun v => shearX s v.val))

theorem grid_line (n : ℕ) (s : ℝ) [Fintype ↥(vertex n)] (r q : Ray n) :
    xOfLines s r q ∈ sweepGrid n s := by
  classical
  unfold sweepGrid
  apply Finset.mem_union.mpr
  left
  exact Finset.mem_image.mpr ⟨(r,q),Finset.mem_univ _,rfl⟩

theorem grid_vertex (n : ℕ) (s : ℝ) [Fintype ↥(vertex n)] (v : ↥(vertex n)) :
    shearX s v.val ∈ sweepGrid n s := by
  classical
  unfold sweepGrid
  apply Finset.mem_union.mpr
  right
  exact Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩

set_option maxHeartbeats 4000000 in
/-- Euler for the ray complement, with polygon edges and vertices omitted. -/
theorem fanEuler (n : ℕ) (hn : 2 ≤ n) [Finite ↥(vertex n)] :
    OMA.S_oeis_a338122.regionCount n =
      (Nat.card (ConnectedComponents ↥(drawing n \ vertex n)) : ℤ) -
        (Nat.card ↥(vertex n) : ℤ) + 1 := by
  classical
  let Face := {f : Fin 3 → Fin n // (face f).Nonempty}
  let Edge := A338122Edges.Label n
  let Vertex := ↥(vertex n)
  letI : Fintype Vertex := Fintype.ofFinite _
  obtain ⟨s,hs⟩ := chooseX n
  let FC (i : Face) := face i.val
  let EC (i : Edge) := A338122Edges.edge i
  let VC (i : Vertex) := i.val
  let F : Finset ℝ := sweepGrid n s
  have hFline (r q : Ray n) : xOfLines s r q ∈ F := grid_line n s r q
  have hFv (v : Vertex) : shearX s v.val ∈ F := grid_vertex n s v
  have vs (z : ℂ) : z ∈ (drawing n)ᶜ ↔ ∃ i : Face, z ∈ FC i := by
    rw [drawing_eq_trace]
    refine ((faceData n hn).1 z).trans ?_
    exact ⟨fun ⟨i,hi⟩ => ⟨⟨i,z,hi⟩,hi⟩, fun ⟨i,hi⟩ => ⟨i.val,hi⟩⟩
  have cov (z : ℂ) : (∃ i, z ∈ FC i) ↔ ¬ ((∃ i, z ∈ EC i) ∨ ∃ j, z = VC j) := by
    rw [← vs, ← A338122Edges.edge_cover]
    have v : (∃ j, z = VC j) ↔ z ∈ vertex n :=
      ⟨fun ⟨j,e⟩ => e.symm ▸ j.property, fun h => ⟨⟨z,h⟩,rfl⟩⟩
    rw [v]
    constructor
    · intro hx h
      rcases h with h|h
      · exact hx h.1
      · exact hx (vertex_drawn (by omega) h)
    · intro h hz
      by_cases hv : z ∈ vertex n
      · exact h (Or.inr hv)
      · exact h (Or.inl ⟨hz,hv⟩)
  have slices (x : ℝ) :
      (∑ f : Face, indicator (x ∈ shearX s '' FC f)) =
        (∑ e : Edge, indicator (x ∈ shearX s '' EC e)) +
        (∑ v : Vertex, indicator (x = shearX s (VC v))) + 1 :=
    sweepSlices s FC EC VC
    (fun i => ((faceData n hn).2.2.1 i.val).1)
    (fun i => ((faceData n hn).2.2.1 i.val).2)
    (A338122Edges.project_inj (fun r => hs r))
    (fun i j z hi hj => Subtype.ext ((faceData n hn).2.1 _ _ z hi hj))
    A338122Edges.edge_disjoint Subtype.val_injective
    (fun i j h => ((A338122Edges.edge_subset i h).2.2 j.property))
    cov x
  have res : (Fintype.card Face : ℤ) - (Fintype.card Edge : ℤ) + Fintype.card Vertex = 1 :=
    eulerBySweep F
    (fun i => shearX s '' FC i) (fun i => shearX s '' EC i) (fun i => shearX s (VC i))
    (fun i => ⟨i.property.image _, projectOpen s ((faceData n hn).2.2.1 i.val).1,
      (((faceData n hn).2.2.1 i.val).2.linear_image (shearX s)).ordConnected,
      projected_face_stable (by omega) s hs F hFline i.val⟩)
    (fun i => ⟨A338122Edges.projected_nonempty s i,
      A338122Edges.projected_open (fun r => hs r) i,
      A338122Edges.projected_ordConnected (fun r => hs r) i,
      A338122Edges.projected_stable (fun r => hs r) F (fun z hz => hFv ⟨z,hz⟩) i⟩)
    hFv slices
  rw [show Fintype.card Edge = _ from A338122Edges.edge_count n,
    ← (Nat.card_eq_fintype_card (α := Face)), ← (Nat.card_eq_fintype_card (α := Vertex))] at res
  rw [(faceData n hn).2.2.2]
  change (Nat.card Face : ℤ) = _
  linarith

end A338122Geometry


namespace A338122Finish
open Set OMA.S_oeis_a338122 ThreeRays.Model ThreeRays.Edges ThreeRays.Vertices

theorem finiteV (n : ℕ) : Finite ↥(vertex n) := by
  rw [vertex_split]
  exact ((Set.finite_range origin).union
    (((pair_finite n 0).union (pair_finite n 1)).union (pair_finite n 2)))

theorem region_formula (n : ℕ) (hn : 3 ≤ n) :
    2*regionCount n + 2*(Nat.card (ProperTriples n) : ℤ) =
      6*(Nat.card (ProperPairs n) : ℤ) + (if n%12=0 then 7*(n:ℤ)-16 else 6*(n:ℤ)-4) := by
  classical
  letI := finiteV n
  have hov := A338122Geometry.fanEuler n (by omega)
  have hv : (Nat.card (vertex n) : ℤ) + 2*(Nat.card (BaseTriple n) : ℤ) =
      3 + 3*(Nat.card (BasePair n) : ℤ) := by exact_mod_cast vertex_count n
  have he := geometric_subdivision n
  have ht := Nat.card_congr (tripleCountEquiv n (by omega))
  have hr := track_count n (by omega)
  have hp := corrected_pair_count n hn
  rw [hr, ht] at he
  rw [ht] at hv
  by_cases h : 12 ∣ n
  · obtain ⟨k,rfl⟩ := h
    rw [if_pos (by omega : 12*k%12 = 0)]
    rw [if_pos (dvd_mul_right 12 k)] at he hp
    have e6 : ((12*k : ℕ) : ℤ)/6 = 2*k := by push_cast; omega
    rw [e6] at hp
    push_cast [Nat.cast_sub (show 1 ≤ 12*k by omega)] at he
    push_cast at *
    linarith
  · have h' : n % 12 ≠ 0 := fun e => h (Nat.dvd_of_mod_eq_zero e)
    rw [if_neg h']
    rw [if_neg h] at he hp
    push_cast at he
    linarith

def lin (r : ℕ) : ℤ := match r%12 with
  | 0 => -26 | 2 | 10 => 6 | 3 | 9 => 5 | 4 | 8 => 0 | 6 => -2 | _ => 11

def offset (r : ℕ) : ℤ := match r%12 with
  | 0 => if r=0 then 0 else if r=60 then -24 else if r%24=0 then 192 else 168
  | 1 => -10 | 3 => -2 | 4 | 8 => if r%24=4 ∨ r%24=20 then 24 else 48
  | 5 => -6 | 6 => 24 | 7 => 8 | 9 => 4 | 11 => -12 | _ => 0

def row (n : ℕ) : ℤ := 3*(n:ℤ)^2 + lin (n%120)*n + offset (n%120)

set_option maxHeartbeats 5000000 in
theorem regionRow (n : ℕ) (hn : 3 ≤ n) : 4 * regionCount n = row n := by
  have he := region_formula n hn
  have hp : 12*(Nat.card (ProperPairs n):ℤ) = ThreeRays.PairCount.twelvePairRow n :=
    ThreeRays.PairCount.pair_crossing_formula n hn
  have ht : 4*(Nat.card (ProperTriples n):ℤ) = (let x : ℤ := n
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
      | _ => 14*x-164) := ThreeRays.Charts.Small.triple_count n hn
  have h12 : n%12=(n%120)%12 := by omega
  have h24 : n%24=(n%120)%24 := by omega
  unfold row lin offset ThreeRays.PairCount.twelvePairRow at *
  simp only [h12,h24] at he hp ht ⊢
  generalize h : n%120 = j at he hp ht ⊢
  have hj : j < 120 := h ▸ Nat.mod_lt _ (by decide)
  interval_cases j <;> norm_num at he hp ht ⊢ <;> linarith

theorem rowShift (n : ℕ) :
    row (n+120) - row n = 720*(n:ℤ)+43200+120*lin (n%120) := by
  have s120 : (n+120)%120 = n%120 := by omega
  unfold row
  simp only [s120,Nat.cast_add,Nat.cast_ofNat]
  ring

theorem target : OMA.R_oeis_a338122_R1.H2 := by
  intro n hn
  have h := OMA.R_oeis_a338122_R1.regions_by_sectors.1 n (by omega)
  have h' := OMA.R_oeis_a338122_R1.regions_by_sectors.1 (n+120) (by omega)
  have h0 := regionRow n hn
  have h1 := regionRow (n+120) (by omega)
  have hS := rowShift n
  have hpar : (n+120)%2 = n%2 := by omega
  rw [hpar] at h'
  change _ = 60*(n:ℤ)+3600+10*lin (n%120)
  linarith

end A338122Finish


theorem OMA.solution : OMA.R_oeis_a338122_R1.H2 :=
  A338122Finish.target
