import OMAReductions.R_oeis_a273003_R1_H2_R1

/-!
# OEIS A273003 — the finite decimal prefix sieve for Fibonacci numbers

Credit: @vincentkoc

This formalizes the leading-digit step of @olegalekseevichzu-web's reduction
https://github.com/lefttosolve2/open-math-agents/pull/113857 for the statement
contributed by @eltociear. The sequence is due to Alonso del Arte
(https://oeis.org/A273003). The original computational argument and its
continued-fraction choices are documented in
https://github.com/olegalekseevichzu-web/open-math-agents/blob/950d75f693e5b227eaff53060c5d854246949754/research/oeis-a273003/audit.py.

A word P at the start of F_n confines (φ^n / 10^j)^2 to an interval
with integer endpoints, where j counts the remaining digits. Repeated
squaring bounds decimal logarithms using integer division. For words
with a common initial segment we bound the logarithm once. A cubic Taylor
polynomial and a checked fourth-order remainder enclose the logarithm of
each continuation. Equal digits are evaluated as runs.
A rational approximation to log₁₀ φ leaves at most three possible values
of n p − j q. Inverting p modulo q excludes each index in the required
range. Stars and bars ranks the leading segments; a descending-digit
tree exhausts their continuations.

This proves the four finite prefix bounds. The reduction's unbounded
block-growth inequality is a separate obligation.
-/

namespace FibLeading

/-- The interval from lo to hi, scaled by 10^exp / S. -/
structure Box where
  lo : ℕ
  hi : ℕ
  exp : ℕ

def Bounds (S : ℕ) (b : Box) (x : ℝ) : Prop :=
  (b.lo:ℝ)*10^b.exp ≤ S*x ∧ S*x ≤ (b.hi:ℝ)*10^b.exp

def square (S : ℕ) (b : Box) : Box :=
  let carry := 10*S*S ≤ b.lo*b.lo
  let d := if carry then 10*S else S
  ⟨b.lo*b.lo/d, b.hi*b.hi/d+1, b.exp+b.exp+(if carry then 1 else 0)⟩

def iterate (S : ℕ) : ℕ → Box → Box
  | 0, b => b
  | k+1, b => iterate S k (square S b)

theorem floor_bounds (x d : ℕ) (hd : 0 < d) :
    (x/d : ℕ)*d ≤ x ∧ x ≤ (x/d+1)*d := by
  have z := Nat.mod_add_div x d
  have h := Nat.mod_lt x hd
  constructor
  · exact Nat.div_mul_le_self ..
  · rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (x/d) d]; omega

theorem square_bounds {S : ℕ} (hS : 0 < S) {b : Box} {x : ℝ} (h : Bounds S b x) :
    Bounds S (square S b) (x*x) := by
  obtain ⟨hl,hu⟩ := h
  have sn : (0:ℝ) < S := by exact_mod_cast hS
  have a : 0 ≤ (b.lo:ℝ)*10^b.exp := by positivity
  have ss : 0 ≤ (S:ℝ)*x := a.trans hl
  have ll := mul_self_le_mul_self a hl
  have uu := mul_self_le_mul_self ss hu
  by_cases hc : 10*S*S ≤ b.lo*b.lo <;>
    simp only [Bounds, square, hc, if_true, if_false, Nat.add_zero, pow_add, pow_one, Nat.cast_add, Nat.cast_one]
  all_goals
    first
    | have l := (floor_bounds (b.lo*b.lo) (10*S) (by omega)).1
      have u := (floor_bounds (b.hi*b.hi) (10*S) (by omega)).2
      have l' : (((b.lo*b.lo/(10*S):ℕ):ℝ)*(10*S)) ≤ b.lo*(b.lo:ℝ) := by exact_mod_cast l
      have u' : (b.hi:ℝ)*b.hi ≤ ((((b.hi*b.hi/(10*S):ℕ):ℝ)+1)*(10*S)) := by exact_mod_cast u
      constructor
      · apply (le_of_mul_le_mul_right _ sn)
        nlinarith only [ll, mul_le_mul_of_nonneg_right l' (sq_nonneg ((10:ℝ)^b.exp))]
      · apply (le_of_mul_le_mul_right _ sn)
        nlinarith only [uu, mul_le_mul_of_nonneg_right u' (sq_nonneg ((10:ℝ)^b.exp))]
    | have l := (floor_bounds (b.lo*b.lo) S hS).1
      have u := (floor_bounds (b.hi*b.hi) S hS).2
      have l' : (((b.lo*b.lo/S:ℕ):ℝ)*S) ≤ b.lo*(b.lo:ℝ) := by exact_mod_cast l
      have u' : (b.hi:ℝ)*b.hi ≤ ((((b.hi*b.hi/S:ℕ):ℝ)+1)*S) := by exact_mod_cast u
      constructor
      · apply (le_of_mul_le_mul_right _ sn)
        nlinarith only [ll, mul_le_mul_of_nonneg_right l' (sq_nonneg ((10:ℝ)^b.exp))]
      · apply (le_of_mul_le_mul_right _ sn)
        nlinarith only [uu, mul_le_mul_of_nonneg_right u' (sq_nonneg ((10:ℝ)^b.exp))]

theorem iterate_bounds {S : ℕ} (hS : 0 < S) (k : ℕ) {b : Box} {x : ℝ} (h : Bounds S b x) :
    Bounds S (iterate S k b) (x^(2^k)) := by
  induction k generalizing b x with
  | zero => simpa [iterate] using h
  | succ k ih =>
    have y := ih (square_bounds hS h)
    change Bounds S (iterate S k (square S b)) (x^(2^(k+1)))
    rw [show 2^(k+1) = 2*2^k by rw [pow_succ, Nat.mul_comm], pow_mul, sq]
    exact y

noncomputable def decimalLog (x : ℝ) := Real.log x / Real.log 10

theorem log_bounds {S k : ℕ} (s : 0 < S) {b : Box} {x : ℝ} (hx : 0 < x) (h : Bounds S b x)
    (ok : S ≤ (iterate S k b).lo ∧ (iterate S k b).hi ≤ 100*S) :
    ((iterate S k b).exp : ℝ) ≤ (2^k:ℕ)*decimalLog x ∧
      (2^k:ℕ)*decimalLog x ≤ (iterate S k b).exp+2 := by
  let c := iterate S k b
  obtain ⟨h1,h2⟩ := iterate_bounds s k h
  have sl : (S:ℝ) ≤ c.lo := by exact_mod_cast ok.1
  have su : (c.hi:ℝ) ≤ 100*S := by exact_mod_cast ok.2
  have sp : 0 < (S:ℝ) := by exact_mod_cast s
  have r1 : (10:ℝ)^c.exp ≤ x^(2^k) := by
    apply le_of_mul_le_mul_left _ sp
    exact (mul_le_mul_of_nonneg_right sl (by positivity)).trans h1
  have r2 : x^(2^k) ≤ (10:ℝ)^(c.exp+2) := by
    apply le_of_mul_le_mul_left _ sp
    calc (S:ℝ)*x^(2^k) ≤ (c.hi:ℝ)*10^c.exp := h2
         _ ≤ (100*S)*10^c.exp := mul_le_mul_of_nonneg_right su (by positivity)
         _ = _ := by rw [pow_add];ring
  have l := Real.log_le_log (by positivity) r1
  have u := Real.log_le_log (by positivity) r2
  rw [Real.log_pow, Real.log_pow] at l u
  have T : 0 < Real.log 10 := Real.log_pos (by norm_num)
  unfold decimalLog
  rw [← mul_div_assoc, le_div_iff₀ T, div_le_iff₀ T]
  constructor
  · exact l
  · simpa only [Nat.cast_add, Nat.cast_ofNat] using u

end FibLeading

namespace FibLeading

def rootBox (S r : ℕ) : Box := ⟨(S+r)/2, (S+r)/2+2, 0⟩

theorem root_bounds (S r : ℕ) (_hS : 0 < S) (lo : r*r ≤ 5*S*S) (hi : 5*S*S < (r+1)*(r+1)) :
    Bounds S (rootBox S r) Real.goldenRatio := by
  have sq := Real.sq_sqrt (by norm_num : 0 ≤ (5:ℝ))
  have sr : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg _
  have sl : (r:ℝ)*(r:ℝ) ≤ 5*S*S := by exact_mod_cast lo
  have su : (5:ℝ)*S*S < ((r:ℝ)+1)*(r+1) := by exact_mod_cast hi
  have left : (r:ℝ) ≤ S*Real.sqrt 5 := by
    by_contra! hx
    have t := mul_self_lt_mul_self (by positivity : 0 ≤ (S:ℝ)*Real.sqrt 5) hx
    nlinarith only [t,sl,congrArg (fun z : ℝ => (S:ℝ)^2*z) sq]
  have right : (S:ℝ)*Real.sqrt 5 ≤ r+1 := by
    by_contra! hx
    have t := mul_self_lt_mul_self (by positivity : 0 ≤ (r:ℝ)+1) hx
    nlinarith only [t,su,congrArg (fun z : ℝ => (S:ℝ)^2*z) sq]
  have v := floor_bounds (S+r) 2 (by decide)
  have ll : (((S+r)/2:ℕ):ℝ)*2 ≤ S+r := by exact_mod_cast v.1
  have uu : (S:ℝ)+r ≤ ((((S+r)/2:ℕ):ℝ)+1)*2 := by exact_mod_cast v.2
  simp only [Bounds, rootBox, pow_zero, mul_one, Nat.cast_add, Nat.cast_ofNat, Real.goldenRatio]
  constructor <;> linarith

structure Rotation where
  B : ℕ
  p : ℕ
  q : ℕ
  inv : ℕ

def rotOK (R : Rotation) (S k r : ℕ) : Bool :=
  let c := iterate S k (rootBox S r)
  let D := 2^k
  decide (0<S ∧ r*r ≤ 5*S*S ∧ 5*S*S < (r+1)*(r+1) ∧ S≤c.lo ∧ c.hi≤100*S ∧
    2*R.B*R.p*D ≤ 2*R.B*R.q*c.exp+D ∧ 2*R.B*R.q*(c.exp+2) ≤ 2*R.B*R.p*D+D)

def Near (R : Rotation) : Prop := ∀ n : ℕ, n ≤ R.B →
  2*(n:ℝ)*R.p ≤ 2*n*R.q*decimalLog Real.goldenRatio + 1 ∧
  2*(n:ℝ)*R.q*decimalLog Real.goldenRatio ≤ 2*n*R.p + 1

theorem near_of_check {R : Rotation} {S k r : ℕ} (ok : rotOK R S k r = true) : Near R := by
  simp only [rotOK, decide_eq_true_eq] at ok
  obtain ⟨hs,hr,hr',hl,hu,h1,h2⟩ := ok
  let c := iterate S k (rootBox S r)
  let D : ℕ := 2^k
  let α := decimalLog Real.goldenRatio
  obtain ⟨lc,uc⟩ := log_bounds hs Real.goldenRatio_pos (root_bounds S r hs hr hr') ⟨hl,hu⟩
  change (c.exp:ℝ) ≤ (D:ℝ)*α at lc
  change (D:ℝ)*α ≤ c.exp+2 at uc
  have dpos : (0:ℝ) < D := by dsimp [D]; positivity
  have a1 : 2*(R.B:ℝ)*R.p*D ≤ 2*R.B*R.q*c.exp+D := by exact_mod_cast h1
  have a2 : 2*(R.B:ℝ)*R.q*(c.exp+2) ≤ 2*R.B*R.p*D+D := by exact_mod_cast h2
  have bp : (0:ℝ) ≤ 2*(R.B:ℝ)*R.q := by positivity
  have lo : 2*(R.B:ℝ)*R.p ≤ 2*R.B*R.q*α+1 := by
    apply le_of_mul_le_mul_right _ dpos
    nlinarith only [a1,mul_le_mul_of_nonneg_left lc bp]
  have hi : 2*(R.B:ℝ)*R.q*α ≤ 2*R.B*R.p+1 := by
    apply le_of_mul_le_mul_right _ dpos
    nlinarith only [a2,mul_le_mul_of_nonneg_left uc bp]
  intro n hn
  have nn : (0:ℝ) ≤ n := by positivity
  have nb : (n:ℝ) ≤ R.B := by exact_mod_cast hn
  by_cases a : (R.p:ℝ) ≤ R.q*α
  · constructor
    · nlinarith only [mul_le_mul_of_nonneg_left a nn]
    · nlinarith only [hi,mul_le_mul_of_nonneg_right nb (sub_nonneg.mpr a)]
  · have a' := le_of_not_ge a
    constructor
    · nlinarith only [lo,mul_le_mul_of_nonneg_right nb (sub_nonneg.mpr a')]
    · nlinarith only [mul_le_mul_of_nonneg_left a' nn]

def wordBox (S w P : ℕ) : Box :=
  let d := 10^(2*w)
  ⟨5*(P-1)^2*S/d, 5*(P+2)^2*S/d+1, 2*w⟩

/-- Losing one unit to Binet's conjugate is enough at either end of a
decimal prefix. Squaring eliminates the square root from both endpoints. -/
theorem binet_window {n j P : ℕ} (hp : 0 < P) (lo : P*10^j ≤ Nat.fib n)
    (hi : Nat.fib n < (P+1)*10^j) :
    5*((P-1:ℕ):ℝ)^2 ≤ (Real.goldenRatio^n/(10:ℝ)^j)^2 ∧
    (Real.goldenRatio^n/(10:ℝ)^j)^2 ≤ 5*((P+2:ℕ):ℝ)^2 := by
  let t := (10:ℝ)^j
  have t1 : 1 ≤ t := one_le_pow₀ (by norm_num)
  have tp : 0 < t := by linarith
  have r1 : 1 ≤ Real.sqrt 5 := by norm_num
  have rs : (Real.sqrt 5)^2 = 5 := Real.sq_sqrt (by norm_num)
  have rt : 1 ≤ Real.sqrt 5*t := one_le_mul_of_one_le_of_one_le r1 t1
  have ab : |Real.goldenConj| ≤ 1 := abs_le.mpr ⟨Real.neg_one_lt_goldenConj.le,by linarith [Real.goldenConj_neg]⟩
  have bound := pow_le_one₀ (abs_nonneg _) ab (n:=n)
  rw [← abs_pow] at bound
  obtain ⟨cl,cu⟩ := abs_le.mp bound
  have be := Real.coe_fib_eq n
  rw [eq_div_iff (by positivity)] at be
  have ll : (P:ℝ)*t ≤ Nat.fib n := by dsimp [t]; exact_mod_cast lo
  have uu : (Nat.fib n:ℝ) ≤ ((P:ℝ)+1)*t := by dsimp [t]; exact_mod_cast hi.le
  have l : Real.sqrt 5*((P-1:ℕ):ℝ) ≤ Real.goldenRatio^n/t := by
    rw [le_div_iff₀ tp, Nat.cast_sub (by omega : 1 ≤ P), Nat.cast_one]
    nlinarith only [be,cl,rt,mul_le_mul_of_nonneg_left ll (Real.sqrt_nonneg 5)]
  have u : Real.goldenRatio^n/t ≤ Real.sqrt 5*(P+2:ℕ) := by
    rw [div_le_iff₀ tp]
    push_cast
    nlinarith only [be,cu,rt,mul_le_mul_of_nonneg_left uu (Real.sqrt_nonneg 5)]
  constructor
  · have h := pow_le_pow_left₀ (by positivity) l 2
    rwa [mul_pow,rs] at h
  · have h := pow_le_pow_left₀ (by positivity) u 2
    rwa [mul_pow,rs] at h

theorem word_bounds (S w P : ℕ) {x : ℝ} (l : 5*((P-1:ℕ):ℝ)^2 ≤ x)
    (u : x ≤ 5*((P+2:ℕ):ℝ)^2) : Bounds S (wordBox S w P) x := by
  let d : ℕ := 10^(2*w)
  have hd : 0 < d := by dsimp [d];positivity
  have L := (floor_bounds (5*(P-1)^2*S) d hd).1
  have U := (floor_bounds (5*(P+2)^2*S) d hd).2
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_left l (by positivity : (0:ℝ) ≤ S))
    simp only [wordBox]; unfold d at L
    rw [mul_comm (S:ℝ)]
    exact_mod_cast L
  · apply le_trans (mul_le_mul_of_nonneg_left u (by positivity : (0:ℝ) ≤ S))
    simp only [wordBox]; unfold d at U
    rw [mul_comm (S:ℝ)]
    exact_mod_cast U

end FibLeading

namespace FibLeading

def outsideBand (R : Rotation) (h z : ℕ) : Bool :=
  let n := (z*R.inv)%R.q
  decide (h<z ∨ n<500 ∨ R.B≤n)

theorem log_binet (n j : ℕ) :
    decimalLog ((Real.goldenRatio^n/(10:ℝ)^j)^2) =
      2*((n:ℝ)*decimalLog Real.goldenRatio-j) := by
  unfold decimalLog
  rw [Real.log_pow,Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  field_simp [ne_of_gt (Real.log_pos (by norm_num : (1:ℝ)<10))]
  push_cast
  ring

theorem index_band {E F D p q n j : ℕ} {α : ℝ} (hd : 0<D)
    (rlo : 2*(n:ℝ)*p ≤ 2*n*q*α+1) (rhi : 2*(n:ℝ)*q*α ≤ 2*n*p+1)
    (elo : (E:ℝ) ≤ D*(2*(n*α-j))) (ehi : (D:ℝ)*(2*(n*α-j)) ≤ (F:ℝ)) :
    let z := n*p-j*q
    n*p=z+j*q ∧ (q*E-D)/(2*D) ≤ z ∧ z ≤ (q*F+D)/(2*D) := by
  let z := n*p-j*q
  have dn : (0:ℝ) ≤ D := by positivity
  have qn : (0:ℝ) ≤ q := by positivity
  have L : (q*E+2*(j*q)*D:ℕ) ≤ (2*(n*p)+1)*D := by
    exact_mod_cast (show (q:ℝ)*E+2*(j*q)*D ≤ (2*(n*p)+1)*D by
      nlinarith only [mul_le_mul_of_nonneg_left elo qn, mul_le_mul_of_nonneg_right rhi dn])
  have U : (2*(n*p)*D:ℕ) ≤ q*F+2*(j*q)*D+D := by
    exact_mod_cast (show 2*((n:ℝ)*p)*D ≤ q*F+2*(j*q)*D+D by
      nlinarith only [mul_le_mul_of_nonneg_left ehi qn, mul_le_mul_of_nonneg_right rlo dn])
  have J : 2*(j*q) ≤ 2*(n*p)+1 := Nat.le_of_mul_le_mul_right (Nat.le_trans (Nat.le_add_left ..) L) hd
  have eq : n*p=z+j*q := by dsimp [z];omega
  rw [eq] at L U
  have ll : q*E ≤ z*(2*D)+D := by nlinarith only [L]
  have uu : z*(2*D) ≤ q*F+D := by nlinarith only [U]
  have pos : 0<2*D := by omega
  refine ⟨eq,?_,(Nat.le_div_iff_mul_le pos).mpr uu⟩
  calc (q*E-D)/(2*D) ≤ (z*(2*D))/(2*D) := Nat.div_le_div_right (by omega)
       _ = z := Nat.mul_div_cancel _ pos

theorem residue (R : Rotation) (n j z : ℕ) (nq : n < R.q)
    (inv : (R.p*R.inv)%R.q=1) (eq : n*R.p=z+j*R.q) : (z*R.inv)%R.q=n := by
  calc
    (z*R.inv)%R.q = ((z+j*R.q)*R.inv)%R.q := by
      rw [Nat.add_mul,show j*R.q*R.inv=j*R.inv*R.q by ring, Nat.add_mul_mod_self_right]
    _ = n*(R.p*R.inv)%R.q := by rw [←eq,Nat.mul_assoc]
    _ = n := by rw [Nat.mul_mod,inv,Nat.mul_one,Nat.mod_mod,Nat.mod_eq_of_lt nq]

end FibLeading

namespace FibLeading

theorem logspan {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    (b-a)/b ≤ Real.log b-Real.log a ∧ Real.log b-Real.log a ≤ (b-a)/a := by
  have l := Real.log_le_sub_one_of_pos (div_pos ha hb)
  have u := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div ha.ne' hb.ne'] at l
  rw [Real.log_div hb.ne' ha.ne'] at u
  have p : (b-a)/b=1-a/b := by field_simp
  have q : (b-a)/a=b/a-1 := by field_simp
  rw [p,q]
  exact ⟨by linarith,u⟩

structure Slope where
  den : ℕ
  low : ℕ
  high : ℕ

def Slope.valid (v : Slope) :=
  0<v.den ∧ (v.low:ℝ) ≤ v.den / Real.log 10 ∧ (v.den:ℝ)/Real.log 10 ≤ v.high

def unitBox (S C : ℕ) : Box := ⟨S+S/C,S+S/C+1,0⟩

def slopeOK (v : Slope) (S k : ℕ) : Bool :=
  let c := iterate S k (unitBox S v.den)
  let D := 2^k
  decide (0<S ∧ 0<v.den ∧ S≤c.lo ∧ c.hi≤100*S ∧
    v.low*D ≤ v.den^2*c.exp ∧ v.den*(v.den+1)*(c.exp+2) ≤ v.high*D)

theorem slope_checked (v : Slope) {S k : ℕ} (ok : slopeOK v S k = true) : v.valid := by
  simp only [slopeOK,decide_eq_true_eq] at ok
  obtain ⟨hs,hc,cl,cu,hl,hu⟩ := ok
  let C : ℝ := v.den
  let x : ℝ := 1+1/C
  have cp : 0<C := by dsimp [C]; exact_mod_cast hc
  have xp : 0<x := by dsimp [x];positivity
  have r := floor_bounds S v.den hc
  have l : ((S/v.den:ℕ):ℝ)*C ≤ S := by dsimp [C];exact_mod_cast r.1
  have u : (S:ℝ) ≤ (((S/v.den:ℕ):ℝ)+1)*C := by dsimp [C];exact_mod_cast r.2
  have cover : Bounds S (unitBox S v.den) x := by
    simp only [Bounds,unitBox,pow_zero,mul_one,Nat.cast_add,Nat.cast_one,x]
    constructor <;> field_simp <;> nlinarith only [l,u]
  let c := iterate S k (unitBox S v.den)
  let D : ℝ := (2^k:ℕ)
  have dp : 0<D := by dsimp [D];positivity
  have ⟨al,au⟩ := log_bounds hs xp cover ⟨cl,cu⟩
  change (c.exp:ℝ) ≤ D*decimalLog x at al
  change D*decimalLog x ≤ c.exp+2 at au
  have logp : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have ⟨LL,UU⟩ := logspan zero_lt_one xp
  simp only [Real.log_one,sub_zero] at LL UU
  have lt : 1 ≤ (C+1)*Real.log x := by
    have qx : x*C=C+1 := by dsimp [x];field_simp
    have qz : (x-1)*C=1 := by linarith
    calc 1 = (x-1)*C := qz.symm
         _ ≤ (Real.log x*x)*C := mul_le_mul_of_nonneg_right ((div_le_iff₀ xp).mp LL) cp.le
         _ = (C+1)*Real.log x := by rw [← qx];ring
  have ut : C*Real.log x ≤ 1 := by
    dsimp only [x] at UU ⊢
    simp only [div_one,add_sub_cancel_left] at UU
    have Q := (le_div_iff₀ cp).mp UU
    linarith
  have dl : C * decimalLog x ≤ 1/Real.log 10 := by
    unfold decimalLog;rw [←mul_div_assoc];exact div_le_div_of_nonneg_right ut logp.le
  have du : 1/Real.log 10 ≤ (C+1)*decimalLog x := by
    unfold decimalLog;rw [←mul_div_assoc];exact div_le_div_of_nonneg_right lt logp.le
  have hlo : v.low*D ≤ C^2*c.exp := by dsimp [C,D,c];exact_mod_cast hl
  have hhi : C*(C+1)*(c.exp+2) ≤ v.high*D := by dsimp [C,D,c];exact_mod_cast hu
  refine ⟨hc,?_,?_⟩
  · apply le_of_mul_le_mul_right _ dp
    calc (v.low:ℝ)*D ≤ C^2*c.exp := hlo
         _ ≤ C^2*(D*decimalLog x) := mul_le_mul_of_nonneg_left al (sq_nonneg C)
         _ ≤ (C/Real.log 10)*D := by
           have m := mul_le_mul_of_nonneg_left dl (show 0≤C*D by positivity)
           rw [show C^2*(D*decimalLog x)=C*D*(C*decimalLog x) by ring,
             show (C/Real.log 10)*D=C*D*(1/Real.log 10) by ring]
           exact m
  · apply le_of_mul_le_mul_right _ dp
    calc (C/Real.log 10)*D ≤ C*(C+1)*(D*decimalLog x) := by
           have m := mul_le_mul_of_nonneg_left du (show 0≤C*D by positivity)
           rw [show (C/Real.log 10)*D=C*D*(1/Real.log 10) by ring,
             show C*(C+1)*(D*decimalLog x)=C*D*((C+1)*decimalLog x) by ring]
           exact m
         _ ≤ C*(C+1)*(c.exp+2) := mul_le_mul_of_nonneg_left au (by positivity)
         _ ≤ v.high*D := hhi

end FibLeading

namespace PrefixWords
open OMA.S_oeis_a273003

def roll (acc : ℕ) (ds : List ℕ) := ds.foldl (fun v d => 10*v+d) acc

theorem roll_formula (acc : ℕ) (ds : List ℕ) :
    roll acc ds = 10^ds.length*acc + Nat.ofDigits 10 ds.reverse := by
  induction ds generalizing acc with
  | nil => simp [roll]
  | cons a ds ih =>
    change roll (10*acc+a) ds = _
    rw [ih, List.reverse_cons, Nat.ofDigits_append]
    simp only [List.length_reverse,List.length_cons,Nat.ofDigits_singleton,pow_succ]
    ring

theorem take_high (low w : ℕ) (ds : List ℕ) (order : ds.Pairwise fun a b => b≤a)
    (h : w ≤ ds.countP (fun d => decide (low≤d))) : ∀ d ∈ ds.take w, low≤d := by
  induction w generalizing ds with
  | zero => simp
  | succ w ih =>
    cases ds with
    | nil => simp at h
    | cons a ds =>
      obtain ⟨cap,sorted⟩ := List.pairwise_cons.mp order
      have aok : low≤a := by
        by_contra! ha
        have zero : ds.countP (fun d => decide (low≤d)) = 0 := List.countP_eq_zero.mpr (by
          intro d hd
          simp only [decide_eq_true_eq, not_le]
          exact (cap d hd).trans_lt ha)
        simp [ha.not_ge,zero] at h
      simp only [List.countP_cons,aok,decide_true,ite_true] at h
      intro d hd
      rcases List.mem_cons.mp (List.take_succ_cons ▸ hd) with e|m
      · simpa only [e] using aok
      · exact ih ds sorted (by omega) d m

theorem representation {v low w : ℕ} (ord : IsDescendingDigits v)
    (cnt : w ≤ (Nat.digits 10 v).countP (fun d => decide (low≤d))) :
    ∃ ds : List ℕ, ds.length=w ∧ ds.Pairwise (fun a b => b≤a) ∧
      (∀ d ∈ ds, low≤d ∧ d≤9) ∧ ∃ j, roll 0 ds * 10^j ≤ v ∧ v < (roll 0 ds+1)*10^j := by
  let all := (Nat.digits 10 v).reverse
  let ds := all.take w
  let tail := all.drop w
  have ct : w ≤ all.countP (fun d => decide (low≤d)) := by simpa [all] using cnt
  have len : w ≤ all.length := ct.trans List.countP_le_length
  have digs (d) (h : d ∈ all) : d<10 :=
    Nat.digits_lt_base (by decide) (by simpa only [all,List.mem_reverse] using h)
  refine ⟨ds, by simp [ds,List.length_take, Nat.min_eq_left len], ord.take, ?_, tail.length, ?_⟩
  · intro d hd
    exact ⟨take_high low w all ord ct d hd, by have := digs d ((List.take_sublist w all).subset hd); omega⟩
  · have split : tail.reverse ++ ds.reverse = Nat.digits 10 v := by
      rw [← List.reverse_append]; simp [ds,tail,all]
    have eq := congrArg (Nat.ofDigits 10) split
    rw [Nat.ofDigits_append,Nat.ofDigits_digits, List.length_reverse] at eq
    have less := Nat.ofDigits_lt_base_pow_length (l:=tail.reverse) (by decide : 1<10) (by
      intro d hd; exact digs d ((List.drop_sublist _ _).subset (List.mem_reverse.mp hd)))
    rw [List.length_reverse] at less
    rw [roll_formula]
    simp only [Nat.mul_zero,Nat.zero_add]
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (Nat.ofDigits 10 ds.reverse)]
    omega

/-- Stars and bars counts the length-h words on s+1 consecutive digits. -/
def size (h s : ℕ) := (h+s).descFactorial s / s.factorial

theorem size_eq (h s : ℕ) : size h s = (h+s).choose s := (Nat.choose_eq_descFactorial_div_factorial _ _).symm

theorem size_split (h s : ℕ) : size (h+1) (s+1) = size (h+1) s + size h (s+1) := by
  simp only [size_eq]
  rw [show h+1+(s+1)=(h+1+s)+1 by omega, Nat.choose_succ_succ]
  rw [show h+(s+1)=h+1+s by omega]

/-- Unrank a nonincreasing word while retaining its final digit as a cap. -/
def unrank (low : ℕ) : (h s i acc : ℕ) → ℕ × ℕ
  | 0, s, _, acc => (acc,s)
  | h+1,0,i,acc => unrank low h 0 i (10*acc+low)
  | h+1,s+1,i,acc => if i < size (h+1) s then unrank low (h+1) s i acc
    else unrank low h (s+1) (i-size (h+1) s) (10*acc+(low+(s+1)))
termination_by h s _ _ => h+s

theorem unrank_complete (low h s acc : ℕ) (head tail : List ℕ) (len : head.length=h)
    (ord : (head++tail).Pairwise fun a b => b≤a)
    (digs : ∀ d ∈ head++tail, low≤d ∧ d≤low+s) :
    ∃ i < size h s, (unrank low h s i acc).1 = roll acc head ∧
      ∀ d ∈ tail, d≤low+(unrank low h s i acc).2 := by
  cases head with
  | nil =>
    subst h
    refine ⟨0,by simp [size_eq],by simp [unrank, roll],?_⟩
    intro d hd
    simpa [unrank] using (digs d (by simpa using hd)).2
  | cons a head =>
    subst h
    obtain ⟨bound,sorted⟩ := List.pairwise_cons.mp ord
    obtain ⟨al,au⟩ := digs a (by simp)
    by_cases eq : a=low+s
    · obtain ⟨i,hi,hroll,hcap⟩ := unrank_complete low head.length s (10*acc+a) head tail rfl sorted
        (fun d hd => digs d (List.mem_cons_of_mem _ hd))
      cases s with
      | zero =>
        use i
        simp only [size_eq,Nat.choose_zero_right] at hi ⊢
        simp only [Nat.add_zero] at eq
        subst a
        exact ⟨hi, by simpa [unrank,roll] using hroll, by simpa [unrank] using hcap⟩
      | succ s =>
        refine ⟨size (head.length+1) s+i,by rw [List.length_cons,size_split];omega,?_,?_⟩
        · simp [unrank,Nat.not_lt.mpr (Nat.le_add_right ..),← eq,roll] at *; assumption
        · simpa [unrank,Nat.not_lt.mpr (Nat.le_add_right ..),← eq] using hcap
    · cases s with
      | zero => omega
      | succ s =>
        have smaller : ∀ d ∈ (a::head)++tail, low≤d ∧ d≤low+s := by
          intro d hd; refine ⟨(digs d hd).1,?_⟩
          rcases List.mem_cons.mp hd with e|m
          · omega
          · have := bound d m;omega
        obtain ⟨i,hi,hroll,hcap⟩ := unrank_complete low (a::head).length s acc (a::head) tail rfl ord smaller
        change i < size (head.length+1) s at hi
        refine ⟨i,by rw [List.length_cons,size_split];exact hi.trans_le (Nat.le_add_right ..),?_,?_⟩
        · change (unrank low (head.length+1) (s+1) i acc).1 = _
          rw [unrank,if_pos hi];exact hroll
        · change ∀ d ∈ tail, d≤low+(unrank low (head.length+1) (s+1) i acc).2
          rw [unrank,if_pos hi];exact hcap
termination_by h+s

end PrefixWords

namespace FibLeading

structure Round where
  rot : Rotation
  low : ℕ
  span : ℕ
  front : ℕ
  back : ℕ
  bits : ℕ

end FibLeading

namespace FibLeading

def appendDigitRun (a digit len : ℕ) : ℕ :=
  let t := 10^len
  a*t+digit*((t-1)/9)

def runs (f : ℕ → Bool) (low : ℕ) : (span len acc : ℕ) → Bool
  | 0, len, acc => f (appendDigitRun acc low len)
  | span+1, len, acc => (List.range (len+1)).all fun i =>
    runs f low span (len-i) (appendDigitRun acc (low+(span+1)) i)

def cubicPart (D g A C s : ℕ) : ℕ :=
  D*g*s*(6*A^2-(3*A-2*s)*s)/(3*C*A^3)

/-- Evaluate a shared natural number before using it several times in a certificate. -/
def withNat {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  match n with
  | 0 => f 0
  | k+1 => f (k+1)

theorem withNat_eq {α : Type} (n : ℕ) (f : ℕ → α) : withNat n f=f n := by cases n <;> rfl

def cubicTest (R : Rotation) (E D g A C s : ℕ) : Bool :=
  withNat s fun s =>
  withNat (E+cubicPart D g A C s) fun m =>
  withNat ((R.q*(m-3)-D)/(2*D)) fun a =>
  withNat ((R.q*(m+7)+D)/(2*D)) fun b =>
  decide (b≤a+2) && outsideBand R b a && outsideBand R b (a+1) && outsideBand R b (a+2)

def withAnchor (c : Round) (v : Slope) (x : ℕ) (test : (ℕ → Bool) → Bool) : Bool :=
  let D := 2^c.bits
  let S := 2^(c.bits+22)
  let T := 10^c.back
  let A := x*T
  let b := iterate S c.bits (wordBox S (c.front+c.back) A)
  match b.exp with
  | 0 => false
  | e+1 => decide (2≤A ∧ 3≤e+1 ∧ S≤b.lo ∧ b.hi≤100*S ∧ 2*T≤A ∧ 4*D*v.high*T^4≤v.den*A^4 ∧
      4*D*v.high≤v.den*(A-1) ∧ 2*D*(v.high-v.low)≤v.den) &&
    test (cubicTest c.rot (e+1) D v.low A v.den)

def cubicAnchor (c : Round) (v : Slope) (x cap : ℕ) : Bool :=
  withAnchor c v x (fun f => runs f c.low cap c.back 0)

def cubicHead (c : Round) (v : Slope) (i : ℕ) : Bool :=
  let head := PrefixWords.unrank c.low c.front c.span i 0
  cubicAnchor c v head.1 head.2

end FibLeading

namespace FibLeading

noncomputable def logPoly (u : ℝ) : ℝ := u-u^2/2+u^3/3

theorem log_poly_error {u : ℝ} (hu : 0≤u) (hv : u≤1/2) :
    |Real.log (1+u)-logPoly u| ≤ 2*u^4 := by
  have h := Real.abs_log_sub_add_sum_range_le (x:=-u) (by rw [abs_neg,abs_of_nonneg hu]; linarith) 3
  have form : (∑ i ∈ Finset.range 3, (-u)^(i+1)/((i:ℝ)+1))+Real.log (1- -u)
      = Real.log (1+u)-logPoly u := by
    norm_num [Finset.sum_range_succ,logPoly];ring
  rw [form,abs_neg,abs_of_nonneg hu] at h
  refine h.trans ((div_le_iff₀ (by linarith : 0<1-u)).mpr ?_)
  have mul := mul_le_mul_of_nonneg_left hv (show 0≤2*u^4 by positivity)
  norm_num at mul ⊢
  linarith

theorem log_poly_range {u : ℝ} (hu : 0≤u) (hv : u≤1/2) : 0≤logPoly u ∧ logPoly u≤1 := by
  have h2 : u^2≤u := by nlinarith [mul_nonneg hu (show 0≤1-u by linarith)]
  have h3 : u^3≤u^2 := by nlinarith [mul_nonneg (sq_nonneg u) (show 0≤1-u by linarith)]
  unfold logPoly; constructor <;> nlinarith [sq_nonneg u, pow_nonneg hu 3]

theorem log_increment {A B : ℝ} (a : 0<A) (b : 0<B) :
    decimalLog (5*B^2)-decimalLog (5*A^2) =
      2*(1/Real.log 10)*Real.log (B/A) := by
  unfold decimalLog
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_mul (by norm_num) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_div b.ne' a.ne']
  push_cast;ring

theorem scaled_cubic {D u g G C b : ℝ} (d : 0≤D) (c : 0<C) (bp : 0≤b)
    (lo : g/C≤b) (hi : b≤G/C) (u0 : 0≤u) (u1 : u≤1/2)
    (err : 4*D*G*u^4≤C) (spread : 2*D*(G-g)≤C) :
    let m := 2*D*(g/C)*logPoly u
    m-1 ≤ 2*D*b*Real.log (1+u) ∧ 2*D*b*Real.log (1+u) ≤ m+2 := by
  have ⟨el,eu⟩ := abs_le.mp (log_poly_error u0 u1)
  have ⟨pl,pu⟩ := log_poly_range u0 u1
  have db : 0≤2*D*b := by positivity
  have e1 : (2*D*b)*(2*u^4)≤1 := by
    calc _ = (4*D*u^4)*b := by ring
         _ ≤ (4*D*u^4)*(G/C) := mul_le_mul_of_nonneg_left hi (by positivity)
         _ ≤ 1 := by rw [←mul_div_assoc,div_le_iff₀ c,one_mul]; linarith only [err]
  have e2 : 2*D*(b-g/C) ≤ 1 := by
    calc _ ≤ 2*D*(G/C-g/C) := mul_le_mul_of_nonneg_left (sub_le_sub_right hi _) (by positivity)
         _ ≤ 1 := by rw [←sub_div,←mul_div_assoc,div_le_iff₀ c,one_mul];exact spread
  have ex := mul_le_mul_of_nonneg_right pu (mul_nonneg (show 0≤2*D by positivity) (sub_nonneg.mpr lo))
  have low := mul_le_mul_of_nonneg_right lo (mul_nonneg (show 0≤2*D by positivity) pl)
  have el' := mul_le_mul_of_nonneg_left el db
  have eu' := mul_le_mul_of_nonneg_left eu db
  dsimp only
  constructor <;> nlinarith only [e1,e2,ex,low,el',eu']

theorem jitter {D a b G C : ℝ} (hd : 0≤D) (ha : 0<a) (ab : a≤b) (dist : b≤a+2)
    (hc : 0<C) (hi : 1/Real.log 10 ≤ G/C) (budget : 4*D*G≤C*a) :
    D*decimalLog (5*b^2) ≤ D*decimalLog (5*a^2)+1 := by
  have bp := ha.trans_le ab
  have lp : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have dlog := (logspan ha bp).2
  rw [←Real.log_div bp.ne' ha.ne'] at dlog
  have p : Real.log (b/a) ≤ 2/a := dlog.trans (div_le_div_of_nonneg_right (by linarith) ha.le)
  have k := mul_le_mul_of_nonneg_left p (show 0≤2*D*(1/Real.log 10) by positivity)
  have k' := mul_le_mul_of_nonneg_left hi (show 0≤4*D/a by positivity)
  have g : (4*D/a)*(G/C)≤1 := by
    rw [div_mul_div_comm,div_le_iff₀ (mul_pos ha hc),one_mul,mul_comm a C];exact budget
  have h : 2*D*(1/Real.log 10)*(2/a) ≤ 1 := by
    calc _ = (4*D/a)*(1/Real.log 10) := by ring
         _ ≤ _ := k'.trans g
  have Y := log_increment ha bp
  nlinarith only [k.trans h, congrArg (fun y : ℝ => D*y) Y]

end FibLeading

namespace FibLeading
private def ones : ℕ → ℕ
  | 0 => 0
  | n+1 => 10*ones n+1

private theorem ones_eq (n : ℕ) : 9*ones n+1=10^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ones,pow_succ,←ih];ring

theorem roll_run (acc d n : ℕ) : PrefixWords.roll acc (List.replicate n d) = appendDigitRun acc d n := by
  have H (k) : (10^k-1)/9 = ones k := by rw [← ones_eq k];omega
  induction n generalizing acc with
  | zero => simp [appendDigitRun,PrefixWords.roll]
  | succ n ih =>
    rw [List.replicate_succ]
    change PrefixWords.roll (10*acc+d) _ = _
    rw [ih]
    simp only [appendDigitRun]
    rw [H n,H (n+1),ones,pow_succ,← ones_eq n];ring

private theorem split_run {low s : ℕ} (ds : List ℕ)
    (ord : ds.Pairwise fun a b => b≤a) (digs : ∀ d ∈ ds, low≤d ∧ d≤low+(s+1)) :
    ∃ i rest, ds=List.replicate i (low+(s+1)) ++ rest ∧
      rest.Pairwise (fun a b => b≤a) ∧ ∀ d ∈ rest, low≤d ∧ d≤low+s := by
  induction ds with
  | nil => exact ⟨0,[],rfl,.nil,by simp⟩
  | cons a ds ih =>
    obtain ⟨bound,sorted⟩ := List.pairwise_cons.mp ord
    by_cases h : a=low+(s+1)
    · obtain ⟨i,rest,e,ord',cap⟩ := ih sorted (fun d m => digs d (List.mem_cons_of_mem _ m))
      exact ⟨i+1,rest,by rw [List.replicate_succ,List.cons_append,←e,h],ord',cap⟩
    · refine ⟨0,a::ds,rfl,ord,?_⟩
      intro d m
      have da := (digs a (by simp)).2
      refine ⟨(digs d m).1,?_⟩
      rcases List.mem_cons.mp m with e|e
      · omega
      · have := bound d e;omega

theorem runs_sound {f : ℕ → Bool} {low s : ℕ} (acc : ℕ) (ds : List ℕ)
    (ord : ds.Pairwise fun a b => b≤a) (digs : ∀ d ∈ ds, low≤d ∧ d≤low+s)
    (ok : runs f low s ds.length acc = true) : f (PrefixWords.roll acc ds) = true := by
  induction s generalizing acc ds with
  | zero =>
    have e : ds=List.replicate ds.length low := List.eq_replicate_iff.mpr ⟨rfl, fun d m => by
      obtain ⟨l,u⟩ := digs d m;omega⟩
    rw [show PrefixWords.roll acc ds = appendDigitRun acc low ds.length by
      conv_lhs => rw [e]
      exact roll_run ..]
    exact ok
  | succ s ih =>
    obtain ⟨i,rest,eq,sorted,cap⟩ := split_run ds ord digs
    have len : ds.length=i+rest.length := by rw [eq];simp
    have check := List.all_eq_true.mp ok i (List.mem_range.mpr (by omega))
    rw [show ds.length-i=rest.length by omega] at check
    rw [eq]
    change f ((List.replicate i (low+(s+1)) ++ rest).foldl _ acc) = true
    rw [List.foldl_append]
    change f (PrefixWords.roll (PrefixWords.roll acc (List.replicate i _)) rest)=true
    rw [roll_run]
    exact ih _ rest sorted cap check

end FibLeading

namespace FibLeading

theorem cubic_floor {D g A C s : ℕ} (a : 0<A) (c : 0<C) (sa : s≤A) :
    let m := cubicPart D g A C s
    let y := 2*(D:ℝ)*(g/(C:ℝ))*logPoly (s/(A:ℝ))
    (m:ℝ) ≤ y ∧ y ≤ (m:ℝ)+1 := by
  let N := D*g*s*(6*A^2-(3*A-2*s)*s)
  let V := 3*C*A^3
  have vp : 0<V := by dsimp [V];positivity
  have ⟨l,u⟩ := floor_bounds N V vp
  have sub1 : 2*s≤3*A := by omega
  have sub2 : (3*A-2*s)*s ≤ 6*A^2 := by
    calc _ ≤ (3*A)*A := Nat.mul_le_mul (Nat.sub_le ..) sa
         _ ≤ _ := by nlinarith
  have num : (N:ℝ) = D*g*s*(6*(A:ℝ)^2-(3*A-2*s)*s) := by
    dsimp only [N];push_cast [Nat.cast_sub sub2,Nat.cast_sub sub1];ring
  have den : (V:ℝ)=3*(C:ℝ)*A^3 := by dsimp [V];push_cast;rfl
  have exactVal : 2*(D:ℝ)*(g/(C:ℝ))*logPoly (s/(A:ℝ)) = N/V := by
    rw [num,den];unfold logPoly;field_simp;ring
  rw [exactVal]
  change ((N/V:ℕ):ℝ) ≤ (N:ℝ)/V ∧ (N:ℝ)/V ≤ (N/V:ℕ)+1
  rw [le_div_iff₀ (Nat.cast_pos.mpr vp),div_le_iff₀ (Nat.cast_pos.mpr vp)]
  exact ⟨by exact_mod_cast l,by exact_mod_cast u⟩

theorem cubic_interval {A T D E s : ℕ} {v : Slope} {x : ℝ}
    (sv : v.valid) (ha : 2≤A) (ee : 3≤E) (st : s≤T) (small : 2*T≤A)
    (fourth : 4*D*v.high*T^4≤v.den*A^4) (near : 4*D*v.high≤v.den*(A-1))
    (spread : 2*D*(v.high-v.low)≤v.den)
    (al : (E:ℝ) ≤ D*decimalLog (5*(A:ℝ)^2))
    (au : (D:ℝ)*decimalLog (5*(A:ℝ)^2) ≤ E+2)
    (xl : 5*((A+s-1:ℕ):ℝ)^2 ≤ x) (xu : x ≤ 5*((A+s+2:ℕ):ℝ)^2) :
    let m := E+cubicPart D v.low A v.den s
    ((m-3:ℕ):ℝ) ≤ D*decimalLog x ∧ (D:ℝ)*decimalLog x ≤ (m+7:ℕ) := by
  obtain ⟨hc,gl,gu⟩ := sv
  let a : ℝ := A
  let t : ℝ := T
  let b : ℝ := a+s
  let C : ℝ := v.den
  let u : ℝ := s/a
  have ap : 0<a := by dsimp [a];exact_mod_cast (show 0<A by omega)
  have cp : 0<C := Nat.cast_pos.mpr hc
  have dn : (0:ℝ)≤D := by positivity
  have sn : (0:ℝ)≤ s := by positivity
  have bp : 0<b := by dsimp [b];positivity
  have atwo : 2≤a := by dsimp [a];exact_mod_cast ha
  have su : 0≤u := div_nonneg sn ap.le
  have st' : (s:ℝ)≤t := by dsimp [t];exact_mod_cast st
  have sm : 2*t≤a := by dsimp [t,a];exact_mod_cast small
  have su' : u≤1/2 := (div_le_iff₀ ap).mpr (by linarith)
  have lp : 0<Real.log 10 := Real.log_pos (by norm_num)
  have cl : (v.low:ℝ)/C ≤ 1/Real.log 10 := by
    apply (div_le_iff₀ cp).mpr;simpa only [C,one_div,div_eq_mul_inv,mul_comm,one_mul] using gl
  have cu : 1/Real.log 10 ≤ (v.high:ℝ)/C := by
    apply (le_div_iff₀ cp).mpr;simpa only [C,one_div,div_eq_mul_inv,mul_comm,one_mul] using gu
  have fr : 4*(D:ℝ)*v.high*t^4 ≤ C*a^4 := by dsimp [C,a,t];exact_mod_cast fourth
  have err : 4*(D:ℝ)*v.high*u^4 ≤ C := by
    dsimp [u]; rw [div_pow,←mul_div_assoc,div_le_iff₀ (pow_pos ap 4)]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ sn st' 4) (by positivity)).trans fr
  have ordered : v.low≤v.high := by exact_mod_cast gl.trans gu
  have sp : 2*(D:ℝ)*(v.high-v.low)≤C := by
    dsimp [C];rw [←Nat.cast_sub ordered];exact_mod_cast spread
  have ⟨ll,uu⟩ := scaled_cubic dn cp (by positivity : 0≤1/Real.log 10) cl cu su su' err sp
  have eq : 1+u=b/a := by dsimp [u,b];field_simp
  rw [eq] at ll uu
  have logI := congrArg (fun y : ℝ => D*y) (log_increment ap bp)
  have ⟨ml,mu⟩ := cubic_floor (D:=D) (g:=v.low) (by omega : 0<A) hc (by omega : s≤A)
  have near' : 4*(D:ℝ)*v.high≤C*(a-1) := by
    dsimp [C,a];rw [←Nat.cast_one (R:=ℝ),←Nat.cast_sub (by omega : 1≤A)];exact_mod_cast near
  have al' : 0<b-1 := by dsimp [b];linarith
  have j1 := jitter dn al' (by linarith : b-1≤b) (by linarith : b≤(b-1)+2) cp
    cu (near'.trans (mul_le_mul_of_nonneg_left (by dsimp [b];linarith) cp.le))
  have j2 := jitter dn bp (by linarith : b≤b+2) (by linarith : b+2≤b+2) cp
    cu (near'.trans (mul_le_mul_of_nonneg_left (by dsimp [b];linarith) cp.le))
  have cast1 : ((A+s-1:ℕ):ℝ)=b-1 := by dsimp [b,a];push_cast [Nat.cast_sub (by omega : 1≤A+s)];rfl
  have cast2 : ((A+s+2:ℕ):ℝ)=b+2 := by dsimp [b,a];push_cast;rfl
  rw [cast1] at xl;rw [cast2] at xu
  have xp : 0<x := (show 0<5*(b-1)^2 by positivity).trans_le xl
  have X1 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (Real.log_le_log (by positivity) xl) lp.le) dn
  have X2 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Real.log_le_log xp xu) lp.le) dn
  change (D:ℝ)*decimalLog (5*(b-1)^2) ≤ D*decimalLog x at X1
  change (D:ℝ)*decimalLog x ≤ D*decimalLog (5*(b+2)^2) at X2
  change ((E+cubicPart D v.low A v.den s-3:ℕ):ℝ) ≤ _ ∧ _ ≤ ((E+cubicPart D v.low A v.den s+7:ℕ):ℝ)
  rw [Nat.cast_sub (by omega)]
  push_cast
  change (E:ℝ)≤D*decimalLog (5*a^2) at al
  change (D:ℝ)*decimalLog (5*a^2)≤E+2 at au
  change (cubicPart D v.low A v.den s:ℝ) ≤ 2*D*(v.low/C)*logPoly u at ml
  change 2*(D:ℝ)*(v.low/C)*logPoly u ≤ (cubicPart D v.low A v.den s:ℝ)+1 at mu
  constructor <;> nlinarith only [ll,uu,ml,mu,logI,al,au,j1,j2,X1,X2]

end FibLeading

namespace FibLeading

theorem cubic_test_sound {R : Rotation} {v : Slope} {A T E D s n j : ℕ}
    (sv : v.valid) (hd : 0<D) (ha : 2≤A) (ee : 3≤E) (st : s≤T) (small : 2*T≤A)
    (fourth : 4*D*v.high*T^4≤v.den*A^4) (near : 4*D*v.high≤v.den*(A-1))
    (spread : 2*D*(v.high-v.low)≤v.den)
    (al : (E:ℝ) ≤ D*decimalLog (5*(A:ℝ)^2)) (au : (D:ℝ)*decimalLog (5*(A:ℝ)^2) ≤ E+2)
    (hR : Near R) (inv : (R.p*R.inv)%R.q=1) (qb : R.B≤R.q)
    (lower : 500≤n) (upper : n<R.B) (lo : (A+s)*10^j≤Nat.fib n)
    (hi : Nat.fib n < (A+s+1)*10^j) (ok : cubicTest R E D v.low A v.den s=true) : False := by
  obtain ⟨a,b⟩ := binet_window (by omega : 0<A+s) lo hi
  obtain ⟨el,eu⟩ := cubic_interval sv ha ee st small fourth near spread al au a b
  rw [log_binet] at el eu
  obtain ⟨rl,ru⟩ := hR n upper.le
  obtain ⟨eq,left,right⟩ := index_band hd rl ru el eu
  let z := n*R.p-j*R.q
  let m := E+cubicPart D v.low A v.den s
  let l := (R.q*(m-3)-D)/(2*D)
  let h := (R.q*(m+7)+D)/(2*D)
  simp only [cubicTest,withNat_eq,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨range,z0⟩,z1⟩,z2⟩ := ok
  change l≤z at left
  change z≤h at right
  change h≤l+2 at range
  have chk : outsideBand R h z=true := by
    rcases (show z=l ∨ z=l+1 ∨ z=l+2 by omega) with e|e|e
    · simpa only [e] using z0
    · simpa only [e] using z1
    · simpa only [e] using z2
  have rz := residue R n j z (upper.trans_le qb) inv eq
  simp only [outsideBand,decide_eq_true_eq,rz] at chk
  omega

theorem anchor_enclosure (S w A : ℕ) : Bounds S (wordBox S w A) (5*(A:ℝ)^2) := by
  apply word_bounds
  · exact_mod_cast (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left (Nat.sub_le A 1) 2))
  · exact_mod_cast (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left (Nat.le_add_right A 2) 2))

theorem cubic_anchor_sound {c : Round} {v : Slope} {x s n j : ℕ} {tail : List ℕ}
    (sv : v.valid) (hR : Near c.rot) (inv : (c.rot.p*c.rot.inv)%c.rot.q=1)
    (qb : c.rot.B≤c.rot.q) (lower : 500≤n) (upper : n<c.rot.B)
    (len : tail.length=c.back) (ord : tail.Pairwise fun a b => b≤a)
    (digs : ∀ d ∈ tail, c.low≤d ∧ d≤c.low+s) (decimal : ∀ d ∈ tail,d<10)
    (lo : PrefixWords.roll x tail*10^j ≤ Nat.fib n)
    (hi : Nat.fib n < (PrefixWords.roll x tail+1)*10^j)
    (ok : cubicAnchor c v x s = true) : False := by
  let S := 2^(c.bits+22)
  let A := x*10^c.back
  let b := iterate S c.bits (wordBox S (c.front+c.back) A)
  unfold cubicAnchor withAnchor at ok
  change (match b.exp with | 0 => false | e+1 => _) = true at ok
  cases ee : b.exp with
  | zero => simp [ee] at ok
  | succ e =>
    simp only [ee,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨ha,expo,hl,hu,small,fourth,near,spread⟩,yt⟩ := ok
    change 2≤A at ha
    have ss : 0<S := by dsimp [S];positivity
    have ap : 0 < (A:ℝ) := Nat.cast_pos.mpr (by omega)
    obtain ⟨al,au⟩ := log_bounds ss (mul_pos (by norm_num : (0:ℝ)<5) (pow_pos ap 2))
      (anchor_enclosure S (c.front+c.back) A) ⟨hl,hu⟩
    change (b.exp:ℝ) ≤ _ at al
    change _ ≤ (b.exp:ℝ)+2 at au
    rw [ee] at al au
    have tr := runs_sound 0 tail ord digs (by simpa only [len] using yt)
    have bound : PrefixWords.roll 0 tail ≤ 10^c.back := by
      have B := Nat.ofDigits_lt_base_pow_length (l:=tail.reverse) (by decide : 1<10)
        (fun d hd => decimal d (List.mem_reverse.mp hd))
      simpa [PrefixWords.roll_formula,List.length_reverse,len] using B.le
    have form : PrefixWords.roll x tail=A+PrefixWords.roll 0 tail := by
      simp only [PrefixWords.roll_formula,len,A,Nat.mul_zero,Nat.zero_add,Nat.mul_comm x]
    rw [form] at lo hi
    exact cubic_test_sound sv (by positivity) ha expo bound small fourth near spread al au
      hR inv qb lower upper lo hi tr

theorem cubic_round_sound {c : Round} {v : Slope} (sv : v.valid) (hR : Near c.rot)
    (inv : (c.rot.p*c.rot.inv)%c.rot.q=1) (qb : c.rot.B≤c.rot.q) (cap : 9 ≤ c.low+c.span)
    (all : ∀ i < PrefixWords.size c.front c.span, cubicHead c v i = true)
    {n : ℕ} (lower : 500≤n) (upper : n<c.rot.B) (ord : OMA.S_oeis_a273003.IsDescendingDigits (Nat.fib n)) :
    (Nat.digits 10 (Nat.fib n)).countP (fun d => decide (c.low≤d)) < c.front+c.back := by
  by_contra! cnt
  obtain ⟨ds,len,order,digs,j,lo,hi⟩ := PrefixWords.representation ord cnt
  let front := ds.take c.front
  let tail := ds.drop c.front
  have split : front++tail=ds := List.take_append_drop ..
  have fl : front.length=c.front := by simp [front,List.length_take,len]
  have tl : tail.length=c.back := by simp [tail,len]
  obtain ⟨i,ih,head,edge⟩ := PrefixWords.unrank_complete c.low c.front c.span 0 front tail fl
    (by rwa [split]) (by rw [split];intro d h;exact ⟨(digs d h).1,(digs d h).2.trans cap⟩)
  let x := (PrefixWords.unrank c.low c.front c.span i 0).1
  have re : PrefixWords.roll x tail = PrefixWords.roll 0 ds := by
    dsimp only [x];rw [head,←split];simp only [PrefixWords.roll,List.foldl_append]
  exact cubic_anchor_sound sv hR inv qb lower upper tl (order.drop)
    (fun d h => ⟨(digs d ((List.drop_sublist ..).subset h)).1,edge d h⟩)
    (fun d h => Nat.lt_succ_of_le ((digs d ((List.drop_sublist ..).subset h)).2))
    (by rwa [re]) (by rwa [re]) (all i ih)

end FibLeading

namespace FibLeading

def runChoice (f : ℕ → Bool) (low len acc j : ℕ) : ℕ → Bool
  | 0 => f (appendDigitRun acc low len)
  | cap+1 => runs f low cap (len-j) (appendDigitRun acc (low+(cap+1)) j)

theorem runs_of_choices {f : ℕ → Bool} {low cap len acc : ℕ}
    (ok : ∀ j < len+1, runChoice f low len acc j cap=true) : runs f low cap len acc=true := by
  cases cap with
  | zero => exact ok 0 (by omega)
  | succ _ =>
    apply List.all_eq_true.mpr
    intro j hj
    exact ok j (List.mem_range.mp hj)

def selectedHead (c : Round) (v : Slope) (i j : ℕ) : Bool :=
  let head := PrefixWords.unrank c.low c.front c.span i 0
  withAnchor c v head.1 (fun f => runChoice f c.low c.back 0 j head.2)

theorem head_of_selections (c : Round) (v : Slope) (i : ℕ)
    (ok : ∀ j < c.back+1, selectedHead c v i j=true) : cubicHead c v i=true := by
  let head := PrefixWords.unrank c.low c.front c.span i 0
  let A := head.1*10^c.back
  let S := 2^(c.bits+22)
  let b := iterate S c.bits (wordBox S (c.front+c.back) A)
  unfold selectedHead withAnchor at ok
  unfold cubicHead cubicAnchor withAnchor
  change (match b.exp with | 0 => false | _+1 => _) = true
  change ∀ j < c.back+1, (match b.exp with | 0 => false | _+1 => _) = true at ok
  cases ee : b.exp with
  | zero => simpa only [ee] using ok 0 (by omega)
  | succ e =>
    simp only [ee,Bool.and_eq_true] at ok ⊢
    exact ⟨(ok 0 (by omega)).1,runs_of_choices (fun j hj => (ok j hj).2)⟩

end FibLeading

namespace FibLeading
structure Checked (f : ℕ → Bool) where
  stop : ℕ
  valid : ∀ i < stop, f i = true

def start {f : ℕ → Bool} : Checked f := ⟨0, by simp⟩

def extend {f : ℕ → Bool} (prev : Checked f) (last : ℕ)
    (test : (List.range' prev.stop (last-prev.stop)).all f = true) : Checked f :=
  ⟨last, by
    intro i hi
    by_cases old : i < prev.stop
    · exact prev.valid i old
    · apply List.all_eq_true.mp test
      exact List.mem_range'.mpr ⟨i-prev.stop,by omega,by simp;omega⟩⟩

end FibLeading

namespace FibLeading
def slope : Slope := ⟨10^185,43429448190325182765112891891660508229439700580366656611445378316586464920887077472922494933843174831870610674476630373364167928715896390656922106466281226585212708656867032959337086965,43429448190325182765112891891660508229439700580366656611445378316586464920887077472922494933843174831870610674476630373364167928715896390656922106466281226585212708656867032959337086967⟩
def r2 : Round := ⟨⟨10^170,18346849301767224864046585602479829628925566482043382988695630645126136080286915480284562831253665409824599228374062994821117787355136554323462867580127492839608124364279556009,87789159587723953012909276673508832934816876767716966479958914286813761194576875363907125804978850483674149864138696733491835772850729785811336152417229109106067945081513929350,15775092575305277358600163503436061762025833154644525051564488992936628301124564291769427066107302934926883603950351111203420656219374697353073379136326536462948650722377916689⟩, 8, 1, 45, 137, 590⟩
def r3 : Round := ⟨⟨10^105,44224851725149037254989023645214041019297751027694249024116196710777541130799375769934918731781443293939398330,211614675739913942118922607794025525924393588403453479036024601211519939014416139610795443761340386412038005889,163928977137625306642024091656469588582985012944294229156210053804741176643137480197124012854231212009471050084⟩, 7, 2, 29, 88, 372⟩
def r4 : Round := ⟨⟨10^71,7544489811841588126432057914461573143825929418569570888333869433141266262287,36100172253331884975070981942928991688614987044472266510607942886891917203624,15523140936583626941700899835003279862912068290476257372958619214647677642967⟩, 6, 3, 21, 62, 260⟩
def r5 : Round := ⟨⟨10^37,148812689210028550307340730039886412429353876,712064546171379114542027447263196820569497059,416900961224529687155254889921346437847776612⟩, 5, 4, 13, 36, 154⟩
end FibLeading

namespace FibLeading

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private theorem slope_valid : slope.valid := slope_checked slope (S:=2^1258) (k:=1236) (by decide +kernel)

namespace HighTwo

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private theorem rotation : Near r2.rot := near_of_check (S:=2^1178) (k:=1156) (r:=9179518350043812688899767127939823331289195711003980913000738014118418361139159719970766874371104462116553154960965006332049804706484778061063412468653954640504232066204399890305087891517229958187108527831536980048087104434854756474716020372878169036635531321938552150042063846703533601584590523265431550509902426005037788244498696045268109222031196014770) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part1 : Checked (cubicHead r2 slope) := extend start 23 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part2 : Checked (cubicHead r2 slope) := extend part1 46 (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem bound {n : ℕ} (hn : 500≤n) (hb : n<10^170) (hd : OMA.S_oeis_a273003.IsDescendingDigits (Nat.fib n)) :
    (Nat.digits 10 (Nat.fib n)).countP (fun d => 10-2≤d) < 182 := by
  apply cubic_round_sound (c:=r2) (v:=slope) slope_valid rotation (by decide +kernel) (by decide +kernel) (by decide) _ hn hb hd
  intro i hi
  exact part2.valid i (lt_of_lt_of_le hi (by decide +kernel))

end HighTwo

namespace HighThree

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private theorem rotation : Near r3.rot := near_of_check (S:=2^744) (k:=722) (r:=206919669549624803680486890152799983163231637947506059430993878126457656896292846527067435645621918688717403375387140240876638168988552196598563991991885455131604189380480350962087405431929647912723041347959204766400816716283) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part1 : Checked (cubicHead r3 slope) := extend start 35 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part2 : Checked (cubicHead r3 slope) := extend part1 70 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part3 : Checked (cubicHead r3 slope) := extend part2 105 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part4 : Checked (cubicHead r3 slope) := extend part3 140 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part5 : Checked (cubicHead r3 slope) := extend part4 175 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part6 : Checked (cubicHead r3 slope) := extend part5 210 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part7 : Checked (cubicHead r3 slope) := extend part6 244 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part8 : Checked (cubicHead r3 slope) := extend part7 278 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part9 : Checked (cubicHead r3 slope) := extend part8 312 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part10 : Checked (cubicHead r3 slope) := extend part9 346 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part11 : Checked (cubicHead r3 slope) := extend part10 380 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part12 : Checked (cubicHead r3 slope) := extend part11 412 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part13 : Checked (cubicHead r3 slope) := extend part12 444 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part14 : Checked (cubicHead r3 slope) := extend part13 465 (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem bound {n : ℕ} (hn : 500≤n) (hb : n<10^105) (hd : OMA.S_oeis_a273003.IsDescendingDigits (Nat.fib n)) :
    (Nat.digits 10 (Nat.fib n)).countP (fun d => 10-3≤d) < 117 := by
  apply cubic_round_sound (c:=r3) (v:=slope) slope_valid rotation (by decide +kernel) (by decide +kernel) (by decide) _ hn hb hd
  intro i hi
  exact part14.valid i (lt_of_lt_of_le hi (by decide +kernel))

end HighThree

namespace HighFour

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private theorem rotation : Near r4.rot := near_of_check (S:=2^519) (k:=497) (r:=3837538554958385289905802176213896890418422729777455824438407301860811299639989305337157671581808541619637964746461213143242677848814563848903815147078694640) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part1 : Checked (cubicHead r4 slope) := extend start 48 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part2 : Checked (cubicHead r4 slope) := extend part1 96 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part3 : Checked (cubicHead r4 slope) := extend part2 143 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part4 : Checked (cubicHead r4 slope) := extend part3 189 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part5 : Checked (cubicHead r4 slope) := extend part4 234 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part6 : Checked (cubicHead r4 slope) := extend part5 253 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part7 : Checked (cubicHead r4 slope) := extend part6 301 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part8 : Checked (cubicHead r4 slope) := extend part7 348 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part9 : Checked (cubicHead r4 slope) := extend part8 395 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part10 : Checked (cubicHead r4 slope) := extend part9 441 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part11 : Checked (cubicHead r4 slope) := extend part10 483 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part12 : Checked (cubicHead r4 slope) := extend part11 496 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part13 : Checked (cubicHead r4 slope) := extend part12 543 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part14 : Checked (cubicHead r4 slope) := extend part13 590 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part15 : Checked (cubicHead r4 slope) := extend part14 637 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part16 : Checked (cubicHead r4 slope) := extend part15 681 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part17 : Checked (cubicHead r4 slope) := extend part16 694 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part18 : Checked (cubicHead r4 slope) := extend part17 742 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part19 : Checked (cubicHead r4 slope) := extend part18 789 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part20 : Checked (cubicHead r4 slope) := extend part19 835 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part21 : Checked (cubicHead r4 slope) := extend part20 878 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part22 : Checked (cubicHead r4 slope) := extend part21 888 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part23 : Checked (cubicHead r4 slope) := extend part22 935 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part24 : Checked (cubicHead r4 slope) := extend part23 982 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part25 : Checked (cubicHead r4 slope) := extend part24 1027 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part26 : Checked (cubicHead r4 slope) := extend part25 1055 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part27 : Checked (cubicHead r4 slope) := extend part26 1103 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part28 : Checked (cubicHead r4 slope) := extend part27 1150 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part29 : Checked (cubicHead r4 slope) := extend part28 1194 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part30 : Checked (cubicHead r4 slope) := extend part29 1208 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part31 : Checked (cubicHead r4 slope) := extend part30 1255 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part32 : Checked (cubicHead r4 slope) := extend part31 1301 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part33 : Checked (cubicHead r4 slope) := extend part32 1343 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part34 : Checked (cubicHead r4 slope) := extend part33 1356 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part35 : Checked (cubicHead r4 slope) := extend part34 1402 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part36 : Checked (cubicHead r4 slope) := extend part35 1447 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part37 : Checked (cubicHead r4 slope) := extend part36 1464 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part38 : Checked (cubicHead r4 slope) := extend part37 1511 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part39 : Checked (cubicHead r4 slope) := extend part38 1555 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part40 : Checked (cubicHead r4 slope) := extend part39 1569 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part41 : Checked (cubicHead r4 slope) := extend part40 1615 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part42 : Checked (cubicHead r4 slope) := extend part41 1658 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part43 : Checked (cubicHead r4 slope) := extend part42 1670 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part44 : Checked (cubicHead r4 slope) := extend part43 1715 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part45 : Checked (cubicHead r4 slope) := extend part44 1738 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part46 : Checked (cubicHead r4 slope) := extend part45 1783 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part47 : Checked (cubicHead r4 slope) := extend part46 1804 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part48 : Checked (cubicHead r4 slope) := extend part47 1849 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part49 : Checked (cubicHead r4 slope) := extend part48 1859 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part50 : Checked (cubicHead r4 slope) := extend part49 1902 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part51 : Checked (cubicHead r4 slope) := extend part50 1912 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part52 : Checked (cubicHead r4 slope) := extend part51 1940 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part53 : Checked (cubicHead r4 slope) := extend part52 1968 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part54 : Checked (cubicHead r4 slope) := extend part53 1989 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part55 : Checked (cubicHead r4 slope) := extend part54 2004 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part56 : Checked (cubicHead r4 slope) := extend part55 2014 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part57 : Checked (cubicHead r4 slope) := extend part56 2023 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice0 : Checked (selectedHead r4 slope part57.stop) := extend start 1 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice1 : Checked (selectedHead r4 slope part57.stop) := extend choice0 2 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice2 : Checked (selectedHead r4 slope part57.stop) := extend choice1 3 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice3 : Checked (selectedHead r4 slope part57.stop) := extend choice2 4 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice4 : Checked (selectedHead r4 slope part57.stop) := extend choice3 5 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice5 : Checked (selectedHead r4 slope part57.stop) := extend choice4 6 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice6 : Checked (selectedHead r4 slope part57.stop) := extend choice5 7 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice7 : Checked (selectedHead r4 slope part57.stop) := extend choice6 8 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice8 : Checked (selectedHead r4 slope part57.stop) := extend choice7 9 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice9 : Checked (selectedHead r4 slope part57.stop) := extend choice8 10 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice10 : Checked (selectedHead r4 slope part57.stop) := extend choice9 11 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice11 : Checked (selectedHead r4 slope part57.stop) := extend choice10 12 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice12 : Checked (selectedHead r4 slope part57.stop) := extend choice11 13 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice13 : Checked (selectedHead r4 slope part57.stop) := extend choice12 14 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice14 : Checked (selectedHead r4 slope part57.stop) := extend choice13 15 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice15 : Checked (selectedHead r4 slope part57.stop) := extend choice14 16 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice16 : Checked (selectedHead r4 slope part57.stop) := extend choice15 17 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice17 : Checked (selectedHead r4 slope part57.stop) := extend choice16 18 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice18 : Checked (selectedHead r4 slope part57.stop) := extend choice17 19 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice19 : Checked (selectedHead r4 slope part57.stop) := extend choice18 20 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice20 : Checked (selectedHead r4 slope part57.stop) := extend choice19 21 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice21 : Checked (selectedHead r4 slope part57.stop) := extend choice20 22 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice22 : Checked (selectedHead r4 slope part57.stop) := extend choice21 23 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice23 : Checked (selectedHead r4 slope part57.stop) := extend choice22 24 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice24 : Checked (selectedHead r4 slope part57.stop) := extend choice23 25 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice25 : Checked (selectedHead r4 slope part57.stop) := extend choice24 26 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice26 : Checked (selectedHead r4 slope part57.stop) := extend choice25 27 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice27 : Checked (selectedHead r4 slope part57.stop) := extend choice26 28 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice28 : Checked (selectedHead r4 slope part57.stop) := extend choice27 29 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice29 : Checked (selectedHead r4 slope part57.stop) := extend choice28 30 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice30 : Checked (selectedHead r4 slope part57.stop) := extend choice29 31 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice31 : Checked (selectedHead r4 slope part57.stop) := extend choice30 32 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice32 : Checked (selectedHead r4 slope part57.stop) := extend choice31 33 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice33 : Checked (selectedHead r4 slope part57.stop) := extend choice32 34 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice34 : Checked (selectedHead r4 slope part57.stop) := extend choice33 35 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice35 : Checked (selectedHead r4 slope part57.stop) := extend choice34 36 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice36 : Checked (selectedHead r4 slope part57.stop) := extend choice35 37 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice37 : Checked (selectedHead r4 slope part57.stop) := extend choice36 38 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice38 : Checked (selectedHead r4 slope part57.stop) := extend choice37 39 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice39 : Checked (selectedHead r4 slope part57.stop) := extend choice38 40 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice40 : Checked (selectedHead r4 slope part57.stop) := extend choice39 41 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice41 : Checked (selectedHead r4 slope part57.stop) := extend choice40 42 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice42 : Checked (selectedHead r4 slope part57.stop) := extend choice41 43 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice43 : Checked (selectedHead r4 slope part57.stop) := extend choice42 44 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice44 : Checked (selectedHead r4 slope part57.stop) := extend choice43 45 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice45 : Checked (selectedHead r4 slope part57.stop) := extend choice44 46 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice46 : Checked (selectedHead r4 slope part57.stop) := extend choice45 47 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice47 : Checked (selectedHead r4 slope part57.stop) := extend choice46 48 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice48 : Checked (selectedHead r4 slope part57.stop) := extend choice47 49 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice49 : Checked (selectedHead r4 slope part57.stop) := extend choice48 50 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice50 : Checked (selectedHead r4 slope part57.stop) := extend choice49 51 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice51 : Checked (selectedHead r4 slope part57.stop) := extend choice50 52 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice52 : Checked (selectedHead r4 slope part57.stop) := extend choice51 53 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice53 : Checked (selectedHead r4 slope part57.stop) := extend choice52 54 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice54 : Checked (selectedHead r4 slope part57.stop) := extend choice53 55 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice55 : Checked (selectedHead r4 slope part57.stop) := extend choice54 56 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice56 : Checked (selectedHead r4 slope part57.stop) := extend choice55 57 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice57 : Checked (selectedHead r4 slope part57.stop) := extend choice56 58 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice58 : Checked (selectedHead r4 slope part57.stop) := extend choice57 59 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice59 : Checked (selectedHead r4 slope part57.stop) := extend choice58 60 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice60 : Checked (selectedHead r4 slope part57.stop) := extend choice59 61 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice61 : Checked (selectedHead r4 slope part57.stop) := extend choice60 62 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice62 : Checked (selectedHead r4 slope part57.stop) := extend choice61 63 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private theorem finalHead : cubicHead r4 slope 2023=true :=
  head_of_selections _ _ _ (fun j hj => choice62.valid j hj)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem bound {n : ℕ} (hn : 500≤n) (hb : n<10^71) (hd : OMA.S_oeis_a273003.IsDescendingDigits (Nat.fib n)) :
    (Nat.digits 10 (Nat.fib n)).countP (fun d => 10-4≤d) < 83 := by
  apply cubic_round_sound (c:=r4) (v:=slope) slope_valid rotation (by decide +kernel) (by decide +kernel) (by decide) _ hn hb hd
  intro i hi
  have total : PrefixWords.size r4.front r4.span=2024 := by decide +kernel
  rw [total] at hi
  by_cases before : i<2023
  · exact part57.valid i before
  · obtain rfl : i=2023 := by omega
    exact finalHead

end HighFour

namespace HighFive

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private theorem rotation : Near r5.rot := near_of_check (S:=2^300) (k:=278) (r:=4554950915696563770443708308562645684457382849738670619907099279235785948628501381013449338) (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part1 : Checked (cubicHead r5 slope) := extend start 77 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part2 : Checked (cubicHead r5 slope) := extend part1 130 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part3 : Checked (cubicHead r5 slope) := extend part2 196 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part4 : Checked (cubicHead r5 slope) := extend part3 270 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part5 : Checked (cubicHead r5 slope) := extend part4 324 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part6 : Checked (cubicHead r5 slope) := extend part5 376 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part7 : Checked (cubicHead r5 slope) := extend part6 428 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part8 : Checked (cubicHead r5 slope) := extend part7 476 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part9 : Checked (cubicHead r5 slope) := extend part8 525 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part10 : Checked (cubicHead r5 slope) := extend part9 555 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part11 : Checked (cubicHead r5 slope) := extend part10 560 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part12 : Checked (cubicHead r5 slope) := extend part11 636 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part13 : Checked (cubicHead r5 slope) := extend part12 690 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part14 : Checked (cubicHead r5 slope) := extend part13 742 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part15 : Checked (cubicHead r5 slope) := extend part14 795 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part16 : Checked (cubicHead r5 slope) := extend part15 850 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part17 : Checked (cubicHead r5 slope) := extend part16 903 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part18 : Checked (cubicHead r5 slope) := extend part17 954 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part19 : Checked (cubicHead r5 slope) := extend part18 985 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part20 : Checked (cubicHead r5 slope) := extend part19 1011 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part21 : Checked (cubicHead r5 slope) := extend part20 1015 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part22 : Checked (cubicHead r5 slope) := extend part21 1089 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part23 : Checked (cubicHead r5 slope) := extend part22 1143 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part24 : Checked (cubicHead r5 slope) := extend part23 1195 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part25 : Checked (cubicHead r5 slope) := extend part24 1247 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part26 : Checked (cubicHead r5 slope) := extend part25 1295 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part27 : Checked (cubicHead r5 slope) := extend part26 1344 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part28 : Checked (cubicHead r5 slope) := extend part27 1374 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part29 : Checked (cubicHead r5 slope) := extend part28 1379 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part30 : Checked (cubicHead r5 slope) := extend part29 1445 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part31 : Checked (cubicHead r5 slope) := extend part30 1500 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part32 : Checked (cubicHead r5 slope) := extend part31 1553 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part33 : Checked (cubicHead r5 slope) := extend part32 1604 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part34 : Checked (cubicHead r5 slope) := extend part33 1635 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part35 : Checked (cubicHead r5 slope) := extend part34 1661 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part36 : Checked (cubicHead r5 slope) := extend part35 1665 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part37 : Checked (cubicHead r5 slope) := extend part36 1720 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part38 : Checked (cubicHead r5 slope) := extend part37 1773 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part39 : Checked (cubicHead r5 slope) := extend part38 1824 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part40 : Checked (cubicHead r5 slope) := extend part39 1855 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part41 : Checked (cubicHead r5 slope) := extend part40 1881 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part42 : Checked (cubicHead r5 slope) := extend part41 1885 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part43 : Checked (cubicHead r5 slope) := extend part42 1938 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part44 : Checked (cubicHead r5 slope) := extend part43 1989 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part45 : Checked (cubicHead r5 slope) := extend part44 2020 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part46 : Checked (cubicHead r5 slope) := extend part45 2046 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part47 : Checked (cubicHead r5 slope) := extend part46 2050 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part48 : Checked (cubicHead r5 slope) := extend part47 2102 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part49 : Checked (cubicHead r5 slope) := extend part48 2135 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part50 : Checked (cubicHead r5 slope) := extend part49 2165 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part51 : Checked (cubicHead r5 slope) := extend part50 2170 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part52 : Checked (cubicHead r5 slope) := extend part51 2219 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part53 : Checked (cubicHead r5 slope) := extend part52 2249 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part54 : Checked (cubicHead r5 slope) := extend part53 2254 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part55 : Checked (cubicHead r5 slope) := extend part54 2290 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part56 : Checked (cubicHead r5 slope) := extend part55 2309 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part57 : Checked (cubicHead r5 slope) := extend part56 2310 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part58 : Checked (cubicHead r5 slope) := extend part57 2340 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part59 : Checked (cubicHead r5 slope) := extend part58 2345 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part60 : Checked (cubicHead r5 slope) := extend part59 2364 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part61 : Checked (cubicHead r5 slope) := extend part60 2365 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part62 : Checked (cubicHead r5 slope) := extend part61 2375 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def part63 : Checked (cubicHead r5 slope) := extend part62 2379 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice0 : Checked (selectedHead r5 slope part63.stop) := extend start 1 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice1 : Checked (selectedHead r5 slope part63.stop) := extend choice0 2 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice2 : Checked (selectedHead r5 slope part63.stop) := extend choice1 3 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice3 : Checked (selectedHead r5 slope part63.stop) := extend choice2 4 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice4 : Checked (selectedHead r5 slope part63.stop) := extend choice3 5 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice5 : Checked (selectedHead r5 slope part63.stop) := extend choice4 6 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice6 : Checked (selectedHead r5 slope part63.stop) := extend choice5 7 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice7 : Checked (selectedHead r5 slope part63.stop) := extend choice6 8 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice8 : Checked (selectedHead r5 slope part63.stop) := extend choice7 9 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice9 : Checked (selectedHead r5 slope part63.stop) := extend choice8 10 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice10 : Checked (selectedHead r5 slope part63.stop) := extend choice9 11 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice11 : Checked (selectedHead r5 slope part63.stop) := extend choice10 12 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice12 : Checked (selectedHead r5 slope part63.stop) := extend choice11 13 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice13 : Checked (selectedHead r5 slope part63.stop) := extend choice12 14 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice14 : Checked (selectedHead r5 slope part63.stop) := extend choice13 15 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice15 : Checked (selectedHead r5 slope part63.stop) := extend choice14 16 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice16 : Checked (selectedHead r5 slope part63.stop) := extend choice15 17 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice17 : Checked (selectedHead r5 slope part63.stop) := extend choice16 18 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice18 : Checked (selectedHead r5 slope part63.stop) := extend choice17 19 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice19 : Checked (selectedHead r5 slope part63.stop) := extend choice18 20 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice20 : Checked (selectedHead r5 slope part63.stop) := extend choice19 21 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice21 : Checked (selectedHead r5 slope part63.stop) := extend choice20 22 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice22 : Checked (selectedHead r5 slope part63.stop) := extend choice21 23 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice23 : Checked (selectedHead r5 slope part63.stop) := extend choice22 24 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice24 : Checked (selectedHead r5 slope part63.stop) := extend choice23 25 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice25 : Checked (selectedHead r5 slope part63.stop) := extend choice24 26 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice26 : Checked (selectedHead r5 slope part63.stop) := extend choice25 27 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice27 : Checked (selectedHead r5 slope part63.stop) := extend choice26 28 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice28 : Checked (selectedHead r5 slope part63.stop) := extend choice27 29 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice29 : Checked (selectedHead r5 slope part63.stop) := extend choice28 30 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice30 : Checked (selectedHead r5 slope part63.stop) := extend choice29 31 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice31 : Checked (selectedHead r5 slope part63.stop) := extend choice30 32 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice32 : Checked (selectedHead r5 slope part63.stop) := extend choice31 33 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice33 : Checked (selectedHead r5 slope part63.stop) := extend choice32 34 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice34 : Checked (selectedHead r5 slope part63.stop) := extend choice33 35 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice35 : Checked (selectedHead r5 slope part63.stop) := extend choice34 36 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private def choice36 : Checked (selectedHead r5 slope part63.stop) := extend choice35 37 (by decide +kernel)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private theorem finalHead : cubicHead r5 slope 2379=true :=
  head_of_selections _ _ _ (fun j hj => choice36.valid j hj)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
theorem bound {n : ℕ} (hn : 500≤n) (hb : n<10^37) (hd : OMA.S_oeis_a273003.IsDescendingDigits (Nat.fib n)) :
    (Nat.digits 10 (Nat.fib n)).countP (fun d => 10-5≤d) < 49 := by
  apply cubic_round_sound (c:=r5) (v:=slope) slope_valid rotation (by decide +kernel) (by decide +kernel) (by decide) _ hn hb hd
  intro i hi
  have total : PrefixWords.size r5.front r5.span=2380 := by decide +kernel
  rw [total] at hi
  by_cases before : i<2379
  · exact part63.valid i before
  · obtain rfl : i=2379 := by omega
    exact finalHead

end HighFive

end FibLeading

/-- The finite prefix-sieve obligation of the host reduction. -/
theorem OMA.solution : OMA.R_oeis_a273003_R1_H2_R1.H2 := by
  intro e k w mem n hn hb hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with h | h | h | h <;> cases h
  · exact FibLeading.HighTwo.bound hn hb hd
  · exact FibLeading.HighThree.bound hn hb hd
  · exact FibLeading.HighFour.bound hn hb hd
  · exact FibLeading.HighFive.bound hn hb hd
