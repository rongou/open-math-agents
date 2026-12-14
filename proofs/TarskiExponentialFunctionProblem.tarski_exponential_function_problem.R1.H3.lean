import OMAReductions.R_TarskiExponentialFunctionProblem_tarski_exponential_function_problem_R1
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Convex.Extrema

-- Credit: @longvvy
-- Reuses the merged rational-box checker from proofs/TarskiExponentialFunctionProblem.isDecidable_completeTheory_realExp_of_realSchanuelConjecture.R2.H3.lean
-- and the analytic box lemmas by @yuka30240 from reductions/TarskiExponentialFunctionProblem.isDecidable_completeTheory_realExp_of_realSchanuelConjecture.R2.lean.

/-!
A certificate specifies the center, sample, radius and a mesh size. Two copies of the
closed unit cube parametrize points in the box and directions for the derivative.
The checker evaluates a strict lower bound on every pair of mesh cells. If a valid
box failed at every mesh size, compactness would give a limiting point and direction
where the required strict inequality fails.
-/

namespace HThreeCode

open Encodable

/-- The pair in the numerator represents a difference. Adding one to the last
component makes the denominator positive for every code. -/
abbrev Raw := (ℕ × ℕ) × ℕ
def den (v : Raw) := v.2 + 1
def ratVal (v : Raw) : ℚ := ((v.1.1 : ℚ) - v.1.2) / den v

def readRaw (n : ℕ) : Raw := (decode (α := Raw) n).getD default
lemma prReadRaw : Primrec readRaw := by
  exact Primrec.option_getD.comp Primrec.decode (Primrec.const _)

def readRat (n : ℕ) : ℚ := ratVal (readRaw n)

lemma read_encode (v : Raw) : readRat (encode v) = ratVal v := by
  simp only [readRat, readRaw, encodek, Option.getD_some]

lemma surjRead : Function.Surjective readRat := by
  intro q
  refine ⟨encode (((q.num.toNat, (-q.num).toNat), q.den - 1) : Raw), ?_⟩
  rw [read_encode, ratVal, den]
  simp only [Nat.sub_add_cancel (show 1 ≤ q.den from q.den_pos)]
  conv_rhs => rw [← Rat.num_div_den q]
  congr 1
  exact_mod_cast (show (q.num.toNat : ℤ) - (-q.num).toNat = q.num by omega)

/-- Selecting the least code makes equal fractions share a representation.
Normalization of an input code only needs to search up to that code. -/
def reprRat (q : ℚ) : ℕ := Nat.find (surjRead q)
lemma read_repr (q : ℚ) : readRat (reprRat q) = q := Nat.find_spec (surjRead q)

def lhs (u v : Raw) := u.1.1 * den v + v.1.2 * den u
lemma valLe (u v : Raw) : ratVal u ≤ ratVal v ↔ lhs u v ≤ lhs v u := by
  rw [ratVal, ratVal, div_le_div_iff₀ (by exact_mod_cast Nat.succ_pos u.2) (by exact_mod_cast Nat.succ_pos v.2)]
  dsimp [lhs]
  constructor <;> intro h
  · exact_mod_cast (show (u.1.1 : ℚ) * den v + v.1.2 * den u ≤ v.1.1 * den u + u.1.2 * den v by linarith)
  · have hh : (u.1.1 : ℚ) * den v + v.1.2 * den u ≤ v.1.1 * den u + u.1.2 * den v := by exact_mod_cast h
    linarith

lemma prDen : Primrec den := Primrec.succ.comp Primrec.snd
lemma prLhs : Primrec₂ lhs := by
  exact Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) (prDen.comp Primrec.snd))
    (Primrec.nat_mul.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)) (prDen.comp Primrec.fst))

lemma prRawLe : PrimrecRel (fun u v => ratVal u ≤ ratVal v) :=
  (Primrec.nat_le.comp₂ prLhs prLhs.swap).of_eq fun u v => (valLe u v).symm

lemma prEquivalent : PrimrecRel (fun u v => readRat u = readRat v) := by
  have h := prRawLe.comp (prReadRaw.comp Primrec.fst) (prReadRaw.comp Primrec.snd)
  have hh := prRawLe.comp (prReadRaw.comp Primrec.snd) (prReadRaw.comp Primrec.fst)
  exact (h.and hh).of_eq fun x => le_antisymm_iff.symm

lemma prNorm : Primrec fun n => reprRat (readRat n) := by
  apply Primrec.of_graph (f := fun n => reprRat (readRat n))
    ⟨id, Primrec.id, fun n => Nat.find_min' (surjRead (readRat n)) rfl⟩
  have hall : PrimrecPred fun p : ℕ × ℕ => ∀ x < p.2, readRat x ≠ readRat p.1 :=
    (PrimrecRel.forall_lt prEquivalent.not).comp Primrec.snd Primrec.fst
  apply (PrimrecPred.and prEquivalent.swap hall).of_eq
  intro p
  exact (Nat.find_eq_iff _).symm

instance ratPrim : Primcodable ℚ :=
  Primcodable.ofLeftInverse reprRat readRat read_repr prNorm

lemma prRepr : Primrec reprRat := Primrec.encode
lemma prRead : Primrec readRat := Primrec.encode_iff.mp prNorm
lemma prVal : Primrec ratVal := (prRead.comp Primrec.encode).of_eq read_encode
lemma prRepRaw : Primrec fun q : ℚ => readRaw (reprRat q) := prReadRaw.comp prRepr
lemma val_rep (q : ℚ) : ratVal (readRaw (reprRat q)) = q := read_repr q

def posNum (q : ℚ) := (readRaw (reprRat q)).1.1
def negNum (q : ℚ) := (readRaw (reprRat q)).1.2
def denom (q : ℚ) := den (readRaw (reprRat q))

lemma prPosNum : Primrec posNum := Primrec.fst.comp (Primrec.fst.comp prRepRaw)
lemma prNegNum : Primrec negNum := Primrec.snd.comp (Primrec.fst.comp prRepRaw)
lemma prDenom : Primrec denom := prDen.comp prRepRaw
lemma denom_pos (q : ℚ) : 0 < denom q := Nat.succ_pos _
lemma fracVal (q : ℚ) : ((posNum q : ℚ) - negNum q) / denom q = q := val_rep q
lemma prFrac {A : Type} [Primcodable A] {a b d : A → ℕ}
    (ha : Primrec a) (hb : Primrec b) (hd : Primrec d) :
    Primrec fun i => ((a i : ℚ) - b i) / d i := by
  let g := fun i => ratVal ((a i, b i), d i - 1)
  have hg : Primrec g := prVal.comp ((ha.pair hb).pair (Primrec.pred.comp hd))
  refine (Primrec.ite (Primrec.eq.comp hd (Primrec.const 0)) (Primrec.const (0 : ℚ)) hg).of_eq ?_
  intro i
  by_cases h : d i = 0
  · simp [h]
  · simp only [if_neg h, g, ratVal, den, Nat.sub_add_cancel (show 1 ≤ d i from Nat.pos_of_ne_zero h)]

lemma prNatQ : Primrec ((↑) : ℕ → ℚ) := by
  simpa using prFrac Primrec.id (Primrec.const 0) (Primrec.const 1)

lemma prIntQ : Primrec ((↑) : ℤ → ℚ) := by
  let f := fun z : ℤ => encode z / 2
  have hf : Primrec f := Primrec.nat_div.comp Primrec.encode (Primrec.const 2)
  have hnat := prNatQ.comp hf
  have hsign : PrimrecPred fun z : ℤ => encode z % 2 = 0 :=
    Primrec.eq.comp (Primrec.nat_mod.comp Primrec.encode (Primrec.const 2)) (Primrec.const 0)
  have hneg := prFrac (Primrec.const 0) (Primrec.succ.comp hf) (Primrec.const 1)
  apply (Primrec.ite hsign hnat hneg).of_eq
  intro z
  cases z with
  | ofNat n =>
    change (if (2*n) % 2 = 0 then (((2*n)/2 : ℕ) : ℚ) else _) = _
    simp
  | negSucc n =>
    change (if (2*n+1) % 2 = 0 then _ else ((0 : ℚ) - ((2*n+1)/2 + 1 : ℕ))/1) = _
    simp [Int.negSucc_eq]
    omega

lemma prQLe : PrimrecRel ((· ≤ ·) : ℚ → ℚ → Prop) :=
  (prRawLe.comp₂ (prRepRaw.comp₂ Primrec₂.left) (prRepRaw.comp₂ Primrec₂.right)).of_eq
    fun u v => by simp only [val_rep]

lemma prQNeg : Primrec (fun q : ℚ => -q) := by
  apply (prFrac prNegNum prPosNum prDenom).of_eq
  intro q
  simpa only [← neg_div, neg_sub] using congrArg Neg.neg (fracVal q)


lemma prQAdd : Primrec₂ ((· + ·) : ℚ → ℚ → ℚ) := by
  refine (prFrac
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (prPosNum.comp Primrec.fst) (prDenom.comp Primrec.snd)) (Primrec.nat_mul.comp (prPosNum.comp Primrec.snd) (prDenom.comp Primrec.fst)))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (prNegNum.comp Primrec.fst) (prDenom.comp Primrec.snd)) (Primrec.nat_mul.comp (prNegNum.comp Primrec.snd) (prDenom.comp Primrec.fst)))
    (Primrec.nat_mul.comp (prDenom.comp Primrec.fst) (prDenom.comp Primrec.snd))).of_eq ?_
  rintro ⟨u, v⟩
  dsimp only [Function.comp_apply]
  calc
    _ = (((posNum u : ℚ) - negNum u) / denom u) + (((posNum v : ℚ) - negNum v) / denom v) := by
      have hu : (denom u : ℚ) ≠ 0 := by exact_mod_cast (denom_pos u).ne'
      have hv : (denom v : ℚ) ≠ 0 := by exact_mod_cast (denom_pos v).ne'
      push_cast
      field_simp
      ring
    _ = _ := by rw [fracVal, fracVal]

lemma prQMul : Primrec₂ ((· * ·) : ℚ → ℚ → ℚ) := by
  refine (prFrac
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (prPosNum.comp Primrec.fst) (prPosNum.comp Primrec.snd)) (Primrec.nat_mul.comp (prNegNum.comp Primrec.fst) (prNegNum.comp Primrec.snd)))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (prPosNum.comp Primrec.fst) (prNegNum.comp Primrec.snd)) (Primrec.nat_mul.comp (prNegNum.comp Primrec.fst) (prPosNum.comp Primrec.snd)))
    (Primrec.nat_mul.comp (prDenom.comp Primrec.fst) (prDenom.comp Primrec.snd))).of_eq ?_
  rintro ⟨u, v⟩
  dsimp only [Function.comp_apply]
  calc
    _ = (((posNum u : ℚ) - negNum u) / denom u) * (((posNum v : ℚ) - negNum v) / denom v) := by
      have hu : (denom u : ℚ) ≠ 0 := by exact_mod_cast (denom_pos u).ne'
      have hv : (denom v : ℚ) ≠ 0 := by exact_mod_cast (denom_pos v).ne'
      push_cast
      field_simp
      ring
    _ = _ := by rw [fracVal, fracVal]

lemma prQInv : Primrec (fun q : ℚ => q⁻¹) := by
  have htest := Primrec.nat_le.comp prPosNum prNegNum
  apply (Primrec.ite htest
    (prFrac (Primrec.const 0) prDenom (Primrec.nat_sub.comp prNegNum prPosNum))
    (prFrac prDenom (Primrec.const 0) (Primrec.nat_sub.comp prPosNum prNegNum))).of_eq
  intro q
  conv_rhs => rw [← fracVal q, inv_div]
  split_ifs with h
  · rw [Nat.cast_sub h]
    simp only [Nat.cast_zero, zero_sub, neg_div, ← div_neg, neg_sub]
  · simp [Nat.cast_sub (le_of_not_ge h)]

lemma prQDiv : Primrec₂ ((· / ·) : ℚ → ℚ → ℚ) :=
  (prQMul.comp₂ Primrec₂.left (prQInv.comp₂ Primrec₂.right)).of_eq fun _ _ => (div_eq_mul_inv ..).symm
lemma prQSub : Primrec₂ ((· - ·) : ℚ → ℚ → ℚ) :=
  (prQAdd.comp₂ Primrec₂.left (prQNeg.comp₂ Primrec₂.right)).of_eq fun _ _ => (sub_eq_add_neg ..).symm
lemma prQMax : Primrec₂ (max : ℚ → ℚ → ℚ) :=
  (Primrec.ite prQLe Primrec.snd Primrec.fst).of_eq fun _ => (max_def ..).symm
lemma prQPow : Primrec₂ (fun (x : ℚ) (n : ℕ) => x ^ n) := by
  refine (Primrec.nat_rec (Primrec.const (1 : ℚ)) (prQMul.comp₂ (Primrec.snd.comp₂ Primrec₂.right) Primrec₂.left)).of_eq ?_
  intro q n
  induction n with
  | zero => simp
  | succ n ih => simpa [pow_succ] using congrArg (· * q) ih

end HThreeCode

namespace HThreeIntervals

open Filter Set
open scoped Topology

/-- The inequality between one plus a real number and its exponential gives a
rational lower bound with the Euler limit as precision increases. -/
def lowerExp (x : ℚ) (n : ℕ) : ℚ :=
  max 0 (1 + x / n) ^ n

lemma lowerExp_le (x : ℚ) {n : ℕ} (hn : 0 < n) :
    (lowerExp x n : ℝ) ≤ Real.exp x := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have h : max 0 (1 + (x : ℝ) / n) ≤ Real.exp (x / n) := by
    apply max_le (Real.exp_pos _).le
    simpa [add_comm] using Real.add_one_le_exp ((x : ℝ) / n)
  have hh := pow_le_pow_left₀ (le_max_left _ _) h n
  rw [← Real.exp_nat_mul] at hh
  simpa [lowerExp, mul_div_cancel₀ _ hn'] using hh

lemma lowerExp_limit (x : ℕ → ℚ) {a : ℝ}
    (hx : Tendsto (fun i => (x i : ℝ)) atTop (𝓝 a)) :
    Tendsto (fun i => (lowerExp (x i) i : ℝ)) atTop (𝓝 (Real.exp a)) := by
  have hdiv : Tendsto (fun i => (x i : ℝ) / i) atTop (𝓝 0) :=
    hx.div_atTop tendsto_natCast_atTop_atTop
  have hpos : ∀ᶠ i : ℕ in atTop, 0 < 1 + (x i : ℝ) / i := by
    have hh := (tendsto_const_nhds (x := (1 : ℝ))).add hdiv
    exact hh.eventually_const_lt (by norm_num)
  have hmul : Tendsto (fun i : ℕ => (i : ℝ) * ((x i : ℝ) / i)) atTop (𝓝 a) := by
    apply hx.congr'
    filter_upwards [eventually_gt_atTop 0] with i hi
    field_simp
  apply (Real.tendsto_one_add_pow_exp_of_tendsto hmul).congr'
  filter_upwards [hpos] with i hi
  simp [lowerExp, max_eq_right hi.le]

end HThreeIntervals

namespace HThreeIntervals
open HThreeCode Filter Set
open scoped Topology

/-- Invert a positive lower bound at the negated argument. For coarse
approximations, the positive numerator bounds the argument from above. -/
def upperExp (q : ℚ) (n : ℕ) : ℚ :=
  if 0 < lowerExp (-q) n then (lowerExp (-q) n)⁻¹ else 3 ^ posNum q

lemma exp_le_upperExp (q : ℚ) {n : ℕ} (hn : 0 < n) : Real.exp q ≤ (upperExp q n : ℝ) := by
  unfold upperExp
  split_ifs with h
  · have h' : 0 < (lowerExp (-q) n : ℝ) := by exact_mod_cast h
    rw [Rat.cast_inv, ← inv_inv (Real.exp q), ← Real.exp_neg]
    apply inv_anti₀ h'
    simpa using lowerExp_le (-q) hn
  · have hq : q ≤ (posNum q : ℚ) := by
      conv_lhs => rw [← fracVal q]
      rw [div_le_iff₀ (by exact_mod_cast denom_pos q)]
      have h1 : (1 : ℚ) ≤ denom q := by exact_mod_cast denom_pos q
      nlinarith [show (0 : ℚ) ≤ negNum q by positivity,
        mul_nonneg (show (0 : ℚ) ≤ posNum q by positivity) (sub_nonneg.mpr h1)]
    calc
      Real.exp q ≤ Real.exp (posNum q) := Real.exp_le_exp.mpr (by exact_mod_cast hq)
      _ = Real.exp 1 ^ posNum q := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ _ := by push_cast; exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _

lemma lower_mono {x y : ℚ} (h : x ≤ y) (n : ℕ) : lowerExp x n ≤ lowerExp y n := by
  unfold lowerExp
  exact pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl (by gcongr)) _

lemma lowerSeq {x : ℕ → ℚ} {a : ℝ} (hx : Tendsto (fun i => (x i : ℝ)) atTop (𝓝 a))
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    Tendsto (fun i => (lowerExp (x i) (m i) : ℝ)) atTop (𝓝 (Real.exp a)) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨w, hw, hwa⟩ := exists_between ((show max b 0 < Real.exp a from max_lt hb (Real.exp_pos a)))
    have hwpos := (le_max_right b 0).trans_lt hw
    obtain ⟨q, hq, hqa⟩ := exists_rat_btwn ((Real.log_lt_iff_lt_exp hwpos).mpr hwa)
    have he : b < Real.exp q := (le_max_left b 0).trans_lt (hw.trans ((Real.log_lt_iff_lt_exp hwpos).mp hq))
    have hh := (lowerExp_limit (fun _ => q) tendsto_const_nhds).comp hm
    filter_upwards [hh.eventually_const_lt he, hx.eventually_const_lt hqa] with i hi hz
    change b < (lowerExp q (m i) : ℝ) at hi
    exact hi.trans_le (by exact_mod_cast lower_mono (by exact_mod_cast hz.le : q ≤ x i) (m i))
  · intro b hb
    filter_upwards [(Real.continuous_exp.continuousAt.tendsto.comp hx).eventually_lt_const hb,
      hm.eventually_gt_atTop 0] with i hi hn
    exact (lowerExp_le (x i) hn).trans_lt hi

lemma upperSeq {x : ℕ → ℚ} {a : ℝ} (hx : Tendsto (fun i => (x i : ℝ)) atTop (𝓝 a))
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    Tendsto (fun i => (upperExp (x i) (m i) : ℝ)) atTop (𝓝 (Real.exp a)) := by
  have hneg : Tendsto (fun i => ((-x i : ℚ) : ℝ)) atTop (𝓝 (-a)) := by simpa using hx.neg
  have hh := lowerSeq hneg hm
  have ha := hh.inv₀ (Real.exp_ne_zero _)
  rw [Real.exp_neg, inv_inv] at ha
  apply ha.congr'
  filter_upwards [hh.eventually_const_lt (Real.exp_pos _)] with i hi
  simp [upperExp, show (0 : ℚ) < lowerExp (-x i) (m i) by exact_mod_cast hi]

/-- A scalar interval is stored as its center and error radius. -/
abbrev Box := ℚ × ℚ

def linearBox (l u : ℚ) : Box := ((l + u) / 2, (u - l) / 2)
def fits (i : Box) (x : ℝ) := |x - (i.1 : ℝ)| ≤ i.2
def converges (i : ℕ → Box) (x : ℝ) :=
  Tendsto (fun j => ((i j).1 : ℝ)) atTop (𝓝 x) ∧ Tendsto (fun j => ((i j).2 : ℝ)) atTop (𝓝 0)

lemma fits_linear {l u : ℚ} {x : ℝ} (hl : (l : ℝ) ≤ x) (hu : x ≤ (u : ℝ)) :
    fits (linearBox l u) x := by
  simp only [fits, linearBox, Rat.cast_div, Rat.cast_add, Rat.cast_sub, Rat.cast_ofNat, abs_le]
  constructor <;> linarith

def point (q : ℚ) : Box := (q, 0)
def plus (a b : Box) : Box := (a.1 + b.1, a.2 + b.2)
def minus (a : Box) : Box := (-a.1, a.2)
def times (a b : Box) : Box := (a.1 * b.1, |a.1| * b.2 + |b.1| * a.2 + a.2 * b.2)
def joinBox (a b : Box) : Box := (max a.1 b.1, max a.2 b.2)
def expBox (n : ℕ) (a : Box) : Box := linearBox (lowerExp (a.1 - a.2) n) (upperExp (a.1 + a.2) n)

lemma fit_point (q : ℚ) : fits (point q) q := by simp [fits, point]
lemma fit_plus {a b x y} (ha : fits a x) (hb : fits b y) : fits (plus a b) (x+y) := by
  unfold fits at *
  simpa [plus, add_sub_add_comm] using (abs_add_le (x - (a.1 : ℝ)) (y - b.1)).trans (add_le_add ha hb)
lemma fit_minus {a x} (ha : fits a x) : fits (minus a) (-x) := by
  simpa only [fits, minus, Rat.cast_neg, neg_sub_neg, abs_sub_comm (a.1 : ℝ) x] using ha
lemma fit_times {a b x y} (ha : fits a x) (hb : fits b y) : fits (times a b) (x*y) := by
  unfold fits at *
  simp only [times, Rat.cast_add, Rat.cast_mul, Rat.cast_abs]
  have he : x*y - (a.1 : ℝ)*b.1 =
      (a.1 : ℝ)*(y-b.1) + (b.1 : ℝ)*(x-a.1) + (x-a.1)*(y-b.1) := by ring
  rw [he]
  apply (abs_add_le ..).trans
  apply add_le_add ((abs_add_le ..).trans _) _
  · simp only [abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hb (abs_nonneg _))
      (mul_le_mul_of_nonneg_left ha (abs_nonneg _))
  · rw [abs_mul]
    exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
lemma fit_join {a b x y} (ha : fits a x) (hb : fits b y) : fits (joinBox a b) (max x y) := by
  simp only [fits, joinBox, Rat.cast_max, abs_le] at *
  rcases ha with ⟨ha, ha'⟩
  rcases hb with ⟨hb, hb'⟩
  have h₁ := le_max_left (a.2 : ℝ) b.2
  have h₂ := le_max_right (a.2 : ℝ) b.2
  constructor <;> rcases max_cases x y with ⟨hxy, hxy'⟩ | ⟨hxy, hxy'⟩ <;>
    rcases max_cases (a.1 : ℝ) (b.1 : ℝ) with ⟨hcd, hcd'⟩ | ⟨hcd, hcd'⟩ <;>
    rw [hxy, hcd] <;> linarith

lemma fit_exp {a x} (ha : fits a x) {n : ℕ} (hn : 0 < n) : fits (expBox n a) (Real.exp x) := by
  obtain ⟨hl, hu⟩ := abs_le.mp ha
  exact fits_linear ((lowerExp_le _ hn).trans (Real.exp_le_exp.mpr (by push_cast; linarith)))
    ((Real.exp_le_exp.mpr (by push_cast; linarith)).trans (exp_le_upperExp _ hn))

lemma conv_point (q : ℚ) : converges (fun _ => point q) q := ⟨tendsto_const_nhds, by simp [point]⟩
lemma conv_plus {a b x y} (ha : converges a x) (hb : converges b y) :
    converges (fun i => plus (a i) (b i)) (x+y) := by
  simpa [converges, plus] using And.intro (ha.1.add hb.1) (ha.2.add hb.2)
lemma conv_minus {a x} (ha : converges a x) : converges (fun i => minus (a i)) (-x) := by
  simpa [converges, minus] using And.intro ha.1.neg ha.2
lemma conv_times {a b x y} (ha : converges a x) (hb : converges b y) :
    converges (fun i => times (a i) (b i)) (x*y) := by
  simpa [converges, times] using And.intro (ha.1.mul hb.1)
    (((ha.1.abs.mul hb.2).add (hb.1.abs.mul ha.2)).add (ha.2.mul hb.2))
lemma conv_join {a b x y} (ha : converges a x) (hb : converges b y) :
    converges (fun i => joinBox (a i) (b i)) (max x y) := by
  simpa [converges, joinBox] using And.intro (ha.1.max hb.1) (ha.2.max hb.2)
lemma conv_exp {a x} (ha : converges a x) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    converges (fun i => expBox (m i) (a i)) (Real.exp x) := by
  have hL := lowerSeq (x := fun i => (a i).1 - (a i).2) (a := x) (by simpa using ha.1.sub ha.2) hm
  have hU := upperSeq (x := fun i => (a i).1 + (a i).2) (a := x) (by simpa using ha.1.add ha.2) hm
  simpa [converges, expBox, linearBox, ← two_mul] using
    And.intro ((hL.add hU).div_const 2) ((hU.sub hL).div_const 2)

end HThreeIntervals

namespace HThreeEval

open HThreeCode HThreeIntervals Filter
open scoped Topology

structure Ops (A : Type) where
  lit : ℚ → A
  add : A → A → A
  neg : A → A
  mul : A → A → A
  sup : A → A → A
  ex : A → A

abbrev realOps (ex : ℝ → ℝ := Real.exp) (sup : ℝ → ℝ → ℝ := max) : Ops ℝ :=
  ⟨(↑), (· + ·), Neg.neg, (· * ·), sup, ex⟩

def boxOps (n : ℕ) : Ops Box := ⟨point, plus, minus, times, joinBox, expBox n⟩
def seqOps {A : Type} (f : ℕ → Ops A) : Ops (ℕ → A) :=
  ⟨fun q i => (f i).lit q, fun x y i => (f i).add (x i) (y i), fun x i => (f i).neg (x i),
   fun x y i => (f i).mul (x i) (y i), fun x y i => (f i).sup (x i) (y i), fun x i => (f i).ex (x i)⟩

structure Bridge {A B : Type} (o : Ops A) (u : Ops B) (R : A → B → Prop) : Prop where
  lit : ∀ q, R (o.lit q) (u.lit q)
  add : ∀ {a b x y}, R a x → R b y → R (o.add a b) (u.add x y)
  neg : ∀ {a x}, R a x → R (o.neg a) (u.neg x)
  mul : ∀ {a b x y}, R a x → R b y → R (o.mul a b) (u.mul x y)
  sup : ∀ {a b x y}, R a x → R b y → R (o.sup a b) (u.sup x y)
  ex : ∀ {a x}, R a x → R (o.ex a) (u.ex x)

lemma fitBridge {n : ℕ} (hn : 0 < n) : Bridge (boxOps n) realOps fits :=
  ⟨fit_point, fun h k => fit_plus h k, fun h => fit_minus h, fun h k => fit_times h k,
   fun h k => fit_join h k, fun h => fit_exp h hn⟩

lemma convBridge {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    Bridge (seqOps fun i => boxOps (m i)) realOps converges :=
  ⟨conv_point, fun h k => conv_plus h k, fun h => conv_minus h, fun h k => conv_times h k,
   fun h k => conv_join h k, fun h => conv_exp h hm⟩

abbrev P := List (ℤ × List (Bool × ℕ))
variable {A B T : Type}

def dLit (o : Ops A) (q : ℚ) : A × A := (o.lit q, o.lit 0)
def dAdd (o : Ops A) (a b : A × A) : A × A := (o.add a.1 b.1, o.add a.2 b.2)
def dMul (o : Ops A) (a b : A × A) : A × A :=
  (o.mul a.1 b.1, o.add (o.mul a.1 b.2) (o.mul a.2 b.1))
def factor (o : Ops A) (x v : ℕ → A) (bi : Bool × ℕ) : A × A :=
  if bi.1 then (o.ex (x bi.2), o.mul (o.ex (x bi.2)) (v bi.2)) else (x bi.2, v bi.2)
def factors (o : Ops A) (x v : ℕ → A) (l : List (Bool × ℕ)) : A × A :=
  l.foldr (fun b u => dMul o (factor o x v b) u) (dLit o 1)
/-- The two outputs are the value and the directional derivative, accumulated by
the sum and product rules. -/
def poly (o : Ops A) (x v : ℕ → A) (p : P) : A × A :=
  p.foldr (fun t u => dAdd o (dMul o (dLit o t.1) (factors o x v t.2)) u) (dLit o 0)

def mag (o : Ops A) (a : A) := o.sup a (o.neg a)
def subV (o : Ops A) (a b : A) := o.add a (o.neg b)
def infV (o : Ops A) (a b : A) := o.neg (o.sup (o.neg a) (o.neg b))
def normV (o : Ops A) (l : List T) (f : T → A) :=
  l.foldr (fun t y => o.sup (mag o (f t)) y) (o.lit 0)

/-- Strict positivity encodes the sample, residual, regularity and boundary tests.
The maximum expresses a disjunction. On the unit sphere its first term vanishes,
so the derivative or boundary term must be strictly positive there. -/
def score (o : Ops A) (p : P) (s : List P) (k : ℕ) (a b : List ℚ) (r : ℚ)
    (w v : ℕ → A) : A :=
  let rad := o.lit r
  let ctr := fun i => o.lit (a.getD i 0)
  let sample := fun i => o.lit (b.getD i 0)
  let z := fun i => o.add (ctr i) (o.mul rad (w i))
  let idx := List.range s.length
  let diff := normV o idx fun i => subV o (sample i) (ctr i)
  let value := subV o (o.lit (1/((k : ℚ)+1))) (mag o (poly o z v p).1)
  let inv := o.sup (subV o (o.lit 1) (normV o idx v)) (normV o s fun t => (poly o z v t).2)
  let gap := o.sup (subV o (o.lit 1) (normV o idx w))
    (subV o (normV o s fun t => (poly o z v t).1) (normV o s fun t => (poly o sample v t).1))
  infV o (subV o rad diff) (infV o value (infV o inv gap))

variable {o : Ops A} {u : Ops B} {R : A → B → Prop}
abbrev Both (R : A → B → Prop) (a : A × A) (b : B × B) := R a.1 b.1 ∧ R a.2 b.2
lemma Bridge.dLit (h : Bridge o u R) (q : ℚ) : Both R (dLit o q) (dLit u q) := ⟨h.lit q, h.lit 0⟩
lemma Bridge.dAdd (h : Bridge o u R) {a b x y} (ha : Both R a x) (hb : Both R b y) :
    Both R (dAdd o a b) (dAdd u x y) := ⟨h.add ha.1 hb.1, h.add ha.2 hb.2⟩
lemma Bridge.dMul (h : Bridge o u R) {a b x y} (ha : Both R a x) (hb : Both R b y) :
    Both R (dMul o a b) (dMul u x y) :=
  ⟨h.mul ha.1 hb.1, h.add (h.mul ha.1 hb.2) (h.mul ha.2 hb.1)⟩
lemma Bridge.poly (h : Bridge o u R) {x v x' v'} (hx : ∀ i, R (x i) (x' i))
    (hv : ∀ i, R (v i) (v' i)) (p : P) : Both R (poly o x v p) (poly u x' v' p) := by
  have hf (bi : Bool × ℕ) : Both R (factor o x v bi) (factor u x' v' bi) := by
    rcases bi with ⟨b, i⟩
    cases b
    · exact ⟨hx i, hv i⟩
    · exact ⟨h.ex (hx i), h.mul (h.ex (hx i)) (hv i)⟩
  have hprod (l : List (Bool × ℕ)) : Both R (factors o x v l) (factors u x' v' l) := by
    induction l with
    | nil => exact h.dLit _
    | cons a l ih => exact h.dMul (hf a) ih
  induction p with
  | nil => exact h.dLit _
  | cons t p ih => exact h.dAdd (h.dMul (h.dLit _) (hprod _)) ih

lemma Bridge.mag (h : Bridge o u R) {a b} (ha : R a b) : R (mag o a) (mag u b) := h.sup ha (h.neg ha)
lemma Bridge.sub (h : Bridge o u R) {a b x y} (ha : R a x) (hb : R b y) :
    R (subV o a b) (subV u x y) := h.add ha (h.neg hb)
lemma Bridge.inf (h : Bridge o u R) {a b x y} (ha : R a x) (hb : R b y) :
    R (infV o a b) (infV u x y) := h.neg (h.sup (h.neg ha) (h.neg hb))
lemma Bridge.norm (h : Bridge o u R) (l : List T) {f g} (hf : ∀ t, R (f t) (g t)) :
    R (normV o l f) (normV u l g) := by
  induction l with
  | nil => exact h.lit _
  | cons t l ih => exact h.sup (h.mag (hf t)) ih

lemma Bridge.score (h : Bridge o u R) {w v w' v'} (hw : ∀ i, R (w i) (w' i))
    (hv : ∀ i, R (v i) (v' i)) (p s k a b r) :
    R (score o p s k a b r w v) (score u p s k a b r w' v') := by
  unfold HThreeEval.score
  have hz i := h.add (h.lit (a.getD i 0)) (h.mul (h.lit r) (hw i))
  exact h.inf (h.sub (h.lit _) (h.norm _ fun _ => h.sub (h.lit _) (h.lit _)))
    (h.inf (h.sub (h.lit _) (h.mag (h.poly hz hv p).1))
      (h.inf (h.sup (h.sub (h.lit _) (h.norm _ hv)) (h.norm _ fun t => (h.poly hz hv t).2))
        (h.sup (h.sub (h.lit _) (h.norm _ hw))
          (h.sub (h.norm _ fun t => (h.poly hz hv t).1)
            (h.norm _ fun t => (h.poly (fun i => h.lit (b.getD i 0)) hv t).1)))))

lemma evalSeq {A} (f : ℕ → Ops A) (j : ℕ) :
    Bridge (seqOps f) (f j) (fun x y => x j = y) := by
  constructor <;> intros <;> subst_vars <;> rfl

end HThreeEval

namespace HThreeEval
open HThreeCode HThreeIntervals Filter Metric Set
open scoped Topology

def axisBox (m j : ℕ) : Box := ((j : ℚ)/m-1, 1/(m : ℚ))
def axis (m : ℕ) := ((List.range (2*m+1)).map (axisBox m))
def tuples {A : Type} (l : List A) : ℕ → List (List A)
  | 0 => [[]]
  | n+1 => (tuples l n).flatMap fun v => l.map fun a => a :: v

lemma mem_tuples {A : Type} {l : List A} {n : ℕ} {v : List A} :
    v ∈ tuples l n ↔ v.length = n ∧ ∀ x ∈ v, x ∈ l := by
  induction n generalizing v with
  | zero => cases v <;> simp [tuples]
  | succ n ih =>
    cases v with
    | nil => simp [tuples]
    | cons a v => simp [tuples, ih, and_assoc, and_left_comm, and_comm]

def extVec {n : ℕ} (x : Fin n → ℝ) (j : ℕ) : ℝ := if h : j < n then x ⟨j,h⟩ else 0
def side (l : List Box) (j : ℕ) := l.getD j (point 0)
def accepted (p : P) (s : List P) (k : ℕ) (a b : List ℚ) (r : ℚ) (m : ℕ) :=
  ∀ u ∈ tuples (axis m) s.length, ∀ v ∈ tuples (axis m) s.length,
    let y := score (boxOps m) p s k a b r (side u) (side v)
    y.2 < y.1

lemma axis_covers {m : ℕ} (hm : 0 < m) {x : ℝ} (hx : |x| ≤ 1) :
    ∃ i ∈ axis m, fits i x := by
  obtain ⟨hl, hu⟩ := abs_le.mp hx
  let j := ⌊(x+1)*m⌋₊
  have hmp : 0 < (m : ℝ) := by exact_mod_cast hm
  have hx' : 0 ≤ (x+1)*m := mul_nonneg (by linarith) hmp.le
  have hlow : (j : ℝ) ≤ (x+1)*m := Nat.floor_le hx'
  have hhigh : (x+1)*m < (j : ℝ)+1 := Nat.lt_floor_add_one _
  have hj : j < 2*m+1 := by
    have h2 : (j : ℝ) ≤ 2*(m : ℝ) := le_trans hlow (mul_le_mul_of_nonneg_right (by linarith) hmp.le)
    exact Nat.lt_succ_of_le (by exact_mod_cast h2)
  refine ⟨axisBox m j, List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩, ?_⟩
  simp only [fits, axisBox, Rat.cast_sub, Rat.cast_one, Rat.cast_div, Rat.cast_natCast, abs_le]
  constructor <;> field_simp <;> linarith

lemma grid_covers {n m : ℕ} (hm : 0 < m) (x : Fin n → ℝ) (hx : ‖x‖ ≤ 1) :
    ∃ u ∈ tuples (axis m) n, ∀ j, fits (side u j) (extVec x j) := by
  have h i := axis_covers hm (show |x i| ≤ 1 from (norm_le_pi_norm x i).trans hx)
  choose g hg hg' using h
  refine ⟨List.ofFn g, mem_tuples.mpr ⟨List.length_ofFn, ?_⟩, ?_⟩
  · intro q hq
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
    exact hg i
  · intro j
    by_cases hj : j < n
    · simpa [side, List.getD_eq_getElem _ _ (by simpa using hj : j < (List.ofFn g).length), extVec, hj] using hg' ⟨j,hj⟩
    · simp [side, extVec, hj, fits, point]

lemma accepted_sound {p s k a b r m} (hm : 0 < m) (h : accepted p s k a b r m)
    (u v : Fin s.length → ℝ) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    0 < score realOps p s k a b r (extVec u) (extVec v) := by
  obtain ⟨U, hU, hUf⟩ := grid_covers hm u hu
  obtain ⟨V, hV, hVf⟩ := grid_covers hm v hv
  have hf := (fitBridge hm).score hUf hVf p s k a b r
  have hpos := h U hU V hV
  have hlo := (abs_le.mp hf).1
  exact lt_of_lt_of_le (by exact_mod_cast sub_pos.mpr hpos :
    0 < ((score (boxOps m) p s k a b r (side U) (side V)).1 : ℝ) -
      ((score (boxOps m) p s k a b r (side U) (side V)).2 : ℝ)) (by linarith)

lemma axis_bounds {m : ℕ} (hm : 0 < m) {q : Box} (hq : q ∈ axis m) :
    |(q.1 : ℝ)| ≤ 1 ∧ (q.2 : ℝ) = 1/(m : ℝ) := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
  have hj' := Nat.le_of_lt_succ (List.mem_range.mp hj)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hj'' : (j : ℝ) ≤ 2*m := by exact_mod_cast hj'
  simp only [axisBox, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast, Rat.cast_one, abs_le, and_true]
  constructor <;> field_simp <;> linarith [show (0 : ℝ) ≤ j by positivity]

def center {n : ℕ} (U : List Box) : Fin n → ℝ := fun j => (side U j).1
lemma side_mem {n m : ℕ} {U : List Box} (hU : U ∈ tuples (axis m) n) (j : Fin n) :
    side U j ∈ axis m := by
  obtain ⟨hl, ha⟩ := mem_tuples.mp hU
  have hj : j.val < U.length := hl.symm ▸ j.isLt
  rw [side, List.getD_eq_getElem _ _ hj]
  exact ha _ (List.getElem_mem _)

lemma norm_center {n m : ℕ} (hm : 0 < m) {U : List Box} (hU : U ∈ tuples (axis m) n) :
    ‖center (n := n) U‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => (axis_bounds hm (side_mem hU j)).1

lemma conv_side {n : ℕ} {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) (hpos : ∀ j, 0 < m j)
    {U : ℕ → List Box} (hU : ∀ j, U j ∈ tuples (axis (m j)) n) {x : Fin n → ℝ}
    (hx : Tendsto (fun j => center (n := n) (U j)) atTop (𝓝 x)) (i : ℕ) :
    converges (fun j => side (U j) i) (extVec x i) := by
  by_cases hi : i < n
  · let f : Fin n := ⟨i,hi⟩
    refine ⟨?_, ?_⟩
    · simpa [extVec, hi, f, center] using (tendsto_pi_nhds.mp hx f)
    · have he (j : ℕ) := (axis_bounds (hpos j) (side_mem (hU j) f)).2
      simpa only [Function.comp_apply, show (fun j => ((side (U j) i).2 : ℝ)) = fun j => 1 / (m j : ℝ) from funext he]
        using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_natCast_atTop_atTop.comp hm))
  · have he (j : ℕ) : side (U j) i = point 0 :=
      List.getD_eq_default _ _ (by rw [(mem_tuples.mp (hU j)).1]; omega)
    simpa [he, extVec, hi] using conv_point 0

/-- From a rejected cell at every precision, extract a convergent subsequence of
cell centers. Interval radii tend to zero along that subsequence, so the limiting
score contradicts strict positivity on the closed unit cubes. -/
lemma accepted_complete {p s k a b r}
    (h : ∀ u v : Fin s.length → ℝ, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
      0 < score realOps p s k a b r (extVec u) (extVec v)) :
    ∃ d : ℕ, accepted p s k a b r (d+1) := by
  classical
  by_contra! hn
  have bad (j : ℕ) := hn j
  simp only [accepted, not_forall, not_lt] at bad
  choose U hU V hV hUV using bad
  let pairC (j : ℕ) : (Fin s.length → ℝ) × (Fin s.length → ℝ) := (center (U j), center (V j))
  have hb (j : ℕ) : pairC j ∈ closedBall 0 1 := by
    rw [mem_closedBall_zero_iff]
    exact max_le (norm_center (Nat.succ_pos _) (hU j)) (norm_center (Nat.succ_pos _) (hV j))
  obtain ⟨⟨x,y⟩, hxy, f, hf, ht⟩ := (isCompact_closedBall _ _).tendsto_subseq hb
  rw [mem_closedBall_zero_iff] at hxy
  have hreal := h x y (le_trans (le_max_left _ _) hxy) (le_trans (le_max_right _ _) hxy)
  let m := fun j => f j + 1
  have hm : Tendsto m atTop atTop := (tendsto_add_atTop_nat 1).comp hf.tendsto_atTop
  have htx : Tendsto (fun j => center (n := s.length) (U (f j))) atTop (𝓝 x) := (continuous_fst.tendsto (x,y)).comp ht
  have hty : Tendsto (fun j => center (n := s.length) (V (f j))) atTop (𝓝 y) := (continuous_snd.tendsto (x,y)).comp ht
  have hX := conv_side hm (fun i => Nat.succ_pos _) (fun i => hU (f i)) htx
  have hY := conv_side hm (fun i => Nat.succ_pos _) (fun i => hV (f i)) hty
  have hh := (convBridge hm).score hX hY p s k a b r
  have He (j : ℕ) := (evalSeq (fun i => boxOps (m i)) j).score
    (w := fun i t => side (U (f t)) i) (v := fun i t => side (V (f t)) i)
    (fun _ => rfl) (fun _ => rfl) p s k a b r
  obtain ⟨h₁, h₂⟩ := hh
  have he := h₂.eventually_lt h₁ hreal
  obtain ⟨j,hj⟩ := he.exists
  simp only [He] at hj
  exact (not_lt_of_ge (hUV (f j))) (by exact_mod_cast hj)

end HThreeEval

namespace HThreeEval
open Metric Set

def facVal (ex : ℝ → ℝ) {n : ℕ} (x : Fin n → ℝ) (b : Bool × ℕ) :=
  if b.1 then ex (extVec x b.2) else extVec x b.2
def pValue (ex : ℝ → ℝ) (p : P) {n : ℕ} (x : Fin n → ℝ) :=
  (p.map fun t => (t.1 : ℝ) * (t.2.map (facVal ex x)).prod).sum
def sValue (ex : ℝ → ℝ) (s : List P) (x : Fin s.length → ℝ) (j : Fin s.length) :=
  pValue ex (s.get j) x

def tracks {n : ℕ} (x v : Fin n → ℝ) (f : (Fin n → ℝ) → ℝ) (y : ℝ × ℝ) :=
  y.1 = f x ∧ ∃ D : (Fin n → ℝ) →L[ℝ] ℝ, HasFDerivAt f D x ∧ y.2 = D v

variable {n : ℕ} {x v : Fin n → ℝ} {f g : (Fin n → ℝ) → ℝ} {a b : ℝ × ℝ}

lemma tracks_const (q : ℚ) : tracks x v (fun _ => (q : ℝ)) (dLit realOps q) :=
  ⟨rfl, 0, hasFDerivAt_const .., by simp [dLit]⟩

lemma tracks_add (h : tracks x v f a) (hh : tracks x v g b) :
    tracks x v (fun z => f z + g z) (dAdd realOps a b) := by
  obtain ⟨ha, A, hA, hAv⟩ := h
  obtain ⟨hb, B, hB, hBv⟩ := hh
  exact ⟨by simp [dAdd, ha, hb], _, hA.add hB, by simp [dAdd, hAv, hBv]⟩

lemma tracks_mul (h : tracks x v f a) (hh : tracks x v g b) :
    tracks x v (fun z => f z * g z) (dMul realOps a b) := by
  obtain ⟨ha, A, hA, hAv⟩ := h
  obtain ⟨hb, B, hB, hBv⟩ := hh
  exact ⟨by simp [dMul, ha, hb], _, hA.mul hB,
    by simp [dMul, ha, hb, hAv, hBv, mul_comm]⟩

lemma tracks_p (p : P) (x v : Fin n → ℝ) :
    tracks x v (fun z => pValue Real.exp p z) (poly realOps (extVec x) (extVec v) p) := by
  have hvar (i : ℕ) : tracks x v (fun u => extVec u i) (extVec x i, extVec v i) := by
    by_cases hi : i < n
    · exact ⟨rfl, _, by simpa [extVec, hi] using (hasFDerivAt_apply (𝕜 := ℝ) (⟨i,hi⟩ : Fin n) x),
        by simp [extVec, hi]⟩
    · simpa [extVec, hi, dLit, realOps] using (tracks_const (x := x) (v := v) 0)
  have hfac (t : Bool × ℕ) : tracks x v (fun z => facVal Real.exp z t)
      (factor realOps (extVec x) (extVec v) t) := by
    rcases t with ⟨b,i⟩
    cases b
    · exact hvar i
    · obtain ⟨_, D, hD, hv⟩ := hvar i
      change extVec v i = D v at hv
      exact ⟨rfl, _, hD.exp, by simp [factor, hv]⟩
  have hprod (l : List (Bool × ℕ)) : tracks x v (fun z => (l.map (facVal Real.exp z)).prod)
      (factors realOps (extVec x) (extVec v) l) := by
    induction l with
    | nil => simpa [factors] using (tracks_const (x := x) (v := v) 1)
    | cons t l ih => simpa [factors] using tracks_mul (hfac t) ih
  induction p with
  | nil => simpa [pValue, poly] using (tracks_const (x := x) (v := v) 0)
  | cons t p ih =>
    simpa [pValue, poly] using tracks_add (tracks_mul (tracks_const (x := x) (v := v) (t.1 : ℚ)) (hprod t.2)) ih

lemma sys_deriv (s : List P) (x v : Fin s.length → ℝ) (i : Fin s.length) :
    (poly realOps (extVec x) (extVec v) (s.get i)).2 = (fderiv ℝ (sValue Real.exp s) x v) i := by
  choose D hD hv using fun j : Fin s.length => (tracks_p (s.get j) x v).2
  have hsys : HasFDerivAt (sValue Real.exp s) (ContinuousLinearMap.pi D) x := hasFDerivAt_pi.mpr hD
  rw [hsys.fderiv]
  exact hv i

lemma normV_le {T : Type} (l : List T) (f : T → ℝ) (c : ℝ) :
    normV realOps l f ≤ c ↔ 0 ≤ c ∧ ∀ t ∈ l, |f t| ≤ c := by
  induction l with
  | nil => simp [normV, realOps]
  | cons t l ih =>
    change max (max (f t) (-(f t))) (normV realOps l f) ≤ c ↔ _
    rw [← abs_eq_max_neg, max_le_iff, ih]
    simp [and_left_comm]

lemma normV_eq {T : Type} (l : List T) (f : T → ℝ) :
    normV realOps l f = ‖fun i : Fin l.length => f (l.get i)‖ := by
  apply le_antisymm
  · apply (normV_le ..).mpr
    refine ⟨norm_nonneg _, fun t ht => ?_⟩
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp ht
    rw [← hi]
    exact norm_le_pi_norm (fun i : Fin l.length => f (l.get i)) i
  · obtain ⟨hz, ht⟩ := (normV_le l f _).mp le_rfl
    exact (pi_norm_le_iff_of_nonneg hz).mpr fun i => ht _ (l.get_mem i)

lemma norm_idx (n : ℕ) (f : ℕ → ℝ) : normV realOps (List.range n) f = ‖fun i : Fin n => f i‖ := by
  apply le_antisymm
  · exact (normV_le ..).mpr ⟨norm_nonneg _, fun j hj => norm_le_pi_norm (fun i : Fin n => f i) ⟨j,List.mem_range.mp hj⟩⟩
  · obtain ⟨hz, ht⟩ := (normV_le (List.range n) f _).mp le_rfl
    exact (pi_norm_le_iff_of_nonneg hz).mpr fun i => ht _ (List.mem_range.mpr i.isLt)

lemma ext_fin (x : Fin n → ℝ) (i : Fin n) : extVec x i = x i := by simp [extVec]
lemma get_q (x : Fin n → ℚ) (i : ℕ) :
    (((List.ofFn x).getD i 0 : ℚ) : ℝ) = extVec (fun j => (x j : ℝ)) i := by
  by_cases h : i < n <;> simp [extVec, h, List.getD_eq_getElem?_getD]

lemma ext_affine (a w : Fin n → ℝ) (r : ℝ) (i : ℕ) :
    extVec a i + r * extVec w i = extVec (a + r • w) i := by
  by_cases hi : i < n <;> simp [extVec, hi]

lemma score_spec (p : P) (s : List P) (k : ℕ) (a b : Fin s.length → ℚ) (r : ℚ)
    (w v : Fin s.length → ℝ) :
    let c := fun j => (a j : ℝ)
    let d := fun j => (b j : ℝ)
    let z := c + (r : ℝ) • w
    let F := sValue Real.exp s
    0 < score realOps p s k (List.ofFn a) (List.ofFn b) r (extVec w) (extVec v) ↔
      dist d c < r ∧ |pValue Real.exp p z| < 1/((k:ℝ)+1) ∧
      (‖v‖ < 1 ∨ 0 < ‖fderiv ℝ F z v‖) ∧ (‖w‖ < 1 ∨ ‖F d‖ < ‖F z‖) := by
  dsimp only
  let c := fun j => (a j : ℝ)
  let d := fun j => (b j : ℝ)
  let z := c + (r : ℝ) • w
  have vals (u : Fin s.length → ℝ) (q : P) := (tracks_p q u v).1
  have normVal (u : Fin s.length → ℝ) :
      normV realOps s (fun t => (poly realOps (extVec u) (extVec v) t).1) = ‖sValue Real.exp s u‖ := by
    rw [normV_eq]
    simp only [vals]
    rfl
  have normDeriv : normV realOps s (fun t => (poly realOps (extVec z) (extVec v) t).2) =
      ‖fderiv ℝ (sValue Real.exp s) z v‖ := by
    rw [normV_eq]
    simp only [sys_deriv]
  have hInf (x y : ℝ) : 0 < infV realOps x y ↔ 0 < x ∧ 0 < y := by
    change 0 < -(max (-x) (-y)) ↔ _
    simp
  have hSub (x y : ℝ) : 0 < subV realOps x y ↔ y < x := sub_pos
  have hSup (x y : ℝ) : 0 < realOps.sup x y ↔ 0 < x ∨ 0 < y := lt_max_iff
  have hMag (x : ℝ) : mag realOps x = |x| := abs_eq_max_neg.symm
  have hZ : (fun i => realOps.add (realOps.lit ((List.ofFn a).getD i 0)) (realOps.mul (realOps.lit r) (extVec w i))) = extVec z := by
    funext i
    simp only [get_q, ext_affine]
    rfl
  have hB : (fun i => realOps.lit ((List.ofFn b).getD i 0)) = extVec d := funext (get_q b)
  have hdist : normV realOps (List.range s.length) (fun i =>
      subV realOps (realOps.lit ((List.ofFn b).getD i 0)) (realOps.lit ((List.ofFn a).getD i 0))) = dist d c := by
    rw [norm_idx, dist_eq_norm]
    simp only [subV, get_q, ext_fin, ← sub_eq_add_neg]
    rfl
  have hNorm (u : Fin s.length → ℝ) : normV realOps (List.range s.length) (extVec u) = ‖u‖ := by
    rw [norm_idx]
    simp only [ext_fin]
  simp only [score, hZ, hB, hInf, hSub, hSup, hMag, hNorm, hdist, normDeriv, normVal]
  rw [vals]
  simp only [Rat.cast_div, Rat.cast_one, Rat.cast_add, Rat.cast_natCast]
  rfl

lemma unit_test {D : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)} :
    IsUnit D ↔ ∀ v, ‖v‖ = 1 → 0 < ‖D v‖ := by
  rw [ContinuousLinearMap.isUnit_iff_bijective]
  constructor
  · rintro ⟨hi,_⟩ v hv
    apply norm_pos_iff.mpr
    intro hz
    have := hi (hz.trans (map_zero D).symm)
    simp [this] at hv
  · intro h
    have hker (v) (hz : D v = 0) : v = 0 := by
      by_contra hn
      have hv := norm_pos_iff.mpr hn
      have h1 : ‖‖v‖⁻¹ • v‖ = 1 := by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hv, inv_mul_cancel₀ hv.ne']
      simpa [hz] using h _ h1
    have hinj : Function.Injective D := fun v w h => sub_eq_zero.mp (hker (v-w) (by simp [h]))
    exact ⟨hinj, (LinearMap.injective_iff_surjective (f := D.toLinearMap)).mp hinj⟩

end HThreeEval

namespace HThreeEval
open HThreeCode HThreeIntervals
variable {X Y : Type} [Primcodable X] [Primcodable Y]

lemma prLower : Primrec₂ lowerExp := by
  exact prQPow.comp (prQMax.comp (Primrec.const 0)
    (prQAdd.comp (Primrec.const 1) (prQDiv.comp Primrec.fst (prNatQ.comp Primrec.snd)))) Primrec.snd
lemma prUpper : Primrec₂ upperExp := by
  have hl : Primrec fun w : ℚ × ℕ => lowerExp (-w.1) w.2 := prLower.comp (prQNeg.comp Primrec.fst) Primrec.snd
  refine Primrec.ite ?_ (prQInv.comp hl) (prQPow.comp (Primrec.const 3) (prPosNum.comp Primrec.fst))
  exact ((prQLe.comp hl (Primrec.const 0)).not).of_eq fun p => not_le
lemma prPoint : Primrec point := Primrec.id.pair (Primrec.const 0)
lemma prPlus : Primrec₂ plus :=
  (prQAdd.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).pair
    (prQAdd.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
lemma prMinus : Primrec minus := (prQNeg.comp Primrec.fst).pair Primrec.snd
lemma prAbs : Primrec (abs : ℚ → ℚ) :=
  (prQMax.comp Primrec.id prQNeg).of_eq fun _ => (abs_eq_max_neg ..).symm
lemma prTimes : Primrec₂ times := by
  let a : (Box × Box) → ℚ := fun w => w.1.1
  let b : (Box × Box) → ℚ := fun w => w.2.1
  let c : (Box × Box) → ℚ := fun w => w.1.2
  let d : (Box × Box) → ℚ := fun w => w.2.2
  have ha : Primrec a := Primrec.fst.comp Primrec.fst
  have hb : Primrec b := Primrec.fst.comp Primrec.snd
  have hc : Primrec c := Primrec.snd.comp Primrec.fst
  have hd : Primrec d := Primrec.snd.comp Primrec.snd
  exact (prQMul.comp ha hb).pair (prQAdd.comp
    (prQAdd.comp (prQMul.comp (prAbs.comp ha) hd) (prQMul.comp (prAbs.comp hb) hc)) (prQMul.comp hc hd))
lemma prJoin : Primrec₂ joinBox :=
  (prQMax.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).pair
    (prQMax.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
lemma prLinearBox : Primrec₂ linearBox :=
  (prQDiv.comp prQAdd (Primrec.const 2)).pair (prQDiv.comp (prQSub.comp Primrec.snd Primrec.fst) (Primrec.const 2))
lemma prExp : Primrec₂ expBox := by
  exact prLinearBox.comp (prLower.comp (prQSub.comp (Primrec.fst.comp Primrec.snd)
    (Primrec.snd.comp Primrec.snd)) Primrec.fst) (prUpper.comp
    (prQAdd.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)) Primrec.fst)

lemma prDLit (m : X → ℕ) {q : X → ℚ} (hq : Primrec q) :
    Primrec fun i => dLit (boxOps (m i)) (q i) := (prPoint.comp hq).pair (Primrec.const (point 0))
lemma prDAdd (m : X → ℕ) {a b : X → Box × Box} (ha : Primrec a) (hb : Primrec b) :
    Primrec fun i => dAdd (boxOps (m i)) (a i) (b i) :=
  (prPlus.comp (Primrec.fst.comp ha) (Primrec.fst.comp hb)).pair
    (prPlus.comp (Primrec.snd.comp ha) (Primrec.snd.comp hb))
lemma prDMul (m : X → ℕ) {a b : X → Box × Box} (ha : Primrec a) (hb : Primrec b) :
    Primrec fun i => dMul (boxOps (m i)) (a i) (b i) :=
  (prTimes.comp (Primrec.fst.comp ha) (Primrec.fst.comp hb)).pair
    (prPlus.comp (prTimes.comp (Primrec.fst.comp ha) (Primrec.snd.comp hb))
      (prTimes.comp (Primrec.snd.comp ha) (Primrec.fst.comp hb)))

lemma prFactor {m : X → ℕ} {x v : X → ℕ → Box} {bi : X → Bool × ℕ}
    (hm : Primrec m) (hx : Primrec₂ x) (hv : Primrec₂ v) (hb : Primrec bi) :
    Primrec fun i => factor (boxOps (m i)) (x i) (v i) (bi i) := by
  have hX := hx.comp Primrec.id (Primrec.snd.comp hb)
  have hV := hv.comp Primrec.id (Primrec.snd.comp hb)
  have hE := prExp.comp hm hX
  apply ((Primrec.fst.comp hb).cond (hE.pair (prTimes.comp hE hV)) (hX.pair hV)).of_eq
  intro i
  cases hh : (bi i).1 <;> simp [factor, hh, boxOps]

lemma prFactors {m : X → ℕ} {x v : X → ℕ → Box} {l : X → List (Bool × ℕ)}
    (hm : Primrec m) (hx : Primrec₂ x) (hv : Primrec₂ v) (hl : Primrec l) :
    Primrec fun i => factors (boxOps (m i)) (x i) (v i) (l i) := by
  apply Primrec.list_foldr (h := fun i t => dMul (boxOps (m i)) (factor (boxOps (m i)) (x i) (v i) t.1) t.2) hl (Primrec.const (point 1, point 0))
  unfold Primrec₂
  let B := (Bool × ℕ) × (Box × Box)
  have hfac := prFactor (m := fun t : X × B => m t.1)
    (x := fun t => x t.1) (v := fun t => v t.1) (bi := fun t => t.2.1)
    (hm.comp Primrec.fst) (hx.comp₂ (Primrec.fst.comp₂ Primrec₂.left) Primrec₂.right)
    (hv.comp₂ (Primrec.fst.comp₂ Primrec₂.left) Primrec₂.right) (Primrec.fst.comp Primrec.snd)
  exact prDMul (fun w : X × B => m w.1) hfac (b := fun w => w.2.2) (Primrec.snd.comp Primrec.snd)

lemma prPoly {m : X → ℕ} {x v : X → ℕ → Box} {p : X → P}
    (hm : Primrec m) (hx : Primrec₂ x) (hv : Primrec₂ v) (hp : Primrec p) :
    Primrec fun i => poly (boxOps (m i)) (x i) (v i) (p i) := by
  apply Primrec.list_foldr (h := fun i t => dAdd (boxOps (m i)) (dMul (boxOps (m i))
    (dLit (boxOps (m i)) t.1.1) (factors (boxOps (m i)) (x i) (v i) t.1.2)) t.2) hp (Primrec.const (point 0, point 0))
  unfold Primrec₂
  let B := (ℤ × List (Bool × ℕ)) × (Box × Box)
  have hprod := prFactors (m := fun t : X × B => m t.1)
    (x := fun t => x t.1) (v := fun t => v t.1) (l := fun t => t.2.1.2)
    (hm.comp Primrec.fst) (hx.comp₂ (Primrec.fst.comp₂ Primrec₂.left) Primrec₂.right)
    (hv.comp₂ (Primrec.fst.comp₂ Primrec₂.left) Primrec₂.right) (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
  have hconst := prDLit (fun w : X × B => m w.1) (q := fun w => (w.2.1.1 : ℚ))
    (prIntQ.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
  exact prDAdd (fun w : X × B => m w.1) (prDMul (fun w : X × B => m w.1) hconst hprod)
    (b := fun w => w.2.2) (Primrec.snd.comp Primrec.snd)

lemma prMag {m : X → ℕ} {f : X → Box} (hf : Primrec f) :
    Primrec fun i => mag (boxOps (m i)) (f i) := prJoin.comp hf (prMinus.comp hf)
lemma prSubV {m : X → ℕ} {a b : X → Box} (ha : Primrec a) (hb : Primrec b) :
    Primrec fun i => subV (boxOps (m i)) (a i) (b i) := prPlus.comp ha (prMinus.comp hb)
lemma prInfV {m : X → ℕ} {a b : X → Box} (ha : Primrec a) (hb : Primrec b) :
    Primrec fun i => infV (boxOps (m i)) (a i) (b i) :=
  prMinus.comp (prJoin.comp (prMinus.comp ha) (prMinus.comp hb))
lemma prNormV {m : X → ℕ} {f : X → Y → Box} {l : X → List Y} (hf : Primrec₂ f) (hl : Primrec l) :
    Primrec fun i => normV (boxOps (m i)) (l i) (f i) := by
  apply Primrec.list_foldr (h := fun i t => joinBox (mag (boxOps (m i)) (f i t.1)) t.2) hl (Primrec.const (point 0))
  unfold Primrec₂
  have hval : Primrec (fun w : X × (Y × Box) => f w.1 w.2.1) := hf.comp Primrec.fst (Primrec.fst.comp Primrec.snd)
  exact prJoin.comp (prJoin.comp hval (prMinus.comp hval)) (Primrec.snd.comp Primrec.snd)

lemma prScore {m : X → ℕ} {Pp : X → P} {S : X → List P} {K : X → ℕ}
    {A B : X → List ℚ} {rad : X → ℚ} {w v : X → ℕ → Box}
    (hm : Primrec m) (hp : Primrec Pp) (hs : Primrec S) (hk : Primrec K) (ha : Primrec A)
    (hb : Primrec B) (hr : Primrec rad) (hw : Primrec₂ w) (hv : Primrec₂ v) :
    Primrec fun i => score (boxOps (m i)) (Pp i) (S i) (K i) (A i) (B i) (rad i) (w i) (v i) := by
  let ctr := fun (i : X) j => point ((A i).getD j 0)
  let sample := fun (i : X) j => point ((B i).getD j 0)
  let z := fun (i : X) j => plus (ctr i j) (times (point (rad i)) (w i j))
  have hC : Primrec₂ ctr := prPoint.comp ((Primrec.list_getD 0).comp (ha.comp Primrec.fst) Primrec.snd)
  have hB : Primrec₂ sample := prPoint.comp ((Primrec.list_getD 0).comp (hb.comp Primrec.fst) Primrec.snd)
  have hZ : Primrec₂ z := prPlus.comp hC (prTimes.comp (prPoint.comp (hr.comp Primrec.fst)) hw)
  have hIdx : Primrec (fun i => List.range (S i).length) := Primrec.list_range.comp (Primrec.list_length.comp hs)
  have hD := prNormV (m := m) (f := fun i j => subV (boxOps (m i)) (sample i j) (ctr i j))
    (prPlus.comp₂ hB (prMinus.comp₂ hC)) hIdx
  have hzP : Primrec₂ fun i t => poly (boxOps (m i)) (z i) (v i) t := by
    unfold Primrec₂
    exact prPoly (m := fun t : X × P => m t.1) (x := fun t => z t.1) (v := fun t => v t.1) (p := Prod.snd) (hm.comp Primrec.fst) (hZ.comp₂ (Primrec.fst.comp₂ Primrec₂.left) Primrec₂.right)
      (hv.comp₂ (Primrec.fst.comp₂ Primrec₂.left) Primrec₂.right) Primrec.snd
  have hbP : Primrec₂ fun i t => poly (boxOps (m i)) (sample i) (v i) t := by
    unfold Primrec₂
    exact prPoly (m := fun t : X × P => m t.1) (x := fun t => sample t.1) (v := fun t => v t.1) (p := Prod.snd) (hm.comp Primrec.fst) (hB.comp₂ (Primrec.fst.comp₂ Primrec₂.left) Primrec₂.right)
      (hv.comp₂ (Primrec.fst.comp₂ Primrec₂.left) Primrec₂.right) Primrec.snd
  exact prInfV (m := m) (prSubV (m := m) (prPoint.comp hr) hD)
    (prInfV (m := m)
      (prSubV (m := m) (prPoint.comp (prQDiv.comp (Primrec.const 1)
        (prQAdd.comp (prNatQ.comp hk) (Primrec.const 1))))
        (prMag (m := m) (Primrec.fst.comp (hzP.comp Primrec.id hp))))
      (prInfV (m := m)
        (prJoin.comp (prSubV (m := m) (Primrec.const (point 1)) (prNormV (m := m) hv hIdx))
          (prNormV (m := m) (Primrec.snd.comp₂ hzP) hs))
        (prJoin.comp (prSubV (m := m) (Primrec.const (point 1)) (prNormV (m := m) hw hIdx))
          (prSubV (m := m) (prNormV (m := m) (Primrec.fst.comp₂ hzP) hs)
            (prNormV (m := m) (Primrec.fst.comp₂ hbP) hs)))))

end HThreeEval

namespace HThreeEval
open HThreeIntervals HThreeCode Encodable
variable {X : Type} [Primcodable X]

lemma prAxis : Primrec axis := by
  have hbox : Primrec₂ axisBox :=
    (prQSub.comp (prQDiv.comp (prNatQ.comp Primrec.snd) (prNatQ.comp Primrec.fst)) (Primrec.const 1)).pair
      (prQDiv.comp (Primrec.const 1) (prNatQ.comp Primrec.fst))
  exact Primrec.list_map (Primrec.list_range.comp (Primrec.succ.comp (Primrec.nat_mul.comp
    (Primrec.const 2) Primrec.id))) hbox

lemma prTuples {A : Type} [Primcodable A] : Primrec₂ (@tuples A) := by
  let f := fun (l : List A) (t : ℕ × List (List A)) =>
    t.2.flatMap fun v => l.map fun a => a :: v
  have hf : Primrec₂ f := by
    unfold Primrec₂
    apply Primrec.list_flatMap (g := fun (w : List A × (ℕ × List (List A))) v => w.1.map fun a => a :: v) (Primrec.snd.comp Primrec.snd)
    unfold Primrec₂
    exact Primrec.list_map (Primrec.fst.comp Primrec.fst)
      (Primrec.list_cons.comp₂ Primrec₂.right (Primrec.snd.comp₂ Primrec₂.left))
  refine (Primrec.nat_rec (Primrec.const ([[]] : List (List A))) hf).of_eq ?_
  intro l n
  induction n with
  | zero => rfl
  | succ n ih => simp only [ih, f, tuples]

lemma allPrim {A : Type} [Primcodable A] {f : X → List A} {R : X → A → Prop}
    [DecidableRel R] (hf : Primrec f) (hR : PrimrecRel R) :
    PrimrecPred fun i => ∀ t ∈ f i, R i t :=
  hR.swap.forall_mem_list.comp hf Primrec.id

/-- Each universal test ranges over an explicitly constructed finite list. -/
lemma prAccepted {m : X → ℕ} {Pp : X → P} {S : X → List P} {K : X → ℕ}
    {A B : X → List ℚ} {rad : X → ℚ}
    (hm : Primrec m) (hp : Primrec Pp) (hs : Primrec S) (hk : Primrec K) (ha : Primrec A)
    (hb : Primrec B) (hr : Primrec rad) :
    PrimrecPred fun i => accepted (Pp i) (S i) (K i) (A i) (B i) (rad i) (m i) := by
  classical
  let cells := fun i => tuples (axis (m i)) (S i).length
  have hc : Primrec cells := prTuples.comp (prAxis.comp hm) (Primrec.list_length.comp hs)
  let W := (X × List Box) × List Box
  let root := fun w : W => w.1.1
  have hroot : Primrec root := Primrec.fst.comp Primrec.fst
  let y := fun w : W => score (boxOps (m (root w))) (Pp (root w)) (S (root w)) (K (root w))
    (A (root w)) (B (root w)) (rad (root w)) (side w.1.2) (side w.2)
  have hy : Primrec y :=
    prScore (m := fun w => m (root w)) (w := fun w => side w.1.2) (v := fun w => side w.2)
      (hm.comp hroot) (hp.comp hroot) (hs.comp hroot) (hk.comp hroot) (ha.comp hroot)
      (hb.comp hroot) (hr.comp hroot)
      ((Primrec.list_getD (point 0)).comp₂ (Primrec.snd.comp₂ (Primrec.fst.comp₂ Primrec₂.left)) Primrec₂.right)
      ((Primrec.list_getD (point 0)).comp₂ (Primrec.snd.comp₂ Primrec₂.left) Primrec₂.right)
  have ht : PrimrecRel fun (w : X × List Box) (v : List Box) => (y (w,v)).2 < (y (w,v)).1 :=
    ((prQLe.comp (Primrec.fst.comp hy) (Primrec.snd.comp hy)).not).of_eq fun _ => not_le
  have hall := allPrim (f := fun w : X × List Box => cells w.1) (hc.comp Primrec.fst) ht
  exact allPrim (R := fun i u => ∀ v ∈ cells i, (y ((i,u),v)).2 < (y ((i,u),v)).1) hc hall

abbrev Input := (P × List P) × ℕ
abbrev Witness := ((List ℚ × List ℚ) × ℚ) × ℕ
def valid (i : Input) (w : Witness) :=
  w.1.1.1.length = i.1.2.length ∧ w.1.1.2.length = i.1.2.length ∧
  accepted i.1.1 i.1.2 i.2 w.1.1.1 w.1.1.2 w.1.2 (w.2+1)

lemma prValid : PrimrecRel valid := by
  have hp : Primrec fun w : Input × Witness => w.1.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hs : Primrec fun w : Input × Witness => w.1.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hk : Primrec fun w : Input × Witness => w.1.2 := Primrec.snd.comp Primrec.fst
  have hW : Primrec fun w : Input × Witness => w.2.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have ha := Primrec.fst.comp hW
  have hb := Primrec.snd.comp hW
  have hr : Primrec fun w : Input × Witness => w.2.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have hm : Primrec fun w : Input × Witness => w.2.2+1 := Primrec.succ.comp (Primrec.snd.comp Primrec.snd)
  have hlen := Primrec.list_length.comp hs
  exact (Primrec.eq.comp (Primrec.list_length.comp ha) hlen).and
    ((Primrec.eq.comp (Primrec.list_length.comp hb) hlen).and (prAccepted hm hp hs hk ha hb hr))

lemma codedCheck : ∃ c : Input × ℕ → Bool, Computable c ∧
    ∀ i, (∃ t, c (i,t) = true) ↔ ∃ w, valid i w := by
  let _ : Encodable Witness := (inferInstance : Primcodable Witness).toEncodable
  let read := fun t => (decode (α := Witness) t).getD default
  have hread : Primrec read := Primrec.option_getD.comp Primrec.decode (Primrec.const _)
  obtain ⟨di, hd⟩ := prValid.comp Primrec.fst (hread.comp Primrec.snd)
  refine ⟨_, hd.to_comp, fun i => ⟨?_, ?_⟩⟩
  · rintro ⟨t,ht⟩
    exact ⟨read t, @of_decide_eq_true _ (di (i,t)) ht⟩
  · rintro ⟨w,hw⟩
    refine ⟨encode w, @decide_eq_true _ (di (i, encode w)) ?_⟩
    simpa only [read, encodek, Option.getD_some] using hw

end HThreeEval

namespace HThreeEval
open Metric Set

def goodBox (p : P) (s : List P) (k : ℕ) (a b : Fin s.length → ℚ) (r : ℚ) :=
  let c := fun i => (a i : ℝ)
  let d := fun i => (b i : ℝ)
  let F := sValue Real.exp s
  0 < r ∧ d ∈ ball c (r : ℝ) ∧
    (∀ z ∈ closedBall c (r : ℝ), |pValue Real.exp p z| < 1 / ((k : ℝ) + 1) ∧
      IsUnit (fderiv ℝ F z)) ∧ ∀ z ∈ sphere c (r : ℝ), ‖F d‖ < ‖F z‖

lemma box_iff_score (p : P) (s : List P) (k : ℕ) (a b : Fin s.length → ℚ) (r : ℚ) :
    goodBox p s k a b r ↔
    ∀ u v : Fin s.length → ℝ, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
      0 < score realOps p s k (List.ofFn a) (List.ofFn b) r (extVec u) (extVec v) := by
  simp only [score_spec]
  let c := fun j => (a j : ℝ)
  let d := fun j => (b j : ℝ)
  let F := sValue Real.exp s
  have dist_aff (w : Fin s.length → ℝ) : dist (c + (r : ℝ) • w) c = |(r : ℝ)| * ‖w‖ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  constructor
  · rintro ⟨hr, hb, hball, hgap⟩ u v hu hv
    have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
    have hd := dist_aff u
    rw [abs_of_pos hr'] at hd
    have hmem : c + (r : ℝ) • u ∈ closedBall c (r : ℝ) := mem_closedBall.mpr (hd.le.trans (by nlinarith))
    obtain ⟨hval, hinv⟩ := hball _ hmem
    refine ⟨mem_ball.mp hb, hval, ?_, ?_⟩
    · rcases hv.lt_or_eq with h | h
      · exact Or.inl h
      · exact Or.inr ((unit_test.mp hinv) v h)
    · rcases hu.lt_or_eq with h | h
      · exact Or.inl h
      · exact Or.inr (hgap _ (mem_sphere.mpr (by simpa [h] using hd)))
  · intro h
    have hb : dist d c < (r : ℝ) := (h 0 0 (by simp) (by simp)).1
    have hr := (dist_nonneg (x := d) (y := c)).trans_lt hb
    let back := fun z : Fin s.length → ℝ => (r : ℝ)⁻¹ • (z - c)
    have hback z : c + (r : ℝ) • back z = z := by simp [back, smul_smul, hr.ne']
    have hnorm z : ‖back z‖ = dist z c / (r : ℝ) := by
      change ‖(r : ℝ)⁻¹ • (z - c)‖ = dist z c / (r : ℝ)
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, dist_eq_norm, div_eq_inv_mul]
    refine ⟨by exact_mod_cast hr, mem_ball.mpr hb, ?_, ?_⟩
    · intro z hz
      have hle : ‖back z‖ ≤ 1 := by
        rw [hnorm, div_le_one hr]
        exact mem_closedBall.mp hz
      have hdata (v : Fin s.length → ℝ) (hv : ‖v‖ ≤ 1) := h (back z) v hle hv
      change ∀ v : Fin s.length → ℝ, ‖v‖ ≤ 1 →
        dist d c < (r : ℝ) ∧ |pValue Real.exp p (c + (r : ℝ) • back z)| < 1 / ((k:ℝ)+1) ∧
        (‖v‖ < 1 ∨ 0 < ‖fderiv ℝ F (c + (r : ℝ) • back z) v‖) ∧ _ at hdata
      rw [hback] at hdata
      refine ⟨(hdata 0 (by simp)).2.1, unit_test.mpr fun v hv => ?_⟩
      exact ((hdata v hv.le).2.2.1).resolve_left hv.not_lt
    · intro z hz
      have hone : ‖back z‖ = 1 := by rw [hnorm, mem_sphere.mp hz, div_self hr.ne']
      have hgap := ((h (back z) 0 hone.le (by simp)).2.2.2).resolve_left hone.not_lt
      change ‖F d‖ < ‖F (c + (r : ℝ) • back z)‖ at hgap
      rwa [hback] at hgap

lemma list_vec {n : ℕ} (l : List ℚ) (hl : l.length = n) :
    ∃ f : Fin n → ℚ, List.ofFn f = l := by
  subst n
  exact ⟨l.get, List.ofFn_get l⟩

lemma witness_iff (p : P) (s : List P) (k : ℕ) :
    (∃ w, valid ((p,s),k) w) ↔ ∃ a b r, goodBox p s k a b r := by
  constructor
  · rintro ⟨⟨⟨⟨A,B⟩,r⟩,m⟩, ha, hb, ht⟩
    obtain ⟨a, rfl⟩ := list_vec A ha
    obtain ⟨b, rfl⟩ := list_vec B hb
    exact ⟨a, b, r, (box_iff_score ..).mpr (accepted_sound (Nat.succ_pos m) ht)⟩
  · rintro ⟨a,b,r,h⟩
    obtain ⟨m,hm⟩ := accepted_complete ((box_iff_score ..).mp h)
    exact ⟨(((List.ofFn a,List.ofFn b),r),m), List.length_ofFn, List.length_ofFn, hm⟩

end HThreeEval

open HThreeEval

namespace RegularZeroCertificate

open Filter Metric Set
open scoped Topology

/-- A smaller residual inside the ball forces a regular zero. At an interior
minimum the inverse function theorem makes the residual norm locally minimal
in the entire target, where its only minimum is zero. -/
theorem zero_of_boundary_gap {n : ℕ} {F : (Fin n → ℝ) → (Fin n → ℝ)}
    (hF : ContDiff ℝ 1 F) {a b : Fin n → ℝ} {r : ℝ}
    (hb : b ∈ ball a r)
    (hboundary : ∀ z ∈ sphere a r, ‖F b‖ < ‖F z‖)
    (hinv : ∀ z ∈ closedBall a r, IsUnit (fderiv ℝ F z)) :
    ∃ x ∈ closedBall a r, F x = 0 ∧ IsUnit (fderiv ℝ F x) := by
  obtain ⟨x, hx, hmin⟩ := (isCompact_closedBall a r).exists_isMinOn
    ⟨b, ball_subset_closedBall hb⟩ hF.continuous.norm.continuousOn
  have hxi : x ∈ ball a r := by
    refine lt_of_le_of_ne (mem_closedBall.mp hx) ?_
    intro he
    exact (hboundary x (mem_sphere.mpr he)).not_ge (hmin (ball_subset_closedBall hb))
  have hsurj := (ContinuousLinearMap.isUnit_iff_bijective.mp (hinv x hx)).2
  have hopen := (hF.contDiffAt.hasStrictFDerivAt (by norm_num)).map_nhds_eq_of_surj
    (LinearMap.range_eq_top.mpr hsurj)
  have hm : IsLocalMin norm (F x) := by
    change ∀ᶠ y in 𝓝 (F x), ‖F x‖ ≤ ‖y‖
    rw [← hopen, Filter.eventually_map]
    exact Filter.mem_of_superset (closedBall_mem_nhds_of_mem hxi) fun y hy => hmin hy
  have hzero := IsMinOn.of_isLocalMin_of_convex_univ hm (convexOn_norm convex_univ) 0
  exact ⟨x, hx, norm_le_zero_iff.mp (by simpa using hzero), hinv x hx⟩

/-- Every regular zero admits a rational box on which the Jacobian stays
invertible and a prescribed open condition holds. A second rational point
in the box witnesses the strict boundary gap. -/
theorem rational_box_at_zero {n : ℕ} {F : (Fin n → ℝ) → (Fin n → ℝ)}
    (hF : ContDiff ℝ 1 F) {x : Fin n → ℝ} (hx : F x = 0)
    (hi : IsUnit (fderiv ℝ F x)) {U : Set (Fin n → ℝ)} (hU : U ∈ 𝓝 x) :
    ∃ (a b : Fin n → ℚ) (r : ℚ), 0 < r ∧
      (fun i => (b i : ℝ)) ∈ ball (fun i => (a i : ℝ)) (r : ℝ) ∧
      (∀ z ∈ closedBall (fun i => (a i : ℝ)) (r : ℝ), z ∈ U ∧ IsUnit (fderiv ℝ F z)) ∧
      ∀ z ∈ sphere (fun i => (a i : ℝ)) (r : ℝ), ‖F (fun i => (b i : ℝ))‖ < ‖F z‖ := by
  let e := ContinuousLinearEquiv.ofBijective (fderiv ℝ F x)
    (LinearMap.ker_eq_bot.mpr (ContinuousLinearMap.isUnit_iff_bijective.mp hi).1)
    (LinearMap.range_eq_top.mpr (ContinuousLinearMap.isUnit_iff_bijective.mp hi).2)
  have hd : HasStrictFDerivAt F (e : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) x :=
    hF.contDiffAt.hasStrictFDerivAt (by norm_num)
  let chart := hd.toOpenPartialHomeomorph F
  have hchart : chart.source ∈ 𝓝 x := chart.open_source.mem_nhds hd.mem_toOpenPartialHomeomorph_source
  have hreg : ∀ᶠ z in 𝓝 x, IsUnit (fderiv ℝ F z) :=
    (hF.continuous_fderiv (by norm_num)).continuousAt (Units.isOpen.mem_nhds hi)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hU (inter_mem hchart hreg))
  obtain ⟨r, hr, hrδ⟩ := exists_rat_btwn (show (0 : ℝ) < δ / 2 by positivity)
  have dense : DenseRange (fun a : Fin n → ℚ => fun i => (a i : ℝ)) :=
    DenseRange.piMap fun _ => Rat.denseRange_cast
  obtain ⟨a, ha⟩ := dense.exists_mem_open isOpen_ball ⟨x, mem_ball_self hr⟩
  let c : Fin n → ℝ := fun i => a i
  have hc : dist c x < (r : ℝ) := ha
  have hinside : x ∈ ball c (r : ℝ) := by rwa [mem_ball, dist_comm]
  have hball : closedBall c (r : ℝ) ⊆ ball x δ := by
    intro z hz
    have := dist_triangle z c x
    have := mem_closedBall.mp hz
    change dist z x < δ
    linarith
  have hbdata := hball.trans hsub
  refine ⟨a, ?_⟩
  have hchoose (V : Set (Fin n → ℝ)) (hV : V ∈ 𝓝 x) :
      ∃ b : Fin n → ℚ, (fun i => (b i : ℝ)) ∈ ball c (r : ℝ) ∩ V :=
    dense.mem_nhds (inter_mem (isOpen_ball.mem_nhds hinside) hV)
  by_cases hs : (sphere c (r : ℝ)).Nonempty
  · obtain ⟨z, hz, hmin⟩ := (isCompact_sphere c (r : ℝ)).exists_isMinOn hs
      hF.continuous.norm.continuousOn
    have hz_ne : F z ≠ 0 := by
      intro h
      have hzx : z = x := chart.injOn (hbdata (sphere_subset_closedBall hz)).2.1
        hd.mem_toOpenPartialHomeomorph_source (h.trans hx.symm)
      exact (mem_sphere.mp hz).not_lt (hzx ▸ hinside)
    have hpos : ‖F x‖ < ‖F z‖ := by simpa [hx] using norm_pos_iff.mpr hz_ne
    obtain ⟨b, hb, hsmall⟩ := hchoose _ (hF.continuous.norm.continuousAt.eventually_lt
      continuousAt_const hpos)
    exact ⟨b, r, by exact_mod_cast hr, hb, fun y hy => ⟨(hbdata hy).1, (hbdata hy).2.2⟩,
      fun y hy => lt_of_lt_of_le hsmall (hmin hy)⟩
  · obtain ⟨b, hb, -⟩ := hchoose univ univ_mem
    exact ⟨b, r, by exact_mod_cast hr, hb, fun y hy => ⟨(hbdata hy).1, (hbdata hy).2.2⟩,
      fun z hz => (hs ⟨z, hz⟩).elim⟩

private def RationalBoxCertificate : Prop :=
  let P := List (ℤ × List (Bool × ℕ))
  let val := fun (p : P) {n : ℕ} (x : Fin n → ℝ) =>
    (p.map fun t => (t.1 : ℝ) * (t.2.map fun v =>
      let u := if h : v.2 < n then x ⟨v.2, h⟩ else 0
      if v.1 then Real.exp u else u).prod).sum
  let sys := fun (s : List P) (x : Fin s.length → ℝ) (j : Fin s.length) => val (s.get j) x
  ∃ check : ((P × List P) × ℕ) × ℕ → Bool, Computable check ∧ ∀ p s k,
    (∃ t, check (((p, s), k), t) = true) ↔
      ∃ (a b : Fin s.length → ℚ) (r : ℚ), 0 < r ∧
        (fun i => (b i : ℝ)) ∈ ball (fun i => (a i : ℝ)) (r : ℝ) ∧
        (∀ z ∈ closedBall (fun i => (a i : ℝ)) (r : ℝ),
          |val p z| < 1 / ((k : ℝ) + 1) ∧ IsUnit (fderiv ℝ (sys s) z)) ∧
        ∀ z ∈ sphere (fun i => (a i : ℝ)) (r : ℝ),
          ‖sys s (fun i => (b i : ℝ))‖ < ‖sys s z‖

private theorem boxChecker : RationalBoxCertificate := by
  obtain ⟨c,hc,h⟩ := codedCheck
  exact ⟨c,hc, fun p s k => (h ((p,s),k)).trans (witness_iff p s k)⟩

theorem transfer : OMA.R_TarskiExponentialFunctionProblem_tarski_exponential_function_problem_R1.H3 := by
  let P := List (ℤ × List (Bool × ℕ))
  let val := fun (p : P) {n : ℕ} (x : Fin n → ℝ) =>
    (p.map fun t => (t.1 : ℝ) * (t.2.map fun v =>
      let u := if h : v.2 < n then x ⟨v.2, h⟩ else 0
      if v.1 then Real.exp u else u).prod).sum
  let sys := fun (s : List P) (x : Fin s.length → ℝ) (j : Fin s.length) => val (s.get j) x
  have hval (p : P) (n : ℕ) : ContDiff ℝ 1 (fun x : Fin n → ℝ => val p x) := by
    let factor := fun (v : Bool × ℕ) (x : Fin n → ℝ) =>
      let u := if h : v.2 < n then x ⟨v.2, h⟩ else 0
      if v.1 then Real.exp u else u
    have hfac (v : Bool × ℕ) : ContDiff ℝ 1 (factor v) := by
      rcases v with ⟨b, i⟩
      by_cases hi : i < n <;> cases b <;> simp [factor, hi] <;> fun_prop
    have hprod (l : List (Bool × ℕ)) :
        ContDiff ℝ 1 (fun x => (l.map (fun v => factor v x)).prod) := by
      induction l with
      | nil => simpa using (contDiff_const (c := (1 : ℝ)) : ContDiff ℝ 1 (fun _ : Fin n → ℝ => (1 : ℝ)))
      | cons v l ih => simpa using (hfac v).mul ih
    induction p with
    | nil => simpa [val] using (contDiff_const (c := (0 : ℝ)) : ContDiff ℝ 1 (fun _ : Fin n → ℝ => (0 : ℝ)))
    | cons t p ih =>
      simpa [val, factor] using ((contDiff_const (c := (t.1 : ℝ))).mul (hprod t.2)).add ih
  have hsys (s : List P) : ContDiff ℝ 1 (sys s) := contDiff_pi.mpr fun j => hval (s.get j) _
  obtain ⟨check, hc, hcheck⟩ := boxChecker
  refine ⟨check, hc, fun p s k => (hcheck p s k).trans ?_⟩
  constructor
  · rintro ⟨a, b, r, -, hb, hball, hboundary⟩
    obtain ⟨x, hx, hzero, hunit⟩ :=
      zero_of_boundary_gap (hsys s) hb hboundary (fun z hz => (hball z hz).2)
    exact ⟨x, hzero, hunit, (hball x hx).1⟩
  · rintro ⟨x, hx, hu, hp⟩
    have hopen : {z : Fin s.length → ℝ | |val p z| < 1 / ((k : ℝ) + 1)} ∈ 𝓝 x :=
      (isOpen_lt (hval p _).continuous.abs continuous_const).mem_nhds hp
    exact rational_box_at_zero (hsys s) hx hu hopen

end RegularZeroCertificate

theorem OMA.solution : OMA.R_TarskiExponentialFunctionProblem_tarski_exponential_function_problem_R1.H3 := RegularZeroCertificate.transfer
