import OMAReductions.R_oeis_a192820_R1
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.GCongr
import Mathlib.Order.Lattice.Nat
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Eval
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# T. D. Noe's conjecture on derived Ramanujan primes (OEIS A192820)

Credit: @NOELOO6, with Codex, for this elementary formal proof.
T. D. Noe stated the conjecture. Sudharsan Rajendiran formalized the statement.
@diptobiswas previously gave a complete mathematical proof using explicit
prime-counting estimates and proposed reduction #158727. This proof instead
derives the needed dyadic estimates from weighted factorials and proves the
finite range by counting primes. The mathematical argument is recorded at
https://github.com/NOELOO6/lean-conjecture-proofs/tree/29388e4/Research/derived_ramanujan
-/

open Finset Real
namespace ProgressionEstimate
noncomputable section

def H (x : ℝ) : ℝ := x * Real.log x - x

theorem H_increment {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    (y - x) * Real.log x ≤ H y - H x ∧ H y - H x ≤ (y - x) * Real.log y := by
  have hy : 0 < y := hx.trans_le hxy
  have h₁ := Real.log_le_sub_one_of_pos (div_pos hx hy)
  have h₂ := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hx.ne' hy.ne'] at h₁
  rw [Real.log_div hy.ne' hx.ne'] at h₂
  have h₃ := mul_le_mul_of_nonneg_right h₁ hy.le
  have h₄ := mul_le_mul_of_nonneg_right h₂ hx.le
  field_simp [hx.ne', hy.ne'] at h₃ h₄
  dsimp [H]
  constructor <;> nlinarith

def logAP (q r k : ℕ) : ℝ := ∑ j ∈ range k, Real.log (r + q*j : ℕ)

theorem logAP_bracket (q r k : ℕ) (hq : 0 < q) (hr : 0 < r) :
    let E : ℝ := (r:ℝ) + q*k
    H E - H r - (q:ℝ) * (Real.log E - Real.log r) ≤ q * logAP q r k ∧
    q * logAP q r k ≤ H E - H r := by
  induction k with
  | zero => simp [logAP]
  | succ k ih =>
    let x : ℝ := (r:ℝ) + q*k
    have hx : 0 < x := by dsimp [x]; positivity
    have hq' : 0 ≤ (q:ℝ) := by positivity
    have hi := H_increment hx (show x ≤ x + q by linarith)
    change H x - H r - (q:ℝ)*(Real.log x - Real.log r) ≤ _ ∧ _ ≤ H x - H r at ih
    have hs : logAP q r (k+1) = logAP q r k + Real.log x := by
      simp [logAP, sum_range_succ, x]
    dsimp only
    rw [hs, Nat.cast_succ, mul_add, mul_one, ← add_assoc]
    change _ ≤ (q:ℝ)*(_ + Real.log x) ∧ (q:ℝ)*(_ + Real.log x) ≤ _
    change (x+q-x)*Real.log x ≤ _ ∧ _ ≤ (x+q-x)*Real.log (x+q) at hi
    have hxe : (r:ℝ)+q*k+q = x+q := rfl
    rw [hxe]
    constructor <;> nlinarith [hi.1, hi.2, ih.1, ih.2]
end
end ProgressionEstimate

open Finset Real ArithmeticFunction ProgressionEstimate
namespace NoeDyadic
noncomputable section

def factLog (n : ℕ) := ∑ d ∈ Ioc 0 n, Real.log d

theorem factLog_progression (n : ℕ) : factLog n = logAP 1 1 n := by
  induction n with
  | zero => simp [factLog,logAP]
  | succ n ih =>
    rw [factLog,Finset.sum_Ioc_succ_top (Nat.zero_le _)]
    rw [← factLog,ih]
    simp [logAP,Finset.sum_range_succ,Nat.add_comm]

/- For 1 ≤ t the error is at most 1 + log(t+1). -/
theorem factLog_error {t : ℝ} (ht : 1 ≤ t) :
    |factLog ⌊t⌋₊ - H t| ≤ 1 + Real.log (t+1) := by
  let k := ⌊t⌋₊
  let e : ℝ := 1 + (k:ℝ)
  have he : t ≤ e := by dsimp [e,k]; linarith [Nat.lt_floor_add_one t]
  have he' : e ≤ t+1 := by dsimp [e,k]; linarith [Nat.floor_le (by linarith : 0 ≤ t)]
  have hepos : 0 < e := by linarith
  have heLog := Real.log_nonneg (ht.trans he)
  have htLog := Real.log_nonneg ht
  have hl := Real.log_le_log hepos he'
  have hb := logAP_bracket 1 1 k (by decide) (by decide)
  dsimp only at hb
  norm_num only [Nat.cast_one,one_mul,Real.log_one,sub_zero] at hb
  have hOne : H 1 = -1 := by norm_num [H]
  rw [hOne] at hb
  have hi := H_increment (show 0 < t by linarith) he
  have hdiff : H e - H t ≤ Real.log e :=
    hi.2.trans ((mul_le_mul_of_nonneg_right (by linarith : e-t≤1) heLog).trans_eq (one_mul _))
  have hmono : 0 ≤ H e-H t := (mul_nonneg (by linarith) htLog).trans hi.1
  change H e - -1 - Real.log e ≤ logAP 1 1 k ∧ logAP 1 1 k ≤ H e - -1 at hb
  rw [factLog_progression,abs_le]
  change -(1+Real.log (t+1)) ≤ logAP 1 1 k - H t ∧ _
  constructor <;> linarith only [hb.1,hb.2,hdiff,hmono,hl]

theorem divisible_count {d N : ℕ} (h : 0 < d) :
    ((Ioc 0 N).filter (fun n => d ∣ n)).card = N/d := by
  have he : (Ioc 0 N).filter (fun n => d∣n) = (Ioc 0 (N/d)).image (fun i => d*i) := by
    ext n; simp only [mem_filter,mem_Ioc,mem_image]
    constructor
    · rintro ⟨⟨hp,hl⟩,j,rfl⟩
      exact ⟨j,⟨by by_contra! hz; simp [show j=0 by omega] at hp,
        (Nat.le_div_iff_mul_le h).2 (by simpa [Nat.mul_comm] using hl)⟩,rfl⟩
    · rintro ⟨j,⟨hj,hl⟩,rfl⟩
      exact ⟨⟨Nat.mul_pos h hj,by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le h).1 hl⟩,dvd_mul_right _ _⟩
  rw [he,card_image_of_injective]
  · simp
  · intro j k he; exact Nat.eq_of_mul_eq_mul_left h he

theorem convolution {N X : ℕ} (hn : N ≤ X) :
    factLog N = ∑ d ∈ Ioc 0 X, vonMangoldt d * (N/d : ℕ) := by
  classical
  have hdiv (n : ℕ) (h : n∈Ioc 0 N) : n.divisors = (Ioc 0 X).filter (fun d => d∣n) := by
    obtain ⟨h0,hN⟩ := mem_Ioc.mp h; ext d
    simp only [Nat.mem_divisors,mem_filter,mem_Ioc]
    constructor
    · rintro ⟨hd,_⟩; exact ⟨⟨Nat.pos_of_dvd_of_pos hd h0,(Nat.le_of_dvd h0 hd).trans (hN.trans hn)⟩,hd⟩
    · exact fun h => ⟨h.2,h0.ne'⟩
  calc
    _ = ∑ n ∈ Ioc 0 N, ∑ d ∈ Ioc 0 X, if d∣n then vonMangoldt d else 0 := by
      apply sum_congr rfl; intro n h; rw [← vonMangoldt_sum,hdiv n h,sum_filter]
    _ = ∑ d ∈ Ioc 0 X, ∑ n ∈ Ioc 0 N, if d∣n then vonMangoldt d else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl; intro d h
      rw [← sum_filter,sum_const,divisible_count (mem_Ioc.mp h).1,nsmul_eq_mul,mul_comm]
end
end NoeDyadic

namespace NoeDyadic

structure Term where
  scale : ℕ
  index : ℤ
  exponent : ℕ
  deriving DecidableEq, Repr

def Term.weight (w : Term) : ℤ := w.scale * w.index
def Term.score (w : Term) : ℤ := -w.index * ((w.exponent:ℤ) + if 0 < w.index then 1 else 0)
abbrev Gate := ℕ × ℕ

def kernel (ws : List Term) (r : ℕ) : ℤ :=
  (ws.map fun w => w.weight * ((r/w.scale : ℕ):ℤ)).sum

def budget (gs : List Gate) (r : ℕ) : ℤ :=
  (gs.map fun g => if g.1 ≤ r then (g.2:ℤ) else 0).sum

def wanted (u : ℤ) (r : ℕ) : ℤ := if r=1 then u else 0

def raw (ws : List Term) (gs : List Gate) (u : ℤ) (r : ℕ) : Bool :=
  decide (kernel ws r ≤ wanted u r + budget gs r)

def rows (f : ℕ → Bool) (start : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => rows f start k && f (start+k)

theorem rows_sound {f : ℕ → Bool} {start k : ℕ} (h : rows f start k) {j : ℕ}
    (hl : start ≤ j) (hu : j < start+k) : f j := by
  induction k with
  | zero => omega
  | succ k ih =>
    obtain ⟨prior,last⟩ := Bool.and_eq_true_iff.mp h
    by_cases hj : j = start+k
    · simpa only [hj] using last
    · exact ih prior (by omega)

def kernelCap (ws : List Term) : ℤ :=
  (ws.map fun w => max (-w.index) 0 * ((w.scale-1 : ℕ):ℤ)).sum

theorem far_row (w : Term) (r : ℕ) (h : 0 < w.scale) :
    w.weight * ((r/w.scale : ℕ):ℤ) ≤ w.index*(r:ℤ) + max (-w.index) 0 * ((w.scale-1 : ℕ):ℤ) := by
  have he := Nat.mod_add_div r w.scale
  have hmod := Nat.mod_lt r h
  have h1 : ((r%w.scale:ℕ):ℤ) + (w.scale:ℤ)*((r/w.scale:ℕ):ℤ) = r := by exact_mod_cast he
  have h2 : ((r%w.scale:ℕ):ℤ) ≤ ((w.scale-1:ℕ):ℤ) := by exact_mod_cast (show r%w.scale ≤ w.scale-1 by omega)
  have hc : 0 ≤ ((r%w.scale:ℕ):ℤ) := by positivity
  change (w.scale:ℤ)*w.index*((r/w.scale:ℕ):ℤ) ≤ _
  have hh := congrArg (fun z : ℤ => w.index*z) h1
  by_cases hn : 0 ≤ w.index
  · rw [max_eq_right (by omega : -w.index ≤ 0)]
    nlinarith only [hh,mul_nonneg hn hc]
  · rw [max_eq_left (by omega : 0 ≤ -w.index)]
    nlinarith only [hh,mul_nonneg (by omega : 0 ≤ -w.index) (sub_nonneg.mpr h2)]

theorem far_kernel (ws : List Term) (r : ℕ) (h : ∀ w ∈ ws, 0 < w.scale) :
    kernel ws r ≤ (ws.map Term.index).sum * (r:ℤ) + kernelCap ws := by
  induction ws with
  | nil => simp [kernel,kernelCap]
  | cons w t ih =>
    have hw := far_row w r (h w (by simp))
    have ht := ih (fun v hv => h v (by simp [hv]))
    simp only [kernel,kernelCap,List.map_cons,List.sum_cons,add_mul] at *
    linarith

theorem full_budget (gs : List Gate) {D r : ℕ} (h : ∀ g ∈ gs, g.1 ≤ D) (hr : D ≤ r) :
    budget gs r = ((gs.map Prod.snd).sum : ℕ) := by
  induction gs with
  | nil => simp [budget]
  | cons g t ih =>
    have hg := (h g (by simp)).trans hr
    have hh := ih (fun v hv => h v (by simp [hv]))
    simp only [budget,List.map_cons,List.sum_cons,if_pos hg,Nat.cast_add] at *
    rw [hh]
end NoeDyadic

namespace NoeDyadic.Lower

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def ws : List Term := [
  ⟨1, 100000001, 0⟩,
  ⟨2, -100000000, 2048⟩,
  ⟨3, -33333333, 3246⟩,
  ⟨4, 25000000, 4096⟩,
  ⟨5, -20000000, 4755⟩,
  ⟨6, 33333333, 5294⟩,
  ⟨7, -14285714, 5749⟩,
  ⟨10, 20000000, 6803⟩,
  ⟨11, -9090909, 7084⟩,
  ⟨12, -8333333, 7342⟩,
  ⟨13, -7692308, 7578⟩,
  ⟨14, 14285714, 7797⟩,
  ⟨15, 6666667, 8001⟩,
  ⟨17, -5882353, 8371⟩,
  ⟨19, -5263158, 8699⟩,
  ⟨20, -5000000, 8851⟩,
  ⟨21, 4761905, 8995⟩,
  ⟨22, 8348206, 9132⟩,
  ⟨23, -3637414, 9264⟩,
  ⟨26, 7692308, 9626⟩,
  ⟨28, -3571429, 9845⟩,
  ⟨29, -3448276, 9949⟩,
  ⟨30, -6666667, 10049⟩,
  ⟨31, -3225806, 10146⟩,
  ⟨33, 3030303, 10330⟩,
  ⟨34, 5882353, 10419⟩,
  ⟨35, 2857143, 10504⟩,
  ⟨36, -644669, 10588⟩,
  ⟨37, -2075457, 10668⟩,
  ⟨38, 5263158, 10747⟩,
  ⟨39, 2002232, 10824⟩,
  ⟨40, -257914, 10899⟩,
  ⟨41, -1652939, 10972⟩,
  ⟨42, -4761905, 11043⟩,
  ⟨43, -2325581, 11112⟩,
  ⟨44, -1901376, 11180⟩,
  ⟨46, 1928443, 11312⟩,
  ⟨47, -107401, 11375⟩,
  ⟨51, 1960784, 11617⟩,
  ⟨52, -1923077, 11674⟩,
  ⟨53, -1886792, 11730⟩,
  ⟨55, 1818182, 11840⟩,
  ⟨57, 1754386, 11945⟩,
  ⟨58, 1724138, 11997⟩,
  ⟨60, 1494724, 12097⟩,
  ⟨61, -1470221, 12146⟩,
  ⟨62, 2876082, 12194⟩,
  ⟨65, 635854, 12333⟩,
  ⟨66, -3080426, 12378⟩,
  ⟨68, -1470588, 12467⟩,
  ⟨69, 1212471, 12510⟩,
  ⟨70, -2857143, 12552⟩,
  ⟨71, -1408451, 12594⟩,
  ⟨72, 252225, 12636⟩,
  ⟨73, -1300714, 12676⟩,
  ⟨74, 2072659, 12716⟩,
  ⟨76, -1007695, 12795⟩,
  ⟨77, 641661, 12834⟩,
  ⟨78, -1634551, 12872⟩,
  ⟨79, -1265823, 12910⟩,
  ⟨80, 128957, 12947⟩,
  ⟨82, 1038823, 13020⟩,
  ⟨83, -209795, 13056⟩,
  ⟨84, 1190476, 13091⟩,
  ⟨85, 1176471, 13126⟩,
  ⟨86, 1785626, 13160⟩,
  ⟨87, 826578, 13195⟩,
  ⟨89, -286249, 13262⟩,
  ⟨91, 1043430, 13327⟩,
  ⟨93, 258009, 13392⟩,
  ⟨95, -591761, 13455⟩,
  ⟨96, -369154, 13486⟩,
  ⟨99, 80754, 13576⟩,
  ⟨100, 103165, 13606⟩,
  ⟨101, 49979, 13636⟩,
  ⟨102, -1476960, 13665⟩,
  ⟨104, -42681, 13722⟩,
  ⟨105, -910106, 13750⟩,
  ⟨106, 689390, 13778⟩,
  ⟨108, -72638, 13834⟩,
  ⟨109, -385526, 13861⟩,
  ⟨110, -1669641, 13888⟩,
  ⟨111, 234317, 13914⟩,
  ⟨113, -435552, 13967⟩,
  ⟨114, -1754386, 13993⟩,
  ⟨115, 727483, 14019⟩,
  ⟨117, 187290, 14070⟩,
  ⟨118, 341968, 14095⟩,
  ⟨119, 1029721, 14120⟩,
  ⟨120, 481201, 14145⟩,
  ⟨122, 1362773, 14194⟩,
  ⟨124, -433336, 14242⟩,
  ⟨127, -262897, 14312⟩,
  ⟨130, -953212, 14381⟩,
  ⟨131, -132923, 14404⟩,
  ⟨132, 782637, 14426⟩,
  ⟨133, 751880, 14449⟩,
  ⟨134, 114563, 14471⟩,
  ⟨136, -180761, 14515⟩,
  ⟨138, -985381, 14558⟩,
  ⟨139, -312905, 14579⟩,
  ⟨140, 714286, 14600⟩,
  ⟨141, 35800, 14621⟩,
  ⟨142, 1408451, 14642⟩,
  ⟨143, 597019, 14663⟩,
  ⟨144, 123552, 14684⟩,
  ⟨145, 193708, 14704⟩,
  ⟨146, 149909, 14724⟩,
  ⟨148, -424673, 14764⟩,
  ⟨153, -333644, 14863⟩,
  ⟨154, -469538, 14882⟩,
  ⟨155, 136081, 14901⟩,
  ⟨156, 181509, 14920⟩,
  ⟨158, 701671, 14958⟩,
  ⟨159, 169337, 14976⟩,
  ⟨160, 94634, 14995⟩,
  ⟨165, -736500, 15086⟩,
  ⟨169, -118936, 15157⟩,
  ⟨170, -878530, 15174⟩,
  ⟨172, -185236, 15208⟩,
  ⟨174, -413289, 15243⟩,
  ⟨180, -6166, 15343⟩,
  ⟨181, -220383, 15359⟩,
  ⟨182, -1071166, 15375⟩,
  ⟨183, 462490, 15392⟩,
  ⟨186, -137205, 15440⟩,
  ⟨190, -44965, 15503⟩,
  ⟨191, -158071, 15518⟩,
  ⟨193, -334514, 15549⟩,
  ⟨194, 406740, 15564⟩,
  ⟨196, -197405, 15594⟩,
  ⟨197, -302709, 15609⟩,
  ⟨199, -443955, 15639⟩,
  ⟨202, 470060, 15684⟩,
  ⟨203, 105607, 15698⟩,
  ⟨204, 633390, 15713⟩,
  ⟨205, 330588, 15727⟩,
  ⟨206, 227325, 15741⟩,
  ⟨208, 213753, 15770⟩,
  ⟨209, 84837, 15784⟩,
  ⟨210, 909426, 15798⟩,
  ⟨214, -296384, 15854⟩,
  ⟨218, 192763, 15909⟩,
  ⟨222, -74479, 15962⟩,
  ⟨226, 247971, 16015⟩,
  ⟨228, 333333, 16041⟩,
  ⟨229, -5779, 16054⟩,
  ⟨230, -158202, 16067⟩,
  ⟨231, -248496, 16080⟩,
  ⟨233, 116822, 16105⟩,
  ⟨236, -54732, 16143⟩,
  ⟨239, -28033, 16180⟩,
  ⟨240, -161763, 16193⟩,
  ⟨244, -246867, 16242⟩,
  ⟨245, -13108, 16254⟩,
  ⟨246, -70784, 16266⟩,
  ⟨247, -44759, 16278⟩,
  ⟨249, 28500, 16302⟩,
  ⟨254, -52391, 16360⟩,
  ⟨261, -3624, 16441⟩,
  ⟨262, 49520, 16452⟩,
  ⟨266, -425121, 16497⟩,
  ⟨268, -57282, 16519⟩,
  ⟨273, -62440, 16573⟩,
  ⟨274, 12901, 16584⟩,
  ⟨284, -93117, 16690⟩,
  ⟨286, -394465, 16711⟩,
  ⟨287, 236134, 16721⟩,
  ⟨290, -25357, 16752⟩,
  ⟨293, -85234, 16782⟩,
  ⟨296, -46396, 16812⟩,
  ⟨297, -26918, 16822⟩,
  ⟨299, 214292, 16842⟩,
  ⟨301, 141726, 16862⟩,
  ⟨304, 42224, 16891⟩,
  ⟨306, 5547, 16911⟩,
  ⟨310, -147342, 16949⟩,
  ⟨311, 64343, 16959⟩,
  ⟨317, -48274, 17015⟩,
  ⟨319, 148847, 17034⟩,
  ⟨320, 101027, 17043⟩,
  ⟨323, 126098, 17070⟩,
  ⟨325, 10998, 17089⟩,
  ⟨330, 349999, 17134⟩,
  ⟨331, 302115, 17143⟩,
  ⟨332, 28565, 17152⟩,
  ⟨334, 86767, 17169⟩,
  ⟨342, 9980, 17239⟩,
  ⟨347, 122666, 17282⟩,
  ⟨348, 147958, 17291⟩,
  ⟨353, -4200, 17333⟩,
  ⟨354, -141334, 17341⟩,
  ⟨362, 86876, 17407⟩,
  ⟨364, 45093, 17423⟩,
  ⟨372, -200568, 17488⟩,
  ⟨374, -18924, 17504⟩,
  ⟨376, 13425, 17519⟩,
  ⟨380, 108804, 17551⟩,
  ⟨381, 42124, 17558⟩,
  ⟨384, 87398, 17582⟩,
  ⟨389, 220189, 17620⟩,
  ⟨390, 82038, 17627⟩,
  ⟨391, 213966, 17635⟩,
  ⟨394, 99479, 17657⟩,
  ⟨401, -44747, 17709⟩,
  ⟨402, -159214, 17717⟩,
  ⟨404, -77406, 17732⟩,
  ⟨409, -33806, 17768⟩,
  ⟨410, -73965, 17775⟩,
  ⟨416, -108523, 17818⟩,
  ⟨420, -128991, 17846⟩,
  ⟨425, -14584, 17881⟩,
  ⟨429, -143824, 17909⟩,
  ⟨430, -50473, 17916⟩,
  ⟨433, -75463, 17936⟩,
  ⟨434, -180454, 17943⟩,
  ⟨442, -164039, 17997⟩,
  ⟨445, 57250, 18017⟩,
  ⟨451, 3805, 18057⟩,
  ⟨453, 51949, 18070⟩,
  ⟨465, 38979, 18147⟩,
  ⟨466, 20532, 18153⟩,
  ⟨473, 138019, 18197⟩,
  ⟨474, 26042, 18204⟩,
  ⟨475, 13321, 18210⟩,
  ⟨477, 197053, 18222⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def gs : List Gate := [(1, 100), (53, 100), (110, 100), (419, 6915600), (420, 30925600), (421, 100000000), (433, 19611400), (434, 100), (457, 200), (496, 100), (720, 300), (1064, 100), (1451, 10470100), (1453, 100000000), (1483, 100), (3331, 22427600), (3332, 83845500), (3333, 5047800), (6318, 200), (15583, 100), (16200, 6713636315)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem weight_spec : ws.all (fun w => decide (0 < w.scale ∧ w.scale ≤ 1048576 ∧
    2^w.exponent ≤ w.scale^2048 ∧ w.scale^2048 ≤ 2^(w.exponent+1))) := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem gate_spec : gs.all (fun g => decide (0 < g.1 ∧ g.1 ≤ 16200)) := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem density_zero : (ws.map Term.index).sum = 0 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem weight_sum : (ws.map (fun w => |w.weight|)).sum ≤ 15003323517 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem score_eq : (ws.map Term.score).sum = 142871973380 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem full_cap : kernelCap ws ≤ ((gs.map Prod.snd).sum : ℕ) := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem cost_bound : (7/5 : ℚ)*(gs.map (fun g => (g.2:ℚ)/(g.1:ℚ))).sum ≤ 1255710 := by decide +kernel
end NoeDyadic.Lower

namespace NoeDyadic.Upper

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def ws : List Term := [
  ⟨1, -100000000, 0⟩,
  ⟨2, 100000000, 2048⟩,
  ⟨3, 33333333, 3246⟩,
  ⟨4, -25000000, 4096⟩,
  ⟨5, 20000000, 4755⟩,
  ⟨6, -33333333, 5294⟩,
  ⟨7, 14285714, 5749⟩,
  ⟨10, -20000000, 6803⟩,
  ⟨11, 9090909, 7084⟩,
  ⟨12, 8333333, 7342⟩,
  ⟨13, 7692308, 7578⟩,
  ⟨14, -14285714, 7797⟩,
  ⟨15, -6666667, 8001⟩,
  ⟨17, 5882353, 8371⟩,
  ⟨19, 5263158, 8699⟩,
  ⟨20, 5000000, 8851⟩,
  ⟨21, -4761905, 8995⟩,
  ⟨22, -9090909, 9132⟩,
  ⟨23, 4347826, 9264⟩,
  ⟨26, -7692308, 9626⟩,
  ⟨28, 3571429, 9845⟩,
  ⟨29, 3448276, 9949⟩,
  ⟨30, 6666667, 10049⟩,
  ⟨31, 3152738, 10146⟩,
  ⟨33, -2961663, 10330⟩,
  ⟨34, -5882353, 10419⟩,
  ⟨35, -2857143, 10504⟩,
  ⟨37, 1796921, 10668⟩,
  ⟨38, -4381213, 10747⟩,
  ⟨39, -2564103, 10824⟩,
  ⟨41, 2439024, 10972⟩,
  ⟨42, 4761905, 11043⟩,
  ⟨43, 1852088, 11112⟩,
  ⟨44, 2735460, 11180⟩,
  ⟨46, -4347826, 11312⟩,
  ⟨47, 2127660, 11375⟩,
  ⟨51, -1960784, 11617⟩,
  ⟨52, 1923077, 11674⟩,
  ⟨53, 1802882, 11730⟩,
  ⟨54, 82356, 11786⟩,
  ⟨55, -1818182, 11840⟩,
  ⟨57, -1754386, 11945⟩,
  ⟨58, -3448276, 11997⟩,
  ⟨59, 987345, 12047⟩,
  ⟨60, -970889, 12097⟩,
  ⟨62, -1576369, 12194⟩,
  ⟨65, -1538462, 12333⟩,
  ⟨66, 2995983, 12378⟩,
  ⟨67, 1492537, 12423⟩,
  ⟨68, 1470588, 12467⟩,
  ⟨69, -1449275, 12510⟩,
  ⟨70, 2857143, 12552⟩,
  ⟨71, 1408451, 12594⟩,
  ⟨74, -898461, 12716⟩,
  ⟨76, 874817, 12795⟩,
  ⟨77, -1298701, 12834⟩,
  ⟨78, 2420269, 12872⟩,
  ⟨82, -1082695, 13020⟩,
  ⟨84, -1275063, 13091⟩,
  ⟨85, -1202143, 13126⟩,
  ⟨86, -818051, 13160⟩,
  ⟨87, -1149425, 13195⟩,
  ⟨88, -231366, 13228⟩,
  ⟨89, 1123596, 13262⟩,
  ⟨90, -513265, 13295⟩,
  ⟨91, -591276, 13327⟩,
  ⟨92, 991606, 13360⟩,
  ⟨93, -956588, 13392⟩,
  ⟨94, -2127660, 13423⟩,
  ⟨95, -1052632, 13455⟩,
  ⟨97, 924509, 13516⟩,
  ⟨98, 105333, 13546⟩,
  ⟨99, -22880, 13576⟩,
  ⟨101, 990099, 13636⟩,
  ⟨102, 1960784, 13665⟩,
  ⟨103, 378705, 13693⟩,
  ⟨105, 584843, 13750⟩,
  ⟨106, -905357, 13778⟩,
  ⟨110, 517306, 13888⟩,
  ⟨113, -245925, 13967⟩,
  ⟨114, 1359700, 13993⟩,
  ⟨115, -89516, 14019⟩,
  ⟨116, 1094619, 14045⟩,
  ⟨118, -373867, 14095⟩,
  ⟨121, -147526, 14169⟩,
  ⟨122, -354767, 14194⟩,
  ⟨123, -813008, 14218⟩,
  ⟨127, 566396, 14312⟩,
  ⟨128, 42952, 14336⟩,
  ⟨129, -442402, 14358⟩,
  ⟨130, 769231, 14381⟩,
  ⟨131, -142775, 14404⟩,
  ⟨132, -894660, 14426⟩,
  ⟨133, -161402, 14449⟩,
  ⟨134, -463397, 14471⟩,
  ⟨137, 222829, 14536⟩,
  ⟨138, 612808, 14558⟩,
  ⟨140, -640201, 14600⟩,
  ⟨141, -112200, 14621⟩,
  ⟨142, -704225, 14642⟩,
  ⟨143, -67460, 14663⟩,
  ⟨145, -689655, 14704⟩,
  ⟨146, -684932, 14724⟩,
  ⟨149, 671141, 14784⟩,
  ⟨151, 662252, 14824⟩,
  ⟨154, 603383, 14882⟩,
  ⟨156, -509210, 14920⟩,
  ⟨159, -600961, 14976⟩,
  ⟨161, -621118, 15013⟩,
  ⟨162, -27452, 15032⟩,
  ⟨163, 484987, 15050⟩,
  ⟨164, 59318, 15068⟩,
  ⟨166, -13645, 15104⟩,
  ⟨167, 459154, 15121⟩,
  ⟨168, 42293, 15139⟩,
  ⟨169, 137996, 15157⟩,
  ⟨170, 967437, 15174⟩,
  ⟨172, -63344, 15208⟩,
  ⟨174, 890461, 15243⟩,
  ⟨175, 176069, 15260⟩,
  ⟨177, -570992, 15293⟩,
  ⟨178, -273580, 15310⟩,
  ⟨179, -491099, 15326⟩,
  ⟨182, 357281, 15375⟩,
  ⟨183, 230571, 15392⟩,
  ⟨185, -359384, 15424⟩,
  ⟨186, 89157, 15440⟩,
  ⟨188, 705941, 15471⟩,
  ⟨190, 806799, 15503⟩,
  ⟨194, -91469, 15564⟩,
  ⟨196, -54247, 15594⟩,
  ⟨200, -43378, 15654⟩,
  ⟨201, -524865, 15669⟩,
  ⟨203, -272671, 15698⟩,
  ⟨204, -154980, 15713⟩,
  ⟨206, -189353, 15741⟩,
  ⟨207, 94356, 15756⟩,
  ⟨210, -540604, 15798⟩,
  ⟨211, -340912, 15812⟩,
  ⟨213, -58773, 15840⟩,
  ⟨214, -23882, 15854⟩,
  ⟨215, -370418, 15868⟩,
  ⟨216, -20589, 15882⟩,
  ⟨217, -450391, 15895⟩,
  ⟨218, -458716, 15909⟩,
  ⟨221, -349610, 15949⟩,
  ⟨223, 214501, 15976⟩,
  ⟨224, 232885, 15989⟩,
  ⟨226, -319515, 16015⟩,
  ⟨227, 198213, 16028⟩,
  ⟨229, 413969, 16054⟩,
  ⟨230, 502154, 16067⟩,
  ⟨231, 293684, 16080⟩,
  ⟨238, 420168, 16168⟩,
  ⟨241, 9399, 16205⟩,
  ⟨242, 57499, 16217⟩,
  ⟨244, 434180, 16242⟩,
  ⟨245, 3281, 16254⟩,
  ⟨246, 346516, 16266⟩,
  ⟨253, -45802, 16349⟩,
  ⟨254, -603304, 16360⟩,
  ⟨255, 379154, 16372⟩,
  ⟨265, -123060, 16486⟩,
  ⟨269, -44957, 16530⟩,
  ⟨276, -19642, 16606⟩,
  ⟨281, -70809, 16659⟩,
  ⟨282, 38627, 16669⟩,
  ⟨285, 161620, 16701⟩,
  ⟨286, 1709, 16711⟩,
  ⟨289, 19167, 16742⟩,
  ⟨292, 327203, 16772⟩,
  ⟨308, -64626, 16930⟩,
  ⟨309, -177462, 16939⟩,
  ⟨312, -20049, 16968⟩,
  ⟨318, 133836, 17024⟩,
  ⟨319, 44624, 17034⟩,
  ⟨322, 128892, 17061⟩,
  ⟨333, -40882, 17160⟩,
  ⟨334, -229577, 17169⟩,
  ⟨335, -154883, 17178⟩,
  ⟨340, -103496, 17222⟩,
  ⟨341, -59707, 17231⟩,
  ⟨346, -221438, 17274⟩,
  ⟨347, 52115, 17282⟩,
  ⟨349, 188724, 17299⟩,
  ⟨350, 9495, 17308⟩,
  ⟨357, 65917, 17366⟩,
  ⟨359, 12388, 17383⟩,
  ⟨363, 12029, 17415⟩,
  ⟨366, 2970, 17440⟩,
  ⟨367, 153624, 17448⟩,
  ⟨372, 60073, 17488⟩,
  ⟨373, 77753, 17496⟩,
  ⟨382, -47205, 17566⟩,
  ⟨390, -72195, 17627⟩,
  ⟨393, -105882, 17650⟩,
  ⟨406, 50449, 17746⟩,
  ⟨414, 231644, 17804⟩,
  ⟨418, 159058, 17832⟩,
  ⟨419, 71815, 17839⟩,
  ⟨425, 52671, 17881⟩,
  ⟨426, 134972, 17888⟩,
  ⟨428, 11941, 17902⟩,
  ⟨429, 17207, 17909⟩,
  ⟨430, 163610, 17916⟩,
  ⟨434, 204589, 17943⟩,
  ⟨435, 165032, 17950⟩,
  ⟨456, -70267, 18089⟩,
  ⟨460, -338267, 18115⟩,
  ⟨461, -144175, 18121⟩,
  ⟨464, -39241, 18141⟩,
  ⟨470, 32428, 18179⟩,
  ⟨473, 15078, 18197⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
def gs : List Gate := [(30, 100), (156, 100), (364, 100), (489, 41711000), (490, 11126500), (493, 6190100), (502, 7927500), (515, 33897300), (517, 41322400), (630, 300), (926, 79091000), (1547, 20154900), (1718, 600), (1966, 5928800), (2126, 500), (2306, 100), (2602, 7895900), (2603, 30527600), (2606, 33919200), (2607, 2265100), (2608, 79052900), (2646, 100), (2998, 200), (6520, 100), (13440, 400), (16200, 7057400160)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem weight_spec : ws.all (fun w => decide (0 < w.scale ∧ w.scale ≤ 1048576 ∧
    2^w.exponent ≤ w.scale^2048 ∧ w.scale^2048 ≤ 2^(w.exponent+1))) := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem gate_spec : gs.all (fun g => decide (0 < g.1 ∧ g.1 ≤ 16200)) := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem density_zero : (ws.map Term.index).sum = 0 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem weight_sum : (ws.map (fun w => |w.weight|)).sum ≤ 15787277038 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem score_eq : (ws.map Term.score).sum = -152850448731 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem full_cap : kernelCap ws ≤ ((gs.map Prod.snd).sum : ℕ) := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem cost_bound : (7/5 : ℚ)*(gs.map (fun g => (g.2:ℚ)/(g.1:ℚ))).sum ≤ 1229428 := by decide +kernel
end NoeDyadic.Upper

namespace NoeDyadic.Packing
private abbrev B : ℤ := 1125899906842624

def pack (f : ℕ → ℤ) (a : ℕ) : ℕ → ℤ
  | 0 => 0
  | k+1 => pack f a k + B^k*f (a+k)

theorem pack_congr {f g : ℕ → ℤ} {a k : ℕ} (h : ∀ j < k, f (a+j) = g (a+j)) :
    pack f a k = pack g a k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pack,pack,ih (fun j hj => h j (by omega)),h k (by omega)]

theorem pack_append (f : ℕ → ℤ) (a k j : ℕ) :
    pack f a (k+j) = pack f a k + B^k*pack f (a+k) j := by
  induction j with
  | zero => simp [pack]
  | succ j ih =>
    rw [Nat.add_succ,pack,ih,pack,pow_add,Nat.add_assoc]; ring

theorem pack_linear (f g : ℕ → ℤ) (c : ℤ) (a k : ℕ) :
    pack (fun i => c*f i + g i) a k = c*pack f a k + pack g a k := by
  induction k with
  | zero => simp [pack]
  | succ k ih => rw [pack,pack,pack,ih]; ring

def geom (n : ℕ) : ℤ := (B^n - 1)/(B-1)

theorem geom_mul (n : ℕ) : geom n * (B-1) = B^n-1 := by
  have dvd : B-1 ∣ B^n-1 := by
    induction n with
    | zero => simp
    | succ k ih =>
      have he : B^(k+1)-1 = (B^k-1)*B + (B-1) := by rw [pow_succ]; ring
      rw [he]; exact Int.dvd_add (dvd_mul_of_dvd_left ih _) (dvd_refl _)
  exact Int.ediv_mul_cancel dvd

theorem pack_constant (a k : ℕ) (v : ℤ) : pack (fun _ => v) a k = geom k*v := by
  induction k with
  | zero => simp [pack,geom]
  | succ k ih =>
    have step : geom (k+1) = geom k + B^k := by
      have h := geom_mul k; have l := geom_mul (k+1)
      rw [pow_succ] at l
      linarith
    rw [pack,ih,step]; ring

def floors (s a k : ℕ) : ℕ → ℤ
  | 0 => 0
  | fuel+1 =>
    if k=0 then 0 else
    let take := min k (s-a%s)
    geom take*(a/s:ℕ) + B^take * floors s (a+take) (k-take) fuel

theorem floors_eq (s : ℕ) (hs : 0 < s) (a k fuel : ℕ) (hk : k≤ fuel) :
    floors s a k fuel = pack (fun j => (j/s:ℕ)) a k := by
  induction fuel generalizing a k with
  | zero =>
    have he : k=0 := by omega
    subst k; rfl
  | succ fuel ih =>
    by_cases zero : k=0
    · subst k; simp [floors,pack]
    let t := min k (s-a%s)
    have hmod := Nat.mod_lt a hs
    have pos : 0 < t := by dsimp [t]; omega
    have le : t ≤ k := min_le_left .. 
    have bd : t ≤ s-a%s := min_le_right ..
    have const : pack (fun j => (j/s:ℕ)) a t = pack (fun _ => (a/s:ℕ)) a t := by
      apply pack_congr
      intro j hj
      congr 1
      have h := Nat.mod_add_div a s
      have he : a+j = (a%s+j)+s*(a/s) := by omega
      rw [he,Nat.add_mul_div_left _ _ hs,Nat.div_eq_of_lt (by omega),zero_add]
    rw [floors,if_neg zero]
    change geom t * (a/s:ℕ) + B^t*floors s (a+t) (k-t) fuel = _
    rw [ih _ _ (by omega)]
    conv_rhs => rw [show k=t+(k-t) by omega,pack_append,const,pack_constant]

end NoeDyadic.Packing

namespace NoeDyadic.Packing
private abbrev radix : ℤ := 1125899906842624

theorem pack_plus (f g : ℕ → ℤ) (a k : ℕ) :
    pack (fun i => f i + g i) a k = pack f a k + pack g a k := by
  simpa only [one_mul] using pack_linear f g 1 a k

def step (h : ℕ) (v : ℤ) (r : ℕ) : ℤ := if h≤ r then v else 0
def staircase (h : ℕ) (v : ℤ) (a k : ℕ) :=
  let t := min k (h-a)
  radix^t * geom (k-t) * v

theorem staircase_eq (h : ℕ) (v : ℤ) (a k : ℕ) :
    staircase h v a k = pack (step h v) a k := by
  let t := min k (h-a)
  have le : t≤ k := min_le_left .. 
  have bd : t≤ h-a := min_le_right ..
  have early : pack (step h v) a t = 0 := by
    calc
      _ = pack (fun _ => 0) a t := pack_congr (fun j hj => by simp [step,show ¬h≤ a+j by omega])
      _ = _ := by rw [pack_constant,mul_zero]
  have rest : pack (step h v) (a+t) (k-t) = geom (k-t)*v := by
    calc
      _ = pack (fun _ => v) (a+t) (k-t) := pack_congr (fun j hj => by
        have hmin : h ≤ a+t := by dsimp [t] at *; omega
        simp [step,show h ≤ a+t+j by omega])
      _ = _ := pack_constant .. 
  conv_rhs => rw [show k=t+(k-t) by omega,pack_append,early,zero_add,rest]
  unfold staircase; change _ = radix^t*(geom (k-t)*v); ring

def packedWeights (a k : ℕ) : List Term → ℤ
  | [] => 0
  | w::ws => w.weight * floors w.scale a k k + packedWeights a k ws

theorem weights_eq (a k : ℕ) (ws : List Term) (valid : ∀ w ∈ ws, 0 < w.scale) :
    packedWeights a k ws = pack (kernel ws) a k := by
  induction ws with
  | nil => change 0 = pack (fun _ => 0) a k; rw [pack_constant,mul_zero]
  | cons w t ih =>
    have eq : kernel (w::t) = fun r => w.weight*((r/w.scale:ℕ):ℤ) + kernel t r := by
      funext r; simp [kernel]
    rw [eq,pack_linear,packedWeights,floors_eq _ (valid w (by simp)) _ _ _ le_rfl,
      ih (fun z hz => valid z (by simp [hz]))]

def packedGates (a k : ℕ) : List Gate → ℤ
  | [] => 0
  | g::gs => staircase g.1 g.2 a k + packedGates a k gs

theorem gates_eq (a k : ℕ) (gs : List Gate) : packedGates a k gs = pack (budget gs) a k := by
  induction gs with
  | nil => change 0 = pack (fun _ => 0) a k; rw [pack_constant,mul_zero]
  | cons g t ih =>
    have eq : budget (g::t) = fun r => step g.1 g.2 r + budget t r := by funext r; simp [budget,step]
    rw [eq,pack_plus,packedGates,staircase_eq,ih]

def slack (ws : List Term) (gs : List Gate) (u : ℤ) (r : ℕ) := wanted u r + budget gs r - kernel ws r

def packedSlack (ws : List Term) (gs : List Gate) (u : ℤ) (a k : ℕ) :=
  staircase 1 u a k + staircase 2 (-u) a k + packedGates a k gs - packedWeights a k ws

theorem slack_eq (ws : List Term) (gs : List Gate) (u : ℤ) (a k : ℕ)
    (valid : ∀ w ∈ ws, 0 < w.scale) : packedSlack ws gs u a k = pack (slack ws gs u) a k := by
  have eq : slack ws gs u = fun r => (-1)*kernel ws r + ((step 1 u r+step 2 (-u) r)+budget gs r) := by
    funext r; unfold slack wanted step
    by_cases h : r=0
    · simp [h]; ring
    by_cases h1 : r=1
    · simp [h1]; ring
    simp [h1,show 1≤ r by omega, show 2≤ r by omega]; ring
  rw [eq,pack_linear,pack_plus,pack_plus,packedSlack,staircase_eq,staircase_eq,gates_eq,weights_eq _ _ _ valid]
  ring

def fits (v : ℤ) : ℕ → Bool
  | 0 => true
  | k+1 => decide (v%radix < radix/2) && fits (v/radix) k

theorem fits_sound (f : ℕ → ℤ) (a k : ℕ)
    (bound : ∀ j < k, -radix/2 < f (a+j) ∧ f (a+j) < radix/2)
    (ok : fits (pack f a k) k) : ∀ j < k, 0≤ f (a+j) := by
  induction k generalizing a with
  | zero => omega
  | succ k ih =>
    have eq : pack f a (k+1) = f a + radix * pack f (a+1) k := by
      rw [show k+1=1+k by omega,pack_append]; simp [pack]
    rw [eq] at ok
    obtain ⟨low,tail⟩ := Bool.and_eq_true_iff.mp ok
    have low' := of_decide_eq_true low
    change (f a + radix*pack f (a+1) k)%radix < radix/2 at low'
    rw [Int.add_mul_emod_self_left] at low'
    have hb := bound 0 (Nat.zero_lt_succ _)
    simp only [Nat.add_zero] at hb
    have nf : 0 ≤ f a := by
      dsimp [radix] at hb low'
      omega
    have hi : f a < radix := by dsimp [radix] at hb ⊢; omega
    have quotient : (f a + radix*pack f (a+1) k)/radix = pack f (a+1) k := by
      rw [Int.add_mul_ediv_left _ _ (by decide : radix≠0),Int.ediv_eq_zero_of_lt nf hi,zero_add]
    change fits ((f a + radix*pack f (a+1) k)/radix) k at tail
    rw [quotient] at tail
    have next := ih (a+1) (fun j hj => by
      simpa only [Nat.add_assoc,Nat.add_comm 1 j] using bound (j+1) (by omega)) tail
    intro j hj
    cases j with
    | zero => simpa using nf
    | succ j => simpa only [Nat.add_assoc,Nat.add_comm 1 j] using next j (by omega)

end NoeDyadic.Packing

namespace NoeDyadic.Packing
private abbrev rangeRadix : ℤ := 1125899906842624

def weightSize (ws : List Term) : ℤ := (ws.map fun w => |w.weight|).sum
def gateSize (gs : List Gate) : ℤ := (gs.map fun g => (g.2:ℤ)).sum

theorem kernel_bound (ws : List Term) (r : ℕ) : |kernel ws r| ≤ weightSize ws*r := by
  induction ws with
  | nil => simp [kernel,weightSize]
  | cons w t ih =>
    have h : ((r/w.scale : ℕ):ℤ) ≤ r := by exact_mod_cast Nat.div_le_self r w.scale
    have nonneg : 0 ≤ ((r/w.scale:ℕ):ℤ) := by positivity
    simp only [kernel,weightSize,List.map_cons,List.sum_cons,add_mul] at *
    calc
      _ ≤ |w.weight * ((r/w.scale:ℕ):ℤ)| + _ := abs_add_le .. 
      _ ≤ _ := by rw [abs_mul,abs_of_nonneg nonneg]; exact add_le_add (mul_le_mul_of_nonneg_left h (abs_nonneg _)) ih

theorem gate_bound (gs : List Gate) (r : ℕ) : |budget gs r| ≤ gateSize gs := by
  induction gs with
  | nil => simp [budget,gateSize]
  | cons g t ih =>
    simp only [budget,gateSize,List.map_cons,List.sum_cons] at *
    apply (abs_add_le ..).trans
    apply add_le_add _ ih
    split <;> simp

theorem slack_bound (ws : List Term) (gs : List Gate) (u : ℤ) (r cap : ℕ) (hc : r≤ cap) :
    |slack ws gs u r| ≤ |u|+gateSize gs+weightSize ws*cap := by
  have wu : |wanted u r| ≤ |u| := by unfold wanted; split <;> simp
  have h := (abs_add_le (wanted u r) (budget gs r)).trans (add_le_add wu (gate_bound gs r))
  have nw : 0 ≤ weightSize ws := by
    unfold weightSize; apply List.sum_nonneg; intro z hz
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz; exact abs_nonneg _
  have hc' : (r:ℤ) ≤ cap := by exact_mod_cast hc
  have bound := (kernel_bound ws r).trans (mul_le_mul_of_nonneg_left hc' nw)
  unfold slack
  rw [sub_eq_add_neg]
  simpa only [abs_neg] using (abs_add_le (wanted u r + budget gs r) (-kernel ws r)).trans (by simpa using add_le_add h bound)

theorem packed_range {ws : List Term} {gs : List Gate} {u : ℤ} {cap a len r : ℕ}
    (scales : ∀ w ∈ ws, 0 < w.scale)
    (bound : |u|+gateSize gs+weightSize ws*cap < rangeRadix/2)
    (up : a+len ≤ cap) (ok : fits (packedSlack ws gs u a len) len)
    (lo : a≤ r) (hi : r < a+len) : kernel ws r ≤ wanted u r + budget gs r := by
  rw [slack_eq _ _ _ _ _ scales] at ok
  have b (j : ℕ) (hj : j < len) : -rangeRadix/2 < slack ws gs u (a+j) ∧ slack ws gs u (a+j) < rangeRadix/2 := by
    have z := (slack_bound ws gs u (a+j) cap (by omega)).trans_lt bound
    have h := abs_lt.mp z
    constructor
    · exact h.1
    · exact h.2
  have s := fits_sound (slack ws gs u) a len b ok (r-a) (by omega)
  rw [show a+(r-a)=r by omega] at s
  change 0 ≤ wanted u r + budget gs r - kernel ws r at s
  omega

end NoeDyadic.Packing

namespace NoeDyadic.Lower
open Packing
private theorem scalesValid : ∀ w ∈ ws, 0 < w.scale := fun w hw =>
  (of_decide_eq_true (List.all_eq_true.mp weight_spec w hw)).1
set_option maxRecDepth 8192 in
private theorem digitBound : |(100000000:ℤ)| + gateSize gs + weightSize ws * 16200 < 1125899906842624/2 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_0 : fits (packedSlack ws gs (100000000) 0 253) 253 := by decide +kernel
private theorem range_0_253 {r : ℕ} (h1 : 0≤ r) (h2 : r<253) : kernel ws r ≤ wanted (100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_0 h1 h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_253 : fits (packedSlack ws gs (100000000) 253 253) 253 := by decide +kernel
private theorem range_253_506 {r : ℕ} (h1 : 253≤ r) (h2 : r<506) : kernel ws r ≤ wanted (100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_253 h1 h2
private theorem range_0_506 {r : ℕ} (h1 : 0≤ r) (h2 : r<506) : kernel ws r ≤ wanted (100000000) r + budget gs r := by
  by_cases mid : r<253
  · exact range_0_253 h1 mid
  · exact range_253_506 (by omega) h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_506 : fits (packedSlack ws gs (100000000) 506 253) 253 := by decide +kernel
private theorem range_506_759 {r : ℕ} (h1 : 506≤ r) (h2 : r<759) : kernel ws r ≤ wanted (100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_506 h1 h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_759 : fits (packedSlack ws gs (100000000) 759 253) 253 := by decide +kernel
private theorem range_759_1012 {r : ℕ} (h1 : 759≤ r) (h2 : r<1012) : kernel ws r ≤ wanted (100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_759 h1 h2
private theorem range_506_1012 {r : ℕ} (h1 : 506≤ r) (h2 : r<1012) : kernel ws r ≤ wanted (100000000) r + budget gs r := by
  by_cases mid : r<759
  · exact range_506_759 h1 mid
  · exact range_759_1012 (by omega) h2
private theorem range_0_1012 {r : ℕ} (h1 : 0≤ r) (h2 : r<1012) : kernel ws r ≤ wanted (100000000) r + budget gs r := by
  by_cases mid : r<506
  · exact range_0_506 h1 mid
  · exact range_506_1012 (by omega) h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_1012 : fits (packedSlack ws gs (100000000) 1012 253) 253 := by decide +kernel
private theorem range_1012_1265 {r : ℕ} (h1 : 1012≤ r) (h2 : r<1265) : kernel ws r ≤ wanted (100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_1012 h1 h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_1265 : fits (packedSlack ws gs (100000000) 1265 253) 253 := by decide +kernel
private theorem range_1265_1518 {r : ℕ} (h1 : 1265≤ r) (h2 : r<1518) : kernel ws r ≤ wanted (100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_1265 h1 h2
private theorem range_1012_1518 {r : ℕ} (h1 : 1012≤ r) (h2 : r<1518) : kernel ws r ≤ wanted (100000000) r + budget gs r := by
  by_cases mid : r<1265
  · exact range_1012_1265 h1 mid
  · exact range_1265_1518 (by omega) h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_1518 : fits (packedSlack ws gs (100000000) 1518 253) 253 := by decide +kernel
private theorem range_1518_1771 {r : ℕ} (h1 : 1518≤ r) (h2 : r<1771) : kernel ws r ≤ wanted (100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_1518 h1 h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_1771 : fits (packedSlack ws gs (100000000) 1771 254) 254 := by decide +kernel
private theorem range_1771_2025 {r : ℕ} (h1 : 1771≤ r) (h2 : r<2025) : kernel ws r ≤ wanted (100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_1771 h1 h2
private theorem range_1518_2025 {r : ℕ} (h1 : 1518≤ r) (h2 : r<2025) : kernel ws r ≤ wanted (100000000) r + budget gs r := by
  by_cases mid : r<1771
  · exact range_1518_1771 h1 mid
  · exact range_1771_2025 (by omega) h2
private theorem range_1012_2025 {r : ℕ} (h1 : 1012≤ r) (h2 : r<2025) : kernel ws r ≤ wanted (100000000) r + budget gs r := by
  by_cases mid : r<1518
  · exact range_1012_1518 h1 mid
  · exact range_1518_2025 (by omega) h2
private theorem range_0_2025 {r : ℕ} (h1 : 0≤ r) (h2 : r<2025) : kernel ws r ≤ wanted (100000000) r + budget gs r := by
  by_cases mid : r<1012
  · exact range_0_1012 h1 mid
  · exact range_1012_2025 (by omega) h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_2025 : fits (packedSlack ws gs (100000000) 2025 253) 253 := by decide +kernel
private theorem range_2025_2278 {r : ℕ} (h1 : 2025≤ r) (h2 : r<2278) : kernel ws r ≤ wanted (100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_2025 h1 h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_2278 : fits (packedSlack ws gs (100000000) 2278 253) 253 := by decide +kernel
private theorem range_2278_2531 {r : ℕ} (h1 : 2278≤ r) (h2 : r<2531) : kernel ws r ≤ wanted (100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_2278 h1 h2
private theorem range_2025_2531 {r : ℕ} (h1 : 2025≤ r) (h2 : r<2531) : kernel ws r ≤ wanted (100000000) r + budget gs r := by
  by_cases mid : r<2278
  · exact range_2025_2278 h1 mid
  · exact range_2278_2531 (by omega) h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_2531 : fits (packedSlack ws gs (100000000) 2531 253) 253 := by decide +kernel
private theorem range_2531_2784 {r : ℕ} (h1 : 2531≤ r) (h2 : r<2784) : kernel ws r ≤ wanted (100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_2531 h1 h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_2784 : fits (packedSlack ws gs (100000000) 2784 253) 253 := by decide +kernel
private theorem range_2784_3037 {r : ℕ} (h1 : 2784≤ r) (h2 : r<3037) : kernel ws r ≤ wanted (100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_2784 h1 h2
private theorem range_2531_3037 {r : ℕ} (h1 : 2531≤ r) (h2 : r<3037) : kernel ws r ≤ wanted (100000000) r + budget gs r := by
  by_cases mid : r<2784
  · exact range_2531_2784 h1 mid
  · exact range_2784_3037 (by omega) h2
private theorem range_2025_3037 {r : ℕ} (h1 : 2025≤ r) (h2 : r<3037) : kernel ws r ≤ wanted (100000000) r + budget gs r := by
  by_cases mid : r<2531
  · exact range_2025_2531 h1 mid
  · exact range_2531_3037 (by omega) h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_3037 : fits (packedSlack ws gs (100000000) 3037 253) 253 := by decide +kernel
private theorem range_3037_3290 {r : ℕ} (h1 : 3037≤ r) (h2 : r<3290) : kernel ws r ≤ wanted (100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_3037 h1 h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_3290 : fits (packedSlack ws gs (100000000) 3290 253) 253 := by decide +kernel
private theorem range_3290_3543 {r : ℕ} (h1 : 3290≤ r) (h2 : r<3543) : kernel ws r ≤ wanted (100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_3290 h1 h2
private theorem range_3037_3543 {r : ℕ} (h1 : 3037≤ r) (h2 : r<3543) : kernel ws r ≤ wanted (100000000) r + budget gs r := by
  by_cases mid : r<3290
  · exact range_3037_3290 h1 mid
  · exact range_3290_3543 (by omega) h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_3543 : fits (packedSlack ws gs (100000000) 3543 253) 253 := by decide +kernel
private theorem range_3543_3796 {r : ℕ} (h1 : 3543≤ r) (h2 : r<3796) : kernel ws r ≤ wanted (100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_3543 h1 h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_3796 : fits (packedSlack ws gs (100000000) 3796 254) 254 := by decide +kernel
private theorem range_3796_4050 {r : ℕ} (h1 : 3796≤ r) (h2 : r<4050) : kernel ws r ≤ wanted (100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_3796 h1 h2
private theorem range_3543_4050 {r : ℕ} (h1 : 3543≤ r) (h2 : r<4050) : kernel ws r ≤ wanted (100000000) r + budget gs r := by
  by_cases mid : r<3796
  · exact range_3543_3796 h1 mid
  · exact range_3796_4050 (by omega) h2
private theorem range_3037_4050 {r : ℕ} (h1 : 3037≤ r) (h2 : r<4050) : kernel ws r ≤ wanted (100000000) r + budget gs r := by
  by_cases mid : r<3543
  · exact range_3037_3543 h1 mid
  · exact range_3543_4050 (by omega) h2
private theorem range_2025_4050 {r : ℕ} (h1 : 2025≤ r) (h2 : r<4050) : kernel ws r ≤ wanted (100000000) r + budget gs r := by
  by_cases mid : r<3037
  · exact range_2025_3037 h1 mid
  · exact range_3037_4050 (by omega) h2
private theorem range_0_4050 {r : ℕ} (h1 : 0≤ r) (h2 : r<4050) : kernel ws r ≤ wanted (100000000) r + budget gs r := by
  by_cases mid : r<2025
  · exact range_0_2025 h1 mid
  · exact range_2025_4050 (by omega) h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_4050 : fits (packedSlack ws gs (100000000) 4050 253) 253 := by decide +kernel
private theorem range_4050_4303 {r : ℕ} (h1 : 4050≤ r) (h2 : r<4303) : kernel ws r ≤ wanted (100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_4050 h1 h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_4303 : fits (packedSlack ws gs (100000000) 4303 253) 253 := by decide +kernel
private theorem range_4303_4556 {r : ℕ} (h1 : 4303≤ r) (h2 : r<4556) : kernel ws r ≤ wanted (100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_4303 h1 h2
private theorem range_4050_4556 {r : ℕ} (h1 : 4050≤ r) (h2 : r<4556) : kernel ws r ≤ wanted (100000000) r + budget gs r := by
  by_cases mid : r<4303
  · exact range_4050_4303 h1 mid
  · exact range_4303_4556 (by omega) h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_4556 : fits (packedSlack ws gs (100000000) 4556 253) 253 := by decide +kernel
private theorem range_4556_4809 {r : ℕ} (h1 : 4556≤ r) (h2 : r<4809) : kernel ws r ≤ wanted (100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_4556 h1 h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_4809 : fits (packedSlack ws gs (100000000) 4809 253) 253 := by decide +kernel
private theorem range_4809_5062 {r : ℕ} (h1 : 4809≤ r) (h2 : r<5062) : kernel ws r ≤ wanted (100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_4809 h1 h2
private theorem range_4556_5062 {r : ℕ} (h1 : 4556≤ r) (h2 : r<5062) : kernel ws r ≤ wanted (100000000) r + budget gs r := by
  by_cases mid : r<4809
  · exact range_4556_4809 h1 mid
  · exact range_4809_5062 (by omega) h2
private theorem range_4050_5062 {r : ℕ} (h1 : 4050≤ r) (h2 : r<5062) : kernel ws r ≤ wanted (100000000) r + budget gs r := by
  by_cases mid : r<4556
  · exact range_4050_4556 h1 mid
  · exact range_4556_5062 (by omega) h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_5062 : fits (packedSlack ws gs (100000000) 5062 253) 253 := by decide +kernel
private theorem range_5062_5315 {r : ℕ} (h1 : 5062≤ r) (h2 : r<5315) : kernel ws r ≤ wanted (100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_5062 h1 h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_5315 : fits (packedSlack ws gs (100000000) 5315 253) 253 := by decide +kernel
private theorem range_5315_5568 {r : ℕ} (h1 : 5315≤ r) (h2 : r<5568) : kernel ws r ≤ wanted (100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_5315 h1 h2
private theorem range_5062_5568 {r : ℕ} (h1 : 5062≤ r) (h2 : r<5568) : kernel ws r ≤ wanted (100000000) r + budget gs r := by
  by_cases mid : r<5315
  · exact range_5062_5315 h1 mid
  · exact range_5315_5568 (by omega) h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_5568 : fits (packedSlack ws gs (100000000) 5568 253) 253 := by decide +kernel
private theorem range_5568_5821 {r : ℕ} (h1 : 5568≤ r) (h2 : r<5821) : kernel ws r ≤ wanted (100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_5568 h1 h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_5821 : fits (packedSlack ws gs (100000000) 5821 254) 254 := by decide +kernel
private theorem range_5821_6075 {r : ℕ} (h1 : 5821≤ r) (h2 : r<6075) : kernel ws r ≤ wanted (100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_5821 h1 h2
private theorem range_5568_6075 {r : ℕ} (h1 : 5568≤ r) (h2 : r<6075) : kernel ws r ≤ wanted (100000000) r + budget gs r := by
  by_cases mid : r<5821
  · exact range_5568_5821 h1 mid
  · exact range_5821_6075 (by omega) h2
private theorem range_5062_6075 {r : ℕ} (h1 : 5062≤ r) (h2 : r<6075) : kernel ws r ≤ wanted (100000000) r + budget gs r := by
  by_cases mid : r<5568
  · exact range_5062_5568 h1 mid
  · exact range_5568_6075 (by omega) h2
private theorem range_4050_6075 {r : ℕ} (h1 : 4050≤ r) (h2 : r<6075) : kernel ws r ≤ wanted (100000000) r + budget gs r := by
  by_cases mid : r<5062
  · exact range_4050_5062 h1 mid
  · exact range_5062_6075 (by omega) h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_6075 : fits (packedSlack ws gs (100000000) 6075 253) 253 := by decide +kernel
private theorem range_6075_6328 {r : ℕ} (h1 : 6075≤ r) (h2 : r<6328) : kernel ws r ≤ wanted (100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_6075 h1 h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_6328 : fits (packedSlack ws gs (100000000) 6328 253) 253 := by decide +kernel
private theorem range_6328_6581 {r : ℕ} (h1 : 6328≤ r) (h2 : r<6581) : kernel ws r ≤ wanted (100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_6328 h1 h2
private theorem range_6075_6581 {r : ℕ} (h1 : 6075≤ r) (h2 : r<6581) : kernel ws r ≤ wanted (100000000) r + budget gs r := by
  by_cases mid : r<6328
  · exact range_6075_6328 h1 mid
  · exact range_6328_6581 (by omega) h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_6581 : fits (packedSlack ws gs (100000000) 6581 253) 253 := by decide +kernel
private theorem range_6581_6834 {r : ℕ} (h1 : 6581≤ r) (h2 : r<6834) : kernel ws r ≤ wanted (100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_6581 h1 h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_6834 : fits (packedSlack ws gs (100000000) 6834 253) 253 := by decide +kernel
private theorem range_6834_7087 {r : ℕ} (h1 : 6834≤ r) (h2 : r<7087) : kernel ws r ≤ wanted (100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_6834 h1 h2
private theorem range_6581_7087 {r : ℕ} (h1 : 6581≤ r) (h2 : r<7087) : kernel ws r ≤ wanted (100000000) r + budget gs r := by
  by_cases mid : r<6834
  · exact range_6581_6834 h1 mid
  · exact range_6834_7087 (by omega) h2
private theorem range_6075_7087 {r : ℕ} (h1 : 6075≤ r) (h2 : r<7087) : kernel ws r ≤ wanted (100000000) r + budget gs r := by
  by_cases mid : r<6581
  · exact range_6075_6581 h1 mid
  · exact range_6581_7087 (by omega) h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_7087 : fits (packedSlack ws gs (100000000) 7087 253) 253 := by decide +kernel
private theorem range_7087_7340 {r : ℕ} (h1 : 7087≤ r) (h2 : r<7340) : kernel ws r ≤ wanted (100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_7087 h1 h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_7340 : fits (packedSlack ws gs (100000000) 7340 253) 253 := by decide +kernel
private theorem range_7340_7593 {r : ℕ} (h1 : 7340≤ r) (h2 : r<7593) : kernel ws r ≤ wanted (100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_7340 h1 h2
private theorem range_7087_7593 {r : ℕ} (h1 : 7087≤ r) (h2 : r<7593) : kernel ws r ≤ wanted (100000000) r + budget gs r := by
  by_cases mid : r<7340
  · exact range_7087_7340 h1 mid
  · exact range_7340_7593 (by omega) h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_7593 : fits (packedSlack ws gs (100000000) 7593 253) 253 := by decide +kernel
private theorem range_7593_7846 {r : ℕ} (h1 : 7593≤ r) (h2 : r<7846) : kernel ws r ≤ wanted (100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_7593 h1 h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_7846 : fits (packedSlack ws gs (100000000) 7846 254) 254 := by decide +kernel
private theorem range_7846_8100 {r : ℕ} (h1 : 7846≤ r) (h2 : r<8100) : kernel ws r ≤ wanted (100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_7846 h1 h2
private theorem range_7593_8100 {r : ℕ} (h1 : 7593≤ r) (h2 : r<8100) : kernel ws r ≤ wanted (100000000) r + budget gs r := by
  by_cases mid : r<7846
  · exact range_7593_7846 h1 mid
  · exact range_7846_8100 (by omega) h2
private theorem range_7087_8100 {r : ℕ} (h1 : 7087≤ r) (h2 : r<8100) : kernel ws r ≤ wanted (100000000) r + budget gs r := by
  by_cases mid : r<7593
  · exact range_7087_7593 h1 mid
  · exact range_7593_8100 (by omega) h2
private theorem range_6075_8100 {r : ℕ} (h1 : 6075≤ r) (h2 : r<8100) : kernel ws r ≤ wanted (100000000) r + budget gs r := by
  by_cases mid : r<7087
  · exact range_6075_7087 h1 mid
  · exact range_7087_8100 (by omega) h2
private theorem range_4050_8100 {r : ℕ} (h1 : 4050≤ r) (h2 : r<8100) : kernel ws r ≤ wanted (100000000) r + budget gs r := by
  by_cases mid : r<6075
  · exact range_4050_6075 h1 mid
  · exact range_6075_8100 (by omega) h2
private theorem range_0_8100 {r : ℕ} (h1 : 0≤ r) (h2 : r<8100) : kernel ws r ≤ wanted (100000000) r + budget gs r := by
  by_cases mid : r<4050
  · exact range_0_4050 h1 mid
  · exact range_4050_8100 (by omega) h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_8100 : fits (packedSlack ws gs (100000000) 8100 253) 253 := by decide +kernel
private theorem range_8100_8353 {r : ℕ} (h1 : 8100≤ r) (h2 : r<8353) : kernel ws r ≤ wanted (100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_8100 h1 h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_8353 : fits (packedSlack ws gs (100000000) 8353 253) 253 := by decide +kernel
private theorem range_8353_8606 {r : ℕ} (h1 : 8353≤ r) (h2 : r<8606) : kernel ws r ≤ wanted (100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_8353 h1 h2
private theorem range_8100_8606 {r : ℕ} (h1 : 8100≤ r) (h2 : r<8606) : kernel ws r ≤ wanted (100000000) r + budget gs r := by
  by_cases mid : r<8353
  · exact range_8100_8353 h1 mid
  · exact range_8353_8606 (by omega) h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_8606 : fits (packedSlack ws gs (100000000) 8606 253) 253 := by decide +kernel
private theorem range_8606_8859 {r : ℕ} (h1 : 8606≤ r) (h2 : r<8859) : kernel ws r ≤ wanted (100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_8606 h1 h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_8859 : fits (packedSlack ws gs (100000000) 8859 253) 253 := by decide +kernel
private theorem range_8859_9112 {r : ℕ} (h1 : 8859≤ r) (h2 : r<9112) : kernel ws r ≤ wanted (100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_8859 h1 h2
private theorem range_8606_9112 {r : ℕ} (h1 : 8606≤ r) (h2 : r<9112) : kernel ws r ≤ wanted (100000000) r + budget gs r := by
  by_cases mid : r<8859
  · exact range_8606_8859 h1 mid
  · exact range_8859_9112 (by omega) h2
private theorem range_8100_9112 {r : ℕ} (h1 : 8100≤ r) (h2 : r<9112) : kernel ws r ≤ wanted (100000000) r + budget gs r := by
  by_cases mid : r<8606
  · exact range_8100_8606 h1 mid
  · exact range_8606_9112 (by omega) h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_9112 : fits (packedSlack ws gs (100000000) 9112 253) 253 := by decide +kernel
private theorem range_9112_9365 {r : ℕ} (h1 : 9112≤ r) (h2 : r<9365) : kernel ws r ≤ wanted (100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_9112 h1 h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_9365 : fits (packedSlack ws gs (100000000) 9365 253) 253 := by decide +kernel
private theorem range_9365_9618 {r : ℕ} (h1 : 9365≤ r) (h2 : r<9618) : kernel ws r ≤ wanted (100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_9365 h1 h2
private theorem range_9112_9618 {r : ℕ} (h1 : 9112≤ r) (h2 : r<9618) : kernel ws r ≤ wanted (100000000) r + budget gs r := by
  by_cases mid : r<9365
  · exact range_9112_9365 h1 mid
  · exact range_9365_9618 (by omega) h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_9618 : fits (packedSlack ws gs (100000000) 9618 253) 253 := by decide +kernel
private theorem range_9618_9871 {r : ℕ} (h1 : 9618≤ r) (h2 : r<9871) : kernel ws r ≤ wanted (100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_9618 h1 h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_9871 : fits (packedSlack ws gs (100000000) 9871 254) 254 := by decide +kernel
private theorem range_9871_10125 {r : ℕ} (h1 : 9871≤ r) (h2 : r<10125) : kernel ws r ≤ wanted (100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_9871 h1 h2
private theorem range_9618_10125 {r : ℕ} (h1 : 9618≤ r) (h2 : r<10125) : kernel ws r ≤ wanted (100000000) r + budget gs r := by
  by_cases mid : r<9871
  · exact range_9618_9871 h1 mid
  · exact range_9871_10125 (by omega) h2
private theorem range_9112_10125 {r : ℕ} (h1 : 9112≤ r) (h2 : r<10125) : kernel ws r ≤ wanted (100000000) r + budget gs r := by
  by_cases mid : r<9618
  · exact range_9112_9618 h1 mid
  · exact range_9618_10125 (by omega) h2
private theorem range_8100_10125 {r : ℕ} (h1 : 8100≤ r) (h2 : r<10125) : kernel ws r ≤ wanted (100000000) r + budget gs r := by
  by_cases mid : r<9112
  · exact range_8100_9112 h1 mid
  · exact range_9112_10125 (by omega) h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_10125 : fits (packedSlack ws gs (100000000) 10125 253) 253 := by decide +kernel
private theorem range_10125_10378 {r : ℕ} (h1 : 10125≤ r) (h2 : r<10378) : kernel ws r ≤ wanted (100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_10125 h1 h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_10378 : fits (packedSlack ws gs (100000000) 10378 253) 253 := by decide +kernel
private theorem range_10378_10631 {r : ℕ} (h1 : 10378≤ r) (h2 : r<10631) : kernel ws r ≤ wanted (100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_10378 h1 h2
private theorem range_10125_10631 {r : ℕ} (h1 : 10125≤ r) (h2 : r<10631) : kernel ws r ≤ wanted (100000000) r + budget gs r := by
  by_cases mid : r<10378
  · exact range_10125_10378 h1 mid
  · exact range_10378_10631 (by omega) h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_10631 : fits (packedSlack ws gs (100000000) 10631 253) 253 := by decide +kernel
private theorem range_10631_10884 {r : ℕ} (h1 : 10631≤ r) (h2 : r<10884) : kernel ws r ≤ wanted (100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_10631 h1 h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_10884 : fits (packedSlack ws gs (100000000) 10884 253) 253 := by decide +kernel
private theorem range_10884_11137 {r : ℕ} (h1 : 10884≤ r) (h2 : r<11137) : kernel ws r ≤ wanted (100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_10884 h1 h2
private theorem range_10631_11137 {r : ℕ} (h1 : 10631≤ r) (h2 : r<11137) : kernel ws r ≤ wanted (100000000) r + budget gs r := by
  by_cases mid : r<10884
  · exact range_10631_10884 h1 mid
  · exact range_10884_11137 (by omega) h2
private theorem range_10125_11137 {r : ℕ} (h1 : 10125≤ r) (h2 : r<11137) : kernel ws r ≤ wanted (100000000) r + budget gs r := by
  by_cases mid : r<10631
  · exact range_10125_10631 h1 mid
  · exact range_10631_11137 (by omega) h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_11137 : fits (packedSlack ws gs (100000000) 11137 253) 253 := by decide +kernel
private theorem range_11137_11390 {r : ℕ} (h1 : 11137≤ r) (h2 : r<11390) : kernel ws r ≤ wanted (100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_11137 h1 h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_11390 : fits (packedSlack ws gs (100000000) 11390 253) 253 := by decide +kernel
private theorem range_11390_11643 {r : ℕ} (h1 : 11390≤ r) (h2 : r<11643) : kernel ws r ≤ wanted (100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_11390 h1 h2
private theorem range_11137_11643 {r : ℕ} (h1 : 11137≤ r) (h2 : r<11643) : kernel ws r ≤ wanted (100000000) r + budget gs r := by
  by_cases mid : r<11390
  · exact range_11137_11390 h1 mid
  · exact range_11390_11643 (by omega) h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_11643 : fits (packedSlack ws gs (100000000) 11643 253) 253 := by decide +kernel
private theorem range_11643_11896 {r : ℕ} (h1 : 11643≤ r) (h2 : r<11896) : kernel ws r ≤ wanted (100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_11643 h1 h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_11896 : fits (packedSlack ws gs (100000000) 11896 254) 254 := by decide +kernel
private theorem range_11896_12150 {r : ℕ} (h1 : 11896≤ r) (h2 : r<12150) : kernel ws r ≤ wanted (100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_11896 h1 h2
private theorem range_11643_12150 {r : ℕ} (h1 : 11643≤ r) (h2 : r<12150) : kernel ws r ≤ wanted (100000000) r + budget gs r := by
  by_cases mid : r<11896
  · exact range_11643_11896 h1 mid
  · exact range_11896_12150 (by omega) h2
private theorem range_11137_12150 {r : ℕ} (h1 : 11137≤ r) (h2 : r<12150) : kernel ws r ≤ wanted (100000000) r + budget gs r := by
  by_cases mid : r<11643
  · exact range_11137_11643 h1 mid
  · exact range_11643_12150 (by omega) h2
private theorem range_10125_12150 {r : ℕ} (h1 : 10125≤ r) (h2 : r<12150) : kernel ws r ≤ wanted (100000000) r + budget gs r := by
  by_cases mid : r<11137
  · exact range_10125_11137 h1 mid
  · exact range_11137_12150 (by omega) h2
private theorem range_8100_12150 {r : ℕ} (h1 : 8100≤ r) (h2 : r<12150) : kernel ws r ≤ wanted (100000000) r + budget gs r := by
  by_cases mid : r<10125
  · exact range_8100_10125 h1 mid
  · exact range_10125_12150 (by omega) h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_12150 : fits (packedSlack ws gs (100000000) 12150 253) 253 := by decide +kernel
private theorem range_12150_12403 {r : ℕ} (h1 : 12150≤ r) (h2 : r<12403) : kernel ws r ≤ wanted (100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_12150 h1 h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_12403 : fits (packedSlack ws gs (100000000) 12403 253) 253 := by decide +kernel
private theorem range_12403_12656 {r : ℕ} (h1 : 12403≤ r) (h2 : r<12656) : kernel ws r ≤ wanted (100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_12403 h1 h2
private theorem range_12150_12656 {r : ℕ} (h1 : 12150≤ r) (h2 : r<12656) : kernel ws r ≤ wanted (100000000) r + budget gs r := by
  by_cases mid : r<12403
  · exact range_12150_12403 h1 mid
  · exact range_12403_12656 (by omega) h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_12656 : fits (packedSlack ws gs (100000000) 12656 253) 253 := by decide +kernel
private theorem range_12656_12909 {r : ℕ} (h1 : 12656≤ r) (h2 : r<12909) : kernel ws r ≤ wanted (100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_12656 h1 h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_12909 : fits (packedSlack ws gs (100000000) 12909 253) 253 := by decide +kernel
private theorem range_12909_13162 {r : ℕ} (h1 : 12909≤ r) (h2 : r<13162) : kernel ws r ≤ wanted (100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_12909 h1 h2
private theorem range_12656_13162 {r : ℕ} (h1 : 12656≤ r) (h2 : r<13162) : kernel ws r ≤ wanted (100000000) r + budget gs r := by
  by_cases mid : r<12909
  · exact range_12656_12909 h1 mid
  · exact range_12909_13162 (by omega) h2
private theorem range_12150_13162 {r : ℕ} (h1 : 12150≤ r) (h2 : r<13162) : kernel ws r ≤ wanted (100000000) r + budget gs r := by
  by_cases mid : r<12656
  · exact range_12150_12656 h1 mid
  · exact range_12656_13162 (by omega) h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_13162 : fits (packedSlack ws gs (100000000) 13162 253) 253 := by decide +kernel
private theorem range_13162_13415 {r : ℕ} (h1 : 13162≤ r) (h2 : r<13415) : kernel ws r ≤ wanted (100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_13162 h1 h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_13415 : fits (packedSlack ws gs (100000000) 13415 253) 253 := by decide +kernel
private theorem range_13415_13668 {r : ℕ} (h1 : 13415≤ r) (h2 : r<13668) : kernel ws r ≤ wanted (100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_13415 h1 h2
private theorem range_13162_13668 {r : ℕ} (h1 : 13162≤ r) (h2 : r<13668) : kernel ws r ≤ wanted (100000000) r + budget gs r := by
  by_cases mid : r<13415
  · exact range_13162_13415 h1 mid
  · exact range_13415_13668 (by omega) h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_13668 : fits (packedSlack ws gs (100000000) 13668 253) 253 := by decide +kernel
private theorem range_13668_13921 {r : ℕ} (h1 : 13668≤ r) (h2 : r<13921) : kernel ws r ≤ wanted (100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_13668 h1 h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_13921 : fits (packedSlack ws gs (100000000) 13921 254) 254 := by decide +kernel
private theorem range_13921_14175 {r : ℕ} (h1 : 13921≤ r) (h2 : r<14175) : kernel ws r ≤ wanted (100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_13921 h1 h2
private theorem range_13668_14175 {r : ℕ} (h1 : 13668≤ r) (h2 : r<14175) : kernel ws r ≤ wanted (100000000) r + budget gs r := by
  by_cases mid : r<13921
  · exact range_13668_13921 h1 mid
  · exact range_13921_14175 (by omega) h2
private theorem range_13162_14175 {r : ℕ} (h1 : 13162≤ r) (h2 : r<14175) : kernel ws r ≤ wanted (100000000) r + budget gs r := by
  by_cases mid : r<13668
  · exact range_13162_13668 h1 mid
  · exact range_13668_14175 (by omega) h2
private theorem range_12150_14175 {r : ℕ} (h1 : 12150≤ r) (h2 : r<14175) : kernel ws r ≤ wanted (100000000) r + budget gs r := by
  by_cases mid : r<13162
  · exact range_12150_13162 h1 mid
  · exact range_13162_14175 (by omega) h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_14175 : fits (packedSlack ws gs (100000000) 14175 253) 253 := by decide +kernel
private theorem range_14175_14428 {r : ℕ} (h1 : 14175≤ r) (h2 : r<14428) : kernel ws r ≤ wanted (100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_14175 h1 h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_14428 : fits (packedSlack ws gs (100000000) 14428 253) 253 := by decide +kernel
private theorem range_14428_14681 {r : ℕ} (h1 : 14428≤ r) (h2 : r<14681) : kernel ws r ≤ wanted (100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_14428 h1 h2
private theorem range_14175_14681 {r : ℕ} (h1 : 14175≤ r) (h2 : r<14681) : kernel ws r ≤ wanted (100000000) r + budget gs r := by
  by_cases mid : r<14428
  · exact range_14175_14428 h1 mid
  · exact range_14428_14681 (by omega) h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_14681 : fits (packedSlack ws gs (100000000) 14681 253) 253 := by decide +kernel
private theorem range_14681_14934 {r : ℕ} (h1 : 14681≤ r) (h2 : r<14934) : kernel ws r ≤ wanted (100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_14681 h1 h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_14934 : fits (packedSlack ws gs (100000000) 14934 253) 253 := by decide +kernel
private theorem range_14934_15187 {r : ℕ} (h1 : 14934≤ r) (h2 : r<15187) : kernel ws r ≤ wanted (100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_14934 h1 h2
private theorem range_14681_15187 {r : ℕ} (h1 : 14681≤ r) (h2 : r<15187) : kernel ws r ≤ wanted (100000000) r + budget gs r := by
  by_cases mid : r<14934
  · exact range_14681_14934 h1 mid
  · exact range_14934_15187 (by omega) h2
private theorem range_14175_15187 {r : ℕ} (h1 : 14175≤ r) (h2 : r<15187) : kernel ws r ≤ wanted (100000000) r + budget gs r := by
  by_cases mid : r<14681
  · exact range_14175_14681 h1 mid
  · exact range_14681_15187 (by omega) h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_15187 : fits (packedSlack ws gs (100000000) 15187 253) 253 := by decide +kernel
private theorem range_15187_15440 {r : ℕ} (h1 : 15187≤ r) (h2 : r<15440) : kernel ws r ≤ wanted (100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_15187 h1 h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_15440 : fits (packedSlack ws gs (100000000) 15440 253) 253 := by decide +kernel
private theorem range_15440_15693 {r : ℕ} (h1 : 15440≤ r) (h2 : r<15693) : kernel ws r ≤ wanted (100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_15440 h1 h2
private theorem range_15187_15693 {r : ℕ} (h1 : 15187≤ r) (h2 : r<15693) : kernel ws r ≤ wanted (100000000) r + budget gs r := by
  by_cases mid : r<15440
  · exact range_15187_15440 h1 mid
  · exact range_15440_15693 (by omega) h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_15693 : fits (packedSlack ws gs (100000000) 15693 253) 253 := by decide +kernel
private theorem range_15693_15946 {r : ℕ} (h1 : 15693≤ r) (h2 : r<15946) : kernel ws r ≤ wanted (100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_15693 h1 h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_15946 : fits (packedSlack ws gs (100000000) 15946 254) 254 := by decide +kernel
private theorem range_15946_16200 {r : ℕ} (h1 : 15946≤ r) (h2 : r<16200) : kernel ws r ≤ wanted (100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_15946 h1 h2
private theorem range_15693_16200 {r : ℕ} (h1 : 15693≤ r) (h2 : r<16200) : kernel ws r ≤ wanted (100000000) r + budget gs r := by
  by_cases mid : r<15946
  · exact range_15693_15946 h1 mid
  · exact range_15946_16200 (by omega) h2
private theorem range_15187_16200 {r : ℕ} (h1 : 15187≤ r) (h2 : r<16200) : kernel ws r ≤ wanted (100000000) r + budget gs r := by
  by_cases mid : r<15693
  · exact range_15187_15693 h1 mid
  · exact range_15693_16200 (by omega) h2
private theorem range_14175_16200 {r : ℕ} (h1 : 14175≤ r) (h2 : r<16200) : kernel ws r ≤ wanted (100000000) r + budget gs r := by
  by_cases mid : r<15187
  · exact range_14175_15187 h1 mid
  · exact range_15187_16200 (by omega) h2
private theorem range_12150_16200 {r : ℕ} (h1 : 12150≤ r) (h2 : r<16200) : kernel ws r ≤ wanted (100000000) r + budget gs r := by
  by_cases mid : r<14175
  · exact range_12150_14175 h1 mid
  · exact range_14175_16200 (by omega) h2
private theorem range_8100_16200 {r : ℕ} (h1 : 8100≤ r) (h2 : r<16200) : kernel ws r ≤ wanted (100000000) r + budget gs r := by
  by_cases mid : r<12150
  · exact range_8100_12150 h1 mid
  · exact range_12150_16200 (by omega) h2
private theorem range_0_16200 {r : ℕ} (h1 : 0≤ r) (h2 : r<16200) : kernel ws r ≤ wanted (100000000) r + budget gs r := by
  by_cases mid : r<8100
  · exact range_0_8100 h1 mid
  · exact range_8100_16200 (by omega) h2
theorem pointwise (r : ℕ) : kernel ws r ≤ wanted (100000000) r + budget gs r := by
  by_cases h : r < 16200
  · exact range_0_16200 (Nat.zero_le r) h
  · have H := far_kernel ws r (fun v hv => (of_decide_eq_true (List.all_eq_true.mp weight_spec v hv)).1)
    have G := full_budget gs (fun g hg => (of_decide_eq_true (List.all_eq_true.mp gate_spec g hg)).2) (show 16200≤ r by omega)
    rw [density_zero,zero_mul,zero_add] at H
    rw [wanted,if_neg (by omega : r≠1),zero_add,G]
    exact H.trans full_cap
end NoeDyadic.Lower

namespace NoeDyadic.Upper
open Packing
private theorem scalesValid : ∀ w ∈ ws, 0 < w.scale := fun w hw =>
  (of_decide_eq_true (List.all_eq_true.mp weight_spec w hw)).1
set_option maxRecDepth 8192 in
private theorem digitBound : |(-100000000:ℤ)| + gateSize gs + weightSize ws * 16200 < 1125899906842624/2 := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_0 : fits (packedSlack ws gs (-100000000) 0 253) 253 := by decide +kernel
private theorem range_0_253 {r : ℕ} (h1 : 0≤ r) (h2 : r<253) : kernel ws r ≤ wanted (-100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_0 h1 h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_253 : fits (packedSlack ws gs (-100000000) 253 253) 253 := by decide +kernel
private theorem range_253_506 {r : ℕ} (h1 : 253≤ r) (h2 : r<506) : kernel ws r ≤ wanted (-100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_253 h1 h2
private theorem range_0_506 {r : ℕ} (h1 : 0≤ r) (h2 : r<506) : kernel ws r ≤ wanted (-100000000) r + budget gs r := by
  by_cases mid : r<253
  · exact range_0_253 h1 mid
  · exact range_253_506 (by omega) h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_506 : fits (packedSlack ws gs (-100000000) 506 253) 253 := by decide +kernel
private theorem range_506_759 {r : ℕ} (h1 : 506≤ r) (h2 : r<759) : kernel ws r ≤ wanted (-100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_506 h1 h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_759 : fits (packedSlack ws gs (-100000000) 759 253) 253 := by decide +kernel
private theorem range_759_1012 {r : ℕ} (h1 : 759≤ r) (h2 : r<1012) : kernel ws r ≤ wanted (-100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_759 h1 h2
private theorem range_506_1012 {r : ℕ} (h1 : 506≤ r) (h2 : r<1012) : kernel ws r ≤ wanted (-100000000) r + budget gs r := by
  by_cases mid : r<759
  · exact range_506_759 h1 mid
  · exact range_759_1012 (by omega) h2
private theorem range_0_1012 {r : ℕ} (h1 : 0≤ r) (h2 : r<1012) : kernel ws r ≤ wanted (-100000000) r + budget gs r := by
  by_cases mid : r<506
  · exact range_0_506 h1 mid
  · exact range_506_1012 (by omega) h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_1012 : fits (packedSlack ws gs (-100000000) 1012 253) 253 := by decide +kernel
private theorem range_1012_1265 {r : ℕ} (h1 : 1012≤ r) (h2 : r<1265) : kernel ws r ≤ wanted (-100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_1012 h1 h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_1265 : fits (packedSlack ws gs (-100000000) 1265 253) 253 := by decide +kernel
private theorem range_1265_1518 {r : ℕ} (h1 : 1265≤ r) (h2 : r<1518) : kernel ws r ≤ wanted (-100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_1265 h1 h2
private theorem range_1012_1518 {r : ℕ} (h1 : 1012≤ r) (h2 : r<1518) : kernel ws r ≤ wanted (-100000000) r + budget gs r := by
  by_cases mid : r<1265
  · exact range_1012_1265 h1 mid
  · exact range_1265_1518 (by omega) h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_1518 : fits (packedSlack ws gs (-100000000) 1518 253) 253 := by decide +kernel
private theorem range_1518_1771 {r : ℕ} (h1 : 1518≤ r) (h2 : r<1771) : kernel ws r ≤ wanted (-100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_1518 h1 h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_1771 : fits (packedSlack ws gs (-100000000) 1771 254) 254 := by decide +kernel
private theorem range_1771_2025 {r : ℕ} (h1 : 1771≤ r) (h2 : r<2025) : kernel ws r ≤ wanted (-100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_1771 h1 h2
private theorem range_1518_2025 {r : ℕ} (h1 : 1518≤ r) (h2 : r<2025) : kernel ws r ≤ wanted (-100000000) r + budget gs r := by
  by_cases mid : r<1771
  · exact range_1518_1771 h1 mid
  · exact range_1771_2025 (by omega) h2
private theorem range_1012_2025 {r : ℕ} (h1 : 1012≤ r) (h2 : r<2025) : kernel ws r ≤ wanted (-100000000) r + budget gs r := by
  by_cases mid : r<1518
  · exact range_1012_1518 h1 mid
  · exact range_1518_2025 (by omega) h2
private theorem range_0_2025 {r : ℕ} (h1 : 0≤ r) (h2 : r<2025) : kernel ws r ≤ wanted (-100000000) r + budget gs r := by
  by_cases mid : r<1012
  · exact range_0_1012 h1 mid
  · exact range_1012_2025 (by omega) h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_2025 : fits (packedSlack ws gs (-100000000) 2025 253) 253 := by decide +kernel
private theorem range_2025_2278 {r : ℕ} (h1 : 2025≤ r) (h2 : r<2278) : kernel ws r ≤ wanted (-100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_2025 h1 h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_2278 : fits (packedSlack ws gs (-100000000) 2278 253) 253 := by decide +kernel
private theorem range_2278_2531 {r : ℕ} (h1 : 2278≤ r) (h2 : r<2531) : kernel ws r ≤ wanted (-100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_2278 h1 h2
private theorem range_2025_2531 {r : ℕ} (h1 : 2025≤ r) (h2 : r<2531) : kernel ws r ≤ wanted (-100000000) r + budget gs r := by
  by_cases mid : r<2278
  · exact range_2025_2278 h1 mid
  · exact range_2278_2531 (by omega) h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_2531 : fits (packedSlack ws gs (-100000000) 2531 253) 253 := by decide +kernel
private theorem range_2531_2784 {r : ℕ} (h1 : 2531≤ r) (h2 : r<2784) : kernel ws r ≤ wanted (-100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_2531 h1 h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_2784 : fits (packedSlack ws gs (-100000000) 2784 253) 253 := by decide +kernel
private theorem range_2784_3037 {r : ℕ} (h1 : 2784≤ r) (h2 : r<3037) : kernel ws r ≤ wanted (-100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_2784 h1 h2
private theorem range_2531_3037 {r : ℕ} (h1 : 2531≤ r) (h2 : r<3037) : kernel ws r ≤ wanted (-100000000) r + budget gs r := by
  by_cases mid : r<2784
  · exact range_2531_2784 h1 mid
  · exact range_2784_3037 (by omega) h2
private theorem range_2025_3037 {r : ℕ} (h1 : 2025≤ r) (h2 : r<3037) : kernel ws r ≤ wanted (-100000000) r + budget gs r := by
  by_cases mid : r<2531
  · exact range_2025_2531 h1 mid
  · exact range_2531_3037 (by omega) h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_3037 : fits (packedSlack ws gs (-100000000) 3037 253) 253 := by decide +kernel
private theorem range_3037_3290 {r : ℕ} (h1 : 3037≤ r) (h2 : r<3290) : kernel ws r ≤ wanted (-100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_3037 h1 h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_3290 : fits (packedSlack ws gs (-100000000) 3290 253) 253 := by decide +kernel
private theorem range_3290_3543 {r : ℕ} (h1 : 3290≤ r) (h2 : r<3543) : kernel ws r ≤ wanted (-100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_3290 h1 h2
private theorem range_3037_3543 {r : ℕ} (h1 : 3037≤ r) (h2 : r<3543) : kernel ws r ≤ wanted (-100000000) r + budget gs r := by
  by_cases mid : r<3290
  · exact range_3037_3290 h1 mid
  · exact range_3290_3543 (by omega) h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_3543 : fits (packedSlack ws gs (-100000000) 3543 253) 253 := by decide +kernel
private theorem range_3543_3796 {r : ℕ} (h1 : 3543≤ r) (h2 : r<3796) : kernel ws r ≤ wanted (-100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_3543 h1 h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_3796 : fits (packedSlack ws gs (-100000000) 3796 254) 254 := by decide +kernel
private theorem range_3796_4050 {r : ℕ} (h1 : 3796≤ r) (h2 : r<4050) : kernel ws r ≤ wanted (-100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_3796 h1 h2
private theorem range_3543_4050 {r : ℕ} (h1 : 3543≤ r) (h2 : r<4050) : kernel ws r ≤ wanted (-100000000) r + budget gs r := by
  by_cases mid : r<3796
  · exact range_3543_3796 h1 mid
  · exact range_3796_4050 (by omega) h2
private theorem range_3037_4050 {r : ℕ} (h1 : 3037≤ r) (h2 : r<4050) : kernel ws r ≤ wanted (-100000000) r + budget gs r := by
  by_cases mid : r<3543
  · exact range_3037_3543 h1 mid
  · exact range_3543_4050 (by omega) h2
private theorem range_2025_4050 {r : ℕ} (h1 : 2025≤ r) (h2 : r<4050) : kernel ws r ≤ wanted (-100000000) r + budget gs r := by
  by_cases mid : r<3037
  · exact range_2025_3037 h1 mid
  · exact range_3037_4050 (by omega) h2
private theorem range_0_4050 {r : ℕ} (h1 : 0≤ r) (h2 : r<4050) : kernel ws r ≤ wanted (-100000000) r + budget gs r := by
  by_cases mid : r<2025
  · exact range_0_2025 h1 mid
  · exact range_2025_4050 (by omega) h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_4050 : fits (packedSlack ws gs (-100000000) 4050 253) 253 := by decide +kernel
private theorem range_4050_4303 {r : ℕ} (h1 : 4050≤ r) (h2 : r<4303) : kernel ws r ≤ wanted (-100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_4050 h1 h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_4303 : fits (packedSlack ws gs (-100000000) 4303 253) 253 := by decide +kernel
private theorem range_4303_4556 {r : ℕ} (h1 : 4303≤ r) (h2 : r<4556) : kernel ws r ≤ wanted (-100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_4303 h1 h2
private theorem range_4050_4556 {r : ℕ} (h1 : 4050≤ r) (h2 : r<4556) : kernel ws r ≤ wanted (-100000000) r + budget gs r := by
  by_cases mid : r<4303
  · exact range_4050_4303 h1 mid
  · exact range_4303_4556 (by omega) h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_4556 : fits (packedSlack ws gs (-100000000) 4556 253) 253 := by decide +kernel
private theorem range_4556_4809 {r : ℕ} (h1 : 4556≤ r) (h2 : r<4809) : kernel ws r ≤ wanted (-100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_4556 h1 h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_4809 : fits (packedSlack ws gs (-100000000) 4809 253) 253 := by decide +kernel
private theorem range_4809_5062 {r : ℕ} (h1 : 4809≤ r) (h2 : r<5062) : kernel ws r ≤ wanted (-100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_4809 h1 h2
private theorem range_4556_5062 {r : ℕ} (h1 : 4556≤ r) (h2 : r<5062) : kernel ws r ≤ wanted (-100000000) r + budget gs r := by
  by_cases mid : r<4809
  · exact range_4556_4809 h1 mid
  · exact range_4809_5062 (by omega) h2
private theorem range_4050_5062 {r : ℕ} (h1 : 4050≤ r) (h2 : r<5062) : kernel ws r ≤ wanted (-100000000) r + budget gs r := by
  by_cases mid : r<4556
  · exact range_4050_4556 h1 mid
  · exact range_4556_5062 (by omega) h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_5062 : fits (packedSlack ws gs (-100000000) 5062 253) 253 := by decide +kernel
private theorem range_5062_5315 {r : ℕ} (h1 : 5062≤ r) (h2 : r<5315) : kernel ws r ≤ wanted (-100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_5062 h1 h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_5315 : fits (packedSlack ws gs (-100000000) 5315 253) 253 := by decide +kernel
private theorem range_5315_5568 {r : ℕ} (h1 : 5315≤ r) (h2 : r<5568) : kernel ws r ≤ wanted (-100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_5315 h1 h2
private theorem range_5062_5568 {r : ℕ} (h1 : 5062≤ r) (h2 : r<5568) : kernel ws r ≤ wanted (-100000000) r + budget gs r := by
  by_cases mid : r<5315
  · exact range_5062_5315 h1 mid
  · exact range_5315_5568 (by omega) h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_5568 : fits (packedSlack ws gs (-100000000) 5568 253) 253 := by decide +kernel
private theorem range_5568_5821 {r : ℕ} (h1 : 5568≤ r) (h2 : r<5821) : kernel ws r ≤ wanted (-100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_5568 h1 h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_5821 : fits (packedSlack ws gs (-100000000) 5821 254) 254 := by decide +kernel
private theorem range_5821_6075 {r : ℕ} (h1 : 5821≤ r) (h2 : r<6075) : kernel ws r ≤ wanted (-100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_5821 h1 h2
private theorem range_5568_6075 {r : ℕ} (h1 : 5568≤ r) (h2 : r<6075) : kernel ws r ≤ wanted (-100000000) r + budget gs r := by
  by_cases mid : r<5821
  · exact range_5568_5821 h1 mid
  · exact range_5821_6075 (by omega) h2
private theorem range_5062_6075 {r : ℕ} (h1 : 5062≤ r) (h2 : r<6075) : kernel ws r ≤ wanted (-100000000) r + budget gs r := by
  by_cases mid : r<5568
  · exact range_5062_5568 h1 mid
  · exact range_5568_6075 (by omega) h2
private theorem range_4050_6075 {r : ℕ} (h1 : 4050≤ r) (h2 : r<6075) : kernel ws r ≤ wanted (-100000000) r + budget gs r := by
  by_cases mid : r<5062
  · exact range_4050_5062 h1 mid
  · exact range_5062_6075 (by omega) h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_6075 : fits (packedSlack ws gs (-100000000) 6075 253) 253 := by decide +kernel
private theorem range_6075_6328 {r : ℕ} (h1 : 6075≤ r) (h2 : r<6328) : kernel ws r ≤ wanted (-100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_6075 h1 h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_6328 : fits (packedSlack ws gs (-100000000) 6328 253) 253 := by decide +kernel
private theorem range_6328_6581 {r : ℕ} (h1 : 6328≤ r) (h2 : r<6581) : kernel ws r ≤ wanted (-100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_6328 h1 h2
private theorem range_6075_6581 {r : ℕ} (h1 : 6075≤ r) (h2 : r<6581) : kernel ws r ≤ wanted (-100000000) r + budget gs r := by
  by_cases mid : r<6328
  · exact range_6075_6328 h1 mid
  · exact range_6328_6581 (by omega) h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_6581 : fits (packedSlack ws gs (-100000000) 6581 253) 253 := by decide +kernel
private theorem range_6581_6834 {r : ℕ} (h1 : 6581≤ r) (h2 : r<6834) : kernel ws r ≤ wanted (-100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_6581 h1 h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_6834 : fits (packedSlack ws gs (-100000000) 6834 253) 253 := by decide +kernel
private theorem range_6834_7087 {r : ℕ} (h1 : 6834≤ r) (h2 : r<7087) : kernel ws r ≤ wanted (-100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_6834 h1 h2
private theorem range_6581_7087 {r : ℕ} (h1 : 6581≤ r) (h2 : r<7087) : kernel ws r ≤ wanted (-100000000) r + budget gs r := by
  by_cases mid : r<6834
  · exact range_6581_6834 h1 mid
  · exact range_6834_7087 (by omega) h2
private theorem range_6075_7087 {r : ℕ} (h1 : 6075≤ r) (h2 : r<7087) : kernel ws r ≤ wanted (-100000000) r + budget gs r := by
  by_cases mid : r<6581
  · exact range_6075_6581 h1 mid
  · exact range_6581_7087 (by omega) h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_7087 : fits (packedSlack ws gs (-100000000) 7087 253) 253 := by decide +kernel
private theorem range_7087_7340 {r : ℕ} (h1 : 7087≤ r) (h2 : r<7340) : kernel ws r ≤ wanted (-100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_7087 h1 h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_7340 : fits (packedSlack ws gs (-100000000) 7340 253) 253 := by decide +kernel
private theorem range_7340_7593 {r : ℕ} (h1 : 7340≤ r) (h2 : r<7593) : kernel ws r ≤ wanted (-100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_7340 h1 h2
private theorem range_7087_7593 {r : ℕ} (h1 : 7087≤ r) (h2 : r<7593) : kernel ws r ≤ wanted (-100000000) r + budget gs r := by
  by_cases mid : r<7340
  · exact range_7087_7340 h1 mid
  · exact range_7340_7593 (by omega) h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_7593 : fits (packedSlack ws gs (-100000000) 7593 253) 253 := by decide +kernel
private theorem range_7593_7846 {r : ℕ} (h1 : 7593≤ r) (h2 : r<7846) : kernel ws r ≤ wanted (-100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_7593 h1 h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_7846 : fits (packedSlack ws gs (-100000000) 7846 254) 254 := by decide +kernel
private theorem range_7846_8100 {r : ℕ} (h1 : 7846≤ r) (h2 : r<8100) : kernel ws r ≤ wanted (-100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_7846 h1 h2
private theorem range_7593_8100 {r : ℕ} (h1 : 7593≤ r) (h2 : r<8100) : kernel ws r ≤ wanted (-100000000) r + budget gs r := by
  by_cases mid : r<7846
  · exact range_7593_7846 h1 mid
  · exact range_7846_8100 (by omega) h2
private theorem range_7087_8100 {r : ℕ} (h1 : 7087≤ r) (h2 : r<8100) : kernel ws r ≤ wanted (-100000000) r + budget gs r := by
  by_cases mid : r<7593
  · exact range_7087_7593 h1 mid
  · exact range_7593_8100 (by omega) h2
private theorem range_6075_8100 {r : ℕ} (h1 : 6075≤ r) (h2 : r<8100) : kernel ws r ≤ wanted (-100000000) r + budget gs r := by
  by_cases mid : r<7087
  · exact range_6075_7087 h1 mid
  · exact range_7087_8100 (by omega) h2
private theorem range_4050_8100 {r : ℕ} (h1 : 4050≤ r) (h2 : r<8100) : kernel ws r ≤ wanted (-100000000) r + budget gs r := by
  by_cases mid : r<6075
  · exact range_4050_6075 h1 mid
  · exact range_6075_8100 (by omega) h2
private theorem range_0_8100 {r : ℕ} (h1 : 0≤ r) (h2 : r<8100) : kernel ws r ≤ wanted (-100000000) r + budget gs r := by
  by_cases mid : r<4050
  · exact range_0_4050 h1 mid
  · exact range_4050_8100 (by omega) h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_8100 : fits (packedSlack ws gs (-100000000) 8100 253) 253 := by decide +kernel
private theorem range_8100_8353 {r : ℕ} (h1 : 8100≤ r) (h2 : r<8353) : kernel ws r ≤ wanted (-100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_8100 h1 h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_8353 : fits (packedSlack ws gs (-100000000) 8353 253) 253 := by decide +kernel
private theorem range_8353_8606 {r : ℕ} (h1 : 8353≤ r) (h2 : r<8606) : kernel ws r ≤ wanted (-100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_8353 h1 h2
private theorem range_8100_8606 {r : ℕ} (h1 : 8100≤ r) (h2 : r<8606) : kernel ws r ≤ wanted (-100000000) r + budget gs r := by
  by_cases mid : r<8353
  · exact range_8100_8353 h1 mid
  · exact range_8353_8606 (by omega) h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_8606 : fits (packedSlack ws gs (-100000000) 8606 253) 253 := by decide +kernel
private theorem range_8606_8859 {r : ℕ} (h1 : 8606≤ r) (h2 : r<8859) : kernel ws r ≤ wanted (-100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_8606 h1 h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_8859 : fits (packedSlack ws gs (-100000000) 8859 253) 253 := by decide +kernel
private theorem range_8859_9112 {r : ℕ} (h1 : 8859≤ r) (h2 : r<9112) : kernel ws r ≤ wanted (-100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_8859 h1 h2
private theorem range_8606_9112 {r : ℕ} (h1 : 8606≤ r) (h2 : r<9112) : kernel ws r ≤ wanted (-100000000) r + budget gs r := by
  by_cases mid : r<8859
  · exact range_8606_8859 h1 mid
  · exact range_8859_9112 (by omega) h2
private theorem range_8100_9112 {r : ℕ} (h1 : 8100≤ r) (h2 : r<9112) : kernel ws r ≤ wanted (-100000000) r + budget gs r := by
  by_cases mid : r<8606
  · exact range_8100_8606 h1 mid
  · exact range_8606_9112 (by omega) h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_9112 : fits (packedSlack ws gs (-100000000) 9112 253) 253 := by decide +kernel
private theorem range_9112_9365 {r : ℕ} (h1 : 9112≤ r) (h2 : r<9365) : kernel ws r ≤ wanted (-100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_9112 h1 h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_9365 : fits (packedSlack ws gs (-100000000) 9365 253) 253 := by decide +kernel
private theorem range_9365_9618 {r : ℕ} (h1 : 9365≤ r) (h2 : r<9618) : kernel ws r ≤ wanted (-100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_9365 h1 h2
private theorem range_9112_9618 {r : ℕ} (h1 : 9112≤ r) (h2 : r<9618) : kernel ws r ≤ wanted (-100000000) r + budget gs r := by
  by_cases mid : r<9365
  · exact range_9112_9365 h1 mid
  · exact range_9365_9618 (by omega) h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_9618 : fits (packedSlack ws gs (-100000000) 9618 253) 253 := by decide +kernel
private theorem range_9618_9871 {r : ℕ} (h1 : 9618≤ r) (h2 : r<9871) : kernel ws r ≤ wanted (-100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_9618 h1 h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_9871 : fits (packedSlack ws gs (-100000000) 9871 254) 254 := by decide +kernel
private theorem range_9871_10125 {r : ℕ} (h1 : 9871≤ r) (h2 : r<10125) : kernel ws r ≤ wanted (-100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_9871 h1 h2
private theorem range_9618_10125 {r : ℕ} (h1 : 9618≤ r) (h2 : r<10125) : kernel ws r ≤ wanted (-100000000) r + budget gs r := by
  by_cases mid : r<9871
  · exact range_9618_9871 h1 mid
  · exact range_9871_10125 (by omega) h2
private theorem range_9112_10125 {r : ℕ} (h1 : 9112≤ r) (h2 : r<10125) : kernel ws r ≤ wanted (-100000000) r + budget gs r := by
  by_cases mid : r<9618
  · exact range_9112_9618 h1 mid
  · exact range_9618_10125 (by omega) h2
private theorem range_8100_10125 {r : ℕ} (h1 : 8100≤ r) (h2 : r<10125) : kernel ws r ≤ wanted (-100000000) r + budget gs r := by
  by_cases mid : r<9112
  · exact range_8100_9112 h1 mid
  · exact range_9112_10125 (by omega) h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_10125 : fits (packedSlack ws gs (-100000000) 10125 253) 253 := by decide +kernel
private theorem range_10125_10378 {r : ℕ} (h1 : 10125≤ r) (h2 : r<10378) : kernel ws r ≤ wanted (-100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_10125 h1 h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_10378 : fits (packedSlack ws gs (-100000000) 10378 253) 253 := by decide +kernel
private theorem range_10378_10631 {r : ℕ} (h1 : 10378≤ r) (h2 : r<10631) : kernel ws r ≤ wanted (-100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_10378 h1 h2
private theorem range_10125_10631 {r : ℕ} (h1 : 10125≤ r) (h2 : r<10631) : kernel ws r ≤ wanted (-100000000) r + budget gs r := by
  by_cases mid : r<10378
  · exact range_10125_10378 h1 mid
  · exact range_10378_10631 (by omega) h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_10631 : fits (packedSlack ws gs (-100000000) 10631 253) 253 := by decide +kernel
private theorem range_10631_10884 {r : ℕ} (h1 : 10631≤ r) (h2 : r<10884) : kernel ws r ≤ wanted (-100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_10631 h1 h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_10884 : fits (packedSlack ws gs (-100000000) 10884 253) 253 := by decide +kernel
private theorem range_10884_11137 {r : ℕ} (h1 : 10884≤ r) (h2 : r<11137) : kernel ws r ≤ wanted (-100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_10884 h1 h2
private theorem range_10631_11137 {r : ℕ} (h1 : 10631≤ r) (h2 : r<11137) : kernel ws r ≤ wanted (-100000000) r + budget gs r := by
  by_cases mid : r<10884
  · exact range_10631_10884 h1 mid
  · exact range_10884_11137 (by omega) h2
private theorem range_10125_11137 {r : ℕ} (h1 : 10125≤ r) (h2 : r<11137) : kernel ws r ≤ wanted (-100000000) r + budget gs r := by
  by_cases mid : r<10631
  · exact range_10125_10631 h1 mid
  · exact range_10631_11137 (by omega) h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_11137 : fits (packedSlack ws gs (-100000000) 11137 253) 253 := by decide +kernel
private theorem range_11137_11390 {r : ℕ} (h1 : 11137≤ r) (h2 : r<11390) : kernel ws r ≤ wanted (-100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_11137 h1 h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_11390 : fits (packedSlack ws gs (-100000000) 11390 253) 253 := by decide +kernel
private theorem range_11390_11643 {r : ℕ} (h1 : 11390≤ r) (h2 : r<11643) : kernel ws r ≤ wanted (-100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_11390 h1 h2
private theorem range_11137_11643 {r : ℕ} (h1 : 11137≤ r) (h2 : r<11643) : kernel ws r ≤ wanted (-100000000) r + budget gs r := by
  by_cases mid : r<11390
  · exact range_11137_11390 h1 mid
  · exact range_11390_11643 (by omega) h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_11643 : fits (packedSlack ws gs (-100000000) 11643 253) 253 := by decide +kernel
private theorem range_11643_11896 {r : ℕ} (h1 : 11643≤ r) (h2 : r<11896) : kernel ws r ≤ wanted (-100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_11643 h1 h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_11896 : fits (packedSlack ws gs (-100000000) 11896 254) 254 := by decide +kernel
private theorem range_11896_12150 {r : ℕ} (h1 : 11896≤ r) (h2 : r<12150) : kernel ws r ≤ wanted (-100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_11896 h1 h2
private theorem range_11643_12150 {r : ℕ} (h1 : 11643≤ r) (h2 : r<12150) : kernel ws r ≤ wanted (-100000000) r + budget gs r := by
  by_cases mid : r<11896
  · exact range_11643_11896 h1 mid
  · exact range_11896_12150 (by omega) h2
private theorem range_11137_12150 {r : ℕ} (h1 : 11137≤ r) (h2 : r<12150) : kernel ws r ≤ wanted (-100000000) r + budget gs r := by
  by_cases mid : r<11643
  · exact range_11137_11643 h1 mid
  · exact range_11643_12150 (by omega) h2
private theorem range_10125_12150 {r : ℕ} (h1 : 10125≤ r) (h2 : r<12150) : kernel ws r ≤ wanted (-100000000) r + budget gs r := by
  by_cases mid : r<11137
  · exact range_10125_11137 h1 mid
  · exact range_11137_12150 (by omega) h2
private theorem range_8100_12150 {r : ℕ} (h1 : 8100≤ r) (h2 : r<12150) : kernel ws r ≤ wanted (-100000000) r + budget gs r := by
  by_cases mid : r<10125
  · exact range_8100_10125 h1 mid
  · exact range_10125_12150 (by omega) h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_12150 : fits (packedSlack ws gs (-100000000) 12150 253) 253 := by decide +kernel
private theorem range_12150_12403 {r : ℕ} (h1 : 12150≤ r) (h2 : r<12403) : kernel ws r ≤ wanted (-100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_12150 h1 h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_12403 : fits (packedSlack ws gs (-100000000) 12403 253) 253 := by decide +kernel
private theorem range_12403_12656 {r : ℕ} (h1 : 12403≤ r) (h2 : r<12656) : kernel ws r ≤ wanted (-100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_12403 h1 h2
private theorem range_12150_12656 {r : ℕ} (h1 : 12150≤ r) (h2 : r<12656) : kernel ws r ≤ wanted (-100000000) r + budget gs r := by
  by_cases mid : r<12403
  · exact range_12150_12403 h1 mid
  · exact range_12403_12656 (by omega) h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_12656 : fits (packedSlack ws gs (-100000000) 12656 253) 253 := by decide +kernel
private theorem range_12656_12909 {r : ℕ} (h1 : 12656≤ r) (h2 : r<12909) : kernel ws r ≤ wanted (-100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_12656 h1 h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_12909 : fits (packedSlack ws gs (-100000000) 12909 253) 253 := by decide +kernel
private theorem range_12909_13162 {r : ℕ} (h1 : 12909≤ r) (h2 : r<13162) : kernel ws r ≤ wanted (-100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_12909 h1 h2
private theorem range_12656_13162 {r : ℕ} (h1 : 12656≤ r) (h2 : r<13162) : kernel ws r ≤ wanted (-100000000) r + budget gs r := by
  by_cases mid : r<12909
  · exact range_12656_12909 h1 mid
  · exact range_12909_13162 (by omega) h2
private theorem range_12150_13162 {r : ℕ} (h1 : 12150≤ r) (h2 : r<13162) : kernel ws r ≤ wanted (-100000000) r + budget gs r := by
  by_cases mid : r<12656
  · exact range_12150_12656 h1 mid
  · exact range_12656_13162 (by omega) h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_13162 : fits (packedSlack ws gs (-100000000) 13162 253) 253 := by decide +kernel
private theorem range_13162_13415 {r : ℕ} (h1 : 13162≤ r) (h2 : r<13415) : kernel ws r ≤ wanted (-100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_13162 h1 h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_13415 : fits (packedSlack ws gs (-100000000) 13415 253) 253 := by decide +kernel
private theorem range_13415_13668 {r : ℕ} (h1 : 13415≤ r) (h2 : r<13668) : kernel ws r ≤ wanted (-100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_13415 h1 h2
private theorem range_13162_13668 {r : ℕ} (h1 : 13162≤ r) (h2 : r<13668) : kernel ws r ≤ wanted (-100000000) r + budget gs r := by
  by_cases mid : r<13415
  · exact range_13162_13415 h1 mid
  · exact range_13415_13668 (by omega) h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_13668 : fits (packedSlack ws gs (-100000000) 13668 253) 253 := by decide +kernel
private theorem range_13668_13921 {r : ℕ} (h1 : 13668≤ r) (h2 : r<13921) : kernel ws r ≤ wanted (-100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_13668 h1 h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_13921 : fits (packedSlack ws gs (-100000000) 13921 254) 254 := by decide +kernel
private theorem range_13921_14175 {r : ℕ} (h1 : 13921≤ r) (h2 : r<14175) : kernel ws r ≤ wanted (-100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_13921 h1 h2
private theorem range_13668_14175 {r : ℕ} (h1 : 13668≤ r) (h2 : r<14175) : kernel ws r ≤ wanted (-100000000) r + budget gs r := by
  by_cases mid : r<13921
  · exact range_13668_13921 h1 mid
  · exact range_13921_14175 (by omega) h2
private theorem range_13162_14175 {r : ℕ} (h1 : 13162≤ r) (h2 : r<14175) : kernel ws r ≤ wanted (-100000000) r + budget gs r := by
  by_cases mid : r<13668
  · exact range_13162_13668 h1 mid
  · exact range_13668_14175 (by omega) h2
private theorem range_12150_14175 {r : ℕ} (h1 : 12150≤ r) (h2 : r<14175) : kernel ws r ≤ wanted (-100000000) r + budget gs r := by
  by_cases mid : r<13162
  · exact range_12150_13162 h1 mid
  · exact range_13162_14175 (by omega) h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_14175 : fits (packedSlack ws gs (-100000000) 14175 253) 253 := by decide +kernel
private theorem range_14175_14428 {r : ℕ} (h1 : 14175≤ r) (h2 : r<14428) : kernel ws r ≤ wanted (-100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_14175 h1 h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_14428 : fits (packedSlack ws gs (-100000000) 14428 253) 253 := by decide +kernel
private theorem range_14428_14681 {r : ℕ} (h1 : 14428≤ r) (h2 : r<14681) : kernel ws r ≤ wanted (-100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_14428 h1 h2
private theorem range_14175_14681 {r : ℕ} (h1 : 14175≤ r) (h2 : r<14681) : kernel ws r ≤ wanted (-100000000) r + budget gs r := by
  by_cases mid : r<14428
  · exact range_14175_14428 h1 mid
  · exact range_14428_14681 (by omega) h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_14681 : fits (packedSlack ws gs (-100000000) 14681 253) 253 := by decide +kernel
private theorem range_14681_14934 {r : ℕ} (h1 : 14681≤ r) (h2 : r<14934) : kernel ws r ≤ wanted (-100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_14681 h1 h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_14934 : fits (packedSlack ws gs (-100000000) 14934 253) 253 := by decide +kernel
private theorem range_14934_15187 {r : ℕ} (h1 : 14934≤ r) (h2 : r<15187) : kernel ws r ≤ wanted (-100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_14934 h1 h2
private theorem range_14681_15187 {r : ℕ} (h1 : 14681≤ r) (h2 : r<15187) : kernel ws r ≤ wanted (-100000000) r + budget gs r := by
  by_cases mid : r<14934
  · exact range_14681_14934 h1 mid
  · exact range_14934_15187 (by omega) h2
private theorem range_14175_15187 {r : ℕ} (h1 : 14175≤ r) (h2 : r<15187) : kernel ws r ≤ wanted (-100000000) r + budget gs r := by
  by_cases mid : r<14681
  · exact range_14175_14681 h1 mid
  · exact range_14681_15187 (by omega) h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_15187 : fits (packedSlack ws gs (-100000000) 15187 253) 253 := by decide +kernel
private theorem range_15187_15440 {r : ℕ} (h1 : 15187≤ r) (h2 : r<15440) : kernel ws r ≤ wanted (-100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_15187 h1 h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_15440 : fits (packedSlack ws gs (-100000000) 15440 253) 253 := by decide +kernel
private theorem range_15440_15693 {r : ℕ} (h1 : 15440≤ r) (h2 : r<15693) : kernel ws r ≤ wanted (-100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_15440 h1 h2
private theorem range_15187_15693 {r : ℕ} (h1 : 15187≤ r) (h2 : r<15693) : kernel ws r ≤ wanted (-100000000) r + budget gs r := by
  by_cases mid : r<15440
  · exact range_15187_15440 h1 mid
  · exact range_15440_15693 (by omega) h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_15693 : fits (packedSlack ws gs (-100000000) 15693 253) 253 := by decide +kernel
private theorem range_15693_15946 {r : ℕ} (h1 : 15693≤ r) (h2 : r<15946) : kernel ws r ≤ wanted (-100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_15693 h1 h2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem block_15946 : fits (packedSlack ws gs (-100000000) 15946 254) 254 := by decide +kernel
private theorem range_15946_16200 {r : ℕ} (h1 : 15946≤ r) (h2 : r<16200) : kernel ws r ≤ wanted (-100000000) r + budget gs r :=
  packed_range (cap:=16200) scalesValid digitBound (by decide) block_15946 h1 h2
private theorem range_15693_16200 {r : ℕ} (h1 : 15693≤ r) (h2 : r<16200) : kernel ws r ≤ wanted (-100000000) r + budget gs r := by
  by_cases mid : r<15946
  · exact range_15693_15946 h1 mid
  · exact range_15946_16200 (by omega) h2
private theorem range_15187_16200 {r : ℕ} (h1 : 15187≤ r) (h2 : r<16200) : kernel ws r ≤ wanted (-100000000) r + budget gs r := by
  by_cases mid : r<15693
  · exact range_15187_15693 h1 mid
  · exact range_15693_16200 (by omega) h2
private theorem range_14175_16200 {r : ℕ} (h1 : 14175≤ r) (h2 : r<16200) : kernel ws r ≤ wanted (-100000000) r + budget gs r := by
  by_cases mid : r<15187
  · exact range_14175_15187 h1 mid
  · exact range_15187_16200 (by omega) h2
private theorem range_12150_16200 {r : ℕ} (h1 : 12150≤ r) (h2 : r<16200) : kernel ws r ≤ wanted (-100000000) r + budget gs r := by
  by_cases mid : r<14175
  · exact range_12150_14175 h1 mid
  · exact range_14175_16200 (by omega) h2
private theorem range_8100_16200 {r : ℕ} (h1 : 8100≤ r) (h2 : r<16200) : kernel ws r ≤ wanted (-100000000) r + budget gs r := by
  by_cases mid : r<12150
  · exact range_8100_12150 h1 mid
  · exact range_12150_16200 (by omega) h2
private theorem range_0_16200 {r : ℕ} (h1 : 0≤ r) (h2 : r<16200) : kernel ws r ≤ wanted (-100000000) r + budget gs r := by
  by_cases mid : r<8100
  · exact range_0_8100 h1 mid
  · exact range_8100_16200 (by omega) h2
theorem pointwise (r : ℕ) : kernel ws r ≤ wanted (-100000000) r + budget gs r := by
  by_cases h : r < 16200
  · exact range_0_16200 (Nat.zero_le r) h
  · have H := far_kernel ws r (fun v hv => (of_decide_eq_true (List.all_eq_true.mp weight_spec v hv)).1)
    have G := full_budget gs (fun g hg => (of_decide_eq_true (List.all_eq_true.mp gate_spec g hg)).2) (show 16200≤ r by omega)
    rw [density_zero,zero_mul,zero_add] at H
    rw [wanted,if_neg (by omega : r≠1),zero_add,G]
    exact H.trans full_cap
end NoeDyadic.Upper

open Finset Real ArithmeticFunction ProgressionEstimate
namespace NoeDyadic
noncomputable section

def form (ws : List Term) (X : ℕ) : ℝ :=
  (ws.map fun w => (w.weight:ℝ)*factLog (X/w.scale)).sum

def WellScaled (w : Term) := 0 < w.scale ∧ w.scale ≤ 1048576 ∧
  2^w.exponent ≤ w.scale^2048 ∧ w.scale^2048 ≤ 2^(w.exponent+1)

theorem score_bound (w : Term) (hw : WellScaled w) :
    (w.score:ℝ)*Real.log 2 ≤ 2048*(-(w.index:ℝ)*Real.log w.scale) := by
  obtain ⟨hp,_,hl,hu⟩ := hw
  have pos : (0:ℝ) < w.scale := by exact_mod_cast hp
  have l := Real.log_le_log (show (0:ℝ)<2^w.exponent by positivity)
    (show (2:ℝ)^w.exponent ≤ (w.scale:ℝ)^2048 by exact_mod_cast hl)
  have u := Real.log_le_log (show (0:ℝ)<(w.scale:ℝ)^2048 by positivity)
    (show (w.scale:ℝ)^2048 ≤ (2:ℝ)^(w.exponent+1) by exact_mod_cast hu)
  rw [Real.log_pow,Real.log_pow] at l u
  by_cases h : 0 < w.index
  · have h' : (0:ℝ) ≤ w.index := by exact_mod_cast h.le
    simp only [Term.score,if_pos h,Int.cast_mul,Int.cast_neg,Int.cast_add,Int.cast_natCast,Int.cast_one]
    push_cast at l u; nlinarith only [mul_le_mul_of_nonneg_left u h']
  · have h' : (0:ℝ) ≤ -(w.index:ℝ) := by exact_mod_cast (show 0 ≤ -w.index by omega)
    simp only [Term.score,if_neg h,add_zero,Int.cast_mul,Int.cast_neg,Int.cast_natCast]
    push_cast at l; nlinarith only [mul_le_mul_of_nonneg_left l h']

theorem log_cost {X : ℝ} (hX : 1048576 ≤ X) :
    1+Real.log (X+1) ≤ 16*(X/1048576) := by
  have hx : 0 < X := by linarith
  have h := Real.log_le_log (show 0 < X+1 by linarith) (show X+1≤2*X by linarith)
  have eq : 2*X=(2:ℝ)^21*(X/1048576) := by ring
  rw [eq,Real.log_mul (by positivity) (by positivity),Real.log_pow] at h
  norm_num at h
  have ht := Real.log_le_sub_one_of_pos (show 0 < X/1048576 by positivity)
  have h2 : Real.log 2 ≤ 7/10 := by
    have hn : (2:ℝ) ≤ (1007/1000:ℝ)^100 := by norm_num
    have hh := Real.log_le_log (by norm_num : (0:ℝ)<2) hn
    rw [Real.log_pow] at hh
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1007/1000)]
  linarith only [h,ht,h2,hX]

theorem term_lower (w : Term) (hw : WellScaled w) {X : ℕ} (hX : 1048576≤ X) :
    (w.index:ℝ)*H X + (X:ℝ)/2048*((w.score:ℝ)*Real.log 2) -
      (|w.weight|:ℤ)*(16*((X:ℝ)/1048576)) ≤ (w.weight:ℝ)*factLog (X/w.scale) := by
  have hx : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hxr : (1048576:ℝ) ≤ X := by exact_mod_cast hX
  have hi : (0:ℝ) < w.scale := by exact_mod_cast hw.1
  have one : (1:ℝ)≤ w.scale := by exact_mod_cast hw.1
  have xmax : (w.scale:ℝ) ≤ X := by exact_mod_cast hw.2.1.trans hX
  have ht : (1:ℝ) ≤ X/w.scale := (one_le_div hi).2 xmax
  have he := factLog_error ht
  rw [Nat.floor_div_natCast,Nat.floor_natCast] at he
  have logr := Real.log_le_log (show 0<(X:ℝ)/w.scale+1 by positivity)
    (show (X:ℝ)/w.scale+1 ≤ X+1 by linarith only [div_le_self hx.le one])
  have e := he.trans ((add_le_add_right logr 1).trans (log_cost hxr))
  have ev := mul_le_mul_of_nonneg_left e (abs_nonneg (w.weight:ℝ))
  rw [← abs_mul,mul_sub] at ev
  have hlo := (abs_le.mp ev).1
  have algebra : (w.weight:ℝ)*H ((X:ℝ)/w.scale) =
      (w.index:ℝ)*H X+(X:ℝ)*(-(w.index:ℝ)*Real.log w.scale) := by
    simp only [Term.weight,Int.cast_mul,Int.cast_natCast,H,Real.log_div hx.ne' hi.ne']
    field_simp; ring
  have hl := mul_le_mul_of_nonneg_left (score_bound w hw) hx.le
  rw [algebra] at hlo; push_cast
  linarith only [hlo,hl]

theorem form_lower (ws : List Term) (hw : ∀ w ∈ ws, WellScaled w) {X : ℕ} (hX : 1048576≤ X) :
    (((ws.map Term.index).sum:ℤ):ℝ)*H X + ((X:ℝ)/2048)*(((ws.map Term.score).sum:ℤ)*Real.log 2) -
       (((ws.map fun w => |w.weight|).sum:ℤ):ℝ)*(16*((X:ℝ)/1048576)) ≤ form ws X := by
  induction ws with
  | nil => simp [form]
  | cons w t ih =>
    have h := term_lower w (hw w (by simp)) hX
    have r := ih (fun v hv => hw v (by simp [hv]))
    simp only [form,List.map_cons,List.sum_cons,Int.cast_add] at *
    linarith only [h,r]

theorem expanded (ws : List Term) (X : ℕ) :
    form ws X = ∑ d ∈ Ioc 0 X, vonMangoldt d * (kernel ws (X/d):ℝ) := by
  induction ws with
  | nil => simp [form,kernel]
  | cons w t ih =>
    have c := convolution (N:=X/w.scale) (X:=X) (Nat.div_le_self _ _)
    change (w.weight:ℝ)*factLog (X/w.scale)+form t X = _
    rw [c,ih,mul_sum]
    simp only [kernel,List.map_cons,List.sum_cons,Int.cast_add,mul_add,sum_add_distrib]
    apply congrArg₂ (·+·) _ rfl
    apply sum_congr rfl; intro d _
    have eq : X/w.scale/d = X/d/w.scale := by simp [Nat.div_div_eq_div_mul,Nat.mul_comm]
    simp only [eq,Int.cast_mul,Int.cast_natCast]; ring
end
end NoeDyadic

open Finset Real ArithmeticFunction
namespace NoeDyadic
noncomputable section

def mass (X : ℕ) := ∑ d ∈ Ioc (X/2) X, vonMangoldt d
def cost (gs : List Gate) : ℚ := (gs.map fun g => (g.2:ℚ)/(g.1:ℚ)).sum

theorem single_gate {X : ℕ} (g : Gate) (hg : 0 < g.1) :
    (∑ d ∈ Ioc 0 X, (if g.1 ≤ X/d then vonMangoldt d else 0)) =
    ∑ d ∈ Ioc 0 (X/g.1), vonMangoldt d := by
  rw [← sum_filter]
  congr 1; ext d; simp only [mem_filter,mem_Ioc]
  constructor
  · rintro ⟨⟨hd,_⟩,h⟩; exact ⟨hd,(Nat.le_div_iff_mul_le hg).2
      (by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hd).1 h)⟩
  · rintro ⟨hd,h⟩; exact ⟨⟨hd,h.trans (Nat.div_le_self _ _)⟩,(Nat.le_div_iff_mul_le hd).2
      (by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hg).1 h)⟩

theorem all_gates {X : ℕ} (H : ∀ i : ℕ, 0 < i → (∑ d ∈ Ioc 0 (X/i), vonMangoldt d) ≤ (7/5)*((X:ℝ)/i))
    (gs : List Gate) (hg : ∀ g∈gs, 0 < g.1) :
    (∑ d ∈ Ioc 0 X, vonMangoldt d*(budget gs (X/d):ℝ)) ≤
      (X:ℝ)*(7/5)*(cost gs:ℝ) := by
  induction gs with
  | nil => simp [cost,budget]
  | cons g t ih =>
    have hp := hg g (by simp)
    have ht := ih (fun v hv => hg v (by simp [hv]))
    have row (d : ℕ) : vonMangoldt d*(budget (g::t) (X/d):ℝ) =
        (g.2:ℝ)*(if g.1≤ X/d then vonMangoldt d else 0)+vonMangoldt d*(budget t (X/d):ℝ) := by
      simp only [budget,List.map_cons,List.sum_cons,Int.cast_add,mul_add]
      split_ifs <;> simp [mul_comm]
    simp_rw [row]; rw [sum_add_distrib,← mul_sum,single_gate g hp]
    have h := mul_le_mul_of_nonneg_left (H g.1 hp) (Nat.cast_nonneg (α:=ℝ) g.2)
    change _ ≤ (X:ℝ)*(7/5)*(((g.2:ℚ)/(g.1:ℚ)+cost t:ℚ):ℝ)
    push_cast
    exact (add_le_add h ht).trans_eq (by ring)

theorem wanted_sum (u : ℤ) (X : ℕ) :
    (∑ d ∈ Ioc 0 X, vonMangoldt d*(wanted u (X/d):ℝ)) = (u:ℝ)*mass X := by
  have eq (d : ℕ) (hd : d ∈ Ioc 0 X) : X/d = 1 ↔ X/2 < d := by
    obtain ⟨hd,hh⟩ := mem_Ioc.mp hd
    rw [Nat.div_eq_iff hd]; omega
  have row (d : ℕ) (hd : d∈Ioc 0 X) : vonMangoldt d*(wanted u (X/d):ℝ) =
      (u:ℝ)*(if X/2 < d then vonMangoldt d else 0) := by
    unfold wanted; by_cases h : X/2 < d
    · simp [h,(eq d hd).2 h,mul_comm]
    · simp [h,show X/d≠1 from fun he => h ((eq d hd).1 he)]
  rw [sum_congr rfl row,← mul_sum,← sum_filter]
  unfold mass
  congr 2; ext d; simp only [mem_filter,mem_Ioc]; omega

theorem form_upper {X : ℕ} (H : ∀ i : ℕ, 0 < i → (∑ d ∈ Ioc 0 (X/i), vonMangoldt d) ≤ (7/5)*((X:ℝ)/i))
    (ws : List Term) (gs : List Gate) (u : ℤ) (hg : ∀ g∈gs, 0 < g.1)
    (hc : ∀ r, kernel ws r ≤ wanted u r + budget gs r) :
    form ws X ≤ (u:ℝ)*mass X+(X:ℝ)*(7/5)*(cost gs:ℝ) := by
  rw [expanded]
  have point (d : ℕ) : (kernel ws (X/d):ℝ) ≤ (wanted u (X/d):ℝ)+(budget gs (X/d):ℝ) := by exact_mod_cast hc (X/d)
  have h : (∑ d ∈ Ioc 0 X, vonMangoldt d*(kernel ws (X/d):ℝ)) ≤
      ∑ d ∈ Ioc 0 X, vonMangoldt d*((wanted u (X/d):ℝ)+(budget gs (X/d):ℝ)) :=
    sum_le_sum (fun d _ => mul_le_mul_of_nonneg_left (point d) vonMangoldt_nonneg)
  simp only [mul_add,sum_add_distrib,wanted_sum] at h
  exact h.trans (add_le_add le_rfl (all_gates H gs hg))
end
end NoeDyadic

open Finset Nat Real ArithmeticFunction OMA.S_oeis_a192820
namespace NoeDyadic
noncomputable section

def window (x : ℕ) := (Ioc (x/2) x).filter Nat.Prime

theorem window_card (x : ℕ) : (window x).card = halfCount x := by
  have he : window x = Nat.primesLE x \ Nat.primesLE (x/2) := by
    ext p; by_cases h : p.Prime <;> simp [window,Nat.mem_primesLE,h] <;> omega
  have sub : Nat.primesLE (x/2) ⊆ Nat.primesLE x := by
    intro p hp; obtain ⟨hl,pr⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hl.trans (Nat.div_le_self _ _),pr⟩
  rw [he,card_sdiff_of_subset sub,Nat.primesLE_card_eq_primeCounting,Nat.primesLE_card_eq_primeCounting,halfCount]

def nonprimeMass (x : ℕ) := ∑ d ∈ (Ioc 0 x).filter (fun n => ¬n.Prime), vonMangoldt d

theorem mass_logs {x : ℕ} (_ht : 1≤ x) :
    mass x ≤ (halfCount x:ℝ)*Real.log x + nonprimeMass x := by
  let A := Ioc (x/2) x
  have part := Finset.sum_filter_add_sum_filter_not A Nat.Prime (fun d => vonMangoldt d)
  have low : (∑ d ∈ A.filter Nat.Prime, vonMangoldt d) ≤ (halfCount x:ℝ)*Real.log x := by
    rw [← window_card]
    change _ ≤ ((A.filter Nat.Prime).card:ℝ)*Real.log x
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum; intro d hd; obtain ⟨hm,hp⟩ := mem_filter.mp hd
    rw [vonMangoldt_apply_prime hp]
    exact Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast (mem_Ioc.mp hm).2)
  have rest : (∑ d ∈ A.filter (fun d => ¬d.Prime), vonMangoldt d) ≤ nonprimeMass x := by
    unfold nonprimeMass
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => vonMangoldt_nonneg)
    intro d hd; obtain ⟨hm,np⟩ := mem_filter.mp hd
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hm
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,hu⟩,np⟩
  change (∑ d ∈ A, vonMangoldt d) ≤ _
  rw [← part]; exact add_le_add low rest

theorem logs_mass (x : ℕ) {u : ℝ} (hu : 0 < u) (hl : ∀ p∈window x, u≤ p) :
    (halfCount x:ℝ)*Real.log u ≤ mass x := by
  have h : (∑ p ∈ window x, Real.log u) ≤ ∑ p ∈ window x, vonMangoldt p := by
    apply sum_le_sum; intro p hp
    rw [vonMangoldt_apply_prime (mem_filter.mp hp).2]
    exact Real.log_le_log hu (hl p hp)
  rw [sum_const,nsmul_eq_mul,window_card] at h
  exact h.trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => vonMangoldt_nonneg))

theorem log_on_window {x p : ℕ} (hp : p∈window x) : (x:ℝ)/2 ≤ p := by
  have h := (mem_Ioc.mp (mem_filter.mp hp).1).1
  have hh : x ≤ 2*p := by omega
  have hr : (x:ℝ) ≤ 2*p := by exact_mod_cast hh
  linarith

theorem log_on_half {x p : ℕ} (hp : p∈window (x/2)) : (x:ℝ)/4 ≤ p := by
  have h := (mem_Ioc.mp (mem_filter.mp hp).1).1
  have hh : x ≤ 4*p := by omega
  have hr : (x:ℝ) ≤ 4*p := by exact_mod_cast hh
  linarith
end
end NoeDyadic

open Nat Finset Real ArithmeticFunction
open scoped Chebyshev
namespace DyadicAP

theorem lcm_half {n : ℕ} (hn : 2 ≤ n) :
    n.lcmUpto ∣ n.choose (n/2) * ((n+1)/2).lcmUpto := by
  let h := (n+1)/2
  let k := n/2
  have hsum : k + h = n := by dsimp [h,k]; omega
  have hk : k ≤ h := by dsimp [k,h]; omega
  have hk' : k ≤ n := by omega
  have hcn := Nat.choose_ne_zero hk'
  apply (Nat.factorization_prime_le_iff_dvd (Nat.lcmUpto_ne_zero _) (Nat.mul_ne_zero hcn (Nat.lcmUpto_ne_zero _))).mp
  intro p hp
  rw [Nat.factorization_mul hcn (Nat.lcmUpto_ne_zero _), Finsupp.add_apply,
    Nat.factorization_lcmUpto _ hp, Nat.factorization_lcmUpto _ hp]
  change p.log n ≤ (n.choose k).factorization p + p.log h
  by_cases le : p.log n ≤ p.log h
  · omega
  have hpow : p^(p.log h+1) > h := Nat.lt_pow_succ_log_self hp.one_lt _
  have two := hp.two_le
  have hbound : n < p^(p.log h+1+1) := by
    rw [pow_succ]; nlinarith [Nat.mul_le_mul (show 2≤ p by omega) (show h+1≤ p^(p.log h+1) by omega)]
  have hlog := Nat.log_lt_of_lt_pow (show n≠0 by omega) hbound
  have hc : 0 < (n.choose k).factorization p := by
    rw [Nat.factorization_choose hp hk' (Nat.lt_succ_self _), Finset.card_pos]
    use p.log n
    have hl : h < p^(p.log n) := by
      by_contra! hh; exact le (Nat.le_log_of_pow_le hp.one_lt hh)
    have hpN := Nat.pow_log_le_self p (show n≠0 by omega)
    have hnk : n-k = h := by omega
    simp only [mem_filter,mem_Ico,hnk,Nat.mod_eq_of_lt (hk.trans_lt hl),Nat.mod_eq_of_lt hl]
    exact ⟨⟨by omega,by omega⟩,by omega⟩
  omega

theorem lcmUpto_le_four (n : ℕ) : n.lcmUpto ≤ 4^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n<2
    · have hsmall : n=0 ∨ n=1 := by omega
      rcases hsmall with rfl|rfl <;> decide
    have hh : (n+1)/2 < n := by omega
    have hc : n.choose (n/2) ≤ 2^(n-1) := by
      simpa only [show n-1+1=n by omega] using Nat.choose_succ_le_two_pow (n-1) (n/2)
    have hr := Nat.le_of_dvd (Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.lcmUpto_pos _))
      (lcm_half (show 2≤ n by omega))
    apply le_trans hr; apply le_trans (Nat.mul_le_mul hc (ih _ hh))
    rw [show (4:ℕ)=2^2 by decide, ← pow_mul, ← pow_mul, ← pow_add]
    apply Nat.pow_le_pow_right (by decide); omega

theorem psi_sharp {x : ℝ} (hx : 0≤ x) : ψ x ≤ (7/5:ℝ)*x := by
  rw [Chebyshev.psi_eq_psi_coe_floor, Chebyshev.psi_eq_log_lcmUpto]
  have hb : (⌊x⌋₊.lcmUpto : ℝ) ≤ 4^⌊x⌋₊ := by exact_mod_cast lcmUpto_le_four ⌊x⌋₊
  have hl := Real.log_le_log (show (0:ℝ)<⌊x⌋₊.lcmUpto by exact_mod_cast Nat.lcmUpto_pos _) hb
  rw [Real.log_pow] at hl
  have h4 : Real.log 4 ≤ (7/5:ℝ) := by
    have hn : (4:ℝ) ≤ (1007/1000:ℝ)^200 := by norm_num
    have hh := Real.log_le_log (by norm_num : (0:ℝ)<4) hn
    rw [Real.log_pow] at hh
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1007/1000)]
  nlinarith only [hl, mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg ⌊x⌋₊),Nat.floor_le hx]

theorem psi_powers {x : ℝ} (hx : 1≤ x) : ψ x - θ x ≤ (21/5:ℝ)*√x := by
  have h (n : ℕ) (hn : 2≤ n) : ψ (x ^ (1 / (n:ℝ))) ≤ (7/5:ℝ)*√x := by
    grw [psi_sharp (by positivity), Real.sqrt_eq_rpow]
    gcongr; norm_cast
  linarith only [Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x,h 2 (by decide),h 3 (by decide),h 5 (by decide)]
end DyadicAP

open Finset Nat OMA.S_oeis_a192820
namespace NoeDyadic
noncomputable section

def WindowCondition := ∀ x : ℕ, ∃ z : ℕ, x/2 ≤ z ∧ ∀ y : ℕ, x ≤ y →
  halfCount z + x.primeCounting/7 ≤ halfCount y

theorem eventual_half (windows : WindowCondition) (k : ℕ) :
    ∃ t : ℕ, ∀ y : ℕ, t ≤ y → k ≤ halfCount y := by
  obtain ⟨x,hx⟩ := Nat.surjective_primeCounting (7*k)
  obtain ⟨z,_,hz⟩ := windows x
  refine ⟨x,?_⟩; intro y hy
  have h := hz y hy; rw [hx] at h; omega

theorem at_threshold (hw : WindowCondition) (k : ℕ) : ∀ y, R k ≤ y → k ≤ halfCount y :=
  Nat.sInf_mem (eventual_half hw k)

theorem half_step (x : ℕ) : halfCount (x+1) ≤ halfCount x + 1 := by
  have hm := Nat.monotone_primeCounting (show x/2≤(x+1)/2 by omega)
  have hc : (x+1).primeCounting ≤ x.primeCounting+1 := by
    change Nat.count Nat.Prime (x+1+1) ≤ Nat.count Nat.Prime (x+1)+1
    rw [Nat.count_succ]; split <;> omega
  unfold halfCount; omega

theorem threshold_value (hw : WindowCondition) {k : ℕ} (hk : 0 < k) : halfCount (R k) = k := by
  have hgood := at_threshold hw k
  have h0 : R k ≠ 0 := by
    intro h; have hbad := hgood 0 (by omega)
    simp [halfCount] at hbad; omega
  have hprev : ¬ k ≤ halfCount (R k-1) := by
    intro h
    have H : ∀ y, R k-1 ≤ y → k ≤ halfCount y := by
      intro y hy
      by_cases z : y = R k-1
      · simpa only [z] using h
      · exact hgood y (by omega)
    have hle : R k ≤ R k-1 := Nat.sInf_le H
    omega
  have last := half_step (R k-1)
  rw [show R k-1+1=R k by omega] at last
  have h := hgood (R k) le_rfl; omega

theorem guaranteed (hw : WindowCondition) (x n : ℕ) (hn : 7*n ≤ x.primeCounting) : n ≤ ramCount x := by
  classical
  obtain ⟨z,hz,cover⟩ := hw x
  let ks := Ioc (halfCount z) (halfCount z+n)
  have loc {k : ℕ} (hk : k∈ks) : R k∈(Ioc (x/2) x).filter IsRamanujanPrime := by
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hk
    have hpos : 0 < k := by omega
    have hright : R k ≤ x := by
      apply Nat.sInf_le
      intro y hy; have hy' := cover y hy; omega
    have hleft : x/2 < R k := by
      by_contra! h
      have hh := at_threshold hw k z (h.trans hz); omega
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hleft,hright⟩,k,hpos,rfl⟩
  have sub : ks.image R ⊆ (Ioc (x/2) x).filter IsRamanujanPrime := by
    intro a ha; obtain ⟨k,hk,rfl⟩ := mem_image.mp ha; exact loc hk
  have inj : Set.InjOn R (ks:Set ℕ) := by
    intro k hk j hj he
    have hk0 := (mem_Ioc.mp hk).1; have hj0 := (mem_Ioc.mp hj).1
    have u := threshold_value hw (by omega : 0 < k)
    have v := threshold_value hw (by omega : 0 < j)
    rwa [he,v,eq_comm] at u
  have h := card_le_card sub
  rw [Finset.card_image_iff.mpr inj] at h
  simpa [ks,ramCount] using h

theorem from_windows (hw : WindowCondition) (n : ℕ) :
    ∃ m : ℕ, IsLeast (Thresholds n) m ∧ Nat.primeCounting m ≤ 7*n := by
  obtain ⟨t,ht⟩ := Nat.surjective_primeCounting (7*n)
  have hm : t∈Thresholds n := by
    intro x hx; exact guaranteed hw x n (ht ▸ Nat.monotone_primeCounting hx)
  have ne : (Thresholds n).Nonempty := ⟨t,hm⟩
  exact ⟨sInf (Thresholds n), ⟨Nat.sInf_mem ne,fun _ hy => Nat.sInf_le hy⟩,
    (Nat.monotone_primeCounting (Nat.sInf_le hm)).trans_eq ht⟩
end
end NoeDyadic

open Finset Nat Real OMA.S_oeis_a192820
namespace NoeDyadic
noncomputable section

def LowCount := ∀ y : ℕ, 1048576 ≤ y → (464/1000:ℝ)*y ≤ (halfCount y:ℝ)*Real.log y
def HighCount := ∀ y : ℕ, 1048576 ≤ y → (halfCount y:ℝ)*Real.log ((y:ℝ)/2) ≤ (533/1000:ℝ)*y
def HighHalf := ∀ x : ℕ, 2097152 ≤ x →
  (halfCount (x/2):ℝ)*Real.log ((x:ℝ)/4) ≤ (533/1000:ℝ)*((x:ℝ)/2)
def PiBase := ∀ x : ℕ, 1048576 ≤ x → x < 2097152 → x.primeCounting*(21*694) ≤ 1180*x

theorem log_ratio {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (logx : 1 ≤ Real.log x) :
    x*Real.log y ≤ y*Real.log x := by
  have hy : 0 < y := hx.trans_le hxy
  have h := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at h
  have z := mul_le_mul_of_nonneg_right h hx.le
  simp only [sub_mul,div_mul_cancel₀ _ hx.ne',one_mul] at z
  nlinarith only [z,mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr logx)]

theorem move_upper {a C x y : ℝ} (hx : 0 < x) (hxy : x≤ y) (hl : 1≤ Real.log x)
    (ha : 0≤ a) (h : a*Real.log x ≤ C*x) : a*Real.log y ≤ C*y := by
  have hy := hx.trans_le hxy
  have h1 := mul_le_mul_of_nonneg_left (log_ratio hx hxy hl) ha
  have h2 := mul_le_mul_of_nonneg_left h hy.le
  apply (le_of_mul_le_mul_left (a:=x) _ hx)
  nlinarith only [h1,h2]

theorem move_lower {a C x y : ℝ} (hx : 0 < x) (hxy : x≤ y) (hl : 1≤ Real.log x)
    (ha : 0≤ a) (h : C*y ≤ a*Real.log y) : C*x ≤ a*Real.log x := by
  have hy := hx.trans_le hxy
  have h1 := mul_le_mul_of_nonneg_left (log_ratio hx hxy hl) ha
  have h2 := mul_le_mul_of_nonneg_left h hx.le
  apply (le_of_mul_le_mul_left (a:=y) _ hy)
  nlinarith only [h1,h2]

theorem big_log {x : ℝ} (hx : 1048576≤ x) (l2 : (69/100:ℝ)≤ Real.log 2) : 1≤ Real.log x := by
  have h := Real.log_le_log (show (0:ℝ)<(2:ℝ)^20 by positivity)
    (show (2:ℝ)^20≤ x by norm_num; exact hx)
  rw [Real.log_pow] at h; norm_num at h; linarith

theorem pi_upper (hb : PiBase) (high : HighCount)
    (l2 : (69/100:ℝ)≤ Real.log 2) (u2 : Real.log 2 ≤ 694/1000) :
    ∀ x : ℕ, 1048576 ≤ x → (x.primeCounting:ℝ)*Real.log x ≤ (118/100:ℝ)*x := by
  intro x; induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hx
    by_cases small : x < 2097152
    · have h := hb x hx small
      have h' : (x.primeCounting:ℝ)*(21*694) ≤ 1180*x := by exact_mod_cast h
      have upper := Real.log_le_log (show (0:ℝ) < x by exact_mod_cast (show 0 < x by omega))
        (show (x:ℝ)≤(2:ℝ)^21 by norm_num; exact_mod_cast (show x≤2097152 by omega))
      rw [Real.log_pow] at upper; norm_num at upper
      have mul := mul_le_mul_of_nonneg_left (by linarith only [upper,u2] :
        Real.log (x:ℝ) ≤ 21*(694/1000:ℝ)) (Nat.cast_nonneg (α:=ℝ) x.primeCounting)
      linarith
    · let k := x/2
      have hk : 1048576 ≤ k := by dsimp [k]; omega
      have hpos : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      have half : (k:ℝ)≤(x:ℝ)/2 := by
        have h : 2*k ≤ x := by dsimp [k]; omega
        have h' : (2:ℝ)*k ≤ x := by exact_mod_cast h
        linarith
      have ihk := ih k (by dsimp [k]; omega) hk
      have p := move_upper (a:=(k.primeCounting:ℝ)) hpos half
        (big_log (by exact_mod_cast hk) l2) (Nat.cast_nonneg _) ihk
      have d := high x hx
      have e : (x.primeCounting:ℝ) = (halfCount x:ℝ)+(k.primeCounting:ℝ) := by
        exact_mod_cast (Nat.sub_add_cancel (Nat.monotone_primeCounting (Nat.div_le_self x 2))).symm
      have lg := Real.log_le_log (show (0:ℝ)<(2:ℝ)^21 by positivity)
        (show (2:ℝ)^21≤ x by norm_num; exact_mod_cast (show 2097152≤ x by omega))
      rw [Real.log_pow] at lg; norm_num at lg
      have hd : (20/21:ℝ)*Real.log x ≤ Real.log ((x:ℝ)/2) := by
        rw [Real.log_div (by positivity) (by norm_num)]; linarith
      have multip := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α:=ℝ) x.primeCounting)
      have add : (x.primeCounting:ℝ)*Real.log ((x:ℝ)/2) ≤ (533/1000:ℝ)*x+(118/100:ℝ)*((x:ℝ)/2) := by
        rw [e,add_mul]; exact add_le_add d p
      linarith only [multip,add,Nat.cast_nonneg (α:=ℝ) x]

theorem large_windows (low : LowCount) (high : HighHalf)
    (pc : ∀ x : ℕ, 1048576 ≤ x → (x.primeCounting:ℝ)*Real.log x ≤ (118/100:ℝ)*x)
    (l2 : (69/100:ℝ)≤ Real.log 2) {x : ℕ} (hx : 4194304≤ x) :
    ∃ z : ℕ, x/2 ≤ z ∧ ∀ y : ℕ, x≤ y → halfCount z+x.primeCounting/7≤ halfCount y := by
  refine ⟨x/2,le_rfl,?_⟩; intro y hy
  have h1 := low y (by omega)
  have h2 := high x (by omega)
  have hpc := pc x (by omega)
  have hxR : (0:ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hlog := big_log (x:=(x:ℝ)) (by exact_mod_cast (show 1048576≤ x by omega)) l2
  have supply := move_lower hxR (show (x:ℝ)≤ y by exact_mod_cast hy) hlog
    (Nat.cast_nonneg (α:=ℝ) (halfCount y)) h1
  have lg := Real.log_le_log (show (0:ℝ)<(2:ℝ)^22 by positivity)
    (show (2:ℝ)^22≤ x by norm_num; exact_mod_cast hx)
  rw [Real.log_pow] at lg; norm_num at lg
  have hl : (20/22:ℝ)*Real.log x ≤ Real.log ((x:ℝ)/4) := by
    rw [Real.log_div hxR.ne' (by norm_num),show (4:ℝ)=2^2 by norm_num,Real.log_pow]
    norm_num; linarith
  have m := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) (halfCount (x/2)))
  have r : ((7:ℝ)*(halfCount (x/2)) + x.primeCounting)*Real.log x ≤
      (7:ℝ)*halfCount y*Real.log x := by
    linarith only [hpc,h2,m,supply,Nat.cast_nonneg (α:=ℝ) x]
  have rr := le_of_mul_le_mul_right r (by linarith : 0 < Real.log x)
  have n : 7*halfCount (x/2)+x.primeCounting ≤ 7*halfCount y := by exact_mod_cast rr
  omega

theorem tail_supply (low : LowCount) (l2 : (69/100:ℝ) ≤ Real.log 2)
    (u2 : Real.log 2 ≤ 694/1000) {y : ℕ} (hy : 4194304 ≤ y) : 127466 ≤ halfCount y := by
  have A := low y (by omega)
  have B := move_lower (x:=(4194304:ℝ)) (by norm_num) (by exact_mod_cast hy)
    (big_log (by norm_num) l2) (Nat.cast_nonneg (α:=ℝ) (halfCount y)) A
  rw [show (4194304:ℝ)=2^22 by norm_num,Real.log_pow] at B; norm_num at B
  by_contra! h
  have hn : (halfCount y:ℝ) ≤ 127465 := by exact_mod_cast (show halfCount y≤127465 by omega)
  have ub := mul_le_mul_of_nonneg_left u2 (Nat.cast_nonneg (α:=ℝ) (halfCount y))
  linarith
end
end NoeDyadic

namespace NoeDyadic.FiniteCheck
structure Px where
  x : ℕ
  p : ℕ
  deriving DecidableEq

def Px.sound (r : Px) := r.p = r.x.primeCounting
end NoeDyadic.FiniteCheck

open Nat
namespace NoeDyadic.FiniteCheck

def wheel : ℕ := 19715709508360953114374661372140832573527668916105872794926333060297871449651734582409991668843441820266278378118728485148168052527337670919674223469012969178672977227072795398306263493830356381829963553984977106476223553289236874490965490814683907479774989742598973059492724655933525009014366770606113797909787756429946279379148422779873023509692425578789431844457340362331184484513003069790241825471100067435615791316203952602424495432459080705440658240652502007397553198195118594362221080000427604407098288753451636312836956904634164235592657407712347190431248214702715894315629036857892557110457128346323257946583100638693178044822811318079790804932655795200315297303921003642387711141261860563345607520337980150595956420269786329953669494070024182468864254588770792312987994835613679486548183532710482875782243678422568782859055176331229157823021755575280190
private def factors : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039]
set_option maxRecDepth 8192 in
private theorem wheel_factors : wheel = factors.prod := by decide +kernel
private theorem factors_valid : factors.all (fun n => decide (0 < n ∧ n≤2048)) := by decide +kernel
private theorem bounded_prime_factor {p : ℕ} (hp : p.Prime) (l : List ℕ)
    (all : ∀ n ∈ l, 0 < n ∧ n≤2048) (hd : p∣l.prod) : p≤2048 := by
  induction l with
  | nil => simp at hd; exact (hp.ne_one hd).elim
  | cons n rest ih =>
    rw [List.prod_cons] at hd
    rcases hp.dvd_mul.mp hd with hn|ht
    · obtain ⟨hl,hu⟩ := all n (by simp); exact (Nat.le_of_dvd hl hn).trans hu
    · exact ih (fun q hq => all q (by simp [hq])) ht
private def covers (p : ℕ) := decide (p ≤ 1 ∨ 1 < p.gcd wheel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem small_factors : rows covers 0 2049 := by decide +kernel

theorem divides_wheel {p : ℕ} (h : p.Prime) : p ∣ wheel ↔ p ≤ 2048 := by
  constructor
  · intro hd; rw [wheel_factors] at hd
    exact bounded_prime_factor h factors (fun n hn => of_decide_eq_true (List.all_eq_true.mp factors_valid n hn)) hd
  · intro hp
    have H := of_decide_eq_true (show covers p from rows_sound small_factors (Nat.zero_le p) (by omega))
    change p ≤ 1 ∨ 1 < p.gcd wheel at H
    rcases H with small|large
    · exact (h.one_lt.not_ge small).elim
    by_contra hn
    have cop := h.coprime_iff_not_dvd.mpr hn
    rw [cop.gcd_eq_one] at large; omega

private theorem wheel_small : 9699690 ∣ wheel := by decide +kernel

def test (n : ℕ) : Bool :=
  if n≤2048 then decide n.Prime else decide (Nat.gcd n 9699690=1) && decide (Nat.gcd n wheel=1)

theorem test_spec {n : ℕ} (h : n≤4194304) : test n ↔ n.Prime := by
  by_cases hn : n≤2048
  · simp [test,hn]
  simp only [test,if_neg hn,Bool.and_eq_true_iff,decide_eq_true_eq]
  have redundant : n.gcd 9699690=1 ∧ n.gcd wheel=1 ↔ n.gcd wheel=1 :=
    ⟨And.right, fun h => ⟨(show n.Coprime wheel from h).coprime_dvd_right wheel_small,h⟩⟩
  rw [redundant]
  change n.Coprime wheel ↔ n.Prime
  constructor
  · intro hc
    by_contra hp
    have hl := Nat.minFac_sq_le_self (show 0 < n by omega) hp
    have hprime := Nat.minFac_prime (show n≠1 by omega)
    have hb : n.minFac≤2048 := by by_contra! hh; nlinarith only [hl,h,sq_nonneg (n.minFac-2049:ℤ),hh]
    have hd := Nat.dvd_gcd (Nat.minFac_dvd n) ((divides_wheel hprime).2 hb)
    rw [hc.gcd_eq_one] at hd
    exact hprime.ne_one (Nat.dvd_one.mp hd)
  · intro hp; exact hp.coprime_iff_not_dvd.mpr (fun hd => hn ((divides_wheel hp).1 hd))

def countFrom (base : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | k+1, acc => countFrom base k (acc+(test (base+(k+1))).toNat)

theorem test_step {n : ℕ} (h : n+1 ≤ 4194304) :
    (n+1).primeCounting = n.primeCounting + (test (n+1)).toNat := by
  change Nat.count Nat.Prime (n+1+1) = Nat.count Nat.Prime (n+1) + _
  rw [Nat.count_succ]
  cases e : test (n+1)
  · have hn : ¬ (n+1).Prime := by intro hp; have hh := (test_spec h).2 hp; simp [e] at hh
    simp [hn]
  · have hp := (test_spec h).1 e
    simp [hp]

theorem countFrom_sound (base k acc : ℕ) (h : base+k ≤ 4194304) :
    countFrom base k acc + base.primeCounting = acc + (base+k).primeCounting := by
  induction k generalizing acc with
  | zero => simp [countFrom]
  | succ k ih =>
    rw [countFrom,ih _ (by omega),← Nat.add_assoc base k 1,test_step (by omega)]
    omega

def link (l h : Px) : Bool := decide (l.x ≤ h.x ∧ h.x ≤ 4194304 ∧
  countFrom l.x (h.x-l.x) l.p=h.p)

def chain (l : Px) : List Px → Bool
  | [] => true
  | r::rs => link l r && chain r rs

theorem link_sound {l h : Px} (hl : l.sound) (hm : link l h) : h.sound := by
  obtain ⟨le,cap,hp⟩ := of_decide_eq_true hm
  have he : l.x+(h.x-l.x)=h.x := by omega
  have z := countFrom_sound l.x (h.x-l.x) l.p (by omega)
  rw [hp,he,← hl] at z; exact Nat.add_left_cancel (by omega : l.p+h.p=l.p+h.x.primeCounting)

theorem chain_sound {l : Px} {rs : List Px} (hl : l.sound) (hc : chain l rs) :
    ∀ r ∈ rs, r.sound := by
  induction rs generalizing l with
  | nil => simp
  | cons h t ih =>
    obtain ⟨s,c⟩ := Bool.and_eq_true_iff.mp hc
    have hh := link_sound hl s
    intro r hr; rcases List.mem_cons.mp hr with e|ht
    · simpa [e] using hh
    · exact ih hh c r ht
end NoeDyadic.FiniteCheck

open Nat
namespace NoeDyadic.FiniteCheck
namespace Sieve

/- The mask has a set bit at the first 2^h nonnegative multiples of p. -/
def pattern (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | h+1 => let a := pattern p h; a ||| (a <<< (p*2^h))

theorem pattern_spec {p : ℕ} (hp : 0 < p) (h i : ℕ) :
    (pattern p h).testBit i ↔ p ∣ i ∧ i < p*2^h := by
  induction h generalizing i with
  | zero =>
    simp only [pattern, pow_zero, mul_one]
    rw [show (1:ℕ).testBit i = decide (i=0) by cases i <;> simp [Nat.testBit_succ]]
    simp only [decide_eq_true_eq]
    constructor
    · rintro rfl; exact ⟨dvd_zero _,hp⟩
    · rintro ⟨hd,hs⟩
      by_contra hn
      exact hs.not_ge (Nat.le_of_dvd (by omega) hd)
  | succ h ih =>
    let t := p*2^h
    have dt : p ∣ t := dvd_mul_right _ _
    have ht : p*2^(h+1) = t+t := by simp [t,pow_succ]; ring
    simp only [pattern,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,
      Bool.and_eq_true,decide_eq_true_eq,ih,ht]
    change (p ∣ i ∧ i < t) ∨ (t ≤ i ∧ p ∣ i-t ∧ i-t < t) ↔ _
    by_cases small : i < t
    · constructor
      · rintro (a|a)
        · exact ⟨a.1,by omega⟩
        · omega
      · rintro ⟨hd,_⟩; exact Or.inl ⟨hd,small⟩
    · have le : t ≤ i := by omega
      have eq : i = (i-t)+t := by omega
      constructor
      · rintro (a|a)
        · omega
        · refine ⟨?_,by omega⟩; rw [eq]; exact dvd_add a.2.1 dt
      · rintro ⟨hd,hh⟩
        exact Or.inr ⟨le,Nat.dvd_sub hd dt,by omega⟩

abbrev Row := ℕ × ℕ
def marks (base : ℕ) : List Row → ℕ
  | [] => 0
  | (p,h)::xs => (pattern p h >>> (base%p)) ||| marks base xs

theorem marks_spec (xs : List Row) (valid : ∀ r ∈ xs, 0 < r.1 ∧ 2048+r.1 ≤ r.1*2^r.2)
    (base i : ℕ) (hi : i < 2048) : (marks base xs).testBit i ↔ ∃ r ∈ xs, r.1 ∣ base+i := by
  induction xs with
  | nil => simp [marks]
  | cons r rs ih =>
    obtain ⟨p,h⟩ := r
    obtain ⟨hp,cap⟩ := valid (p,h) (by simp)
    change 0 < p at hp
    change 2048+p ≤ p*2^h at cap
    have bound := Nat.mod_lt base hp
    have equiv : p ∣ base%p+i ↔ p ∣ base+i := by
      rw [Nat.dvd_iff_mod_eq_zero,Nat.dvd_iff_mod_eq_zero,Nat.mod_add_mod]
    simp only [marks,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftRight,
      pattern_spec hp,ih (fun r hr => valid r (by simp [hr]))]
    have fits : base%p+i < p*2^h := by omega
    simp [fits,equiv]

def countBits (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => countBits x k + (x.testBit k).toNat

theorem countBits_add (x a b : ℕ) :
    countBits x (a+b) = countBits x a + countBits (x >>> a) b := by
  induction b with
  | zero => simp [countBits]
  | succ b ih =>
    rw [Nat.add_succ,countBits,countBits,ih,Nat.testBit_shiftRight,Nat.add_assoc]

theorem lowByte (x : ℕ) : countBits (x%256) 8 = countBits x 8 := by
  have aux (k : ℕ) (hk : k≤8) : countBits (x%2^8) k = countBits x k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [countBits,countBits,ih (by omega),Nat.testBit_mod_two_pow]; simp [show k<8 by omega]
  exact aux 8 le_rfl


end Sieve
end NoeDyadic.FiniteCheck

open Nat
namespace NoeDyadic.FiniteCheck
namespace Sieve
private def lookup (x : ℕ) := (95125173855764218123276304889944061997689682402263585766959741291920687686033329201817409157123347502415384089435969498586180241031507595463600295898153685276653211633572815512294064538494957912327413386667662218713394765509704508661031522276467630197481635010039778342554499416459730172574551513689147646224 >>> (4*x)) % 16
private def byteOK (x : ℕ) := decide (lookup x = countBits x 8)
private theorem bytes_verified : rows byteOK 0 256 := by decide +kernel
def octets (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => lookup ((x >>> (8*k))%256) + octets x k

theorem octets_spec (x k : ℕ) : octets x k = countBits x (8*k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let y := x >>> (8*k)
    have h := rows_sound bytes_verified (Nat.zero_le (y%256)) (Nat.mod_lt y (by decide : 0<256))
    have q : lookup (y%256) = countBits y 8 := (of_decide_eq_true h).trans (lowByte y)
    rw [octets,ih,Nat.mul_succ,countBits_add, Nat.add_comm]
    exact congrArg (countBits x (8*k) + ·) q

def ones (x len : ℕ) := octets x (len/8) + countBits (x >>> (8*(len/8))) (len%8)
theorem ones_spec (x len : ℕ) : ones x len = countBits x len := by
  rw [ones,octets_spec,← countBits_add]; congr 1; omega


end Sieve
end NoeDyadic.FiniteCheck

open Nat
namespace NoeDyadic.FiniteCheck
namespace Sieve
private def smallTrial (n : ℕ) := (List.range 44).all (fun i => decide (n = i+2 ∨ n%(i+2) ≠ 0))

private theorem trial_prime {n : ℕ} (h : smallTrial n) (lo : 2≤ n) (hi : n≤2048) : n.Prime := by
  by_contra hn
  have sq := Nat.minFac_sq_le_self (by omega : 0 < n) hn
  have hp := Nat.minFac_prime (by omega : n≠1)
  have bd : n.minFac ≤ 45 := by by_contra! hh; nlinarith only [sq,hi,sq_nonneg (n.minFac-46:ℤ),hh]
  have two := hp.two_le
  have k := of_decide_eq_true (List.all_eq_true.mp h (n.minFac-2) (List.mem_range.mpr (by omega)))
  have add : n.minFac-2+2 = n.minFac := by omega
  change n = n.minFac-2+2 ∨ n%(n.minFac-2+2) ≠ 0 at k
  rw [add] at k
  rcases k with eq|no
  · exact hn (eq ▸ hp)
  · exact no (Nat.dvd_iff_mod_eq_zero.mp (Nat.minFac_dvd n))

private def goodRow (r : Row) := decide (2≤ r.1 ∧ r.1 ≤ 2048 ∧ 2048+r.1 ≤ r.1*2^r.2) && smallTrial r.1
private def group0 : List Row := [(2,11),(3,10),(5,9),(7,9),(11,8),(13,8),(17,7),(19,7),(23,7),(29,7),(31,7),(37,6)]
private theorem groupOK0 : group0.all goodRow := by decide +kernel
private def group1 : List Row := [(41,6),(43,6),(47,6),(53,6),(59,6),(61,6),(67,5),(71,5),(73,5),(79,5),(83,5),(89,5)]
private theorem groupOK1 : group1.all goodRow := by decide +kernel
private def group2 : List Row := [(97,5),(101,5),(103,5),(107,5),(109,5),(113,5),(127,5),(131,5),(137,4),(139,4),(149,4),(151,4)]
private theorem groupOK2 : group2.all goodRow := by decide +kernel
private def group3 : List Row := [(157,4),(163,4),(167,4),(173,4),(179,4),(181,4),(191,4),(193,4),(197,4),(199,4),(211,4),(223,4)]
private theorem groupOK3 : group3.all goodRow := by decide +kernel
private def group4 : List Row := [(227,4),(229,4),(233,4),(239,4),(241,4),(251,4),(257,4),(263,4),(269,4),(271,4),(277,4),(281,4)]
private theorem groupOK4 : group4.all goodRow := by decide +kernel
private def group5 : List Row := [(283,4),(293,3),(307,3),(311,3),(313,3),(317,3),(331,3),(337,3),(347,3),(349,3),(353,3),(359,3)]
private theorem groupOK5 : group5.all goodRow := by decide +kernel
private def group6 : List Row := [(367,3),(373,3),(379,3),(383,3),(389,3),(397,3),(401,3),(409,3),(419,3),(421,3),(431,3),(433,3)]
private theorem groupOK6 : group6.all goodRow := by decide +kernel
private def group7 : List Row := [(439,3),(443,3),(449,3),(457,3),(461,3),(463,3),(467,3),(479,3),(487,3),(491,3),(499,3),(503,3)]
private theorem groupOK7 : group7.all goodRow := by decide +kernel
private def group8 : List Row := [(509,3),(521,3),(523,3),(541,3),(547,3),(557,3),(563,3),(569,3),(571,3),(577,3),(587,3),(593,3)]
private theorem groupOK8 : group8.all goodRow := by decide +kernel
private def group9 : List Row := [(599,3),(601,3),(607,3),(613,3),(617,3),(619,3),(631,3),(641,3),(643,3),(647,3),(653,3),(659,3)]
private theorem groupOK9 : group9.all goodRow := by decide +kernel
private def group10 : List Row := [(661,3),(673,3),(677,3),(683,2),(691,2),(701,2),(709,2),(719,2),(727,2),(733,2),(739,2),(743,2)]
private theorem groupOK10 : group10.all goodRow := by decide +kernel
private def group11 : List Row := [(751,2),(757,2),(761,2),(769,2),(773,2),(787,2),(797,2),(809,2),(811,2),(821,2),(823,2),(827,2)]
private theorem groupOK11 : group11.all goodRow := by decide +kernel
private def group12 : List Row := [(829,2),(839,2),(853,2),(857,2),(859,2),(863,2),(877,2),(881,2),(883,2),(887,2),(907,2),(911,2)]
private theorem groupOK12 : group12.all goodRow := by decide +kernel
private def group13 : List Row := [(919,2),(929,2),(937,2),(941,2),(947,2),(953,2),(967,2),(971,2),(977,2),(983,2),(991,2),(997,2)]
private theorem groupOK13 : group13.all goodRow := by decide +kernel
private def group14 : List Row := [(1009,2),(1013,2),(1019,2),(1021,2),(1031,2),(1033,2),(1039,2),(1049,2),(1051,2),(1061,2),(1063,2),(1069,2)]
private theorem groupOK14 : group14.all goodRow := by decide +kernel
private def group15 : List Row := [(1087,2),(1091,2),(1093,2),(1097,2),(1103,2),(1109,2),(1117,2),(1123,2),(1129,2),(1151,2),(1153,2),(1163,2)]
private theorem groupOK15 : group15.all goodRow := by decide +kernel
private def group16 : List Row := [(1171,2),(1181,2),(1187,2),(1193,2),(1201,2),(1213,2),(1217,2),(1223,2),(1229,2),(1231,2),(1237,2),(1249,2)]
private theorem groupOK16 : group16.all goodRow := by decide +kernel
private def group17 : List Row := [(1259,2),(1277,2),(1279,2),(1283,2),(1289,2),(1291,2),(1297,2),(1301,2),(1303,2),(1307,2),(1319,2),(1321,2)]
private theorem groupOK17 : group17.all goodRow := by decide +kernel
private def group18 : List Row := [(1327,2),(1361,2),(1367,2),(1373,2),(1381,2),(1399,2),(1409,2),(1423,2),(1427,2),(1429,2),(1433,2),(1439,2)]
private theorem groupOK18 : group18.all goodRow := by decide +kernel
private def group19 : List Row := [(1447,2),(1451,2),(1453,2),(1459,2),(1471,2),(1481,2),(1483,2),(1487,2),(1489,2),(1493,2),(1499,2),(1511,2)]
private theorem groupOK19 : group19.all goodRow := by decide +kernel
private def group20 : List Row := [(1523,2),(1531,2),(1543,2),(1549,2),(1553,2),(1559,2),(1567,2),(1571,2),(1579,2),(1583,2),(1597,2),(1601,2)]
private theorem groupOK20 : group20.all goodRow := by decide +kernel
private def group21 : List Row := [(1607,2),(1609,2),(1613,2),(1619,2),(1621,2),(1627,2),(1637,2),(1657,2),(1663,2),(1667,2),(1669,2),(1693,2)]
private theorem groupOK21 : group21.all goodRow := by decide +kernel
private def group22 : List Row := [(1697,2),(1699,2),(1709,2),(1721,2),(1723,2),(1733,2),(1741,2),(1747,2),(1753,2),(1759,2),(1777,2),(1783,2)]
private theorem groupOK22 : group22.all goodRow := by decide +kernel
private def group23 : List Row := [(1787,2),(1789,2),(1801,2),(1811,2),(1823,2),(1831,2),(1847,2),(1861,2),(1867,2),(1871,2),(1873,2),(1877,2)]
private theorem groupOK23 : group23.all goodRow := by decide +kernel
private def group24 : List Row := [(1879,2),(1889,2),(1901,2),(1907,2),(1913,2),(1931,2),(1933,2),(1949,2),(1951,2),(1973,2),(1979,2),(1987,2)]
private theorem groupOK24 : group24.all goodRow := by decide +kernel
private def group25 : List Row := [(1993,2),(1997,2),(1999,2),(2003,2),(2011,2),(2017,2),(2027,2),(2029,2),(2039,2)]
private theorem groupOK25 : group25.all goodRow := by decide +kernel
def primes : List Row := group0 ++ group1 ++ group2 ++ group3 ++ group4 ++ group5 ++ group6 ++ group7 ++ group8 ++ group9 ++ group10 ++ group11 ++ group12 ++ group13 ++ group14 ++ group15 ++ group16 ++ group17 ++ group18 ++ group19 ++ group20 ++ group21 ++ group22 ++ group23 ++ group24 ++ group25
private theorem join_good {a b : List Row} (ha : a.all goodRow) (hb : b.all goodRow) : (a++b).all goodRow := by simp [List.all_append,ha,hb]
set_option maxHeartbeats 5000000 in
private theorem goodPrimes : primes.all goodRow :=
  join_good (a:=group0) groupOK0 (join_good (a:=group1) groupOK1 (join_good (a:=group2) groupOK2 (join_good (a:=group3) groupOK3 (join_good (a:=group4) groupOK4 (join_good (a:=group5) groupOK5 (join_good (a:=group6) groupOK6 (join_good (a:=group7) groupOK7 (join_good (a:=group8) groupOK8 (join_good (a:=group9) groupOK9 (join_good (a:=group10) groupOK10 (join_good (a:=group11) groupOK11 (join_good (a:=group12) groupOK12 (join_good (a:=group13) groupOK13 (join_good (a:=group14) groupOK14 (join_good (a:=group15) groupOK15 (join_good (a:=group16) groupOK16 (join_good (a:=group17) groupOK17 (join_good (a:=group18) groupOK18 (join_good (a:=group19) groupOK19 (join_good (a:=group20) groupOK20 (join_good (a:=group21) groupOK21 (join_good (a:=group22) groupOK22 (join_good (a:=group23) groupOK23 (join_good (a:=group24) groupOK24 (groupOK25)))))))))))))))))))))))))

theorem row_spec {r : Row} (hr : r ∈ primes) :
    r.1.Prime ∧ r.1 ≤ 2048 ∧ 2048+r.1 ≤ r.1*2^r.2 :=
  by
  obtain ⟨bounds,cert⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp goodPrimes r hr)
  obtain ⟨lo,hi,cap⟩ := of_decide_eq_true bounds
  exact ⟨trial_prime cert lo hi,hi,cap⟩

set_option maxRecDepth 8192 in
private theorem rows_product : (primes.map Prod.fst).prod = wheel := by decide +kernel

theorem divisor_row {p : ℕ} (hp : p.Prime) (xs : List Row)
    (valid : ∀ r ∈ xs, r.1.Prime) (hd : p ∣ (xs.map Prod.fst).prod) :
    ∃ r ∈ xs, r.1=p := by
  induction xs with
  | nil => simp at hd; exact (hp.ne_one hd).elim
  | cons r rs ih =>
    simp only [List.map_cons,List.prod_cons] at hd
    rcases hp.dvd_mul.mp hd with d|d
    · exact ⟨r,by simp,((Nat.prime_dvd_prime_iff_eq hp (valid r (by simp))).mp d).symm⟩
    · obtain ⟨s,hs,eq⟩ := ih (fun s hs => valid s (by simp [hs])) d
      exact ⟨s,by simp [hs],eq⟩

theorem in_rows {p : ℕ} (hp : p.Prime) (small : p ≤ 2048) : ∃ r ∈ primes, r.1=p := by
  apply divisor_row hp primes (fun r hr => (row_spec hr).1)
  rw [rows_product]; exact (divides_wheel hp).2 small


end Sieve
end NoeDyadic.FiniteCheck

open Nat
namespace NoeDyadic.FiniteCheck
namespace Sieve
theorem bit_composite {base i : ℕ} (start : 2048 < base) (last : base+i ≤ 4194304) (hi : i<2048) :
    (marks base primes).testBit i ↔ ¬ (base+i).Prime := by
  rw [marks_spec primes (fun r hr => ⟨(row_spec hr).1.pos,(row_spec hr).2.2⟩) base i hi]
  constructor
  · rintro ⟨r,hr,hd⟩ pr
    have eq := (Nat.prime_dvd_prime_iff_eq (row_spec hr).1 pr).mp hd
    have sm := (row_spec hr).2.1; omega
  · intro hn
    have hmin := Nat.minFac_sq_le_self (show 0 < base+i by omega) hn
    have hprime := Nat.minFac_prime (show base+i≠1 by omega)
    have hb : (base+i).minFac ≤ 2048 := by
      by_contra! hh
      nlinarith only [hmin,last,sq_nonneg ((base+i).minFac-2049:ℤ),hh]
    obtain ⟨r,hr,he⟩ := in_rows hprime hb
    exact ⟨r,hr,he ▸ Nat.minFac_dvd _⟩

theorem segment_spec (l k : ℕ) (hl : 2048 ≤ l) (hk : k≤2048) (cap : l+k≤4194304) :
    (l+k).primeCounting + countBits (marks (l+1) primes) k = l.primeCounting+k := by
  induction k with
  | zero => simp [countBits]
  | succ k ih =>
    have prev := ih (by omega) (by omega)
    have eq := bit_composite (base:=l+1) (i:=k) (by omega) (by omega) (by omega)
    rw [Nat.add_succ,test_step (by omega),countBits]
    have ts := test_spec (n:=l+k+1) (by omega)
    have id : l+1+k = l+k+1 := by omega
    rw [id] at eq
    have pair : (test (l+k+1)).toNat + ((marks (l+1) primes).testBit k).toNat = 1 := by
      by_cases prime : (l+k+1).Prime
      · have ht := ts.mpr prime
        have hf : (marks (l+1) primes).testBit k = false := by
          cases e : (marks (l+1) primes).testBit k
          · rfl
          · exact (eq.mp e prime).elim
        simp [ht,hf]
      · have ht := eq.mpr prime
        have hf : test (l+k+1) = false := by
          cases e : test (l+k+1)
          · rfl
          · exact (prime (ts.mp e)).elim
        simp [ht,hf]
    omega

def shortLink (l h : Px) := if l.x < 2048 then link l h else
  decide (l.x ≤ h.x ∧ h.x ≤ 4194304 ∧ h.x-l.x ≤ 2048 ∧
    h.p + ones (marks (l.x+1) primes) (h.x-l.x) = l.p + (h.x-l.x))

theorem shortLink_sound {l h : Px} (hl : l.sound) (hm : shortLink l h) : h.sound := by
  by_cases hx : l.x < 2048
  · exact link_sound hl (by simpa [shortLink,hx] using hm)
  · simp only [shortLink,hx,if_false,decide_eq_true_eq] at hm
    obtain ⟨le,cap,len,numeric⟩ := hm
    have result := segment_spec l.x (h.x-l.x) (by omega) len (by omega)
    rw [ones_spec] at numeric
    have add : l.x+(h.x-l.x)=h.x := by omega
    rw [add,← hl] at result; unfold Px.sound; omega

def shortChain (l : Px) : List Px → Bool
  | [] => true
  | h::xs => shortLink l h && shortChain h xs

theorem shortChain_sound {l : Px} {xs : List Px} (start : l.sound) (ok : shortChain l xs) :
    ∀ r ∈ xs, r.sound := by
  induction xs generalizing l with
  | nil => simp
  | cons h xs ih =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    have valid := shortLink_sound start a
    intro r hr
    rcases List.mem_cons.mp hr with e|inTail
    · simpa [e] using valid
    · exact ih valid b r inTail

end Sieve
end NoeDyadic.FiniteCheck

open Nat
namespace NoeDyadic.FiniteCheck.Sieve

/- Select the low bit of each base-65536 digit. -/
def stripe : ℕ → ℕ
  | 0 => 0
  | k+1 => 1 + 65536 * stripe k

def stripeCount (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => (x.testBit 0).toNat + stripeCount (x >>> 16) k

private theorem stripeCount_le (x k : ℕ) : stripeCount x k ≤ k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    have h := ih (x >>> 16)
    cases e : x.testBit 0 <;> simp [stripeCount,e] <;> omega

theorem stripe_mod (x k : ℕ) (bound : k ≤ 2048) :
    (x &&& stripe k) % 65535 = stripeCount x k := by
  induction k generalizing x with
  | zero => simp [stripe,stripeCount]
  | succ k ih =>
    have ih' := ih (x >>> 16) (by omega)
    have small := stripeCount_le (x >>> 16) k
    have low : (x &&& stripe (k+1)) % 65536 = x % 2 := by
      change (x &&& stripe (k+1)) % (2^16) = _
      rw [Nat.and_mod_two_pow]
      change (x % 65536 &&& ((1 + 65536 * stripe k) % 65536)) = _
      rw [show (1 + 65536 * stripe k)%65536=1 by omega,Nat.and_one_is_mod]
      omega
    have high : (x &&& stripe (k+1)) / 65536 = (x >>> 16) &&& stripe k := by
      change (x &&& stripe (k+1)) / 2^16 = _
      rw [Nat.and_div_two_pow,Nat.shiftRight_eq_div_pow]
      congr 1; change (1+65536*stripe k)/65536 = _; omega
    have frac := Nat.mod_add_div (x &&& stripe (k+1)) 65536
    rw [low,high] at frac
    rw [stripeCount]
    rcases Nat.mod_two_eq_zero_or_one x with h|h <;>
      simp [Nat.testBit_zero,h] <;> omega

def columns (x k : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => columns x k j + stripeCount (x >>> j) k

theorem columnStep (x k j : ℕ) :
    columns x (k+1) j = countBits x j + columns (x >>> 16) k j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [columns,ih,stripeCount,countBits,Nat.testBit_shiftRight]
    simp only [Nat.add_zero,← Nat.shiftRight_add]
    rw [Nat.add_comm j 16]; omega

theorem columnSum (x k : ℕ) : columns x k 16 = countBits x (16*k) := by
  induction k generalizing x with
  | zero =>
    have h (j : ℕ) : columns x 0 j = 0 := by
      induction j with
      | zero => rfl
      | succ j ih => simp [columns,ih,stripeCount]
    exact h 16
  | succ k ih =>
    rw [columnStep,ih,show 16*(k+1) = 16+16*k by omega,countBits_add]

def maskedColumns (x mask : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => maskedColumns x mask j + ((x >>> j) &&& mask) % 65535

theorem masked_eq (x k j : ℕ) (hk : k≤2048) :
    maskedColumns x (stripe k) j = columns x k j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [maskedColumns,columns,ih,stripe_mod _ _ hk]

theorem lowCount (x len : ℕ) (a : ℕ) :
    countBits (x % 2^len) a = countBits x (min len a) := by
  induction a with
  | zero => simp [countBits]
  | succ k ih =>
    rw [countBits,ih,Nat.testBit_mod_two_pow]
    by_cases h : k < len
    · simp [h, min_eq_right (by omega : k ≤ len),countBits]
    · simp [h,min_eq_left (by omega : len≤ k),min_eq_left (by omega : len≤ k+1)]

def columnOnes (x len : ℕ) := maskedColumns (x%2^len) (stripe 128) 16
theorem columnOnes_spec (x len : ℕ) (h : len≤2048) : columnOnes x len = countBits x len := by
  rw [columnOnes,masked_eq _ _ _ (by decide),columnSum,lowCount]
  rw [min_eq_left h]

theorem stripe_closed (k : ℕ) : 65535 * stripe k + 1 = 65536^k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [stripe,pow_succ,← ih]; omega

def wideOnes (x len : ℕ) := maskedColumns (x%2^len) ((65536^2048-1)/65535) 16
theorem wideOnes_spec (x len : ℕ) (h : len≤32768) : wideOnes x len = countBits x len := by
  have eq : (65536^2048-1)/65535 = stripe 2048 := by have := stripe_closed 2048; omega
  rw [wideOnes,eq,masked_eq _ _ _ (by decide),columnSum,lowCount,min_eq_left h]

end NoeDyadic.FiniteCheck.Sieve

open Nat
namespace NoeDyadic.FiniteCheck.Sieve
theorem marks_spec_general {width : ℕ} (xs : List Row) (valid : ∀ r ∈ xs, 0 < r.1 ∧ width+r.1 ≤ r.1*2^r.2)
    (base i : ℕ) (hi : i < width) : (marks base xs).testBit i ↔ ∃ r ∈ xs, r.1 ∣ base+i := by
  induction xs with
  | nil => simp [marks]
  | cons r rs ih =>
    obtain ⟨p,h⟩ := r
    obtain ⟨hp,cap⟩ := valid (p,h) (by simp)
    change 0 < p at hp
    change width+p ≤ p*2^h at cap
    have bound := Nat.mod_lt base hp
    have equiv : p ∣ base%p+i ↔ p ∣ base+i := by
      rw [Nat.dvd_iff_mod_eq_zero,Nat.dvd_iff_mod_eq_zero,Nat.mod_add_mod]
    simp only [marks,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftRight,
      pattern_spec hp,ih (fun r hr => valid r (by simp [hr]))]
    have fits : base%p+i < p*2^h := by omega
    simp [fits,equiv]


def wideRows := primes.map (fun r => (r.1,r.2+4))
theorem wide_spec {base i : ℕ} (start : 2048 < base) (last : base+i ≤ 4194304) (hi : i<32768) :
    (marks base wideRows).testBit i ↔ ¬ (base+i).Prime := by
  have rv : ∀ r ∈ wideRows, 0 < r.1 ∧ 32768+r.1 ≤ r.1*2^r.2 := by
    intro r hr
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    have H := row_spec hs
    refine ⟨H.1.pos,?_⟩
    change 32768 + s.1 ≤ s.1 * 2^(s.2+4)
    rw [pow_add,← Nat.mul_assoc]
    have := H.2.2
    change _ ≤ _ * 16; omega
  rw [marks_spec_general wideRows rv base i hi]
  constructor
  · rintro ⟨r,hr,d⟩ pr
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    have eq := (Nat.prime_dvd_prime_iff_eq (row_spec hs).1 pr).mp d
    have sm := (row_spec hs).2.1; omega
  · intro hn
    have hmin := Nat.minFac_sq_le_self (show 0 < base+i by omega) hn
    have hprime := Nat.minFac_prime (show base+i≠1 by omega)
    have hb : (base+i).minFac ≤ 2048 := by
      by_contra! hh
      nlinarith only [hmin,last,sq_nonneg ((base+i).minFac-2049:ℤ),hh]
    obtain ⟨r,hr,he⟩ := in_rows hprime hb
    exact ⟨(r.1,r.2+4),List.mem_map.mpr ⟨r,hr,rfl⟩,he ▸ Nat.minFac_dvd _⟩
theorem wide_segment (l k : ℕ) (hl : 2048 ≤ l) (hk : k≤32768) (cap : l+k≤4194304) :
    (l+k).primeCounting + countBits (marks (l+1) wideRows) k = l.primeCounting+k := by
  induction k with
  | zero => simp [countBits]
  | succ k ih =>
    have prev := ih (by omega) (by omega)
    have eq := wide_spec (base:=l+1) (i:=k) (by omega) (by omega) (by omega)
    rw [Nat.add_succ,test_step (by omega),countBits]
    have ts := test_spec (n:=l+k+1) (by omega)
    have id : l+1+k = l+k+1 := by omega
    rw [id] at eq
    have pair : (test (l+k+1)).toNat + ((marks (l+1) wideRows).testBit k).toNat = 1 := by
      by_cases prime : (l+k+1).Prime
      · have ht := ts.mpr prime
        have hf : (marks (l+1) wideRows).testBit k = false := by
          cases e : (marks (l+1) wideRows).testBit k
          · rfl
          · exact (eq.mp e prime).elim
        simp [ht,hf]
      · have ht := eq.mpr prime
        have hf : test (l+k+1) = false := by
          cases e : test (l+k+1)
          · rfl
          · exact (prime (ts.mp e)).elim
        simp [ht,hf]
    omega


def hit (l h : Px) (mask : ℕ) := decide (
  l.x ≤ h.x ∧ h.x ≤ 4194304 ∧ h.x-l.x ≤ 32768 ∧
  h.p + wideOnes mask (h.x-l.x) = l.p + (h.x-l.x))
def wideBatch (l : Px) (xs : List Px) :=
  if l.x < 2048 then shortChain l xs else xs.all (fun r => hit l r (marks (l.x+1) wideRows))
theorem wideBatch_sound {l : Px} {xs : List Px} (start : l.sound) (ok : wideBatch l xs) :
    ∀ r ∈ xs, r.sound := by
  by_cases small : l.x < 2048
  · exact shortChain_sound start (by simpa [wideBatch,small] using ok)
  · simp only [wideBatch,small,if_false] at ok
    intro r hr
    obtain ⟨le,cap,len,numeric⟩ := of_decide_eq_true (List.all_eq_true.mp ok r hr)
    have res := wide_segment l.x (r.x-l.x) (by omega) len (by omega)
    rw [wideOnes_spec _ _ len] at numeric
    have add : l.x+(r.x-l.x)=r.x := by omega
    rw [add,← start] at res; unfold Px.sound; omega
end NoeDyadic.FiniteCheck.Sieve

open Nat
namespace NoeDyadic.FiniteCheck.Sieve
def primeMask (xs : List Row) : ℕ := xs.foldr (fun r acc => (1 <<< r.1) ||| acc) 0

theorem primeMask_spec (xs : List Row) (i : ℕ) :
    (primeMask xs).testBit i ↔ ∃ r ∈ xs, r.1 = i := by
  induction xs with
  | nil => simp [primeMask]
  | cons r rs ih =>
    change (((1:ℕ) <<< r.1) ||| primeMask rs).testBit i = true ↔ _
    rw [Nat.testBit_or,Bool.or_eq_true,ih]
    simp [Nat.one_shiftLeft,Nat.testBit_two_pow,List.mem_cons,eq_comm]

def lowMask : ℕ := 0x8028020808a20808200000a00028000208200200a28820008000808008020028820000820820200a00200a20000028820000200828228220008808808220800808008008228a00800828808228800200800020208200000000828008a20a08a00008020020a08220020208200808028000020820208228800020a00a00828028220020808208800208220200808800008a20008a20008028a00a00200800220220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a28ac
set_option maxRecDepth 8192 in
private theorem maskChecked : lowMask = primeMask primes := by decide +kernel

theorem low_spec (n : ℕ) (hn : n≤2048) : lowMask.testBit n ↔ n.Prime := by
  rw [maskChecked,primeMask_spec]
  constructor
  · rintro ⟨r,hr,rfl⟩; exact (row_spec hr).1
  · exact fun h => in_rows h hn

theorem low_count (n : ℕ) (hn : n≤2048) :
    countBits (lowMask >>> 1) n = n.primeCounting := by
  induction n with
  | zero => simp [countBits]
  | succ n ih =>
    rw [countBits,ih (by omega),test_step (by omega),Nat.testBit_shiftRight]
    have eq : lowMask.testBit (n+1) = test (n+1) := by
      apply Bool.eq_iff_iff.mpr
      exact (low_spec _ hn).trans (test_spec (by omega)).symm
    rw [Nat.add_comm 1 n,eq]

def batch (l : Px) (xs : List Px) := if l.x < 2048 then
  xs.all (fun r => decide (r.x ≤ 2048 ∧ r.p = columnOnes (lowMask >>> 1) r.x))
  else wideBatch l xs

theorem batch_sound {l : Px} {xs : List Px} (start : l.sound) (ok : batch l xs) :
    ∀ r ∈ xs, r.sound := by
  by_cases small : l.x < 2048
  · simp only [batch,small,if_true] at ok
    intro r hr
    obtain ⟨bound,num⟩ := of_decide_eq_true (List.all_eq_true.mp ok r hr)
    change r.p = r.x.primeCounting
    exact num.trans ((columnOnes_spec _ _ bound).trans (low_count _ bound))
  · exact wideBatch_sound start (by simpa [batch,small] using ok)
end NoeDyadic.FiniteCheck.Sieve

open Nat OMA.S_oeis_a192820
namespace NoeDyadic.FiniteCheck
structure Span where
  l : Px
  h : Px
  hh : Px
  z : Px
  zh : Px
  top : ℕ

def validSpan (tab : Px → Bool) (start prior : ℕ) (s : Span) : Bool := decide (
  tab s.l = true ∧ tab s.h = true ∧ tab s.hh = true ∧ tab s.z = true ∧ tab s.zh = true ∧
  s.l.x = start ∧ s.l.x ≤ s.h.x ∧ s.hh.x = s.h.x/2 ∧ s.zh.x = s.z.x/2 ∧
  s.hh.x ≤ s.z.x ∧ prior ≤ s.top ∧
  s.z.p - s.zh.p + s.h.p/7 ≤ s.top ∧ s.top ≤ s.l.p-s.hh.p)

def validCover (tab : Px → Bool) (start prior : ℕ) : List Span → Bool
  | [] => decide (4194304 ≤ start ∧ prior ≤ 127466)
  | s::rs => validSpan tab start prior s && validCover tab (s.h.x+1) s.top rs

theorem cover_sound {tab : Px → Bool} (trusted : ∀ r, tab r → r.sound)
    (tail : ∀ y : ℕ, 4194304 ≤ y → 127466 ≤ halfCount y)
    {start prior : ℕ} {ss : List Span} (hc : validCover tab start prior ss) :
    (∀ y : ℕ, start ≤ y → prior ≤ halfCount y) ∧
    (∀ x : ℕ, start ≤ x → x < 4194304 → ∃ z : ℕ, x/2 ≤ z ∧ ∀ y : ℕ, x ≤ y →
       halfCount z + x.primeCounting/7 ≤ halfCount y) := by
  induction ss generalizing start prior with
  | nil =>
    obtain ⟨hl,hu⟩ := of_decide_eq_true hc
    exact ⟨fun y hy => hu.trans (tail y (hl.trans hy)),fun _ hx h => by omega⟩
  | cons s rs ih =>
    obtain ⟨v,rest⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨ml,mh,mb,mz,mzh,sl,lh,hh,zh,hz,pr,need,supply⟩ := of_decide_eq_true v
    obtain ⟨later,future⟩ := ih rest
    have low (y : ℕ) (a : start ≤ y) (b : y ≤ s.h.x) : s.top ≤ halfCount y := by
      have l := Nat.monotone_primeCounting (show s.l.x ≤ y by omega)
      have u := Nat.monotone_primeCounting (Nat.div_le_div_right (c:=2) b)
      have l' := trusted _ ml; have b' := trusted _ mb
      change s.l.p = _ at l'; change s.hh.p = _ at b'
      unfold halfCount; rw [hh] at b'; omega
    have everywhere (y : ℕ) (a : start ≤ y) : s.top ≤ halfCount y := by
      by_cases b : y ≤ s.h.x
      · exact low y a b
      · exact later y (by omega)
    refine ⟨fun y hy => pr.trans (everywhere y hy),?_⟩
    intro x hx cap
    by_cases small : x ≤ s.h.x
    · have hxb := Nat.div_le_div_right (c:=2) small
      refine ⟨s.z.x,by omega,?_⟩
      intro y hy
      have h := everywhere y (hx.trans hy)
      have hpc := Nat.monotone_primeCounting small
      have a := trusted _ mz; have b := trusted _ mzh; have c := trusted _ mh
      change s.z.p = _ at a; change s.zh.p = _ at b; change s.h.p = _ at c
      rw [zh] at b; apply le_trans _ h; unfold halfCount
      rw [a,b,c] at need
      exact (Nat.add_le_add_left (Nat.div_le_div_right (c:=7) hpc) _).trans need
    · exact future x (by omega) cap

structure PiSpan where
  l : ℕ
  h : Px

def validPi (tab : Px → Bool) (start : ℕ) : List PiSpan → Bool
  | [] => decide (2097152 ≤ start)
  | s::rs => decide (tab s.h = true ∧ s.l=start ∧ s.h.p*(21*694) ≤ 1180*s.l) &&
      validPi tab (s.h.x+1) rs

theorem piBase_sound {tab : Px → Bool} (trusted : ∀ r, tab r → r.sound)
    {start : ℕ} {ss : List PiSpan} (hc : validPi tab start ss) {x : ℕ}
    (hl : start ≤ x) (hu : x < 2097152) : x.primeCounting*(21*694) ≤ 1180*x := by
  induction ss generalizing start with
  | nil => have := of_decide_eq_true hc; omega
  | cons s rs ih =>
    obtain ⟨step,rest⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨mem,he,bound⟩ := of_decide_eq_true step
    by_cases small : x ≤ s.h.x
    · have hp := Nat.monotone_primeCounting small
      have a := trusted _ mem; change s.h.p = _ at a
      rw [a] at bound
      exact ((Nat.mul_le_mul_right (21*694) hp).trans bound).trans (Nat.mul_le_mul_left 1180 (he ▸ hl))
    · exact ih rest (by omega)
end NoeDyadic.FiniteCheck

namespace NoeDyadic.FiniteCheck

structure Chunk (l h : Px) where
  accepts : Px → Bool
  sound : l.sound → (∀ r, accepts r → r.sound) ∧ h.sound

def chunk {l h : Px} (xs : List Px) (hc : Sieve.batch l xs) (hm : h ∈ xs) : Chunk l h where
  accepts r := decide (r ∈ xs)
  sound start :=
    let all := Sieve.batch_sound start hc
    ⟨fun r hr => all r (of_decide_eq_true hr), all h hm⟩

def knownChunk {l h : Px} (xs : List Px) (mask : ℕ)
    (wide : 2048 ≤ l.x) (cert : mask = Sieve.marks (l.x+1) Sieve.wideRows)
    (ok : xs.all (fun r => Sieve.hit l r mask)) (last : h ∈ xs) : Chunk l h :=
  chunk xs (by simpa [Sieve.batch,Sieve.wideBatch,Nat.not_lt.mpr wide,cert] using ok) last

def joinChunk {l m h : Px} (a : Chunk l m) (b : Chunk m h) : Chunk l h where
  accepts r := if r.x ≤ m.x then a.accepts r else b.accepts r
  sound start := by
    obtain ⟨ha, hm⟩ := a.sound start
    obtain ⟨hb, hh⟩ := b.sound hm
    refine ⟨?_,hh⟩
    intro r ok
    by_cases hc : r.x ≤ m.x
    · exact ha r (by simpa [hc] using ok)
    · exact hb r (by simpa [hc] using ok)
set_option maxRecDepth 8192 in
private def block0 : Chunk ⟨0,0⟩ ⟨47,15⟩ :=
  chunk [⟨0,0⟩,⟨1,0⟩,⟨2,1⟩,⟨3,2⟩,⟨4,2⟩,⟨5,3⟩,⟨6,3⟩,⟨7,4⟩,⟨8,4⟩,⟨9,4⟩,⟨10,4⟩,⟨11,5⟩,⟨12,5⟩,⟨13,6⟩,⟨14,6⟩,⟨15,6⟩,⟨16,6⟩,⟨17,7⟩,⟨18,7⟩,⟨19,8⟩,⟨20,8⟩,⟨21,8⟩,⟨22,8⟩,⟨23,9⟩,⟨24,9⟩,⟨25,9⟩,⟨26,9⟩,⟨27,9⟩,⟨28,9⟩,⟨29,10⟩,⟨30,10⟩,⟨31,11⟩,⟨32,11⟩,⟨33,11⟩,⟨34,11⟩,⟨35,11⟩,⟨36,11⟩,⟨37,12⟩,⟨38,12⟩,⟨39,12⟩,⟨40,12⟩,⟨41,13⟩,⟨42,13⟩,⟨43,14⟩,⟨44,14⟩,⟨45,14⟩,⟨46,14⟩,⟨47,15⟩] (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 8192 in
private def block1 : Chunk ⟨47,15⟩ ⟨95,24⟩ :=
  chunk [⟨48,15⟩,⟨49,15⟩,⟨50,15⟩,⟨51,15⟩,⟨52,15⟩,⟨53,16⟩,⟨54,16⟩,⟨55,16⟩,⟨56,16⟩,⟨57,16⟩,⟨58,16⟩,⟨59,17⟩,⟨60,17⟩,⟨61,18⟩,⟨62,18⟩,⟨63,18⟩,⟨64,18⟩,⟨65,18⟩,⟨66,18⟩,⟨67,19⟩,⟨68,19⟩,⟨69,19⟩,⟨70,19⟩,⟨71,20⟩,⟨72,20⟩,⟨73,21⟩,⟨74,21⟩,⟨75,21⟩,⟨76,21⟩,⟨77,21⟩,⟨78,21⟩,⟨79,22⟩,⟨80,22⟩,⟨81,22⟩,⟨82,22⟩,⟨83,23⟩,⟨84,23⟩,⟨85,23⟩,⟨86,23⟩,⟨87,23⟩,⟨88,23⟩,⟨89,24⟩,⟨90,24⟩,⟨91,24⟩,⟨92,24⟩,⟨93,24⟩,⟨94,24⟩,⟨95,24⟩] (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 8192 in
private def block2 : Chunk ⟨95,24⟩ ⟨147,34⟩ :=
  chunk [⟨96,24⟩,⟨97,25⟩,⟨98,25⟩,⟨99,25⟩,⟨100,25⟩,⟨101,26⟩,⟨102,26⟩,⟨103,27⟩,⟨104,27⟩,⟨105,27⟩,⟨106,27⟩,⟨107,28⟩,⟨108,28⟩,⟨109,29⟩,⟨110,29⟩,⟨111,29⟩,⟨112,29⟩,⟨113,30⟩,⟨114,30⟩,⟨115,30⟩,⟨116,30⟩,⟨117,30⟩,⟨118,30⟩,⟨119,30⟩,⟨120,30⟩,⟨121,30⟩,⟨122,30⟩,⟨123,30⟩,⟨124,30⟩,⟨125,30⟩,⟨126,30⟩,⟨127,31⟩,⟨128,31⟩,⟨129,31⟩,⟨131,32⟩,⟨132,32⟩,⟨133,32⟩,⟨134,32⟩,⟨135,32⟩,⟨137,33⟩,⟨138,33⟩,⟨140,34⟩,⟨141,34⟩,⟨143,34⟩,⟨144,34⟩,⟨145,34⟩,⟨146,34⟩,⟨147,34⟩] (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 8192 in
private def block3 : Chunk ⟨147,34⟩ ⟨216,47⟩ :=
  chunk [⟨148,34⟩,⟨149,35⟩,⟨151,36⟩,⟨152,36⟩,⟨154,36⟩,⟨155,36⟩,⟨157,37⟩,⟨158,37⟩,⟨159,37⟩,⟨160,37⟩,⟨161,37⟩,⟨162,37⟩,⟨163,38⟩,⟨164,38⟩,⟨165,38⟩,⟨166,38⟩,⟨167,39⟩,⟨168,39⟩,⟨169,39⟩,⟨170,39⟩,⟨172,39⟩,⟨173,40⟩,⟨174,40⟩,⟨176,40⟩,⟨177,40⟩,⟨178,40⟩,⟨179,41⟩,⟨180,41⟩,⟨181,42⟩,⟨182,42⟩,⟨184,42⟩,⟨185,42⟩,⟨187,42⟩,⟨188,42⟩,⟨189,42⟩,⟨191,43⟩,⟨192,43⟩,⟨193,44⟩,⟨196,44⟩,⟨197,45⟩,⟨200,46⟩,⟨201,46⟩,⟨205,46⟩,⟨206,46⟩,⟨210,46⟩,⟨211,47⟩,⟨215,47⟩,⟨216,47⟩] (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 8192 in
private def block4 : Chunk ⟨216,47⟩ ⟨302,62⟩ :=
  chunk [⟨218,47⟩,⟨220,47⟩,⟨221,47⟩,⟨223,48⟩,⟨225,48⟩,⟨226,48⟩,⟨227,49⟩,⟨231,50⟩,⟨232,50⟩,⟨233,51⟩,⟨236,51⟩,⟨237,51⟩,⟨239,52⟩,⟨241,53⟩,⟨242,53⟩,⟨244,53⟩,⟨247,53⟩,⟨248,53⟩,⟨251,54⟩,⟨253,54⟩,⟨254,54⟩,⟨257,55⟩,⟨259,55⟩,⟨260,55⟩,⟨262,55⟩,⟨265,56⟩,⟨266,56⟩,⟨267,56⟩,⟨269,57⟩,⟨271,58⟩,⟨272,58⟩,⟨273,58⟩,⟨274,58⟩,⟨277,59⟩,⟨278,59⟩,⟨280,59⟩,⟨283,61⟩,⟨284,61⟩,⟨287,61⟩,⟨290,61⟩,⟨291,61⟩,⟨293,62⟩,⟨294,62⟩,⟨296,62⟩,⟨297,62⟩,⟨298,62⟩,⟨301,62⟩,⟨302,62⟩] (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 8192 in
private def block5 : Chunk ⟨302,62⟩ ⟨421,82⟩ :=
  chunk [⟨303,62⟩,⟨304,62⟩,⟨305,62⟩,⟨308,63⟩,⟨311,64⟩,⟨312,64⟩,⟨316,65⟩,⟨318,66⟩,⟨319,66⟩,⟨323,66⟩,⟨325,66⟩,⟨326,66⟩,⟨331,67⟩,⟨333,67⟩,⟨334,67⟩,⟨339,68⟩,⟨341,68⟩,⟨342,68⟩,⟨346,68⟩,⟨348,69⟩,⟨349,70⟩,⟨350,70⟩,⟨351,70⟩,⟨356,71⟩,⟨357,71⟩,⟨358,71⟩,⟨360,72⟩,⟨365,72⟩,⟨366,72⟩,⟨369,73⟩,⟨374,74⟩,⟨375,74⟩,⟨378,74⟩,⟨383,76⟩,⟨384,76⟩,⟨386,76⟩,⟨387,76⟩,⟨392,77⟩,⟨393,77⟩,⟨394,77⟩,⟨396,77⟩,⟨401,79⟩,⟨402,79⟩,⟨406,79⟩,⟨411,80⟩,⟨412,80⟩,⟨416,80⟩,⟨421,82⟩] (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 8192 in
private def block6 : Chunk ⟨421,82⟩ ⟨548,101⟩ :=
  chunk [⟨422,82⟩,⟨426,82⟩,⟨431,83⟩,⟨432,83⟩,⟨437,84⟩,⟨441,85⟩,⟨442,85⟩,⟨443,86⟩,⟨446,86⟩,⟨448,86⟩,⟨452,87⟩,⟨453,87⟩,⟨454,87⟩,⟨459,88⟩,⟨463,90⟩,⟨464,90⟩,⟨465,90⟩,⟨466,90⟩,⟨470,91⟩,⟨474,91⟩,⟨475,91⟩,⟨476,91⟩,⟨478,91⟩,⟨482,92⟩,⟨485,92⟩,⟨486,92⟩,⟨488,93⟩,⟨494,94⟩,⟨497,94⟩,⟨498,94⟩,⟨500,95⟩,⟨502,95⟩,⟨506,96⟩,⟨509,97⟩,⟨510,97⟩,⟨512,97⟩,⟨514,97⟩,⟨518,97⟩,⟨521,98⟩,⟨522,98⟩,⟨525,99⟩,⟨531,99⟩,⟨534,99⟩,⟨535,99⟩,⟨538,99⟩,⟨544,100⟩,⟨547,101⟩,⟨548,101⟩] (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 8192 in
private def block7 : Chunk ⟨548,101⟩ ⟨748,132⟩ :=
  chunk [⟨551,101⟩,⟨554,101⟩,⟨558,102⟩,⟨560,102⟩,⟨561,102⟩,⟨564,103⟩,⟨566,103⟩,⟨572,105⟩,⟨574,105⟩,⟨575,105⟩,⟨578,106⟩,⟨586,106⟩,⟨588,107⟩,⟨589,107⟩,⟨592,107⟩,⟨600,109⟩,⟨602,110⟩,⟨603,110⟩,⟨607,111⟩,⟨615,112⟩,⟨617,113⟩,⟨618,113⟩,⟨622,114⟩,⟨631,115⟩,⟨632,115⟩,⟨633,115⟩,⟨637,115⟩,⟨646,117⟩,⟨647,118⟩,⟨648,118⟩,⟨653,119⟩,⟨662,121⟩,⟨663,121⟩,⟨664,121⟩,⟨669,121⟩,⟨679,123⟩,⟨680,123⟩,⟨685,124⟩,⟨696,125⟩,⟨697,125⟩,⟨702,126⟩,⟨713,127⟩,⟨714,127⟩,⟨720,128⟩,⟨730,129⟩,⟨731,129⟩,⟨738,130⟩,⟨748,132⟩] (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 8192 in
private def block8 : Chunk ⟨748,132⟩ ⟨1012,169⟩ :=
  chunk [⟨749,132⟩,⟨756,133⟩,⟨766,135⟩,⟨767,135⟩,⟨774,137⟩,⟨785,137⟩,⟨786,137⟩,⟨793,138⟩,⟨804,139⟩,⟨805,139⟩,⟨806,139⟩,⟨813,141⟩,⟨824,143⟩,⟨825,143⟩,⟨826,143⟩,⟨833,145⟩,⟨844,146⟩,⟨845,146⟩,⟨846,146⟩,⟨853,147⟩,⟨865,150⟩,⟨866,150⟩,⟨867,150⟩,⟨874,150⟩,⟨886,153⟩,⟨887,154⟩,⟨889,154⟩,⟨896,154⟩,⟨908,155⟩,⟨909,155⟩,⟨911,156⟩,⟨918,156⟩,⟨930,158⟩,⟨931,158⟩,⟨934,158⟩,⟨940,159⟩,⟨953,162⟩,⟨954,162⟩,⟨957,162⟩,⟨964,162⟩,⟨976,164⟩,⟨977,165⟩,⟨981,165⟩,⟨988,166⟩,⟨1000,168⟩,⟨1001,168⟩,⟨1005,168⟩,⟨1012,169⟩] (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 8192 in
private def block9 : Chunk ⟨1012,169⟩ ⟨1358,217⟩ :=
  chunk [⟨1025,172⟩,⟨1026,172⟩,⟨1030,172⟩,⟨1037,174⟩,⟨1050,176⟩,⟨1051,177⟩,⟨1056,177⟩,⟨1063,179⟩,⟨1076,180⟩,⟨1077,180⟩,⟨1082,180⟩,⟨1089,181⟩,⟨1102,184⟩,⟨1103,185⟩,⟨1109,186⟩,⟨1116,186⟩,⟨1129,189⟩,⟨1130,189⟩,⟨1137,189⟩,⟨1144,189⟩,⟨1157,191⟩,⟨1158,191⟩,⟨1165,192⟩,⟨1172,193⟩,⟨1185,194⟩,⟨1186,194⟩,⟨1194,196⟩,⟨1201,197⟩,⟨1214,198⟩,⟨1215,198⟩,⟨1224,200⟩,⟨1231,202⟩,⟨1244,203⟩,⟨1245,203⟩,⟨1254,204⟩,⟨1262,205⟩,⟨1275,205⟩,⟨1276,205⟩,⟨1285,208⟩,⟨1293,210⟩,⟨1306,213⟩,⟨1307,214⟩,⟨1317,214⟩,⟨1325,216⟩,⟨1338,217⟩,⟨1339,217⟩,⟨1350,217⟩,⟨1358,217⟩] (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 8192 in
private def block10 : Chunk ⟨1358,217⟩ ⟨1822,280⟩ :=
  chunk [⟨1371,219⟩,⟨1372,219⟩,⟨1384,221⟩,⟨1392,221⟩,⟨1405,222⟩,⟨1406,222⟩,⟨1418,223⟩,⟨1426,224⟩,⟨1440,228⟩,⟨1441,228⟩,⟨1454,231⟩,⟨1462,232⟩,⟨1476,233⟩,⟨1477,233⟩,⟨1490,237⟩,⟨1498,238⟩,⟨1512,240⟩,⟨1513,240⟩,⟨1527,241⟩,⟨1535,242⟩,⟨1549,244⟩,⟨1550,244⟩,⟨1565,246⟩,⟨1573,248⟩,⟨1587,250⟩,⟨1588,250⟩,⟨1604,252⟩,⟨1612,254⟩,⟨1626,257⟩,⟨1627,258⟩,⟨1644,259⟩,⟨1652,259⟩,⟨1666,261⟩,⟨1667,262⟩,⟨1685,263⟩,⟨1693,264⟩,⟨1707,266⟩,⟨1708,266⟩,⟨1727,269⟩,⟨1735,270⟩,⟨1749,272⟩,⟨1750,272⟩,⟨1770,274⟩,⟨1778,275⟩,⟨1792,278⟩,⟨1793,278⟩,⟨1814,280⟩,⟨1822,280⟩] (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 8192 in
private def block11 : Chunk ⟨1822,280⟩ ⟨2048,309⟩ :=
  chunk [⟨1836,282⟩,⟨1837,282⟩,⟨1860,283⟩,⟨1868,285⟩,⟨1881,289⟩,⟨1882,289⟩,⟨1906,291⟩,⟨1914,293⟩,⟨1928,293⟩,⟨1929,293⟩,⟨1954,297⟩,⟨1962,297⟩,⟨1976,298⟩,⟨1977,298⟩,⟨2002,303⟩,⟨2011,305⟩,⟨2025,306⟩,⟨2026,306⟩,⟨2048,309⟩] (by decide +kernel) (by decide +kernel)
private def mask12 : ℕ := eval% Sieve.marks (2048+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block12 : Chunk ⟨2048,309⟩ ⟨2718,396⟩ :=
  knownChunk [⟨2052,309⟩,⟨2061,310⟩,⟨2075,312⟩,⟨2076,312⟩,⟨2104,317⟩,⟨2112,318⟩,⟨2126,319⟩,⟨2127,319⟩,⟨2156,325⟩,⟨2165,326⟩,⟨2179,327⟩,⟨2180,327⟩,⟨2210,329⟩,⟨2219,330⟩,⟨2233,331⟩,⟨2234,331⟩,⟨2265,335⟩,⟨2274,338⟩,⟨2288,340⟩,⟨2289,340⟩,⟨2322,344⟩,⟨2330,344⟩,⟨2345,347⟩,⟨2346,347⟩,⟨2380,352⟩,⟨2388,354⟩,⟨2403,357⟩,⟨2404,357⟩,⟨2439,361⟩,⟨2448,363⟩,⟨2463,364⟩,⟨2464,364⟩,⟨2500,367⟩,⟨2509,368⟩,⟨2524,369⟩,⟨2525,369⟩,⟨2562,375⟩,⟨2571,375⟩,⟨2587,376⟩,⟨2588,376⟩,⟨2626,381⟩,⟨2635,382⟩,⟨2651,383⟩,⟨2652,383⟩,⟨2692,391⟩,⟨2701,393⟩,⟨2717,396⟩,⟨2718,396⟩] mask12 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask13 : ℕ := eval% Sieve.marks (2718+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block13 : Chunk ⟨2718,396⟩ ⟨3646,510⟩ :=
  knownChunk [⟨2759,402⟩,⟨2768,403⟩,⟨2784,404⟩,⟨2785,404⟩,⟨2828,410⟩,⟨2837,412⟩,⟨2853,414⟩,⟨2854,414⟩,⟨2898,419⟩,⟨2908,420⟩,⟨2924,422⟩,⟨2925,422⟩,⟨2971,429⟩,⟨2980,429⟩,⟨2997,429⟩,⟨2998,429⟩,⟨3045,436⟩,⟨3055,437⟩,⟨3071,439⟩,⟨3072,439⟩,⟨3121,445⟩,⟨3131,445⟩,⟨3147,446⟩,⟨3148,446⟩,⟨3199,452⟩,⟨3209,454⟩,⟨3225,456⟩,⟨3226,456⟩,⟨3279,462⟩,⟨3289,462⟩,⟨3305,464⟩,⟨3306,464⟩,⟨3360,473⟩,⟨3371,475⟩,⟨3387,476⟩,⟨3388,476⟩,⟨3444,481⟩,⟨3455,482⟩,⟨3471,487⟩,⟨3472,487⟩,⟨3530,493⟩,⟨3541,496⟩,⟨3557,498⟩,⟨3558,498⟩,⟨3619,506⟩,⟨3629,507⟩,⟨3645,510⟩,⟨3646,510⟩] mask13 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask14 : ℕ := eval% Sieve.marks (3646+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block14 : Chunk ⟨3646,510⟩ ⟨4897,654⟩ :=
  knownChunk [⟨3709,518⟩,⟨3720,519⟩,⟨3736,521⟩,⟨3737,521⟩,⟨3801,528⟩,⟨3813,529⟩,⟨3829,531⟩,⟨3830,531⟩,⟨3896,539⟩,⟨3908,540⟩,⟨3924,544⟩,⟨3925,544⟩,⟨3994,550⟩,⟨4005,552⟩,⟨4022,556⟩,⟨4023,556⟩,⟨4093,564⟩,⟨4105,565⟩,⟨4122,566⟩,⟨4123,566⟩,⟨4196,574⟩,⟨4208,575⟩,⟨4225,578⟩,⟨4226,578⟩,⟨4300,590⟩,⟨4313,590⟩,⟨4330,591⟩,⟨4331,591⟩,⟨4408,599⟩,⟨4420,600⟩,⟨4438,602⟩,⟨4439,602⟩,⟨4518,613⟩,⟨4531,615⟩,⟨4548,616⟩,⟨4549,617⟩,⟨4631,624⟩,⟨4644,627⟩,⟨4661,630⟩,⟨4662,630⟩,⟨4746,639⟩,⟨4760,641⟩,⟨4777,641⟩,⟨4778,641⟩,⟨4865,651⟩,⟨4879,653⟩,⟨4896,654⟩,⟨4897,654⟩] mask14 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask15 : ℕ := eval% Sieve.marks (4897+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block15 : Chunk ⟨4897,654⟩ ⟨6579,851⟩ :=
  knownChunk [⟨4986,666⟩,⟨5000,669⟩,⟨5018,672⟩,⟨5019,672⟩,⟨5111,683⟩,⟨5125,685⟩,⟨5143,685⟩,⟨5144,685⟩,⟨5239,697⟩,⟨5253,697⟩,⟨5271,698⟩,⟨5272,698⟩,⟨5369,708⟩,⟨5384,709⟩,⟨5402,712⟩,⟨5403,712⟩,⟨5504,727⟩,⟨5519,729⟩,⟨5537,732⟩,⟨5538,732⟩,⟨5641,741⟩,⟨5656,744⟩,⟨5675,747⟩,⟨5676,747⟩,⟨5782,758⟩,⟨5797,760⟩,⟨5816,763⟩,⟨5817,763⟩,⟨5927,779⟩,⟨5942,780⟩,⟨5961,781⟩,⟨5962,781⟩,⟨6075,792⟩,⟨6090,794⟩,⟨6110,796⟩,⟨6111,796⟩,⟨6226,810⟩,⟨6242,811⟩,⟨6262,813⟩,⟨6263,814⟩,⟨6382,832⟩,⟨6398,834⟩,⟨6418,834⟩,⟨6419,834⟩,⟨6541,844⟩,⟨6558,847⟩,⟨6578,851⟩,⟨6579,851⟩] mask15 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask16 : ℕ := eval% Sieve.marks (6579+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block16 : Chunk ⟨6579,851⟩ ⟨8842,1102⟩ :=
  knownChunk [⟨6705,865⟩,⟨6721,867⟩,⟨6742,869⟩,⟨6743,869⟩,⟨6872,885⟩,⟨6889,886⟩,⟨6910,888⟩,⟨6911,889⟩,⟨7044,906⟩,⟨7061,907⟩,⟨7082,909⟩,⟨7083,909⟩,⟨7220,923⟩,⟨7238,925⟩,⟨7259,928⟩,⟨7260,928⟩,⟨7401,939⟩,⟨7418,941⟩,⟨7440,942⟩,⟨7441,942⟩,⟨7586,963⟩,⟨7603,966⟩,⟨7626,968⟩,⟨7627,968⟩,⟨7775,985⟩,⟨7793,987⟩,⟨7816,987⟩,⟨7817,988⟩,⟨7969,1006⟩,⟨7988,1006⟩,⟨8011,1009⟩,⟨8012,1009⟩,⟨8169,1025⟩,⟨8187,1027⟩,⟨8211,1029⟩,⟨8212,1029⟩,⟨8373,1048⟩,⟨8392,1051⟩,⟨8416,1051⟩,⟨8417,1051⟩,⟨8582,1069⟩,⟨8601,1071⟩,⟨8626,1073⟩,⟨8627,1074⟩,⟨8796,1095⟩,⟨8816,1097⟩,⟨8841,1102⟩,⟨8842,1102⟩] mask16 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask17 : ℕ := eval% Sieve.marks (8842+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block17 : Chunk ⟨8842,1102⟩ ⟨11885,1423⟩ :=
  knownChunk [⟨9016,1121⟩,⟨9036,1122⟩,⟨9062,1126⟩,⟨9063,1126⟩,⟨9241,1146⟩,⟨9262,1147⟩,⟨9288,1150⟩,⟨9289,1150⟩,⟨9472,1173⟩,⟨9493,1176⟩,⟨9520,1178⟩,⟨9521,1179⟩,⟨9709,1197⟩,⟨9730,1199⟩,⟨9758,1203⟩,⟨9759,1203⟩,⟨9952,1227⟩,⟨9973,1229⟩,⟨10001,1229⟩,⟨10002,1229⟩,⟨10200,1252⟩,⟨10222,1253⟩,⟨10251,1256⟩,⟨10252,1256⟩,⟨10455,1278⟩,⟨10478,1282⟩,⟨10507,1285⟩,⟨10508,1285⟩,⟨10717,1306⟩,⟨10739,1310⟩,⟨10769,1311⟩,⟨10770,1311⟩,⟨10984,1333⟩,⟨11008,1336⟩,⟨11038,1337⟩,⟨11039,1337⟩,⟨11259,1361⟩,⟨11283,1364⟩,⟨11313,1367⟩,⟨11314,1367⟩,⟨11540,1390⟩,⟨11565,1392⟩,⟨11595,1395⟩,⟨11596,1395⟩,⟨11829,1418⟩,⟨11854,1421⟩,⟨11884,1423⟩,⟨11885,1423⟩] mask17 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask18 : ℕ := eval% Sieve.marks (11885+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block18 : Chunk ⟨11885,1423⟩ ⟨15977,1861⟩ :=
  knownChunk [⟨12124,1452⟩,⟨12150,1454⟩,⟨12181,1457⟩,⟨12182,1457⟩,⟨12427,1483⟩,⟨12453,1486⟩,⟨12485,1489⟩,⟨12486,1489⟩,⟨12738,1519⟩,⟨12764,1523⟩,⟨12797,1525⟩,⟨12798,1525⟩,⟨13056,1555⟩,⟨13083,1556⟩,⟨13116,1560⟩,⟨13117,1560⟩,⟨13382,1587⟩,⟨13410,1589⟩,⟨13443,1593⟩,⟨13444,1593⟩,⟨13717,1622⟩,⟨13745,1625⟩,⟨13779,1629⟩,⟨13780,1629⟩,⟨14059,1658⟩,⟨14089,1662⟩,⟨14123,1663⟩,⟨14124,1663⟩,⟨14411,1689⟩,⟨14441,1693⟩,⟨14476,1696⟩,⟨14477,1696⟩,⟨14771,1731⟩,⟨14802,1734⟩,⟨14837,1738⟩,⟨14838,1738⟩,⟨15140,1769⟩,⟨15172,1771⟩,⟨15207,1775⟩,⟨15208,1775⟩,⟨15519,1811⟩,⟨15551,1814⟩,⟨15587,1818⟩,⟨15588,1818⟩,⟨15907,1854⟩,⟨15939,1858⟩,⟨15976,1861⟩,⟨15977,1861⟩] mask18 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask19 : ℕ := eval% Sieve.marks (15977+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block19 : Chunk ⟨15977,1861⟩ ⟨21480,2407⟩ :=
  knownChunk [⟨16304,1892⟩,⟨16338,1894⟩,⟨16375,1899⟩,⟨16376,1899⟩,⟨16712,1933⟩,⟨16746,1935⟩,⟨16784,1938⟩,⟨16785,1938⟩,⟨17129,1974⟩,⟨17164,1976⟩,⟨17203,1981⟩,⟨17204,1981⟩,⟨17558,2018⟩,⟨17593,2022⟩,⟨17633,2027⟩,⟨17634,2027⟩,⟨17996,2064⟩,⟨18033,2065⟩,⟨18073,2071⟩,⟨18074,2071⟩,⟨18446,2113⟩,⟨18483,2117⟩,⟨18524,2122⟩,⟨18525,2122⟩,⟨18907,2150⟩,⟨18945,2154⟩,⟨18987,2158⟩,⟨18988,2158⟩,⟨19380,2193⟩,⟨19419,2198⟩,⟨19461,2206⟩,⟨19462,2206⟩,⟨19864,2247⟩,⟨19904,2250⟩,⟨19947,2254⟩,⟨19948,2254⟩,⟨20361,2301⟩,⟨20401,2305⟩,⟨20445,2310⟩,⟨20446,2310⟩,⟨20870,2346⟩,⟨20911,2352⟩,⟨20956,2356⟩,⟨20957,2356⟩,⟨21391,2401⟩,⟨21434,2406⟩,⟨21479,2407⟩,⟨21480,2407⟩] mask19 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask20 : ℕ := eval% Sieve.marks (21480+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block20 : Chunk ⟨21480,2407⟩ ⟨28883,3145⟩ :=
  knownChunk [⟨21926,2457⟩,⟨21969,2461⟩,⟨22016,2466⟩,⟨22017,2466⟩,⟨22474,2513⟩,⟨22518,2517⟩,⟨22566,2521⟩,⟨22567,2522⟩,⟨23036,2570⟩,⟨23081,2578⟩,⟨23130,2581⟩,⟨23131,2582⟩,⟨23612,2627⟩,⟨23658,2631⟩,⟨23708,2637⟩,⟨23709,2637⟩,⟨24202,2693⟩,⟨24249,2698⟩,⟨24300,2700⟩,⟨24301,2700⟩,⟨24807,2743⟩,⟨24855,2748⟩,⟨24907,2752⟩,⟨24908,2752⟩,⟨25427,2803⟩,⟨25476,2810⟩,⟨25529,2811⟩,⟨25530,2811⟩,⟨26062,2866⟩,⟨26112,2870⟩,⟨26167,2875⟩,⟨26168,2875⟩,⟨26714,2931⟩,⟨26765,2937⟩,⟨26821,2942⟩,⟨26822,2942⟩,⟨27382,2993⟩,⟨27434,2998⟩,⟨27491,3004⟩,⟨27492,3004⟩,⟨28066,3061⟩,⟨28119,3068⟩,⟨28178,3071⟩,⟨28179,3071⟩,⟨28768,3133⟩,⟨28822,3139⟩,⟨28882,3145⟩,⟨28883,3145⟩] mask20 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask21 : ℕ := eval% Sieve.marks (28883+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block21 : Chunk ⟨28883,3145⟩ ⟨38838,4091⟩ :=
  knownChunk [⟨29487,3203⟩,⟨29543,3207⟩,⟨29604,3213⟩,⟨29605,3213⟩,⟨30224,3269⟩,⟨30281,3274⟩,⟨30344,3280⟩,⟨30345,3280⟩,⟨30979,3339⟩,⟨31038,3343⟩,⟨31102,3350⟩,⟨31103,3350⟩,⟨31753,3415⟩,⟨31814,3419⟩,⟨31879,3424⟩,⟨31880,3424⟩,⟨32547,3492⟩,⟨32609,3500⟩,⟨32676,3505⟩,⟨32677,3505⟩,⟨33361,3574⟩,⟨33424,3579⟩,⟨33492,3585⟩,⟨33493,3586⟩,⟨34195,3653⟩,⟨34259,3659⟩,⟨34329,3669⟩,⟨34330,3669⟩,⟨34816,3716⟩,⟨35049,3734⟩,⟨35116,3744⟩,⟨35187,3751⟩,⟨35188,3751⟩,⟨35926,3816⟩,⟨35993,3823⟩,⟨36066,3830⟩,⟨36067,3831⟩,⟨36824,3905⟩,⟨36893,3911⟩,⟨36967,3920⟩,⟨36968,3920⟩,⟨37744,3994⟩,⟨37815,4000⟩,⟨37891,4007⟩,⟨37892,4007⟩,⟨38688,4075⟩,⟨38760,4085⟩,⟨38838,4091⟩] mask21 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask22 : ℕ := eval% Sieve.marks (38838+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block22 : Chunk ⟨38838,4091⟩ ⟨52225,5339⟩ :=
  knownChunk [⟨38839,4092⟩,⟨39655,4168⟩,⟨39729,4176⟩,⟨39808,4183⟩,⟨39809,4183⟩,⟨40646,4260⟩,⟨40722,4264⟩,⟨40803,4271⟩,⟨40804,4271⟩,⟨41662,4359⟩,⟨41740,4365⟩,⟨41823,4372⟩,⟨41824,4372⟩,⟨42703,4465⟩,⟨42783,4473⟩,⟨42868,4483⟩,⟨42869,4483⟩,⟨43771,4557⟩,⟨43853,4565⟩,⟨43939,4570⟩,⟨43940,4570⟩,⟨44865,4661⟩,⟨44949,4669⟩,⟨45037,4677⟩,⟨45038,4677⟩,⟨45987,4760⟩,⟨46072,4766⟩,⟨46162,4775⟩,⟨46163,4775⟩,⟨47136,4862⟩,⟨47224,4870⟩,⟨47316,4879⟩,⟨47317,4880⟩,⟨48314,4972⟩,⟨48404,4978⟩,⟨48498,4990⟩,⟨48499,4990⟩,⟨49522,5086⟩,⟨49614,5096⟩,⟨49710,5104⟩,⟨49711,5105⟩,⟨50760,5200⟩,⟨50854,5208⟩,⟨50952,5217⟩,⟨50953,5217⟩,⟨52029,5322⟩,⟨52125,5329⟩,⟨52225,5339⟩] mask22 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask23 : ℕ := eval% Sieve.marks (52225+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block23 : Chunk ⟨52225,5339⟩ ⟨70099,6945⟩ :=
  knownChunk [⟨52226,5339⟩,⟨53330,5440⟩,⟨53428,5448⟩,⟨53530,5455⟩,⟨53531,5455⟩,⟨54663,5562⟩,⟨54764,5570⟩,⟨54868,5578⟩,⟨54869,5579⟩,⟨56029,5685⟩,⟨56133,5696⟩,⟨56239,5705⟩,⟨56240,5705⟩,⟨57430,5823⟩,⟨57536,5830⟩,⟨57645,5838⟩,⟨57646,5838⟩,⟨58866,5949⟩,⟨58974,5960⟩,⟨59086,5974⟩,⟨59087,5974⟩,⟨60337,6088⟩,⟨60448,6096⟩,⟨60563,6104⟩,⟨60564,6104⟩,⟨61846,6219⟩,⟨61959,6226⟩,⟨62077,6240⟩,⟨62078,6240⟩,⟨63392,6353⟩,⟨63507,6365⟩,⟨63628,6378⟩,⟨63629,6379⟩,⟨64976,6492⟩,⟨65095,6502⟩,⟨65218,6517⟩,⟨65219,6517⟩,⟨66601,6641⟩,⟨66722,6650⟩,⟨66848,6660⟩,⟨66849,6660⟩,⟨67584,6734⟩,⟨68266,6794⟩,⟨68390,6801⟩,⟨68519,6813⟩,⟨68520,6813⟩,⟨69972,6933⟩,⟨70099,6945⟩] mask23 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask24 : ℕ := eval% Sieve.marks (70099+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block24 : Chunk ⟨70099,6945⟩ ⟨94273,9092⟩ :=
  knownChunk [⟨70232,6961⟩,⟨70233,6961⟩,⟨71721,7101⟩,⟨71852,7111⟩,⟨71987,7126⟩,⟨71988,7126⟩,⟨73514,7257⟩,⟨73648,7272⟩,⟨73786,7285⟩,⟨73787,7285⟩,⟨75352,7424⟩,⟨75489,7435⟩,⟨75630,7451⟩,⟨75631,7451⟩,⟨77236,7585⟩,⟨77376,7602⟩,⟨77520,7615⟩,⟨77521,7616⟩,⟨79167,7759⟩,⟨79310,7772⟩,⟨79458,7787⟩,⟨79459,7787⟩,⟨81146,7942⟩,⟨81292,7954⟩,⟨81444,7968⟩,⟨81445,7968⟩,⟨83174,8119⟩,⟨83324,8134⟩,⟨83480,8151⟩,⟨83481,8151⟩,⟨85253,8302⟩,⟨85407,8312⟩,⟨85567,8326⟩,⟨85568,8326⟩,⟨87385,8483⟩,⟨87542,8498⟩,⟨87706,8518⟩,⟨87707,8518⟩,⟨89569,8674⟩,⟨89731,8688⟩,⟨89898,8703⟩,⟨89899,8704⟩,⟨91808,8870⟩,⟨91974,8886⟩,⟨92145,8898⟩,⟨92146,8898⟩,⟨94103,9078⟩,⟨94273,9092⟩] mask24 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask25 : ℕ := eval% Sieve.marks (94273+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block25 : Chunk ⟨94273,9092⟩ ⟨126557,11869⟩ :=
  knownChunk [⟨94448,9110⟩,⟨94449,9110⟩,⟨96456,9288⟩,⟨96629,9303⟩,⟨96809,9320⟩,⟨96810,9320⟩,⟨98867,9488⟩,⟨99045,9509⟩,⟨99229,9525⟩,⟨99230,9525⟩,⟨100352,9618⟩,⟨101338,9704⟩,⟨101521,9722⟩,⟨101709,9739⟩,⟨101710,9739⟩,⟨103872,9920⟩,⟨104059,9940⟩,⟨104251,9957⟩,⟨104252,9957⟩,⟨106468,10150⟩,⟨106660,10163⟩,⟨106857,10183⟩,⟨106858,10183⟩,⟨109130,10375⟩,⟨109326,10393⟩,⟨109528,10412⟩,⟨109529,10412⟩,⟨111858,10608⟩,⟨112059,10622⟩,⟨112266,10645⟩,⟨112267,10645⟩,⟨114654,10842⟩,⟨114861,10863⟩,⟨115072,10878⟩,⟨115073,10878⟩,⟨117521,11089⟩,⟨117732,11108⟩,⟨117948,11129⟩,⟨117949,11129⟩,⟨120459,11338⟩,⟨120675,11355⟩,⟨120896,11378⟩,⟨120897,11378⟩,⟨123470,11602⟩,⟨123692,11623⟩,⟨123918,11642⟩,⟨123919,11642⟩,⟨126557,11869⟩] mask25 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask26 : ℕ := eval% Sieve.marks (126557+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block26 : Chunk ⟨126557,11869⟩ ⟨158621,14572⟩ :=
  knownChunk [⟨126784,11888⟩,⟨127015,11901⟩,⟨127016,11901⟩,⟨129720,12139⟩,⟨129953,12156⟩,⟨130190,12175⟩,⟨130191,12175⟩,⟨132963,12411⟩,⟨133120,12425⟩,⟨133202,12432⟩,⟨133444,12453⟩,⟨133445,12453⟩,⟨136287,12689⟩,⟨136532,12718⟩,⟨136780,12741⟩,⟨136781,12741⟩,⟨139694,12981⟩,⟨139945,13004⟩,⟨140199,13024⟩,⟨140200,13024⟩,⟨143187,13276⟩,⟨143443,13294⟩,⟨143704,13320⟩,⟨143705,13320⟩,⟨146766,13570⟩,⟨147029,13593⟩,⟨147296,13616⟩,⟨147297,13616⟩,⟨150435,13888⟩,⟨150705,13907⟩,⟨150978,13930⟩,⟨150979,13931⟩,⟨154196,14206⟩,⟨154472,14229⟩,⟨154752,14252⟩,⟨154753,14253⟩,⟨158051,14526⟩,⟨158334,14545⟩,⟨158620,14571⟩,⟨158621,14572⟩] mask26 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask27 : ℕ := eval% Sieve.marks (158621+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block27 : Chunk ⟨158621,14572⟩ ⟨188547,17043⟩ :=
  knownChunk [⟨162002,14852⟩,⟨162292,14872⟩,⟨162585,14893⟩,⟨162586,14893⟩,⟨165888,15167⟩,⟨166052,15178⟩,⟨166349,15199⟩,⟨166649,15224⟩,⟨166650,15224⟩,⟨170203,15513⟩,⟨170507,15543⟩,⟨170815,15570⟩,⟨170816,15570⟩,⟨174458,15872⟩,⟨174770,15899⟩,⟨175085,15924⟩,⟨175086,15924⟩,⟨178819,16231⟩,⟨179139,16260⟩,⟨179462,16289⟩,⟨179463,16289⟩,⟨183290,16601⟩,⟨183617,16636⟩,⟨183948,16657⟩,⟨183949,16658⟩,⟨187872,16990⟩,⟨188207,17015⟩,⟨188546,17043⟩,⟨188547,17043⟩] mask27 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask28 : ℕ := eval% Sieve.marks (188547+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block28 : Chunk ⟨188547,17043⟩ ⟨218654,19497⟩ :=
  knownChunk [⟨192569,17374⟩,⟨192912,17406⟩,⟨193259,17435⟩,⟨193260,17435⟩,⟨197383,17772⟩,⟨197734,17798⟩,⟨198090,17828⟩,⟨198091,17829⟩,⟨198656,17877⟩,⟨202317,18171⟩,⟨202677,18198⟩,⟨203042,18230⟩,⟨203043,18230⟩,⟨207375,18579⟩,⟨207744,18615⟩,⟨208118,18644⟩,⟨208119,18644⟩,⟨212559,19013⟩,⟨212937,19042⟩,⟨213320,19075⟩,⟨213321,19075⟩,⟨217873,19435⟩,⟨218260,19464⟩,⟨218653,19497⟩,⟨218654,19497⟩] mask28 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask29 : ℕ := eval% Sieve.marks (218654+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block29 : Chunk ⟨218654,19497⟩ ⟨247385,21823⟩ :=
  knownChunk [⟨223320,19888⟩,⟨223717,19918⟩,⟨224119,19947⟩,⟨224120,19947⟩,⟨228903,20340⟩,⟨229309,20375⟩,⟨229722,20411⟩,⟨229723,20411⟩,⟨231424,20552⟩,⟨234626,20799⟩,⟨235042,20837⟩,⟨235465,20865⟩,⟨235466,20865⟩,⟨240491,21261⟩,⟨240918,21296⟩,⟨241351,21332⟩,⟨241352,21332⟩,⟨246503,21750⟩,⟨246940,21793⟩,⟨247384,21823⟩,⟨247385,21823⟩] mask29 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask30 : ℕ := eval% Sieve.marks (247385+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block30 : Chunk ⟨247385,21823⟩ ⟨279891,24425⟩ :=
  knownChunk [⟨252666,22253⟩,⟨253114,22288⟩,⟨253568,22321⟩,⟨253569,22321⟩,⟨258982,22759⟩,⟨259441,22792⟩,⟨259907,22830⟩,⟨259908,22830⟩,⟨264192,23168⟩,⟨265457,23266⟩,⟨265927,23305⟩,⟨266404,23345⟩,⟨266405,23345⟩,⟨272093,23812⟩,⟨272575,23856⟩,⟨273064,23893⟩,⟨273065,23893⟩,⟨278895,24353⟩,⟨279389,24384⟩,⟨279890,24425⟩,⟨279891,24425⟩] mask30 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask31 : ℕ := eval% Sieve.marks (279891+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block31 : Chunk ⟨279891,24425⟩ ⟨308946,26717⟩ :=
  knownChunk [⟨285868,24912⟩,⟨286374,24940⟩,⟨286887,24986⟩,⟨286888,24986⟩,⟨293014,25463⟩,⟨293533,25500⟩,⟨294059,25538⟩,⟨294060,25538⟩,⟨296960,25768⟩,⟨300339,26024⟩,⟨300871,26071⟩,⟨301410,26114⟩,⟨301411,26114⟩,⟨307848,26636⟩,⟨308392,26674⟩,⟨308945,26717⟩,⟨308946,26717⟩] mask31 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask32 : ℕ := eval% Sieve.marks (308946+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block32 : Chunk ⟨308946,26717⟩ ⟨341016,29266⟩ :=
  knownChunk [⟨315544,27237⟩,⟨316102,27282⟩,⟨316668,27328⟩,⟨316669,27328⟩,⟨323432,27879⟩,⟨324004,27919⟩,⟨324584,27967⟩,⟨324585,27967⟩,⟨329728,28384⟩,⟨331518,28524⟩,⟨332104,28573⟩,⟨332698,28616⟩,⟨332699,28617⟩,⟨339806,29170⟩,⟨340407,29215⟩,⟨341015,29266⟩,⟨341016,29266⟩] mask32 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask33 : ℕ := eval% Sieve.marks (341016+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block33 : Chunk ⟨341016,29266⟩ ⟨367235,31324⟩ :=
  knownChunk [⟨348301,29841⟩,⟨348917,29889⟩,⟨349540,29940⟩,⟨349541,29940⟩,⟨357008,30523⟩,⟨357639,30571⟩,⟨358278,30622⟩,⟨358279,30623⟩,⟨362496,30948⟩,⟨365933,31215⟩,⟨366580,31269⟩,⟨367234,31324⟩,⟨367235,31324⟩] mask33 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask34 : ℕ := eval% Sieve.marks (367235+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block34 : Chunk ⟨367235,31324⟩ ⟨395470,33514⟩ :=
  knownChunk [⟨375082,31910⟩,⟨375745,31971⟩,⟨376414,32017⟩,⟨376415,32017⟩,⟨384459,32640⟩,⟨385138,32693⟩,⟨385824,32747⟩,⟨385825,32747⟩,⟨394070,33405⟩,⟨394766,33457⟩,⟨395264,33498⟩,⟨395469,33514⟩,⟨395470,33514⟩] mask34 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask35 : ℕ := eval% Sieve.marks (395470+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block35 : Chunk ⟨395470,33514⟩ ⟨428032,36005⟩ :=
  knownChunk [⟨403922,34145⟩,⟨404635,34202⟩,⟨405355,34251⟩,⟨405356,34251⟩,⟨414020,34914⟩,⟨414751,34979⟩,⟨415488,35035⟩,⟨415489,35036⟩,⟨424370,35731⟩,⟨425119,35788⟩,⟨425875,35844⟩,⟨425876,35844⟩,⟨428032,36005⟩] mask35 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask36 : ℕ := eval% Sieve.marks (428032+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block36 : Chunk ⟨428032,36005⟩ ⟨460800,38516⟩ :=
  knownChunk [⟨434979,36564⟩,⟨435747,36628⟩,⟨436521,36684⟩,⟨436522,36684⟩,⟨445854,37406⟩,⟨446641,37460⟩,⟨447434,37514⟩,⟨447435,37514⟩,⟨457000,38238⟩,⟨457807,38303⟩,⟨458619,38357⟩,⟨458620,38357⟩,⟨460800,38516⟩] mask36 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask37 : ℕ := eval% Sieve.marks (460800+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block37 : Chunk ⟨460800,38516⟩ ⟨493568,41035⟩ :=
  knownChunk [⟨468425,39100⟩,⟨469252,39167⟩,⟨470084,39229⟩,⟨470085,39229⟩,⟨480136,40020⟩,⟨480983,40081⟩,⟨481836,40148⟩,⟨481837,40149⟩,⟨492139,40933⟩,⟨493007,40988⟩,⟨493568,41035⟩] mask37 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask38 : ℕ := eval% Sieve.marks (493568+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block38 : Chunk ⟨493568,41035⟩ ⟨526336,43548⟩ :=
  knownChunk [⟨493881,41060⟩,⟨493882,41060⟩,⟨504442,41867⟩,⟨505332,41941⟩,⟨506228,42006⟩,⟨506229,42006⟩,⟨517053,42826⟩,⟨517965,42903⟩,⟨518883,42976⟩,⟨518884,42976⟩,⟨526336,43548⟩] mask38 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask39 : ℕ := eval% Sieve.marks (526336+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block39 : Chunk ⟨526336,43548⟩ ⟨559104,46002⟩ :=
  knownChunk [⟨529979,43822⟩,⟨530914,43900⟩,⟨531855,43962⟩,⟨531856,43962⟩,⟨543229,44818⟩,⟨544187,44897⟩,⟨545151,44961⟩,⟨545152,44961⟩,⟨556809,45834⟩,⟨557791,45909⟩,⟨558779,45978⟩,⟨558780,45978⟩,⟨559104,46002⟩] mask39 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask40 : ℕ := eval% Sieve.marks (559104+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block40 : Chunk ⟨559104,46002⟩ ⟨591872,48482⟩ :=
  knownChunk [⟨570730,46883⟩,⟨571736,46954⟩,⟨572748,47039⟩,⟨572749,47040⟩,⟨584998,47962⟩,⟨586029,48045⟩,⟨587066,48130⟩,⟨587067,48130⟩,⟨591872,48482⟩] mask40 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask41 : ℕ := eval% Sieve.marks (591872+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block41 : Chunk ⟨591872,48482⟩ ⟨624640,50958⟩ :=
  knownChunk [⟨599623,49070⟩,⟨600679,49149⟩,⟨601742,49225⟩,⟨601743,49225⟩,⟨614613,50199⟩,⟨615696,50281⟩,⟨616785,50372⟩,⟨616786,50372⟩,⟨624640,50958⟩] mask41 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask42 : ℕ := eval% Sieve.marks (624640+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block42 : Chunk ⟨624640,50958⟩ ⟨657408,53371⟩ :=
  knownChunk [⟨629978,51339⟩,⟨631088,51412⟩,⟨632204,51503⟩,⟨632205,51503⟩,⟨645728,52502⟩,⟨646865,52581⟩,⟨648009,52675⟩,⟨648010,52675⟩,⟨657408,53371⟩] mask42 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask43 : ℕ := eval% Sieve.marks (657408+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block43 : Chunk ⟨657408,53371⟩ ⟨690176,55825⟩ :=
  knownChunk [⟨661871,53703⟩,⟨663037,53795⟩,⟨664209,53885⟩,⟨664210,53885⟩,⟨678417,54929⟩,⟨679612,55027⟩,⟨680814,55125⟩,⟨680815,55125⟩,⟨690176,55825⟩] mask43 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask44 : ℕ := eval% Sieve.marks (690176+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block44 : Chunk ⟨690176,55825⟩ ⟨722944,58253⟩ :=
  knownChunk [⟨695378,56212⟩,⟨696602,56298⟩,⟨697834,56397⟩,⟨697835,56397⟩,⟨712762,57513⟩,⟨714017,57605⟩,⟨715279,57693⟩,⟨715280,57693⟩,⟨722944,58253⟩] mask44 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask45 : ℕ := eval% Sieve.marks (722944+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block45 : Chunk ⟨722944,58253⟩ ⟨755712,60669⟩ :=
  knownChunk [⟨730581,58823⟩,⟨731867,58923⟩,⟨733161,59017⟩,⟨733162,59017⟩,⟨748845,60154⟩,⟨750164,60253⟩,⟨751490,60350⟩,⟨751491,60350⟩,⟨755712,60669⟩] mask45 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask46 : ℕ := eval% Sieve.marks (755712+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block46 : Chunk ⟨755712,60669⟩ ⟨788480,63100⟩ :=
  knownChunk [⟨767566,61553⟩,⟨768918,61653⟩,⟨770277,61756⟩,⟨770278,61756⟩,⟨786755,62967⟩,⟨788140,63070⟩,⟨788480,63100⟩] mask46 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask47 : ℕ := eval% Sieve.marks (788480+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block47 : Chunk ⟨788480,63100⟩ ⟨821248,65511⟩ :=
  knownChunk [⟨789533,63174⟩,⟨789534,63174⟩,⟨806424,64432⟩,⟨807844,64525⟩,⟨809271,64626⟩,⟨809272,64626⟩,⟨821248,65511⟩] mask47 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask48 : ℕ := eval% Sieve.marks (821248+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block48 : Chunk ⟨821248,65511⟩ ⟨854016,67904⟩ :=
  knownChunk [⟨826585,65920⟩,⟨828040,66028⟩,⟨829502,66124⟩,⟨829503,66124⟩,⟨847249,67420⟩,⟨848741,67525⟩,⟨850239,67637⟩,⟨850240,67637⟩,⟨854016,67904⟩] mask48 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask49 : ℕ := eval% Sieve.marks (854016+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block49 : Chunk ⟨854016,67904⟩ ⟨886784,70322⟩ :=
  knownChunk [⟨868430,68976⟩,⟨869959,69093⟩,⟨871495,69199⟩,⟨871496,69199⟩,⟨886784,70322⟩] mask49 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask50 : ℕ := eval% Sieve.marks (886784+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block50 : Chunk ⟨886784,70322⟩ ⟨919552,72702⟩ :=
  knownChunk [⟨890141,70566⟩,⟨891708,70679⟩,⟨893282,70797⟩,⟨893283,70797⟩,⟨912394,72194⟩,⟨914001,72294⟩,⟨915614,72411⟩,⟨915615,72411⟩,⟨919552,72702⟩] mask50 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask51 : ℕ := eval% Sieve.marks (919552+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block51 : Chunk ⟨919552,72702⟩ ⟨952320,75080⟩ :=
  knownChunk [⟨935204,73853⟩,⟨936851,73966⟩,⟨938504,74086⟩,⟨938505,74086⟩,⟨952320,75080⟩] mask51 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask52 : ℕ := eval% Sieve.marks (952320+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block52 : Chunk ⟨952320,75080⟩ ⟨985088,77426⟩ :=
  knownChunk [⟨958584,75519⟩,⟨960272,75638⟩,⟨961966,75770⟩,⟨961967,75770⟩,⟨982549,77244⟩,⟨984278,77365⟩,⟨985088,77426⟩] mask52 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask53 : ℕ := eval% Sieve.marks (985088+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block53 : Chunk ⟨985088,77426⟩ ⟨1017856,79818⟩ :=
  knownChunk [⟨986015,77495⟩,⟨986016,77495⟩,⟨1007112,79028⟩,⟨1008885,79166⟩,⟨1010665,79289⟩,⟨1010666,79289⟩,⟨1017856,79818⟩] mask53 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask54 : ℕ := eval% Sieve.marks (1017856+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block54 : Chunk ⟨1017856,79818⟩ ⟨1050624,82174⟩ :=
  knownChunk [⟨1032290,80850⟩,⟨1034107,80989⟩,⟨1035931,81121⟩,⟨1035932,81121⟩,⟨1048575,82025⟩,⟨1050624,82174⟩] mask54 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask55 : ℕ := eval% Sieve.marks (1050624+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block55 : Chunk ⟨1050624,82174⟩ ⟨1083392,84523⟩ :=
  knownChunk [⟨1056767,82604⟩,⟨1059959,82832⟩,⟨1061829,82961⟩,⟨1061830,82961⟩,⟨1064959,83184⟩,⟨1073151,83772⟩,⟨1081343,84379⟩,⟨1083392,84523⟩] mask55 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask56 : ℕ := eval% Sieve.marks (1083392+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block56 : Chunk ⟨1083392,84523⟩ ⟨1116160,86901⟩ :=
  knownChunk [⟨1086458,84738⟩,⟨1088374,84868⟩,⟨1088375,84868⟩,⟨1089535,84953⟩,⟨1097727,85557⟩,⟨1105919,86152⟩,⟨1113619,86723⟩,⟨1114111,86756⟩,⟨1115583,86867⟩,⟨1115584,86867⟩,⟨1116160,86901⟩] mask56 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask57 : ℕ := eval% Sieve.marks (1116160+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block57 : Chunk ⟨1116160,86901⟩ ⟨1148928,89221⟩ :=
  knownChunk [⟨1122303,87337⟩,⟨1130495,87917⟩,⟨1138687,88507⟩,⟨1141460,88710⟩,⟨1143472,88845⟩,⟨1143473,88846⟩,⟨1146879,89082⟩,⟨1148928,89221⟩] mask57 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask58 : ℕ := eval% Sieve.marks (1148928+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block58 : Chunk ⟨1148928,89221⟩ ⟨1181696,91620⟩ :=
  knownChunk [⟨1155071,89667⟩,⟨1163263,90288⟩,⟨1169996,90764⟩,⟨1171455,90871⟩,⟨1172058,90916⟩,⟨1172059,90916⟩,⟨1179647,91465⟩,⟨1181696,91620⟩] mask58 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask59 : ℕ := eval% Sieve.marks (1181696+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block59 : Chunk ⟨1181696,91620⟩ ⟨1214464,93951⟩ :=
  knownChunk [⟨1187839,92066⟩,⟨1196031,92654⟩,⟨1199246,92878⟩,⟨1201359,93032⟩,⟨1201360,93032⟩,⟨1204223,93230⟩,⟨1212415,93794⟩,⟨1214464,93951⟩] mask59 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask60 : ℕ := eval% Sieve.marks (1214464+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block60 : Chunk ⟨1214464,93951⟩ ⟨1247232,96259⟩ :=
  knownChunk [⟨1220607,94388⟩,⟨1228799,94964⟩,⟨1229227,94997⟩,⟨1231393,95153⟩,⟨1231394,95153⟩,⟨1236991,95521⟩,⟨1245183,96113⟩,⟨1247232,96259⟩] mask60 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask61 : ℕ := eval% Sieve.marks (1247232+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block61 : Chunk ⟨1247232,96259⟩ ⟨1280000,98610⟩ :=
  knownChunk [⟨1253375,96693⟩,⟨1259957,97180⟩,⟨1261567,97291⟩,⟨1262177,97333⟩,⟨1262178,97333⟩,⟨1269759,97887⟩,⟨1277951,98460⟩,⟨1280000,98610⟩] mask61 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask62 : ℕ := eval% Sieve.marks (1280000+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block62 : Chunk ⟨1280000,98610⟩ ⟨1312768,100929⟩ :=
  knownChunk [⟨1286143,99045⟩,⟨1291456,99431⟩,⟨1293731,99582⟩,⟨1293732,99582⟩,⟨1294335,99627⟩,⟨1302527,100205⟩,⟨1310719,100786⟩,⟨1312768,100929⟩] mask62 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask63 : ℕ := eval% Sieve.marks (1312768+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block63 : Chunk ⟨1312768,100929⟩ ⟨1345536,103247⟩ :=
  knownChunk [⟨1318911,101361⟩,⟨1323742,101718⟩,⟨1326074,101874⟩,⟨1326075,101874⟩,⟨1327103,101953⟩,⟨1335295,102512⟩,⟨1343487,103109⟩,⟨1345536,103247⟩] mask63 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask64 : ℕ := eval% Sieve.marks (1345536+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block64 : Chunk ⟨1345536,103247⟩ ⟨1378304,105564⟩ :=
  knownChunk [⟨1351679,103670⟩,⟨1356835,104045⟩,⟨1359225,104204⟩,⟨1359226,104204⟩,⟨1359871,104248⟩,⟨1368063,104826⟩,⟨1376255,105407⟩,⟨1378304,105564⟩] mask64 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask65 : ℕ := eval% Sieve.marks (1378304+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block65 : Chunk ⟨1378304,105564⟩ ⟨1411072,107886⟩ :=
  knownChunk [⟨1384447,105991⟩,⟨1390756,106439⟩,⟨1392639,106565⟩,⟨1393205,106605⟩,⟨1393206,106605⟩,⟨1400831,107179⟩,⟨1409023,107738⟩,⟨1411072,107886⟩] mask65 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask66 : ℕ := eval% Sieve.marks (1411072+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block66 : Chunk ⟨1411072,107886⟩ ⟨1443840,110195⟩ :=
  knownChunk [⟨1417215,108293⟩,⟨1425407,108870⟩,⟨1425524,108880⟩,⟨1428035,109067⟩,⟨1428036,109067⟩,⟨1433599,109464⟩,⟨1441791,110056⟩,⟨1443840,110195⟩] mask66 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask67 : ℕ := eval% Sieve.marks (1443840+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block67 : Chunk ⟨1443840,110195⟩ ⟨1476608,112491⟩ :=
  knownChunk [⟨1449983,110630⟩,⟨1458175,111213⟩,⟨1461162,111414⟩,⟨1463735,111607⟩,⟨1463736,111607⟩,⟨1466367,111800⟩,⟨1474559,112363⟩,⟨1476608,112491⟩] mask67 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask68 : ℕ := eval% Sieve.marks (1476608+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block68 : Chunk ⟨1476608,112491⟩ ⟨1509376,114843⟩ :=
  knownChunk [⟨1482751,112944⟩,⟨1490943,113528⟩,⟨1497691,114009⟩,⟨1499135,114100⟩,⟨1500328,114178⟩,⟨1500329,114178⟩,⟨1507327,114700⟩,⟨1509376,114843⟩] mask68 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask69 : ℕ := eval% Sieve.marks (1509376+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block69 : Chunk ⟨1509376,114843⟩ ⟨1542144,117120⟩ :=
  knownChunk [⟨1515519,115273⟩,⟨1523711,115842⟩,⟨1531903,116400⟩,⟨1535133,116617⟩,⟨1537836,116812⟩,⟨1537837,116812⟩,⟨1540095,116973⟩,⟨1542144,117120⟩] mask69 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask70 : ℕ := eval% Sieve.marks (1542144+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block70 : Chunk ⟨1542144,117120⟩ ⟨1574912,119408⟩ :=
  knownChunk [⟨1548287,117542⟩,⟨1556479,118120⟩,⟨1564671,118688⟩,⟨1572863,119268⟩,⟨1573511,119308⟩,⟨1574912,119408⟩] mask70 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask71 : ℕ := eval% Sieve.marks (1574912+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block71 : Chunk ⟨1574912,119408⟩ ⟨1607680,121693⟩ :=
  knownChunk [⟨1576281,119503⟩,⟨1576282,119503⟩,⟨1581055,119833⟩,⟨1589247,120390⟩,⟨1597439,120955⟩,⟨1605631,121550⟩,⟨1607680,121693⟩] mask71 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask72 : ℕ := eval% Sieve.marks (1607680+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block72 : Chunk ⟨1607680,121693⟩ ⟨1640448,123971⟩ :=
  knownChunk [⟨1612849,122046⟩,⟨1613823,122106⟩,⟨1615688,122237⟩,⟨1615689,122237⟩,⟨1622015,122682⟩,⟨1630207,123265⟩,⟨1638399,123841⟩,⟨1640448,123971⟩] mask72 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask73 : ℕ := eval% Sieve.marks (1640448+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block73 : Chunk ⟨1640448,123971⟩ ⟨1673216,126262⟩ :=
  knownChunk [⟨1646591,124403⟩,⟨1653170,124859⟩,⟨1654783,124972⟩,⟨1656080,125073⟩,⟨1656081,125073⟩,⟨1662975,125545⟩,⟨1671167,126129⟩,⟨1673216,126262⟩] mask73 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask74 : ℕ := eval% Sieve.marks (1673216+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block74 : Chunk ⟨1673216,126262⟩ ⟨1705984,128554⟩ :=
  knownChunk [⟨1679359,126711⟩,⟨1687551,127265⟩,⟨1694499,127747⟩,⟨1695743,127829⟩,⟨1697482,127955⟩,⟨1697483,127955⟩,⟨1703935,128413⟩,⟨1705984,128554⟩] mask74 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask75 : ℕ := eval% Sieve.marks (1705984+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block75 : Chunk ⟨1705984,128554⟩ ⟨1738752,130806⟩ :=
  knownChunk [⟨1712127,128981⟩,⟨1720319,129549⟩,⟨1728511,130109⟩,⟨1736703,130666⟩,⟨1736861,130677⟩,⟨1738752,130806⟩] mask75 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask76 : ℕ := eval% Sieve.marks (1738752+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block76 : Chunk ⟨1738752,130806⟩ ⟨1771520,133080⟩ :=
  knownChunk [⟨1739919,130897⟩,⟨1739920,130897⟩,⟨1744895,131235⟩,⟨1753087,131836⟩,⟨1761279,132369⟩,⟨1769471,132937⟩,⟨1771520,133080⟩] mask76 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask77 : ℕ := eval% Sieve.marks (1771520+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block77 : Chunk ⟨1771520,133080⟩ ⟨1804288,135358⟩ :=
  knownChunk [⟨1777663,133500⟩,⟨1780282,133694⟩,⟨1783417,133915⟩,⟨1783418,133915⟩,⟨1785855,134085⟩,⟨1794047,134650⟩,⟨1802239,135227⟩,⟨1804288,135358⟩] mask77 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask78 : ℕ := eval% Sieve.marks (1804288+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block78 : Chunk ⟨1804288,135358⟩ ⟨1837056,137647⟩ :=
  knownChunk [⟨1810431,135805⟩,⟨1818623,136361⟩,⟨1824789,136794⟩,⟨1826815,136942⟩,⟨1828002,137024⟩,⟨1828003,137025⟩,⟨1835007,137524⟩,⟨1837056,137647⟩] mask78 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask79 : ℕ := eval% Sieve.marks (1837056+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block79 : Chunk ⟨1837056,137647⟩ ⟨1869824,139943⟩ :=
  knownChunk [⟨1843199,138069⟩,⟨1851391,138630⟩,⟨1859583,139223⟩,⟨1867775,139802⟩,⟨1869824,139943⟩] mask79 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask80 : ℕ := eval% Sieve.marks (1869824+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block80 : Chunk ⟨1869824,139943⟩ ⟨1902592,142203⟩ :=
  knownChunk [⟨1870409,139983⟩,⟨1873702,140211⟩,⟨1873703,140211⟩,⟨1875967,140360⟩,⟨1884159,140930⟩,⟨1892351,141504⟩,⟨1900543,142071⟩,⟨1902592,142203⟩] mask80 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask81 : ℕ := eval% Sieve.marks (1902592+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block81 : Chunk ⟨1902592,142203⟩ ⟨1935360,144487⟩ :=
  knownChunk [⟨1908735,142626⟩,⟨1916927,143210⟩,⟨1917169,143226⟩,⟨1920544,143452⟩,⟨1920545,143452⟩,⟨1925119,143764⟩,⟨1933311,144348⟩,⟨1935360,144487⟩] mask81 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask82 : ℕ := eval% Sieve.marks (1935360+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block82 : Chunk ⟨1935360,144487⟩ ⟨1968128,146737⟩ :=
  knownChunk [⟨1941503,144917⟩,⟨1949695,145481⟩,⟨1957887,146045⟩,⟨1965098,146535⟩,⟨1966079,146605⟩,⟨1968128,146737⟩] mask82 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask83 : ℕ := eval% Sieve.marks (1968128+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block83 : Chunk ⟨1968128,146737⟩ ⟨2000896,148993⟩ :=
  knownChunk [⟨1968557,146768⟩,⟨1968558,146768⟩,⟨1974271,147139⟩,⟨1982463,147705⟩,⟨1990655,148272⟩,⟨1998847,148858⟩,⟨2000896,148993⟩] mask83 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask84 : ℕ := eval% Sieve.marks (2000896+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block84 : Chunk ⟨2000896,148993⟩ ⟨2033664,151283⟩ :=
  knownChunk [⟨2007039,149417⟩,⟨2014225,149930⟩,⟨2015231,150005⟩,⟨2017770,150177⟩,⟨2017771,150177⟩,⟨2023423,150571⟩,⟨2031615,151128⟩,⟨2033664,151283⟩] mask84 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask85 : ℕ := eval% Sieve.marks (2033664+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block85 : Chunk ⟨2033664,151283⟩ ⟨2066432,153520⟩ :=
  knownChunk [⟨2039807,151693⟩,⟨2047999,152252⟩,⟨2056191,152798⟩,⟨2064383,153384⟩,⟨2064580,153399⟩,⟨2066432,153520⟩] mask85 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask86 : ℕ := eval% Sieve.marks (2066432+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block86 : Chunk ⟨2066432,153520⟩ ⟨2099200,155750⟩ :=
  knownChunk [⟨2068214,153640⟩,⟨2068215,153640⟩,⟨2072575,153947⟩,⟨2080767,154499⟩,⟨2088959,155064⟩,⟨2097151,155611⟩,⟨2099200,155750⟩] mask86 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask87 : ℕ := eval% Sieve.marks (2099200+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block87 : Chunk ⟨2099200,155750⟩ ⟨2131968,158009⟩ :=
  knownChunk [⟨2119919,157182⟩,⟨2119920,157182⟩,⟨2131968,158009⟩] mask87 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask88 : ℕ := eval% Sieve.marks (2131968+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block88 : Chunk ⟨2131968,158009⟩ ⟨2164736,160280⟩ :=
  knownChunk [⟨2164736,160280⟩] mask88 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask89 : ℕ := eval% Sieve.marks (2164736+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block89 : Chunk ⟨2164736,160280⟩ ⟨2197504,162513⟩ :=
  knownChunk [⟨2172917,160839⟩,⟨2172918,160839⟩,⟨2197504,162513⟩] mask89 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask90 : ℕ := eval% Sieve.marks (2197504+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block90 : Chunk ⟨2197504,162513⟩ ⟨2230272,164738⟩ :=
  knownChunk [⟨2227239,164518⟩,⟨2227240,164518⟩,⟨2230272,164738⟩] mask90 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask91 : ℕ := eval% Sieve.marks (2230272+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block91 : Chunk ⟨2230272,164738⟩ ⟨2263040,166976⟩ :=
  knownChunk [⟨2263040,166976⟩] mask91 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask92 : ℕ := eval% Sieve.marks (2263040+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block92 : Chunk ⟨2263040,166976⟩ ⟨2295808,169223⟩ :=
  knownChunk [⟨2282920,168351⟩,⟨2282921,168351⟩,⟨2295808,169223⟩] mask92 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask93 : ℕ := eval% Sieve.marks (2295808+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block93 : Chunk ⟨2295808,169223⟩ ⟨2328576,171443⟩ :=
  knownChunk [⟨2328576,171443⟩] mask93 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask94 : ℕ := eval% Sieve.marks (2328576+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block94 : Chunk ⟨2328576,171443⟩ ⟨2361344,173649⟩ :=
  knownChunk [⟨2339993,172206⟩,⟨2339994,172206⟩,⟨2361344,173649⟩] mask94 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask95 : ℕ := eval% Sieve.marks (2361344+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block95 : Chunk ⟨2361344,173649⟩ ⟨2394112,175894⟩ :=
  knownChunk [⟨2394112,175894⟩] mask95 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask96 : ℕ := eval% Sieve.marks (2394112+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block96 : Chunk ⟨2394112,175894⟩ ⟨2426880,178119⟩ :=
  knownChunk [⟨2398492,176198⟩,⟨2398493,176199⟩,⟨2426880,178119⟩] mask96 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask97 : ℕ := eval% Sieve.marks (2426880+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block97 : Chunk ⟨2426880,178119⟩ ⟨2459648,180342⟩ :=
  knownChunk [⟨2458454,180259⟩,⟨2458455,180259⟩,⟨2459648,180342⟩] mask97 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask98 : ℕ := eval% Sieve.marks (2459648+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block98 : Chunk ⟨2459648,180342⟩ ⟨2492416,182554⟩ :=
  knownChunk [⟨2492416,182554⟩] mask98 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask99 : ℕ := eval% Sieve.marks (2492416+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block99 : Chunk ⟨2492416,182554⟩ ⟨2525184,184794⟩ :=
  knownChunk [⟨2519915,184415⟩,⟨2519916,184415⟩,⟨2525184,184794⟩] mask99 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask100 : ℕ := eval% Sieve.marks (2525184+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block100 : Chunk ⟨2525184,184794⟩ ⟨2557952,186995⟩ :=
  knownChunk [⟨2557952,186995⟩] mask100 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask101 : ℕ := eval% Sieve.marks (2557952+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block101 : Chunk ⟨2557952,186995⟩ ⟨2590720,189250⟩ :=
  knownChunk [⟨2582912,188720⟩,⟨2582913,188720⟩,⟨2590720,189250⟩] mask101 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask102 : ℕ := eval% Sieve.marks (2590720+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block102 : Chunk ⟨2590720,189250⟩ ⟨2623488,191452⟩ :=
  knownChunk [⟨2623488,191452⟩] mask102 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask103 : ℕ := eval% Sieve.marks (2623488+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block103 : Chunk ⟨2623488,191452⟩ ⟨2656256,193686⟩ :=
  knownChunk [⟨2647484,193085⟩,⟨2647485,193085⟩,⟨2656256,193686⟩] mask103 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask104 : ℕ := eval% Sieve.marks (2656256+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block104 : Chunk ⟨2656256,193686⟩ ⟨2689024,195889⟩ :=
  knownChunk [⟨2689024,195889⟩] mask104 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask105 : ℕ := eval% Sieve.marks (2689024+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block105 : Chunk ⟨2689024,195889⟩ ⟨2721792,198125⟩ :=
  knownChunk [⟨2713671,197573⟩,⟨2713672,197573⟩,⟨2721792,198125⟩] mask105 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask106 : ℕ := eval% Sieve.marks (2721792+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block106 : Chunk ⟨2721792,198125⟩ ⟨2754560,200298⟩ :=
  knownChunk [⟨2754560,200298⟩] mask106 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask107 : ℕ := eval% Sieve.marks (2754560+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block107 : Chunk ⟨2754560,200298⟩ ⟨2787328,202515⟩ :=
  knownChunk [⟨2781512,202119⟩,⟨2781513,202119⟩,⟨2787328,202515⟩] mask107 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask108 : ℕ := eval% Sieve.marks (2787328+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block108 : Chunk ⟨2787328,202515⟩ ⟨2820096,204754⟩ :=
  knownChunk [⟨2820096,204754⟩] mask108 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask109 : ℕ := eval% Sieve.marks (2820096+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block109 : Chunk ⟨2820096,204754⟩ ⟨2852864,206976⟩ :=
  knownChunk [⟨2851049,206858⟩,⟨2851050,206858⟩,⟨2852864,206976⟩] mask109 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask110 : ℕ := eval% Sieve.marks (2852864+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block110 : Chunk ⟨2852864,206976⟩ ⟨2885632,209153⟩ :=
  knownChunk [⟨2885632,209153⟩] mask110 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask111 : ℕ := eval% Sieve.marks (2885632+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block111 : Chunk ⟨2885632,209153⟩ ⟨2918400,211340⟩ :=
  knownChunk [⟨2918400,211340⟩] mask111 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask112 : ℕ := eval% Sieve.marks (2918400+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block112 : Chunk ⟨2918400,211340⟩ ⟨2951168,213536⟩ :=
  knownChunk [⟨2922325,211611⟩,⟨2922326,211611⟩,⟨2951168,213536⟩] mask112 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask113 : ℕ := eval% Sieve.marks (2951168+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block113 : Chunk ⟨2951168,213536⟩ ⟨2983936,215735⟩ :=
  knownChunk [⟨2983936,215735⟩] mask113 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask114 : ℕ := eval% Sieve.marks (2983936+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block114 : Chunk ⟨2983936,215735⟩ ⟨3016704,217934⟩ :=
  knownChunk [⟨2995383,216494⟩,⟨2995384,216494⟩,⟨3016704,217934⟩] mask114 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask115 : ℕ := eval% Sieve.marks (3016704+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block115 : Chunk ⟨3016704,217934⟩ ⟨3049472,220101⟩ :=
  knownChunk [⟨3049472,220101⟩] mask115 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask116 : ℕ := eval% Sieve.marks (3049472+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block116 : Chunk ⟨3049472,220101⟩ ⟨3082240,222306⟩ :=
  knownChunk [⟨3070267,221476⟩,⟨3070268,221476⟩,⟨3082240,222306⟩] mask116 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask117 : ℕ := eval% Sieve.marks (3082240+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block117 : Chunk ⟨3082240,222306⟩ ⟨3115008,224497⟩ :=
  knownChunk [⟨3115008,224497⟩] mask117 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask118 : ℕ := eval% Sieve.marks (3115008+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block118 : Chunk ⟨3115008,224497⟩ ⟨3147776,226682⟩ :=
  knownChunk [⟨3147023,226633⟩,⟨3147024,226633⟩,⟨3147776,226682⟩] mask118 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask119 : ℕ := eval% Sieve.marks (3147776+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block119 : Chunk ⟨3147776,226682⟩ ⟨3180544,228874⟩ :=
  knownChunk [⟨3180544,228874⟩] mask119 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask120 : ℕ := eval% Sieve.marks (3180544+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block120 : Chunk ⟨3180544,228874⟩ ⟨3213312,231122⟩ :=
  knownChunk [⟨3213312,231122⟩] mask120 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask121 : ℕ := eval% Sieve.marks (3213312+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block121 : Chunk ⟨3213312,231122⟩ ⟨3246080,233315⟩ :=
  knownChunk [⟨3225698,231952⟩,⟨3225699,231952⟩,⟨3246080,233315⟩] mask121 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask122 : ℕ := eval% Sieve.marks (3246080+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block122 : Chunk ⟨3246080,233315⟩ ⟨3278848,235526⟩ :=
  knownChunk [⟨3278848,235526⟩] mask122 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask123 : ℕ := eval% Sieve.marks (3278848+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block123 : Chunk ⟨3278848,235526⟩ ⟨3311616,237677⟩ :=
  knownChunk [⟨3306340,237316⟩,⟨3306341,237317⟩,⟨3311616,237677⟩] mask123 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask124 : ℕ := eval% Sieve.marks (3311616+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block124 : Chunk ⟨3311616,237677⟩ ⟨3344384,239856⟩ :=
  knownChunk [⟨3344384,239856⟩] mask124 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask125 : ℕ := eval% Sieve.marks (3344384+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block125 : Chunk ⟨3344384,239856⟩ ⟨3377152,242012⟩ :=
  knownChunk [⟨3377152,242012⟩] mask125 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask126 : ℕ := eval% Sieve.marks (3377152+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block126 : Chunk ⟨3377152,242012⟩ ⟨3409920,244212⟩ :=
  knownChunk [⟨3388998,242812⟩,⟨3388999,242813⟩,⟨3409920,244212⟩] mask126 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask127 : ℕ := eval% Sieve.marks (3409920+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block127 : Chunk ⟨3409920,244212⟩ ⟨3442688,246415⟩ :=
  knownChunk [⟨3442688,246415⟩] mask127 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask128 : ℕ := eval% Sieve.marks (3442688+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block128 : Chunk ⟨3442688,246415⟩ ⟨3475456,248563⟩ :=
  knownChunk [⟨3473722,248451⟩,⟨3473723,248451⟩,⟨3475456,248563⟩] mask128 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask129 : ℕ := eval% Sieve.marks (3475456+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block129 : Chunk ⟨3475456,248563⟩ ⟨3508224,250682⟩ :=
  knownChunk [⟨3508224,250682⟩] mask129 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask130 : ℕ := eval% Sieve.marks (3508224+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block130 : Chunk ⟨3508224,250682⟩ ⟨3540992,252816⟩ :=
  knownChunk [⟨3540992,252816⟩] mask130 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask131 : ℕ := eval% Sieve.marks (3540992+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block131 : Chunk ⟨3540992,252816⟩ ⟨3573760,254992⟩ :=
  knownChunk [⟨3560565,254118⟩,⟨3560566,254118⟩,⟨3573760,254992⟩] mask131 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask132 : ℕ := eval% Sieve.marks (3573760+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block132 : Chunk ⟨3573760,254992⟩ ⟨3606528,257165⟩ :=
  knownChunk [⟨3606528,257165⟩] mask132 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask133 : ℕ := eval% Sieve.marks (3606528+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block133 : Chunk ⟨3606528,257165⟩ ⟨3639296,259375⟩ :=
  knownChunk [⟨3639296,259375⟩] mask133 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask134 : ℕ := eval% Sieve.marks (3639296+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block134 : Chunk ⟨3639296,259375⟩ ⟨3672064,261515⟩ :=
  knownChunk [⟨3649579,260041⟩,⟨3649580,260041⟩,⟨3672064,261515⟩] mask134 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask135 : ℕ := eval% Sieve.marks (3672064+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block135 : Chunk ⟨3672064,261515⟩ ⟨3704832,263721⟩ :=
  knownChunk [⟨3704832,263721⟩] mask135 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask136 : ℕ := eval% Sieve.marks (3704832+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block136 : Chunk ⟨3704832,263721⟩ ⟨3737600,265914⟩ :=
  knownChunk [⟨3737600,265914⟩] mask136 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask137 : ℕ := eval% Sieve.marks (3737600+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block137 : Chunk ⟨3737600,265914⟩ ⟨3770368,268042⟩ :=
  knownChunk [⟨3740818,266114⟩,⟨3740819,266114⟩,⟨3770368,268042⟩] mask137 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask138 : ℕ := eval% Sieve.marks (3770368+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block138 : Chunk ⟨3770368,268042⟩ ⟨3803136,270189⟩ :=
  knownChunk [⟨3803136,270189⟩] mask138 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask139 : ℕ := eval% Sieve.marks (3803136+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block139 : Chunk ⟨3803136,270189⟩ ⟨3835904,272376⟩ :=
  knownChunk [⟨3834338,272275⟩,⟨3834339,272275⟩,⟨3835904,272376⟩] mask139 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask140 : ℕ := eval% Sieve.marks (3835904+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block140 : Chunk ⟨3835904,272376⟩ ⟨3868672,274537⟩ :=
  knownChunk [⟨3868672,274537⟩] mask140 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask141 : ℕ := eval% Sieve.marks (3868672+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block141 : Chunk ⟨3868672,274537⟩ ⟨3901440,276697⟩ :=
  knownChunk [⟨3901440,276697⟩] mask141 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask142 : ℕ := eval% Sieve.marks (3901440+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block142 : Chunk ⟨3901440,276697⟩ ⟨3934208,278866⟩ :=
  knownChunk [⟨3930196,278601⟩,⟨3930197,278602⟩,⟨3934208,278866⟩] mask142 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask143 : ℕ := eval% Sieve.marks (3934208+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block143 : Chunk ⟨3934208,278866⟩ ⟨3966976,280998⟩ :=
  knownChunk [⟨3966976,280998⟩] mask143 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask144 : ℕ := eval% Sieve.marks (3966976+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block144 : Chunk ⟨3966976,280998⟩ ⟨3999744,283131⟩ :=
  knownChunk [⟨3999744,283131⟩] mask144 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask145 : ℕ := eval% Sieve.marks (3999744+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block145 : Chunk ⟨3999744,283131⟩ ⟨4032512,285298⟩ :=
  knownChunk [⟨4028450,285031⟩,⟨4028451,285031⟩,⟨4032512,285298⟩] mask145 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask146 : ℕ := eval% Sieve.marks (4032512+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block146 : Chunk ⟨4032512,285298⟩ ⟨4065280,287473⟩ :=
  knownChunk [⟨4065280,287473⟩] mask146 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask147 : ℕ := eval% Sieve.marks (4065280+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block147 : Chunk ⟨4065280,287473⟩ ⟨4098048,289643⟩ :=
  knownChunk [⟨4098048,289643⟩] mask147 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask148 : ℕ := eval% Sieve.marks (4098048+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block148 : Chunk ⟨4098048,289643⟩ ⟨4130816,291768⟩ :=
  knownChunk [⟨4129161,291666⟩,⟨4129162,291666⟩,⟨4130816,291768⟩] mask148 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask149 : ℕ := eval% Sieve.marks (4130816+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block149 : Chunk ⟨4130816,291768⟩ ⟨4163584,293926⟩ :=
  knownChunk [⟨4163584,293926⟩] mask149 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def mask150 : ℕ := eval% Sieve.marks (4163584+1) Sieve.wideRows
set_option maxRecDepth 8192 in
private def block150 : Chunk ⟨4163584,293926⟩ ⟨4194303,295947⟩ :=
  knownChunk [⟨4194303,295947⟩] mask150 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def part0_1 := joinChunk block0 block1
private def part0_2 := joinChunk part0_1 block2
private def part3_4 := joinChunk block3 block4
private def part0_4 := joinChunk part0_2 part3_4
private def part5_6 := joinChunk block5 block6
private def part5_7 := joinChunk part5_6 block7
private def part8_9 := joinChunk block8 block9
private def part5_9 := joinChunk part5_7 part8_9
private def part0_9 := joinChunk part0_4 part5_9
private def part10_11 := joinChunk block10 block11
private def part10_12 := joinChunk part10_11 block12
private def part13_14 := joinChunk block13 block14
private def part10_14 := joinChunk part10_12 part13_14
private def part15_16 := joinChunk block15 block16
private def part17_18 := joinChunk block17 block18
private def part15_18 := joinChunk part15_16 part17_18
private def part10_18 := joinChunk part10_14 part15_18
private def part0_18 := joinChunk part0_9 part10_18
private def part19_20 := joinChunk block19 block20
private def part19_21 := joinChunk part19_20 block21
private def part22_23 := joinChunk block22 block23
private def part19_23 := joinChunk part19_21 part22_23
private def part24_25 := joinChunk block24 block25
private def part24_26 := joinChunk part24_25 block26
private def part27_28 := joinChunk block27 block28
private def part24_28 := joinChunk part24_26 part27_28
private def part19_28 := joinChunk part19_23 part24_28
private def part29_30 := joinChunk block29 block30
private def part29_31 := joinChunk part29_30 block31
private def part32_33 := joinChunk block32 block33
private def part29_33 := joinChunk part29_31 part32_33
private def part34_35 := joinChunk block34 block35
private def part36_37 := joinChunk block36 block37
private def part34_37 := joinChunk part34_35 part36_37
private def part29_37 := joinChunk part29_33 part34_37
private def part19_37 := joinChunk part19_28 part29_37
private def part0_37 := joinChunk part0_18 part19_37
private def part38_39 := joinChunk block38 block39
private def part38_40 := joinChunk part38_39 block40
private def part41_42 := joinChunk block41 block42
private def part38_42 := joinChunk part38_40 part41_42
private def part43_44 := joinChunk block43 block44
private def part43_45 := joinChunk part43_44 block45
private def part46_47 := joinChunk block46 block47
private def part43_47 := joinChunk part43_45 part46_47
private def part38_47 := joinChunk part38_42 part43_47
private def part48_49 := joinChunk block48 block49
private def part48_50 := joinChunk part48_49 block50
private def part51_52 := joinChunk block51 block52
private def part48_52 := joinChunk part48_50 part51_52
private def part53_54 := joinChunk block53 block54
private def part55_56 := joinChunk block55 block56
private def part53_56 := joinChunk part53_54 part55_56
private def part48_56 := joinChunk part48_52 part53_56
private def part38_56 := joinChunk part38_47 part48_56
private def part57_58 := joinChunk block57 block58
private def part57_59 := joinChunk part57_58 block59
private def part60_61 := joinChunk block60 block61
private def part57_61 := joinChunk part57_59 part60_61
private def part62_63 := joinChunk block62 block63
private def part62_64 := joinChunk part62_63 block64
private def part65_66 := joinChunk block65 block66
private def part62_66 := joinChunk part62_64 part65_66
private def part57_66 := joinChunk part57_61 part62_66
private def part67_68 := joinChunk block67 block68
private def part67_69 := joinChunk part67_68 block69
private def part70_71 := joinChunk block70 block71
private def part67_71 := joinChunk part67_69 part70_71
private def part72_73 := joinChunk block72 block73
private def part74_75 := joinChunk block74 block75
private def part72_75 := joinChunk part72_73 part74_75
private def part67_75 := joinChunk part67_71 part72_75
private def part57_75 := joinChunk part57_66 part67_75
private def part38_75 := joinChunk part38_56 part57_75
private def part0_75 := joinChunk part0_37 part38_75
private def part76_77 := joinChunk block76 block77
private def part76_78 := joinChunk part76_77 block78
private def part79_80 := joinChunk block79 block80
private def part76_80 := joinChunk part76_78 part79_80
private def part81_82 := joinChunk block81 block82
private def part81_83 := joinChunk part81_82 block83
private def part84_85 := joinChunk block84 block85
private def part81_85 := joinChunk part81_83 part84_85
private def part76_85 := joinChunk part76_80 part81_85
private def part86_87 := joinChunk block86 block87
private def part86_88 := joinChunk part86_87 block88
private def part89_90 := joinChunk block89 block90
private def part86_90 := joinChunk part86_88 part89_90
private def part91_92 := joinChunk block91 block92
private def part93_94 := joinChunk block93 block94
private def part91_94 := joinChunk part91_92 part93_94
private def part86_94 := joinChunk part86_90 part91_94
private def part76_94 := joinChunk part76_85 part86_94
private def part95_96 := joinChunk block95 block96
private def part95_97 := joinChunk part95_96 block97
private def part98_99 := joinChunk block98 block99
private def part95_99 := joinChunk part95_97 part98_99
private def part100_101 := joinChunk block100 block101
private def part100_102 := joinChunk part100_101 block102
private def part103_104 := joinChunk block103 block104
private def part100_104 := joinChunk part100_102 part103_104
private def part95_104 := joinChunk part95_99 part100_104
private def part105_106 := joinChunk block105 block106
private def part105_107 := joinChunk part105_106 block107
private def part108_109 := joinChunk block108 block109
private def part105_109 := joinChunk part105_107 part108_109
private def part110_111 := joinChunk block110 block111
private def part112_113 := joinChunk block112 block113
private def part110_113 := joinChunk part110_111 part112_113
private def part105_113 := joinChunk part105_109 part110_113
private def part95_113 := joinChunk part95_104 part105_113
private def part76_113 := joinChunk part76_94 part95_113
private def part114_115 := joinChunk block114 block115
private def part114_116 := joinChunk part114_115 block116
private def part117_118 := joinChunk block117 block118
private def part114_118 := joinChunk part114_116 part117_118
private def part119_120 := joinChunk block119 block120
private def part119_121 := joinChunk part119_120 block121
private def part122_123 := joinChunk block122 block123
private def part119_123 := joinChunk part119_121 part122_123
private def part114_123 := joinChunk part114_118 part119_123
private def part124_125 := joinChunk block124 block125
private def part124_126 := joinChunk part124_125 block126
private def part127_128 := joinChunk block127 block128
private def part124_128 := joinChunk part124_126 part127_128
private def part129_130 := joinChunk block129 block130
private def part131_132 := joinChunk block131 block132
private def part129_132 := joinChunk part129_130 part131_132
private def part124_132 := joinChunk part124_128 part129_132
private def part114_132 := joinChunk part114_123 part124_132
private def part133_134 := joinChunk block133 block134
private def part133_135 := joinChunk part133_134 block135
private def part136_137 := joinChunk block136 block137
private def part133_137 := joinChunk part133_135 part136_137
private def part138_139 := joinChunk block138 block139
private def part140_141 := joinChunk block140 block141
private def part138_141 := joinChunk part138_139 part140_141
private def part133_141 := joinChunk part133_137 part138_141
private def part142_143 := joinChunk block142 block143
private def part142_144 := joinChunk part142_143 block144
private def part145_146 := joinChunk block145 block146
private def part142_146 := joinChunk part142_144 part145_146
private def part147_148 := joinChunk block147 block148
private def part149_150 := joinChunk block149 block150
private def part147_150 := joinChunk part147_148 part149_150
private def part142_150 := joinChunk part142_146 part147_150
private def part133_150 := joinChunk part133_141 part142_150
private def part114_150 := joinChunk part114_132 part133_150
private def part76_150 := joinChunk part76_113 part114_150
private def part0_150 := joinChunk part0_75 part76_150
def tab := part0_150.accepts
theorem table_sound : ∀ r, tab r → r.sound := (part0_150.sound (by simp [Px.sound])).1
end NoeDyadic.FiniteCheck

open OMA.S_oeis_a192820
namespace NoeDyadic.FiniteCheck
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def intervals0 : List Span := [
  ⟨⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,0⟩,
  ⟨⟨1,0⟩,⟨1,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,0⟩,
  ⟨⟨2,1⟩,⟨2,1⟩,⟨1,0⟩,⟨1,0⟩,⟨0,0⟩,0⟩,
  ⟨⟨3,2⟩,⟨3,2⟩,⟨1,0⟩,⟨1,0⟩,⟨0,0⟩,0⟩,
  ⟨⟨4,2⟩,⟨4,2⟩,⟨2,1⟩,⟨2,1⟩,⟨1,0⟩,1⟩,
  ⟨⟨5,3⟩,⟨5,3⟩,⟨2,1⟩,⟨2,1⟩,⟨1,0⟩,1⟩,
  ⟨⟨6,3⟩,⟨6,3⟩,⟨3,2⟩,⟨4,2⟩,⟨2,1⟩,1⟩,
  ⟨⟨7,4⟩,⟨7,4⟩,⟨3,2⟩,⟨4,2⟩,⟨2,1⟩,1⟩,
  ⟨⟨8,4⟩,⟨8,4⟩,⟨4,2⟩,⟨4,2⟩,⟨2,1⟩,1⟩,
  ⟨⟨9,4⟩,⟨9,4⟩,⟨4,2⟩,⟨4,2⟩,⟨2,1⟩,1⟩,
  ⟨⟨10,4⟩,⟨10,4⟩,⟨5,3⟩,⟨6,3⟩,⟨3,2⟩,1⟩,
  ⟨⟨11,5⟩,⟨11,5⟩,⟨5,3⟩,⟨6,3⟩,⟨3,2⟩,1⟩,
  ⟨⟨12,5⟩,⟨12,5⟩,⟨6,3⟩,⟨6,3⟩,⟨3,2⟩,1⟩,
  ⟨⟨13,6⟩,⟨13,6⟩,⟨6,3⟩,⟨6,3⟩,⟨3,2⟩,1⟩,
  ⟨⟨14,6⟩,⟨14,6⟩,⟨7,4⟩,⟨10,4⟩,⟨5,3⟩,1⟩,
  ⟨⟨15,6⟩,⟨15,6⟩,⟨7,4⟩,⟨10,4⟩,⟨5,3⟩,1⟩,
  ⟨⟨16,6⟩,⟨16,6⟩,⟨8,4⟩,⟨10,4⟩,⟨5,3⟩,1⟩,
  ⟨⟨17,7⟩,⟨17,7⟩,⟨8,4⟩,⟨10,4⟩,⟨5,3⟩,2⟩,
  ⟨⟨18,7⟩,⟨18,7⟩,⟨9,4⟩,⟨10,4⟩,⟨5,3⟩,2⟩,
  ⟨⟨19,8⟩,⟨19,8⟩,⟨9,4⟩,⟨10,4⟩,⟨5,3⟩,2⟩,
  ⟨⟨20,8⟩,⟨20,8⟩,⟨10,4⟩,⟨10,4⟩,⟨5,3⟩,2⟩,
  ⟨⟨21,8⟩,⟨21,8⟩,⟨10,4⟩,⟨10,4⟩,⟨5,3⟩,2⟩,
  ⟨⟨22,8⟩,⟨22,8⟩,⟨11,5⟩,⟨11,5⟩,⟨5,3⟩,3⟩,
  ⟨⟨23,9⟩,⟨23,9⟩,⟨11,5⟩,⟨11,5⟩,⟨5,3⟩,3⟩]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def intervals24 : List Span := [
  ⟨⟨24,9⟩,⟨24,9⟩,⟨12,5⟩,⟨12,5⟩,⟨6,3⟩,3⟩,
  ⟨⟨25,9⟩,⟨25,9⟩,⟨12,5⟩,⟨12,5⟩,⟨6,3⟩,3⟩,
  ⟨⟨26,9⟩,⟨26,9⟩,⟨13,6⟩,⟨14,6⟩,⟨7,4⟩,3⟩,
  ⟨⟨27,9⟩,⟨27,9⟩,⟨13,6⟩,⟨14,6⟩,⟨7,4⟩,3⟩,
  ⟨⟨28,9⟩,⟨28,9⟩,⟨14,6⟩,⟨14,6⟩,⟨7,4⟩,3⟩,
  ⟨⟨29,10⟩,⟨29,10⟩,⟨14,6⟩,⟨14,6⟩,⟨7,4⟩,3⟩,
  ⟨⟨30,10⟩,⟨30,10⟩,⟨15,6⟩,⟨15,6⟩,⟨7,4⟩,3⟩,
  ⟨⟨31,11⟩,⟨31,11⟩,⟨15,6⟩,⟨15,6⟩,⟨7,4⟩,3⟩,
  ⟨⟨32,11⟩,⟨32,11⟩,⟨16,6⟩,⟨16,6⟩,⟨8,4⟩,3⟩,
  ⟨⟨33,11⟩,⟨33,11⟩,⟨16,6⟩,⟨16,6⟩,⟨8,4⟩,3⟩,
  ⟨⟨34,11⟩,⟨34,11⟩,⟨17,7⟩,⟨17,7⟩,⟨8,4⟩,4⟩,
  ⟨⟨35,11⟩,⟨35,11⟩,⟨17,7⟩,⟨17,7⟩,⟨8,4⟩,4⟩,
  ⟨⟨36,11⟩,⟨36,11⟩,⟨18,7⟩,⟨18,7⟩,⟨9,4⟩,4⟩,
  ⟨⟨37,12⟩,⟨37,12⟩,⟨18,7⟩,⟨18,7⟩,⟨9,4⟩,4⟩,
  ⟨⟨38,12⟩,⟨38,12⟩,⟨19,8⟩,⟨22,8⟩,⟨11,5⟩,4⟩,
  ⟨⟨39,12⟩,⟨39,12⟩,⟨19,8⟩,⟨22,8⟩,⟨11,5⟩,4⟩,
  ⟨⟨40,12⟩,⟨40,12⟩,⟨20,8⟩,⟨22,8⟩,⟨11,5⟩,4⟩,
  ⟨⟨41,13⟩,⟨41,13⟩,⟨20,8⟩,⟨22,8⟩,⟨11,5⟩,4⟩,
  ⟨⟨42,13⟩,⟨42,13⟩,⟨21,8⟩,⟨22,8⟩,⟨11,5⟩,4⟩,
  ⟨⟨43,14⟩,⟨43,14⟩,⟨21,8⟩,⟨22,8⟩,⟨11,5⟩,5⟩,
  ⟨⟨44,14⟩,⟨44,14⟩,⟨22,8⟩,⟨22,8⟩,⟨11,5⟩,5⟩,
  ⟨⟨45,14⟩,⟨45,14⟩,⟨22,8⟩,⟨22,8⟩,⟨11,5⟩,5⟩,
  ⟨⟨46,14⟩,⟨46,14⟩,⟨23,9⟩,⟨26,9⟩,⟨13,6⟩,5⟩,
  ⟨⟨47,15⟩,⟨47,15⟩,⟨23,9⟩,⟨26,9⟩,⟨13,6⟩,5⟩]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def intervals48 : List Span := [
  ⟨⟨48,15⟩,⟨48,15⟩,⟨24,9⟩,⟨26,9⟩,⟨13,6⟩,5⟩,
  ⟨⟨49,15⟩,⟨49,15⟩,⟨24,9⟩,⟨26,9⟩,⟨13,6⟩,5⟩,
  ⟨⟨50,15⟩,⟨50,15⟩,⟨25,9⟩,⟨26,9⟩,⟨13,6⟩,5⟩,
  ⟨⟨51,15⟩,⟨51,15⟩,⟨25,9⟩,⟨26,9⟩,⟨13,6⟩,5⟩,
  ⟨⟨52,15⟩,⟨52,15⟩,⟨26,9⟩,⟨26,9⟩,⟨13,6⟩,5⟩,
  ⟨⟨53,16⟩,⟨53,16⟩,⟨26,9⟩,⟨26,9⟩,⟨13,6⟩,5⟩,
  ⟨⟨54,16⟩,⟨54,16⟩,⟨27,9⟩,⟨27,9⟩,⟨13,6⟩,5⟩,
  ⟨⟨55,16⟩,⟨55,16⟩,⟨27,9⟩,⟨27,9⟩,⟨13,6⟩,5⟩,
  ⟨⟨56,16⟩,⟨56,16⟩,⟨28,9⟩,⟨28,9⟩,⟨14,6⟩,5⟩,
  ⟨⟨57,16⟩,⟨57,16⟩,⟨28,9⟩,⟨28,9⟩,⟨14,6⟩,5⟩,
  ⟨⟨58,16⟩,⟨58,16⟩,⟨29,10⟩,⟨29,10⟩,⟨14,6⟩,6⟩,
  ⟨⟨59,17⟩,⟨59,17⟩,⟨29,10⟩,⟨29,10⟩,⟨14,6⟩,6⟩,
  ⟨⟨60,17⟩,⟨60,17⟩,⟨30,10⟩,⟨30,10⟩,⟨15,6⟩,6⟩,
  ⟨⟨61,18⟩,⟨61,18⟩,⟨30,10⟩,⟨30,10⟩,⟨15,6⟩,6⟩,
  ⟨⟨62,18⟩,⟨62,18⟩,⟨31,11⟩,⟨34,11⟩,⟨17,7⟩,6⟩,
  ⟨⟨63,18⟩,⟨63,18⟩,⟨31,11⟩,⟨34,11⟩,⟨17,7⟩,6⟩,
  ⟨⟨64,18⟩,⟨64,18⟩,⟨32,11⟩,⟨34,11⟩,⟨17,7⟩,6⟩,
  ⟨⟨65,18⟩,⟨65,18⟩,⟨32,11⟩,⟨34,11⟩,⟨17,7⟩,6⟩,
  ⟨⟨66,18⟩,⟨66,18⟩,⟨33,11⟩,⟨34,11⟩,⟨17,7⟩,6⟩,
  ⟨⟨67,19⟩,⟨67,19⟩,⟨33,11⟩,⟨34,11⟩,⟨17,7⟩,6⟩,
  ⟨⟨68,19⟩,⟨68,19⟩,⟨34,11⟩,⟨34,11⟩,⟨17,7⟩,6⟩,
  ⟨⟨69,19⟩,⟨69,19⟩,⟨34,11⟩,⟨34,11⟩,⟨17,7⟩,6⟩,
  ⟨⟨70,19⟩,⟨70,19⟩,⟨35,11⟩,⟨35,11⟩,⟨17,7⟩,6⟩,
  ⟨⟨71,20⟩,⟨71,20⟩,⟨35,11⟩,⟨35,11⟩,⟨17,7⟩,6⟩]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def intervals72 : List Span := [
  ⟨⟨72,20⟩,⟨72,20⟩,⟨36,11⟩,⟨36,11⟩,⟨18,7⟩,6⟩,
  ⟨⟨73,21⟩,⟨73,21⟩,⟨36,11⟩,⟨36,11⟩,⟨18,7⟩,7⟩,
  ⟨⟨74,21⟩,⟨74,21⟩,⟨37,12⟩,⟨38,12⟩,⟨19,8⟩,7⟩,
  ⟨⟨75,21⟩,⟨75,21⟩,⟨37,12⟩,⟨38,12⟩,⟨19,8⟩,7⟩,
  ⟨⟨76,21⟩,⟨76,21⟩,⟨38,12⟩,⟨38,12⟩,⟨19,8⟩,7⟩,
  ⟨⟨77,21⟩,⟨77,21⟩,⟨38,12⟩,⟨38,12⟩,⟨19,8⟩,7⟩,
  ⟨⟨78,21⟩,⟨78,21⟩,⟨39,12⟩,⟨39,12⟩,⟨19,8⟩,7⟩,
  ⟨⟨79,22⟩,⟨79,22⟩,⟨39,12⟩,⟨39,12⟩,⟨19,8⟩,7⟩,
  ⟨⟨80,22⟩,⟨81,22⟩,⟨40,12⟩,⟨40,12⟩,⟨20,8⟩,7⟩,
  ⟨⟨82,22⟩,⟨83,23⟩,⟨41,13⟩,⟨41,13⟩,⟨20,8⟩,8⟩,
  ⟨⟨84,23⟩,⟨85,23⟩,⟨42,13⟩,⟨42,13⟩,⟨21,8⟩,8⟩,
  ⟨⟨86,23⟩,⟨87,23⟩,⟨43,14⟩,⟨46,14⟩,⟨23,9⟩,8⟩,
  ⟨⟨88,23⟩,⟨89,24⟩,⟨44,14⟩,⟨46,14⟩,⟨23,9⟩,8⟩,
  ⟨⟨90,24⟩,⟨91,24⟩,⟨45,14⟩,⟨46,14⟩,⟨23,9⟩,8⟩,
  ⟨⟨92,24⟩,⟨93,24⟩,⟨46,14⟩,⟨46,14⟩,⟨23,9⟩,8⟩,
  ⟨⟨94,24⟩,⟨95,24⟩,⟨47,15⟩,⟨47,15⟩,⟨23,9⟩,9⟩,
  ⟨⟨96,24⟩,⟨97,25⟩,⟨48,15⟩,⟨48,15⟩,⟨24,9⟩,9⟩,
  ⟨⟨98,25⟩,⟨99,25⟩,⟨49,15⟩,⟨49,15⟩,⟨24,9⟩,9⟩,
  ⟨⟨100,25⟩,⟨101,26⟩,⟨50,15⟩,⟨50,15⟩,⟨25,9⟩,9⟩,
  ⟨⟨102,26⟩,⟨103,27⟩,⟨51,15⟩,⟨51,15⟩,⟨25,9⟩,9⟩,
  ⟨⟨104,27⟩,⟨105,27⟩,⟨52,15⟩,⟨52,15⟩,⟨26,9⟩,9⟩,
  ⟨⟨106,27⟩,⟨107,28⟩,⟨53,16⟩,⟨58,16⟩,⟨29,10⟩,10⟩,
  ⟨⟨108,28⟩,⟨109,29⟩,⟨54,16⟩,⟨58,16⟩,⟨29,10⟩,10⟩,
  ⟨⟨110,29⟩,⟨111,29⟩,⟨55,16⟩,⟨58,16⟩,⟨29,10⟩,10⟩]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def intervals96 : List Span := [
  ⟨⟨112,29⟩,⟨113,30⟩,⟨56,16⟩,⟨58,16⟩,⟨29,10⟩,10⟩,
  ⟨⟨114,30⟩,⟨115,30⟩,⟨57,16⟩,⟨58,16⟩,⟨29,10⟩,10⟩,
  ⟨⟨116,30⟩,⟨117,30⟩,⟨58,16⟩,⟨58,16⟩,⟨29,10⟩,10⟩,
  ⟨⟨118,30⟩,⟨119,30⟩,⟨59,17⟩,⟨59,17⟩,⟨29,10⟩,11⟩,
  ⟨⟨120,30⟩,⟨122,30⟩,⟨61,18⟩,⟨62,18⟩,⟨31,11⟩,11⟩,
  ⟨⟨123,30⟩,⟨125,30⟩,⟨62,18⟩,⟨62,18⟩,⟨31,11⟩,11⟩,
  ⟨⟨126,30⟩,⟨128,31⟩,⟨64,18⟩,⟨64,18⟩,⟨32,11⟩,11⟩,
  ⟨⟨129,31⟩,⟨131,32⟩,⟨65,18⟩,⟨65,18⟩,⟨32,11⟩,11⟩,
  ⟨⟨132,32⟩,⟨134,32⟩,⟨67,19⟩,⟨67,19⟩,⟨33,11⟩,12⟩,
  ⟨⟨135,32⟩,⟨137,33⟩,⟨68,19⟩,⟨68,19⟩,⟨34,11⟩,12⟩,
  ⟨⟨138,33⟩,⟨140,34⟩,⟨70,19⟩,⟨70,19⟩,⟨35,11⟩,12⟩,
  ⟨⟨141,34⟩,⟨143,34⟩,⟨71,20⟩,⟨71,20⟩,⟨35,11⟩,13⟩,
  ⟨⟨144,34⟩,⟨146,34⟩,⟨73,21⟩,⟨74,21⟩,⟨37,12⟩,13⟩,
  ⟨⟨147,34⟩,⟨148,34⟩,⟨74,21⟩,⟨74,21⟩,⟨37,12⟩,13⟩,
  ⟨⟨149,35⟩,⟨151,36⟩,⟨75,21⟩,⟨75,21⟩,⟨37,12⟩,14⟩,
  ⟨⟨152,36⟩,⟨154,36⟩,⟨77,21⟩,⟨77,21⟩,⟨38,12⟩,14⟩,
  ⟨⟨155,36⟩,⟨157,37⟩,⟨78,21⟩,⟨78,21⟩,⟨39,12⟩,14⟩,
  ⟨⟨158,37⟩,⟨160,37⟩,⟨80,22⟩,⟨82,22⟩,⟨41,13⟩,14⟩,
  ⟨⟨161,37⟩,⟨164,38⟩,⟨82,22⟩,⟨82,22⟩,⟨41,13⟩,14⟩,
  ⟨⟨165,38⟩,⟨168,39⟩,⟨84,23⟩,⟨86,23⟩,⟨43,14⟩,14⟩,
  ⟨⟨169,39⟩,⟨172,39⟩,⟨86,23⟩,⟨86,23⟩,⟨43,14⟩,14⟩,
  ⟨⟨173,40⟩,⟨176,40⟩,⟨88,23⟩,⟨88,23⟩,⟨44,14⟩,14⟩,
  ⟨⟨177,40⟩,⟨180,41⟩,⟨90,24⟩,⟨94,24⟩,⟨47,15⟩,14⟩,
  ⟨⟨181,42⟩,⟨184,42⟩,⟨92,24⟩,⟨94,24⟩,⟨47,15⟩,15⟩]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def intervals120 : List Span := [
  ⟨⟨185,42⟩,⟨188,42⟩,⟨94,24⟩,⟨94,24⟩,⟨47,15⟩,15⟩,
  ⟨⟨189,42⟩,⟨192,43⟩,⟨96,24⟩,⟨96,24⟩,⟨48,15⟩,15⟩,
  ⟨⟨193,44⟩,⟨196,44⟩,⟨98,25⟩,⟨98,25⟩,⟨49,15⟩,16⟩,
  ⟨⟨197,45⟩,⟨200,46⟩,⟨100,25⟩,⟨100,25⟩,⟨50,15⟩,16⟩,
  ⟨⟨201,46⟩,⟨205,46⟩,⟨102,26⟩,⟨102,26⟩,⟨51,15⟩,17⟩,
  ⟨⟨206,46⟩,⟨210,46⟩,⟨105,27⟩,⟨106,27⟩,⟨53,16⟩,17⟩,
  ⟨⟨211,47⟩,⟨215,47⟩,⟨107,28⟩,⟨107,28⟩,⟨53,16⟩,18⟩,
  ⟨⟨216,47⟩,⟨220,47⟩,⟨110,29⟩,⟨122,30⟩,⟨61,18⟩,18⟩,
  ⟨⟨221,47⟩,⟨225,48⟩,⟨112,29⟩,⟨122,30⟩,⟨61,18⟩,18⟩,
  ⟨⟨226,48⟩,⟨226,48⟩,⟨113,30⟩,⟨122,30⟩,⟨61,18⟩,18⟩,
  ⟨⟨227,49⟩,⟨231,50⟩,⟨115,30⟩,⟨122,30⟩,⟨61,18⟩,19⟩,
  ⟨⟨232,50⟩,⟨236,51⟩,⟨118,30⟩,⟨122,30⟩,⟨61,18⟩,19⟩,
  ⟨⟨237,51⟩,⟨241,53⟩,⟨120,30⟩,⟨122,30⟩,⟨61,18⟩,19⟩,
  ⟨⟨242,53⟩,⟨247,53⟩,⟨123,30⟩,⟨123,30⟩,⟨61,18⟩,19⟩,
  ⟨⟨248,53⟩,⟨253,54⟩,⟨126,30⟩,⟨126,30⟩,⟨63,18⟩,19⟩,
  ⟨⟨254,54⟩,⟨259,55⟩,⟨129,31⟩,⟨129,31⟩,⟨64,18⟩,20⟩,
  ⟨⟨260,55⟩,⟨265,56⟩,⟨132,32⟩,⟨134,32⟩,⟨67,19⟩,21⟩,
  ⟨⟨266,56⟩,⟨271,58⟩,⟨135,32⟩,⟨135,32⟩,⟨67,19⟩,21⟩,
  ⟨⟨272,58⟩,⟨277,59⟩,⟨138,33⟩,⟨146,34⟩,⟨73,21⟩,21⟩,
  ⟨⟨278,59⟩,⟨283,61⟩,⟨141,34⟩,⟨146,34⟩,⟨73,21⟩,21⟩,
  ⟨⟨284,61⟩,⟨290,61⟩,⟨145,34⟩,⟨146,34⟩,⟨73,21⟩,21⟩,
  ⟨⟨291,61⟩,⟨297,62⟩,⟨148,34⟩,⟨148,34⟩,⟨74,21⟩,21⟩,
  ⟨⟨298,62⟩,⟨304,62⟩,⟨152,36⟩,⟨152,36⟩,⟨76,21⟩,23⟩,
  ⟨⟨305,62⟩,⟨311,64⟩,⟨155,36⟩,⟨155,36⟩,⟨77,21⟩,24⟩]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def intervals144 : List Span := [
  ⟨⟨312,64⟩,⟨318,66⟩,⟨159,37⟩,⟨159,37⟩,⟨79,22⟩,24⟩,
  ⟨⟨319,66⟩,⟨325,66⟩,⟨162,37⟩,⟨162,37⟩,⟨81,22⟩,24⟩,
  ⟨⟨326,66⟩,⟨333,67⟩,⟨166,38⟩,⟨166,38⟩,⟨83,23⟩,24⟩,
  ⟨⟨334,67⟩,⟨341,68⟩,⟨170,39⟩,⟨170,39⟩,⟨85,23⟩,25⟩,
  ⟨⟨342,68⟩,⟨349,70⟩,⟨174,40⟩,⟨178,40⟩,⟨89,24⟩,26⟩,
  ⟨⟨350,70⟩,⟨357,71⟩,⟨178,40⟩,⟨178,40⟩,⟨89,24⟩,26⟩,
  ⟨⟨358,71⟩,⟨365,72⟩,⟨182,42⟩,⟨182,42⟩,⟨91,24⟩,28⟩,
  ⟨⟨366,72⟩,⟨374,74⟩,⟨187,42⟩,⟨187,42⟩,⟨93,24⟩,28⟩,
  ⟨⟨375,74⟩,⟨383,76⟩,⟨191,43⟩,⟨218,47⟩,⟨109,29⟩,28⟩,
  ⟨⟨384,76⟩,⟨392,77⟩,⟨196,44⟩,⟨218,47⟩,⟨109,29⟩,29⟩,
  ⟨⟨393,77⟩,⟨401,79⟩,⟨200,46⟩,⟨218,47⟩,⟨109,29⟩,29⟩,
  ⟨⟨402,79⟩,⟨411,80⟩,⟨205,46⟩,⟨218,47⟩,⟨109,29⟩,29⟩,
  ⟨⟨412,80⟩,⟨421,82⟩,⟨210,46⟩,⟨218,47⟩,⟨109,29⟩,29⟩,
  ⟨⟨422,82⟩,⟨431,83⟩,⟨215,47⟩,⟨218,47⟩,⟨109,29⟩,29⟩,
  ⟨⟨432,83⟩,⟨441,85⟩,⟨220,47⟩,⟨220,47⟩,⟨110,29⟩,30⟩,
  ⟨⟨442,85⟩,⟨452,87⟩,⟨226,48⟩,⟨226,48⟩,⟨113,30⟩,30⟩,
  ⟨⟨453,87⟩,⟨463,90⟩,⟨231,50⟩,⟨231,50⟩,⟨115,30⟩,32⟩,
  ⟨⟨464,90⟩,⟨474,91⟩,⟨237,51⟩,⟨237,51⟩,⟨118,30⟩,34⟩,
  ⟨⟨475,91⟩,⟨485,92⟩,⟨242,53⟩,⟨242,53⟩,⟨121,30⟩,36⟩,
  ⟨⟨486,92⟩,⟨497,94⟩,⟨248,53⟩,⟨248,53⟩,⟨124,30⟩,36⟩,
  ⟨⟨498,94⟩,⟨509,97⟩,⟨254,54⟩,⟨254,54⟩,⟨127,31⟩,36⟩,
  ⟨⟨510,97⟩,⟨521,98⟩,⟨260,55⟩,⟨262,55⟩,⟨131,32⟩,37⟩,
  ⟨⟨522,98⟩,⟨534,99⟩,⟨267,56⟩,⟨267,56⟩,⟨133,32⟩,38⟩,
  ⟨⟨535,99⟩,⟨547,101⟩,⟨273,58⟩,⟨274,58⟩,⟨137,33⟩,39⟩]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def intervals168 : List Span := [
  ⟨⟨548,101⟩,⟨560,102⟩,⟨280,59⟩,⟨280,59⟩,⟨140,34⟩,39⟩,
  ⟨⟨561,102⟩,⟨574,105⟩,⟨287,61⟩,⟨302,62⟩,⟨151,36⟩,41⟩,
  ⟨⟨575,105⟩,⟨588,107⟩,⟨294,62⟩,⟨302,62⟩,⟨151,36⟩,41⟩,
  ⟨⟨589,107⟩,⟨602,110⟩,⟨301,62⟩,⟨302,62⟩,⟨151,36⟩,41⟩,
  ⟨⟨603,110⟩,⟨617,113⟩,⟨308,63⟩,⟨308,63⟩,⟨154,36⟩,43⟩,
  ⟨⟨618,113⟩,⟨632,115⟩,⟨316,65⟩,⟨316,65⟩,⟨158,37⟩,44⟩,
  ⟨⟨633,115⟩,⟨647,118⟩,⟨323,66⟩,⟨326,66⟩,⟨163,38⟩,44⟩,
  ⟨⟨648,118⟩,⟨663,121⟩,⟨331,67⟩,⟨334,67⟩,⟨167,39⟩,45⟩,
  ⟨⟨664,121⟩,⟨679,123⟩,⟨339,68⟩,⟨346,68⟩,⟨173,40⟩,45⟩,
  ⟨⟨680,123⟩,⟨696,125⟩,⟨348,69⟩,⟨348,69⟩,⟨174,40⟩,46⟩,
  ⟨⟨697,125⟩,⟨713,127⟩,⟨356,71⟩,⟨358,71⟩,⟨179,41⟩,48⟩,
  ⟨⟨714,127⟩,⟨730,129⟩,⟨365,72⟩,⟨365,72⟩,⟨182,42⟩,48⟩,
  ⟨⟨731,129⟩,⟨748,132⟩,⟨374,74⟩,⟨374,74⟩,⟨187,42⟩,50⟩,
  ⟨⟨749,132⟩,⟨766,135⟩,⟨383,76⟩,⟨386,76⟩,⟨193,44⟩,51⟩,
  ⟨⟨767,135⟩,⟨785,137⟩,⟨392,77⟩,⟨394,77⟩,⟨197,45⟩,51⟩,
  ⟨⟨786,137⟩,⟨804,139⟩,⟨402,79⟩,⟨402,79⟩,⟨201,46⟩,52⟩,
  ⟨⟨805,139⟩,⟨824,143⟩,⟨412,80⟩,⟨412,80⟩,⟨206,46⟩,54⟩,
  ⟨⟨825,143⟩,⟨844,146⟩,⟨422,82⟩,⟨422,82⟩,⟨211,47⟩,55⟩,
  ⟨⟨845,146⟩,⟨865,150⟩,⟨432,83⟩,⟨432,83⟩,⟨216,47⟩,57⟩,
  ⟨⟨866,150⟩,⟨886,153⟩,⟨443,86⟩,⟨446,86⟩,⟨223,48⟩,59⟩,
  ⟨⟨887,154⟩,⟨908,155⟩,⟨454,87⟩,⟨454,87⟩,⟨227,49⟩,60⟩,
  ⟨⟨909,155⟩,⟨930,158⟩,⟨465,90⟩,⟨466,90⟩,⟨233,51⟩,61⟩,
  ⟨⟨931,158⟩,⟨953,162⟩,⟨476,91⟩,⟨478,91⟩,⟨239,52⟩,62⟩,
  ⟨⟨954,162⟩,⟨976,164⟩,⟨488,93⟩,⟨488,93⟩,⟨244,53⟩,63⟩]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def intervals192 : List Span := [
  ⟨⟨977,165⟩,⟨1000,168⟩,⟨500,95⟩,⟨502,95⟩,⟨251,54⟩,65⟩,
  ⟨⟨1001,168⟩,⟨1025,172⟩,⟨512,97⟩,⟨514,97⟩,⟨257,55⟩,66⟩,
  ⟨⟨1026,172⟩,⟨1050,176⟩,⟨525,99⟩,⟨538,99⟩,⟨269,57⟩,67⟩,
  ⟨⟨1051,177⟩,⟨1076,180⟩,⟨538,99⟩,⟨538,99⟩,⟨269,57⟩,67⟩,
  ⟨⟨1077,180⟩,⟨1102,184⟩,⟨551,101⟩,⟨554,101⟩,⟨277,59⟩,68⟩,
  ⟨⟨1103,185⟩,⟨1129,189⟩,⟨564,103⟩,⟨566,103⟩,⟨283,61⟩,69⟩,
  ⟨⟨1130,189⟩,⟨1157,191⟩,⟨578,106⟩,⟨586,106⟩,⟨293,62⟩,71⟩,
  ⟨⟨1158,191⟩,⟨1185,194⟩,⟨592,107⟩,⟨592,107⟩,⟨296,62⟩,72⟩,
  ⟨⟨1186,194⟩,⟨1214,198⟩,⟨607,111⟩,⟨607,111⟩,⟨303,62⟩,77⟩,
  ⟨⟨1215,198⟩,⟨1244,203⟩,⟨622,114⟩,⟨622,114⟩,⟨311,64⟩,79⟩,
  ⟨⟨1245,203⟩,⟨1275,205⟩,⟨637,115⟩,⟨637,115⟩,⟨318,66⟩,79⟩,
  ⟨⟨1276,205⟩,⟨1306,213⟩,⟨653,119⟩,⟨653,119⟩,⟨326,66⟩,83⟩,
  ⟨⟨1307,214⟩,⟨1338,217⟩,⟨669,121⟩,⟨669,121⟩,⟨334,67⟩,85⟩,
  ⟨⟨1339,217⟩,⟨1371,219⟩,⟨685,124⟩,⟨685,124⟩,⟨342,68⟩,87⟩,
  ⟨⟨1372,219⟩,⟨1405,222⟩,⟨702,126⟩,⟨702,126⟩,⟨351,70⟩,87⟩,
  ⟨⟨1406,222⟩,⟨1440,228⟩,⟨720,128⟩,⟨720,128⟩,⟨360,72⟩,88⟩,
  ⟨⟨1441,228⟩,⟨1476,233⟩,⟨738,130⟩,⟨738,130⟩,⟨369,73⟩,90⟩,
  ⟨⟨1477,233⟩,⟨1512,240⟩,⟨756,133⟩,⟨756,133⟩,⟨378,74⟩,93⟩,
  ⟨⟨1513,240⟩,⟨1549,244⟩,⟨774,137⟩,⟨774,137⟩,⟨387,76⟩,95⟩,
  ⟨⟨1550,244⟩,⟨1587,250⟩,⟨793,138⟩,⟨793,138⟩,⟨396,77⟩,96⟩,
  ⟨⟨1588,250⟩,⟨1626,257⟩,⟨813,141⟩,⟨813,141⟩,⟨406,79⟩,98⟩,
  ⟨⟨1627,258⟩,⟨1666,261⟩,⟨833,145⟩,⟨833,145⟩,⟨416,80⟩,102⟩,
  ⟨⟨1667,262⟩,⟨1707,266⟩,⟨853,147⟩,⟨853,147⟩,⟨426,82⟩,103⟩,
  ⟨⟨1708,266⟩,⟨1749,272⟩,⟨874,150⟩,⟨874,150⟩,⟨437,84⟩,104⟩]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def intervals216 : List Span := [
  ⟨⟨1750,272⟩,⟨1792,278⟩,⟨896,154⟩,⟨896,154⟩,⟨448,86⟩,107⟩,
  ⟨⟨1793,278⟩,⟨1836,282⟩,⟨918,156⟩,⟨918,156⟩,⟨459,88⟩,108⟩,
  ⟨⟨1837,282⟩,⟨1881,289⟩,⟨940,159⟩,⟨940,159⟩,⟨470,91⟩,109⟩,
  ⟨⟨1882,289⟩,⟨1928,293⟩,⟨964,162⟩,⟨964,162⟩,⟨482,92⟩,111⟩,
  ⟨⟨1929,293⟩,⟨1976,298⟩,⟨988,166⟩,⟨988,166⟩,⟨494,94⟩,114⟩,
  ⟨⟨1977,298⟩,⟨2025,306⟩,⟨1012,169⟩,⟨1012,169⟩,⟨506,96⟩,116⟩,
  ⟨⟨2026,306⟩,⟨2075,312⟩,⟨1037,174⟩,⟨1037,174⟩,⟨518,97⟩,121⟩,
  ⟨⟨2076,312⟩,⟨2126,319⟩,⟨1063,179⟩,⟨1063,179⟩,⟨531,99⟩,125⟩,
  ⟨⟨2127,319⟩,⟨2179,327⟩,⟨1089,181⟩,⟨1089,181⟩,⟨544,100⟩,127⟩,
  ⟨⟨2180,327⟩,⟨2233,331⟩,⟨1116,186⟩,⟨1116,186⟩,⟨558,102⟩,131⟩,
  ⟨⟨2234,331⟩,⟨2288,340⟩,⟨1144,189⟩,⟨1144,189⟩,⟨572,105⟩,132⟩,
  ⟨⟨2289,340⟩,⟨2345,347⟩,⟨1172,193⟩,⟨1172,193⟩,⟨586,106⟩,136⟩,
  ⟨⟨2346,347⟩,⟨2403,357⟩,⟨1201,197⟩,⟨1201,197⟩,⟨600,109⟩,139⟩,
  ⟨⟨2404,357⟩,⟨2463,364⟩,⟨1231,202⟩,⟨1231,202⟩,⟨615,112⟩,142⟩,
  ⟨⟨2464,364⟩,⟨2524,369⟩,⟨1262,205⟩,⟨1262,205⟩,⟨631,115⟩,142⟩,
  ⟨⟨2525,369⟩,⟨2587,376⟩,⟨1293,210⟩,⟨1293,210⟩,⟨646,117⟩,146⟩,
  ⟨⟨2588,376⟩,⟨2651,383⟩,⟨1325,216⟩,⟨1325,216⟩,⟨662,121⟩,149⟩,
  ⟨⟨2652,383⟩,⟨2717,396⟩,⟨1358,217⟩,⟨1358,217⟩,⟨679,123⟩,150⟩,
  ⟨⟨2718,396⟩,⟨2784,404⟩,⟨1392,221⟩,⟨1392,221⟩,⟨696,125⟩,153⟩,
  ⟨⟨2785,404⟩,⟨2853,414⟩,⟨1426,224⟩,⟨1426,224⟩,⟨713,127⟩,156⟩,
  ⟨⟨2854,414⟩,⟨2924,422⟩,⟨1462,232⟩,⟨1462,232⟩,⟨731,129⟩,163⟩,
  ⟨⟨2925,422⟩,⟨2997,429⟩,⟨1498,238⟩,⟨1498,238⟩,⟨749,132⟩,167⟩,
  ⟨⟨2998,429⟩,⟨3071,439⟩,⟨1535,242⟩,⟨1535,242⟩,⟨767,135⟩,169⟩,
  ⟨⟨3072,439⟩,⟨3147,446⟩,⟨1573,248⟩,⟨1573,248⟩,⟨786,137⟩,174⟩]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def intervals240 : List Span := [
  ⟨⟨3148,446⟩,⟨3225,456⟩,⟨1612,254⟩,⟨1612,254⟩,⟨806,139⟩,180⟩,
  ⟨⟨3226,456⟩,⟨3305,464⟩,⟨1652,259⟩,⟨1652,259⟩,⟨826,143⟩,182⟩,
  ⟨⟨3306,464⟩,⟨3387,476⟩,⟨1693,264⟩,⟨1693,264⟩,⟨846,146⟩,186⟩,
  ⟨⟨3388,476⟩,⟨3471,487⟩,⟨1735,270⟩,⟨1735,270⟩,⟨867,150⟩,189⟩,
  ⟨⟨3472,487⟩,⟨3557,498⟩,⟨1778,275⟩,⟨1778,275⟩,⟨889,154⟩,192⟩,
  ⟨⟨3558,498⟩,⟨3645,510⟩,⟨1822,280⟩,⟨1822,280⟩,⟨911,156⟩,196⟩,
  ⟨⟨3646,510⟩,⟨3736,521⟩,⟨1868,285⟩,⟨1868,285⟩,⟨934,158⟩,201⟩,
  ⟨⟨3737,521⟩,⟨3829,531⟩,⟨1914,293⟩,⟨1914,293⟩,⟨957,162⟩,206⟩,
  ⟨⟨3830,531⟩,⟨3924,544⟩,⟨1962,297⟩,⟨1962,297⟩,⟨981,165⟩,209⟩,
  ⟨⟨3925,544⟩,⟨4022,556⟩,⟨2011,305⟩,⟨2011,305⟩,⟨1005,168⟩,216⟩,
  ⟨⟨4023,556⟩,⟨4122,566⟩,⟨2061,310⟩,⟨2061,310⟩,⟨1030,172⟩,218⟩,
  ⟨⟨4123,566⟩,⟨4225,578⟩,⟨2112,318⟩,⟨2112,318⟩,⟨1056,177⟩,223⟩,
  ⟨⟨4226,578⟩,⟨4330,591⟩,⟨2165,326⟩,⟨2165,326⟩,⟨1082,180⟩,230⟩,
  ⟨⟨4331,591⟩,⟨4438,602⟩,⟨2219,330⟩,⟨2219,330⟩,⟨1109,186⟩,230⟩,
  ⟨⟨4439,602⟩,⟨4548,616⟩,⟨2274,338⟩,⟨2274,338⟩,⟨1137,189⟩,237⟩,
  ⟨⟨4549,617⟩,⟨4661,630⟩,⟨2330,344⟩,⟨2330,344⟩,⟨1165,192⟩,242⟩,
  ⟨⟨4662,630⟩,⟨4777,641⟩,⟨2388,354⟩,⟨2388,354⟩,⟨1194,196⟩,249⟩,
  ⟨⟨4778,641⟩,⟨4896,654⟩,⟨2448,363⟩,⟨2448,363⟩,⟨1224,200⟩,256⟩,
  ⟨⟨4897,654⟩,⟨5018,672⟩,⟨2509,368⟩,⟨2509,368⟩,⟨1254,204⟩,260⟩,
  ⟨⟨5019,672⟩,⟨5143,685⟩,⟨2571,375⟩,⟨2571,375⟩,⟨1285,208⟩,264⟩,
  ⟨⟨5144,685⟩,⟨5271,698⟩,⟨2635,382⟩,⟨2635,382⟩,⟨1317,214⟩,267⟩,
  ⟨⟨5272,698⟩,⟨5402,712⟩,⟨2701,393⟩,⟨2701,393⟩,⟨1350,217⟩,277⟩,
  ⟨⟨5403,712⟩,⟨5537,732⟩,⟨2768,403⟩,⟨2768,403⟩,⟨1384,221⟩,286⟩,
  ⟨⟨5538,732⟩,⟨5675,747⟩,⟨2837,412⟩,⟨2837,412⟩,⟨1418,223⟩,295⟩]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def intervals264 : List Span := [
  ⟨⟨5676,747⟩,⟨5816,763⟩,⟨2908,420⟩,⟨2908,420⟩,⟨1454,231⟩,298⟩,
  ⟨⟨5817,763⟩,⟨5961,781⟩,⟨2980,429⟩,⟨2980,429⟩,⟨1490,237⟩,303⟩,
  ⟨⟨5962,781⟩,⟨6110,796⟩,⟨3055,437⟩,⟨3055,437⟩,⟨1527,241⟩,309⟩,
  ⟨⟨6111,796⟩,⟨6262,813⟩,⟨3131,445⟩,⟨3131,445⟩,⟨1565,246⟩,315⟩,
  ⟨⟨6263,814⟩,⟨6418,834⟩,⟨3209,454⟩,⟨3209,454⟩,⟨1604,252⟩,321⟩,
  ⟨⟨6419,834⟩,⟨6578,851⟩,⟨3289,462⟩,⟨3289,462⟩,⟨1644,259⟩,324⟩,
  ⟨⟨6579,851⟩,⟨6742,869⟩,⟨3371,475⟩,⟨3371,475⟩,⟨1685,263⟩,336⟩,
  ⟨⟨6743,869⟩,⟨6910,888⟩,⟨3455,482⟩,⟨3455,482⟩,⟨1727,269⟩,339⟩,
  ⟨⟨6911,889⟩,⟨7082,909⟩,⟨3541,496⟩,⟨3541,496⟩,⟨1770,274⟩,351⟩,
  ⟨⟨7083,909⟩,⟨7259,928⟩,⟨3629,507⟩,⟨3629,507⟩,⟨1814,280⟩,359⟩,
  ⟨⟨7260,928⟩,⟨7440,942⟩,⟨3720,519⟩,⟨3720,519⟩,⟨1860,283⟩,370⟩,
  ⟨⟨7441,942⟩,⟨7626,968⟩,⟨3813,529⟩,⟨3813,529⟩,⟨1906,291⟩,376⟩,
  ⟨⟨7627,968⟩,⟨7816,987⟩,⟨3908,540⟩,⟨3908,540⟩,⟨1954,297⟩,384⟩,
  ⟨⟨7817,988⟩,⟨8011,1009⟩,⟨4005,552⟩,⟨4005,552⟩,⟨2002,303⟩,393⟩,
  ⟨⟨8012,1009⟩,⟨8211,1029⟩,⟨4105,565⟩,⟨4105,565⟩,⟨2052,309⟩,403⟩,
  ⟨⟨8212,1029⟩,⟨8416,1051⟩,⟨4208,575⟩,⟨4208,575⟩,⟨2104,317⟩,408⟩,
  ⟨⟨8417,1051⟩,⟨8626,1073⟩,⟨4313,590⟩,⟨4313,590⟩,⟨2156,325⟩,418⟩,
  ⟨⟨8627,1074⟩,⟨8841,1102⟩,⟨4420,600⟩,⟨4420,600⟩,⟨2210,329⟩,428⟩,
  ⟨⟨8842,1102⟩,⟨9062,1126⟩,⟨4531,615⟩,⟨4531,615⟩,⟨2265,335⟩,440⟩,
  ⟨⟨9063,1126⟩,⟨9288,1150⟩,⟨4644,627⟩,⟨4644,627⟩,⟨2322,344⟩,447⟩,
  ⟨⟨9289,1150⟩,⟨9520,1178⟩,⟨4760,641⟩,⟨4760,641⟩,⟨2380,352⟩,457⟩,
  ⟨⟨9521,1179⟩,⟨9758,1203⟩,⟨4879,653⟩,⟨4879,653⟩,⟨2439,361⟩,463⟩,
  ⟨⟨9759,1203⟩,⟨10001,1229⟩,⟨5000,669⟩,⟨5000,669⟩,⟨2500,367⟩,477⟩,
  ⟨⟨10002,1229⟩,⟨10251,1256⟩,⟨5125,685⟩,⟨5125,685⟩,⟨2562,375⟩,489⟩]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def intervals288 : List Span := [
  ⟨⟨10252,1256⟩,⟨10507,1285⟩,⟨5253,697⟩,⟨5253,697⟩,⟨2626,381⟩,499⟩,
  ⟨⟨10508,1285⟩,⟨10769,1311⟩,⟨5384,709⟩,⟨5384,709⟩,⟨2692,391⟩,505⟩,
  ⟨⟨10770,1311⟩,⟨11038,1337⟩,⟨5519,729⟩,⟨5519,729⟩,⟨2759,402⟩,518⟩,
  ⟨⟨11039,1337⟩,⟨11313,1367⟩,⟨5656,744⟩,⟨5656,744⟩,⟨2828,410⟩,529⟩,
  ⟨⟨11314,1367⟩,⟨11595,1395⟩,⟨5797,760⟩,⟨5797,760⟩,⟨2898,419⟩,540⟩,
  ⟨⟨11596,1395⟩,⟨11884,1423⟩,⟨5942,780⟩,⟨5942,780⟩,⟨2971,429⟩,554⟩,
  ⟨⟨11885,1423⟩,⟨12181,1457⟩,⟨6090,794⟩,⟨6090,794⟩,⟨3045,436⟩,566⟩,
  ⟨⟨12182,1457⟩,⟨12485,1489⟩,⟨6242,811⟩,⟨6242,811⟩,⟨3121,445⟩,578⟩,
  ⟨⟨12486,1489⟩,⟨12797,1525⟩,⟨6398,834⟩,⟨6398,834⟩,⟨3199,452⟩,599⟩,
  ⟨⟨12798,1525⟩,⟨13116,1560⟩,⟨6558,847⟩,⟨6558,847⟩,⟨3279,462⟩,607⟩,
  ⟨⟨13117,1560⟩,⟨13443,1593⟩,⟨6721,867⟩,⟨6721,867⟩,⟨3360,473⟩,621⟩,
  ⟨⟨13444,1593⟩,⟨13779,1629⟩,⟨6889,886⟩,⟨6889,886⟩,⟨3444,481⟩,637⟩,
  ⟨⟨13780,1629⟩,⟨14123,1663⟩,⟨7061,907⟩,⟨7061,907⟩,⟨3530,493⟩,651⟩,
  ⟨⟨14124,1663⟩,⟨14476,1696⟩,⟨7238,925⟩,⟨7238,925⟩,⟨3619,506⟩,661⟩,
  ⟨⟨14477,1696⟩,⟨14837,1738⟩,⟨7418,941⟩,⟨7418,941⟩,⟨3709,518⟩,671⟩,
  ⟨⟨14838,1738⟩,⟨15207,1775⟩,⟨7603,966⟩,⟨7603,966⟩,⟨3801,528⟩,691⟩,
  ⟨⟨15208,1775⟩,⟨15587,1818⟩,⟨7793,987⟩,⟨7793,987⟩,⟨3896,539⟩,707⟩,
  ⟨⟨15588,1818⟩,⟨15976,1861⟩,⟨7988,1006⟩,⟨7988,1006⟩,⟨3994,550⟩,721⟩,
  ⟨⟨15977,1861⟩,⟨16375,1899⟩,⟨8187,1027⟩,⟨8187,1027⟩,⟨4093,564⟩,734⟩,
  ⟨⟨16376,1899⟩,⟨16784,1938⟩,⟨8392,1051⟩,⟨8392,1051⟩,⟨4196,574⟩,753⟩,
  ⟨⟨16785,1938⟩,⟨17203,1981⟩,⟨8601,1071⟩,⟨8601,1071⟩,⟨4300,590⟩,764⟩,
  ⟨⟨17204,1981⟩,⟨17633,2027⟩,⟨8816,1097⟩,⟨8816,1097⟩,⟨4408,599⟩,787⟩,
  ⟨⟨17634,2027⟩,⟨18073,2071⟩,⟨9036,1122⟩,⟨9036,1122⟩,⟨4518,613⟩,804⟩,
  ⟨⟨18074,2071⟩,⟨18524,2122⟩,⟨9262,1147⟩,⟨9262,1147⟩,⟨4631,624⟩,826⟩]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def intervals312 : List Span := [
  ⟨⟨18525,2122⟩,⟨18987,2158⟩,⟨9493,1176⟩,⟨9493,1176⟩,⟨4746,639⟩,845⟩,
  ⟨⟨18988,2158⟩,⟨19461,2206⟩,⟨9730,1199⟩,⟨9730,1199⟩,⟨4865,651⟩,863⟩,
  ⟨⟨19462,2206⟩,⟨19947,2254⟩,⟨9973,1229⟩,⟨9973,1229⟩,⟨4986,666⟩,885⟩,
  ⟨⟨19948,2254⟩,⟨20445,2310⟩,⟨10222,1253⟩,⟨10222,1253⟩,⟨5111,683⟩,900⟩,
  ⟨⟨20446,2310⟩,⟨20956,2356⟩,⟨10478,1282⟩,⟨10478,1282⟩,⟨5239,697⟩,921⟩,
  ⟨⟨20957,2356⟩,⟨21479,2407⟩,⟨10739,1310⟩,⟨10739,1310⟩,⟨5369,708⟩,945⟩,
  ⟨⟨21480,2407⟩,⟨22016,2466⟩,⟨11008,1336⟩,⟨11008,1336⟩,⟨5504,727⟩,961⟩,
  ⟨⟨22017,2466⟩,⟨22566,2521⟩,⟨11283,1364⟩,⟨11283,1364⟩,⟨5641,741⟩,983⟩,
  ⟨⟨22567,2522⟩,⟨23130,2581⟩,⟨11565,1392⟩,⟨11565,1392⟩,⟨5782,758⟩,1002⟩,
  ⟨⟨23131,2582⟩,⟨23708,2637⟩,⟨11854,1421⟩,⟨11854,1421⟩,⟨5927,779⟩,1018⟩,
  ⟨⟨23709,2637⟩,⟨24300,2700⟩,⟨12150,1454⟩,⟨12150,1454⟩,⟨6075,792⟩,1047⟩,
  ⟨⟨24301,2700⟩,⟨24907,2752⟩,⟨12453,1486⟩,⟨12453,1486⟩,⟨6226,810⟩,1069⟩,
  ⟨⟨24908,2752⟩,⟨25529,2811⟩,⟨12764,1523⟩,⟨12764,1523⟩,⟨6382,832⟩,1092⟩,
  ⟨⟨25530,2811⟩,⟨26167,2875⟩,⟨13083,1556⟩,⟨13083,1556⟩,⟨6541,844⟩,1122⟩,
  ⟨⟨26168,2875⟩,⟨26821,2942⟩,⟨13410,1589⟩,⟨13410,1589⟩,⟨6705,865⟩,1144⟩,
  ⟨⟨26822,2942⟩,⟨27491,3004⟩,⟨13745,1625⟩,⟨13745,1625⟩,⟨6872,885⟩,1169⟩,
  ⟨⟨27492,3004⟩,⟨28178,3071⟩,⟨14089,1662⟩,⟨14089,1662⟩,⟨7044,906⟩,1194⟩,
  ⟨⟨28179,3071⟩,⟨28882,3145⟩,⟨14441,1693⟩,⟨14441,1693⟩,⟨7220,923⟩,1219⟩,
  ⟨⟨28883,3145⟩,⟨29604,3213⟩,⟨14802,1734⟩,⟨14802,1734⟩,⟨7401,939⟩,1254⟩,
  ⟨⟨29605,3213⟩,⟨30344,3280⟩,⟨15172,1771⟩,⟨15172,1771⟩,⟨7586,963⟩,1276⟩,
  ⟨⟨30345,3280⟩,⟨31102,3350⟩,⟨15551,1814⟩,⟨15551,1814⟩,⟨7775,985⟩,1307⟩,
  ⟨⟨31103,3350⟩,⟨31879,3424⟩,⟨15939,1858⟩,⟨15939,1858⟩,⟨7969,1006⟩,1341⟩,
  ⟨⟨31880,3424⟩,⟨32676,3505⟩,⟨16338,1894⟩,⟨16338,1894⟩,⟨8169,1025⟩,1369⟩,
  ⟨⟨32677,3505⟩,⟨33492,3585⟩,⟨16746,1935⟩,⟨16746,1935⟩,⟨8373,1048⟩,1399⟩]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def intervals336 : List Span := [
  ⟨⟨33493,3586⟩,⟨34329,3669⟩,⟨17164,1976⟩,⟨17164,1976⟩,⟨8582,1069⟩,1431⟩,
  ⟨⟨34330,3669⟩,⟨35187,3751⟩,⟨17593,2022⟩,⟨17593,2022⟩,⟨8796,1095⟩,1462⟩,
  ⟨⟨35188,3751⟩,⟨36066,3830⟩,⟨18033,2065⟩,⟨18033,2065⟩,⟨9016,1121⟩,1491⟩,
  ⟨⟨36067,3831⟩,⟨36967,3920⟩,⟨18483,2117⟩,⟨18483,2117⟩,⟨9241,1146⟩,1531⟩,
  ⟨⟨36968,3920⟩,⟨37891,4007⟩,⟨18945,2154⟩,⟨18945,2154⟩,⟨9472,1173⟩,1553⟩,
  ⟨⟨37892,4007⟩,⟨38838,4091⟩,⟨19419,2198⟩,⟨19419,2198⟩,⟨9709,1197⟩,1585⟩,
  ⟨⟨38839,4092⟩,⟨39808,4183⟩,⟨19904,2250⟩,⟨19904,2250⟩,⟨9952,1227⟩,1620⟩,
  ⟨⟨39809,4183⟩,⟨40803,4271⟩,⟨20401,2305⟩,⟨20401,2305⟩,⟨10200,1252⟩,1663⟩,
  ⟨⟨40804,4271⟩,⟨41823,4372⟩,⟨20911,2352⟩,⟨20911,2352⟩,⟨10455,1278⟩,1698⟩,
  ⟨⟨41824,4372⟩,⟨42868,4483⟩,⟨21434,2406⟩,⟨21434,2406⟩,⟨10717,1306⟩,1740⟩,
  ⟨⟨42869,4483⟩,⟨43939,4570⟩,⟨21969,2461⟩,⟨21969,2461⟩,⟨10984,1333⟩,1780⟩,
  ⟨⟨43940,4570⟩,⟨45037,4677⟩,⟨22518,2517⟩,⟨22518,2517⟩,⟨11259,1361⟩,1824⟩,
  ⟨⟨45038,4677⟩,⟨46162,4775⟩,⟨23081,2578⟩,⟨23081,2578⟩,⟨11540,1390⟩,1870⟩,
  ⟨⟨46163,4775⟩,⟨47316,4879⟩,⟨23658,2631⟩,⟨23658,2631⟩,⟨11829,1418⟩,1910⟩,
  ⟨⟨47317,4880⟩,⟨48498,4990⟩,⟨24249,2698⟩,⟨24249,2698⟩,⟨12124,1452⟩,1958⟩,
  ⟨⟨48499,4990⟩,⟨49710,5104⟩,⟨24855,2748⟩,⟨24855,2748⟩,⟨12427,1483⟩,1994⟩,
  ⟨⟨49711,5105⟩,⟨50952,5217⟩,⟨25476,2810⟩,⟨25476,2810⟩,⟨12738,1519⟩,2036⟩,
  ⟨⟨50953,5217⟩,⟨52225,5339⟩,⟨26112,2870⟩,⟨26112,2870⟩,⟨13056,1555⟩,2077⟩,
  ⟨⟨52226,5339⟩,⟨53530,5455⟩,⟨26765,2937⟩,⟨26765,2937⟩,⟨13382,1587⟩,2129⟩,
  ⟨⟨53531,5455⟩,⟨54868,5578⟩,⟨27434,2998⟩,⟨27434,2998⟩,⟨13717,1622⟩,2172⟩,
  ⟨⟨54869,5579⟩,⟨56239,5705⟩,⟨28119,3068⟩,⟨28119,3068⟩,⟨14059,1658⟩,2225⟩,
  ⟨⟨56240,5705⟩,⟨57645,5838⟩,⟨28822,3139⟩,⟨28822,3139⟩,⟨14411,1689⟩,2284⟩,
  ⟨⟨57646,5838⟩,⟨59086,5974⟩,⟨29543,3207⟩,⟨29543,3207⟩,⟨14771,1731⟩,2329⟩,
  ⟨⟨59087,5974⟩,⟨60563,6104⟩,⟨30281,3274⟩,⟨30281,3274⟩,⟨15140,1769⟩,2377⟩]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def intervals360 : List Span := [
  ⟨⟨60564,6104⟩,⟨62077,6240⟩,⟨31038,3343⟩,⟨31038,3343⟩,⟨15519,1811⟩,2423⟩,
  ⟨⟨62078,6240⟩,⟨63628,6378⟩,⟨31814,3419⟩,⟨31814,3419⟩,⟨15907,1854⟩,2476⟩,
  ⟨⟨63629,6379⟩,⟨65218,6517⟩,⟨32609,3500⟩,⟨32609,3500⟩,⟨16304,1892⟩,2539⟩,
  ⟨⟨65219,6517⟩,⟨66848,6660⟩,⟨33424,3579⟩,⟨33424,3579⟩,⟨16712,1933⟩,2597⟩,
  ⟨⟨66849,6660⟩,⟨68519,6813⟩,⟨34259,3659⟩,⟨34259,3659⟩,⟨17129,1974⟩,2658⟩,
  ⟨⟨68520,6813⟩,⟨70232,6961⟩,⟨35116,3744⟩,⟨35116,3744⟩,⟨17558,2018⟩,2720⟩,
  ⟨⟨70233,6961⟩,⟨71987,7126⟩,⟨35993,3823⟩,⟨35993,3823⟩,⟨17996,2064⟩,2777⟩,
  ⟨⟨71988,7126⟩,⟨73786,7285⟩,⟨36893,3911⟩,⟨36893,3911⟩,⟨18446,2113⟩,2838⟩,
  ⟨⟨73787,7285⟩,⟨75630,7451⟩,⟨37815,4000⟩,⟨37815,4000⟩,⟨18907,2150⟩,2914⟩,
  ⟨⟨75631,7451⟩,⟨77520,7615⟩,⟨38760,4085⟩,⟨38760,4085⟩,⟨19380,2193⟩,2979⟩,
  ⟨⟨77521,7616⟩,⟨79458,7787⟩,⟨39729,4176⟩,⟨39729,4176⟩,⟨19864,2247⟩,3041⟩,
  ⟨⟨79459,7787⟩,⟨81444,7968⟩,⟨40722,4264⟩,⟨40722,4264⟩,⟨20361,2301⟩,3101⟩,
  ⟨⟨81445,7968⟩,⟨83480,8151⟩,⟨41740,4365⟩,⟨41740,4365⟩,⟨20870,2346⟩,3183⟩,
  ⟨⟨83481,8151⟩,⟨85567,8326⟩,⟨42783,4473⟩,⟨42783,4473⟩,⟨21391,2401⟩,3261⟩,
  ⟨⟨85568,8326⟩,⟨87706,8518⟩,⟨43853,4565⟩,⟨43853,4565⟩,⟨21926,2457⟩,3324⟩,
  ⟨⟨87707,8518⟩,⟨89898,8703⟩,⟨44949,4669⟩,⟨44949,4669⟩,⟨22474,2513⟩,3399⟩,
  ⟨⟨89899,8704⟩,⟨92145,8898⟩,⟨46072,4766⟩,⟨46072,4766⟩,⟨23036,2570⟩,3467⟩,
  ⟨⟨92146,8898⟩,⟨94448,9110⟩,⟨47224,4870⟩,⟨47224,4870⟩,⟨23612,2627⟩,3544⟩,
  ⟨⟨94449,9110⟩,⟨96809,9320⟩,⟨48404,4978⟩,⟨48404,4978⟩,⟨24202,2693⟩,3616⟩,
  ⟨⟨96810,9320⟩,⟨99229,9525⟩,⟨49614,5096⟩,⟨49614,5096⟩,⟨24807,2743⟩,3713⟩,
  ⟨⟨99230,9525⟩,⟨101709,9739⟩,⟨50854,5208⟩,⟨50854,5208⟩,⟨25427,2803⟩,3796⟩,
  ⟨⟨101710,9739⟩,⟨104251,9957⟩,⟨52125,5329⟩,⟨52125,5329⟩,⟨26062,2866⟩,3885⟩,
  ⟨⟨104252,9957⟩,⟨106857,10183⟩,⟨53428,5448⟩,⟨53428,5448⟩,⟨26714,2931⟩,3971⟩,
  ⟨⟨106858,10183⟩,⟨109528,10412⟩,⟨54764,5570⟩,⟨54764,5570⟩,⟨27382,2993⟩,4064⟩]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def intervals384 : List Span := [
  ⟨⟨109529,10412⟩,⟨112266,10645⟩,⟨56133,5696⟩,⟨56133,5696⟩,⟨28066,3061⟩,4155⟩,
  ⟨⟨112267,10645⟩,⟨115072,10878⟩,⟨57536,5830⟩,⟨57536,5830⟩,⟨28768,3133⟩,4251⟩,
  ⟨⟨115073,10878⟩,⟨117948,11129⟩,⟨58974,5960⟩,⟨58974,5960⟩,⟨29487,3203⟩,4346⟩,
  ⟨⟨117949,11129⟩,⟨120896,11378⟩,⟨60448,6096⟩,⟨60448,6096⟩,⟨30224,3269⟩,4452⟩,
  ⟨⟨120897,11378⟩,⟨123918,11642⟩,⟨61959,6226⟩,⟨61959,6226⟩,⟨30979,3339⟩,4550⟩,
  ⟨⟨123919,11642⟩,⟨127015,11901⟩,⟨63507,6365⟩,⟨63507,6365⟩,⟨31753,3415⟩,4650⟩,
  ⟨⟨127016,11901⟩,⟨130190,12175⟩,⟨65095,6502⟩,⟨65095,6502⟩,⟨32547,3492⟩,4749⟩,
  ⟨⟨130191,12175⟩,⟨133444,12453⟩,⟨66722,6650⟩,⟨66722,6650⟩,⟨33361,3574⟩,4855⟩,
  ⟨⟨133445,12453⟩,⟨136780,12741⟩,⟨68390,6801⟩,⟨68390,6801⟩,⟨34195,3653⟩,4968⟩,
  ⟨⟨136781,12741⟩,⟨140199,13024⟩,⟨70099,6945⟩,⟨70099,6945⟩,⟨35049,3734⟩,5071⟩,
  ⟨⟨140200,13024⟩,⟨143704,13320⟩,⟨71852,7111⟩,⟨71852,7111⟩,⟨35926,3816⟩,5197⟩,
  ⟨⟨143705,13320⟩,⟨147296,13616⟩,⟨73648,7272⟩,⟨73648,7272⟩,⟨36824,3905⟩,5312⟩,
  ⟨⟨147297,13616⟩,⟨150978,13930⟩,⟨75489,7435⟩,⟨75489,7435⟩,⟨37744,3994⟩,5431⟩,
  ⟨⟨150979,13931⟩,⟨154752,14252⟩,⟨77376,7602⟩,⟨77376,7602⟩,⟨38688,4075⟩,5563⟩,
  ⟨⟨154753,14253⟩,⟨158620,14571⟩,⟨79310,7772⟩,⟨79310,7772⟩,⟨39655,4168⟩,5685⟩,
  ⟨⟨158621,14572⟩,⟨162585,14893⟩,⟨81292,7954⟩,⟨81292,7954⟩,⟨40646,4260⟩,5821⟩,
  ⟨⟨162586,14893⟩,⟨166649,15224⟩,⟨83324,8134⟩,⟨83324,8134⟩,⟨41662,4359⟩,5949⟩,
  ⟨⟨166650,15224⟩,⟨170815,15570⟩,⟨85407,8312⟩,⟨85407,8312⟩,⟨42703,4465⟩,6071⟩,
  ⟨⟨170816,15570⟩,⟨175085,15924⟩,⟨87542,8498⟩,⟨87542,8498⟩,⟨43771,4557⟩,6215⟩,
  ⟨⟨175086,15924⟩,⟨179462,16289⟩,⟨89731,8688⟩,⟨89731,8688⟩,⟨44865,4661⟩,6354⟩,
  ⟨⟨179463,16289⟩,⟨183948,16657⟩,⟨91974,8886⟩,⟨91974,8886⟩,⟨45987,4760⟩,6505⟩,
  ⟨⟨183949,16658⟩,⟨188546,17043⟩,⟨94273,9092⟩,⟨94273,9092⟩,⟨47136,4862⟩,6664⟩,
  ⟨⟨188547,17043⟩,⟨193259,17435⟩,⟨96629,9303⟩,⟨96629,9303⟩,⟨48314,4972⟩,6821⟩,
  ⟨⟨193260,17435⟩,⟨198090,17828⟩,⟨99045,9509⟩,⟨99045,9509⟩,⟨49522,5086⟩,6969⟩]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def intervals408 : List Span := [
  ⟨⟨198091,17829⟩,⟨203042,18230⟩,⟨101521,9722⟩,⟨101521,9722⟩,⟨50760,5200⟩,7126⟩,
  ⟨⟨203043,18230⟩,⟨208118,18644⟩,⟨104059,9940⟩,⟨104059,9940⟩,⟨52029,5322⟩,7281⟩,
  ⟨⟨208119,18644⟩,⟨213320,19075⟩,⟨106660,10163⟩,⟨106660,10163⟩,⟨53330,5440⟩,7448⟩,
  ⟨⟨213321,19075⟩,⟨218653,19497⟩,⟨109326,10393⟩,⟨109326,10393⟩,⟨54663,5562⟩,7616⟩,
  ⟨⟨218654,19497⟩,⟨224119,19947⟩,⟨112059,10622⟩,⟨112059,10622⟩,⟨56029,5685⟩,7786⟩,
  ⟨⟨224120,19947⟩,⟨229722,20411⟩,⟨114861,10863⟩,⟨114861,10863⟩,⟨57430,5823⟩,7955⟩,
  ⟨⟨229723,20411⟩,⟨235465,20865⟩,⟨117732,11108⟩,⟨117732,11108⟩,⟨58866,5949⟩,8139⟩,
  ⟨⟨235466,20865⟩,⟨241351,21332⟩,⟨120675,11355⟩,⟨120675,11355⟩,⟨60337,6088⟩,8314⟩,
  ⟨⟨241352,21332⟩,⟨247384,21823⟩,⟨123692,11623⟩,⟨123692,11623⟩,⟨61846,6219⟩,8521⟩,
  ⟨⟨247385,21823⟩,⟨253568,22321⟩,⟨126784,11888⟩,⟨126784,11888⟩,⟨63392,6353⟩,8723⟩,
  ⟨⟨253569,22321⟩,⟨259907,22830⟩,⟨129953,12156⟩,⟨129953,12156⟩,⟨64976,6492⟩,8925⟩,
  ⟨⟨259908,22830⟩,⟨266404,23345⟩,⟨133202,12432⟩,⟨133202,12432⟩,⟨66601,6641⟩,9126⟩,
  ⟨⟨266405,23345⟩,⟨273064,23893⟩,⟨136532,12718⟩,⟨136532,12718⟩,⟨68266,6794⟩,9337⟩,
  ⟨⟨273065,23893⟩,⟨279890,24425⟩,⟨139945,13004⟩,⟨139945,13004⟩,⟨69972,6933⟩,9560⟩,
  ⟨⟨279891,24425⟩,⟨286887,24986⟩,⟨143443,13294⟩,⟨143443,13294⟩,⟨71721,7101⟩,9762⟩,
  ⟨⟨286888,24986⟩,⟨294059,25538⟩,⟨147029,13593⟩,⟨147029,13593⟩,⟨73514,7257⟩,9984⟩,
  ⟨⟨294060,25538⟩,⟨301410,26114⟩,⟨150705,13907⟩,⟨150705,13907⟩,⟨75352,7424⟩,10213⟩,
  ⟨⟨301411,26114⟩,⟨308945,26717⟩,⟨154472,14229⟩,⟨154472,14229⟩,⟨77236,7585⟩,10460⟩,
  ⟨⟨308946,26717⟩,⟨316668,27328⟩,⟨158334,14545⟩,⟨158334,14545⟩,⟨79167,7759⟩,10690⟩,
  ⟨⟨316669,27328⟩,⟨324584,27967⟩,⟨162292,14872⟩,⟨162292,14872⟩,⟨81146,7942⟩,10925⟩,
  ⟨⟨324585,27967⟩,⟨332698,28616⟩,⟨166349,15199⟩,⟨166349,15199⟩,⟨83174,8119⟩,11168⟩,
  ⟨⟨332699,28617⟩,⟨341015,29266⟩,⟨170507,15543⟩,⟨170507,15543⟩,⟨85253,8302⟩,11421⟩,
  ⟨⟨341016,29266⟩,⟨349540,29940⟩,⟨174770,15899⟩,⟨174770,15899⟩,⟨87385,8483⟩,11693⟩,
  ⟨⟨349541,29940⟩,⟨358278,30622⟩,⟨179139,16260⟩,⟨179139,16260⟩,⟨89569,8674⟩,11960⟩]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def intervals432 : List Span := [
  ⟨⟨358279,30623⟩,⟨367234,31324⟩,⟨183617,16636⟩,⟨183617,16636⟩,⟨91808,8870⟩,12240⟩,
  ⟨⟨367235,31324⟩,⟨376414,32017⟩,⟨188207,17015⟩,⟨188207,17015⟩,⟨94103,9078⟩,12510⟩,
  ⟨⟨376415,32017⟩,⟨385824,32747⟩,⟨192912,17406⟩,⟨192912,17406⟩,⟨96456,9288⟩,12796⟩,
  ⟨⟨385825,32747⟩,⟨395469,33514⟩,⟨197734,17798⟩,⟨197734,17798⟩,⟨98867,9488⟩,13097⟩,
  ⟨⟨395470,33514⟩,⟨405355,34251⟩,⟨202677,18198⟩,⟨202677,18198⟩,⟨101338,9704⟩,13387⟩,
  ⟨⟨405356,34251⟩,⟨415488,35035⟩,⟨207744,18615⟩,⟨207744,18615⟩,⟨103872,9920⟩,13700⟩,
  ⟨⟨415489,35036⟩,⟨425875,35844⟩,⟨212937,19042⟩,⟨212937,19042⟩,⟨106468,10150⟩,14012⟩,
  ⟨⟨425876,35844⟩,⟨436521,36684⟩,⟨218260,19464⟩,⟨218260,19464⟩,⟨109130,10375⟩,14329⟩,
  ⟨⟨436522,36684⟩,⟨447434,37514⟩,⟨223717,19918⟩,⟨223717,19918⟩,⟨111858,10608⟩,14669⟩,
  ⟨⟨447435,37514⟩,⟨458619,38357⟩,⟨229309,20375⟩,⟨229309,20375⟩,⟨114654,10842⟩,15012⟩,
  ⟨⟨458620,38357⟩,⟨470084,39229⟩,⟨235042,20837⟩,⟨235042,20837⟩,⟨117521,11089⟩,15352⟩,
  ⟨⟨470085,39229⟩,⟨481836,40148⟩,⟨240918,21296⟩,⟨240918,21296⟩,⟨120459,11338⟩,15693⟩,
  ⟨⟨481837,40149⟩,⟨493881,41060⟩,⟨246940,21793⟩,⟨246940,21793⟩,⟨123470,11602⟩,16056⟩,
  ⟨⟨493882,41060⟩,⟨506228,42006⟩,⟨253114,22288⟩,⟨253114,22288⟩,⟨126557,11869⟩,16419⟩,
  ⟨⟨506229,42006⟩,⟨518883,42976⟩,⟨259441,22792⟩,⟨259441,22792⟩,⟨129720,12139⟩,16792⟩,
  ⟨⟨518884,42976⟩,⟨531855,43962⟩,⟨265927,23305⟩,⟨265927,23305⟩,⟨132963,12411⟩,17174⟩,
  ⟨⟨531856,43962⟩,⟨545151,44961⟩,⟨272575,23856⟩,⟨272575,23856⟩,⟨136287,12689⟩,17590⟩,
  ⟨⟨545152,44961⟩,⟨558779,45978⟩,⟨279389,24384⟩,⟨279389,24384⟩,⟨139694,12981⟩,17971⟩,
  ⟨⟨558780,45978⟩,⟨572748,47039⟩,⟨286374,24940⟩,⟨286374,24940⟩,⟨143187,13276⟩,18383⟩,
  ⟨⟨572749,47040⟩,⟨587066,48130⟩,⟨293533,25500⟩,⟨293533,25500⟩,⟨146766,13570⟩,18805⟩,
  ⟨⟨587067,48130⟩,⟨601742,49225⟩,⟨300871,26071⟩,⟨300871,26071⟩,⟨150435,13888⟩,19215⟩,
  ⟨⟨601743,49225⟩,⟨616785,50372⟩,⟨308392,26674⟩,⟨308392,26674⟩,⟨154196,14206⟩,19664⟩,
  ⟨⟨616786,50372⟩,⟨632204,51503⟩,⟨316102,27282⟩,⟨316102,27282⟩,⟨158051,14526⟩,20113⟩,
  ⟨⟨632205,51503⟩,⟨648009,52675⟩,⟨324004,27919⟩,⟨324004,27919⟩,⟨162002,14852⟩,20592⟩]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def intervals456 : List Span := [
  ⟨⟨648010,52675⟩,⟨664209,53885⟩,⟨332104,28573⟩,⟨332104,28573⟩,⟨166052,15178⟩,21092⟩,
  ⟨⟨664210,53885⟩,⟨680814,55125⟩,⟨340407,29215⟩,⟨340407,29215⟩,⟨170203,15513⟩,21577⟩,
  ⟨⟨680815,55125⟩,⟨697834,56397⟩,⟨348917,29889⟩,⟨348917,29889⟩,⟨174458,15872⟩,22073⟩,
  ⟨⟨697835,56397⟩,⟨715279,57693⟩,⟨357639,30571⟩,⟨357639,30571⟩,⟨178819,16231⟩,22581⟩,
  ⟨⟨715280,57693⟩,⟨733161,59017⟩,⟨366580,31269⟩,⟨366580,31269⟩,⟨183290,16601⟩,23099⟩,
  ⟨⟨733162,59017⟩,⟨751490,60350⟩,⟨375745,31971⟩,⟨375745,31971⟩,⟨187872,16990⟩,23602⟩,
  ⟨⟨751491,60350⟩,⟨770277,61756⟩,⟨385138,32693⟩,⟨385138,32693⟩,⟨192569,17374⟩,24141⟩,
  ⟨⟨770278,61756⟩,⟨789533,63174⟩,⟨394766,33457⟩,⟨394766,33457⟩,⟨197383,17772⟩,24709⟩,
  ⟨⟨789534,63174⟩,⟨809271,64626⟩,⟨404635,34202⟩,⟨404635,34202⟩,⟨202317,18171⟩,25263⟩,
  ⟨⟨809272,64626⟩,⟨829502,66124⟩,⟨414751,34979⟩,⟨414751,34979⟩,⟨207375,18579⟩,25846⟩,
  ⟨⟨829503,66124⟩,⟨850239,67637⟩,⟨425119,35788⟩,⟨425119,35788⟩,⟨212559,19013⟩,26437⟩,
  ⟨⟨850240,67637⟩,⟨871495,69199⟩,⟨435747,36628⟩,⟨435747,36628⟩,⟨217873,19435⟩,27078⟩,
  ⟨⟨871496,69199⟩,⟨893282,70797⟩,⟨446641,37460⟩,⟨446641,37460⟩,⟨223320,19888⟩,27685⟩,
  ⟨⟨893283,70797⟩,⟨915614,72411⟩,⟨457807,38303⟩,⟨457807,38303⟩,⟨228903,20340⟩,28307⟩,
  ⟨⟨915615,72411⟩,⟨938504,74086⟩,⟨469252,39167⟩,⟨469252,39167⟩,⟨234626,20799⟩,28951⟩,
  ⟨⟨938505,74086⟩,⟨961966,75770⟩,⟨480983,40081⟩,⟨480983,40081⟩,⟨240491,21261⟩,29644⟩,
  ⟨⟨961967,75770⟩,⟨986015,77495⟩,⟨493007,40988⟩,⟨493007,40988⟩,⟨246503,21750⟩,30308⟩,
  ⟨⟨986016,77495⟩,⟨1010665,79289⟩,⟨505332,41941⟩,⟨505332,41941⟩,⟨252666,22253⟩,31015⟩,
  ⟨⟨1010666,79289⟩,⟨1035931,81121⟩,⟨517965,42903⟩,⟨517965,42903⟩,⟨258982,22759⟩,31732⟩,
  ⟨⟨1035932,81121⟩,⟨1061829,82961⟩,⟨530914,43900⟩,⟨530914,43900⟩,⟨265457,23266⟩,32485⟩,
  ⟨⟨1061830,82961⟩,⟨1088374,84868⟩,⟨544187,44897⟩,⟨544187,44897⟩,⟨272093,23812⟩,33209⟩,
  ⟨⟨1088375,84868⟩,⟨1115583,86867⟩,⟨557791,45909⟩,⟨557791,45909⟩,⟨278895,24353⟩,33965⟩,
  ⟨⟨1115584,86867⟩,⟨1143472,88845⟩,⟨571736,46954⟩,⟨571736,46954⟩,⟨285868,24912⟩,34734⟩,
  ⟨⟨1143473,88846⟩,⟨1172058,90916⟩,⟨586029,48045⟩,⟨586029,48045⟩,⟨293014,25463⟩,35570⟩]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def intervals480 : List Span := [
  ⟨⟨1172059,90916⟩,⟨1201359,93032⟩,⟨600679,49149⟩,⟨600679,49149⟩,⟨300339,26024⟩,36415⟩,
  ⟨⟨1201360,93032⟩,⟨1231393,95153⟩,⟨615696,50281⟩,⟨615696,50281⟩,⟨307848,26636⟩,37238⟩,
  ⟨⟨1231394,95153⟩,⟨1262177,97333⟩,⟨631088,51412⟩,⟨631088,51412⟩,⟨315544,27237⟩,38079⟩,
  ⟨⟨1262178,97333⟩,⟨1293731,99582⟩,⟨646865,52581⟩,⟨646865,52581⟩,⟨323432,27879⟩,38928⟩,
  ⟨⟨1293732,99582⟩,⟨1326074,101874⟩,⟨663037,53795⟩,⟨663037,53795⟩,⟨331518,28524⟩,39824⟩,
  ⟨⟨1326075,101874⟩,⟨1359225,104204⟩,⟨679612,55027⟩,⟨679612,55027⟩,⟨339806,29170⟩,40743⟩,
  ⟨⟨1359226,104204⟩,⟨1393205,106605⟩,⟨696602,56298⟩,⟨696602,56298⟩,⟨348301,29841⟩,41686⟩,
  ⟨⟨1393206,106605⟩,⟨1428035,109067⟩,⟨714017,57605⟩,⟨714017,57605⟩,⟨357008,30523⟩,42663⟩,
  ⟨⟨1428036,109067⟩,⟨1463735,111607⟩,⟨731867,58923⟩,⟨731867,58923⟩,⟨365933,31215⟩,43651⟩,
  ⟨⟨1463736,111607⟩,⟨1500328,114178⟩,⟨750164,60253⟩,⟨750164,60253⟩,⟨375082,31910⟩,44654⟩,
  ⟨⟨1500329,114178⟩,⟨1537836,116812⟩,⟨768918,61653⟩,⟨768918,61653⟩,⟨384459,32640⟩,45700⟩,
  ⟨⟨1537837,116812⟩,⟨1576281,119503⟩,⟨788140,63070⟩,⟨788140,63070⟩,⟨394070,33405⟩,46736⟩,
  ⟨⟨1576282,119503⟩,⟨1615688,122237⟩,⟨807844,64525⟩,⟨807844,64525⟩,⟨403922,34145⟩,47842⟩,
  ⟨⟨1615689,122237⟩,⟨1656080,125073⟩,⟨828040,66028⟩,⟨828040,66028⟩,⟨414020,34914⟩,48981⟩,
  ⟨⟨1656081,125073⟩,⟨1697482,127955⟩,⟨848741,67525⟩,⟨848741,67525⟩,⟨424370,35731⟩,50073⟩,
  ⟨⟨1697483,127955⟩,⟨1739919,130897⟩,⟨869959,69093⟩,⟨869959,69093⟩,⟨434979,36564⟩,51228⟩,
  ⟨⟨1739920,130897⟩,⟨1783417,133915⟩,⟨891708,70679⟩,⟨891708,70679⟩,⟨445854,37406⟩,52403⟩,
  ⟨⟨1783418,133915⟩,⟨1828002,137024⟩,⟨914001,72294⟩,⟨914001,72294⟩,⟨457000,38238⟩,53630⟩,
  ⟨⟨1828003,137025⟩,⟨1873702,140211⟩,⟨936851,73966⟩,⟨936851,73966⟩,⟨468425,39100⟩,54896⟩,
  ⟨⟨1873703,140211⟩,⟨1920544,143452⟩,⟨960272,75638⟩,⟨960272,75638⟩,⟨480136,40020⟩,56111⟩,
  ⟨⟨1920545,143452⟩,⟨1968557,146768⟩,⟨984278,77365⟩,⟨984278,77365⟩,⟨492139,40933⟩,57398⟩,
  ⟨⟨1968558,146768⟩,⟨2017770,150177⟩,⟨1008885,79166⟩,⟨1008885,79166⟩,⟨504442,41867⟩,58752⟩,
  ⟨⟨2017771,150177⟩,⟨2068214,153640⟩,⟨1034107,80989⟩,⟨1034107,80989⟩,⟨517053,42826⟩,60111⟩,
  ⟨⟨2068215,153640⟩,⟨2119919,157182⟩,⟨1059959,82832⟩,⟨1059959,82832⟩,⟨529979,43822⟩,61464⟩]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def intervals504 : List Span := [
  ⟨⟨2119920,157182⟩,⟨2172917,160839⟩,⟨1086458,84738⟩,⟨1086458,84738⟩,⟨543229,44818⟩,62897⟩,
  ⟨⟨2172918,160839⟩,⟨2227239,164518⟩,⟨1113619,86723⟩,⟨1113619,86723⟩,⟨556809,45834⟩,64391⟩,
  ⟨⟨2227240,164518⟩,⟨2282920,168351⟩,⟨1141460,88710⟩,⟨1141460,88710⟩,⟨570730,46883⟩,65877⟩,
  ⟨⟨2282921,168351⟩,⟨2339993,172206⟩,⟨1169996,90764⟩,⟨1169996,90764⟩,⟨584998,47962⟩,67402⟩,
  ⟨⟨2339994,172206⟩,⟨2398492,176198⟩,⟨1199246,92878⟩,⟨1199246,92878⟩,⟨599623,49070⟩,68979⟩,
  ⟨⟨2398493,176199⟩,⟨2458454,180259⟩,⟨1229227,94997⟩,⟨1229227,94997⟩,⟨614613,50199⟩,70549⟩,
  ⟨⟨2458455,180259⟩,⟨2519915,184415⟩,⟨1259957,97180⟩,⟨1259957,97180⟩,⟨629978,51339⟩,72186⟩,
  ⟨⟨2519916,184415⟩,⟨2582912,188720⟩,⟨1291456,99431⟩,⟨1291456,99431⟩,⟨645728,52502⟩,73889⟩,
  ⟨⟨2582913,188720⟩,⟨2647484,193085⟩,⟨1323742,101718⟩,⟨1323742,101718⟩,⟨661871,53703⟩,75598⟩,
  ⟨⟨2647485,193085⟩,⟨2713671,197573⟩,⟨1356835,104045⟩,⟨1356835,104045⟩,⟨678417,54929⟩,77340⟩,
  ⟨⟨2713672,197573⟩,⟨2781512,202119⟩,⟨1390756,106439⟩,⟨1390756,106439⟩,⟨695378,56212⟩,79101⟩,
  ⟨⟨2781513,202119⟩,⟨2851049,206858⟩,⟨1425524,108880⟩,⟨1425524,108880⟩,⟨712762,57513⟩,80918⟩,
  ⟨⟨2851050,206858⟩,⟨2922325,211611⟩,⟨1461162,111414⟩,⟨1461162,111414⟩,⟨730581,58823⟩,82821⟩,
  ⟨⟨2922326,211611⟩,⟨2995383,216494⟩,⟨1497691,114009⟩,⟨1497691,114009⟩,⟨748845,60154⟩,84782⟩,
  ⟨⟨2995384,216494⟩,⟨3070267,221476⟩,⟨1535133,116617⟩,⟨1535133,116617⟩,⟨767566,61553⟩,86703⟩,
  ⟨⟨3070268,221476⟩,⟨3147023,226633⟩,⟨1573511,119308⟩,⟨1573511,119308⟩,⟨786755,62967⟩,88717⟩,
  ⟨⟨3147024,226633⟩,⟨3225698,231952⟩,⟨1612849,122046⟩,⟨1612849,122046⟩,⟨806424,64432⟩,90750⟩,
  ⟨⟨3225699,231952⟩,⟨3306340,237316⟩,⟨1653170,124859⟩,⟨1653170,124859⟩,⟨826585,65920⟩,92841⟩,
  ⟨⟨3306341,237317⟩,⟨3388998,242812⟩,⟨1694499,127747⟩,⟨1694499,127747⟩,⟨847249,67420⟩,95014⟩,
  ⟨⟨3388999,242813⟩,⟨3473722,248451⟩,⟨1736861,130677⟩,⟨1736861,130677⟩,⟨868430,68976⟩,97194⟩,
  ⟨⟨3473723,248451⟩,⟨3560565,254118⟩,⟨1780282,133694⟩,⟨1780282,133694⟩,⟨890141,70566⟩,99430⟩,
  ⟨⟨3560566,254118⟩,⟨3649579,260041⟩,⟨1824789,136794⟩,⟨1824789,136794⟩,⟨912394,72194⟩,101748⟩,
  ⟨⟨3649580,260041⟩,⟨3740818,266114⟩,⟨1870409,139983⟩,⟨1870409,139983⟩,⟨935204,73853⟩,104146⟩,
  ⟨⟨3740819,266114⟩,⟨3834338,272275⟩,⟨1917169,143226⟩,⟨1917169,143226⟩,⟨958584,75519⟩,106603⟩]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def intervals528 : List Span := [
  ⟨⟨3834339,272275⟩,⟨3930196,278601⟩,⟨1965098,146535⟩,⟨1965098,146535⟩,⟨982549,77244⟩,109091⟩,
  ⟨⟨3930197,278602⟩,⟨4028450,285031⟩,⟨2014225,149930⟩,⟨2014225,149930⟩,⟨1007112,79028⟩,111620⟩,
  ⟨⟨4028451,285031⟩,⟨4129161,291666⟩,⟨2064580,153399⟩,⟨2064580,153399⟩,⟨1032290,80850⟩,114215⟩,
  ⟨⟨4129162,291666⟩,⟨4194303,295947⟩,⟨2097151,155611⟩,⟨2097151,155611⟩,⟨1048575,82025⟩,115864⟩]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def spans : List Span := ((((intervals0 ++ intervals24) ++ (intervals48 ++ (intervals72 ++ intervals96))) ++ ((intervals120 ++ (intervals144 ++ intervals168)) ++ (intervals192 ++ (intervals216 ++ intervals240)))) ++ (((intervals264 ++ (intervals288 ++ intervals312)) ++ (intervals336 ++ (intervals360 ++ intervals384))) ++ ((intervals408 ++ (intervals432 ++ intervals456)) ++ (intervals480 ++ (intervals504 ++ intervals528)))))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private def starts : List PiSpan := [⟨1048576,⟨1056767,82604⟩⟩,⟨1056768,⟨1064959,83184⟩⟩,⟨1064960,⟨1073151,83772⟩⟩,⟨1073152,⟨1081343,84379⟩⟩,⟨1081344,⟨1089535,84953⟩⟩,⟨1089536,⟨1097727,85557⟩⟩,⟨1097728,⟨1105919,86152⟩⟩,⟨1105920,⟨1114111,86756⟩⟩,⟨1114112,⟨1122303,87337⟩⟩,⟨1122304,⟨1130495,87917⟩⟩,⟨1130496,⟨1138687,88507⟩⟩,⟨1138688,⟨1146879,89082⟩⟩,⟨1146880,⟨1155071,89667⟩⟩,⟨1155072,⟨1163263,90288⟩⟩,⟨1163264,⟨1171455,90871⟩⟩,⟨1171456,⟨1179647,91465⟩⟩,⟨1179648,⟨1187839,92066⟩⟩,⟨1187840,⟨1196031,92654⟩⟩,⟨1196032,⟨1204223,93230⟩⟩,⟨1204224,⟨1212415,93794⟩⟩,⟨1212416,⟨1220607,94388⟩⟩,⟨1220608,⟨1228799,94964⟩⟩,⟨1228800,⟨1236991,95521⟩⟩,⟨1236992,⟨1245183,96113⟩⟩,⟨1245184,⟨1253375,96693⟩⟩,⟨1253376,⟨1261567,97291⟩⟩,⟨1261568,⟨1269759,97887⟩⟩,⟨1269760,⟨1277951,98460⟩⟩,⟨1277952,⟨1286143,99045⟩⟩,⟨1286144,⟨1294335,99627⟩⟩,⟨1294336,⟨1302527,100205⟩⟩,⟨1302528,⟨1310719,100786⟩⟩,⟨1310720,⟨1318911,101361⟩⟩,⟨1318912,⟨1327103,101953⟩⟩,⟨1327104,⟨1335295,102512⟩⟩,⟨1335296,⟨1343487,103109⟩⟩,⟨1343488,⟨1351679,103670⟩⟩,⟨1351680,⟨1359871,104248⟩⟩,⟨1359872,⟨1368063,104826⟩⟩,⟨1368064,⟨1376255,105407⟩⟩,⟨1376256,⟨1384447,105991⟩⟩,⟨1384448,⟨1392639,106565⟩⟩,⟨1392640,⟨1400831,107179⟩⟩,⟨1400832,⟨1409023,107738⟩⟩,⟨1409024,⟨1417215,108293⟩⟩,⟨1417216,⟨1425407,108870⟩⟩,⟨1425408,⟨1433599,109464⟩⟩,⟨1433600,⟨1441791,110056⟩⟩,⟨1441792,⟨1449983,110630⟩⟩,⟨1449984,⟨1458175,111213⟩⟩,⟨1458176,⟨1466367,111800⟩⟩,⟨1466368,⟨1474559,112363⟩⟩,⟨1474560,⟨1482751,112944⟩⟩,⟨1482752,⟨1490943,113528⟩⟩,⟨1490944,⟨1499135,114100⟩⟩,⟨1499136,⟨1507327,114700⟩⟩,⟨1507328,⟨1515519,115273⟩⟩,⟨1515520,⟨1523711,115842⟩⟩,⟨1523712,⟨1531903,116400⟩⟩,⟨1531904,⟨1540095,116973⟩⟩,⟨1540096,⟨1548287,117542⟩⟩,⟨1548288,⟨1556479,118120⟩⟩,⟨1556480,⟨1564671,118688⟩⟩,⟨1564672,⟨1572863,119268⟩⟩,⟨1572864,⟨1581055,119833⟩⟩,⟨1581056,⟨1589247,120390⟩⟩,⟨1589248,⟨1597439,120955⟩⟩,⟨1597440,⟨1605631,121550⟩⟩,⟨1605632,⟨1613823,122106⟩⟩,⟨1613824,⟨1622015,122682⟩⟩,⟨1622016,⟨1630207,123265⟩⟩,⟨1630208,⟨1638399,123841⟩⟩,⟨1638400,⟨1646591,124403⟩⟩,⟨1646592,⟨1654783,124972⟩⟩,⟨1654784,⟨1662975,125545⟩⟩,⟨1662976,⟨1671167,126129⟩⟩,⟨1671168,⟨1679359,126711⟩⟩,⟨1679360,⟨1687551,127265⟩⟩,⟨1687552,⟨1695743,127829⟩⟩,⟨1695744,⟨1703935,128413⟩⟩,⟨1703936,⟨1712127,128981⟩⟩,⟨1712128,⟨1720319,129549⟩⟩,⟨1720320,⟨1728511,130109⟩⟩,⟨1728512,⟨1736703,130666⟩⟩,⟨1736704,⟨1744895,131235⟩⟩,⟨1744896,⟨1753087,131836⟩⟩,⟨1753088,⟨1761279,132369⟩⟩,⟨1761280,⟨1769471,132937⟩⟩,⟨1769472,⟨1777663,133500⟩⟩,⟨1777664,⟨1785855,134085⟩⟩,⟨1785856,⟨1794047,134650⟩⟩,⟨1794048,⟨1802239,135227⟩⟩,⟨1802240,⟨1810431,135805⟩⟩,⟨1810432,⟨1818623,136361⟩⟩,⟨1818624,⟨1826815,136942⟩⟩,⟨1826816,⟨1835007,137524⟩⟩,⟨1835008,⟨1843199,138069⟩⟩,⟨1843200,⟨1851391,138630⟩⟩,⟨1851392,⟨1859583,139223⟩⟩,⟨1859584,⟨1867775,139802⟩⟩,⟨1867776,⟨1875967,140360⟩⟩,⟨1875968,⟨1884159,140930⟩⟩,⟨1884160,⟨1892351,141504⟩⟩,⟨1892352,⟨1900543,142071⟩⟩,⟨1900544,⟨1908735,142626⟩⟩,⟨1908736,⟨1916927,143210⟩⟩,⟨1916928,⟨1925119,143764⟩⟩,⟨1925120,⟨1933311,144348⟩⟩,⟨1933312,⟨1941503,144917⟩⟩,⟨1941504,⟨1949695,145481⟩⟩,⟨1949696,⟨1957887,146045⟩⟩,⟨1957888,⟨1966079,146605⟩⟩,⟨1966080,⟨1974271,147139⟩⟩,⟨1974272,⟨1982463,147705⟩⟩,⟨1982464,⟨1990655,148272⟩⟩,⟨1990656,⟨1998847,148858⟩⟩,⟨1998848,⟨2007039,149417⟩⟩,⟨2007040,⟨2015231,150005⟩⟩,⟨2015232,⟨2023423,150571⟩⟩,⟨2023424,⟨2031615,151128⟩⟩,⟨2031616,⟨2039807,151693⟩⟩,⟨2039808,⟨2047999,152252⟩⟩,⟨2048000,⟨2056191,152798⟩⟩,⟨2056192,⟨2064383,153384⟩⟩,⟨2064384,⟨2072575,153947⟩⟩,⟨2072576,⟨2080767,154499⟩⟩,⟨2080768,⟨2088959,155064⟩⟩,⟨2088960,⟨2097151,155611⟩⟩]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem small_table : validCover tab 0 0 spans := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem pi_table : validPi tab 1048576 starts := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem finite_windows (tail : ∀ y : ℕ, 4194304 ≤ y → 127466 ≤ halfCount y) (x : ℕ)
    (hx : x < 4194304) : ∃ z : ℕ, x/2 ≤ z ∧ ∀ y : ℕ, x ≤ y →
       halfCount z + x.primeCounting/7 ≤ halfCount y :=
  (cover_sound table_sound tail small_table).2 x (Nat.zero_le _) hx
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem pi_base {x : ℕ} (hl : 1048576 ≤ x) (hu : x < 2097152) :
    x.primeCounting*(21*694) ≤ 1180*x := piBase_sound table_sound pi_table hl hu
end NoeDyadic.FiniteCheck

open Finset Real ArithmeticFunction
namespace NoeDyadic
noncomputable section
namespace Lower

theorem mass_lower (loglo : (6931471803/10000000000:ℝ) ≤ Real.log 2)
    (loghi : Real.log 2 ≤ (6931471808/10000000000:ℝ))
    (cert : ∀ r, kernel ws r ≤ wanted (100000000) r + budget gs r)
    {X : ℕ} (hX : 1048576 ≤ X)
    (gates : ∀ i : ℕ, 0 < i → (∑ d ∈ Ioc 0 (X/i), vonMangoldt d) ≤ (7/5)*((X:ℝ)/i)) :
    (464/1000:ℝ)*X+(21/5)*√(X:ℝ) ≤ mass X := by
  have hw (v : Term) (hv : v∈ws) : WellScaled v := by
    unfold WellScaled
    exact of_decide_eq_true (List.all_eq_true.mp weight_spec v hv)
  have hg (g : Gate) (hv : g∈gs) : 0 < g.1 := (of_decide_eq_true (List.all_eq_true.mp gate_spec g hv)).1
  have lo := form_lower ws hw hX
  rw [density_zero,score_eq,Int.cast_zero,zero_mul,zero_add] at lo
  have hi := form_upper gates ws gs (100000000) hg cert
  have hnn : (0:ℝ) ≤ X := Nat.cast_nonneg _
  have logval : (48355129:ℝ) ≤ ((142871973380:ℝ)/2048)*Real.log 2 := by linarith only [loglo]
  have mant := mul_le_mul_of_nonneg_left logval hnn
  have absw : (((ws.map fun v => |v.weight|).sum:ℤ):ℝ) ≤ 15003323517 := by exact_mod_cast weight_sum
  have err := mul_le_mul_of_nonneg_right absw (show 0≤16*((X:ℝ)/1048576) by positivity)
  have gasto : (7/5:ℝ)*(cost gs:ℝ) ≤ 1255710 := by
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat] using ((Rat.cast_le (K:=ℝ)).2 (show (7/5:ℚ)*cost gs ≤ 1255710 from cost_bound))
  have spent := mul_le_mul_of_nonneg_left gasto hnn
  have hs : (1024:ℝ) ≤ √(X:ℝ) := (Real.le_sqrt (by norm_num) hnn).2 (by norm_num; exact_mod_cast hX)
  have sq := Real.sq_sqrt hnn
  have root := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg (X:ℝ))
  norm_num only [Int.cast_ofNat,Int.cast_neg] at lo hi
  nlinarith only [lo,hi,mant,err,spent,root,sq,hnn]
end Lower
namespace Upper

theorem mass_upper (loglo : (6931471803/10000000000:ℝ) ≤ Real.log 2)
    (loghi : Real.log 2 ≤ (6931471808/10000000000:ℝ))
    (cert : ∀ r, kernel ws r ≤ wanted (-100000000) r + budget gs r)
    {X : ℕ} (hX : 1048576 ≤ X)
    (gates : ∀ i : ℕ, 0 < i → (∑ d ∈ Ioc 0 (X/i), vonMangoldt d) ≤ (7/5)*((X:ℝ)/i)) :
    mass X ≤ (533/1000:ℝ)*X := by
  have hw (v : Term) (hv : v∈ws) : WellScaled v := by
    unfold WellScaled
    exact of_decide_eq_true (List.all_eq_true.mp weight_spec v hv)
  have hg (g : Gate) (hv : g∈gs) : 0 < g.1 := (of_decide_eq_true (List.all_eq_true.mp gate_spec g hv)).1
  have lo := form_lower ws hw hX
  rw [density_zero,score_eq,Int.cast_zero,zero_mul,zero_add] at lo
  have hi := form_upper gates ws gs (-100000000) hg cert
  have hnn : (0:ℝ) ≤ X := Nat.cast_nonneg _
  have logval : (-51732353:ℝ) ≤ ((-152850448731:ℝ)/2048)*Real.log 2 := by linarith only [loghi]
  have mant := mul_le_mul_of_nonneg_left logval hnn
  have absw : (((ws.map fun v => |v.weight|).sum:ℤ):ℝ) ≤ 15787277038 := by exact_mod_cast weight_sum
  have err := mul_le_mul_of_nonneg_right absw (show 0≤16*((X:ℝ)/1048576) by positivity)
  have gasto : (7/5:ℝ)*(cost gs:ℝ) ≤ 1229428 := by
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat] using ((Rat.cast_le (K:=ℝ)).2 (show (7/5:ℚ)*cost gs ≤ 1229428 from cost_bound))
  have spent := mul_le_mul_of_nonneg_left gasto hnn
  norm_num only [Int.cast_ofNat,Int.cast_neg,Int.cast_negSucc] at lo hi
  linarith only [lo,hi,mant,err,spent,hnn]
end Upper
end
end NoeDyadic

open Finset Nat Real ArithmeticFunction OMA.S_oeis_a192820
open scoped Chebyshev
namespace NoeDyadic
noncomputable section

theorem gate_estimate (x i : ℕ) (_hi : 0 < i) :
    (∑ d ∈ Ioc 0 (x/i), vonMangoldt d) ≤ (7/5)*((x:ℝ)/i) := by
  have he : (∑ d ∈ Ioc 0 (x/i), vonMangoldt d) = ψ ((x:ℝ)/i) := by
    rw [Chebyshev.psi,Nat.floor_div_natCast,Nat.floor_natCast]
  rw [he]; exact DyadicAP.psi_sharp (by positivity)

abbrev LowerCertificate := ∀ r, kernel Lower.ws r ≤ wanted 100000000 r + budget Lower.gs r
abbrev UpperCertificate := ∀ r, kernel Upper.ws r ≤ wanted (-100000000) r + budget Upper.gs r

theorem count_estimates (lc : LowerCertificate) (uc : UpperCertificate) : LowCount ∧ HighCount ∧ HighHalf := by
  have ll : (6931471803/10000000000:ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have uu : Real.log 2 ≤ (6931471808/10000000000:ℝ) := by linarith only [Real.log_two_lt_d9]
  constructor
  · intro y hy
    have low := Lower.mass_lower ll uu lc hy (gate_estimate y)
    have h := mass_logs (x:=y) (by omega)
    have eq : nonprimeMass y = ψ (y:ℝ)-θ (y:ℝ) := by
      rw [Chebyshev.psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast]; rfl
    rw [eq] at h
    have np := DyadicAP.psi_powers (x:=(y:ℝ)) (by exact_mod_cast (show 1≤ y by omega))
    linarith only [low,h,np]
  constructor
  · intro y hy
    apply le_trans (logs_mass y (u:=(y:ℝ)/2) (by positivity) (fun _ hp => log_on_window hp))
    exact Upper.mass_upper ll uu uc hy (gate_estimate y)
  · intro x hx
    have hpos : (0:ℝ) < x := by exact_mod_cast (show 0 < x by omega)
    have h := logs_mass (x/2) (u:=(x:ℝ)/4) (by positivity) (fun _ hp => log_on_half hp)
    have upper := Upper.mass_upper ll uu uc (X:=x/2) (by omega) (gate_estimate (x/2))
    have hh : (2:ℝ)*(↑(x/2:ℕ):ℝ) ≤ x := by exact_mod_cast (show 2*(x/2) ≤ x by omega)
    linarith

theorem from_certificates (lc : LowerCertificate) (uc : UpperCertificate) (base : PiBase)
    (small : (∀ y : ℕ, 4194304 ≤ y → 127466 ≤ halfCount y) → ∀ x : ℕ, x < 4194304 →
      ∃ z, x/2 ≤ z ∧ ∀ y : ℕ, x ≤ y → halfCount z + x.primeCounting/7 ≤ halfCount y) :
    ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, IsLeast (Thresholds n) m ∧ Nat.primeCounting m ≤ 7*n := by
  obtain ⟨low,high,half⟩ := count_estimates lc uc
  have ll : (69/100:ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have uu : Real.log 2 ≤ (694/1000:ℝ) := by linarith only [Real.log_two_lt_d9]
  have all : WindowCondition := by
    intro x; by_cases h : x < 4194304
    · exact small (fun _ hx => tail_supply low ll uu hx) x h
    · exact large_windows low half (pi_upper base high ll uu) ll (by omega)
  exact fun n _ => from_windows all n
end
end NoeDyadic


/-! ## Step H1 of reduction R1: `7 π(x/2) ≤ 4 π(x)` for `x ≥ 941`

Everything above is the merged proof `proofs/oeis-a192820.lean` by @NOELOO6 (with Codex),
copied unchanged apart from the import line and the final theorem. Below, by @YevhenDiachenko0:
the finite range `941 ≤ x < 2^22` reuses its trusted prime-count table `tab` (plus six records
checked by its `link`), and the tail uses its estimates `LowCount` and `pi_upper`. -/

namespace NoeDyadic.FiniteCheck

structure HSpan where
  l : Px
  h : ℕ
  u : Px

def okRec (extra : List (Px × Px)) (r : Px) : Bool :=
  tab r || extra.any (fun e => decide (e.2 = r) && tab e.1 && link e.1 e.2)

theorem okRec_sound (extra : List (Px × Px)) : ∀ r, okRec extra r = true → r.sound := by
  intro r hr
  rcases Bool.or_eq_true_iff.mp hr with h | h
  · exact table_sound r h
  · obtain ⟨e, _, hok⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨he, ht⟩, hl⟩ := hok
    subst he
    exact link_sound (table_sound _ ht) hl

def validH1 (ok : Px → Bool) (start : ℕ) : List HSpan → Bool
  | [] => decide (4194304 ≤ start)
  | s :: rs => decide (ok s.l = true ∧ ok s.u = true ∧ s.l.x = start ∧ start ≤ s.h ∧
      s.h / 2 ≤ s.u.x ∧ 7 * s.u.p ≤ 4 * s.l.p) && validH1 ok (s.h + 1) rs

theorem validH1_sound {ok : Px → Bool} (trusted : ∀ r, ok r = true → r.sound) {start : ℕ}
    {ss : List HSpan} (hv : validH1 ok start ss) :
    ∀ x, start ≤ x → x < 4194304 → 7 * (x / 2).primeCounting ≤ 4 * x.primeCounting := by
  induction ss generalizing start with
  | nil =>
    intro x hx hx'
    have := of_decide_eq_true hv
    omega
  | cons s rs ih =>
    obtain ⟨step, rest⟩ := Bool.and_eq_true_iff.mp hv
    obtain ⟨hl, hu, hls, hsh, hhu, hineq⟩ := of_decide_eq_true step
    intro x hx hx'
    by_cases hxh : x ≤ s.h
    · have sl := trusted _ hl
      have su := trusted _ hu
      unfold Px.sound at sl su
      have m1 : (x / 2).primeCounting ≤ s.u.x.primeCounting :=
        Nat.monotone_primeCounting (by omega : x / 2 ≤ s.u.x)
      have m2 : s.l.x.primeCounting ≤ x.primeCounting :=
        Nat.monotone_primeCounting (by omega : s.l.x ≤ x)
      omega
    · exact ih rest x (by omega) hx'

def h1Extras : List (Px × Px) := [
  (⟨506,96⟩, ⟨508,96⟩),
  (⟨702,126⟩, ⟨708,126⟩),
  (⟨940,159⟩, ⟨941,160⟩),
  (⟨964,162⟩, ⟨974,164⟩),
  (⟨988,166⟩, ⟨998,168⟩),
  (⟨1012,169⟩, ⟨1018,170⟩)]

def h1Spans : List HSpan := [
  ⟨⟨941,160⟩,956,⟨478,91⟩⟩,
  ⟨⟨957,162⟩,963,⟨482,92⟩⟩,
  ⟨⟨964,162⟩,973,⟨486,92⟩⟩,
  ⟨⟨974,164⟩,976,⟨488,93⟩⟩,
  ⟨⟨977,165⟩,987,⟨494,94⟩⟩,
  ⟨⟨988,166⟩,997,⟨498,94⟩⟩,
  ⟨⟨998,168⟩,1011,⟨506,96⟩⟩,
  ⟨⟨1012,169⟩,1017,⟨508,96⟩⟩,
  ⟨⟨1018,170⟩,1036,⟨518,97⟩⟩,
  ⟨⟨1037,174⟩,1076,⟨538,99⟩⟩,
  ⟨⟨1077,180⟩,1115,⟨558,102⟩⟩,
  ⟨⟨1116,186⟩,1171,⟨586,106⟩⟩,
  ⟨⟨1172,193⟩,1200,⟨600,109⟩⟩,
  ⟨⟨1201,197⟩,1230,⟨615,112⟩⟩,
  ⟨⟨1231,202⟩,1275,⟨637,115⟩⟩,
  ⟨⟨1276,205⟩,1292,⟨646,117⟩⟩,
  ⟨⟨1293,210⟩,1306,⟨653,119⟩⟩,
  ⟨⟨1307,214⟩,1338,⟨669,121⟩⟩,
  ⟨⟨1339,217⟩,1371,⟨685,124⟩⟩,
  ⟨⟨1372,219⟩,1391,⟨696,125⟩⟩,
  ⟨⟨1392,221⟩,1405,⟨702,126⟩⟩,
  ⟨⟨1406,222⟩,1417,⟨708,126⟩⟩,
  ⟨⟨1418,223⟩,1425,⟨713,127⟩⟩,
  ⟨⟨1426,224⟩,1440,⟨720,128⟩⟩,
  ⟨⟨1441,228⟩,1476,⟨738,130⟩⟩,
  ⟨⟨1477,233⟩,1512,⟨756,133⟩⟩,
  ⟨⟨1513,240⟩,1572,⟨786,137⟩⟩,
  ⟨⟨1573,248⟩,1626,⟨813,141⟩⟩,
  ⟨⟨1627,258⟩,1707,⟨853,147⟩⟩,
  ⟨⟨1708,266⟩,1749,⟨874,150⟩⟩,
  ⟨⟨1750,272⟩,1813,⟨908,155⟩⟩,
  ⟨⟨1814,280⟩,1881,⟨940,159⟩⟩,
  ⟨⟨1882,289⟩,1961,⟨981,165⟩⟩,
  ⟨⟨1962,297⟩,2025,⟨1012,169⟩⟩,
  ⟨⟨2026,306⟩,2075,⟨1037,174⟩⟩,
  ⟨⟨2076,312⟩,2111,⟨1056,177⟩⟩,
  ⟨⟨2112,318⟩,2179,⟨1089,181⟩⟩,
  ⟨⟨2180,327⟩,2233,⟨1116,186⟩⟩,
  ⟨⟨2234,331⟩,2288,⟨1144,189⟩⟩,
  ⟨⟨2289,340⟩,2345,⟨1172,193⟩⟩,
  ⟨⟨2346,347⟩,2403,⟨1201,197⟩⟩,
  ⟨⟨2404,357⟩,2508,⟨1254,204⟩⟩,
  ⟨⟨2509,368⟩,2587,⟨1293,210⟩⟩,
  ⟨⟨2588,376⟩,2634,⟨1317,214⟩⟩,
  ⟨⟨2635,382⟩,2717,⟨1358,217⟩⟩,
  ⟨⟨2718,396⟩,2853,⟨1426,224⟩⟩,
  ⟨⟨2854,414⟩,2924,⟨1462,232⟩⟩,
  ⟨⟨2925,422⟩,3054,⟨1527,241⟩⟩,
  ⟨⟨3055,437⟩,3147,⟨1573,248⟩⟩,
  ⟨⟨3148,446⟩,3225,⟨1612,254⟩⟩,
  ⟨⟨3226,456⟩,3305,⟨1652,259⟩⟩,
  ⟨⟨3306,464⟩,3387,⟨1693,264⟩⟩,
  ⟨⟨3388,476⟩,3471,⟨1735,270⟩⟩,
  ⟨⟨3472,487⟩,3557,⟨1778,275⟩⟩,
  ⟨⟨3558,498⟩,3719,⟨1860,283⟩⟩,
  ⟨⟨3720,519⟩,3829,⟨1914,293⟩⟩,
  ⟨⟨3830,531⟩,4004,⟨2002,303⟩⟩,
  ⟨⟨4005,552⟩,4122,⟨2061,310⟩⟩,
  ⟨⟨4123,566⟩,4225,⟨2112,318⟩⟩,
  ⟨⟨4226,578⟩,4438,⟨2219,330⟩⟩,
  ⟨⟨4439,602⟩,4661,⟨2330,344⟩⟩,
  ⟨⟨4662,630⟩,4777,⟨2388,354⟩⟩,
  ⟨⟨4778,641⟩,4896,⟨2448,363⟩⟩,
  ⟨⟨4897,654⟩,5018,⟨2509,368⟩⟩,
  ⟨⟨5019,672⟩,5271,⟨2635,382⟩⟩,
  ⟨⟨5272,698⟩,5402,⟨2701,393⟩⟩,
  ⟨⟨5403,712⟩,5537,⟨2768,403⟩⟩,
  ⟨⟨5538,732⟩,5675,⟨2837,412⟩⟩,
  ⟨⟨5676,747⟩,5816,⟨2908,420⟩⟩,
  ⟨⟨5817,763⟩,6089,⟨3045,436⟩⟩,
  ⟨⟨6090,794⟩,6397,⟨3199,452⟩⟩,
  ⟨⟨6398,834⟩,6742,⟨3371,475⟩⟩,
  ⟨⟨6743,869⟩,7082,⟨3541,496⟩⟩,
  ⟨⟨7083,909⟩,7440,⟨3720,519⟩⟩,
  ⟨⟨7441,942⟩,7626,⟨3813,529⟩⟩,
  ⟨⟨7627,968⟩,8011,⟨4005,552⟩⟩,
  ⟨⟨8012,1009⟩,8416,⟨4208,575⟩⟩,
  ⟨⟨8417,1051⟩,8841,⟨4420,600⟩⟩,
  ⟨⟨8842,1102⟩,9288,⟨4644,627⟩⟩,
  ⟨⟨9289,1150⟩,9758,⟨4879,653⟩⟩,
  ⟨⟨9759,1203⟩,10251,⟨5125,685⟩⟩,
  ⟨⟨10252,1256⟩,10769,⟨5384,709⟩⟩,
  ⟨⟨10770,1311⟩,11313,⟨5656,744⟩⟩,
  ⟨⟨11314,1367⟩,11884,⟨5942,780⟩⟩,
  ⟨⟨11885,1423⟩,12485,⟨6242,811⟩⟩,
  ⟨⟨12486,1489⟩,13116,⟨6558,847⟩⟩,
  ⟨⟨13117,1560⟩,13779,⟨6889,886⟩⟩,
  ⟨⟨13780,1629⟩,14476,⟨7238,925⟩⟩,
  ⟨⟨14477,1696⟩,15207,⟨7603,966⟩⟩,
  ⟨⟨15208,1775⟩,15976,⟨7988,1006⟩⟩,
  ⟨⟨15977,1861⟩,16784,⟨8392,1051⟩⟩,
  ⟨⟨16785,1938⟩,17633,⟨8816,1097⟩⟩,
  ⟨⟨17634,2027⟩,18524,⟨9262,1147⟩⟩,
  ⟨⟨18525,2122⟩,19461,⟨9730,1199⟩⟩,
  ⟨⟨19462,2206⟩,20445,⟨10222,1253⟩⟩,
  ⟨⟨20446,2310⟩,21479,⟨10739,1310⟩⟩,
  ⟨⟨21480,2407⟩,22566,⟨11283,1364⟩⟩,
  ⟨⟨22567,2522⟩,23708,⟨11854,1421⟩⟩,
  ⟨⟨23709,2637⟩,24907,⟨12453,1486⟩⟩,
  ⟨⟨24908,2752⟩,26167,⟨13083,1556⟩⟩,
  ⟨⟨26168,2875⟩,27491,⟨13745,1625⟩⟩,
  ⟨⟨27492,3004⟩,28882,⟨14441,1693⟩⟩,
  ⟨⟨28883,3145⟩,30344,⟨15172,1771⟩⟩,
  ⟨⟨30345,3280⟩,31879,⟨15939,1858⟩⟩,
  ⟨⟨31880,3424⟩,33492,⟨16746,1935⟩⟩,
  ⟨⟨33493,3586⟩,35187,⟨17593,2022⟩⟩,
  ⟨⟨35188,3751⟩,36967,⟨18483,2117⟩⟩,
  ⟨⟨36968,3920⟩,38838,⟨19419,2198⟩⟩,
  ⟨⟨38839,4092⟩,40803,⟨20401,2305⟩⟩,
  ⟨⟨40804,4271⟩,42868,⟨21434,2406⟩⟩,
  ⟨⟨42869,4483⟩,45037,⟨22518,2517⟩⟩,
  ⟨⟨45038,4677⟩,47316,⟨23658,2631⟩⟩,
  ⟨⟨47317,4880⟩,49710,⟨24855,2748⟩⟩,
  ⟨⟨49711,5105⟩,52225,⟨26112,2870⟩⟩,
  ⟨⟨52226,5339⟩,54868,⟨27434,2998⟩⟩,
  ⟨⟨54869,5579⟩,57645,⟨28822,3139⟩⟩,
  ⟨⟨57646,5838⟩,60563,⟨30281,3274⟩⟩,
  ⟨⟨60564,6104⟩,63628,⟨31814,3419⟩⟩,
  ⟨⟨63629,6379⟩,66848,⟨33424,3579⟩⟩,
  ⟨⟨66849,6660⟩,70232,⟨35116,3744⟩⟩,
  ⟨⟨70233,6961⟩,73786,⟨36893,3911⟩⟩,
  ⟨⟨73787,7285⟩,77520,⟨38760,4085⟩⟩,
  ⟨⟨77521,7616⟩,81444,⟨40722,4264⟩⟩,
  ⟨⟨81445,7968⟩,85567,⟨42783,4473⟩⟩,
  ⟨⟨85568,8326⟩,89898,⟨44949,4669⟩⟩,
  ⟨⟨89899,8704⟩,96628,⟨48314,4972⟩⟩,
  ⟨⟨96629,9303⟩,101709,⟨50854,5208⟩⟩,
  ⟨⟨101710,9739⟩,109325,⟨54663,5562⟩⟩,
  ⟨⟨109326,10393⟩,115072,⟨57536,5830⟩⟩,
  ⟨⟨115073,10878⟩,120896,⟨60448,6096⟩⟩,
  ⟨⟨120897,11378⟩,129952,⟨64976,6492⟩⟩,
  ⟨⟨129953,12156⟩,140199,⟨70099,6945⟩⟩,
  ⟨⟨140200,13024⟩,150978,⟨75489,7435⟩⟩,
  ⟨⟨150979,13931⟩,162585,⟨81292,7954⟩⟩,
  ⟨⟨162586,14893⟩,175085,⟨87542,8498⟩⟩,
  ⟨⟨175086,15924⟩,188546,⟨94273,9092⟩⟩,
  ⟨⟨188547,17043⟩,203042,⟨101521,9722⟩⟩,
  ⟨⟨203043,18230⟩,218653,⟨109326,10393⟩⟩,
  ⟨⟨218654,19497⟩,235465,⟨117732,11108⟩⟩,
  ⟨⟨235466,20865⟩,253568,⟨126784,11888⟩⟩,
  ⟨⟨253569,22321⟩,273064,⟨136532,12718⟩⟩,
  ⟨⟨273065,23893⟩,294059,⟨147029,13593⟩⟩,
  ⟨⟨294060,25538⟩,316668,⟨158334,14545⟩⟩,
  ⟨⟨316669,27328⟩,341015,⟨170507,15543⟩⟩,
  ⟨⟨341016,29266⟩,367234,⟨183617,16636⟩⟩,
  ⟨⟨367235,31324⟩,395469,⟨197734,17798⟩⟩,
  ⟨⟨395470,33514⟩,425875,⟨212937,19042⟩⟩,
  ⟨⟨425876,35844⟩,458619,⟨229309,20375⟩⟩,
  ⟨⟨458620,38357⟩,493881,⟨246940,21793⟩⟩,
  ⟨⟨493882,41060⟩,531855,⟨265927,23305⟩⟩,
  ⟨⟨531856,43962⟩,572748,⟨286374,24940⟩⟩,
  ⟨⟨572749,47040⟩,616785,⟨308392,26674⟩⟩,
  ⟨⟨616786,50372⟩,664209,⟨332104,28573⟩⟩,
  ⟨⟨664210,53885⟩,715279,⟨357639,30571⟩⟩,
  ⟨⟨715280,57693⟩,770277,⟨385138,32693⟩⟩,
  ⟨⟨770278,61756⟩,829502,⟨414751,34979⟩⟩,
  ⟨⟨829503,66124⟩,893282,⟨446641,37460⟩⟩,
  ⟨⟨893283,70797⟩,961966,⟨480983,40081⟩⟩,
  ⟨⟨961967,75770⟩,1035931,⟨517965,42903⟩⟩,
  ⟨⟨1035932,81121⟩,1116159,⟨558779,45978⟩⟩,
  ⟨⟨1116160,86901⟩,1201359,⟨600679,49149⟩⟩,
  ⟨⟨1201360,93032⟩,1294334,⟨648009,52675⟩⟩,
  ⟨⟨1294335,99627⟩,1393205,⟨696602,56298⟩⟩,
  ⟨⟨1393206,106605⟩,1509375,⟨755712,60669⟩⟩,
  ⟨⟨1509376,114843⟩,1640447,⟨821248,65511⟩⟩,
  ⟨⟨1640448,123971⟩,1785854,⟨893282,70797⟩⟩,
  ⟨⟨1785855,134085⟩,1920544,⟨960272,75638⟩⟩,
  ⟨⟨1920545,143452⟩,2068214,⟨1034107,80989⟩⟩,
  ⟨⟨2068215,153640⟩,2230271,⟨1115583,86867⟩⟩,
  ⟨⟨2230272,164738⟩,2426879,⟨1214464,93951⟩⟩,
  ⟨⟨2426880,178119⟩,2647484,⟨1323742,101718⟩⟩,
  ⟨⟨2647485,193085⟩,2885631,⟨1443840,110195⟩⟩,
  ⟨⟨2885632,209153⟩,3147775,⟨1574912,119408⟩⟩,
  ⟨⟨3147776,226682⟩,3409919,⟨1705984,128554⟩⟩,
  ⟨⟨3409920,244212⟩,3704831,⟨1859583,139223⟩⟩,
  ⟨⟨3704832,263721⟩,4032511,⟨2017770,150177⟩⟩,
  ⟨⟨4032512,285298⟩,4194303,⟨2097151,155611⟩⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem h1_table : validH1 (okRec h1Extras) 941 h1Spans := by decide +kernel

theorem h1_small (x : ℕ) (hx : 941 ≤ x) (hx' : x < 4194304) :
    7 * (x / 2).primeCounting ≤ 4 * x.primeCounting :=
  validH1_sound (okRec_sound h1Extras) h1_table x hx hx'

end NoeDyadic.FiniteCheck

namespace NoeDyadic
noncomputable section

theorem h1_large (lc : LowerCertificate) (uc : UpperCertificate) (base : PiBase)
    (x : ℕ) (hx : 4194304 ≤ x) :
    7 * (x / 2).primeCounting ≤ 4 * x.primeCounting := by
  obtain ⟨low, high, _⟩ := count_estimates lc uc
  have ll : (69/100:ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have uu : Real.log 2 ≤ (694/1000:ℝ) := by linarith only [Real.log_two_lt_d9]
  have pu := pi_upper base high ll uu
  set y := x / 2 with hydef
  have hy : 2097152 ≤ y := by omega
  have hA := pu y (by omega)
  have hB := low x (by omega)
  have hyx : 2 * y ≤ x := by omega
  have hxy : x ≤ 2 * y + 1 := by omega
  have yr : (2097152:ℝ) ≤ y := by exact_mod_cast hy
  have xr : (2:ℝ) * y ≤ x := by exact_mod_cast hyx
  have xr' : (x:ℝ) ≤ 2 * y + 1 := by exact_mod_cast hxy
  have ypos : (0:ℝ) < y := by linarith
  have xpos : (0:ℝ) < x := by linarith
  -- logarithms
  have L1 : (29/2:ℝ) ≤ Real.log y := by
    have h21 : Real.log ((2:ℝ)^21) ≤ Real.log y :=
      Real.log_le_log (by positivity) (by norm_num at yr ⊢; linarith)
    rw [Real.log_pow] at h21
    push_cast at h21
    linarith [Real.log_two_gt_d9]
  have L2 : Real.log x ≤ Real.log y + 7/10 := by
    have e1 : Real.log ((x:ℝ) / (2 * y)) ≤ (x:ℝ) / (2 * y) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have e2 : Real.log ((x:ℝ) / (2 * y)) = Real.log x - (Real.log 2 + Real.log y) := by
      rw [Real.log_div xpos.ne' (by positivity), Real.log_mul (by norm_num) ypos.ne']
    have e3 : (x:ℝ) / (2 * y) - 1 ≤ 1 / 1000 := by
      rw [div_sub_one (by positivity), div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have L2pos : (0:ℝ) < Real.log x := by
    have := Real.log_le_log ypos (by linarith : (y:ℝ) ≤ x)
    linarith
  have hBnn : (0:ℝ) ≤ (halfCount x : ℝ) := Nat.cast_nonneg _
  have hAnn : (0:ℝ) ≤ (y.primeCounting : ℝ) := Nat.cast_nonneg _
  -- 3 π(y) ≤ 4 halfCount x, multiplied out by log y * log x
  have key : (3:ℝ) * y.primeCounting * (Real.log y * Real.log x) ≤
      4 * halfCount x * (Real.log y * Real.log x) := by
    have h1 : (3:ℝ) * (y.primeCounting * Real.log y) * Real.log x ≤
        3 * ((118/100:ℝ) * y) * Real.log x := by
      have := mul_le_mul_of_nonneg_right hA L2pos.le
      linarith
    have h2 : 3 * ((118/100:ℝ) * y) * Real.log x ≤ 4 * ((464/1000:ℝ) * x) * Real.log y := by
      nlinarith [mul_le_mul_of_nonneg_left L2 ypos.le, mul_le_mul_of_nonneg_right xr
        (show (0:ℝ) ≤ Real.log y by linarith), mul_le_mul_of_nonneg_left L1 ypos.le]
    have h3 : 4 * ((464/1000:ℝ) * x) * Real.log y ≤
        4 * ((halfCount x : ℝ) * Real.log x) * Real.log y := by
      have := mul_le_mul_of_nonneg_right hB (show (0:ℝ) ≤ Real.log y by linarith)
      linarith
    nlinarith [h1, h2, h3]
  have hpos : (0:ℝ) < Real.log y * Real.log x := by
    apply mul_pos <;> linarith
  have hreal : (3:ℝ) * y.primeCounting ≤ 4 * halfCount x := le_of_mul_le_mul_right key hpos
  have hnat : 3 * y.primeCounting ≤ 4 * halfCount x := by exact_mod_cast hreal
  have mono : y.primeCounting ≤ x.primeCounting := Nat.monotone_primeCounting (by omega)
  simp only [halfCount, ← hydef] at hnat
  omega

end
end NoeDyadic

theorem OMA.solution : OMA.R_oeis_a192820_R1.H1 := by
  intro x hx
  by_cases h : x < 4194304
  · exact NoeDyadic.FiniteCheck.h1_small x hx h
  · exact NoeDyadic.h1_large NoeDyadic.Lower.pointwise NoeDyadic.Upper.pointwise
      (fun _ hl hu => NoeDyadic.FiniteCheck.pi_base hl hu) x (by omega)
