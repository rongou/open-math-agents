import OMAReductions.R_oeis_a231364_R1

-- Step oeis-a231364.R1.H1: hypothesis H1 of reduction oeis-a231364.R1 = conjunct 1 of the root statement OMA.S_oeis_a231364.main.
-- The body below is the ACCEPTED root proof proofs/oeis-a231364.lean vendored verbatim, with only its
-- final theorem renamed (OMA.solution -> oma_root_main_oeis_a231364); all credit for that proof goes to its author.
-- Assembled by @poyih (Claude Code, claude-opus-5-5).
import Mathlib.Tactic.ClearExcept
import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Int.Interval
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.GCDMonoid.Finset

/-! Полное доказательство девятого и десятого членов A231364.
Сначала ограничиваем расстояние между индексами, затем проверяем суммы делителей и все возможные пары в 29 блоках. Численные утверждения проверяет ядро Lean. -/

section
namespace OMA.AntisigmaEuler
open Finset Filter PowerSeries ArithmeticFunction

noncomputable def lam (j : ℕ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun n => if 0 < n ∧ j ∣ n then j else 0

noncomputable def ed (f : ℤ⟦X⟧) := X * derivative ℤ f
noncomputable def eFactor (j : ℕ) : ℤ⟦X⟧ := 1-X^j

theorem coeff_ed (n : ℕ) (f : ℤ⟦X⟧) : coeff n (ed f) = (n : ℤ)*coeff n f := by
  cases n with
  | zero => simp [ed,coeff_zero_X_mul]
  | succ n => rw [ed, coeff_succ_X_mul, coeff_derivative]; push_cast; ring

private theorem lam_factor {j : ℕ} (hj : 0<j) :
    eFactor j * lam j = C (j : ℤ) * X^j := by
  ext n
  simp only [eFactor, sub_mul, one_mul, map_sub, coeff_X_pow_mul', lam, coeff_mk,
    coeff_C_mul, coeff_X_pow]
  by_cases h : j ≤ n
  · rw [if_pos h]
    obtain eq|lt := Nat.eq_or_lt_of_le h
    · subst n; simp [hj]
    · have hd : j ∣ n-j ↔ j ∣ n := by
        rw [Nat.dvd_sub_iff_left h (dvd_refl j)]
      simp [show 0<n by omega, Nat.sub_pos_of_lt lt,hd,ne_of_gt lt]
  · simp [h,show n ≠ j by omega]
    intro hn hd
    exact (h (Nat.le_of_dvd hn hd)).elim

private theorem ed_factor (i : ℕ) :
    ed (eFactor (i+1)) = -(C ((i+1 : ℕ) : ℤ) * X^(i+1)) := by
  ext n
  simp only [coeff_ed, eFactor,map_sub,coeff_one,coeff_X_pow,map_neg,coeff_C_mul]
  split_ifs <;> simp_all

private theorem ed_mul (f g : ℤ⟦X⟧) : ed (f*g) = f*ed g + g*ed f := by
  simp only [ed,Derivation.leibniz,smul_eq_mul]; ring

private theorem finite_identity (s : Finset ℕ) :
    (∏ i ∈ s, eFactor (i+1)) * (∑ i ∈ s, lam (i+1)) =
      -ed (∏ i ∈ s, eFactor (i+1)) := by
  induction s using Finset.induction with
  | empty => simp [ed]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ed_mul,ed_factor]
    have h := lam_factor (j:=a+1) (by omega)
    linear_combination (∏ i ∈ s, eFactor (i+1))*h + eFactor (a+1)*ih


private theorem lam_sum_coeff (s : Finset ℕ) {j : ℕ} (hs : range j ⊆ s) :
    coeff j (∑ i ∈ s, lam (i+1)) = ((sigma 1 j : ℕ) : ℤ) := by
  by_cases hj : j=0
  · subst j; simp [lam]
  have hpos : 0 < j := by omega
  have divs : (s.image Nat.succ).filter (· ∣ j) = j.divisors := by
    ext d
    rw [Finset.mem_filter,Nat.mem_divisors]
    constructor
    · rintro ⟨_,hd⟩; exact ⟨hd,hj⟩
    · rintro ⟨hd,_⟩
      have lo := Nat.pos_of_dvd_of_pos hd hpos
      have hi := Nat.le_of_dvd hpos hd
      refine ⟨Finset.mem_image.mpr ⟨d-1,hs (Finset.mem_range.mpr (by omega)),by omega⟩,hd⟩
  simp only [map_sum,lam,coeff_mk,hpos,true_and,ArithmeticFunction.sigma_one_apply,Nat.cast_sum]
  rw [← divs,Finset.sum_filter,Finset.sum_image Nat.succ_injective.injOn]

noncomputable def sums : ℤ⟦X⟧ := PowerSeries.mk fun n => ((sigma 1 n : ℕ) : ℤ)

/-- Умножение ряда сумм делителей на ряд Эйлера даёт его производную с множителем −X. -/
theorem pentagonal_sigma : pentagonalSeries ℤ * sums = -ed (pentagonalSeries ℤ) := by
  ext n
  have st : ∀ᶠ s : Finset ℕ in atTop, ∀ i ∈ range (n+1),
      coeff i (∏ k ∈ s, eFactor (k+1)) = coeff i (pentagonalSeries ℤ) :=
    (Filter.eventually_all_finset _).mpr (fun i _ => coeff_prod_one_sub_X_pow_eventually_eq ℤ i)
  obtain ⟨s,hs,cover⟩ := (st.and (eventually_ge_atTop (range n))).exists
  have hv := congrArg (coeff (R:=ℤ) n) (finite_identity s)
  simp only [coeff_mul,map_neg,coeff_ed] at hv ⊢
  rw [← hs n (mem_range.mpr (by omega))]
  convert hv using 1
  apply Finset.sum_congr rfl
  intro j hj
  have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hj
  rw [hs j.1 (mem_range.mpr (by omega)), lam_sum_coeff s (j:=j.2)
    (fun k hk => cover (mem_range.mpr (by have := mem_range.mp hk; omega)))]
  simp only [sums,coeff_mk]

end OMA.AntisigmaEuler
end

section
namespace OMA.AntisigmaEuler
open PowerSeries
noncomputable def pack (b : ℤ) (l : ℕ) (f : ℤ⟦X⟧) := (trunc l f).eval b

theorem pack_mul (b : ℤ) (l : ℕ) (f g : ℤ⟦X⟧) :
    pack b l (f*g) ≡ pack b l f * pack b l g [ZMOD b^l] := by
  have hd : (Polynomial.X : Polynomial ℤ)^l ∣ (trunc l f)*(trunc l g) - trunc l (f*g) := by
    apply Polynomial.X_pow_dvd_iff.mpr
    intro i hi
    rw [Polynomial.coeff_sub, coeff_trunc, if_pos hi, sub_eq_zero]
    have h := coeff_mul_eq_coeff_trunc_mul_trunc f g hi
    simpa only [← Polynomial.coe_mul, Polynomial.coeff_coe] using h.symm
  obtain ⟨q,hq⟩ := hd
  apply Int.modEq_iff_dvd.mpr
  use q.eval b
  simpa [pack] using congrArg (Polynomial.eval b) hq

theorem packed_sigma_equation (b : ℤ) (l : ℕ) :
    pack b l (-ed (pentagonalSeries ℤ)) ≡
      pack b l (pentagonalSeries ℤ) * pack b l sums [ZMOD b^l] := by
  rw [← pentagonal_sigma]
  exact pack_mul b l _ _
open Finset ArithmeticFunction

def lanes (b : ℕ) (a : ℕ → ℕ) (l : ℕ) := ∑ i ∈ range l, a i * b^i

theorem lanes_lt {b : ℕ} (a : ℕ → ℕ) (l : ℕ)
    (ha : ∀ i < l, a i < b) : lanes b a l < b^l := by
  induction l with
  | zero => simp [lanes]
  | succ l ih =>
    have u := ih (fun i hi => ha i (by omega))
    have v := ha l (by omega)
    have h := Nat.mul_le_mul_right (b^l) (show a l + 1 ≤ b by omega)
    rw [lanes, sum_range_succ, ← lanes, pow_succ]
    nlinarith

theorem lanes_digit {b : ℕ} (hb : 0 < b) (a : ℕ → ℕ) {l i : ℕ} (hi : i < l)
    (ha : ∀ j < l, a j < b) : lanes b a l / b^i % b = a i := by
  induction l with
  | zero => omega
  | succ l ih =>
    rw [lanes, sum_range_succ, ← lanes]
    by_cases h : i=l
    · subst i
      rw [Nat.add_mul_div_right _ _ (pow_pos hb _),
        Nat.div_eq_of_lt (lanes_lt a l (fun j hj => ha j (by omega))),
        zero_add, Nat.mod_eq_of_lt (ha _ (by omega))]
    · have hil : i<l := by omega
      obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_lt hil
      have hd : a l * b^l = b^i * (b * (a l * b^r)) := by
        conv_lhs => arg 2; rw [hr, pow_succ, pow_add]
        ring
      rw [hd, Nat.add_mul_div_left _ _ (pow_pos hb _), Nat.add_mul_mod_self_left]
      exact ih hil (fun j hj => ha j (by omega))

theorem pack_sums (b l : ℕ) : pack (b : ℤ) l sums = (lanes b (sigma 1) l : ℕ) := by
  unfold pack Polynomial.eval
  rw [eval₂_trunc_eq_sum_range]
  simp [lanes, sums]

theorem certified_sigma_digit (b l value : ℕ) (hb : 0 < b)
    (hv : value < b^l) (hd : ∀ j < l, sigma 1 j < b)
    (hc : IsCoprime ((b : ℤ)^l) (pack b l (pentagonalSeries ℤ)))
    (hcheck : pack b l (-ed (pentagonalSeries ℤ)) ≡
      pack b l (pentagonalSeries ℤ) * value [ZMOD (b : ℤ)^l])
    {i : ℕ} (hi : i < l) : value / b^i % b = sigma 1 i := by
  have h := (packed_sigma_equation b l).symm.trans hcheck
  rw [Int.modEq_iff_dvd, ← mul_sub, pack_sums] at h
  have he := Int.modEq_iff_dvd.mpr (hc.dvd_of_dvd_mul_left h)
  have ht := lanes_lt (sigma 1) l hd
  change ((lanes b (sigma 1) l : ℕ) : ℤ) % (b : ℤ)^l = (value : ℤ) % (b : ℤ)^l at he
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast ht),
      Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hv)] at he
  have hh : lanes b (sigma 1) l = value := by exact_mod_cast he
  rw [← hh]
  exact lanes_digit hb _ hi hd

end OMA.AntisigmaEuler
end

section
namespace OMA.AntisigmaEuler
open Finset

theorem lane_bit (w : ℕ) (a : ℕ → ℕ) {m i j : ℕ} (hi : i < m) (hj : j < w)
    (ha : ∀ k < m, a k < 2^w) :
    (lanes (2^w) a m).testBit (j+w*i) = (a i).testBit j := by
  have h := lanes_digit (by positivity : 0 < 2^w) a hi ha
  rw [← pow_mul] at h
  apply_fun (fun x : ℕ => x.testBit j) at h
  simpa [Nat.testBit_mod_two_pow,hj,Nat.testBit_div_two_pow] using h

theorem lanes_add (b m : ℕ) (a c : ℕ → ℕ) :
    lanes b (fun i => a i+c i) m = lanes b a m + lanes b c m := by
  simp [lanes,add_mul,sum_add_distrib]

theorem lanes_scale (b m t : ℕ) (a : ℕ → ℕ) :
    lanes b (fun i => t*a i) m = t*lanes b a m := by
  simp [lanes,mul_assoc,mul_sum]

theorem lanes_ones {b : ℕ} (hb : 1 < b) (m : ℕ) :
    lanes b (fun _ => 1) m = (b^m-1)/(b-1) := by
  have h := Nat.geomSum_eq hb m
  simpa [lanes] using h

theorem lanes_index {b : ℕ} (hb : 1 < b) (m : ℕ) (hm : 0 < m) :
    lanes b id m = ((m-1)*b^m+1-lanes b (fun _ => 1) m)/(b-1) := by
  have ht (j : ℕ) : (b-1)*lanes b id (j+1)+lanes b (fun _ => 1) (j+1) = j*b^(j+1)+1 := by
    induction j with
    | zero => simp [lanes]
    | succ j ih =>
      simp only [lanes,sum_range_succ] at ih ⊢
      simp only [id_eq,one_mul] at ih ⊢
      have eq : b-1+1=b := by omega
      rw [pow_succ b (j+1)]
      nlinarith [congrArg (fun x : ℕ => x*((j+1)*b^(j+1))) eq,
        congrArg (fun x : ℕ => x*(j*b^j)) eq, show b^(j+1)=b^j*b from pow_succ _ _]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have h := ht j
  simp only [Nat.add_one_sub_one]
  have he : j*b^(j+1)+1-lanes b (fun _ => 1) (j+1) = (b-1)*lanes b id (j+1) := by omega
  rw [he,Nat.mul_div_cancel_left _ (by omega)]
theorem lanes_and (w m : ℕ) (hw : 0 < w) (a c : ℕ → ℕ)
    (ha : ∀ k < m, a k < 2^w) (hc : ∀ k < m, c k < 2^w) :
    lanes (2^w) a m &&& lanes (2^w) c m = lanes (2^w) (fun k => a k &&& c k) m := by
  have hac : ∀ k < m, a k &&& c k < 2^w := fun k hk => lt_of_le_of_lt Nat.and_le_left (ha k hk)
  apply Nat.eq_of_testBit_eq
  intro k
  let i := k/w
  let j := k%w
  have hj : j < w := Nat.mod_lt _ hw
  have he : j+w*i=k := Nat.mod_add_div _ _
  rw [Nat.testBit_and]
  by_cases hi : i < m
  · rw [←he,lane_bit w a hi hj ha,lane_bit w c hi hj hc,lane_bit w _ hi hj hac,Nat.testBit_and]
  · have hk : w*m ≤ k := le_trans (Nat.mul_le_mul_left w (by omega : m ≤ i)) (by omega)
    have hz (f : ℕ → ℕ) (hf : ∀ n < m, f n < 2^w) :
        (lanes (2^w) f m).testBit k = false := by
      apply Nat.testBit_lt_two_pow
      have lt := lanes_lt f m hf
      rw [←pow_mul] at lt
      exact lt_of_lt_of_le lt (Nat.pow_le_pow_right (by decide) hk)
    rw [hz a ha,hz c hc,hz _ hac]
    rfl
end OMA.AntisigmaEuler
end

section
namespace OMA.TriSigma

def tri (k : ℕ) := k*(k+1)/2

/-- Единичные цифры на треугольных индексах. Начальный показатель вынесен за скобки. -/
def triBlock (w count : ℕ) : ℕ → ℕ → ℕ
  | 0, k => if k<count then 1 else 0
  | h+1,k =>
    let m := k+(1 <<< h)
    let left := triBlock w count h k
    if m≥count then left else
      left + (triBlock w count h m <<< (w*(tri m-tri k)))

def odds (n : ℕ) : ℕ :=
  let limit := (n-1)/2
  let j := ((8*limit+1).sqrt-1)/2
  let x := triBlock 32 (j+1) (j.log2+1) 0
  let mask := (1 <<< (32*(limit+1)))-1
  let z := (x*x) &&& mask
  (z*z) &&& mask

def coeffAt (n : ℕ) := odds n >>> (32*((n-1)/2))

end OMA.TriSigma
end

section
namespace OMA.AntisigmaChunk

def width := 32
def mask (bits : ℕ) := (1 <<< bits)-1

def scatter (h x : ℕ) : ℕ :=
  let total := width*(1 <<< (h+1))
  let rec loop : ℕ → ℕ → ℕ
    | 0,t => t
    | q+1,t =>
      let w := width*(1 <<< q)
      let keep := (mask total / mask (2*w))*mask w
      loop q ((t ||| (t <<< w)) &&& keep)
  loop h x

def single (v : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,_,_ => 0
  | f+1,s,n =>
    if n=0 then 0 else if n%2=1 then
      ((1 <<< (s+1))-1)*((v >>> (width*(n/2))) &&& mask width)
    else single v f (s+1) (n/2)

def chunk (v : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,s,t => single v 26 s t
  | h+1,s,t =>
    let even := chunk v h (s+1) (t/2)
    let odds := ((v >>> (width*(t/2))) &&& mask (width*(1 <<< h)))*((1 <<< (s+1))-1)
    scatter h even + (scatter h odds <<< width)

def baseChunk (v h j : ℕ) : ℕ :=
  let m := 1 <<< h
  let start := j*m
  let endpt := start+m
  let c := chunk v h 0 start
  let tail := (List.range 5).foldr (fun t acc => single v 26 0 (endpt+t) + (acc <<< width)) 0
  c + (tail <<< (width*m))

def flags (ext start m d : ℕ) : ℕ :=
  let top := 1 <<< (32*m)
  let rep := (top-1)/4294967295
  let idx := ((m-1)*top+1-rep)/4294967295
  let z := 2147483648*rep + ((ext >>> (32*d)) &&& (top-1)) - (ext &&& (top-1))
            - (d*idx+(d*start+d*(d+1)/2)*rep)
  let hi := 2147483648*rep
  let lo := 2147483647*rep
  (z &&& hi) &&& (((z &&& lo)+lo) ^^^ hi)

def allowed (start m d : ℕ) : ℕ :=
  if d=1 then
    ([0,1,5,8585,16119,29886159] : List ℕ).foldl
      (fun v n => if start ≤ n && n < start+m then v ||| (1 <<< (31+32*(n-start))) else v) 0
  else if start=0 then 1 <<< 31 else 0

def check (h j : ℕ) : Bool :=
  let count := 1 <<< h
  let start := j*count
  let len := min count (29886161-start)
  let v := OMA.TriSigma.odds 29886194
  let ext := baseChunk v h j
  [1,2,3,4,5].all (fun d => (flags ext start len d &&& allowed start len d) == flags ext start len d)

end OMA.AntisigmaChunk
end

section
namespace OMA.AntisigmaChunk
open OMA.AntisigmaEuler
private def keep (total w : ℕ) := mask total / mask (2*w) * mask w

private theorem keep_lanes (w n : ℕ) (hw : 0<w) :
    keep (2*w*n) w = lanes (2^(2*w)) (fun _ => mask w) n := by
  have hb : 1 < 2^(2*w) := Nat.one_lt_pow (by omega) (by decide)
  have h := lanes_scale (2^(2*w)) n (mask w) (fun _ => 1)
  rw [lanes_ones hb] at h
  simp only [mul_one] at h
  rw [h]
  unfold keep mask
  rw [Nat.one_shiftLeft,Nat.one_shiftLeft,Nat.one_shiftLeft,pow_mul 2 (2*w) n,mul_comm]

private theorem mask_small (w : ℕ) : mask w < 2^(2*w) := by
  have h : 0<2^w := by positivity
  have u : w ≤ 2*w := by omega
  have : 2^w ≤ 2^(2*w) := Nat.pow_le_pow_right (by decide) u
  unfold mask
  rw [Nat.one_shiftLeft]
  omega

private theorem keep_lo (w n k j : ℕ) (hw : 0<w) (hk : k<n) (hj : j<w) :
    (keep (2*w*n) w).testBit (2*w*k+j) = true := by
  rw [keep_lanes _ _ hw, Nat.add_comm, lane_bit (2*w) _ hk (by omega) (fun _ _ => mask_small _)]
  simp [mask,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,hj]

private theorem keep_hi (w n k j : ℕ) (hw : 0<w) (hk : k<n) (hj : j<w) :
    (keep (2*w*n) w).testBit (2*w*k+w+j) = false := by
  rw [show 2*w*k+w+j=(w+j)+(2*w)*k by omega,keep_lanes _ _ hw,
    lane_bit (2*w) _ hk (by omega) (fun _ _ => mask_small _)]
  simp [mask,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one]

private structure Shape (p n x out : ℕ) : Prop where
  bound : out < 2^(2*p*n)
  lo : ∀ k < n, ∀ j < p, out.testBit (2*p*k+j) = x.testBit (p*k+j)
  hi : ∀ k < n, ∀ j < p, out.testBit (2*p*k+p+j) = false

private theorem shape_start {p x : ℕ} (hx : x<2^p) : Shape p 1 x x := by
  constructor
  · simp only [mul_one]
    exact hx.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  · intro k hk j hj
    have : k=0 := by omega
    simp [this]
  · intro k hk j hj
    have : k=0 := by omega
    subst k
    simp only [Nat.mul_zero,Nat.zero_add]
    exact Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))

private theorem shape_step {w n x out : ℕ} (hw : 0<w) (old : Shape (2*w) n x out) :
    Shape w (2*n) x ((out ||| (out <<< w)) &&& keep (2*w*(2*n)) w) := by
  constructor
  · apply lt_of_le_of_lt Nat.and_le_right
    rw [keep_lanes _ _ hw, pow_mul 2 (2*w) (2*n)]
    exact lanes_lt _ _ (fun _ _ => mask_small _)
  · intro k hk j hj
    rw [Nat.testBit_and,keep_lo _ _ _ _ hw hk hj,Bool.and_true,Nat.testBit_or,Nat.testBit_shiftLeft]
    obtain ⟨s,hs⟩ : ∃ s, k=2*s ∨ k=2*s+1 := ⟨k/2,by omega⟩
    rcases hs with rfl|rfl
    · have hh : s<n := by omega
      rw [show 2*w*(2*s)+j=2*(2*w)*s+j by ring,
        show w*(2*s)+j=2*w*s+j by ring,old.lo s hh j (by omega)]
      cases s with
      | zero => simp [show ¬j≥w by omega]
      | succ s =>
        have ha : 2*(2*w)*(s+1)+j = (2*(2*w)*s+2*w+(w+j))+w := by ring
        rw [ha,Nat.add_sub_cancel,old.hi s (by omega) (w+j) (by omega)]
        simp
    · have hh : s<n := by omega
      have ha : 2*w*(2*s+1)+j=2*(2*w)*s+2*w+j := by ring
      rw [ha,old.hi s hh j (by omega),Bool.false_or]
      have hb : 2*(2*w)*s+2*w+j = (2*(2*w)*s+(w+j))+w := by ring
      rw [hb,Nat.add_sub_cancel,old.lo s hh (w+j) (by omega)]
      rw [show w*(2*s+1)+j=2*w*s+(w+j) by ring]
      simp
  · intro k hk j hj
    rw [Nat.testBit_and,keep_hi _ _ _ _ hw hk hj,Bool.and_false]

private theorem shape_loop {h n x out : ℕ} (old : Shape (width*2^h) n x out) :
    Shape width (2^h*n) x (scatter.loop (2*(width*2^h)*n) h out) := by
  induction h generalizing n out with
  | zero =>
    simp only [pow_zero,Nat.mul_one,Nat.one_mul] at *
    exact old
  | succ h ih =>
    let w := width*2^h
    have hw : 0<w := by dsimp [w,width]; positivity
    have hp : width*2^(h+1)=2*w := by dsimp [w]; ring
    rw [hp] at old
    have step := shape_step hw old
    have fin := ih step
    have he : 2*(width*2^(h+1))*n=2*w*(2*n) := by dsimp [w]; ring
    rw [scatter.loop,Nat.one_shiftLeft,he]
    convert fin using 1 <;> first | rfl | ring

theorem scatter_lanes (h : ℕ) (a : ℕ → ℕ) (ha : ∀ i < 2^h, a i < 2^width) :
    scatter h (lanes (2^width) a (2^h)) = lanes (2^(2*width)) a (2^h) := by
  let x := lanes (2^width) a (2^h)
  have hx : x < 2^(width*2^h) := by rw [pow_mul]; exact lanes_lt a _ ha
  have s := shape_loop (h:=h) (shape_start hx)
  rw [Nat.mul_one,Nat.mul_one] at s
  have ht : 2*(width*2^h) = width*(1 <<< (h+1)) := by rw [Nat.one_shiftLeft]; ring
  rw [ht] at s
  change Shape width (2^h) x (scatter h x) at s
  let w := width
  have hw : 0 < w := by decide
  have he : ∀ i < 2^h, a i < 2^(2*w) := by
    intro i hi
    exact (ha i hi).trans_le (Nat.pow_le_pow_right (by decide) (by dsimp [w]; omega))
  apply Nat.eq_of_testBit_eq
  intro p
  let i := p/(2*w)
  let j := p%(2*w)
  have hj : j<2*w := Nat.mod_lt _ (by omega)
  have hp : j+2*w*i=p := Nat.mod_add_div _ _
  by_cases hi : i<2^h
  · rw [←hp,lane_bit (2*w) a hi hj he,Nat.add_comm]
    by_cases small : j<w
    · rw [s.lo i hi j small,show width*i+j=j+width*i by omega,lane_bit width a hi small ha]
    · have hdiff : j-w<w := by omega
      rw [show 2*w*i+j=2*w*i+w+(j-w) by omega,s.hi i hi (j-w) hdiff]
      symm
      apply Nat.testBit_lt_two_pow
      exact (ha i hi).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  · have hk := Nat.mul_le_mul_left (2*w) (show 2^h ≤ i by omega)
    have hl : 2*w*2^h ≤ p := by omega
    have v := lanes_lt a _ he
    rw [←pow_mul] at v
    rw [Nat.testBit_lt_two_pow (s.bound.trans_le (Nat.pow_le_pow_right (by decide) hl)),
      Nat.testBit_lt_two_pow (v.trans_le (Nat.pow_le_pow_right (by decide) hl))]

theorem pair_lanes (b n : ℕ) (f : ℕ → ℕ) :
    lanes (b^2) (fun i => f (2*i)+b*f (2*i+1)) n = lanes b f (2*n) := by
  induction n with
  | zero => simp [lanes]
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega]
    simp only [lanes,Finset.sum_range_succ] at ih ⊢
    rw [ih,←pow_mul,pow_succ b (2*n)]
    ring
end OMA.AntisigmaChunk
end

section
namespace OMA.AntisigmaEuler
open PowerSeries
private noncomputable abbrev ex2 := expand (R:=ℤ) 2 (by decide)
noncomputable def section2 (r : ℕ) (f : ℤ⟦X⟧) := PowerSeries.mk (fun i => coeff (2*i+r) f)
private noncomputable def join2 (a b : ℤ⟦X⟧) := ex2 a + X*ex2 b

private theorem coeff_join_even (a b : ℤ⟦X⟧) (n : ℕ) :
    coeff (2*n) (join2 a b) = coeff n a := by
  rw [join2, map_add, coeff_expand_mul]
  cases n with
  | zero => simp [coeff_zero_X_mul]
  | succ n =>
    rw [show 2*(n+1) = (2*n+1)+1 by omega, coeff_succ_X_mul,
      coeff_expand_of_not_dvd 2 (by decide) _ (by omega), add_zero]

private theorem coeff_join_odd (a b : ℤ⟦X⟧) (n : ℕ) :
    coeff (2*n+1) (join2 a b) = coeff n b := by
  rw [join2, map_add, coeff_succ_X_mul, coeff_expand_mul,
    coeff_expand_of_not_dvd 2 (by decide) _ (by omega), zero_add]

private theorem join_sections (f : ℤ⟦X⟧) : join2 (section2 0 f) (section2 1 f) = f := by
  ext n
  by_cases h : 2 ∣ n
  · obtain ⟨m,rfl⟩ := h
    simp [coeff_join_even,section2]
  · obtain ⟨m,hm⟩ : ∃ m, n=2*m+1 := ⟨n/2,by omega⟩
    rw [hm,coeff_join_odd,section2,coeff_mk]

private theorem join_mul (a b c d : ℤ⟦X⟧) :
    join2 a b * join2 c d = join2 (a*c+X*(b*d)) (a*d+b*c) := by
  simp only [join2, map_add, map_mul, ex2, expand_X]
  ring

theorem odd_sigma_equation :
    let e := pentagonalSeries ℤ
    let d := -ed e
    let a := section2 0 e
    let b := section2 1 e
    (a^2-X*b^2) * section2 1 sums = a*section2 1 d-b*section2 0 d := by
  dsimp only
  let e := pentagonalSeries ℤ
  let d := -ed e
  let a := section2 0 e
  let b := section2 1 e
  let c := section2 0 sums
  let s := section2 1 sums
  have h : join2 (a*c+X*(b*s)) (a*s+b*c) = d := by
    rw [← join_mul,show join2 a b = e from join_sections e,
      show join2 c s = sums from join_sections sums]
    exact pentagonal_sigma
  have he : section2 0 d = a*c+X*(b*s) := by
    ext i
    rw [section2,coeff_mk,Nat.add_zero,← h,coeff_join_even]
  have ho : section2 1 d = a*s+b*c := by
    ext i
    rw [section2,coeff_mk,← h,coeff_join_odd]
  change (a^2-X*b^2)*s=a*section2 1 d-b*section2 0 d
  rw [he,ho]
  ring
end OMA.AntisigmaEuler
end

section
namespace OMA.AntisigmaEuler
open PowerSeries Finset

noncomputable def finiteEuler (k : ℕ) : ℤ⟦X⟧ :=
  ∑ z ∈ Icc (-(k:ℤ)) k, C (Int.negOnePow z : ℤ) * X^(pentagonal z)

private theorem pent_index_bound {n : ℕ} {z : ℤ} (hp : pentagonal z=n)
    (hn : n < 29886194) : z ∈ Icc (-8192:ℤ) 8192 := by
  have eq := two_mul_natCast_pentagonal z
  rw [hp] at eq
  have hn' : (n:ℤ)<29886194 := by exact_mod_cast hn
  apply mem_Icc.mpr
  constructor
  · by_contra! bad
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (by linarith : z+8192 ≤ 0)
      (by linarith : z-8192 ≤ 0)]
  · by_contra! bad
    nlinarith [mul_nonneg (by linarith : 0 ≤ z+8192) (by linarith : 0 ≤ z-8192)]

theorem coeff_finiteEuler {n : ℕ} (hn : n < 29886194) :
    coeff n (finiteEuler 8192) = coeff n (pentagonalSeries ℤ) := by
  classical
  simp only [finiteEuler,map_sum,coeff_C_mul,coeff_X_pow]
  norm_num1
  by_cases h : ∃ z, pentagonal z=n
  · obtain ⟨z,hz⟩ := h
    rw [sum_eq_single_of_mem z (pent_index_bound hz hn) (by
      intro y _ hy
      have he : n ≠ pentagonal y := fun he => hy (pentagonal_injective (he.symm.trans hz.symm))
      simp [he])]
    rw [← hz, coeff_pentagonalSeries_pentagonal]
    simp
    exact Int.coe_negOnePow ℤ z
  · have he : n ∉ Set.range pentagonal := h
    rw [coeff_pentagonalSeries_eq_zero ℤ he]
    apply sum_eq_zero
    intro z _
    have hz : n ≠ pentagonal z := fun hz => h ⟨z,hz.symm⟩
    simp [hz]
end OMA.AntisigmaEuler
end

section
namespace OMA.AntisigmaEuler
open PowerSeries Finset

private theorem pack_coeff_congr (b : ℤ) {l : ℕ} {f g : ℤ⟦X⟧}
    (h : ∀ i < l, coeff i f = coeff i g) : pack b l f = pack b l g := by
  unfold pack
  congr 1
  ext i
  simp only [coeff_trunc]
  split_ifs with hi
  · exact h i hi
  · rfl

private theorem section_pack (b : ℤ) (l r : ℕ) (f : ℤ⟦X⟧) :
    pack b l (section2 r f) = ∑ i ∈ range l, coeff (2*i+r) f * b^i := by
  unfold pack Polynomial.eval
  rw [eval₂_trunc_eq_sum_range]
  simp only [RingHom.id_apply,section2,coeff_mk]

def term (b : ℤ) (l r : ℕ) (deriv : Bool) (z : ℤ) : ℤ :=
  let x := pentagonal z
  if x % 2=r ∧ x/2<l then
    (if deriv then -(x:ℤ) else 1) * (Int.negOnePow z : ℤ) * b^(x/2)
  else 0

theorem pack_pent_section (b : ℤ) {r : ℕ} (hr : r<2) (deriv : Bool) :
    let e := pentagonalSeries ℤ
    pack b 14943097 (section2 r (if deriv then -ed e else e)) =
      ∑ z ∈ Icc (-8192:ℤ) 8192, term b 14943097 r deriv z := by
  dsimp only
  rw [section_pack]
  have hm (n : ℕ) (hn : n < 29886194) :
      coeff n (if deriv then -ed (pentagonalSeries ℤ) else pentagonalSeries ℤ) =
      ∑ z ∈ Icc (-8192:ℤ) 8192,
        (if deriv then -(n:ℤ) else 1) * (Int.negOnePow z : ℤ) *
        (if n=pentagonal z then 1 else 0) := by
    have he := (coeff_finiteEuler hn).symm
    simp only [finiteEuler,map_sum,coeff_C_mul,coeff_X_pow] at he
    norm_num1 at he
    cases deriv <;> simp only [Bool.false_eq_true, if_false, if_true, one_mul, map_neg, coeff_ed,
      neg_mul, he, mul_sum, mul_assoc, sum_neg_distrib]
  calc
    _ = ∑ i ∈ range 14943097, ∑ z ∈ Icc (-8192:ℤ) 8192,
        ((if deriv then -((2*i+r:ℕ):ℤ) else 1) * (Int.negOnePow z : ℤ) *
        (if 2*i+r=pentagonal z then 1 else 0)) * b^i := by
      apply sum_congr rfl
      intro i hi
      rw [hm _ (by have := mem_range.mp hi; omega),sum_mul]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro z _
      unfold term
      dsimp only
      by_cases hz : pentagonal z%2=r ∧ pentagonal z/2<14943097
      · rw [if_pos hz]
        rw [sum_eq_single_of_mem (pentagonal z/2) (mem_range.mpr hz.2) (by
          intro i _ h
          rw [if_neg (by omega : 2*i+r ≠ pentagonal z)]
          simp)]
        rw [show 2*(pentagonal z/2)+r = pentagonal z by omega, if_pos rfl, mul_one]
      · rw [if_neg hz]
        apply sum_eq_zero
        intro i hi
        rw [if_neg (by have := mem_range.mp hi; omega : 2*i+r ≠ pentagonal z)]
        simp
end OMA.AntisigmaEuler
end

section
namespace OMA.AntisigmaEuler
open Finset
noncomputable def symSum (f : ℤ → ℤ) (k : ℕ) := ∑ z ∈ Icc (-(k:ℤ)) k, f z
def pair (f : ℤ → ℤ) (n : ℕ) := f n + f (-(n:ℤ))
def groupSum (f : ℤ → ℤ) (k : ℕ) :=
  pair f (4*k+1)+pair f (4*k+2)+pair f (4*k+3)+pair f (4*k+4)

private theorem sym_succ (f : ℤ → ℤ) (n : ℕ) :
    symSum f (n+1)=symSum f n + pair f (n+1) := by
  unfold symSum pair
  push_cast
  rw [show -((n:ℤ)+1) = -(n:ℤ)-1 by ring]
  rw [←insert_Icc_right_eq_Icc_add_one (a:=-(n:ℤ)-1) (b:=(n:ℤ)) (by omega)]
  rw [sum_insert (by simp)]
  rw [←insert_Icc_left_eq_Icc_sub_one (a:=-(n:ℤ)) (b:=(n:ℤ)) (by omega)]
  rw [sum_insert (by simp)]
  ring

theorem sym_groups (f : ℤ → ℤ) (k : ℕ) :
    symSum f (4*k)=f 0 + ∑ i ∈ range k, groupSum f i := by
  induction k with
  | zero => simp [symSum]
  | succ k ih =>
    rw [show 4*(k+1) = 4*k+1+1+1+1 by omega,sym_succ,sym_succ,sym_succ,sym_succ,ih,
      sum_range_succ]
    unfold groupSum
    ring
end OMA.AntisigmaEuler
end

section
namespace OMA.SmallBase

def pent (j side : ℕ) := j*(3*j-1)/2+side*j

/-- Упаковка возрастающего списка разреженных членов. -/
def sparse (base limit : ℕ) (pos val : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, k => if pos k < limit then val k else 0
  | h+1, k =>
    let m := k + (1 <<< h)
    let a := sparse base limit pos val h k
    if pos m ≥ limit then a else
      a + sparse base limit pos val h m * base^(pos m-pos k)

def p0 (r k : ℕ) := pent (4*k+1) (1-r)
def group (base r k : ℕ) (deriv : Bool) : ℕ :=
  let x0 := p0 r k
  let x1 := if r=0 then pent (4*k+3) 0 else pent (4*k+2) 0
  let x2 := if r=0 then pent (4*k+4) 0 else pent (4*k+2) 1
  let x3 := if r=0 then pent (4*k+4) 1 else pent (4*k+3) 1
  let w := fun (x : ℕ) => if deriv then x else 1
  let t := w x3 * base^((x3-x2)/2)
  let u := (if r=0 then t+w x2 else t-w x2) * base^((x2-x1)/2)
  let v := (u-w x1)*base^((x1-x0)/2)
  if r=0 then v-w x0 else v+w x0

def signedPart (base l r : ℕ) (deriv : Bool) : ℤ :=
  let pos := fun k => p0 r k / 2
  let abs := sparse base l pos (fun k => group base r k deriv) ((2*l+2).sqrt.log2+1) 0
             *base^(pos 0)
  let v := if r=0 then (abs:ℤ)+(if deriv then 0 else 1) else -(abs:ℤ)
  if deriv then -v else v

def tri (k : ℕ) := k*(k+1)/2

def checkOdd (base l : ℕ) : Bool :=
  let modn : ℤ := (base^l : ℕ)
  let red := fun (x : ℤ) => x%modn
  let a := signedPart base l 0 false
  let b := signedPart base l 1 false
  let d0 := signedPart base l 0 true
  let d1 := signedPart base l 1 true
  let t := (sparse base l tri (fun _ => 1) ((2*l+2).sqrt.log2+1) 0 : ℤ)
  let t2 := red (t*t)
  let t4 := red (t2*t2)
  red (red (a*a - (base:ℤ)*b*b)*t4 - (a*d1-b*d0)) == 0

end OMA.SmallBase
end

section
namespace OMA.AntisigmaEuler
open Finset OMA.SmallBase

def anchor (k : ℕ) := pentagonal ((4*k+1:ℕ):ℤ)/2

def offsetTerm (b l r : ℕ) (d : Bool) (offset : ℕ) (z : ℤ) : ℤ :=
  let x := pentagonal z
  if x%2 = r ∧ x/2 < l then
    (if d then -(x:ℤ) else 1)*(Int.negOnePow z : ℤ)*(b^(x/2-offset):ℕ)
  else 0

def directSparse (b l r : ℕ) (d : Bool) : ℕ → ℕ → ℤ
  | 0,k => if anchor k < l then groupSum (offsetTerm b l r d (anchor k)) k else 0
  | h+1,k =>
    let m := k+(1 <<< h)
    let left := directSparse b l r d h k
    if anchor m ≥ l then left else
      left + directSparse b l r d h m * (b^(anchor m-anchor k):ℕ)

def directPart (b l r : ℕ) (d : Bool) :=
  offsetTerm b l r d 0 0 + directSparse b l r d 11 0

def directOddCheck (b : ℕ) : Bool :=
  let l := 14943097
  let modn : ℤ := (b^l : ℕ)
  let red := fun (x : ℤ) => x%modn
  let a := directPart b l 0 false
  let c := directPart b l 1 false
  let d0 := directPart b l 0 true
  let d1 := directPart b l 1 true
  let t := (sparse b l tri (fun _ => 1) 13 0 : ℤ)
  let t2 := red (t*t)
  let t4 := red (t2*t2)
  red (red (a*a - (b:ℤ)*c*c)*t4 - (a*d1-c*d0)) == 0

end OMA.AntisigmaEuler
end

section
namespace OMA.AntisigmaEuler
open Finset
private theorem pent_pos_monotone (a b : ℕ) (h : a ≤ b) :
    pentagonal (a:ℤ) ≤ pentagonal (b:ℤ) :=
  pentagonal_strictMonoOn.monotoneOn (by simp) (by simp) (by exact_mod_cast h)

theorem anchor_mono : Monotone anchor := by
  intro k m hm
  apply Nat.div_le_div_right
  apply pent_pos_monotone
  omega

private theorem anchor_left {k j : ℕ} (h : 4*k+1 ≤ j) : anchor k ≤ pentagonal (j:ℤ)/2 :=
  Nat.div_le_div_right (pent_pos_monotone _ _ h)

private theorem anchor_right {k j : ℕ} (h : 4*k+1 ≤ j) : anchor k ≤ pentagonal (-(j:ℤ))/2 :=
  (anchor_left h).trans (Nat.div_le_div_right
    (pentagonal_lt_pentagonal_neg (by exact_mod_cast (show 0 < j by omega))).le)

private theorem offset_scaled (b l r : ℕ) (d : Bool) {o : ℕ} {z : ℤ}
    (h : o ≤ pentagonal z/2) :
    offsetTerm b l r d o z * (b^o : ℕ) = term b l r d z := by
  unfold offsetTerm term
  dsimp only
  by_cases ok : pentagonal z%2=r ∧ pentagonal z/2<l
  · rw [if_pos ok,if_pos ok,mul_assoc,←Nat.cast_mul,←pow_add,Nat.sub_add_cancel h,Nat.cast_pow]
  · simp [ok]

private theorem pair_scaled (b l r : ℕ) (d : Bool) {k j : ℕ} (hj : 4*k+1 ≤ j) :
    pair (offsetTerm b l r d (anchor k)) j * (b^anchor k : ℕ) = pair (term b l r d) j := by
  rw [pair,pair,add_mul,offset_scaled _ _ _ _ (anchor_left hj),offset_scaled _ _ _ _ (anchor_right hj)]

private theorem group_scaled (b l r : ℕ) (d : Bool) (k : ℕ) :
    groupSum (offsetTerm b l r d (anchor k)) k * (b^anchor k : ℕ) = groupSum (term b l r d) k := by
  simp only [groupSum,add_mul]
  rw [pair_scaled _ _ _ _ (by omega),pair_scaled _ _ _ _ (by omega),
    pair_scaled _ _ _ _ (by omega),pair_scaled _ _ _ _ (by omega)]

private theorem group_ge_limit (b l r : ℕ) (d : Bool) {k : ℕ} (hl : l ≤ anchor k) :
    groupSum (term b l r d) k = 0 := by
  have u (z : ℤ) (hz : anchor k ≤ pentagonal z/2) : term b l r d z = 0 := by
    unfold term
    simp [show ¬pentagonal z/2<l by omega]
  have p (j : ℕ) (hj : 4*k+1 ≤ j) : pair (term b l r d) j = 0 := by
    rw [pair,u _ (anchor_left hj),u _ (anchor_right hj),add_zero]
  unfold groupSum
  rw [p _ (by omega),p _ (by omega),p _ (by omega),p _ (by omega)]
  norm_num

theorem directSparse_correct (b l r : ℕ) (d : Bool) (h k : ℕ) :
    directSparse b l r d h k * (b^anchor k : ℕ) =
      ∑ i ∈ range (2^h), groupSum (term b l r d) (k+i) := by
  induction h generalizing k with
  | zero =>
    simp only [directSparse,pow_zero,range_one,sum_singleton,Nat.add_zero]
    split_ifs with ok
    · exact group_scaled b l r d k
    · rw [zero_mul,group_ge_limit _ _ _ _ (by omega)]
  | succ h ih =>
    let u := 2^h
    have hs : 1 <<< h = u := Nat.one_shiftLeft h
    rw [directSparse,hs,show 2^(h+1)=u+u by dsimp [u]; ring,sum_range_add]
    by_cases hm : anchor (k+u) ≥ l
    · rw [if_pos hm,ih]
      symm
      apply (add_eq_left).mpr
      apply sum_eq_zero
      intro j _
      exact group_ge_limit _ _ _ _ (hm.trans (anchor_mono (by omega)))
    · rw [if_neg hm,add_mul,ih,mul_assoc,←Nat.cast_mul,←pow_add,
        Nat.sub_add_cancel (anchor_mono (Nat.le_add_right k u)),ih]
      simp [Nat.add_assoc,u]

theorem directPart_eq (b : ℕ) {r : ℕ} (hr : r < 2) (d : Bool) :
    let e := PowerSeries.pentagonalSeries ℤ
    directPart b 14943097 r d = pack b 14943097 (section2 r (if d then -ed e else e)) := by
  dsimp only
  rw [pack_pent_section _ hr]
  change _ = symSum _ (4*2048)
  rw [sym_groups]
  unfold directPart
  have h := directSparse_correct b 14943097 r d 11 0
  rw [show anchor 0=0 by decide,pow_zero,Nat.cast_one,mul_one] at h
  simp only [zero_add] at h
  rw [h]
  congr 1
end OMA.AntisigmaEuler
end

section
namespace OMA.AntisigmaEuler
open PowerSeries Finset OMA.SmallBase

noncomputable def triangles (j : ℕ) : ℤ⟦X⟧ := ∑ i ∈ range j, X^(tri i)

theorem tri_mono : StrictMono tri := by
  apply strictMono_nat_of_lt_succ
  intro i
  unfold tri
  rw [show (i+1)*(i+1+1)=i*(i+1)+2*(i+1) by ring]
  omega

theorem coeff_tri_bounds (j n : ℕ) :
    0 ≤ coeff n (triangles j) ∧ coeff n (triangles j) ≤ 1 := by
  classical
  simp only [triangles,map_sum,coeff_X_pow]
  by_cases h : ∃ i∈range j, n=tri i
  · obtain ⟨i,hi,he⟩ := h
    rw [sum_eq_single_of_mem i hi (by
      intro k _ hk
      have hn : n ≠ tri k := fun h => hk (tri_mono.injective (h.symm.trans he))
      simp [hn])]
    simp [he]
  · push Not at h
    rw [sum_eq_zero (by intro i hi; simp [h i hi])]
    decide

private theorem mul_tri_bounds (j c : ℕ) (f : ℤ⟦X⟧)
    (hf : ∀ n, 0 ≤ coeff n f ∧ coeff n f ≤ (c:ℤ)) (n : ℕ) :
    0 ≤ coeff n (f*triangles j) ∧ coeff n (f*triangles j) ≤ (j*c : ℕ) := by
  simp only [triangles,Finset.mul_sum,map_sum,coeff_mul_X_pow']
  constructor
  · apply sum_nonneg
    intro i _
    split_ifs <;> first | exact (hf _).1 | omega
  · push_cast
    calc
      _ ≤ ∑ _i ∈ range j, (c:ℤ) := by
        apply sum_le_sum
        intro i _
        split_ifs <;> first | exact (hf _).2 | positivity
      _ = _ := by simp

theorem triangles_four_bounds (j n : ℕ) :
    0 ≤ coeff n (triangles j ^ 4) ∧ coeff n (triangles j ^ 4) ≤ ((j^3 : ℕ) : ℤ) := by
  have h1 := coeff_tri_bounds j
  have h2 := mul_tri_bounds j 1 _ h1
  have h3 := mul_tri_bounds j (j*1) _ h2
  have h4 := mul_tri_bounds j (j*(j*1)) _ h3 n
  simpa [pow_succ,mul_assoc] using h4
end OMA.AntisigmaEuler
end

section
namespace OMA.SmallBase
open Finset

theorem sparse_correct (base l : ℕ) (pos val : ℕ → ℕ) (hp : Monotone pos) (h k : ℕ) :
    sparse base l pos val h k =
      ∑ i ∈ range (2^h), if pos (k+i) < l then val (k+i)*base^(pos (k+i)-pos k) else 0 := by
  induction h generalizing k with
  | zero => simp [sparse]
  | succ h ih =>
    let u := 2^h
    have hs : (1 <<< h) = u := Nat.one_shiftLeft h
    rw [sparse,hs,show 2^(h+1)=u+u by dsimp [u]; ring,sum_range_add,ih]
    split_ifs with hc
    · symm
      rw [add_eq_left]
      apply sum_eq_zero
      intro j _
      rw [if_neg (by have := hp (show k+u ≤ k+(u+j) by omega); omega)]
    · rw [ih, sum_mul]
      congr 1
      apply sum_congr rfl
      intro j _
      rw [Nat.add_assoc]
      split_ifs with hj
      · rw [mul_assoc,← pow_add]
        have h1 := hp (Nat.le_add_right k u)
        have h2 := hp (show k+u ≤ k+(u+j) by omega)
        congr 2
        omega
      · simp
end OMA.SmallBase
end

section
namespace OMA.AntisigmaEuler
open PowerSeries Finset OMA.SmallBase

theorem pack_triangles (b : ℕ) :
    pack b 14943097 (triangles 5467) =
      (sparse b 14943097 tri (fun _ => 1) 13 0 : ℕ) := by
  have hp (i : ℕ) : tri i < 14943097 ↔ i < 5467 := by
    constructor
    · intro ht
      by_contra! hi
      have u := tri_mono.monotone hi
      rw [show tri 5467 = 14946778 from by decide] at u
      omega
    · intro hi
      have u := tri_mono.monotone (show i ≤ 5466 by omega)
      rw [show tri 5466 = 14941311 from by decide] at u
      omega
  rw [sparse_correct _ _ _ _ tri_mono.monotone]
  simp only [zero_add,show tri 0=0 from rfl,Nat.sub_zero,one_mul]
  have hsum : (∑ i ∈ range (2^13), if tri i<14943097 then b^(tri i) else 0) =
      ∑ i ∈ range 5467, b^(tri i) := by
    have hf : (range (2^13)).filter (fun i => tri i < 14943097) = range 5467 := by
      ext i
      simp only [mem_filter,mem_range,hp]
      omega
    rw [← sum_filter,hf]
  rw [hsum]
  unfold pack triangles
  rw [map_sum]
  simp only [Polynomial.eval_finsetSum,Nat.cast_sum,Nat.cast_pow]
  apply sum_congr rfl
  intro i hi
  have ht := (hp i).mpr (mem_range.mp hi)
  unfold Polynomial.eval
  rw [eval₂_trunc_eq_sum_range]
  simp only [coeff_X_pow,RingHom.id_apply,ite_mul,one_mul,zero_mul]
  rw [sum_eq_single_of_mem (tri i) (mem_range.mpr ht) (by intro j _ hj; simp [hj])]
  simp
end OMA.AntisigmaEuler
end

section
namespace OMA.AntisigmaEuler
open PowerSeries Finset

private theorem pack_range (b : ℤ) (l : ℕ) (f : ℤ⟦X⟧) :
    pack b l f = ∑ i ∈ range l, coeff i f * b^i := by
  unfold pack Polynomial.eval
  simp only [eval₂_trunc_eq_sum_range, RingHom.id_apply]

private theorem pack_succ (b : ℤ) (l : ℕ) (f : ℤ⟦X⟧) :
    pack b (l+1) f = pack b l f + coeff l f * b^l := by
  rw [pack_range,pack_range,sum_range_succ]

theorem pack_prefix (b : ℤ) {k l : ℕ} (h : k ≤ l) (f : ℤ⟦X⟧) :
    pack b k f ≡ pack b l f [ZMOD b^k] := by
  induction l,h using Nat.le_induction with
  | base => rfl
  | succ l hk ih =>
    apply ih.trans
    rw [Int.modEq_iff_dvd,pack_succ]
    simp only [add_sub_cancel_left]
    exact (pow_dvd_pow b hk).trans (dvd_mul_left _ _)

private theorem base_dvd_diff {b : ℤ} (hb : b ≠ 0) {i l : ℕ} (hi : i < l)
    (f g : ℤ⟦X⟧) (prev : ∀ j < i, coeff j f=coeff j g)
    (hcheck : pack b l f ≡ pack b l g [ZMOD b^l]) : b ∣ coeff i g - coeff i f := by
  have h := ((pack_prefix b hi f).trans
    (hcheck.of_dvd (pow_dvd_pow b hi))).trans (pack_prefix b hi g).symm
  have he : pack b i f = pack b i g := by
    rw [pack_range,pack_range]
    exact sum_congr rfl (fun j hj => by rw [prev j (mem_range.mp hj)])
  rw [Int.modEq_iff_dvd,pack_succ,pack_succ,he,pow_succ] at h
  have hd : b^i*b ∣ b^i*(coeff i g-coeff i f) := by
    convert h using 1; ring
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ hb)).mp hd

theorem pack_reconstruction (bases : Finset ℕ) {l : ℕ} (f g : ℤ⟦X⟧)
    (hpos : ∀ b∈bases, 0 < b)
    (hcheck : ∀ b∈bases, pack b l f ≡ pack b l g [ZMOD (b:ℤ)^l])
    (hbound : ∀ i < l, (coeff i g-coeff i f).natAbs < bases.lcm id) :
    ∀ i < l, coeff i f=coeff i g := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    have hd : bases.lcm id ∣ (coeff i g-coeff i f).natAbs := by
      apply Finset.lcm_dvd
      intro b hb
      have h := base_dvd_diff (b:=(b:ℤ)) (by exact_mod_cast (hpos b hb).ne') hi f g
        (fun j hj => ih j hj (by omega)) (hcheck b hb)
      simpa using Int.natAbs_dvd_natAbs.mpr h
    by_contra h
    have hp : 0 < (coeff i g-coeff i f).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr (Ne.symm h))
    exact (Nat.not_le.mpr (hbound i hi)) (Nat.le_of_dvd hp hd)
end OMA.AntisigmaEuler
end

section
namespace OMA.AntisigmaEuler
open PowerSeries Finset
noncomputable def oddDen : ℤ⟦X⟧ :=
  let e := pentagonalSeries ℤ
  section2 0 e ^ 2 - X*(section2 1 e)^2
noncomputable def oddNum : ℤ⟦X⟧ :=
  let e := pentagonalSeries ℤ
  let d := -ed e
  section2 0 e * section2 1 d - section2 1 e * section2 0 d
private theorem coeff_zero_oddDen : coeff 0 oddDen = 1 := by
  have h : coeff 0 (section2 0 (pentagonalSeries ℤ)) = 1 := by
    rw [section2,coeff_mk,show 2*0+0 = pentagonal 0 from rfl,coeff_pentagonalSeries_pentagonal]
    simp
  rw [oddDen,map_sub,coeff_zero_X_mul,sub_zero,coeff_zero_eq_constantCoeff,map_pow,
    ← coeff_zero_eq_constantCoeff,h,one_pow]
theorem cancel_odd_den (b : ℤ) {l : ℕ} (hl : 0 < l) (v : ℤ⟦X⟧)
    (hcert : pack b l oddNum ≡ pack b l oddDen * pack b l v [ZMOD b^l]) :
    pack b l (section2 1 sums) ≡ pack b l v [ZMOD b^l] := by
  have h1 : pack b 1 oddDen = 1 := by
    unfold pack Polynomial.eval
    rw [eval₂_trunc_eq_sum_range]
    simp [coeff_zero_oddDen]
  have h := pack_prefix b (show 1 ≤ l from hl) oddDen
  rw [h1,pow_one,Int.modEq_iff_dvd] at h
  obtain ⟨q,hq⟩ := h
  have hc : IsCoprime b (pack b l oddDen) := ⟨-q,1,by linear_combination hq⟩
  have main : oddDen * section2 1 sums = oddNum := odd_sigma_equation
  have u := (pack_mul b l oddDen (section2 1 sums)).symm
  rw [main] at u
  have w := (u.trans hcert).dvd
  rw [←mul_sub] at w
  exact Int.modEq_iff_dvd.mpr (hc.pow_left.dvd_of_dvd_mul_left w)
end OMA.AntisigmaEuler
end

section
namespace OMA.AntisigmaEuler
open PowerSeries Finset OMA.SmallBase
private theorem pack_sub (b : ℤ) (l : ℕ) (x y : ℤ⟦X⟧) :
    pack b l (x-y) = pack b l x-pack b l y := by simp [pack,trunc_sub]

theorem pack_pow (b : ℤ) (l : ℕ) (f : ℤ⟦X⟧) (j : ℕ) (hj : 0<j) :
    pack b l (f^j) ≡ (pack b l f)^j [ZMOD b^l] := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ _ (i+1),pow_succ _ (i+1)]
    exact (pack_mul b l _ _).trans ((ih (by omega)).mul (Int.ModEq.refl _))

private theorem reduce_equation (A T N M : ℤ)
    (h : ((A%M) * (((T*T%M)*(T*T%M))%M) - N) % M = 0) :
    N ≡ A*T^4 [ZMOD M] := by
  have u := Int.mod_modEq (T*T) M
  have v := (Int.mod_modEq _ M).trans (u.mul u)
  have w := (Int.mod_modEq A M).mul v
  have he : (A%M)*((T*T%M*(T*T%M))%M) ≡ N [ZMOD M] :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr h
  have hh := he.symm.trans w
  convert hh using 1; ring

theorem check_sound {b : ℕ} (h : directOddCheck b = true) :
    pack b 14943097 oddNum ≡ pack b 14943097 oddDen * pack b 14943097 (triangles 5467 ^ 4)
      [ZMOD (b:ℤ)^14943097] := by
  let l := 14943097
  let e := pentagonalSeries ℤ
  let d := -ed e
  let a := section2 0 e
  let c := section2 1 e
  let d0 := section2 0 d
  let d1 := section2 1 d
  let P := pack (b:ℤ) l
  have hx : P X = (b:ℤ) := by
    change (trunc (14943095+2) (X:ℤ⟦X⟧)).eval _ = _
    rw [trunc_X,Polynomial.eval_X]
  have ha : directPart b l 0 false = P a := directPart_eq b (by decide) false
  have hc : directPart b l 1 false = P c := directPart_eq b (by decide) false
  have hd0 : directPart b l 0 true = P d0 := directPart_eq b (by decide) true
  have hd1 : directPart b l 1 true = P d1 := directPart_eq b (by decide) true
  have hN : P oddNum ≡ P a*P d1-P c*P d0 [ZMOD (b:ℤ)^l] := by
    change pack _ _ (a*d1-c*d0) ≡ _ [ZMOD _]
    rw [pack_sub]
    exact (pack_mul _ _ _ _).sub (pack_mul _ _ _ _)
  have hD : P oddDen ≡ P a*P a-(b:ℤ)*P c*P c [ZMOD (b:ℤ)^l] := by
    change pack _ _ (a^2-X*c^2) ≡ _ [ZMOD _]
    rw [pack_sub, mul_assoc, pow_two,pow_two]
    conv_rhs => rw [←hx]
    exact (pack_mul _ _ _ _).sub ((pack_mul _ _ _ _).trans ((Int.ModEq.refl _).mul (pack_mul _ _ _ _)))
  let T := P (triangles 5467)
  have ht : (sparse b l tri (fun _ => 1) 13 0 : ℤ) = T := (pack_triangles b).symm
  let M := (b:ℤ)^l
  unfold directOddCheck at h
  dsimp only at h
  have eq := beq_iff_eq.mp h
  change _ % ((b^l:ℕ):ℤ) = 0 at eq
  simp only [Nat.cast_pow] at eq
  rw [ha,hc,hd0,hd1,ht] at eq
  have v := reduce_equation _ _ _ _ eq
  exact hN.trans (v.trans ((hD.mul (pack_pow b l (triangles 5467) 4 (by decide))).symm))
end OMA.AntisigmaEuler
end

section
open Finset OMA.S_oeis_a231364

/-- Любой индекс с той же суммой не превосходит удвоенного исходного индекса. -/
theorem antisigma_lt_of_two_mul_lt {n k : ℕ} (hn : 0 < n) (h : 2*n < k) :
    antisigma n < antisigma k := by
  let s := Finset.Icc 1 n
  have subset : s.image (fun j => k-j) ⊆
      (Finset.Icc 1 k).filter (fun i => ¬ i ∣ k) := by
    intro z hz
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨jpos,jle⟩ := Finset.mem_Icc.mp hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
    rintro ⟨d,hd⟩
    have d2 : 2 ≤ d := by
      by_contra! bad
      have options : d = 0 ∨ d = 1 := by omega
      rcases options with hzero | hone
      · rw [hzero, Nat.mul_zero] at hd
        omega
      · rw [hone, Nat.mul_one] at hd
        omega
    have := Nat.mul_le_mul_left (k-j) d2
    omega
  calc
    antisigma n ≤ ∑ j ∈ s, j :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset ..)
    _ < ∑ j ∈ s, (k-j) := by
      apply Finset.sum_lt_sum_of_nonempty
      · exact ⟨1,Finset.mem_Icc.mpr ⟨by decide,hn⟩⟩
      · intro j hj
        have := (Finset.mem_Icc.mp hj).2
        omega
    _ = ∑ i ∈ s.image (fun j => k-j), i := by
      symm
      apply Finset.sum_image
      intro a ha b hb hab
      have := (Finset.mem_Icc.mp ha).2
      have := (Finset.mem_Icc.mp hb).2
      dsimp at hab
      omega
    _ ≤ antisigma k := Finset.sum_le_sum_of_subset subset

theorem antisigma_finite_partner {n : ℕ} (hn : 0 < n) :
    P n ↔ ∃ k ∈ Finset.Icc 1 (2*n), k ≠ n ∧ antisigma k = antisigma n := by
  constructor
  · rintro ⟨_,k,hk,hd,he⟩
    refine ⟨k,Finset.mem_Icc.mpr ⟨hk,?_⟩,hd,he⟩
    by_contra! h
    exact (antisigma_lt_of_two_mul_lt hn h).ne he.symm
  · rintro ⟨k,hk,hd,he⟩
    exact ⟨hn,k,(Finset.mem_Icc.mp hk).1,hd,he⟩


open ArithmeticFunction

private theorem sig_split {n : ℕ} (hn : 0 < n) :
    sigma 1 n + antisigma n = ∑ j ∈ Finset.Icc 1 n, j := by
  have divs : (Finset.Icc 1 n).filter (fun j => j ∣ n) = n.divisors := by
    ext j
    rw [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    exact ⟨fun h => ⟨h.2,by omega⟩, fun h =>
      ⟨⟨Nat.pos_of_dvd_of_pos h.1 hn, Nat.le_of_dvd hn h.1⟩,h.1⟩⟩
  rw [ArithmeticFunction.sigma_one_apply, ← divs]
  exact Finset.sum_filter_add_sum_filter_not _ _ _

private theorem consecutive_eq {n : ℕ} (hn : 0 < n)
    (h : sigma 1 (n+1) = sigma 1 n + (n+1)) : antisigma n = antisigma (n+1) := by
  have ha := sig_split hn
  have hb := sig_split (show 0 < n+1 by omega)
  rw [← Finset.insert_Icc_right_eq_Icc_add_one (show 1 ≤ n+1 by omega),
      Finset.sum_insert (by simp)] at hb
  omega

private theorem sigma_mul {a b x y : ℕ} (h : a.Coprime b)
    (ha : sigma 1 a = x) (hb : sigma 1 b = y) : sigma 1 (a*b) = x*y := by
  rw [isMultiplicative_sigma.map_mul_of_coprime h,ha,hb]

private theorem sigma_p {p : ℕ} (hp : p.Prime) : sigma 1 p = p+1 := by
  simpa [Finset.sum_range_succ, Nat.add_comm] using
    (ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) hp)

theorem collision_1 : antisigma 1 = antisigma 2 := by
  apply consecutive_eq (n := 1) (by decide)
  have a : sigma 1 1 = 1 := (ArithmeticFunction.sigma_one 1)
  have b : sigma 1 2 = 3 := (sigma_p (p := 2) (by norm_num))
  change sigma 1 2 = sigma 1 1 + 2
  rw [a,b]

theorem collision_5 : antisigma 5 = antisigma 6 := by
  apply consecutive_eq (n := 5) (by decide)
  have a : sigma 1 5 = 6 := (sigma_p (p := 5) (by norm_num))
  have b : sigma 1 6 = 12 := (sigma_mul (a := 2) (b := 3) (by decide) (sigma_p (p := 2) (by norm_num)) (sigma_p (p := 3) (by norm_num)))
  change sigma 1 6 = sigma 1 5 + 6
  rw [a,b]

theorem collision_8585 : antisigma 8585 = antisigma 8586 := by
  apply consecutive_eq (n := 8585) (by decide)
  have a : sigma 1 8585 = 11016 := (sigma_mul (a := 85) (b := 101) (by decide) (sigma_mul (a := 5) (b := 17) (by decide) (sigma_p (p := 5) (by norm_num)) (sigma_p (p := 17) (by norm_num))) (sigma_p (p := 101) (by norm_num)))
  have b : sigma 1 8586 = 19602 := (sigma_mul (a := 162) (b := 53) (by decide) (sigma_mul (a := 2) (b := 81) (by decide) (sigma_p (p := 2) (by norm_num)) (show sigma 1 (3^4) = 121 by rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num : Nat.Prime 3)]; decide)) (sigma_p (p := 53) (by norm_num)))
  change sigma 1 8586 = sigma 1 8585 + 8586
  rw [a,b]

theorem collision_16119 : antisigma 16119 = antisigma 16120 := by
  apply consecutive_eq (n := 16119) (by decide)
  have a : sigma 1 16119 = 24200 := (sigma_mul (a := 81) (b := 199) (by decide) (show sigma 1 (3^4) = 121 by rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num : Nat.Prime 3)]; decide) (sigma_p (p := 199) (by norm_num)))
  have b : sigma 1 16120 = 40320 := (sigma_mul (a := 520) (b := 31) (by decide) (sigma_mul (a := 40) (b := 13) (by decide) (sigma_mul (a := 8) (b := 5) (by decide) (show sigma 1 (2^3) = 15 by rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num : Nat.Prime 2)]; decide) (sigma_p (p := 5) (by norm_num))) (sigma_p (p := 13) (by norm_num))) (sigma_p (p := 31) (by norm_num)))
  change sigma 1 16120 = sigma 1 16119 + 16120
  rw [a,b]

private lemma sigma_mul_cert {a b n x y z : ℕ} (h : a.Coprime b)
    (hn : a*b=n) (hz : x*y=z) (ha : sigma 1 a=x) (hb : sigma 1 b=y) :
    sigma 1 n=z := by
  rw [← hn, ← hz]
  exact sigma_mul h ha hb

private lemma adjacent_cert {n m x y : ℕ} (hn : 0<n) (hm : n+1=m)
    (ha : sigma 1 n=x) (hb : sigma 1 m=y) (hs : x+m=y) : antisigma n=antisigma m := by
  subst m
  apply consecutive_eq hn
  rw [ha,hb,hs]

private theorem sig3 : sigma 1 3 = 4 := sigma_p (by norm_num)
private theorem sigBig : sigma 1 9962053 = 9962054 := sigma_p (p := 9962053) (by norm_num)
private theorem sig16 : sigma 1 16 = 31 := by
  change sigma 1 (2^4) = 31
  rw [ArithmeticFunction.sigma_one_apply_prime_pow (by decide : Nat.Prime 2)]
  decide
private theorem sig5 : sigma 1 5 = 6 := sigma_p (by norm_num)
private theorem sig397 : sigma 1 397 = 398 := sigma_p (by norm_num)
private theorem sig941 : sigma 1 941 = 942 := sigma_p (by norm_num)
private theorem sigA : sigma 1 29886159 = 39848216 :=
  sigma_mul_cert (n:=29886159) (z:=39848216) (by decide) (by decide) (by decide) sig3 sigBig
private theorem sig80 : sigma 1 80 = 186 :=
  sigma_mul_cert (n:=80) (z:=186) (by decide) (by decide) (by decide) sig16 sig5
private theorem sig31760 : sigma 1 31760 = 74028 :=
  sigma_mul_cert (n:=31760) (z:=74028) (by decide) (by decide) (by decide) sig80 sig397
private theorem sigB : sigma 1 29886160 = 69734376 :=
  sigma_mul_cert (n:=29886160) (z:=69734376) (by decide) (by decide) (by decide) sig31760 sig941

theorem collision_29886159 : antisigma 29886159 = antisigma 29886160 :=
  adjacent_cert (n:=29886159) (m:=29886160) (by decide) (by decide) sigA sigB (by decide)


private def hits : Finset ℕ := {1,2,5,6,8585,8586,16119,16120,29886159,29886160}

/-- После проверки конечной таблицы это даёт оба индекса из официальной формулировки. -/
theorem antisigma_indices_from_table
    (table : ∀ n ≤ 29886160, ∀ k ≤ 59772320, 0 < n → 0 < k → n ≠ k →
      antisigma n = antisigma k → n ∈ hits) :
    Nat.nth OMA.S_oeis_a231364.P 8 = 29886159 ∧ Nat.nth OMA.S_oeis_a231364.P 9 = 29886160 := by
  classical
  have spec (n : ℕ) (hn : n ≤ 29886160) : P n ↔ n ∈ hits := by
    constructor
    · intro hp
      obtain ⟨k,hk,hne,he⟩ := (antisigma_finite_partner hp.1).mp hp
      obtain ⟨hk1,hk2⟩ := Finset.mem_Icc.mp hk
      exact table n hn k (by omega) hp.1 hk1 hne.symm he.symm
    · intro hs
      simp [hits] at hs
      rcases hs with h|h|h|h|h|h|h|h|h|h <;> subst n
      · exact ⟨by decide,2,by decide,by decide,collision_1.symm⟩
      · exact ⟨by decide,1,by decide,by decide,collision_1⟩
      · exact ⟨by decide,6,by decide,by decide,collision_5.symm⟩
      · exact ⟨by decide,5,by decide,by decide,collision_5⟩
      · exact ⟨by decide,8586,by decide,by decide,collision_8585.symm⟩
      · exact ⟨by decide,8585,by decide,by decide,collision_8585⟩
      · exact ⟨by decide,16120,by decide,by decide,collision_16119.symm⟩
      · exact ⟨by decide,16119,by decide,by decide,collision_16119⟩
      · exact ⟨by decide,29886160,by decide,by decide,collision_29886159.symm⟩
      · exact ⟨by decide,29886159,by decide,by decide,collision_29886159⟩
  have count' (m : ℕ) (hm : m ≤ 29886160) :
      Nat.count P m = (hits.filter (· < m)).card := by
    rw [Nat.count_eq_card_filter_range]
    apply congrArg Finset.card
    ext n
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨h,hn⟩
      exact ⟨(spec _ (by omega)).mp hn,h⟩
    · rintro ⟨hn,h⟩
      exact ⟨h,(spec _ (by omega)).mpr hn⟩
  have h8 : Nat.count P 29886159 = 8 := (count' _ (by decide)).trans (by decide)
  have h9 : Nat.count P 29886160 = 9 := (count' _ (by decide)).trans (by decide)
  exact ⟨h8 ▸ Nat.nth_count ((spec _ (by decide)).mpr (by decide)),
         h9 ▸ Nat.nth_count ((spec _ (by decide)).mpr (by decide))⟩


private theorem dyadic_div_sum (n t : ℕ) :
    (∑ d ∈ Finset.Ico 1 (2^t), n / d) ≤ t*n := by
  induction t with
  | zero => simp
  | succ t ih =>
    let b := 2^t
    have hb : 0 < b := by dsimp [b]; positivity
    have block : (∑ d ∈ Finset.Ico b (2*b), n / d) ≤ n := by
      calc
        _ ≤ ∑ _d ∈ Finset.Ico b (2*b), n / b :=
          Finset.sum_le_sum (fun d hd => Nat.div_le_div_left (Finset.mem_Ico.mp hd).1 hb)
        _ = b * (n / b) := by simp [Nat.card_Ico, two_mul]
        _ ≤ n := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self .. 
    have join := Finset.sum_Ico_consecutive (fun d => n/d) (show 1 ≤ b by omega)
        (show b ≤ 2*b by omega)
    change (∑ d ∈ Finset.Ico 1 (b*2), n/d) ≤ (t+1)*n
    rw [Nat.mul_comm b 2, ← join, Nat.add_mul, one_mul]
    exact Nat.add_le_add ih block

theorem sigma_dyadic {n t : ℕ} (hn : n < 2^t) : sigma 1 n ≤ t*n := by
  rw [ArithmeticFunction.sigma_eq_sum_div]
  simp only [pow_one]
  apply le_trans _ (dyadic_div_sum n t)
  apply Finset.sum_le_sum_of_subset
  intro d hd
  exact Finset.mem_Ico.mpr ⟨Nat.pos_of_mem_divisors hd, lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2) (Nat.mem_divisors.mp hd).1) hn⟩

theorem antisigma_formula_twice {n : ℕ} (hn : 0 < n) :
    2 * antisigma n + 2 * sigma 1 n = n*(n+1) := by
  have h := sig_split hn
  have step := Finset.sum_range_add_sum_Ico (fun j : ℕ => j) (show 1 ≤ n+1 by omega)
  rw [Finset.Ico_add_one_right_eq_Icc] at step
  simp only [Finset.range_one, Finset.sum_singleton, zero_add] at step
  rw [step] at h
  have h2 := Finset.sum_range_id_mul_two (n+1)
  rw [← h] at h2
  simp at h2
  nlinarith

theorem antisigma_distance {n k : ℕ} (hn : 0 < n) (hmax : n ≤ 29886160)
    (hlt : n < k) (he : antisigma n = antisigma k) : k-n ≤ 34 := by
  by_contra! hdist
  have h2 : k ≤ 2*n := by
    by_contra! h
    exact (antisigma_lt_of_two_mul_lt hn h).ne he
  have bound := sigma_dyadic (n:=k) (t:=26) (by norm_num; omega)
  have lo := antisigma_formula_twice hn
  have hi := antisigma_formula_twice (n:=k) (by omega)
  rw [he] at lo
  have prod := Nat.mul_le_mul_right (k+n+1) (show 35 ≤ k-n by omega)
  have subeq : k-n+n=k := by omega
  nlinarith [congrArg (fun x : ℕ => x*(k+n+1)) subeq]
end

section
namespace OMA.AntisigmaEuler
open PowerSeries Finset ArithmeticFunction

def bases : Finset ℕ := {2,3,5,7,11,13,17,19,23,29,31,37}

theorem odd_table_from_checks
    (h : ∀ b∈bases, pack b 14943097 oddNum ≡
      pack b 14943097 oddDen * pack b 14943097 (triangles 5467 ^ 4) [ZMOD (b:ℤ)^14943097])
    {i : ℕ} (hi : i < 14943097) : coeff i (triangles 5467 ^ 4) = ((sigma 1 (2*i+1) : ℕ) : ℤ) := by
  have hc := pack_reconstruction bases (section2 1 sums) (triangles 5467 ^ 4)
    (l:=14943097) (by decide)
    (fun b hb => cancel_odd_den b (by decide) _ (h b hb))
  apply Eq.symm
  suffices u : coeff i (section2 1 sums) = coeff i (triangles 5467 ^ 4) by
    simpa only [section2,sums,coeff_mk] using u
  apply hc _ i hi
  intro j hj
  have ht := triangles_four_bounds 5467 j
  have hs := sigma_dyadic (n:=2*j+1) (t:=25) (by omega)
  have hlcm : bases.lcm id = 7420738134810 := by decide +kernel
  rw [hlcm]
  simp only [section2,coeff_mk,sums]
  omega
end OMA.AntisigmaEuler
end

section
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def OMA.AntisigmaEuler.checkedOdd2 : OMA.AntisigmaEuler.directOddCheck 2 = true := by decide +kernel
end

section
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def OMA.AntisigmaEuler.checkedOdd3 : OMA.AntisigmaEuler.directOddCheck 3 = true := by decide +kernel
end

section
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def OMA.AntisigmaEuler.checkedOdd5 : OMA.AntisigmaEuler.directOddCheck 5 = true := by decide +kernel
end

section
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def OMA.AntisigmaEuler.checkedOdd7 : OMA.AntisigmaEuler.directOddCheck 7 = true := by decide +kernel
end

section
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def OMA.AntisigmaEuler.checkedOdd11 : OMA.AntisigmaEuler.directOddCheck 11 = true := by decide +kernel
end

section
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def OMA.AntisigmaEuler.checkedOdd13 : OMA.AntisigmaEuler.directOddCheck 13 = true := by decide +kernel
end

section
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def OMA.AntisigmaEuler.checkedOdd17 : OMA.AntisigmaEuler.directOddCheck 17 = true := by decide +kernel
end

section
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def OMA.AntisigmaEuler.checkedOdd19 : OMA.AntisigmaEuler.directOddCheck 19 = true := by decide +kernel
end

section
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def OMA.AntisigmaEuler.checkedOdd23 : OMA.AntisigmaEuler.directOddCheck 23 = true := by decide +kernel
end

section
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def OMA.AntisigmaEuler.checkedOdd29 : OMA.AntisigmaEuler.directOddCheck 29 = true := by decide +kernel
end

section
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def OMA.AntisigmaEuler.checkedOdd31 : OMA.AntisigmaEuler.directOddCheck 31 = true := by decide +kernel
end

section
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def OMA.AntisigmaEuler.checkedOdd37 : OMA.AntisigmaEuler.directOddCheck 37 = true := by decide +kernel
end

section
namespace OMA.AntisigmaEuler
open PowerSeries ArithmeticFunction

theorem odd_sigma_table {i : ℕ} (hi : i < 14943097) :
    coeff i (triangles 5467 ^ 4) = ((sigma 1 (2*i+1) : ℕ) : ℤ) := by
  apply odd_table_from_checks _ hi
  intro b hb
  apply check_sound
  simp only [bases,Finset.mem_insert,Finset.mem_singleton] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact checkedOdd2
  · exact checkedOdd3
  · exact checkedOdd5
  · exact checkedOdd7
  · exact checkedOdd11
  · exact checkedOdd13
  · exact checkedOdd17
  · exact checkedOdd19
  · exact checkedOdd23
  · exact checkedOdd29
  · exact checkedOdd31
  · exact checkedOdd37
end OMA.AntisigmaEuler
end

section
namespace OMA.AntisigmaEuler
private theorem mul_mask_four (t n : ℕ) :
    (((t*t) &&& ((1 <<< n)-1)) * ((t*t) &&& ((1 <<< n)-1))) &&& ((1 <<< n)-1) =
      t^4 % 2^n := by
  simp only [Nat.one_shiftLeft,Nat.and_two_pow_sub_one_eq_mod,←Nat.mul_mod]
  congr 1
  ring

def maskedQuad (x bits : ℕ) :=
  let mask := (1 <<< bits)-1
  let z := x*x &&& mask
  (z*z) &&& mask

theorem maskedQuad_mod (x bits : ℕ) : maskedQuad x bits = x^4 % 2^bits :=
  mul_mask_four x bits

private def qSize (n:ℕ) := (n-1)/2
private def qIndex (n:ℕ) := (Nat.sqrt (8*qSize n+1)-1)/2
private def triValue (j:ℕ) := OMA.TriSigma.triBlock 32 (j+1) (j.log2+1) 0
private def fullExpr (j s : ℕ) := maskedQuad (triValue j) (32*(s+1))

theorem odds_numeric_expression :
    OMA.TriSigma.odds 29886194 = maskedQuad (OMA.TriSigma.triBlock 32 5467 13 0) (32*14943097) := by
  have shape (n : ℕ) : OMA.TriSigma.odds n = fullExpr (qIndex n) (qSize n) := by rfl
  have hj : qIndex 29886194=5466 := by decide +kernel
  have hs : qSize 29886194=14943096 := by decide +kernel
  have hx : triValue 5466 = OMA.TriSigma.triBlock 32 5467 13 0 := by
    unfold triValue
    exact congrArg (fun h => OMA.TriSigma.triBlock 32 5467 h 0)
      (show Nat.log2 5466+1=13 from by decide)
  calc
    _ = fullExpr (qIndex 29886194) (qSize 29886194) := shape 29886194
    _ = fullExpr 5466 14943096 := congrArg₂ fullExpr hj hs
    _ = _ := congrArg (fun x => maskedQuad x (32*14943097)) hx
end OMA.AntisigmaEuler
end

section
namespace OMA.AntisigmaEuler
open PowerSeries Finset ArithmeticFunction
private theorem tri_lt_limit (i : ℕ) : OMA.SmallBase.tri i < 14943097 ↔ i < 5467 := by
  constructor
  · intro h
    by_contra! hi
    have u := tri_mono.monotone hi
    rw [show OMA.SmallBase.tri 5467=14946778 by decide] at u
    omega
  · intro hi
    have u := tri_mono.monotone (show i ≤ 5466 by omega)
    rw [show OMA.SmallBase.tri 5466=14941311 by decide] at u
    omega

private theorem tri_fast_sparse (w h k : ℕ) :
    OMA.TriSigma.triBlock w 5467 h k =
    OMA.SmallBase.sparse (2^w) 14943097 OMA.SmallBase.tri (fun _ => 1) h k := by
  induction h generalizing k with
  | zero =>
    simp [OMA.TriSigma.triBlock,OMA.SmallBase.sparse,tri_lt_limit]
  | succ h ih =>
    simp only [OMA.TriSigma.triBlock,OMA.SmallBase.sparse,ih]
    have hc (i : ℕ) : 14943097 ≤ OMA.SmallBase.tri i ↔ 5467 ≤ i := by
      have := tri_lt_limit i
      omega
    simp only [hc,Nat.shiftLeft_eq,←pow_mul]
    rfl

private theorem nat_mod_four {v t b l : ℕ}
    (h : (v:ℤ) ≡ (t:ℤ)^4 [ZMOD (b:ℤ)^l]) : v % b^l = t^4 % b^l := by
  change (v:ℤ) % (b:ℤ)^l = (t:ℤ)^4 % (b:ℤ)^l at h
  exact_mod_cast h

private theorem close_mask (x v w l : ℕ)
    (hv : v < (2^w)^l)
    (hmod : (v:ℤ) ≡ (x:ℤ)^4 [ZMOD (((2^w:ℕ):ℤ)^l)]) :
    maskedQuad x (w*l) = v := by
  have h := nat_mod_four hmod
  rw [Nat.mod_eq_of_lt hv] at h
  rw [maskedQuad_mod,pow_mul]
  exact h.symm

theorem odds_lanes (hodd : ∀ i < 14943097,
    coeff i (triangles 5467 ^ 4) = ((sigma 1 (2*i+1) : ℕ):ℤ)) :
    OMA.TriSigma.odds 29886194 = lanes (2^32) (fun i => sigma 1 (2*i+1)) 14943097 := by
  let b := (2^32:ℕ)
  let l := 14943097
  let t := OMA.SmallBase.sparse b l OMA.SmallBase.tri (fun _ => 1) 13 0
  let v := lanes b (fun i => sigma 1 (2*i+1)) l
  have u : ((v:ℕ):ℤ) = pack b l (triangles 5467 ^ 4) := by
    dsimp only [pack,Polynomial.eval,v,lanes]
    rw [eval₂_trunc_eq_sum_range,Nat.cast_sum]
    apply sum_congr rfl
    intro i hi
    rw [hodd i (mem_range.mp hi)]
    simp only [RingHom.id_apply,Nat.cast_mul,Nat.cast_pow]
  have ht : pack b l (triangles 5467) = (t:ℤ) := pack_triangles _ 
  have hc := pack_pow b l (triangles 5467) 4 (by decide)
  rw [←u,ht] at hc
  have hv : v < b^l := by
    apply lanes_lt
    intro i hi
    have h := sigma_dyadic (n:=2*i+1) (t:=25) (by dsimp [l] at hi; omega)
    dsimp [b]; dsimp [l] at hi; omega
  have hh := close_mask t v 32 l hv hc
  have hx : OMA.TriSigma.triBlock 32 5467 13 0 = t := tri_fast_sparse 32 13 0
  exact (odds_numeric_expression.trans (congrArg (fun x => maskedQuad x (32*l)) hx)).trans hh
end OMA.AntisigmaEuler
end

section
namespace OMA.AntisigmaEuler
open Finset ArithmeticFunction
private abbrev H := 2147483648
private abbrev B := 4294967296

def boundFlag (v m : ℕ) : ℕ :=
  let top := 1 <<< (32*m)
  let rep := (top-1)/(B-1)
  let idx := ((m-1)*top+1-rep)/(B-1)
  let z := H*rep + 6*idx + 2*rep - v
  (H*rep) - (z &&& (H*rep))

theorem boundFlag_sound (m : ℕ) (hm : 0 < m) (a : ℕ → ℕ)
    (ha : ∀ i < m, a i ≤ H) (hmx : 6*m+2 ≤ H)
    (hcheck : boundFlag (lanes B a m) m = 0) :
    ∀ i < m, a i ≤ 6*i + 2 := by
  let rep := lanes B (fun _ => 1) m
  let idx := lanes B id m
  let z := fun i => H + 6*i + 2 - a i
  have hR : rep = ((1 <<< (32*m))-1)/(B-1) := by
    rw [show 1 <<< (32*m) = B^m by rw [Nat.one_shiftLeft,pow_mul]; rfl]
    exact lanes_ones (by decide) m
  have hI : idx = ((m-1)*(1 <<< (32*m))+1-rep)/(B-1) := by
    rw [show 1 <<< (32*m) = B^m by rw [Nat.one_shiftLeft,pow_mul]; rfl]
    exact lanes_index (by decide) m hm
  have hconst (c : ℕ) : lanes B (fun _ => c) m = c*rep := by
    simpa [rep] using lanes_scale B m c (fun _ => 1)
  have hz : lanes B z m = H*rep + 6*idx + 2*rep - lanes B a m := by
    have hsum : lanes B z m + lanes B a m = lanes B (fun i => H+6*i+2) m := by
      rw [←lanes_add]
      unfold lanes
      apply sum_congr rfl
      intro i hi
      have h := ha i (mem_range.mp hi)
      congr 1
      dsimp [z]; omega
    have hidx : lanes B (fun i => 6*i) m = 6*idx := lanes_scale B m 6 id
    rw [lanes_add,lanes_add,hidx,hconst,hconst] at hsum
    omega
  have hh : lanes B (fun _ => H) m = H*rep := hconst H
  have hhi : ∀ i < m, H < 2^32 := by intro _ _; decide
  have hza : ∀ i < m, z i < 2^32 := by intro i hi; dsimp [z,H]; dsimp [H] at hmx; omega
  unfold boundFlag at hcheck
  dsimp only at hcheck
  rw [←hR,←hI,←hz,←hh] at hcheck
  have hle : lanes B z m &&& lanes B (fun _ => H) m ≤ lanes B (fun _ => H) m := Nat.and_le_right
  have he : lanes B z m &&& lanes B (fun _ => H) m = lanes B (fun _ => H) m := by omega
  intro i hi
  have hb := congrArg (fun u : ℕ => u.testBit (31+32*i)) he
  simp only at hb
  rw [show B=2^32 by decide] at hb
  rw [Nat.testBit_and,lane_bit 32 z hi (j:=31) (by decide) hza,
    lane_bit 32 (fun _ => H) hi (j:=31) (by decide) hhi] at hb
  have h1 : H.testBit 31 = true := by decide
  simp only [h1,Bool.and_true] at hb
  by_contra! bad
  have hsmall : z i < 2^31 := by dsimp [z,H]; omega
  rw [Nat.testBit_lt_two_pow hsmall] at hb
  contradiction
end OMA.AntisigmaEuler
end

section
namespace OMA.AntisigmaEuler
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def checkedOddBound : boundFlag (OMA.TriSigma.odds 29886194) 14943097 = 0 := by decide +kernel
end OMA.AntisigmaEuler
end

section
open ArithmeticFunction OMA.S_oeis_a231364
theorem sigma_pow_two_times_odd {m : ℕ} (hm : Odd m) (a : ℕ) :
    sigma 1 (2^a*m) = (2^(a+1)-1)*sigma 1 m := by
  have hc : Nat.Coprime (2^a) m := (Nat.coprime_two_left.mpr hm).pow_left a
  rw [isMultiplicative_sigma.map_mul_of_coprime hc,sigma_one_apply_prime_pow Nat.prime_two]
  congr 1
  clear hc
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ,ih,pow_succ (2:ℕ) (a+1)]
    have : 0 < 2^(a+1) := by positivity
    omega

theorem sigma_bound_from_odd {L : ℕ}
    (h : ∀ m ≤ L, Odd m → sigma 1 m < 3*m) {n : ℕ} (hn : 0 < n) (hnL : n ≤ L) :
    sigma 1 n < 6*n := by
  obtain ⟨a,m,hm,ha⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  subst n
  rw [sigma_pow_two_times_odd hm]
  have u : 0 < 2^a := by positivity
  have hl : m ≤ L := le_trans (by nlinarith : m ≤ 2^a*m) hnL
  have hr := h m hl hm
  have co : 0 < 2^(a+1)-1 := by rw [pow_succ]; omega
  have hmul := Nat.mul_lt_mul_of_pos_left hr co
  rw [pow_succ] at hmul
  rw [pow_succ]
  nlinarith [Nat.mul_le_mul_right (3*m) (Nat.sub_le (2^a*2) 1)]
end

section
open OMA.AntisigmaEuler OMA.S_oeis_a231364 ArithmeticFunction

theorem sigma_below_six {n : ℕ} (hn : 0 < n) (hl : n ≤ 29886194) : sigma 1 n < 6*n := by
  apply sigma_bound_from_odd (L:=29886194) _ hn hl
  intro m hm hodd
  obtain ⟨i,rfl⟩ := hodd
  have hi : i < 14943097 := by omega
  have h := checkedOddBound
  rw [odds_lanes (fun _ hi => odd_sigma_table hi)] at h
  have bound := boundFlag_sound _ (by decide) (fun j => sigma 1 (2*j+1))
    (by intro j hj; change sigma 1 (2*j+1) ≤ 2147483648; have u := sigma_dyadic (n:=2*j+1) (t:=25) (by omega); omega) (by decide) h i hi
  omega

private theorem init_gap (n k : Fin 21) (hn : 0<n.val) (hk : n.val<k.val)
    (he : antisigma n = antisigma k) : k.val-n.val ≤ 5 := by
  have h : ∀ n k : Fin 21, 0<n.val → n.val<k.val → antisigma n=antisigma k → k.val-n.val ≤ 5 := by
    decide +kernel
  exact h n k hn hk he

theorem antisigma_distance_five {n k : ℕ} (hn : 0 < n) (hmax : n ≤ 29886160)
    (hlt : n<k) (he : antisigma n=antisigma k) : k-n ≤ 5 := by
  have h34 := antisigma_distance hn hmax hlt he
  by_cases hk : k<21
  · exact init_gap ⟨n,by omega⟩ ⟨k,hk⟩ hn hlt he
  by_contra! hd
  have upper := sigma_below_six (n:=k) (by omega) (by omega)
  have lower : n ≤ sigma 1 n := by
    rw [sigma_one_apply]
    exact Finset.single_le_sum (fun i _ => Nat.zero_le i) (Nat.mem_divisors.mpr ⟨dvd_rfl,hn.ne'⟩)
  have q1 := antisigma_formula_twice hn
  have q2 := antisigma_formula_twice (n:=k) (by omega)
  rw [he] at q1
  let d := k-n
  have eq : d+n=k := by dsimp [d]; omega
  have u : (6:ℤ) ≤ (d:ℤ) := by exact_mod_cast hd
  have v : (d:ℤ)≤34 := by exact_mod_cast h34
  have hk' : (21:ℤ) ≤ k := by exact_mod_cast (show 21≤k by omega)
  have heq : (d:ℤ)+(n:ℤ)=(k:ℤ) := by exact_mod_cast eq
  zify at q1 q2 lower upper
  nlinarith [mul_nonneg (sub_nonneg.mpr u) (by linarith : 0 ≤ 35-(d:ℤ)),
    mul_nonneg (by linarith : 0 ≤ (d:ℤ)-5) (sub_nonneg.mpr hk'),
    congrArg (fun x : ℤ => x*x) heq, congrArg (fun x : ℤ => x*(d:ℤ)) heq]
end

section
namespace OMA.AntisigmaChunk
open OMA.AntisigmaEuler ArithmeticFunction Finset
abbrev radix := 2^width
def digit (v k : ℕ) := v/radix^k%radix

theorem slice_digits (v start len : ℕ) :
    ((v >>> (width*start)) &&& mask (width*len)) =
      lanes radix (fun i => digit v (start+i)) len := by
  rw [mask,Nat.one_shiftLeft,Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow,pow_mul 2 width start,pow_mul 2 width len]
  induction len with
  | zero => simp [lanes,Nat.mod_one]
  | succ len ih =>
    rw [Nat.mod_pow_succ,ih]
    conv_rhs => rw [lanes,sum_range_succ,←lanes]
    dsimp only [digit,radix]
    rw [Nat.div_div_eq_div_mul,←pow_add,mul_comm ((2^width)^len)]

def val (v s n : ℕ) : ℕ :=
  if n=0 then 0 else if n%2=1 then ((1 <<< (s+1))-1)*digit v (n/2)
  else val v (s+1) (n/2)
termination_by n
decreasing_by omega

theorem single_eq (v fuel s n : ℕ) (hn : n < 2^fuel) : single v fuel s n = val v s n := by
  induction fuel generalizing s n with
  | zero =>
    have : n=0 := by simpa using hn
    subst n
    rw [single,val,if_pos rfl]
  | succ f ih =>
    rw [single,val]
    by_cases z : n=0
    · simp [z]
    · simp only [z,if_false]
      split_ifs
      · have t := slice_digits v (n/2) 1
        simpa [lanes] using congrArg (fun x : ℕ => ((1 <<< (s+1))-1)*x) t
      · apply ih
        rw [pow_succ] at hn
        omega

abbrev oddPack := OMA.TriSigma.odds 29886194

theorem real_digit (i : ℕ) : digit oddPack i =
    if i < 14943097 then sigma 1 (2*i+1) else 0 := by
  let a := fun j => sigma 1 (2*j+1)
  have ha : ∀ j < 14943097, a j < radix := by
    intro j hj
    have s := sigma_dyadic (n:=2*j+1) (t:=25) (by omega)
    change sigma 1 (2*j+1) < 4294967296
    omega
  dsimp only [digit,oddPack]
  rw [odds_lanes (fun _ hi => odd_sigma_table hi)]
  change lanes radix a 14943097 / radix^i % radix = _
  by_cases hi : i < 14943097
  · rw [if_pos hi]
    exact lanes_digit (by decide) a hi ha
  · rw [if_neg hi]
    have lt := lanes_lt a _ ha
    have hle := Nat.pow_le_pow_right (n:=radix) (by decide) (show 14943097 ≤ i by omega)
    rw [Nat.div_eq_of_lt (lt.trans_le hle),Nat.zero_mod]

theorem val_real (s n : ℕ) :
    (val oddPack s n = 0 ∨ val oddPack s n = sigma 1 (2^s*n)) ∧
    (n ≤ 29886194 → val oddPack s n = sigma 1 (2^s*n)) := by
  induction n using Nat.strong_induction_on generalizing s with
  | h n ih =>
    rw [val]
    by_cases h0 : n=0
    · subst n; simp
    · simp only [h0,if_false]
      by_cases ho : n%2=1
      · rw [if_pos ho,real_digit]
        have hodd : Odd n := ⟨n/2,by omega⟩
        have h := sigma_pow_two_times_odd hodd s
        rw [Nat.one_shiftLeft,show 2*(n/2)+1=n by omega]
        split_ifs with hl
        · exact ⟨Or.inr h.symm,fun _ => h.symm⟩
        · simp only [Nat.mul_zero,true_or]
          exact ⟨True.intro,fun hn => by omega⟩
      · rw [if_neg ho]
        have step := ih (n/2) (by omega) (s+1)
        have eq : 2^(s+1)*(n/2)=2^s*n := by
          rw [pow_succ,mul_assoc,show 2*(n/2)=n by omega]
        rw [eq] at step
        exact ⟨step.1,fun hn => step.2 (by omega)⟩
end OMA.AntisigmaChunk
end

section
namespace OMA.AntisigmaChunk
open OMA.AntisigmaEuler ArithmeticFunction Finset

private theorem val_even (v s t : ℕ) : val v s (2*t) = val v (s+1) t := by
  by_cases h : t=0
  · subst t; simp [val]
  · rw [val,if_neg (by omega),if_neg (by omega),Nat.mul_div_cancel_left _ (by decide)]

private theorem val_odd (v s t : ℕ) : val v s (2*t+1) = ((1 <<< (s+1))-1)*digit v t := by
  rw [val,if_neg (by omega),if_pos (by omega),show (2*t+1)/2=t by omega]

theorem val_lt {s n : ℕ} (hn : 2^s*n < 2^25) : val oddPack s n < radix := by
  rcases (val_real s n).1 with h|h
  · rw [h]; decide
  · rw [h]
    have h := sigma_dyadic (t:=25) hn
    change sigma 1 _ < 4294967296
    omega

theorem chunk_correct (h s t : ℕ) (ht : 2^h ∣ t) (hb : 2^s*(t+2^h) ≤ 2^25) :
    chunk oddPack h s t = lanes radix (fun i => val oddPack s (t+i)) (2^h) := by
  induction h generalizing s t with
  | zero =>
    rw [chunk,single_eq]
    · simp [lanes]
    · have h := Nat.le_mul_of_pos_left (t+2^0) (pow_pos (by decide : 0<2) s)
      omega
  | succ h ih =>
    let p := 2^h
    have hp : 0<p := by dsimp [p]; positivity
    have h2 : 2^(h+1)=2*p := by dsimp [p]; ring
    obtain ⟨q,hq⟩ := ht
    have ht' : t/2=p*q := by rw [hq,h2,mul_assoc,Nat.mul_div_cancel_left _ (by decide)]
    have ht2 : t=2*(t/2) := by rw [ht',hq,h2,mul_assoc]
    have hb' : 2^(s+1)*(t/2+p) ≤ 2^25 := by
      rw [h2] at hb
      have he : 2^(s+1)*(t/2+p) = 2^s*(t+2*p) := by rw [pow_succ, mul_assoc, mul_add,←ht2]
      rwa [he]
    let e := fun j => val oddPack (s+1) (t/2+j)
    let o := fun j => ((1 <<< (s+1))-1)*digit oddPack (t/2+j)
    let f := fun j => val oddPack s (t+j)
    have he j : f (2*j)=e j := by
      dsimp [f,e]; rw [show t+2*j=2*(t/2+j) by omega,val_even]
    have ho j : f (2*j+1)=o j := by
      dsimp [f,o]; rw [show t+(2*j+1)=2*(t/2+j)+1 by omega,val_odd]
    have hf {j} (hj : j<2*p) : f j < radix := by
      apply val_lt
      rw [h2] at hb
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (by omega : t+j < t+2*p) (pow_pos (by decide) _)) hb
    have ee : chunk oddPack h (s+1) (t/2) = lanes radix e p := ih _ _ ⟨q,ht'⟩ hb'
    have oo : ((oddPack >>> (width*(t/2))) &&& mask (width*(1 <<< h)))*((1 <<< (s+1))-1) =
        lanes radix o p := by
      rw [Nat.one_shiftLeft,slice_digits,Nat.mul_comm,←lanes_scale]
    have se := scatter_lanes h e (fun j hj => (he j) ▸ hf (j:=2*j) (by change j < p at hj; omega))
    have so := scatter_lanes h o (fun j hj => (ho j) ▸ hf (j:=2*j+1) (by change j < p at hj; omega))
    rw [chunk,ee,oo,se,so,Nat.shiftLeft_eq]
    have hbase : 2^(2*width)=radix^2 := by rw [show 2*width=width*2 by omega,pow_mul]
    rw [hbase,Nat.mul_comm (lanes _ o _),←lanes_scale,←lanes_add,h2,←pair_lanes]
    dsimp only [p]
    congr 1
    funext j
    change e j+radix*o j=f (2*j)+radix*f (2*j+1)
    rw [he,ho]
end OMA.AntisigmaChunk
end

section
namespace OMA.AntisigmaChunk
open Finset OMA.AntisigmaEuler ArithmeticFunction
theorem lanes_append (b m n : ℕ) (f : ℕ → ℕ) : lanes b f (m+n) =
    lanes b f m + lanes b (fun i => f (m+i)) n * b^m := by
  simp only [lanes,sum_range_add,sum_mul,pow_add]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

private theorem fold_five (f : ℕ → ℕ) : (List.range 5).foldr (fun i acc => f i+(acc <<< width)) 0 =
    lanes radix f 5 := by
  change f 0+((f 1+((f 2+((f 3+((f 4+(0 <<< width)) <<< width)) <<< width)) <<< width)) <<< width) = _
  simp only [lanes,sum_range_succ,sum_range_zero,zero_add,Nat.shiftLeft_eq,
    Nat.zero_mul,add_zero,pow_zero,mul_one,radix]
  ring

theorem baseChunk_correct {j : ℕ} (hj : j < 29) :
    baseChunk oddPack 20 j = lanes radix (fun i => val oddPack 0 (j*1048576+i)) (1048576+5) := by
  let start := j*1048576
  let m := 1048576
  let endpt := start+m
  have hl : start+m+5 < 2^25 := by dsimp [start,m]; omega
  have hc : chunk oddPack 20 0 start = lanes radix (fun i => val oddPack 0 (start+i)) m := by
    apply chunk_correct
    · exact dvd_mul_left 1048576 j
    · simpa only [pow_zero,one_mul] using (show start+2^20 ≤2^25 by dsimp [m] at hl; omega)
  have ht : (List.range 5).foldr (fun t acc => single oddPack 26 0 (endpt+t)+(acc <<< width)) 0 =
      lanes radix (fun i => val oddPack 0 (start+(m+i))) 5 := by
    rw [fold_five]
    unfold lanes
    apply sum_congr rfl
    intro i hi
    have h5 := mem_range.mp hi
    dsimp only
    rw [single_eq oddPack 26 0 (endpt+i) (by dsimp [endpt]; omega)]
    simp only [endpt,Nat.add_assoc]
  unfold baseChunk
  change chunk oddPack 20 0 start + ((List.range 5).foldr (fun t acc => single oddPack 26 0 (endpt+t)+(acc <<< width)) 0 <<< (width*m)) = _
  rw [hc,ht,Nat.shiftLeft_eq,pow_mul,lanes_append radix m 5]
end OMA.AntisigmaChunk
end

section
namespace OMA.AntisigmaEuler
open Finset
private abbrev b32 := 2^32
private abbrev high := 2147483648
private abbrev low := 2147483647
def mark (z hi lo : ℕ) := (z &&& hi) &&& (((z &&& lo)+lo) ^^^ hi)

theorem mark_at (z : ℕ → ℕ) {m i : ℕ} (hi : i < m) (hz : ∀ k < m, z k < b32) (he : z i = high) :
    (mark (lanes b32 z m) (lanes b32 (fun _ => high) m) (lanes b32 (fun _ => low) m)).testBit
      (31+32*i) = true := by
  let ls := fun j => (z j &&& low) + low
  have hhi : ∀ k < m, high < 2^32 := by intro _ _; decide
  have hlo : ∀ k < m, low < 2^32 := by intro _ _; decide
  have hls : ∀ k < m, ls k < 2^32 := by
    intro k _
    have h : z k &&& low ≤ low := Nat.and_le_right
    dsimp [ls,low] at *
    omega
  have hs : ((lanes b32 z m &&& lanes b32 (fun _ => low) m) + lanes b32 (fun _ => low) m) =
      lanes b32 ls m := by
    rw [lanes_and 32 m (by decide) z (fun _ => low) hz hlo,←lanes_add]
  unfold mark
  rw [hs,Nat.testBit_and,Nat.testBit_and,Nat.testBit_xor]
  simp only [b32]
  rw [lane_bit 32 z hi (j:=31) (by decide) hz,
    lane_bit 32 (fun _ => high) hi (j:=31) (by decide) hhi,
    lane_bit 32 ls hi (j:=31) (by decide) hls,show ls i=low by dsimp [ls]; rw [he]; decide,he]
  decide
end OMA.AntisigmaEuler
end

section
namespace OMA.AntisigmaChunk
open OMA.AntisigmaEuler
private abbrev B := 2^32
private abbrev H := 2147483648
private abbrev L := 2147483647

theorem flags_mark {ext start m d i : ℕ} (hm : 0 < m) (hi : i < m)
    (a c : ℕ → ℕ) (ha : ext &&& ((1 <<< (32*m))-1) = lanes B a m)
    (hc : (ext >>> (32*d)) &&& ((1 <<< (32*m))-1) = lanes B c m)
    (hlo : ∀ j < m, a j + (d*j + (d*start + d*(d+1)/2)) ≤ H)
    (hhi : ∀ j < m, c j < H)
    (he : c i = a i+d*i+(d*start+d*(d+1)/2)) :
    (flags ext start m d).testBit (31+32*i) = true := by
  let rep := lanes B (fun _ => 1) m
  let idx := lanes B id m
  let v := d*start+d*(d+1)/2
  let z := fun j => H+c j-a j-(d*j+v)
  have hR : rep = ((1 <<< (32*m))-1)/4294967295 := by
    rw [show 1 <<< (32*m)=B^m by rw [Nat.one_shiftLeft,pow_mul]]
    exact lanes_ones (b:=B) (by decide) m
  have hI : idx = ((m-1)*(1 <<< (32*m))+1-rep)/4294967295 := by
    rw [show 1 <<< (32*m)=B^m by rw [Nat.one_shiftLeft,pow_mul]]
    exact lanes_index (b:=B) (by decide) m hm
  have hconst (x : ℕ) : lanes B (fun _ => x) m = x*rep := by
    simpa [rep] using lanes_scale B m x (fun _ => 1)
  have hidx : lanes B (fun j => d*j) m = d*idx := lanes_scale B m d id
  have hz : lanes B z m = H*rep + lanes B c m-lanes B a m-(d*idx+v*rep) := by
    have hs : lanes B z m + lanes B a m + lanes B (fun j => d*j + v) m =
        lanes B (fun j => H+c j) m := by
      rw [←lanes_add,←lanes_add]
      unfold lanes
      apply Finset.sum_congr rfl
      intro j hj
      have hl := hlo j (Finset.mem_range.mp hj)
      change a j + (d*j+v) ≤ H at hl
      congr 1
      dsimp [z]; omega
    rw [lanes_add B m (fun j => d*j) (fun _ => v),lanes_add B m (fun _ => H) c,
      hidx,hconst,hconst] at hs
    omega
  have hb : ∀ j < m, z j < 2^32 := by
    intro j hj
    have h := hhi j hj
    dsimp [z,H] at *
    omega
  have heq : z i=H := by dsimp [z,v]; omega
  unfold flags
  dsimp only
  rw [ha,hc,←hR,←hI]
  change (mark (H*rep+lanes B c m-lanes B a m-(d*idx+v*rep)) (H*rep) (L*rep)).testBit _ = _
  rw [←hz,←hconst,←hconst]
  exact mark_at z hi hb heq
end OMA.AntisigmaChunk
end

section
namespace OMA.AntisigmaChunk

def roots : List ℕ := [1,5,8585,16119,29886159]

private theorem fold_allowed (ns : List ℕ) (x start m i : ℕ)
    (h : (ns.foldl (fun v n : ℕ => if start ≤ n && n < start+m then
       v ||| (1 <<< (31+32*(n-start))) else v) x).testBit (31+32*i) = true) :
    x.testBit (31+32*i) = true ∨ start+i ∈ ns := by
  induction ns generalizing x with
  | nil => exact Or.inl h
  | cons n ns ih =>
    rw [List.foldl_cons] at h
    rcases ih _ h with u|u
    · by_cases range : start ≤ n ∧ n < start+m
      · simp [range.1,range.2,Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow] at u
        rcases u with p|p
        · exact Or.inl p
        · right
          exact List.mem_cons.mpr (Or.inl (by omega))
      · simp [range] at u
        exact Or.inl u
    · exact Or.inr (List.mem_cons_of_mem _ u)

theorem allowed_root {start m d i : ℕ} (hn : 0 < start+i)
    (h : (allowed start m d).testBit (31+32*i) = true) :
    d=1 ∧ start+i ∈ roots := by
  unfold allowed at h
  by_cases hd : d=1
  · rw [if_pos hd] at h
    obtain hh|hh := fold_allowed _ _ _ _ _ h
    · simp at hh
    · change start+i ∈ (0::roots) at hh
      rw [List.mem_cons] at hh
      exact ⟨hd,hh.resolve_left (by omega)⟩
  · rw [if_neg hd] at h
    split_ifs at h with hs
    · rw [Nat.one_shiftLeft,Nat.testBit_two_pow] at h
      have eq := of_decide_eq_true h
      omega
    · simp at h
end OMA.AntisigmaChunk
end

section
namespace OMA.AntisigmaChunk
open Finset OMA.AntisigmaEuler ArithmeticFunction OMA.S_oeis_a231364

private theorem shrink {s u l i N : ℕ} (hi : i<l) (hl : s+u+l ≤ N+1) : s+(u+i) ≤ N := by omega
private theorem clip {s N k : ℕ} (hs : s ≤ N) : s+min k (N-s) ≤ N := by
  have := Nat.min_le_right k (N-s)
  omega
private theorem pad {s d m U V : ℕ} (hd : d≤V) (hm : s+m≤U) : s+d+m≤U+V := by omega
private theorem permute {s i n : ℕ} (h : s+i=n) (d : ℕ) : s+d+i=n+d := by omega

set_option maxRecDepth 10000 in
private theorem block_slice {j u len : ℕ} (hj : j < 29) (hu : u+len ≤ 1048576+5)
    (hl : j*1048576+u+len ≤ 29886195) :
    ((baseChunk oddPack 20 j >>> (width*u)) &&& mask (width*len)) =
      lanes radix (fun i => sigma 1 (j*1048576+u+i)) len := by
  rw [slice_digits,baseChunk_correct hj]
  unfold lanes
  apply sum_congr rfl
  intro i hi
  have hi := mem_range.mp hi
  dsimp only
  congr 1
  unfold digit
  change lanes radix (fun k => val oddPack 0 (j*1048576+k)) (1048576+5) / radix^(u+i) % radix = _
  have hv (k : ℕ) (hk : k < 1048576+5) : val oddPack 0 (j*1048576+k) < radix :=
    val_lt (by simp only [pow_zero,one_mul]; omega)
  rw [lanes_digit (by decide) _ (by omega : u+i < 1048576+5) hv]
  have h := (val_real 0 (j*1048576+(u+i))).2 (shrink (N:=29886194) hi hl)
  simpa [Nat.add_assoc] using h

private theorem diff_sigma {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (hd5 : d ≤ 5)
    (he : antisigma n = antisigma (n+d)) :
    sigma 1 (n+d) = sigma 1 n + d*n + d*(d+1)/2 := by
  have f := antisigma_formula_twice hn
  have g := antisigma_formula_twice (n:=n+d) (by omega)
  rw [he] at f
  clear he
  interval_cases d <;> norm_num at f g ⊢ <;> nlinarith only [f,g]

private theorem est_lo {s k d : ℕ} (hs : s+k < 29886161) (hd : d≤5) :
    sigma 1 (s+k) + (d*k+(d*s+d*(d+1)/2)) ≤ 2147483648 := by
  have h := sigma_dyadic (n:=s+k) (t:=25) (by omega)
  interval_cases d <;> omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem root_in_block {n d j : ℕ} (hj : j < 29) (check_ok : check 20 j = true)
    (hN : n ≤ 29886160) (hn : 0<n) (hstart : j*1048576 ≤ n) (hend : n < (j+1)*1048576)
    (hd : 0<d) (hd5 : d ≤ 5) (heq : antisigma n=antisigma (n+d)) :
    d=1 ∧ n ∈ roots := by
  let start := j*1048576
  let m := min 1048576 (29886161-start)
  let i := n-start
  let ext := baseChunk oddPack 20 j
  let a := fun k => sigma 1 (start+k)
  let c := fun k => sigma 1 (start+d+k)
  have nval : start+i=n := by dsimp [i,start]; omega
  have hmn : m≤1048576 := Nat.min_le_left _ _
  have hmax : start+m≤29886161 := clip (k:=1048576)
    (Nat.le_trans hstart (Nat.le_trans hN (by decide)))
  have hi : i < m := by
    dsimp [m,i,start]
    rw [lt_min_iff]
    omega
  have hm : 0 < m := by omega
  have hA : ext &&& ((1 <<< (32*m))-1) = lanes radix a m := by
    have h := block_slice (j:=j) (u:=0) (len:=m) hj (by clear * - hmn; omega) ((pad (d:=0) (V:=5) (by decide) hmax).trans (by decide))
    simpa [width,mask,ext,a,start] using h
  have hC : (ext >>> (32*d)) &&& ((1 <<< (32*m))-1) = lanes radix c m :=
    block_slice hj (by clear * - hmn hd5; omega) ((pad hd5 hmax).trans (by decide))
  have eq : c i=a i+d*i+(d*start+d*(d+1)/2) := by
    have h := diff_sigma hn hd hd5 heq
    change sigma 1 (start+d+i)=sigma 1 (start+i)+d*i+(d*start+d*(d+1)/2)
    rw [permute nval d,nval,h,←nval,Nat.mul_add]
    omega
  have lo (k : ℕ) (hk : k < m) : a k + (d*k+(d*start+d*(d+1)/2)) ≤ 2147483648 :=
    est_lo (by clear * - hmax hk; omega) hd5
  have upper (k : ℕ) (hk : k < m) : c k < 2147483648 := by
    have h := sigma_dyadic (n:=start+d+k) (t:=25) (by clear * - hk hmax hd5; omega)
    dsimp [c]
    clear * - hk hmax hd5 h
    omega
  have bit := flags_mark hm hi a c hA hC lo upper eq
  change [1,2,3,4,5].all (fun d =>
    (flags ext start m d &&& allowed start m d) == flags ext start m d) = true at check_ok
  have flag := List.all_eq_true.mp check_ok d (by clear * - hd hd5; interval_cases d <;> decide)
  have hb := congrArg (fun t : ℕ => t.testBit (31+32*i)) (beq_iff_eq.mp flag)
  try dsimp only at hb
  rw [Nat.testBit_and,bit,Bool.true_and] at hb
  simpa only [nval] using allowed_root (by clear * - nval hn; omega : 0 < start+i) hb
end OMA.AntisigmaChunk
end

section
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def OMA.AntisigmaChunk.checkedBlock0 : OMA.AntisigmaChunk.check 20 0 = true := by decide +kernel
end

section
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def OMA.AntisigmaChunk.checkedBlock1 : OMA.AntisigmaChunk.check 20 1 = true := by decide +kernel
end

section
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def OMA.AntisigmaChunk.checkedBlock2 : OMA.AntisigmaChunk.check 20 2 = true := by decide +kernel
end

section
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def OMA.AntisigmaChunk.checkedBlock3 : OMA.AntisigmaChunk.check 20 3 = true := by decide +kernel
end

section
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def OMA.AntisigmaChunk.checkedBlock4 : OMA.AntisigmaChunk.check 20 4 = true := by decide +kernel
end

section
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def OMA.AntisigmaChunk.checkedBlock5 : OMA.AntisigmaChunk.check 20 5 = true := by decide +kernel
end

section
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def OMA.AntisigmaChunk.checkedBlock6 : OMA.AntisigmaChunk.check 20 6 = true := by decide +kernel
end

section
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def OMA.AntisigmaChunk.checkedBlock7 : OMA.AntisigmaChunk.check 20 7 = true := by decide +kernel
end

section
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def OMA.AntisigmaChunk.checkedBlock8 : OMA.AntisigmaChunk.check 20 8 = true := by decide +kernel
end

section
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def OMA.AntisigmaChunk.checkedBlock9 : OMA.AntisigmaChunk.check 20 9 = true := by decide +kernel
end

section
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def OMA.AntisigmaChunk.checkedBlock10 : OMA.AntisigmaChunk.check 20 10 = true := by decide +kernel
end

section
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def OMA.AntisigmaChunk.checkedBlock11 : OMA.AntisigmaChunk.check 20 11 = true := by decide +kernel
end

section
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def OMA.AntisigmaChunk.checkedBlock12 : OMA.AntisigmaChunk.check 20 12 = true := by decide +kernel
end

section
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def OMA.AntisigmaChunk.checkedBlock13 : OMA.AntisigmaChunk.check 20 13 = true := by decide +kernel
end

section
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def OMA.AntisigmaChunk.checkedBlock14 : OMA.AntisigmaChunk.check 20 14 = true := by decide +kernel
end

section
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def OMA.AntisigmaChunk.checkedBlock15 : OMA.AntisigmaChunk.check 20 15 = true := by decide +kernel
end

section
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def OMA.AntisigmaChunk.checkedBlock16 : OMA.AntisigmaChunk.check 20 16 = true := by decide +kernel
end

section
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def OMA.AntisigmaChunk.checkedBlock17 : OMA.AntisigmaChunk.check 20 17 = true := by decide +kernel
end

section
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def OMA.AntisigmaChunk.checkedBlock18 : OMA.AntisigmaChunk.check 20 18 = true := by decide +kernel
end

section
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def OMA.AntisigmaChunk.checkedBlock19 : OMA.AntisigmaChunk.check 20 19 = true := by decide +kernel
end

section
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def OMA.AntisigmaChunk.checkedBlock20 : OMA.AntisigmaChunk.check 20 20 = true := by decide +kernel
end

section
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def OMA.AntisigmaChunk.checkedBlock21 : OMA.AntisigmaChunk.check 20 21 = true := by decide +kernel
end

section
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def OMA.AntisigmaChunk.checkedBlock22 : OMA.AntisigmaChunk.check 20 22 = true := by decide +kernel
end

section
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def OMA.AntisigmaChunk.checkedBlock23 : OMA.AntisigmaChunk.check 20 23 = true := by decide +kernel
end

section
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def OMA.AntisigmaChunk.checkedBlock24 : OMA.AntisigmaChunk.check 20 24 = true := by decide +kernel
end

section
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def OMA.AntisigmaChunk.checkedBlock25 : OMA.AntisigmaChunk.check 20 25 = true := by decide +kernel
end

section
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def OMA.AntisigmaChunk.checkedBlock26 : OMA.AntisigmaChunk.check 20 26 = true := by decide +kernel
end

section
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def OMA.AntisigmaChunk.checkedBlock27 : OMA.AntisigmaChunk.check 20 27 = true := by decide +kernel
end

section
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 10000 in
def OMA.AntisigmaChunk.checkedBlock28 : OMA.AntisigmaChunk.check 20 28 = true := by decide +kernel
end

section
namespace OMA.AntisigmaChunk
open OMA.S_oeis_a231364
private theorem checked_block {j : ℕ} (hj : j < 29) : check 20 j = true := by
  interval_cases j
  · exact checkedBlock0
  · exact checkedBlock1
  · exact checkedBlock2
  · exact checkedBlock3
  · exact checkedBlock4
  · exact checkedBlock5
  · exact checkedBlock6
  · exact checkedBlock7
  · exact checkedBlock8
  · exact checkedBlock9
  · exact checkedBlock10
  · exact checkedBlock11
  · exact checkedBlock12
  · exact checkedBlock13
  · exact checkedBlock14
  · exact checkedBlock15
  · exact checkedBlock16
  · exact checkedBlock17
  · exact checkedBlock18
  · exact checkedBlock19
  · exact checkedBlock20
  · exact checkedBlock21
  · exact checkedBlock22
  · exact checkedBlock23
  · exact checkedBlock24
  · exact checkedBlock25
  · exact checkedBlock26
  · exact checkedBlock27
  · exact checkedBlock28

private theorem collision_root {n k : ℕ} (hn : 0<n) (hN : n≤29886160) (hl : n<k)
    (he : antisigma n=antisigma k) : k=n+1 ∧ n∈roots := by
  let j := n/1048576
  let d := k-n
  have hj : j<29 := by dsimp [j]; omega
  have hd : d≤5 := antisigma_distance_five hn hN hl he
  have he' : n+d=k := by dsimp [d]; omega
  have h := root_in_block (n:=n) (d:=d) (j:=j) hj (checked_block hj) hN hn
    (by dsimp [j]; omega) (by dsimp [j]; omega) (by dsimp [d]; omega) hd (by rw [he']; exact he)
  exact ⟨by omega,h.2⟩

theorem solved_a231364 : Nat.nth OMA.S_oeis_a231364.P 8 = 29886159 ∧ Nat.nth OMA.S_oeis_a231364.P 9 = 29886160 := by
  apply antisigma_indices_from_table
  intro n hN k _ hn hk hne he
  change n ∈ ({1,2,5,6,8585,8586,16119,16120,29886159,29886160}:Finset ℕ)
  rcases lt_or_gt_of_ne hne with hlt|hlt
  · have h := (collision_root hn hN hlt he).2
    simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at h
    simp only [Finset.mem_insert,Finset.mem_singleton]
    omega
  · obtain ⟨hn',h⟩ := collision_root hk (by omega) hlt he.symm
    simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at h
    simp only [Finset.mem_insert,Finset.mem_singleton]
    omega
end OMA.AntisigmaChunk
end

theorem oma_root_main_oeis_a231364 : type_of% @OMA.S_oeis_a231364.main := OMA.AntisigmaChunk.solved_a231364

theorem OMA.solution : OMA.R_oeis_a231364_R1.H1 :=
  oma_root_main_oeis_a231364.1
