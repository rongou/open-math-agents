import OMAReductions.R_OeisA227923_conjecture_3_R2_H2_R1
import Mathlib

/-
# The six-pair correlation estimate on 95 through 262144

Statement and sign decomposition by @Eloitor, following @perturbedmuffin.
Write x = i+1 and n-x = j+1. The four forms become 6i+5, 12i+11,
6j+7 and 6j+11. Each is at most 3145727. A bit sieve marks the
multiples of every possible small divisor q starting at q^3 or q^2.
The first test selects the rough set. On this set a number has positive
sign exactly when it passes the second test.

Separate each pair by its two signs. Expand each bit vector so that
its bits occupy the low positions of 26-bit digits. Multiplication now
counts all i+j=n-2 by convolution. We add a guard bit to each column,
prove that neither carry nor borrow crosses a column boundary, and test
the guard bits at positions 93 through 262142 simultaneously. All the
arithmetic is checked by the kernel.
-/

namespace SignCertificate1
open Finset


private def N : ℕ := 262144
private def width : ℕ := 26
private def high : ℕ := 33554432
private def span : ℕ := width*N
private def flat : ℕ := 2^N-1
private def full : ℕ := 2^span-1
private def lanes : ℕ := full/(2^width-1)

private def residue (a b q : ℕ) : ℕ := (((b*q%a+a)*q-b)/a)%q

private def flag (a b e q : ℕ) : ℕ :=
  let cut := (q^e+(a-1)-b)/a
  let r := residue a b q
  let g := N/q + 1
  (2^r * ((2^(q*g)-1)/(2^q-1))) &&& (flat ^^^ (2^cut-1))

private def candidates : List ℕ :=
  (List.range 1775).filter fun q => 5 ≤ q ∧ q%2 ≠ 0 ∧ q%3 ≠ 0

private def rule (a b e : ℕ) : ℕ :=
  flat ^^^ (candidates.foldr (fun q acc =>
    if q^e ≤ 3145727 then flag a b e q ||| acc else acc) 0)

private def stretch (s v : ℕ) : ℕ :=
  let p := 2*width*s
  let m := ((2^(width*s)-1)*((2^(p*(span/p+1))-1)/(2^p-1))) &&& full
  (v &&& m) ||| ((v <<< ((width-1)*s)) &&& (full ^^^ m))

private def expand (j m : ℕ) : ℕ :=
  (List.range j).foldr (fun i z => stretch (2^i) z) m

private def pack (m : ℕ) : ℕ := expand 18 m &&& lanes

private def gl : ℕ := rule 6 5 3 &&& rule 12 11 3
private def gr : ℕ := rule 6 7 3 &&& rule 6 11 3
private def lp : ℕ := gl &&& rule 6 5 2 &&& rule 12 11 2
private def rp : ℕ := gr &&& rule 6 7 2 &&& rule 6 11 2
private def lm : ℕ := gl &&& (flat ^^^ rule 6 5 2) &&& (flat ^^^ rule 12 11 2)
private def rm : ℕ := gr &&& (flat ^^^ rule 6 7 2) &&& (flat ^^^ rule 6 11 2)
private def lx : ℕ := gl &&& (rule 6 5 2 ^^^ rule 12 11 2)
private def rx : ℕ := gr &&& (rule 6 7 2 ^^^ rule 6 11 2)
private def leq : ℕ := lp ||| lm
private def req : ℕ := rp ||| rm

private def every : ℕ := pack gl * pack gr
private def same : ℕ := pack lp * pack rp + pack lm * pack rm
private def mixed : ℕ := pack lx * pack req + pack leq * pack rx
private def guard : ℕ := high * ((2^(width*(2*N))-1)/(2^width-1))
private def window : ℕ :=
  high * (((2^(width*(N-1))-1)/(2^width-1)) ^^^ ((2^(width*93)-1)/(2^width-1)))

/- A p-bit word repeated g times is multiplication by a geometric sum.
This lets the kernel intersect whole intervals with one bit operation. -/
private lemma tile (p g v j : ℕ) (hp : 0 < p) (hv : v < 2^p)
    (hj : j < p*g) :
    Nat.testBit (v * ((2^(p*g)-1)/(2^p-1))) j = v.testBit (j%p) := by
  have step (n : ℕ) :
      (2^(p*(n+1))-1)/(2^p-1) = 2^p * ((2^(p*n)-1)/(2^p-1)) + 1 := by
    have pos : 1 < (2:ℕ)^p := one_lt_pow₀ (by decide) hp.ne'
    have dvd : 2^p-1 ∣ (2:ℕ)^(p*n)-1 := by
      rw [pow_mul]
      exact Nat.sub_one_dvd_pow_sub_one _ _
    apply Nat.div_eq_of_eq_mul_right (by omega)
    rw [Nat.mul_add (2^p-1), mul_one, mul_left_comm, Nat.mul_div_cancel' dvd,
      Nat.mul_succ, pow_add, mul_comm (2^(p*n)), Nat.mul_sub, mul_one]
    have h : 2^p ≤ (2:ℕ)^p * 2^(p*n) := Nat.le_mul_of_pos_right _ (by positivity)
    omega
  induction g generalizing j with
  | zero => simp at hj
  | succ g ih =>
    rw [step, Nat.mul_add, mul_one, mul_left_comm, Nat.testBit_two_pow_mul_add _ hv]
    split
    · next h => rw [Nat.mod_eq_of_lt h]
    · next h =>
      rw [Nat.mul_succ] at hj
      rw [ih _ (by omega), ← Nat.mod_eq_sub_mod (by omega : j ≥ p)]

private def allowed (a b : ℕ) : Prop :=
  (a = 6 ∧ b = 5) ∨ (a = 12 ∧ b = 11) ∨ (a = 6 ∧ b = 7) ∨ (a = 6 ∧ b = 11)

private lemma small (a b i : ℕ) (h : allowed a b) (hi : i<N) :
    0 < a ∧ 1 < a*i+b ∧ a*i+b ≤ 3145727 ∧
    ¬ 2 ∣ a*i+b ∧ ¬ 3 ∣ a*i+b := by
  unfold N at hi
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private lemma roots (a b : ℕ) (h : allowed a b) :
    ∀ q : Fin 1775, 5 ≤ q.val → q.val%2 ≠ 0 → q.val%3 ≠ 0 →
      q.val.gcd a = 1 ∧ q.val ∣ a*residue a b q.val+b := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel

private lemma flag_correct (a b e q i : ℕ) (h : allowed a b) (hq : q ∈ candidates)
    (hi : i<N) : (flag a b e q).testBit i = true ↔ q ∣ a*i+b ∧ q^e ≤ a*i+b := by
  have ha := (small a b i h hi).1
  simp only [candidates,List.mem_filter,List.mem_range,decide_eq_true_eq] at hq
  obtain ⟨hmax,h5,h2,h3⟩ := hq
  have hp : 0 < q := by omega
  have hr : residue a b q < q := Nat.mod_lt _ hp
  obtain ⟨hc,hd⟩ : q.gcd a = 1 ∧ q ∣ a*residue a b q+b :=
    roots a b h ⟨q,hmax⟩ h5 h2 h3
  have ed : residue a b q = i%q ↔ q ∣ a*i+b := by
    have m := Nat.modEq_zero_iff_dvd.mpr hd
    constructor
    · intro eq
      have hi' : i ≡ residue a b q [MOD q] := by
        change i%q = residue a b q%q
        rw [Nat.mod_eq_of_lt hr,eq]
      exact Nat.modEq_zero_iff_dvd.mp (((hi'.mul_left a).add_right b).trans m)
    · intro hit
      have e' := (Nat.modEq_zero_iff_dvd.mpr hit).trans m.symm
      have u : i ≡ residue a b q [MOD q] := Nat.ModEq.cancel_left_of_coprime hc
        (Nat.ModEq.add_right_cancel (Nat.ModEq.refl b) e')
      exact (Nat.mod_eq_of_lt hr).symm.trans u.symm
  have cut : (q^e+(a-1)-b)/a ≤ i ↔ q^e ≤ a*i+b := by
    rw [← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul ha,Nat.succ_mul,mul_comm i a]
    omega
  unfold flag
  dsimp only
  rw [Nat.testBit_and, tile _ _ _ _ hp (Nat.pow_lt_pow_right (by decide) hr)
        (hi.trans (Nat.lt_mul_div_succ N hp)),Nat.testBit_two_pow,Nat.testBit_xor]
  simp only [flat,Nat.testBit_two_pow_sub_one,decide_eq_true hi,Bool.and_eq_true,
    decide_eq_true_eq,ed]
  by_cases g : i < (q^e+(a-1)-b)/a
  · simp [g,← cut,not_le.mpr g]
  · simp [g,← cut,le_of_not_gt g]

private lemma hits (a b e i : ℕ) (h : allowed a b) (hi : i < N) (xs : List ℕ)
    (hx : ∀ q ∈ xs, q ∈ candidates) :
    Nat.testBit (xs.foldr (fun q acc =>
      if q^e ≤ 3145727 then flag a b e q ||| acc else acc) 0) i = true ↔
    ∃ q ∈ xs, q ∣ a*i+b ∧ q^e ≤ a*i+b := by
  induction xs with
  | nil => simp
  | cons q xs ih =>
    have head := hx q (List.mem_cons_self ..)
    have tail := ih (fun t ht => hx t (List.mem_cons_of_mem q ht))
    have hm := (small a b i h hi).2.2.1
    rw [List.foldr_cons]
    by_cases le : q^e ≤ 3145727
    · rw [if_pos le,Nat.testBit_or,Bool.or_eq_true_iff,flag_correct a b e q i h head hi,tail]
      simp
    · rw [if_neg le,tail]
      simp [show ¬ q^e ≤ a*i+b by omega]

private lemma rule_correct (a b e i : ℕ) (h : allowed a b) (hi : i<N) (he : 2 ≤ e) :
    (rule a b e).testBit i = true ↔ a*i+b < (a*i+b).minFac^e := by
  obtain ⟨_,h1,hh,ht,hu⟩ := small a b i h hi
  have direct : (∃ q ∈ candidates, q ∣ a*i+b ∧ q^e ≤ a*i+b) ↔
      (a*i+b).minFac^e ≤ a*i+b := by
    constructor
    · rintro ⟨q,hq,hd,le⟩
      simp only [candidates,List.mem_filter,List.mem_range,decide_eq_true_eq] at hq
      exact (Nat.pow_le_pow_left (Nat.minFac_le_of_dvd (by omega) hd) e).trans le
    · intro le
      let q := (a*i+b).minFac
      have hd : q ∣ a*i+b := Nat.minFac_dvd _
      have lo : 2 ≤ q := (Nat.minFac_prime h1.ne').two_le
      have t : ¬ 2 ∣ q := fun d => ht (d.trans hd)
      have u : ¬ 3 ∣ q := fun d => hu (d.trans hd)
      have m : q < 1775 := by
        by_contra! hq
        have f := (Nat.pow_le_pow_left hq 2).trans (Nat.pow_le_pow_right (by omega) he)
        exact (by decide : ¬ 1775^2 ≤ (3145727:ℕ)) (f.trans (le.trans hh))
      refine ⟨q,?_,hd,le⟩
      simp only [candidates,List.mem_filter,List.mem_range,decide_eq_true_eq]
      omega
  have z := (hits a b e i h hi candidates (fun _ => id)).trans direct
  rw [rule,Nat.testBit_xor,flat,Nat.testBit_two_pow_sub_one,decide_eq_true hi]
  rw [← not_le, ← z]
  simp

private lemma cofactor {m : ℕ} (hm : 1 < m) (hc : m < m.minFac^3) :
    (m/m.minFac).Prime ↔ ¬ m < m.minFac^2 := by
  have hp := Nat.minFac_prime hm.ne'
  have hv := Nat.mul_div_cancel' (Nat.minFac_dvd m)
  constructor
  · intro h
    have np : ¬ m.Prime := by
      intro prime
      rw [(Nat.prime_def_minFac.mp prime).2,Nat.div_self prime.pos] at h
      exact Nat.not_prime_one h
    exact not_lt_of_ge (Nat.minFac_sq_le_self (by omega) np)
  · intro hn
    have np : ¬ m.Prime := by
      intro prime
      rw [(Nat.prime_def_minFac.mp prime).2] at hn
      exact hn (by nlinarith)
    let v := m/m.minFac
    have v1 : 1 < v := hp.one_lt.trans_le (Nat.minFac_le_div (by omega) np)
    by_contra nv
    have dv : v ∣ m := ⟨m.minFac,hv.symm.trans (mul_comm ..)⟩
    have le : m.minFac ≤ v.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime v1.ne').two_le
      ((Nat.minFac_dvd v).trans dv)
    have hv2 : m.minFac^2 ≤ v :=
      (Nat.pow_le_pow_left le 2).trans (Nat.minFac_sq_le_self (by omega) nv)
    apply hc.not_ge
    rw [pow_succ']
    exact (Nat.mul_le_mul_left _ hv2).trans_eq hv

/- Dilation by 26, in 18 block shuffles. At step s, the desired bit
is in a block of s consecutive bits followed by 25s padding positions.
No assumption is needed on the padding. The final mask removes it. -/
private def pos (s i : ℕ) := width*i - (width-1)*(i%s)

private lemma stretch_bit (s x i : ℕ) (hi : i < N) (hs : 0 < s) :
    Nat.testBit (stretch s x) (pos s i) = x.testBit (pos (2*s) i) := by
  let p := 2*width*s
  let j := pos s i
  let r := i % (2*s)
  let q := i / (2*s)
  have small : r < 2*s := Nat.mod_lt _ (by omega)
  have split : 2*s*q+r = i := Nat.div_add_mod i (2*s)
  have rem : i%s = r%s := (Nat.mod_mod_of_dvd i (dvd_mul_left _ 2)).symm
  have hj : j < span := by dsimp [j,pos,span,width]; omega
  have hp : 0 < p := by dsimp [p,width]; omega
  have hb : 2^(width*s)-1 < (2:ℕ)^p := by
    have h : width*s < p := by dsimp [width,p]; omega
    have := Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) h
    exact lt_of_le_of_lt (Nat.sub_le ..) this
  have hbase : p*q = 26*(2*s*q) := by dsimp [p,width]; ring
  have ht : pos (2*s) i = p*q+r := by
    change 26*i - 25*r = _
    omega
  have mod' (t : ℕ) (h : t < p) : (p*q+t)%p = t := by
    rw [add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]
  have both : Nat.testBit full j = true := by
    rw [full,Nat.testBit_two_pow_sub_one,decide_eq_true hj]
  let m := ((2^(width*s)-1)*((2^(p*(span/p+1))-1)/(2^p-1))) &&& full
  have bit : m.testBit j = decide (j%p < width*s) := by
    dsimp only [m]
    rw [Nat.testBit_and,tile p _ _ _ hp hb (hj.trans (Nat.lt_mul_div_succ span hp)),
      Nat.testBit_two_pow_sub_one,both,Bool.and_true]
  change Nat.testBit ((x &&& m) ||| ((x <<< ((width-1)*s)) &&& (full ^^^ m))) j = _
  rw [Nat.testBit_or,Nat.testBit_and x m,Nat.testBit_and _ (full ^^^ m),
    Nat.testBit_xor full m,both,bit,Nat.testBit_shiftLeft]
  by_cases low : r < s
  · have h : j = p*q+r := by
      change 26*i - 25*(i%s) = _
      rw [rem,Nat.mod_eq_of_lt low]
      omega
    have yes : j%p < width*s := by
      rw [h,mod' r (by dsimp [p,width]; omega)]
      dsimp [width]; omega
    rw [decide_eq_true yes]
    simp [h.trans ht.symm]
  · have h : j = p*q+(width*s+(r-s)) := by
      change 26*i - 25*(i%s) = p*q+(26*s+(r-s))
      rw [rem,Nat.mod_eq_sub_mod (by omega : r ≥ s),Nat.mod_eq_of_lt (by omega : r-s < s)]
      omega
    have no : ¬ j%p < width*s := by
      rw [h,mod' _ (by dsimp [p,width]; omega)]
      exact Nat.not_lt.mpr (Nat.le_add_right ..)
    have ge : j ≥ (width-1)*s := by dsimp [width] at h ⊢; omega
    have sub : j-(width-1)*s = pos (2*s) i := by dsimp [width] at h ⊢; omega
    simp [no,ge,sub]

private lemma spread (n m i : ℕ) (hi : i < N) :
    (expand n m).testBit (width*i) = m.testBit (pos (2^n) i) := by
  induction n generalizing m with
  | zero => simp [expand,pos,Nat.mod_one]
  | succ n ih =>
    have eq : expand (n+1) m = expand n (stretch (2^n) m) := by
      simp [expand,List.range_succ,List.foldr_append]
    rw [eq,ih,stretch_bit _ _ _ hi (by positivity),pow_succ']

private lemma expanded (m i : ℕ) (hi : i < N) :
    (expand 18 m).testBit (width*i) = m.testBit i := by
  rw [spread 18 m i hi,pos,Nat.mod_eq_of_lt (show i < 2^18 from hi)]
  change Nat.testBit m (26*i-25*i) = _
  congr 1
  omega

/- Arithmetic in base 2^26. In particular, an integer product below
represents an ordinary convolution, with explicit control of carries. -/
private def series (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ i ∈ range n, f i * (2^width)^i

private lemma series_succ (n : ℕ) (f : ℕ → ℕ) :
    series (n+1) f = 2^width * series n (fun i => f (i+1)) + f 0 := by
  rw [series,series,sum_range_succ',mul_sum,pow_zero,mul_one]
  apply congrArg (· + f 0)
  apply sum_congr rfl
  intro i _
  rw [pow_succ]
  ring

private lemma series_bit (n : ℕ) (f : ℕ → ℕ) (h : ∀ i < n, f i < 2^width)
    (i r : ℕ) (hr : r < width) : Nat.testBit (series n f) (width*i+r) =
    if i<n then (f i).testBit r else false := by
  induction n generalizing i f with
  | zero => simp [series]
  | succ n ih =>
    rw [series_succ,Nat.testBit_two_pow_mul_add _ (h 0 (by omega))]
    cases i with
    | zero => simp [hr]
    | succ i =>
      rw [Nat.mul_succ,if_neg (by omega : ¬ width*i+width+r < width),
        show width*i+width+r-width=width*i+r by omega]
      rw [ih (fun j => f (j+1)) (fun j hj => h (j+1) (by omega)) i]
      simp

private lemma geom (n : ℕ) :
    (2^(width*n)-1)/(2^width-1) = series n (fun _ => 1) := by
  apply Nat.div_eq_of_eq_mul_right (by decide)
  rw [pow_mul]
  induction n with
  | zero => simp [series]
  | succ n ih =>
    have h : 0 < (2^width : ℕ)^n := by positivity
    rw [series_succ,pow_succ',Nat.mul_add (2^width-1),mul_one,mul_left_comm,← ih,
      Nat.mul_sub,mul_one]
    have := Nat.le_mul_of_pos_right (2^width) h
    have : 0 < (2:ℕ)^width := by positivity
    omega

private lemma lanes_bit (n i r : ℕ) (hr : r < width) :
    Nat.testBit ((2^(width*n)-1)/(2^width-1)) (width*i+r) =
      (decide (i<n) && decide (0=r)) := by
  rw [geom,series_bit _ _ (by intros; exact (by decide : 1 < (2:ℕ)^width)) i r hr]
  have h : Nat.testBit 1 r = decide (0=r) := by
    simpa using (Nat.testBit_two_pow (n:=0) (m:=r))
  by_cases hi : i<n <;> simp [hi,h]

private def digit (m i : ℕ) : ℕ := if m.testBit i then 1 else 0

private lemma digit_le (m i : ℕ) : digit m i ≤ 1 := by unfold digit; split <;> decide

private lemma pack_eq (m : ℕ) : pack m = series N (digit m) := by
  have eq (i r : ℕ) (hr : r<width) :
      Nat.testBit (pack m) (width*i+r) = Nat.testBit (series N (digit m)) (width*i+r) := by
    rw [pack,lanes,full,span,Nat.testBit_and,lanes_bit _ i r hr,
      series_bit N _ (fun i _ => (digit_le m i).trans_lt (by decide)) i r hr]
    by_cases hi : i < N
    · by_cases h : r = 0
      · subst r
        simp only [Nat.add_zero,expanded m i hi, decide_eq_true hi,if_pos hi]
        unfold digit
        cases m.testBit i <;> decide
      · have d : digit m i < 2^r :=
          (digit_le m i).trans_lt (one_lt_pow₀ (by decide) h)
        simp [hi,Ne.symm h,Nat.testBit_lt_two_pow d]
    · simp [hi]
  apply Nat.eq_of_testBit_eq
  intro j
  simpa only [Nat.div_add_mod] using eq (j/width) (j%width) (Nat.mod_lt _ (by decide))

private lemma window_bit (i : ℕ) (lo : 93 ≤ i) (hi : i < N-1) :
    window.testBit (width*i+25) = true := by
  unfold window
  have a := lanes_bit (N-1) i 0 (by decide)
  have b := lanes_bit 93 i 0 (by decide)
  simp only [Nat.add_zero] at a b
  rw [show high = 2^25 by decide,mul_comm,Nat.testBit_mul_two_pow,
    Nat.add_sub_cancel,Nat.testBit_xor,a,b]
  simp [hi,not_lt.mpr lo]

private def pairs (L n : ℕ) : Finset (ℕ × ℕ) :=
  (range L ×ˢ range L).filter fun t => t.1+t.2 = n

private def cell (a b : ℕ) (t : ℕ × ℕ) := digit a t.1 * digit b t.2
private def conv (L a b n : ℕ) := ∑ t ∈ pairs L n, cell a b t

private lemma product_formula (L a b : ℕ) :
    series L (digit a) * series L (digit b) = series (2*L) (conv L a b) := by
  let f (t : ℕ × ℕ) := cell a b t * (2^width)^(t.1+t.2)
  have prod : series L (digit a) * series L (digit b) = ∑ t ∈ range L ×ˢ range L, f t := by
    rw [series,series,sum_product,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    dsimp [f,cell]
    rw [pow_add]
    ac_rfl
  have toRange (t : ℕ × ℕ) (ht : t ∈ range L ×ˢ range L) : t.1+t.2 ∈ range (2*L) := by
    simp only [mem_product,mem_range] at ht ⊢
    omega
  rw [prod, ← sum_fiberwise_of_maps_to (g:=fun t : ℕ × ℕ => t.1+t.2) toRange f,series]
  apply sum_congr rfl
  intro n _
  rw [conv,sum_mul]
  apply sum_congr rfl
  intro t ht
  have e : t.1+t.2 = n := (mem_filter.mp ht).2
  exact congrArg (fun k => cell a b t * (2^width)^k) e

private lemma convolution (a b : ℕ) :
    pack a * pack b = series (2*N) (conv N a b) := by
  rw [pack_eq,pack_eq]
  exact product_formula N a b

private lemma conv_bound (L a b n : ℕ) : conv L a b n ≤ L := by
  have size : (pairs L n).card ≤ (range L).card := by
    apply card_le_card_of_injOn Prod.fst
    · intro i hi
      change i ∈ pairs L n at hi
      unfold pairs at hi
      exact (mem_product.mp (mem_filter.mp hi).1).1
    · rintro ⟨x,y⟩ h ⟨u,v⟩ hh e
      simp only [SetLike.mem_coe,pairs,mem_filter,mem_product,mem_range] at h hh
      have q : x+y=n := h.2
      have r : u+v=n := hh.2
      change x=u at e
      exact Prod.ext e (show y=v by omega)
  calc
    conv L a b n ≤ ∑ _t ∈ pairs L n, (1:ℕ) := sum_le_sum (by
      intro t _
      exact (Nat.mul_le_mul (digit_le a t.1) (digit_le b t.2)).trans (by decide))
    _ ≤ L := by simpa using size

private lemma add_series (n : ℕ) (f g : ℕ → ℕ) : series n (fun i => f i+g i) =
    series n f + series n g := by
  simp only [series,add_mul,sum_add_distrib]

private lemma scale (n a : ℕ) (f : ℕ → ℕ) :
    series n (fun i => a*f i) = a*series n f := by
  simp only [series,mul_sum,mul_assoc]

private lemma sub_series (n : ℕ) (f g : ℕ → ℕ) (h : ∀ i, g i ≤ f i) :
    series n (fun i => f i - g i) = series n f - series n g := by
  apply Nat.eq_sub_of_add_eq
  rw [← add_series]
  exact congrArg (series n) (funext fun i => Nat.sub_add_cancel (h i))

private lemma carry (pos neg : ℕ → ℕ) (P Q : ℕ)
    (p : P = series (2*N) pos) (q : Q = series (2*N) neg)
    (pmax : ∀ i, pos i < high) (qmax : ∀ i, neg i < high)
    (pass : (guard+P-Q) &&& window = window)
    (i : ℕ) (lo : 93 ≤ i) (hi : i < N-1) : neg i ≤ pos i := by
  have guard_eq : guard = series (2*N) (fun _ => high) := by
    rw [guard,geom,← scale]
    simp
  let v := fun j => high + pos j - neg j
  have eq : guard+P-Q = series (2*N) v := by
    rw [guard_eq,p,q,← add_series,← sub_series]
    intro j
    have := qmax j
    omega
  have small (j : ℕ) (_ : j<2*N) : v j < 2^width := by
    have h := pmax j
    dsimp only [v]
    rw [show 2^width = 2*high by decide]
    omega
  have m := congrArg (fun a => Nat.testBit a (width*i+25)) pass
  change ((guard+P-Q) &&& window).testBit (width*i+25) = _ at m
  rw [Nat.testBit_and,eq,window_bit i lo hi,series_bit _ _ small i _ (by decide),
    if_pos (by omega : i < 2*N),Bool.and_true] at m
  have got : (v i).testBit 25 = true := m
  by_contra! bad
  have low : v i < 2^25 := by
    change high + pos i - neg i < high
    have := qmax i
    omega
  rw [Nat.testBit_lt_two_pow low] at got
  exact (by decide : false ≠ true) got

private lemma regroup (L : ℕ) (f : ℕ × ℕ → ℤ) (n : ℕ) (lo : 2 ≤ n) (hi : n ≤ L) :
    ∑ t ∈ pairs L (n-2), f t = ∑ x ∈ Ico 1 n, f (x-1,n-x-1) := by
  symm
  refine sum_bij (fun x _ => (x-1,n-x-1)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x hx
    simp only [mem_Ico,pairs,mem_filter,mem_product,mem_range] at hx ⊢
    omega
  · intro x hx y hy he
    simp only [mem_Ico,Prod.mk.injEq] at hx hy he
    omega
  · rintro ⟨i,j⟩ h
    simp only [pairs,mem_filter,mem_product,mem_range] at h
    refine ⟨i+1,mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩
    exact Prod.ext rfl (by dsimp; omega)

private def form (n x : ℕ) (k : Fin 4) : ℕ := match k with
  | 0 => 6*x-1
  | 1 => 12*x-1
  | 2 => 6*(n-x)+1
  | 3 => 6*(n-x)+5

private abbrev nice (m : ℕ) := 1 < m ∧ m < m.minFac^3
private abbrev live (n x : ℕ) := ∀ k : Fin 4, nice (form n x k)
private def parity (m : ℕ) : ℤ := if (m/m.minFac).Prime then -1 else 1
private def pm (b : Bool) : ℤ := if b then 1 else -1
private def ind (b : Bool) : ℕ := if b then 1 else 0
private lemma digit_ind (m i : ℕ) : digit m i = ind (m.testBit i) := rfl

private lemma cube_test (a b i : ℕ) (h : allowed a b) (hi : i<N) :
    (rule a b 3).testBit i = true ↔ nice (a*i+b) := by
  rw [rule_correct a b 3 i h hi (by decide)]
  exact (and_iff_right (small a b i h hi).2.1).symm

private lemma square_test (a b i : ℕ) (h : allowed a b) (hi : i<N)
    (pass : nice (a*i+b)) :
    parity (a*i+b) = pm ((rule a b 2).testBit i) := by
  unfold parity pm
  have u := cofactor pass.1 pass.2
  have v := rule_correct a b 2 i h hi (by decide)
  by_cases lt : a*i+b < (a*i+b).minFac^2
  · rw [if_neg (fun hp => u.mp hp lt),if_pos (v.mpr lt)]
  · rw [if_pos (u.mpr lt),if_neg (v.not.mpr lt)]

private def six (a b c d : ℤ) := a*b+a*c+a*d+b*c+b*d+c*d

private def gain (t : ℕ × ℕ) : ℕ :=
  16*(cell lp rp t + cell lm rm t) + 4*(cell lx req t + cell leq rx t)

private def loss (t : ℕ × ℕ) : ℕ := 3*cell gl gr t

private def score (t : ℕ × ℕ) : ℤ := (gain t : ℤ) - loss t

/- The six pair products have sum 6, 0, or -2 according as all signs
agree, one sign is exceptional, or two signs are positive. -/
private lemma truth : ∀ l r a b c d : Bool,
    let pp := l && a && b
    let nn := l && (true ^^ a) && (true ^^ b)
    let xx := l && (a ^^ b)
    let qq := r && c && d
    let mm := r && (true ^^ c) && (true ^^ d)
    let yy := r && (c ^^ d)
    ((16*(ind pp * ind qq + ind nn * ind mm) +
      4*(ind xx * ind (qq || mm) + ind (pp || nn) * ind yy) : ℕ) : ℤ) -
      ((3*(ind l * ind r) : ℕ) : ℤ) =
    if l && r then 1+2*six (pm a) (pm b) (pm c) (pm d) else 0 := by
  decide +kernel

private def term (n x : ℕ) : ℤ := six (parity (form n x 0)) (parity (form n x 1))
    (parity (form n x 2)) (parity (form n x 3))

private lemma interpret (n x : ℕ) (hx : x ∈ Ico 1 n) (hn : n ≤ N) :
    score (x-1,n-x-1) = if live n x then 1+2*term n x else 0 := by
  let i := x-1
  let j := n-x-1
  have lb := (mem_Ico.mp hx).1
  have ub := (mem_Ico.mp hx).2
  have hi : i < N := by dsimp [i]; omega
  have hj : j < N := by dsimp [j]; omega
  have a : form n x 0 = 6*i+5 := by change 6*x-1 = 6*(x-1)+5; omega
  have b : form n x 1 = 12*i+11 := by change 12*x-1 = 12*(x-1)+11; omega
  have c : form n x 2 = 6*j+7 := by change 6*(n-x)+1 = 6*(n-x-1)+7; omega
  have d : form n x 3 = 6*j+11 := by change 6*(n-x)+5 = 6*(n-x-1)+11; omega
  have h1 : allowed 6 5 := by unfold allowed; decide
  have h2 : allowed 12 11 := by unfold allowed; decide
  have h3 : allowed 6 7 := by unfold allowed; decide
  have h4 : allowed 6 11 := by unfold allowed; decide
  have h : (gl.testBit i && gr.testBit j) = true ↔ live n x := by
    rw [Bool.and_eq_true,gl,gr,Nat.testBit_and,Nat.testBit_and,
      Bool.and_eq_true,Bool.and_eq_true,cube_test _ _ _ h1 hi,cube_test _ _ _ h2 hi,
      cube_test _ _ _ h3 hj,cube_test _ _ _ h4 hj,← a,← b,← c,← d]
    constructor
    · rintro ⟨⟨aa,bb⟩,cc,dd⟩ k
      fin_cases k
      · exact aa
      · exact bb
      · exact cc
      · exact dd
    · exact fun u => ⟨⟨u 0,u 1⟩,u 2,u 3⟩
  change score (i,j) = _
  have eq := truth (gl.testBit i) (gr.testBit j) ((rule 6 5 2).testBit i)
    ((rule 12 11 2).testBit i) ((rule 6 7 2).testBit j) ((rule 6 11 2).testBit j)
  have fi : flat.testBit i = true := by rw [flat,Nat.testBit_two_pow_sub_one,decide_eq_true hi]
  have fj : flat.testBit j = true := by rw [flat,Nat.testBit_two_pow_sub_one,decide_eq_true hj]
  simp only [score,gain,loss,cell,digit_ind,leq,req,lx,rx,lp,rp,lm,rm,
    Nat.testBit_and,Nat.testBit_xor,Nat.testBit_or,fi,fj]
  refine eq.trans ?_
  by_cases ok : live n x
  · rw [if_pos (h.mpr ok), if_pos ok, term,a,b,c,d]
    rw [square_test _ _ _ h1 hi (a ▸ ok 0),square_test _ _ _ h2 hi (b ▸ ok 1),
      square_test _ _ _ h3 hj (c ▸ ok 2),square_test _ _ _ h4 hj (d ▸ ok 3)]
  · rw [if_neg (h.not.mpr ok),if_neg ok]

private def wins (i : ℕ) :=
  16*(conv N lp rp i + conv N lm rm i) + 4*(conv N lx req i + conv N leq rx i)
private def losses (i : ℕ) := 3*conv N gl gr i

private lemma bounds (i : ℕ) : wins i < high ∧ losses i < high := by
  have le (a b : ℕ) : conv N a b i ≤ 262144 := conv_bound N a b i
  have a := le lp rp
  have b := le lm rm
  have c := le lx req
  have d := le leq rx
  have t := le gl gr
  unfold wins losses high
  omega

private lemma local_sum (n : ℕ) :
    ∑ t ∈ pairs N n, score t = (wins n : ℤ) - losses n := by
  unfold score
  rw [sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum]
  simp only [wins,losses,conv,gain,loss,sum_add_distrib,← mul_sum]

private lemma neutral
    (pass : (guard + (16*same + 4*mixed) - 3*every) &&& window = window)
    (n : ℕ) (lo : 94 < n) (hi : n ≤ N) :
    0 ≤ ∑ t ∈ pairs N (n-2), score t := by
  have p : 16*same + 4*mixed = series (2*N) wins := by
    unfold wins same mixed
    rw [add_series,scale,scale,add_series,add_series]
    simp only [convolution]
  have q : 3*every = series (2*N) losses := by
    unfold losses every
    rw [scale,convolution]
  have e := carry wins losses _ _ p q (fun i => (bounds i).1)
    (fun i => (bounds i).2) pass (n-2) (by omega) (by omega)
  rw [local_sum,sub_nonneg]
  exact_mod_cast e

private lemma final_bound
    (pass : (guard + (16*same + 4*mixed) - 3*every) &&& window = window)
    (n : ℕ) (lo : 94 < n) (hi : n ≤ N) :
    -(((Ico 1 n).filter (live n)).card : ℤ) ≤
      2*∑ x ∈ (Ico 1 n).filter (live n), term n x := by
  have e := neutral pass n lo hi
  rw [regroup N score n (by omega) hi] at e
  have eq : ∑ x ∈ Ico 1 n, score (x-1,n-x-1) =
      ∑ x ∈ (Ico 1 n).filter (live n), (1 + 2*term n x) := by
    rw [sum_filter]
    exact sum_congr rfl (fun x hx => interpret n x hx hi)
  rw [eq,sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,mul_one] at e
  omega

set_option maxRecDepth 18000 in
set_option maxHeartbeats 80000000 in
private theorem acceptance :
    ((guard + (16 * same + 4 * mixed) - 3 * every) &&& window) = window := by
  decide +kernel


end SignCertificate1

theorem OMA.solution : OMA.R_OeisA227923_conjecture_3_R2_H2_R1.H1 := by
  exact SignCertificate1.final_bound SignCertificate1.acceptance
