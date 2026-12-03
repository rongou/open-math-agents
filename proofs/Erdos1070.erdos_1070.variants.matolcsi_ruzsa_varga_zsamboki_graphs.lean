import FormalConjectures.ErdosProblems.«1070»
import Mathlib

/-!
Self-contained proof of `Erdos1070.erdos_1070.variants.matolcsi_ruzsa_varga_zsamboki_graphs`.

Combines the merged 29-vertex integer dual certificate (Dúcz-Varga, arXiv:2606.28157) and
geometric averaging argument (Matolcsi-Ruzsa-Varga-Zsámboki, arXiv:2311.10069) to obtain a
nonempty finite plane configuration with unit-distance independence ratio strictly below 1/4,
which directly satisfies the bound (1/4 + ε) * |X| for every ε > 0.

Credits for merged formalization components adapted into this self-contained proof:
- @ysanatomic (PR #5286 Erdos1070.erdos_1070.parts.ii.R1 and PR #5657 Erdos1070.erdos_1070.parts.ii.R1.H2)
- @Genbox (PR #8732 Erdos1070.erdos_1070.parts.ii.R1.H1)
-/

namespace OMA.R_Erdos1070_erdos_1070_parts_ii_R1

open BigOperators

def H1 : Prop := by
  classical
  exact ∃ p : Fin 29 → ℂ, ∃ C : List (ℤ × Finset (Fin 29) × Finset (Fin 29)),
    (∀ r ∈ C, ∃ a b : ℂ, ‖a‖ = 1 ∧
      (r.2.1.image (fun i ↦ a * p i + b) = r.2.2.image p ∨
        r.2.1.image (fun i ↦ a * (star (p i)) + b) = r.2.2.image p)) ∧
    ∃ D N : ℤ, 0 < D ∧ 4 * D < N ∧
    ∀ I : Finset (Fin 29), (∀ i ∈ I, ∀ j ∈ I, dist (p i) (p j) ≠ 1) →
      N * (if 0 ∈ I then 1 else 0) ≤ D +
        (C.map fun r ↦ r.1 * ((if r.2.1 ⊆ I then 1 else 0) -
                                      (if r.2.2 ⊆ I then 1 else 0))).sum

def H2 : Prop := by
  classical
  exact ∀ (p : Fin 29 → ℂ) (C : List (ℤ × Finset (Fin 29) × Finset (Fin 29))),
    (∀ r ∈ C, ∃ a b : ℂ, ‖a‖ = 1 ∧
      (r.2.1.image (fun i ↦ a * p i + b) = r.2.2.image p ∨
        r.2.1.image (fun i ↦ a * (star (p i)) + b) = r.2.2.image p)) →
    (∀ X : Finset ℂ, ∃ B ⊆ X, (X.card : ℝ) / 4 ≤ B.card ∧
      ∀ x ∈ B, ∀ y ∈ B, dist x y ≠ 1) →
    ∀ ε > (0 : ℝ), ∃ μ : Finset (Fin 29) → ℝ,
      (∀ I, 0 ≤ μ I) ∧ (∑ I, μ I) = 1 ∧
      (∀ I, ¬ (∀ i ∈ I, ∀ j ∈ I, dist (p i) (p j) ≠ 1) → μ I = 0) ∧
      let moment := fun S : Finset (Fin 29) ↦ ∑ I, if S ⊆ I then μ I else 0
      1 / 4 - ε ≤ moment {0} ∧ ∀ r ∈ C, |moment r.2.1 - moment r.2.2| ≤ ε

theorem not_all_complex_quarter (hCert : H1) (hAveraging : H2) :
    ¬ ∀ X : Finset ℂ, ∃ B ⊆ X, (X.card : ℝ) / 4 ≤ B.card ∧
      ∀ x ∈ B, ∀ y ∈ B, dist x y ≠ 1 := by
  classical
  intro hLarge
  obtain ⟨p, C, hCongruent, d, n, hd, hnd, hDual⟩ := hCert
  let N : ℝ := n
  let D : ℝ := d
  have hD : 0 < D := by
    change (0 : ℝ) < (d : ℝ)
    exact_mod_cast hd
  have hND : 4 * D < N := by
    change (4 : ℝ) * (d : ℝ) < (n : ℝ)
    exact_mod_cast hnd
  have hgap : 0 < N / 4 - D := by linarith
  let W : ℝ := (C.map fun r ↦ |(r.1 : ℝ)|).sum
  have hW : 0 ≤ W := by
    change 0 ≤ (C.map fun r ↦ |(r.1 : ℝ)|).sum
    apply List.sum_nonneg
    intro x hx
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx
    exact abs_nonneg _
  let ε := (N / 4 - D) / (N + W + 1)
  have hN : 0 ≤ N := by linarith
  have hTotal : 0 < N + W + 1 := by linarith
  have hε : 0 < ε := div_pos hgap hTotal
  obtain ⟨μ, hμ, hmass, hzero, hroot, hshape⟩ :=
    hAveraging p C hCongruent hLarge ε hε
  let moment (S : Finset (Fin 29)) : ℝ := ∑ I, if S ⊆ I then μ I else 0
  let contribution (r : ℤ × Finset (Fin 29) × Finset (Fin 29)) (I : Finset (Fin 29)) :=
    (r.1 : ℝ) * ((if r.2.1 ⊆ I then μ I else 0) - (if r.2.2 ⊆ I then μ I else 0))
  have hPoint (I : Finset (Fin 29)) :
      N * (if ({0} : Finset (Fin 29)) ⊆ I then μ I else 0) ≤
        D * μ I + (C.map fun r ↦ contribution r I).sum := by
    by_cases hI : ∀ i ∈ I, ∀ j ∈ I, dist (p i) (p j) ≠ 1
    · have hr : N * (if 0 ∈ I then (1 : ℝ) else 0) ≤ D +
          (C.map fun r ↦ (r.1 : ℝ) * ((if r.2.1 ⊆ I then 1 else 0) -
                                               (if r.2.2 ⊆ I then 1 else 0))).sum := by
        have hi := (Int.cast_le (R := ℝ)).mpr (hDual I hI)
        simpa only [N, D, Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_list_sum,
          List.map_map, Function.comp_def, apply_ite (fun x : ℤ ↦ (x : ℝ)),
          Int.cast_one, Int.cast_zero, Int.cast_ofNat] using hi
      have hmul := mul_le_mul_of_nonneg_right hr (hμ I)
      rw [add_mul, ← List.sum_map_mul_right] at hmul
      simpa only [List.map_map, Function.comp_def, mul_assoc, sub_mul, ite_mul, one_mul,
        zero_mul, contribution, Finset.singleton_subset_iff] using hmul
    · simp [hzero I hI, contribution]
  have hSwap (L : List (ℤ × Finset (Fin 29) × Finset (Fin 29))) :
      ∑ I, (L.map fun r ↦ contribution r I).sum =
        (L.map fun r ↦ (r.1 : ℝ) * (moment r.2.1 - moment r.2.2)).sum := by
    induction L with
    | nil => simp
    | cons r L ih =>
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
      congr 1
      simp [contribution, moment, Finset.mul_sum, ← Finset.sum_sub_distrib, mul_sub]
  have hAvg :
      N * moment {0} ≤ D + (C.map fun r ↦ (r.1 : ℝ) * (moment r.2.1 - moment r.2.2)).sum := by
    have hm := Finset.sum_le_sum (fun I (_ : I ∈ (Finset.univ : Finset (Finset (Fin 29)))) ↦ hPoint I)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hmass, mul_one, hSwap] at hm
    exact hm
  have hErr :
      (C.map fun r ↦ (r.1 : ℝ) * (moment r.2.1 - moment r.2.2)).sum ≤ W * ε := by
    unfold W
    rw [← List.sum_map_mul_right]
    refine List.sum_le_sum ?_
    intro r hr
    calc
      (r.1 : ℝ) * (moment r.2.1 - moment r.2.2)
          ≤ |(r.1 : ℝ) * (moment r.2.1 - moment r.2.2)| := le_abs_self _
      _ = |(r.1 : ℝ)| * |moment r.2.1 - moment r.2.2| := abs_mul _ _
      _ ≤ |(r.1 : ℝ)| * ε := mul_le_mul_of_nonneg_left (hshape r hr) (abs_nonneg _)
  have hBound : (N + W) * ε < N / 4 - D := by
    dsimp [ε]
    rw [← mul_div_assoc, div_lt_iff₀ hTotal, mul_comm (N + W)]
    exact mul_lt_mul_of_pos_left (by linarith) hgap
  have hm : N * (1 / 4 - ε) ≤ N * moment {0} := mul_le_mul_of_nonneg_left hroot hN
  linarith

end OMA.R_Erdos1070_erdos_1070_parts_ii_R1

namespace UDP
abbrev Weights := List (ℕ × ℕ)
def encode (base : ℕ) (t : Weights) : ℕ :=
  (t.map (fun r => r.2 * base^r.1)).sum
def mass (t : Weights) : ℕ := (t.map Prod.snd).sum
def low (split : ℕ) (t : Weights) : Weights :=
  t.filter (fun r => r.1 < split)
def high (split : ℕ) (t : Weights) : Weights :=
  t.filterMap (fun r => if split ≤ r.1 then some (r.1 - split,r.2) else none)
theorem encode_append (base : ℕ) (t u : Weights) :
    encode base (t ++ u) = encode base t + encode base u := by
  simp [encode]
theorem mass_partition (h : ℕ) (t : Weights) :
    mass (low h t) + mass (high h t) = mass t := by
  induction t with
  | nil => rfl
  | cons r t ih =>
    by_cases hr : r.1 < h
    · have hneg : ¬h ≤ r.1 := by omega
      simp [low,high,hr,hneg,mass] at ih ⊢
      omega
    · have hpos : h ≤ r.1 := by omega
      simp [low,high,hr,hpos,mass] at ih ⊢
      omega
theorem encode_partition (base h : ℕ) (t : Weights) :
    encode base t = encode base (low h t) + base^h * encode base (high h t) := by
  induction t with
  | nil => simp [encode,low,high]
  | cons r t ih =>
    by_cases hr : r.1 < h
    · have hneg : ¬h ≤ r.1 := by omega
      simp [low,high,hr,hneg,encode] at ih ⊢
      omega
    · have hpos : h ≤ r.1 := by omega
      have hf : base^r.1 = base^h * base^(r.1 - h) := by
        rw [← pow_add,Nat.add_sub_of_le hpos]
      simp [low,high,hr,hpos,encode,hf,Nat.mul_add] at ih ⊢
      rw [ih]
      ring
theorem encode_le_mul (base k : ℕ) (hb : 0 < base) (t : Weights)
    (ht : ∀ r ∈ t,r.1 ≤ k) : encode base t ≤ mass t * base^k := by
  induction t with
  | nil => simp [encode,mass]
  | cons r t ih =>
    simp only [encode,mass,List.map_cons,List.sum_cons,Nat.add_mul]
    apply Nat.add_le_add
    · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb (ht r List.mem_cons_self))
    · exact ih (fun x hx => ht x (List.mem_cons_of_mem _ hx))
theorem encode_low_lt {base : ℕ} (hb : 0 < base) (h : ℕ) (t : Weights)
    (ht : mass t < base) : encode base (low h t) < base^h := by
  cases h with
  | zero => simp [low,encode]
  | succ k =>
    have hm : mass (low (k+1) t) < base := by
      have hp := mass_partition (k+1) t
      omega
    have hw := encode_le_mul base k hb (low (k+1) t) fun r hr => by
      have hh := (List.mem_filter.1 hr).2
      have hlt : r.1 < k+1 := of_decide_eq_true hh
      omega
    apply hw.trans_lt
    rw [pow_succ,Nat.mul_comm (base^k) base]
    exact Nat.mul_lt_mul_of_pos_right hm (Nat.pow_pos hb)
theorem encode_low_eq_mod {base : ℕ} (hb : 0 < base) (h : ℕ) (t : Weights)
    (ht : mass t < base) : encode base t % base^h = encode base (low h t) := by
  rw [encode_partition base h t,Nat.add_comm,Nat.mul_add_mod_self_left]
  exact Nat.mod_eq_of_lt (encode_low_lt hb h t ht)
theorem encode_high_eq_div {base : ℕ} (hb : 0 < base) (h : ℕ) (t : Weights)
    (ht : mass t < base) : encode base t / base^h = encode base (high h t) := by
  rw [encode_partition base h t,Nat.add_mul_div_left _ _ (Nat.pow_pos hb),
    Nat.div_eq_of_lt (encode_low_lt hb h t ht),Nat.zero_add]
theorem encode_low_one (base : ℕ) (t : Weights) :
    encode base (low 1 t) = mass (low 1 t) := by
  unfold encode mass
  apply congrArg List.sum
  apply List.map_congr_left
  intro r hr
  have hlt : r.1 < 1 := of_decide_eq_true (List.mem_filter.1 hr).2
  simp [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hlt)]
theorem encode_mod_zero {base : ℕ} (hb : 0 < base) (t : Weights)
    (ht : mass t < base) : encode base t % base = mass (low 1 t) := by
  have h := encode_low_eq_mod hb 1 t ht
  simpa only [pow_one,encode_low_one] using h
def lane (base word i : ℕ) : ℕ := (word / base^i) % base
def massAt (i : ℕ) (t : Weights) : ℕ := mass (t.filter (fun r => r.1 = i))
theorem mass_at_eq (t : Weights) (i : ℕ) :
    mass (low 1 (high i t)) = massAt i t := by
  induction t with
  | nil => rfl
  | cons r t ih =>
    by_cases h : i ≤ r.1
    · have he : r.1 - i < 1 ↔ r.1 = i := by omega
      by_cases hr : r.1 = i
      · simpa [high,low,massAt,mass,h,hr] using congrArg (r.2 + ·) ih
      · have hz : r.1 - i ≠ 0 := by omega
        simpa [high,low,massAt,mass,h,he,hr,hz] using ih
    · have hh : r.1 ≠ i := by omega
      simpa [high,low,massAt,mass,h,hh] using ih
theorem lane_encode {base : ℕ} (hb : 0 < base) (t : Weights) (ht : mass t < base) (i : ℕ) :
    lane base (encode base t) i = massAt i t := by
  unfold lane
  rw [encode_high_eq_div hb i t ht,encode_mod_zero hb (high i t),mass_at_eq]
  have hm := mass_partition i t
  omega
theorem testBit_lane {width : ℕ} (hw : 0 < width) (word i : ℕ) :
    word.testBit i = (lane (2^width) word (i/width)).testBit (i%width) := by
  unfold lane
  rw [← pow_mul,← Nat.shiftRight_eq_div_pow,Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight]
  have hm : decide (i % width < width) = true := decide_eq_true (Nat.mod_lt i hw)
  rw [hm]
  simp only [Bool.true_and]
  rw [Nat.div_add_mod]
theorem testBit_encode {width : ℕ} (hw : 0 < width) (t : Weights) (ht : mass t < 2^width) (i : ℕ) :
    (encode (2^width) t).testBit i = (massAt (i/width) t).testBit (i%width) := by
  rw [testBit_lane hw,lane_encode (Nat.two_pow_pos _) t ht]
theorem mass_filter_le (t : Weights) (p : ℕ × ℕ → Bool) :
    mass (t.filter p) ≤ mass t := by
  induction t with
  | nil => rfl
  | cons r t ih =>
    cases e : p r <;>
      simp [mass,e] at ih ⊢ <;> omega
theorem massAt_filter (t : Weights) (p : ℕ → Bool) (i : ℕ) :
    massAt i (t.filter (fun r => p r.1)) = if p i then massAt i t else 0 := by
  unfold massAt
  rw [List.filter_filter]
  by_cases hi : p i
  · have h : t.filter (fun x => decide (x.1 = i) && p x.1) = t.filter (fun x => decide (x.1 = i)) := by
      apply List.filter_congr
      intro r _
      by_cases hr : r.1 = i <;> simp [hr,hi]
    rw [h,if_pos hi]
  · have h : t.filter (fun x => decide (x.1 = i) && p x.1) = [] := by
      apply List.filter_eq_nil_iff.2
      intro r _
      by_cases hr : r.1 = i <;> simp [hr,hi]
    rw [h,if_neg hi]
    rfl
theorem encode_filter_by_mask {width : ℕ} (hw : 0 < width)
    (t : Weights) (ht : mass t < 2^width) (predicate : ℕ → Bool) (mask : ℕ)
    (hmask : ∀ i,mask.testBit i = predicate (i/width)) :
    encode (2^width) t &&& mask = encode (2^width) (t.filter fun r => predicate r.1) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_land,hmask,testBit_encode hw t ht,
    testBit_encode hw _ ((mass_filter_le _ _).trans_lt ht),massAt_filter]
  by_cases h : predicate (i/width) <;> simp [h]
def repeatWord (word period : ℕ) : ℕ → ℕ
  | 0 => word
  | h+1 =>
    let a := repeatWord word period h
    a ||| (a <<< (period * 2^h))
def lowStripes (width n j : ℕ) : ℕ :=
  let block := width * 2^j
  repeatWord (2^block-1) (2*block) (n-(j+1))
def zetaWord (width n : ℕ) (a : ℕ) : ℕ :=
  (List.range n).foldl (fun w j =>
    w + ((w &&& lowStripes width n j) <<< (width * 2^j))) a
def auditGuards (width : ℕ) (rows : List ℕ) (allowed : ℕ) : ℕ × ℕ :=
  let n := rows.length
  let guards := repeatWord (2^(width-1)) width n
  let mask := (List.range n).foldl (fun acc i =>
    let stripe := lowStripes width n i
    if allowed.testBit i then
      let row := rows[i]?.getD 0
      (List.range i).foldl (fun curr j =>
        if row.testBit j then curr &&& (stripe ||| lowStripes width n j) else curr) acc
    else acc &&& stripe) guards
  (guards,mask)
theorem repeatWord_bits {word period : ℕ} (hword : word < 2^period)
    (depth i : ℕ) :
    (repeatWord word period depth).testBit i =
      (decide (i < period * 2^depth) && word.testBit (i % period)) := by
  induction depth generalizing i with
  | zero =>
    simp only [repeatWord,pow_zero,Nat.mul_one]
    by_cases hi : i < period
    · simp [hi,Nat.mod_eq_of_lt hi]
    · have hbound : word < 2^i := hword.trans_le
        (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt hi))
      simp [hi,Nat.testBit_lt_two_pow hbound]
  | succ depth ih =>
    simp only [repeatWord,Nat.testBit_or,Nat.testBit_shiftLeft,ih]
    let cut := period * 2^depth
    have hsize : period * 2^(depth+1) = 2 * cut := by
      dsimp [cut]
      rw [pow_succ]
      ring
    change (decide (i < cut) && word.testBit (i % period) ||
        (decide (cut ≤ i) &&
          (decide (i-cut < cut) && word.testBit ((i-cut) % period)))) =
      (decide (i < period * 2^(depth+1)) && word.testBit (i % period))
    rw [hsize]
    by_cases hi : i < cut
    · have hlt : i < 2*cut := by omega
      simp [hi,hlt,Nat.not_le_of_lt hi]
    · have hl := Nat.le_of_not_gt hi
      have htail : i - cut < cut ↔ i < 2 * cut := by omega
      have hmod : (i-cut)%period = i%period := by
        conv_rhs => rw [show i = i-cut + period * 2^depth from (Nat.sub_add_cancel hl).symm]
        exact (Nat.add_mul_mod_self_left _ _ _).symm
      simp [hi,hl,htail,hmod]
theorem lowStripes_bits {width n j : ℕ} (hw : 0 < width) (hj : j < n) (i : ℕ) :
    (lowStripes width n j).testBit i = (decide (i/width < 2^n) && !(i/width).testBit j) := by
  let block := width * 2^j
  have hb : 0 < block := Nat.mul_pos hw (Nat.two_pow_pos _)
  have hword : 2^block-1 < 2^(2*block) := by
    have hpow : 2^block ≤ 2^(2*block) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have hlt := Nat.two_pow_pos block
    omega
  change (repeatWord (2^block-1) (2*block) (n-(j+1))).testBit i = _
  rw [repeatWord_bits hword,Nat.testBit_two_pow_sub_one]
  have hlen : (2 * block) * 2^(n - (j+1)) = width * 2^n := by
    calc
      _ = width * (2^(j+1) * 2^(n-(j+1))) := by
        rw [pow_succ]
        dsimp [block]
        ring
      _ = _ := by rw [← pow_add,Nat.add_sub_of_le (Nat.succ_le_of_lt hj)]
  have hsize : i < width * 2^n ↔ i/width < 2^n := by
    rw [Nat.div_lt_iff_lt_mul hw,Nat.mul_comm width (2^n)]
  have hb' : i % (2*block) < block ↔ i / block % 2 = 0 := by
    have he : (i % (2*block)) / block < 1 ↔ i % (2*block) < block := by
      simpa only [Nat.one_mul] using (Nat.div_lt_iff_lt_mul hb (x := i % (2*block)) (y := 1))
    rw [← he,Nat.mod_mul_left_div_self]
    exact Nat.lt_one_iff
  rw [hlen,Nat.testBit_eq_decide_div_mod_eq,Nat.div_div_eq_div_mul]
  change (decide (i < width * 2^n) && decide (i % (2*block) < block)) =
    (decide (i / width < 2^n) && !decide (i / block % 2 = 1))
  rcases Nat.mod_two_eq_zero_or_one (i / block) with h | h <;> simp [hsize,hb',h]
def zetaTerms (j : ℕ) (t : Weights) : Weights :=
  t ++ (t.filter fun r => !r.1.testBit j).map (fun r => (r.1 + 2^j,r.2))
theorem encode_shift (width h : ℕ) (t : Weights) :
    encode (2^width) (t.map fun r => (r.1 + h,r.2)) =
      encode (2^width) t <<< (width * h) := by
  rw [Nat.shiftLeft_eq,pow_mul]
  induction t with
  | nil => simp [encode]
  | cons r t ih =>
    simp only [encode,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih,pow_add]
    ring
theorem stripe_filter (width n j : ℕ) (hw : 0 < width) (hj : j < n)
    (t : Weights) (hbound : ∀ r ∈ t,r.1 < 2^n) (ht : mass t < 2^width) :
    encode (2^width) t &&& lowStripes width n j =
      encode (2^width) (t.filter fun r => !r.1.testBit j) := by
  rw [encode_filter_by_mask hw t ht (fun k => decide (k < 2^n) && !k.testBit j)
    (lowStripes width n j) (lowStripes_bits hw hj)]
  congr 1
  apply List.filter_congr
  intro r hr
  simp [hbound r hr]
theorem encode_zeta_step (width n j : ℕ) (hw : 0 < width) (hj : j < n)
    (t : Weights) (hbound : ∀ r ∈ t,r.1 < 2^n) (ht : mass t < 2^width) :
    encode (2^width) (zetaTerms j t) =
      encode (2^width) t + ((encode (2^width) t &&& lowStripes width n j) <<< (width * 2^j)) := by
  rw [zetaTerms,encode_append,encode_shift,stripe_filter width n j hw hj t hbound ht]
theorem zetaTerms_mass (j : ℕ) (t : Weights) :
    mass (zetaTerms j t) ≤ 2 * mass t := by
  have h := mass_filter_le t (fun r => !r.1.testBit j)
  simp only [zetaTerms,mass,List.map_append,List.sum_append,
    List.map_map,Function.comp_def] at h ⊢
  change (List.map Prod.snd (List.filter (fun r => !r.1.testBit j) t)).sum ≤ _ at h
  exact (Nat.add_le_add_left h _).trans (by omega)
theorem setBit_of_clear {x j : ℕ} (hx : x.testBit j = false) :
    x + 2^j = x ||| 2^j := by
  let b := 2^(j+1)
  let r := x % b
  let q := x / b
  have hr : r < 2^j := by
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    change (x % 2^(j+1)).testBit i = false
    rw [Nat.testBit_mod_two_pow]
    rcases Nat.eq_or_lt_of_le hi with h | h
    · subst i
      simp [hx]
    · simp [show ¬ i < j+1 by omega]
  have hrb : r < b := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hr' : r + 2^j < b := by
    dsimp [b]
    rw [pow_succ]
    omega
  have hqr : x = b * q + r := (Nat.div_add_mod _ _).symm
  have hqr' : x + 2^j = b * q + (r + 2^j) := by omega
  apply Nat.eq_of_testBit_eq
  intro i
  rw [hqr',Nat.testBit_or,hqr,Nat.testBit_two_pow_mul_add q hrb,
    Nat.testBit_two_pow_mul_add q hr',Nat.testBit_two_pow]
  by_cases hi : i < j+1
  · simp only [hi,if_true]
    rw [← Nat.or_two_pow_eq_add_of_lt hr,Nat.testBit_or,Nat.testBit_two_pow]
  · have hj : j ≠ i := by omega
    simp [hi,hj]
theorem zetaTerms_bounded {n j : ℕ} (hj : j < n)
    (t : Weights) (ht : ∀ r ∈ t,r.1 < 2^n) :
    ∀ r ∈ zetaTerms j t,r.1 < 2^n := by
  intro r hr
  rw [zetaTerms,List.mem_append] at hr
  rcases hr with hr | hr
  · exact ht _ hr
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.1 hr
    have hv' := List.mem_filter.1 hv
    have hbit : v.1.testBit j = false := by simpa using hv'.2
    change v.1 + 2^j < 2^n
    rw [setBit_of_clear hbit]
    exact Nat.or_lt_two_pow (ht v hv'.1)
      (Nat.pow_lt_pow_right (by decide : 1 < 2) hj)
theorem zetaTerms_fold_mass (js : List ℕ) (t : Weights) :
    mass (js.foldl (fun w j => zetaTerms j w) t) ≤ mass t * 2^js.length := by
  induction js generalizing t with
  | nil => simp
  | cons j js ih =>
    simp only [List.foldl_cons,List.length_cons,pow_succ]
    calc
      _ ≤ mass (zetaTerms j t) * 2^js.length := ih _
      _ ≤ (2 * mass t) * 2^js.length := Nat.mul_le_mul_right _ (zetaTerms_mass j t)
      _ = _ := by ring
theorem zetaTerms_fold_bounded (js : List ℕ) (n : ℕ) (t : Weights)
    (hjs : ∀ j ∈ js,j < n) (ht : ∀ r ∈ t,r.1 < 2^n) :
    ∀ r ∈ js.foldl (fun w j => zetaTerms j w) t,r.1 < 2^n := by
  induction js generalizing t with
  | nil => exact ht
  | cons j js ih =>
    exact ih _ (fun k hk => hjs k (List.mem_cons_of_mem _ hk))
      (zetaTerms_bounded (hjs j List.mem_cons_self) t ht)
theorem encode_zeta_fold (width n : ℕ) (hw : 0 < width)
    (js : List ℕ) (t : Weights) (hjs : ∀ j ∈ js,j < n)
    (hbound : ∀ r ∈ t,r.1 < 2^n) (hmass : mass t * 2^js.length < 2^width) :
    encode (2^width) (js.foldl (fun w j => zetaTerms j w) t) =
      js.foldl (fun w j =>
        w + ((w &&& lowStripes width n j) <<< (width * 2^j))) (encode (2^width) t) := by
  induction js generalizing t with
  | nil => rfl
  | cons j js ih =>
    have hj := hjs j List.mem_cons_self
    have hinit : mass t < 2^width := by
      refine lt_of_le_of_lt ?_ hmass
      exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    have hnext : mass (zetaTerms j t) * 2^js.length < 2^width := by
      apply lt_of_le_of_lt _ hmass
      simpa only [List.length_cons,pow_succ,Nat.mul_assoc,Nat.mul_left_comm,
        Nat.mul_comm] using (Nat.mul_le_mul_right (2^js.length) (zetaTerms_mass j t))
    simp only [List.foldl_cons]
    rw [← encode_zeta_step width n j hw hj t hbound hinit]
    exact ih _ (fun k hk => hjs k (List.mem_cons_of_mem _ hk))
      (zetaTerms_bounded hj t hbound) hnext
theorem zetaWord_eq (width n : ℕ) (hw : 0 < width) (t : Weights)
    (hbound : ∀ r ∈ t,r.1 < 2^n) (hmass : mass t * 2^n < 2^width) :
    zetaWord width n (encode (2^width) t) =
      encode (2^width) ((List.range n).foldl (fun w j => zetaTerms j w) t) := by
  apply Eq.symm
  apply encode_zeta_fold width n hw
  · exact fun j hj => List.mem_range.1 hj
  · exact hbound
  · simpa only [List.length_range] using hmass
theorem bit_at_lane {width j : ℕ} (hw : 0 < width) (hj : j < width)
    (word i : ℕ) :
    (lane (2^width) word i).testBit j = word.testBit (j + width*i) := by
  rw [testBit_lane hw word,Nat.add_mul_div_left _ _ hw,Nat.add_mul_mod_self_left,
    Nat.div_eq_of_lt hj,Nat.mod_eq_of_lt hj,Nat.zero_add]
theorem high_guard_lane {width n : ℕ} (hw : 0 < width) (i : ℕ) :
    lane (2^width) (repeatWord (2^(width-1)) width n) i =
      if i < 2^n then 2^(width-1) else 0 := by
  have hx : 2^(width-1) < 2^width := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < width
  · rw [bit_at_lane hw hj,repeatWord_bits hx,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hj]
    have hindex : j + width*i < width * 2^n ↔ i < 2^n := by
      rw [Nat.mul_comm width (2^n),← Nat.div_lt_iff_lt_mul hw,
        Nat.add_mul_div_left _ _ hw,Nat.div_eq_of_lt hj,Nat.zero_add]
    by_cases hi : i < 2^n <;> simp [hi,hindex]
  · have hl := Nat.mod_lt ((repeatWord (2^(width-1)) width n) / (2^width)^i) (Nat.two_pow_pos width)
    have hp : 2^width ≤ 2^j := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt hj)
    have hleft : lane (2^width) (repeatWord (2^(width-1)) width n) i < 2^j := hl.trans_le hp
    by_cases hi : i < 2^n <;> simp [hi,Nat.testBit_lt_two_pow hleft,
      Nat.testBit_lt_two_pow (hx.trans_le hp)]
theorem high_bit_iff {width word : ℕ} (hw : 0 < width) (hword : word < 2^width) :
    word.testBit (width-1) = true ↔ 2^(width-1) ≤ word := by
  refine ⟨Nat.ge_two_pow_of_testBit,fun h => Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt h ?_⟩
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ width)]
def encodeVector (base : ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: ds => d + base * encodeVector base ds
theorem lane_vector {base : ℕ} (hb : 0 < base) (ds : List ℕ)
    (hd : ∀ d ∈ ds,d < base) (i : ℕ) :
    lane base (encodeVector base ds) i = ds[i]?.getD 0 := by
  induction ds generalizing i with
  | nil => simp [lane,encodeVector]
  | cons d ds ih =>
    have hlt := hd d List.mem_cons_self
    cases i with
    | zero =>
      simp only [lane,encodeVector,pow_zero,Nat.div_one,List.getElem?_cons_zero,Option.getD_some]
      rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hlt]
    | succ i =>
      simp only [lane,encodeVector,pow_succ,List.getElem?_cons_succ]
      rw [Nat.mul_comm (base^i) base,← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ hb,Nat.div_eq_of_lt hlt,Nat.zero_add]
      exact ih (fun x hx => hd x (List.mem_cons_of_mem _ hx)) i
theorem word_of_vector {width n word : ℕ} (hw : 0 < width)
    (hword : ∀ i ≥ n,lane (2^width) word i = 0) :
    word = encodeVector (2^width) ((List.range n).map (lane (2^width) word)) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_lane hw word,testBit_lane hw (encodeVector _ _),lane_vector (Nat.two_pow_pos _)]
  · by_cases hj : j/width < n
    · simp [hj]
    · simp [hj,hword _ (Nat.le_of_not_gt hj)]
  · intro d hd
    obtain ⟨i,_,rfl⟩ := List.mem_map.1 hd
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
theorem encodeVector_balance (base : ℕ) (d : ℕ → ℕ)
    (p q r : ℕ → ℕ) (n : ℕ)
    (h : ∀ i < n,r i + q i = d i + p i) :
    encodeVector base ((List.range n).map r) + encodeVector base ((List.range n).map q) =
      encodeVector base ((List.range n).map d) + encodeVector base ((List.range n).map p) := by
  induction n generalizing d p q r with
  | zero => simp [encodeVector]
  | succ n ih =>
    simp only [List.range_succ_eq_map,List.map_cons,List.map_map,Function.comp_def,encodeVector]
    have h₁ := h 0 (Nat.zero_lt_succ n)
    have h₂ := ih (fun i => d (i+1)) (fun i => p (i+1)) (fun i => q (i+1)) (fun i => r (i+1))
      (fun i hi => h (i+1) (by omega))
    rw [Nat.add_add_add_comm,Nat.add_add_add_comm (d 0),← Nat.mul_add,← Nat.mul_add,h₁,h₂]
theorem guarded_sub_lane {width n p q : ℕ} (hw : 0 < width)
    (hp : ∀ i,lane (2^width) p i < 2^(width-1))
    (hq : ∀ i,lane (2^width) q i < 2^(width-1))
    (hp0 : ∀ i ≥ 2^n,lane (2^width) p i = 0)
    (hq0 : ∀ i ≥ 2^n,lane (2^width) q i = 0) (i : ℕ) (hi : i < 2^n) :
    lane (2^width) (repeatWord (2^(width-1)) width n + p - q) i =
      2^(width-1) + lane (2^width) p i - lane (2^width) q i := by
  let base := 2^width
  let guard := 2^(width-1)
  let g := repeatWord guard width n
  let r (i : ℕ) := guard + lane base p i - lane base q i
  have hbase : base = guard * 2 := by
    dsimp [base,guard]
    rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ width)]
  have hguard (j : ℕ) := high_guard_lane (n := n) hw j
  have hg0 (j : ℕ) (hj : j ≥ 2^n) : lane base g j = 0 := by
    simpa [base,g,guard,Nat.not_lt_of_ge hj] using hguard j
  have he (j : ℕ) (hj : j < 2^n) :
      r j + lane base q j = lane base g j + lane base p j := by
    have hl : lane base g j = guard := by simpa [base,g,guard,hj] using hguard j
    rw [hl]
    have hqj : lane base q j < guard := hq j
    dsimp [r]
    omega
  have hbal := encodeVector_balance base (lane base g) (lane base p) (lane base q) r (2^n) he
  rw [← word_of_vector hw hg0,← word_of_vector hw hp0,← word_of_vector hw hq0] at hbal
  have htotal : g + p - q = encodeVector base ((List.range (2^n)).map r) := by omega
  have hr (j : ℕ) : r j < base := by
    have hpj : lane base p j < guard := hp j
    calc
      r j < guard * 2 := by dsimp [r]; omega
      _ = base := hbase.symm
  change lane base (g+p-q) i = r i
  rw [htotal,lane_vector (Nat.two_pow_pos width)]
  · simp [hi]
  · intro d hd
    obtain ⟨j,_,rfl⟩ := List.mem_map.1 hd
    exact hr j
theorem zeta_lane_zero {width n : ℕ} (t : Weights)
    (ht : ∀ r ∈ t,r.1 < 2^n)
    (hm : mass t * 2^n < 2^width) (hw : 0 < width) (i : ℕ) (hi : i ≥ 2^n) :
    lane (2^width) (zetaWord width n (encode (2^width) t)) i = 0 := by
  let e := (List.range n).foldl (fun w j => zetaTerms j w) t
  have he := zetaTerms_fold_bounded (List.range n) n t (fun _ hj => List.mem_range.1 hj) ht
  have hmass := zetaTerms_fold_mass (List.range n) t
  rw [List.length_range] at hmass
  rw [zetaWord_eq width n hw t ht hm,lane_encode (Nat.two_pow_pos _) e (lt_of_le_of_lt hmass hm)]
  unfold massAt
  have he' : e.filter (fun r => r.1 = i) = [] := by
    apply List.filter_eq_nil_iff.2
    intro r hr
    have hl : r.1 < 2^n := he r hr
    simp [show r.1 ≠ i by omega]
  simp [he',mass]
theorem setBit_xor_of_clear {x j : ℕ} (hx : x.testBit j = false) :
    x + 2^j = x ^^^ 2^j := by
  rw [setBit_of_clear hx]
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [Nat.testBit_or,Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases h : j = k
  · subst k
    simp [hx]
  · simp [h]
theorem toggleBit_of {x j : ℕ} :
    (x ^^^ 2^j).testBit j = !x.testBit j := by
  rw [Nat.testBit_xor,Nat.testBit_two_pow_self]
  cases x.testBit j <;> decide
theorem massAt_cons (i : ℕ) (r : ℕ × ℕ) (t : Weights) :
    massAt i (r :: t) = (if r.1 = i then r.2 else 0) + massAt i t := by
  by_cases h : r.1 = i <;> simp [massAt,mass,h]
theorem massAt_append (i : ℕ) (t u : Weights) :
    massAt i (t ++ u) = massAt i t + massAt i u := by
  simp [massAt,mass]
theorem massAt_copy (j i : ℕ) (t : Weights) :
    massAt i ((t.filter fun r => !r.1.testBit j).map (fun r => (r.1 + 2^j,r.2))) =
      if i.testBit j then massAt (i ^^^ 2^j) t else 0 := by
  induction t with
  | nil => simp [massAt,mass]
  | cons r t ih =>
    have hc : (r.1 ^^^ 2^j = i) ↔ r.1 = (i ^^^ 2^j) := by
      constructor <;> intro h
      · rw [← h,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]
      · rw [h,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]
    cases hr : r.1.testBit j
    · have hadd := setBit_xor_of_clear hr
      have hfalse (hi : i.testBit j = false) : r.1 ^^^ 2^j ≠ i := by
        intro h
        have he := congrArg (fun p : ℕ => p.testBit j) h
        simp [hr,hi] at he
      cases hi : i.testBit j
      · simp [hr,hi,ih,massAt_cons,hadd,hfalse hi]
      · simp [hr,hi,ih,massAt_cons,hadd,hc]
    · have hfalse (hi : i.testBit j = true) : r.1 ≠ i ^^^ 2^j := by
        intro h
        have he := congrArg (fun p : ℕ => p.testBit j) h
        simp [hr,hi] at he
      cases hi : i.testBit j
      · simp [hr,hi,ih]
      · simp [hr,hi,ih,massAt_cons,hfalse hi]
theorem massAt_zetaTerms (j i : ℕ) (t : Weights) :
    massAt i (zetaTerms j t) =
      massAt i t + if i.testBit j then massAt (i ^^^ 2^j) t else 0 := by
  rw [zetaTerms,massAt_append,massAt_copy]
def Reachable (k source target : ℕ) : Prop :=
  (∀ j < k,source.testBit j = true → target.testBit j = true) ∧
  ∀ j ≥ k,source.testBit j = target.testBit j
theorem reachable_zero (source target : ℕ) :
    Reachable 0 source target ↔ source = target := by
  constructor
  · intro h
    exact Nat.eq_of_testBit_eq fun j => h.2 j (Nat.zero_le j)
  · rintro rfl
    exact ⟨fun _ _ h => h,fun _ _ => rfl⟩
theorem testBit_xor_other {i j : ℕ} (h : i ≠ j) (x : ℕ) :
    (x ^^^ 2^i).testBit j = x.testBit j := by
  rw [Nat.testBit_xor,Nat.testBit_two_pow_of_ne h]
  cases x.testBit j <;> decide
theorem reachable_succ (k a b : ℕ) :
    Reachable (k+1) a b ↔
      Reachable k a b ∨ (b.testBit k = true ∧ Reachable k a (b ^^^ 2^k)) := by
  constructor
  · intro h
    by_cases hab : a.testBit k = b.testBit k
    · exact Or.inl ⟨fun j hj => h.1 j (by omega),fun j hj => by
        rcases Nat.eq_or_lt_of_le hj with h₁ | h₁
        · simpa [← h₁] using hab
        · exact h.2 j (by omega)⟩
    · have ha : a.testBit k = false := by
        cases e : a.testBit k
        · rfl
        · exact False.elim (hab (e.trans (h.1 k (by omega) e).symm))
      have hb : b.testBit k = true := by
        cases e : b.testBit k
        · exact False.elim (hab (ha.trans e.symm))
        · rfl
      refine Or.inr ⟨hb,⟨?_,?_⟩⟩
      · intro j hj hja
        rw [testBit_xor_other (by omega : k ≠ j)]
        exact h.1 j (by omega) hja
      · intro j hj
        rcases Nat.eq_or_lt_of_le hj with h₁ | h₁
        · subst j
          simp [ha,hb]
        · rw [testBit_xor_other (by omega : k ≠ j)]
          exact h.2 j (by omega)
  · intro h
    rcases h with h | ⟨hb,h⟩
    · refine ⟨?_,fun j hj => h.2 j (by omega)⟩
      intro j hj hja
      by_cases hlt : j < k
      · exact h.1 j hlt hja
      · rwa [← h.2 j (by omega)]
    · refine ⟨?_,?_⟩
      · intro j hj hja
        by_cases hlt : j < k
        · have ht := h.1 j hlt hja
          rwa [testBit_xor_other (by omega : k ≠ j)] at ht
        · rwa [show j = k by omega]
      · intro j hj
        have ht := h.2 j (by omega)
        rwa [testBit_xor_other (by omega : k ≠ j)] at ht
theorem reachable_disjoint (k a b : ℕ)
    (h : Reachable k a b) (h' : Reachable k a (b ^^^ 2^k)) : False := by
  have s := (h.2 k le_rfl).symm.trans (h'.2 k le_rfl)
  rw [toggleBit_of] at s
  cases e : b.testBit k <;> simp [e] at s
noncomputable def massWhere (p : ℕ → Prop) (t : Weights) : ℕ := by
  classical
  exact (t.map fun r => if p r.1 then r.2 else 0).sum
theorem massWhere_cons (p : ℕ → Prop) (r : ℕ × ℕ) (t : Weights) :
    letI := Classical.propDecidable
    massWhere p (r :: t) = (if p r.1 then r.2 else 0) + massWhere p t := rfl
theorem massWhere_eq (I : ℕ) (t : Weights) :
    massWhere (· = I) t = massAt I t := by
  induction t with
  | nil => rfl
  | cons r t ih =>
    rw [massWhere_cons,massAt_cons,ih]
    by_cases h : r.1 = I <;> simp [h]
theorem massWhere_reach_succ (k I : ℕ) (t : Weights) :
    massWhere (Reachable (k+1) · I) t =
      massWhere (Reachable k · I) t +
        if I.testBit k then massWhere (Reachable k · (I ^^^ 2^k)) t else 0 := by
  classical
  induction t with
  | nil => cases I.testBit k <;> rfl
  | cons r t ih =>
    simp only [massWhere_cons]
    rw [ih,reachable_succ k r.1 I]
    by_cases h₁ : Reachable k r.1 I
    · have h₂ : ¬Reachable k r.1 (I ^^^ 2^k) :=
        fun h => reachable_disjoint k r.1 I h₁ h
      cases hi : I.testBit k <;> simp [h₁,h₂,Nat.add_assoc]
    · cases hi : I.testBit k
      · simp [h₁]
      · simp [h₁,Nat.add_left_comm]
theorem massAt_zeta_range (k I : ℕ) (t : Weights) :
    massAt I ((List.range k).foldl (fun w j => zetaTerms j w) t) =
      massWhere (Reachable k · I) t := by
  induction k generalizing I with
  | zero =>
    change massAt I t = _
    rw [show (Reachable 0 · I) = (· = I) from funext (fun a => propext (reachable_zero a I)),
      massWhere_eq]
  | succ k ih =>
    simp only [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
    rw [massAt_zetaTerms,ih,ih,massWhere_reach_succ]
def submask (m I : ℕ) : Prop := m &&& I = m
theorem submask_iff (m I : ℕ) :
    submask m I ↔ ∀ j,m.testBit j = true → I.testBit j = true := by
  constructor
  · intro h j hj
    have hh := congrArg (fun n => Nat.testBit n j) h
    simpa only [Nat.testBit_land,hj,Bool.true_and] using hh
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_land]
    cases e : m.testBit j
    · simp
    · simp only [Bool.true_and]
      exact h j e
theorem reachable_full {n a I : ℕ} (ha : a < 2^n) (hI : I < 2^n) :
    Reachable n a I ↔ submask a I := by
  have off {m : ℕ} (hm : m < 2^n) {k : ℕ} (hk : n ≤ k) :
      m.testBit k = false :=
    Nat.testBit_lt_two_pow (hm.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hk))
  rw [submask_iff]
  constructor
  · intro h k hs
    by_cases hk : k < n
    · exact h.1 k hk hs
    · simp [off ha (Nat.le_of_not_gt hk)] at hs
  · intro h
    exact ⟨fun k _ => h k,fun k hk => (off ha hk).trans (off hI hk).symm⟩
theorem massWhere_congr (p q : ℕ → Prop) (t : Weights)
    (h : ∀ r ∈ t,p r.1 ↔ q r.1) : massWhere p t = massWhere q t := by
  classical
  unfold massWhere
  congr 1
  apply List.map_congr_left
  intro r hr
  simp only [h r hr]
theorem zeta_submask_lane (width n : ℕ) (hw : 0 < width) (t : Weights)
    (hbound : ∀ r ∈ t,r.1 < 2^n) (hmass : mass t * 2^n < 2^width)
    (I : ℕ) (hI : I < 2^n) :
    lane (2^width) (zetaWord width n (encode (2^width) t)) I = massWhere (submask · I) t := by
  have h := zetaTerms_fold_mass (List.range n) t
  rw [List.length_range] at h
  rw [zetaWord_eq width n hw t hbound hmass,
    lane_encode (Nat.two_pow_pos _) _ (h.trans_lt hmass),massAt_zeta_range]
  apply massWhere_congr
  exact fun r hr => reachable_full (hbound r hr) hI
theorem foldl_preserves {α β : Type} (p : α → Prop) (f : α → β → α)
    (a : α) (xs : List β) (ha : p a)
    (hf : ∀ b ∈ xs,∀ curr,p curr → p (f curr b)) :
    p (xs.foldl f a) := by
  induction xs generalizing a with
  | nil => exact ha
  | cons b xs ih =>
    exact ih (f a b) (hf b List.mem_cons_self a ha)
      (fun x hx => hf x (List.mem_cons_of_mem _ hx))
theorem valid_guard_bit {width : ℕ} (hw : 0 < width) (rows : List ℕ)
    (allowed mask : ℕ) (hmask : mask < 2^rows.length)
    (ha : ∀ i < rows.length,mask.testBit i = true → allowed.testBit i = true)
    (he : ∀ i < rows.length,∀ j < i,(rows[i]?.getD 0).testBit j = true →
      mask.testBit i = false ∨ mask.testBit j = false) :
    (auditGuards width rows allowed).2.testBit (width-1 + width*mask) = true := by
  let n := rows.length
  let index := width-1 + width*mask
  have hwidth : width-1 < width := by omega
  have hindex : index/width = mask := by
    dsimp [index]
    rw [Nat.add_mul_div_left _ _ hw,Nat.div_eq_of_lt hwidth,Nat.zero_add]
  have guard : (repeatWord (2^(width-1)) width n).testBit index = true := by
    rw [← bit_at_lane hw hwidth,high_guard_lane hw,if_pos hmask,Nat.testBit_two_pow_self]
  have stripe (i : ℕ) (hi : i < n) :
      (lowStripes width n i).testBit index = !mask.testBit i := by
    rw [lowStripes_bits hw hi,hindex]
    simp [hmask,n]
  unfold auditGuards
  refine foldl_preserves (fun (a : ℕ) => a.testBit index = true) _ _ _ guard ?_
  intro i hi current hcurrent
  have hin := List.mem_range.1 hi
  dsimp only
  split
  · refine foldl_preserves (fun (a : ℕ) => a.testBit index = true) _ _ _ hcurrent ?_
    intro j hj curr hcurr
    have hji := List.mem_range.1 hj
    split
    · rename_i hv
      rw [Nat.testBit_and,Nat.testBit_or,stripe i hin,stripe j (hji.trans hin)]
      rcases he i hin j hji hv with hx | hx <;> simp [hcurr,hx]
    · exact hcurr
  · rename_i hv
    have hm : mask.testBit i = false := by
      cases hc : mask.testBit i
      · rfl
      · exact False.elim (hv (ha i hin hc))
    have hstripe : (lowStripes width rows.length i).testBit index = !mask.testBit i := stripe i hin
    simp [Nat.testBit_and,hstripe,hcurrent,hm]
abbrev Terms := List (ℕ × ℤ)
def positiveTerms (t : Terms) : Weights :=
  t.filterMap fun r => if 0 ≤ r.2 then some (r.1,r.2.toNat) else none
def negativeTerms (t : Terms) : Weights :=
  t.filterMap fun r => if 0 ≤ r.2 then none else some (r.1,(-r.2).toNat)
def packAdd (width : ℕ) (a : ℕ × ℕ) (r : ℕ × ℤ) : ℕ × ℕ :=
  if 0 ≤ r.2 then (a.1 + (r.2.toNat <<< (width*r.1)),a.2)
  else (a.1,a.2 + ((-r.2).toNat <<< (width*r.1)))
def packWords (width : ℕ) (t : Terms) : ℕ × ℕ :=
  t.foldl (packAdd width) (0,0)
theorem packFold_eq (width : ℕ) (t : Terms) (a : ℕ × ℕ) :
    t.foldl (packAdd width) a =
      (a.1 + encode (2^width) (positiveTerms t),a.2 + encode (2^width) (negativeTerms t)) := by
  induction t generalizing a with
  | nil => simp [positiveTerms,negativeTerms,encode]
  | cons r t ih =>
    rw [List.foldl_cons,ih]
    by_cases hr : 0 ≤ r.2 <;>
      simp [packAdd,encode,positiveTerms,negativeTerms,hr,Nat.shiftLeft_eq,pow_mul,Nat.add_assoc]
theorem packWords_eq (width : ℕ) (t : Terms) :
    packWords width t =
      (encode (2^width) (positiveTerms t),encode (2^width) (negativeTerms t)) := by
  simpa only [packWords,Nat.zero_add] using packFold_eq width t (0,0)
def totalMass (t : Terms) : ℕ := (t.map (fun r => r.2.natAbs)).sum
theorem absMass_bound (t : Terms) :
    mass (positiveTerms t) + mass (negativeTerms t) = totalMass t := by
  induction t with
  | nil => rfl
  | cons r t ih =>
    by_cases hr : 0 ≤ r.2
    · have hh : r.2.toNat = r.2.natAbs := by omega
      simp [positiveTerms,negativeTerms,mass,totalMass,hr,hh] at ih ⊢
      omega
    · have hh : (-r.2).toNat = r.2.natAbs := by omega
      simp [positiveTerms,negativeTerms,mass,totalMass,hr,hh] at ih ⊢
      omega
theorem terms_bounded (n : ℕ) (t : Terms)
    (ht : ∀ r ∈ t,r.1 < 2^n) :
    (∀ r ∈ positiveTerms t,r.1 < 2^n) ∧ (∀ r ∈ negativeTerms t,r.1 < 2^n) := by
  constructor <;> intro r hr
  · obtain ⟨x,hx,e⟩ := List.mem_filterMap.1 hr
    by_cases h : 0 ≤ x.2
    · simp [h] at e
      rw [← e]
      exact ht x hx
    · simp [h] at e
  · obtain ⟨x,hx,e⟩ := List.mem_filterMap.1 hr
    by_cases h : 0 ≤ x.2
    · simp [h] at e
    · simp [h] at e
      rw [← e]
      exact ht x hx
instance (m I : ℕ) : Decidable (submask m I) :=
  inferInstanceAs (Decidable (_ = _))
def score (I : ℕ) (t : Terms) : ℤ :=
  (t.map fun r => if submask r.1 I then r.2 else 0).sum
theorem score_split (I : ℕ) (t : Terms) :
    score I t = (massWhere (submask · I) (positiveTerms t) : ℤ) -
      (massWhere (submask · I) (negativeTerms t) : ℤ) := by
  induction t with
  | nil => rfl
  | cons r t ih =>
    simp only [score,List.map_cons,List.sum_cons] at ih ⊢
    by_cases hr : 0 ≤ r.2 <;>
      by_cases hm : submask r.1 I <;>
      simp [positiveTerms,negativeTerms,hr,massWhere_cons,hm] at ih ⊢ <;>
      omega
def auditPacked (width : ℕ) (rows : List ℕ) (allowed : ℕ) (packed : ℕ × ℕ) : Bool :=
  let n := rows.length
  let (p,q) := packed
  let (g,valid) := auditGuards width rows allowed
  let word := g + zetaWord width n p - zetaWord width n q
  word &&& valid == valid
theorem zeta_lane_lt_guard (width n : ℕ) (hw : 0 < width) (t : Weights)
    (ht : ∀ r ∈ t,r.1 < 2^n)
    (hm : mass t * 2^n < 2^(width-1)) (i : ℕ) :
    lane (2^width) (zetaWord width n (encode (2^width) t)) i < 2^(width-1) := by
  have hg : 2^(width-1) ≤ 2^width := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have h := zetaTerms_fold_mass (List.range n) t
  rw [List.length_range] at h
  rw [zetaWord_eq width n hw t ht (hm.trans_le hg),
    lane_encode (Nat.two_pow_pos _) _ ((h.trans_lt hm).trans_le hg)]
  exact (mass_filter_le _ _).trans_lt (h.trans_lt hm)
theorem auditPacked_sound {width : ℕ} (hw : 0 < width) (rows : List ℕ)
    (allowed : ℕ) (t : Terms) (hcheck : auditPacked width rows allowed (packWords width t) = true)
    (hterms : ∀ r ∈ t,r.1 < 2^rows.length)
    (hmass : totalMass t * 2^rows.length < 2^(width-1))
    (I : ℕ) (hI : I < 2^rows.length)
    (ha : ∀ i < rows.length,I.testBit i = true → allowed.testBit i = true)
    (he : ∀ i < rows.length,∀ j < i,(rows[i]?.getD 0).testBit j = true →
      I.testBit i = false ∨ I.testBit j = false) : 0 ≤ score I t := by
  let n := rows.length
  obtain ⟨hp,hq⟩ := terms_bounded n t hterms
  have hgt : 2^(width-1) ≤ 2^width := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hm := absMass_bound t
  have hmp : mass (positiveTerms t) * 2^n < 2^(width-1) :=
    (Nat.mul_le_mul_right _ (show mass (positiveTerms t) ≤ totalMass t by omega)).trans_lt hmass
  have hmq : mass (negativeTerms t) * 2^n < 2^(width-1) :=
    (Nat.mul_le_mul_right _ (show mass (negativeTerms t) ≤ totalMass t by omega)).trans_lt hmass
  let P := zetaWord width n (encode (2^width) (positiveTerms t))
  let Q := zetaWord width n (encode (2^width) (negativeTerms t))
  let G := repeatWord (2^(width-1)) width n
  let V := (auditGuards width rows allowed).2
  simp only [auditPacked,packWords_eq,beq_iff_eq] at hcheck
  change (G + P - Q) &&& V = V at hcheck
  let idx := width-1 + width*I
  have hv : V.testBit idx = true := valid_guard_bit hw rows allowed I hI ha he
  have hb := congrArg (fun w : ℕ => w.testBit idx) hcheck
  simp only [Nat.testBit_and,hv,Bool.and_true] at hb
  have ht : width-1 < width := by omega
  change (G + P - Q).testBit (width-1 + width*I) = true at hb
  rw [← bit_at_lane hw ht] at hb
  have hguard := (high_bit_iff hw (Nat.mod_lt _ (Nat.two_pow_pos width))).1 hb
  change 2^(width-1) ≤ lane (2^width) (G + P - Q) I at hguard
  rw [guarded_sub_lane hw (zeta_lane_lt_guard width n hw _ hp hmp)
    (zeta_lane_lt_guard width n hw _ hq hmq)
    (zeta_lane_zero _ hp (hmp.trans_le hgt) hw)
    (zeta_lane_zero _ hq (hmq.trans_le hgt) hw) I hI] at hguard
  rw [zeta_submask_lane width n hw _ hp (hmp.trans_le hgt) I hI,
      zeta_submask_lane width n hw _ hq (hmq.trans_le hgt) I hI] at hguard
  rw [score_split]
  have hgpos := Nat.two_pow_pos (width-1)
  omega
def restrictMask (free : List ℕ) (m : ℕ) : ℕ :=
  match free with
  | [] => 0
  | v :: vs => Nat.bit (m.testBit v) (restrictMask vs m)
theorem restrictMask_lt (free : List ℕ) (m : ℕ) :
    restrictMask free m < 2^free.length := by
  induction free with
  | nil => simp [restrictMask]
  | cons v vs ih => simpa [restrictMask] using ih
theorem testBit_restrictMask (free : List ℕ) (m i : ℕ) (hi : i < free.length) :
    (restrictMask free m).testBit i = m.testBit (free[i]'hi) := by
  induction free generalizing i with
  | nil => simp at hi
  | cons v vs ih =>
    cases i with
    | zero => simp [restrictMask]
    | succ i =>
      rw [restrictMask,Nat.testBit_bit_succ]
      exact ih i (by simpa using hi)
def freeMask : List ℕ → ℕ
  | [] => 0
  | v :: vs => 2^v ||| freeMask vs
theorem testBit_freeMask (free : List ℕ) (j : ℕ) :
    (freeMask free).testBit j = true ↔ j ∈ free := by
  induction free with
  | nil => simp [freeMask]
  | cons v vs ih =>
    simp only [freeMask,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,
      decide_eq_true_eq,ih,List.mem_cons]
    exact or_congr eq_comm Iff.rfl
def AgreesOutside (free : List ℕ) (fixed I : ℕ) : Prop :=
  ∀ j ∉ free,I.testBit j = fixed.testBit j
theorem submask_restrict (free : List ℕ) (fixed I m : ℕ)
    (hI : AgreesOutside free fixed I) :
    submask m I ↔ submask m (fixed ||| freeMask free) ∧
      submask (restrictMask free m) (restrictMask free I) := by
  simp only [submask_iff]
  constructor
  · intro h
    constructor
    · intro j hj
      rw [Nat.testBit_or,Bool.or_eq_true]
      by_cases hjf : j ∈ free
      · exact Or.inr ((testBit_freeMask free j).2 hjf)
      · exact Or.inl ((hI j hjf).symm.trans (h j hj))
    · intro i hi
      by_cases hib : i < free.length
      · rw [testBit_restrictMask free m i hib] at hi
        rw [testBit_restrictMask free I i hib]
        exact h _ hi
      · have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt hib)
        simp [Nat.testBit_lt_two_pow ((restrictMask_lt free m).trans_le hpow)] at hi
  · rintro ⟨hallowed,hproj⟩ j hj
    by_cases hm : j ∈ free
    · obtain ⟨i,hi,he⟩ := List.getElem_of_mem hm
      have hb : (restrictMask free m).testBit i = true := by
        rw [testBit_restrictMask free m i hi,he,hj]
      have h := hproj i hb
      rwa [testBit_restrictMask free I i hi,he] at h
    · have hbit : (freeMask free).testBit j = false := by
        cases h : (freeMask free).testBit j
        · rfl
        · exact False.elim (hm ((testBit_freeMask free j).1 h))
      have hf := hallowed j hj
      rw [Nat.testBit_or,hbit,Bool.or_false] at hf
      exact (hI j hm).trans hf
def projectTerms (free : List ℕ) (fixed : ℕ) (t : Terms) : Terms :=
  let allowed := fixed ||| freeMask free
  t.filterMap fun r =>
    if submask r.1 allowed then some (restrictMask free r.1,r.2) else none
theorem score_projectTerms (free : List ℕ) (fixed I : ℕ) (t : Terms)
    (hi : AgreesOutside free fixed I) :
    score (restrictMask free I) (projectTerms free fixed t) = score I t := by
  induction t with
  | nil => rfl
  | cons r t ih =>
    have hm := submask_restrict free fixed I r.1 hi
    by_cases h : submask r.1 (fixed ||| freeMask free)
    · have he : submask r.1 I ↔ submask (restrictMask free r.1) (restrictMask free I) := by
        rw [hm,and_iff_right h]
      simp [projectTerms,h,score,he] at ih ⊢
      rw [ih]
    · have hn : ¬submask r.1 I := fun e => h (hm.1 e).1
      simpa [projectTerms,score,h,hn] using ih
def restrictRows (adj : ℕ → ℕ) (free : List ℕ) : List ℕ :=
  free.map fun i => restrictMask free (adj i)
def Independent (adj : ℕ → ℕ) (I : ℕ) : Prop :=
  ∀ i j,(adj i).testBit j = true → I.testBit i = true → I.testBit j = false
theorem restriction_independent (adj : ℕ → ℕ) (free : List ℕ) (I : ℕ)
    (hI : Independent adj I) (i : ℕ) (hi : i < (restrictRows adj free).length)
    (j : ℕ) (hj : j < i)
    (he : ((restrictRows adj free)[i]?.getD 0).testBit j = true) :
    (restrictMask free I).testBit i = false ∨ (restrictMask free I).testBit j = false := by
  have hi' : i < free.length := by simpa [restrictRows] using hi
  have hj' : j < free.length := hj.trans hi'
  rw [restrictRows,List.getElem?_map,List.getElem?_eq_getElem hi',
    Option.map_some,Option.getD_some,testBit_restrictMask free _ j hj'] at he
  rw [testBit_restrictMask free I i hi',testBit_restrictMask free I j hj']
  cases hh : I.testBit (free[i]'hi')
  · exact Or.inl rfl
  · exact Or.inr (hI _ _ he hh)
def omitVertex (free : List ℕ) (v : ℕ) : List ℕ :=
  free.filter fun w => w ≠ v
def omitNeighbors (adj : ℕ → ℕ) (free : List ℕ) (v : ℕ) : List ℕ :=
  free.filter fun w => (decide (w ≠ v)) && !(adj v).testBit w
def exclude (fixed v : ℕ) : ℕ := Nat.ldiff fixed (2^v)
def includeVertex (adj : ℕ → ℕ) (fixed v : ℕ) : ℕ :=
  Nat.ldiff fixed (adj v) ||| 2^v
def NonnegativeOn (adj : ℕ → ℕ) (free : List ℕ) (fixed : ℕ) (t : Terms) : Prop :=
  ∀ I,Independent adj I → AgreesOutside free fixed I → 0 ≤ score I t
theorem nonnegative_branch (adj : ℕ → ℕ) (free : List ℕ) (fixed v : ℕ) (t : Terms)
    (hoff : NonnegativeOn adj (omitVertex free v) (exclude fixed v) t)
    (hon : NonnegativeOn adj (omitNeighbors adj free v) (includeVertex adj fixed v) t) :
    NonnegativeOn adj free fixed t := by
  intro I hi hag
  cases hv : I.testBit v
  · apply hoff I hi
    intro j hj
    by_cases e : j = v
    · subst j
      simp [exclude,hv]
    · have hfree : j ∉ free := fun h => hj (List.mem_filter.2 ⟨h,by simp [e]⟩)
      simpa [exclude,Nat.testBit_two_pow_of_ne (Ne.symm e)] using hag j hfree
  · apply hon I hi
    intro j hj
    by_cases e : j = v
    · subst j
      simp [includeVertex,hv]
    · cases hn : (adj v).testBit j
      · have hfree : j ∉ free := fun h => hj (List.mem_filter.2 ⟨h,by simp [e,hn]⟩)
        simpa [includeVertex,hn,Nat.testBit_two_pow_of_ne (Ne.symm e)] using hag j hfree
      · have hj' := hi v j hn hv
        simp [includeVertex,hn,hj',Nat.testBit_two_pow_of_ne (Ne.symm e)]
theorem nonnegative_unconstrained (adj : ℕ → ℕ) (n : ℕ) (t : Terms)
    (h : NonnegativeOn adj (List.range n) 0 t) (I : ℕ)
    (hi : Independent adj I) (hb : I < 2^n) :
    0 ≤ score I t := by
  apply h I hi
  intro j hj
  have hle : n ≤ j := Nat.le_of_not_gt (fun h => hj (List.mem_range.2 h))
  rw [Nat.zero_testBit]
  exact Nat.testBit_lt_two_pow
    (hb.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hle))
def addProjection (width : ℕ) (free : List ℕ) (allowed : ℕ)
    (a : ℕ × ℕ) (r : ℕ × ℤ) : ℕ × ℕ :=
  if submask r.1 allowed then packAdd width a (restrictMask free r.1,r.2) else a
def packProjected (width : ℕ) (free : List ℕ) (fixed : ℕ)
    (blocks : List Terms) : ℕ × ℕ :=
  let add := addProjection width free (fixed ||| freeMask free)
  blocks.foldl (fun a b => b.foldl add a) (0,0)
def checkProjected (width : ℕ) (adj : ℕ → ℕ) (free : List ℕ)
    (fixed : ℕ) (blocks : List Terms) : Bool :=
  let n := free.length
  let (p,q) := packProjected width free fixed blocks
  let (g,valid) := auditGuards width (restrictRows adj free) (2^n-1)
  let word := g + zetaWord width n p - zetaWord width n q
  word &&& valid == valid
theorem packProjected_eq (width : ℕ) (free : List ℕ) (fixed : ℕ)
    (blocks : List Terms) :
    packProjected width free fixed blocks =
      packWords width (projectTerms free fixed blocks.flatten) := by
  let a := addProjection width free (fixed ||| freeMask free)
  have h₁ (t : Terms) (w : ℕ × ℕ) :
      t.foldl a w = (projectTerms free fixed t).foldl (packAdd width) w := by
    induction t generalizing w with
    | nil => rfl
    | cons r t ih =>
      rw [List.foldl_cons,ih]
      by_cases hr : submask r.1 (fixed ||| freeMask free) <;>
        simp [a,addProjection,projectTerms,hr]
  have h₂ (w : ℕ × ℕ) :
      blocks.foldl (fun w b => b.foldl a w) w =
      blocks.flatten.foldl a w := by
    induction blocks generalizing w with
    | nil => rfl
    | cons b bs ih => simp only [List.foldl_cons,ih,List.flatten_cons,List.foldl_append]
  exact (h₂ (0,0)).trans (h₁ blocks.flatten (0,0))
theorem projectTerms_support (free : List ℕ) (fixed : ℕ) (t : Terms) :
    ∀ r ∈ projectTerms free fixed t,r.1 < 2^free.length := by
  intro r hr
  obtain ⟨s,_,hs⟩ := List.mem_filterMap.1 hr
  by_cases ha : submask s.1 (fixed ||| freeMask free)
  · simp [ha] at hs
    rw [← hs]
    exact restrictMask_lt free s.1
  · simp [ha] at hs
theorem projectTerms_mass (free : List ℕ) (fixed : ℕ) (t : Terms) :
    totalMass (projectTerms free fixed t) ≤ totalMass t := by
  induction t with
  | nil => simp [projectTerms,totalMass]
  | cons r rs ih =>
    by_cases h : submask r.1 (fixed ||| freeMask free) <;>
      simp [projectTerms,totalMass,h] at ih ⊢ <;> omega
theorem checkProjected_sound {width : ℕ} (hw : 0 < width)
    (adj : ℕ → ℕ) (free : List ℕ) (fixed : ℕ) (blocks : List Terms)
    (hm : totalMass blocks.flatten * 2^free.length < 2^(width-1))
    (hc : checkProjected width adj free fixed blocks = true) :
    NonnegativeOn adj free fixed blocks.flatten := by
  intro I hI hag
  rw [← score_projectTerms free fixed I _ hag]
  let rows := restrictRows adj free
  have hlen : rows.length = free.length := by simp [rows,restrictRows]
  have hcore : auditPacked width rows (2^free.length-1)
      (packWords width (projectTerms free fixed blocks.flatten)) = true := by
    rw [← packProjected_eq]
    unfold auditPacked checkProjected at *
    rwa [hlen]
  apply auditPacked_sound hw rows _ _ hcore
  · intro r hr
    rw [hlen]
    exact projectTerms_support free fixed _ r hr
  · rw [hlen]
    exact (Nat.mul_le_mul_right _ (projectTerms_mass free fixed _)).trans_lt hm
  · rw [hlen]
    exact restrictMask_lt free I
  · intro i hi _
    rw [Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    exact hi.trans_eq hlen
  · exact fun i hi j hj => restriction_independent adj free I hI i hi j hj
end UDP
/- Exact integer arithmetic for the four radicals in the 29-vertex construction. -/
namespace SnailCoordinates
def extendAdd {K : Type} (add : K → K → K) (x y : K × K) : K × K :=
  (add x.1 y.1,add x.2 y.2)
def extendNeg {K : Type} (neg : K → K) (x : K × K) : K × K :=
  (neg x.1,neg x.2)
def extendMul {K : Type} (add mul : K → K → K) (D : K)
    (x y : K × K) : K × K :=
  (add (mul x.1 y.1) (mul D (mul x.2 y.2)),
    add (mul x.1 y.2) (mul x.2 y.1))
def extendEval {K : Type} (e : K → ℝ) (r : ℝ) (x : K × K) : ℝ :=
  e x.1 + r * e x.2
theorem extendEval_add {K : Type} (e : K → ℝ) (r : ℝ) (add : K → K → K)
    (hadd : ∀ x y,e (add x y) = e x + e y) (x y : K × K) :
    extendEval e r (extendAdd add x y) = extendEval e r x + extendEval e r y := by
  simp only [extendEval,extendAdd,hadd]
  ring
theorem extendEval_neg {K : Type} (e : K → ℝ) (r : ℝ) (neg : K → K)
    (hneg : ∀ x,e (neg x) = - e x) (x : K × K) :
    extendEval e r (extendNeg neg x) = - extendEval e r x := by
  simp only [extendEval,extendNeg,hneg]
  ring
theorem extendEval_mul {K : Type} (e : K → ℝ) (r : ℝ) (add mul : K → K → K)
    (D : K) (hr : r^2 = e D)
    (hadd : ∀ x y,e (add x y) = e x + e y)
    (hmul : ∀ x y,e (mul x y) = e x * e y) (x y : K × K) :
    extendEval e r (extendMul add mul D x y) = extendEval e r x * extendEval e r y := by
  simp only [extendEval,extendMul,hadd,hmul]
  linear_combination -(e x.2 * e y.2) * hr
abbrev K0 := ℤ
def int0 (q : ℤ) : K0 := q
def add0 (x y : K0) : K0 := x + y
def mul0 (x y : K0) : K0 := x * y
def neg0 (x : K0) : K0 := -x
def eval0 (q : K0) : ℝ := q
theorem eval0_add (x y : K0) : eval0 (add0 x y) = eval0 x + eval0 y := by
  simp [eval0,add0]
theorem eval0_neg (x : K0) : eval0 (neg0 x) = -eval0 x := by simp [eval0,neg0]
theorem eval0_mul (x y : K0) : eval0 (mul0 x y) = eval0 x * eval0 y := by simp [eval0,mul0]
theorem eval0_int (q : ℤ) : eval0 (int0 q) = q := rfl
abbrev K1 := K0 × K0
def int1 (q : ℤ) : K1 := (int0 q,int0 0)
def add1 := extendAdd (K := K0) add0
def neg1 := extendNeg (K := K0) neg0
def square1 : K0 := int0 3
def mul1 := extendMul (K := K0) add0 mul0 square1
noncomputable def radical1 : ℝ := Real.sqrt 3
noncomputable def eval1 := extendEval (K := K0) eval0 radical1
theorem eval1_int (q : ℤ) : eval1 (int1 q) = q := by
  simp [eval1,int1,extendEval,eval0_int]
theorem radical1_sq : radical1^2 = eval0 square1 := by
  unfold radical1
  rw [Real.sq_sqrt (by norm_num)]
  unfold square1
  rw [eval0_int]
  norm_num
theorem eval1_add (x y : K1) : eval1 (add1 x y) = eval1 x + eval1 y :=
  extendEval_add eval0 radical1 add0 eval0_add x y
theorem eval1_neg (x : K1) : eval1 (neg1 x) = -eval1 x :=
  extendEval_neg eval0 radical1 neg0 eval0_neg x
theorem eval1_mul (x y : K1) : eval1 (mul1 x y) = eval1 x * eval1 y :=
  extendEval_mul eval0 radical1 add0 mul0 square1 radical1_sq eval0_add eval0_mul x y
abbrev K2 := K1 × K1
def int2 (q : ℤ) : K2 := (int1 q,int1 0)
def add2 := extendAdd (K := K1) add1
def neg2 := extendNeg (K := K1) neg1
def square2 : K1 := int1 11
def mul2 := extendMul (K := K1) add1 mul1 square2
noncomputable def radical2 : ℝ := Real.sqrt 11
noncomputable def eval2 := extendEval (K := K1) eval1 radical2
theorem eval2_int (q : ℤ) : eval2 (int2 q) = q := by
  simp [eval2,int2,extendEval,eval1_int]
theorem radical2_sq : radical2^2 = eval1 square2 := by
  unfold radical2
  rw [Real.sq_sqrt (by norm_num)]
  unfold square2
  rw [eval1_int]
  norm_num
theorem eval2_add (x y : K2) : eval2 (add2 x y) = eval2 x + eval2 y :=
  extendEval_add eval1 radical2 add1 eval1_add x y
theorem eval2_neg (x : K2) : eval2 (neg2 x) = -eval2 x :=
  extendEval_neg eval1 radical2 neg1 eval1_neg x
theorem eval2_mul (x y : K2) : eval2 (mul2 x y) = eval2 x * eval2 y :=
  extendEval_mul eval1 radical2 add1 mul1 square2 radical2_sq eval1_add eval1_mul x y
abbrev K3 := K2 × K2
def int3 (q : ℤ) : K3 := (int2 q,int2 0)
def add3 := extendAdd (K := K2) add2
def neg3 := extendNeg (K := K2) neg2
def square3 : K2 := int2 5
def mul3 := extendMul (K := K2) add2 mul2 square3
noncomputable def radical3 : ℝ := Real.sqrt 5
noncomputable def eval3 := extendEval (K := K2) eval2 radical3
theorem eval3_int (q : ℤ) : eval3 (int3 q) = q := by
  simp [eval3,int3,extendEval,eval2_int]
theorem radical3_sq : radical3^2 = eval2 square3 := by
  unfold radical3
  rw [Real.sq_sqrt (by norm_num)]
  unfold square3
  rw [eval2_int]
  norm_num
theorem eval3_add (x y : K3) : eval3 (add3 x y) = eval3 x + eval3 y :=
  extendEval_add eval2 radical3 add2 eval2_add x y
theorem eval3_neg (x : K3) : eval3 (neg3 x) = -eval3 x :=
  extendEval_neg eval2 radical3 neg2 eval2_neg x
theorem eval3_mul (x y : K3) : eval3 (mul3 x y) = eval3 x * eval3 y :=
  extendEval_mul eval2 radical3 add2 mul2 square3 radical3_sq eval2_add eval2_mul x y
abbrev K4 := K3 × K3
def int4 (q : ℤ) : K4 := (int3 q,int3 0)
def add4 := extendAdd (K := K3) add3
def neg4 := extendNeg (K := K3) neg3
def square4 : K3 := (((830,0),(0,158)),((0,0),(0,0)))
def mul4 := extendMul (K := K3) add3 mul3 square4
noncomputable def radical4 : ℝ := Real.sqrt (830 + 158 * radical1 * radical2)
noncomputable def eval4 := extendEval (K := K3) eval3 radical4
theorem eval4_int (q : ℤ) : eval4 (int4 q) = q := by
  simp [eval4,int4,extendEval,eval3_int]
theorem radical4_sq : radical4^2 = eval3 square4 := by
  unfold radical4 square4
  rw [Real.sq_sqrt (by unfold radical1 radical2; positivity)]
  simp only [eval3,eval2,eval1,eval0,extendEval]
  push_cast
  ring
theorem eval4_add (x y : K4) : eval4 (add4 x y) = eval4 x + eval4 y :=
  extendEval_add eval3 radical4 add3 eval3_add x y
theorem eval4_neg (x : K4) : eval4 (neg4 x) = -eval4 x :=
  extendEval_neg eval3 radical4 neg3 eval3_neg x
theorem eval4_mul (x y : K4) : eval4 (mul4 x y) = eval4 x * eval4 y :=
  extendEval_mul eval3 radical4 add3 mul3 square4 radical4_sq eval3_add eval3_mul x y
abbrev Coordinates := K4 × K4
def add (x y : Coordinates) : Coordinates := (add4 x.1 y.1,add4 x.2 y.2)
def neg (x : Coordinates) : Coordinates := (neg4 x.1,neg4 x.2)
def sub (x y : Coordinates) : Coordinates := add x (neg y)
def conj (x : Coordinates) : Coordinates := (x.1,neg4 x.2)
def mul (x y : Coordinates) : Coordinates :=
  (add4 (mul4 x.1 y.1) (neg4 (mul4 x.2 y.2)),
    add4 (mul4 x.1 y.2) (mul4 x.2 y.1))
def squareNorm (x : Coordinates) : K4 := add4 (mul4 x.1 x.1) (mul4 x.2 x.2)
noncomputable def toComplex (x : Coordinates) : ℂ := ⟨eval4 x.1,eval4 x.2⟩
theorem toComplex_sub (x y : Coordinates) : toComplex (sub x y) = toComplex x - toComplex y := by
  apply Complex.ext <;> simp [toComplex,sub,add,neg,eval4_add,eval4_neg,sub_eq_add_neg]
theorem toComplex_conj (x : Coordinates) : toComplex (conj x) = star (toComplex x) := by
  apply Complex.ext <;> simp [toComplex,conj,eval4_neg]
theorem toComplex_mul (x y : Coordinates) : toComplex (mul x y) = toComplex x * toComplex y := by
  apply Complex.ext <;>
    simp [toComplex,mul,eval4_add,eval4_mul,eval4_neg,sub_eq_add_neg]
theorem eval_squareNorm (x : Coordinates) :
    eval4 (squareNorm x) = Complex.normSq (toComplex x) := by
  simp [Complex.normSq_apply,squareNorm,toComplex,eval4_add,eval4_mul]
end SnailCoordinates
namespace UnitDistanceCertificate
def oriented (reverse : Bool) (z : ℂ) : ℂ :=
  if reverse then star z else z
end UnitDistanceCertificate
namespace SnailCoordinates
def scaleFactor : ℤ := 384
def liftK2 (x : K2) : K4 := ((x,int2 0),int3 0)
theorem eval4_liftK2 (x : K2) : eval4 (liftK2 x) = eval2 x := by
  simp [liftK2,eval4,extendEval,eval3_int]; simp [eval3,extendEval,eval2_int]
def mkPt2 (a b c d : ℤ) : K2 × K2 := (((a,0),(0,b)),((0,c),(d,0)))
def verts2 : Array (K2 × K2) := #[
  (((0,0),(0,0)),((0,0),(0,0))),
  (((0,0),(0,0)),((0,0),(0,0))),
  mkPt2 (1792) (0) (768) (128),
  mkPt2 (1728) (0) (768) (192),
  mkPt2 (1504) (-32) (736) (32),
  mkPt2 (1824) (-32) (736) (96),
  mkPt2 (1760) (-32) (736) (160),
  mkPt2 (2144) (-32) (736) (160),
  mkPt2 (1952) (-32) (928) (160),
  mkPt2 (1888) (-32) (544) (224),
  mkPt2 (2080) (-32) (736) (224),
  mkPt2 (1888) (-32) (928) (224),
  mkPt2 (2048) (-64) (896) (64),
  mkPt2 (2176) (-64) (704) (128),
  mkPt2 (1600) (-64) (896) (128),
  mkPt2 (1984) (-64) (896) (128),
  mkPt2 (2112) (-64) (704) (192),
  mkPt2 (1920) (-64) (896) (192),
  mkPt2 (1664) (-64) (704) (256),
  mkPt2 (1856) (-64) (896) (256),
  mkPt2 (1984) (-64) (704) (320),
  mkPt2 (1952) (-96) (480) (160),
  mkPt2 (1760) (-96) (672) (160),
  mkPt2 (2144) (-96) (672) (160),
  mkPt2 (1696) (-96) (672) (224),
  mkPt2 (2080) (-96) (672) (224),
  mkPt2 (1888) (-96) (864) (224),
  mkPt2 (2272) (-96) (864) (224),
  mkPt2 (1984) (-128) (832) (128)]
def v2 (i : Fin 29) : K2 × K2 := verts2[i.val]?.getD (((0,0),(0,0)),((0,0),(0,0)))
def vertex0 : Coordinates := (((((1600,0),(0, -64)),((-72,0),(0, -8))),(((0,0),(0,0)),((0,0),(0,0)))),((((0,728),(8,0)),((0,64),(0,0))),(((0,0),(0,0)),((0,0),(0,0)))))
def vertex1 : Coordinates := (((((1648,0),(0, -64)),((0,0),(0,0))),(((0,1),(-3,0)),((0,0),(0,0)))),((((0,632),(56,0)),((0,0),(0,0))),(((9,0),(0, -1)),((0,0),(0,0)))))
def vertices (i : Fin 29) : Coordinates :=
  if i.val = 0 then vertex0
  else if i.val = 1 then vertex1
  else (liftK2 (v2 i).1,liftK2 (v2 i).2)
noncomputable def toComplex2 (x : K2 × K2) : ℂ := ⟨eval2 x.1,eval2 x.2⟩
theorem toComplex_eq_v2 (i : Fin 29) (hi : 2 ≤ i.val) :
    toComplex (vertices i) = toComplex2 (v2 i) := by
  have h0 : i.val ≠ 0 := by omega
  have h1 : i.val ≠ 1 := by omega
  simp [vertices,h0,h1,toComplex,toComplex2,eval4_liftK2]
def edges : List (Fin 29 × Fin 29) := [(0,4),(1,4),(2,8),(3,5),(3,11),(4,5),(5,7),(5,15),(6,7),(6,8),(6,10),(6,14),(6,17),(6,18),(6,22),(7,8),(7,15),(7,23),(8,12),(8,19),(9,10),(10,11),(10,13),(10,17),(10,20),(10,25),(11,15),(11,26),(13,15),(13,25),(14,15),(14,17),(15,26),(15,28),(16,17),(16,27),(18,19),(18,20),(18,22),(20,25),(21,22),(21,23),(22,23),(22,25),(23,28),(24,25),(24,26),(25,26),(25,27),(26,27),(26,28)]
def Encloses (a : ℚ × ℚ) (x : ℝ) : Prop :=
  (a.1 : ℝ) ≤ x ∧ x ≤ (a.2 : ℝ)
def extendBounds {K : Type} (bounds : K → ℚ × ℚ) (r : ℚ × ℚ)
    (x : K × K) : ℚ × ℚ :=
  ((bounds x.1).1 + min (r.1 * (bounds x.2).1) (r.2 * (bounds x.2).1),
    (bounds x.1).2 + max (r.1 * (bounds x.2).2) (r.2 * (bounds x.2).2))
theorem extendBounds_sound {K : Type} (bounds : K → ℚ × ℚ) (e : K → ℝ)
    (H : ∀ a,Encloses (bounds a) (e a)) {r : ℝ} {s : ℚ × ℚ}
    (hr₀ : 0 ≤ r) (hr : Encloses s r) (x : K × K) :
    Encloses (extendBounds bounds s x) (extendEval e r x) := by
  obtain ⟨hl,hu⟩ := hr
  obtain ⟨h₁l,h₁u⟩ := H x.1
  obtain ⟨h₂l,h₂u⟩ := H x.2
  unfold Encloses extendBounds extendEval
  simp only [Rat.cast_add,Rat.cast_mul,Rat.cast_min,Rat.cast_max]
  refine ⟨add_le_add h₁l ?_,add_le_add h₁u ?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left h₂l hr₀)
    by_cases ha : 0 ≤ ((bounds x.2).1 : ℝ)
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hl ha)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right hu (le_of_not_ge ha))
  · refine (mul_le_mul_of_nonneg_left h₂u hr₀).trans ?_
    by_cases ha : 0 ≤ ((bounds x.2).2 : ℝ)
    · exact (mul_le_mul_of_nonneg_right hu ha).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_right hl (le_of_not_ge ha)).trans (le_max_left _ _)
theorem sqrt_between {a b v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₁ : a^2 ≤ v) (h₂ : v ≤ b^2) : a ≤ Real.sqrt v ∧ Real.sqrt v ≤ b := by
  have hv : 0 ≤ v := (sq_nonneg a).trans h₁
  refine ⟨(sq_le_sq₀ ha (Real.sqrt_nonneg _)).1 ?_,
    (sq_le_sq₀ (Real.sqrt_nonneg _) hb).1 ?_⟩
  · simpa only [Real.sq_sqrt hv] using h₁
  · simpa only [Real.sq_sqrt hv] using h₂
def root1Box : ℚ × ℚ := (17320/10000,17321/10000)
def root2Box : ℚ × ℚ := (33166/10000,33167/10000)
def root3Box : ℚ × ℚ := (22360/10000,22361/10000)
def root4Box : ℚ × ℚ := (416848/10000,416852/10000)
theorem root1Bound : Encloses root1Box radical1 := by
  norm_num [Encloses,root1Box,radical1]
  exact sqrt_between (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem root2Bound : Encloses root2Box radical2 := by
  norm_num [Encloses,root2Box,radical2]
  exact sqrt_between (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem root3Bound : Encloses root3Box radical3 := by
  norm_num [Encloses,root3Box,radical3]
  exact sqrt_between (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem root4Bound : Encloses root4Box radical4 := by
  have hmul : radical1 * radical2 = Real.sqrt 33 := by
    rw [radical1,radical2,← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have hx : (574456/100000 : ℝ) ≤ Real.sqrt 33 ∧ Real.sqrt 33 ≤ (574457/100000 : ℝ) :=
    sqrt_between (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold Encloses root4Box radical4
  push_cast
  rw [mul_assoc,hmul]
  exact sqrt_between (by norm_num) (by norm_num)
    (by linarith only [hx.1]) (by linarith only [hx.2])
def bounds0 (r : ℤ) : ℚ × ℚ := (r,r)
theorem bounds0_sound (r : ℤ) : Encloses (bounds0 r) (eval0 r) := by
  simp [bounds0,Encloses,eval0]
def bounds1 := extendBounds (K := K0) bounds0 root1Box
theorem bounds1_sound (v : K1) : Encloses (bounds1 v) (eval1 v) :=
  extendBounds_sound _ _ bounds0_sound (by unfold radical1; positivity) root1Bound v
def bounds2 := extendBounds (K := K1) bounds1 root2Box
theorem bounds2_sound (v : K2) : Encloses (bounds2 v) (eval2 v) :=
  extendBounds_sound _ _ bounds1_sound (by unfold radical2; positivity) root2Bound v
def bounds3 := extendBounds (K := K2) bounds2 root3Box
theorem bounds3_sound (v : K3) : Encloses (bounds3 v) (eval3 v) :=
  extendBounds_sound _ _ bounds2_sound (by unfold radical3; positivity) root3Bound v
def bounds4 := extendBounds (K := K3) bounds3 root4Box
theorem bounds4_sound (v : K4) : Encloses (bounds4 v) (eval4 v) :=
  extendBounds_sound _ _ bounds3_sound (by unfold radical4; positivity) root4Bound v
def edgeCheck (e : Fin 29 × Fin 29) : Bool :=
  decide (squareNorm (sub (vertices e.1) (vertices e.2)) = int4 (scaleFactor^2))
set_option maxHeartbeats 0 in
theorem edgeAudit : edges.all edgeCheck = true := by
  decide +kernel
theorem edge_dist {i j : Fin 29} (h : (i,j) ∈ edges) :
    dist (toComplex (vertices i) / 384) (toComplex (vertices j) / 384) = 1 := by
  have hcheck := List.all_eq_true.1 edgeAudit _ h
  have hr := congrArg eval4 (of_decide_eq_true hcheck)
  rw [eval_squareNorm,toComplex_sub,eval4_int,Complex.normSq_eq_norm_sq] at hr
  have hs : ‖toComplex (vertices i) - toComplex (vertices j)‖^2 = (384 : ℝ)^2 := by
    norm_num [scaleFactor] at hr ⊢
    exact hr
  have he := (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 384)).1 hs
  rw [dist_eq_norm,← sub_div,norm_div,he]
  norm_num
structure Motion where
  reflect : Bool
  source : Fin 29 × Fin 29
  target : Fin 29 × Fin 29
  pairs : List (Fin 29 × Fin 29)
def mkMotion (r : Bool) (ps : List (Fin 29 × Fin 29)) : Motion :=
  match ps with
  | p0 :: p1 :: _ => ⟨r,(p0.1,p1.1),(p0.2,p1.2),ps⟩
  | _ => ⟨r,(0,0),(0,0),ps⟩
def transformed (m : Motion) (i : Fin 29) : Coordinates :=
  if m.reflect then conj (vertices i) else vertices i
def u (m : Motion) : Coordinates :=
  sub (transformed m m.source.2) (transformed m m.source.1)
def v (m : Motion) : Coordinates :=
  sub (vertices m.target.2) (vertices m.target.1)
def motionCheck (m : Motion) : Bool :=
  decide (0 < (bounds4 (squareNorm (u m))).1 ∧ squareNorm (u m) = squareNorm (v m)) &&
    m.pairs.all (fun e =>
      let lhs := mul (v m) (sub (transformed m e.1) (transformed m m.source.1))
      let rhs := mul (sub (vertices e.2) (vertices m.target.1)) (u m)
      decide (lhs.1 = rhs.1) && decide (lhs.2 = rhs.2))
def sub2 (x y : K2 × K2) : K2 × K2 := (add2 x.1 (neg2 y.1),add2 x.2 (neg2 y.2))
def conj2 (x : K2 × K2) : K2 × K2 := (x.1,neg2 x.2)
def mulC2 (x y : K2 × K2) : K2 × K2 :=
  (add2 (mul2 x.1 y.1) (neg2 (mul2 x.2 y.2)),add2 (mul2 x.1 y.2) (mul2 x.2 y.1))
def sqNorm2 (x : K2 × K2) : K2 := add2 (mul2 x.1 x.1) (mul2 x.2 x.2)
theorem toComplex2_sub (x y : K2 × K2) : toComplex2 (sub2 x y) = toComplex2 x - toComplex2 y := by
  apply Complex.ext <;> simp [toComplex2,sub2,eval2_add,eval2_neg,sub_eq_add_neg]
theorem toComplex2_conj (x : K2 × K2) : toComplex2 (conj2 x) = star (toComplex2 x) := by
  apply Complex.ext <;> simp [toComplex2,conj2,eval2_neg]
theorem toComplex2_mul (x y : K2 × K2) : toComplex2 (mulC2 x y) = toComplex2 x * toComplex2 y := by
  apply Complex.ext <;> simp [toComplex2,mulC2,eval2_add,eval2_mul,eval2_neg,sub_eq_add_neg]
theorem eval_sqNorm2 (x : K2 × K2) : eval2 (sqNorm2 x) = Complex.normSq (toComplex2 x) := by
  simp [Complex.normSq_apply,sqNorm2,toComplex2,eval2_add,eval2_mul]
def transformed2 (m : Motion) (i : Fin 29) : K2 × K2 :=
  if m.reflect then conj2 (v2 i) else v2 i
def u2 (m : Motion) : K2 × K2 := sub2 (transformed2 m m.source.2) (transformed2 m m.source.1)
def w2 (m : Motion) : K2 × K2 := sub2 (v2 m.target.2) (v2 m.target.1)
def motionCheck2 (m : Motion) : Bool :=
  decide (2 ≤ m.source.1.val ∧ 2 ≤ m.source.2.val ∧ 2 ≤ m.target.1.val ∧ 2 ≤ m.target.2.val) &&
  m.pairs.all (fun e => decide (2 ≤ e.1.val ∧ 2 ≤ e.2.val)) &&
  decide (0 < (bounds2 (sqNorm2 (u2 m))).1 ∧ sqNorm2 (u2 m) = sqNorm2 (w2 m)) &&
  m.pairs.all (fun e =>
    let lhs := mulC2 (w2 m) (sub2 (transformed2 m e.1) (transformed2 m m.source.1))
    let rhs := mulC2 (sub2 (v2 e.2) (v2 m.target.1)) (u2 m)
    decide (lhs.1 = rhs.1) && decide (lhs.2 = rhs.2))
def motionCheckFast (m : Motion) : Bool :=
  if m.pairs.all (fun e => decide (2 ≤ e.1.val ∧ 2 ≤ e.2.val)) then motionCheck2 m else motionCheck m
def rawMotions : List (Bool × List (Fin 29 × Fin 29)) := [
  (false,[(2,20),(7,19),(8,18),(9,27),(10,26),(11,24),(13,11),(14,9),(16,17),(18,23),(19,22),(20,28),(22,7),(23,8),(24,13),(25,15),(27,14),(28,2)]),
  (true,[(2,24),(3,18),(4,21),(5,22),(8,26),(11,19),(12,28),(14,16),(16,14),(17,17),(18,3),(19,11),(21,4),(22,5),(24,2),(26,8),(28,12)]),
  (true,[(2,23),(3,25),(5,13),(6,16),(9,9),(11,26),(12,12),(13,5),(15,15),(16,6),(17,17),(19,19),(23,2),(25,3),(26,11)]),
  (true,[(2,12),(6,15),(7,5),(9,16),(13,2),(16,6),(17,14),(18,26),(20,24),(22,11),(23,3),(24,19)]),
  (true,[(3,12),(5,8),(6,15),(7,7),(8,5),(10,13),(12,3),(13,10),(14,14),(15,6),(16,16),(18,28),(22,26),(25,25),(26,22),(28,18)]),
  (true,[(2,11),(3,8),(5,19),(6,17),(8,10),(11,7),(12,20),(16,27),(17,16),(19,13),(24,28),(26,23)]),
  (true,[(2,14),(4,4),(9,28),(10,26),(11,11),(13,24),(14,2),(20,27),(24,13),(25,25),(26,10),(27,20),(28,9)]),
  (false,[(2,12),(6,15),(7,13),(9,6),(10,7),(13,23),(16,16),(18,11),(21,24),(22,26),(23,25),(24,19)]),
  (true,[(2,18),(5,24),(7,26),(9,14),(10,17),(11,10),(15,25),(17,16),(18,5),(19,7),(23,28),(26,13)]),
  (true,[(2,2),(5,6),(6,5),(7,7),(9,12),(12,9),(13,16),(16,13),(21,28),(23,23),(28,21)]),
  (true,[(2,8),(3,15),(5,11),(6,17),(7,10),(8,6),(9,27),(10,16),(19,22),(23,20),(26,24)]),
  (true,[(2,2),(3,5),(5,3),(6,6),(9,16),(16,9),(18,22),(20,21),(21,20),(22,18),(24,24)]),
  (true,[(2,9),(9,2),(11,24),(13,13),(14,20),(15,25),(20,14),(24,11),(25,15),(26,26),(27,28),(28,27)]),
  (true,[(2,3),(3,2),(6,6),(7,10),(9,15),(10,7),(15,9),(16,16),(22,22),(23,25),(25,23)]),
  (false,[(6,27),(7,26),(8,25),(11,23),(12,20),(13,19),(16,17),(17,16),(19,13),(20,12),(23,11),(25,8),(26,7),(27,6)]),
  (false,[(2,2),(3,6),(6,5),(9,13),(10,15),(11,14),(14,4),(16,12),(20,28)]),
  (false,[(2,3),(5,2),(6,6),(7,8),(9,16),(10,17),(16,15),(17,14),(18,22),(23,12)]),
  (false,[(2,9),(7,16),(10,25),(11,24),(12,5),(13,13),(16,23),(17,22),(27,28)]),
  (false,[(2,4),(8,5),(11,2),(14,14),(17,6),(19,3),(27,9),(28,24)]),
  (true,[(2,12),(5,15),(7,13),(12,6),(13,16),(16,23),(23,25),(27,21),(28,24)]),
  (true,[(2,7),(3,16),(6,10),(8,6),(10,9),(14,11),(15,3),(18,20),(19,18)]),
  (false,[(2,24),(3,22),(4,20),(5,18),(9,14),(14,9),(18,5),(20,4),(22,3),(24,2)]),
  (true,[(2,7),(3,13),(4,11),(5,10),(6,16),(15,9),(19,21)]),
  (false,[(2,24),(4,9),(6,22),(9,28),(13,14),(21,12),(28,4)]),
  (true,[(2,9),(4,20),(13,2),(14,24),(27,4),(28,14)]),
  (false,[(2,13),(3,7),(4,28),(5,23),(6,16),(9,9),(14,27),(24,20)]),
  (true,[(2,16),(3,25),(5,10),(7,9),(11,24),(12,3),(14,19),(17,18)]),
  (true,[(2,23),(5,16),(6,25),(8,22),(12,6),(13,9),(14,26),(17,24),(22,20)]),
  (true,[(2,8),(5,17),(6,15),(8,7),(13,27),(15,16),(17,13),(22,28)]),
  (true,[(3,20),(5,25),(7,26),(10,19),(15,27),(16,17),(21,5),(22,7),(23,15),(25,8)]),
  (false,[(3,5),(8,13),(11,7),(13,21),(15,23),(17,16),(19,10),(22,24),(24,18)]),
  (true,[(2,13),(3,16),(6,7),(7,5),(8,15),(10,6),(11,17),(16,2),(17,8),(19,11)]),
  (true,[(2,25),(5,16),(8,26),(10,18),(12,15),(13,6),(15,17),(17,19),(23,3)]),
  (true,[(2,24),(6,22),(8,25),(11,16),(14,21),(16,28),(17,23),(19,13),(20,12)]),
  (true,[(2,9),(7,6),(8,10),(10,3),(12,13),(13,5),(15,7),(16,2)]),
  (false,[(2,14),(8,17),(11,11),(13,24),(15,26),(16,18),(17,19),(27,20)]),
  (false,[(2,13),(8,10),(12,9),(16,2),(19,11),(21,4),(24,14)]),
  (true,[(2,19),(3,11),(4,24),(5,26),(6,17),(14,16),(15,27),(24,12)]),
  (true,[(2,4),(11,14),(14,2),(26,15),(27,28),(28,13)]),
  (false,[(2,12),(5,15),(7,5),(12,16),(13,6),(15,7),(16,2),(23,3)]),
  (false,[(5,20),(13,19),(15,18),(16,26),(17,24),(22,16),(23,17),(24,23),(26,22),(28,6)]),
  (false,[(2,9),(9,23),(10,7),(13,5),(15,3),(24,26),(25,15),(26,11)]),
  (true,[(2,22),(3,24),(4,13),(14,17),(15,14),(22,3)]),
  (true,[(3,3),(9,17),(10,10),(13,20),(17,9),(20,13),(22,24),(24,22),(25,25)]),
  (true,[(2,25),(5,23),(6,16),(8,27),(9,6),(10,17),(16,15),(23,12)]),
  (true,[(2,5),(5,6),(9,23),(13,9),(22,24)]),
  (true,[(2,11),(5,17),(6,8),(12,27),(14,7),(22,12)]),
  (false,[(3,2),(6,5),(10,7),(11,8),(15,12),(16,13),(17,15),(19,17),(24,22),(25,23)]),
  (true,[(5,23),(6,25),(7,22),(10,24),(14,27),(17,26),(18,20),(22,10),(23,6),(26,19),(28,8)]),
  (true,[(3,3),(6,6),(7,17),(8,10),(10,8),(12,25),(15,16),(16,15),(17,7),(25,12)]),
  (false,[(5,9),(8,18),(12,6),(13,16),(16,25),(17,24),(22,21),(23,23)]),
  (false,[(2,9),(7,6),(9,13),(13,2),(16,5),(27,4)]),
  (false,[(3,6),(5,22),(8,16),(10,9),(11,10),(14,26),(15,25),(26,20)]),
  (false,[(3,28),(10,22),(11,23),(16,24),(17,25),(18,17),(19,16),(20,6),(24,19),(25,18)]),
  (false,[(2,25),(5,16),(6,23),(8,22),(10,28),(12,6),(13,15),(23,12)]),
  (false,[(3,9),(7,7),(8,6),(10,16),(15,5),(16,13),(18,21),(19,22)]),
  (true,[(2,3),(5,6),(6,2),(7,8),(12,16),(13,15),(15,7),(23,12)]),
  (true,[(2,9),(7,16),(9,5),(10,7),(13,23),(16,13)]),
  (false,[(2,15),(3,8),(6,17),(7,16),(10,10),(13,25),(15,27),(25,20)]),
  (false,[(3,25),(5,20),(7,18),(9,17),(17,9),(18,7),(20,5),(25,3)]),
  (false,[(2,3),(3,6),(6,2),(19,4)]),
  (true,[(2,3),(3,6),(10,9),(18,24)]),
  (true,[(2,4),(11,2),(20,13),(27,9)]),
  (true,[(2,5),(12,9),(16,23),(19,26)]),
  (false,[(2,6),(5,5),(7,15),(8,14),(9,23),(13,12)]),
  (true,[(3,18),(6,24),(10,26),(17,25),(19,16),(20,15),(25,28),(26,23)]),
  (false,[(6,10),(8,11),(11,19),(14,6),(15,8),(17,17),(18,25),(19,26),(22,13),(24,23),(28,12)]),
  (false,[(6,25),(7,24),(10,22),(11,21),(13,18),(18,13),(21,11),(22,10),(24,7),(25,6)]),
  (false,[(2,17),(3,8),(5,19),(6,11),(8,10),(10,3),(12,20)]),
  (false,[(2,11),(8,26),(12,27),(16,20),(19,24),(24,9)]),
  (true,[(2,13),(4,17),(5,16),(6,23),(12,9),(14,22),(17,21)]),
  (false,[(5,2),(6,3),(13,7),(15,8),(16,10),(17,11),(23,16),(24,18),(26,19)]),
  (false,[(9,20),(13,11),(16,19),(21,16),(23,17),(24,24),(25,26),(28,14)]),
  (false,[(2,16),(3,13),(5,10),(6,7),(7,6),(10,5),(13,3),(16,2)]),
  (true,[(3,8),(6,11),(8,3),(10,10),(11,6),(18,26),(20,25),(25,20),(26,18)]),
  (false,[(3,27),(7,19),(10,17),(11,16),(16,11),(17,10),(19,7),(27,3)]),
  (true,[(5,11),(6,8),(14,6),(15,10),(17,7),(18,12),(23,27),(26,13),(28,25)]),
  (false,[(2,14),(9,18),(10,22),(24,10),(25,25),(26,13)]),
  (false,[(3,12),(10,13),(16,23),(18,17),(20,10),(24,26),(25,25),(26,27)]),
  (true,[(2,7),(3,10),(7,2),(8,8),(10,3),(11,11)]),
  (false,[(2,11),(3,17),(6,8),(11,14),(14,2),(18,12)]),
  (false,[(2,18),(3,24),(16,14),(22,5)]),
  (true,[(2,18),(8,19),(13,14),(14,10),(15,17),(17,11),(22,2)]),
  (false,[(2,26),(4,10),(5,17),(15,14),(22,12)]),
  (false,[(2,26),(5,19),(6,17),(10,14),(14,10),(17,6),(19,5),(26,2)]),
  (true,[(3,24),(6,22),(11,26),(14,23),(15,28),(18,6),(19,17),(24,5),(26,15)]),
  (false,[(5,27),(8,23),(13,17),(15,16),(16,15),(17,13),(23,8),(27,5)]),
  (false,[(9,28),(13,24),(16,22),(17,21),(21,17),(22,16),(24,13),(28,9)]),
  (true,[(12,12),(13,13),(16,23),(17,28),(22,27),(23,16),(25,25),(27,22),(28,17)]),
  (true,[(2,2),(10,15),(11,11),(13,13),(15,10),(27,27)]),
  (true,[(2,3),(8,5),(12,15),(19,4)]),
  (false,[(2,10),(3,16),(6,7),(7,8),(8,6),(10,15),(15,2),(17,5)]),
  (false,[(2,12),(12,23),(16,6),(27,18)]),
  (false,[(2,19),(3,26),(5,11),(6,17),(14,6),(17,14),(24,12)]),
  (true,[(3,28),(5,15),(9,25),(10,22),(13,6),(15,14),(22,19),(25,18)]),
  (true,[(4,8),(5,7),(6,13),(22,25),(26,21)]),
  (true,[(6,27),(7,16),(10,25),(12,8),(13,10),(15,17),(17,26),(25,20),(27,18)]),
  (true,[(16,2),(19,4),(21,11),(23,3),(24,14),(25,6)]),
  (false,[(2,2),(3,5),(11,4)]),
  (false,[(2,2),(24,26)]),
  (false,[(7,23),(9,15),(10,13),(13,25),(16,16),(21,19),(25,10)]),
  (false,[(2,3),(25,23),(27,28)]),
  (true,[(2,6),(13,12),(14,19)]),
  (false,[(2,7),(3,13),(8,5),(10,12)]),
  (false,[(2,7),(3,16),(6,13),(8,15),(15,12),(19,28)]),
  (true,[(5,12),(9,23),(13,5),(21,10),(22,17),(23,6),(24,26)]),
  (true,[(2,10),(10,2),(14,26),(15,15),(26,14)]),
  (true,[(2,13),(4,28),(9,9),(13,2),(28,4)]),
  (false,[(2,13),(11,17),(14,22),(15,6),(26,14)]),
  (false,[(2,17),(10,18),(11,22),(13,20),(14,13),(15,25)]),
  (false,[(2,18),(8,6),(19,7),(27,12)]),
  (true,[(2,28),(8,15),(19,7),(27,3)]),
  (true,[(3,11),(6,19),(11,10),(14,18),(15,20),(19,16),(26,25)]),
  (false,[(4,1),(7,25)]),
  (true,[(4,12),(9,21),(12,4),(21,9),(24,24)]),
  (false,[(5,25),(6,23),(7,22),(8,21),(21,8),(22,7),(23,6),(25,5)]),
  (false,[(5,27),(12,17),(14,23),(17,28),(28,12)]),
  (false,[(6,23),(7,21),(18,7),(21,18),(24,10),(25,9)]),
  (false,[(7,0),(14,12)]),
  (true,[(7,21),(15,23),(17,25),(25,9),(28,7)]),
  (true,[(8,15),(12,11),(15,17),(16,27),(19,28),(27,25)]),
  (false,[(10,15),(13,26),(15,27),(16,17),(23,19),(25,11),(27,10)])]
def chunkedMotions : List Motion := rawMotions.map fun p => mkMotion p.1 p.2
abbrev CM (i n : ℕ) : Prop := ((chunkedMotions.drop i).take n).all motionCheckFast = true
set_option maxHeartbeats 0 in set_option maxRecDepth 16384 in def mg0 : PLift (CM 0 31) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in set_option maxRecDepth 16384 in def mg1 : PLift (CM 31 31) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in set_option maxRecDepth 16384 in def mg2 : PLift (CM 62 31) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in set_option maxRecDepth 16384 in def mg3 : PLift (CM 93 31) := ⟨by decide +kernel⟩
theorem all_drop_step {α : Type} {p : α → Bool} {l : List α} {i n : ℕ}
    (h1 : ((l.drop i).take n).all p = true) (h2 : (l.drop (i + n)).all p = true) :
    (l.drop i).all p = true := by
  have hsp : l.drop i = (l.drop i).take n ++ l.drop (i + n) := by
    rw [← List.drop_drop,List.take_append_drop]
  rw [hsp, List.all_append, h1, h2]
  rfl
theorem chunkedAudit : chunkedMotions.all motionCheckFast = true := by
  have h4 : (chunkedMotions.drop 124).all motionCheckFast = true := by decide +kernel
  have h3 := all_drop_step mg3.down h4
  have h2 := all_drop_step mg2.down h3
  have h1 := all_drop_step mg1.down h2
  exact all_drop_step mg0.down h1
theorem transformed_eval (m : Motion) (i : Fin 29) :
    toComplex (transformed m i) =
      UnitDistanceCertificate.oriented m.reflect (toComplex (vertices i)) := by
  cases h : m.reflect <;> simp [h,transformed,UnitDistanceCertificate.oriented,toComplex_conj]
theorem motionCheck_sound (m : Motion) (hm : motionCheck m = true) :
    ∃ a b : ℂ,‖a‖ = 1 ∧ ∀ e ∈ m.pairs,
      a * UnitDistanceCertificate.oriented m.reflect (toComplex (vertices e.1)) + b =
        toComplex (vertices e.2) := by
  let x (i : Fin 29) := toComplex (transformed m i)
  let y (i : Fin 29) := toComplex (vertices i)
  let c := toComplex (u m)
  let d := toComplex (v m)
  let a := d / c
  let b := y m.target.1 - a * x m.source.1
  simp only [motionCheck,Bool.and_eq_true] at hm
  have han : 0 < (bounds4 (squareNorm (u m))).1 ∧ squareNorm (u m) = squareNorm (v m) :=
    of_decide_eq_true hm.1
  have hcp : 0 < Complex.normSq c := by
    have hlo := (bounds4_sound (squareNorm (u m))).1
    rw [eval_squareNorm] at hlo
    exact (Rat.cast_pos.2 han.1).trans_le hlo
  have hcn : c ≠ 0 := Complex.normSq_pos.1 hcp
  have hnd : ‖d‖ = ‖c‖ := by
    have h := congrArg eval4 han.2.symm
    rw [eval_squareNorm,eval_squareNorm,Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h
  have ha : ‖a‖ = 1 := by
    dsimp [a]
    rw [norm_div,hnd,div_self (norm_ne_zero_iff.2 hcn)]
  refine ⟨a,b,ha,?_⟩
  intro e he
  rw [← transformed_eval]
  change a * x e.1 + b = y e.2
  have hraw := List.all_eq_true.1 hm.2 e he
  simp only [Bool.and_eq_true] at hraw
  have heq :
      mul (v m) (sub (transformed m e.1) (transformed m m.source.1)) =
      mul (sub (vertices e.2) (vertices m.target.1)) (u m) :=
    Prod.ext (of_decide_eq_true hraw.1) (of_decide_eq_true hraw.2)
  have heq' := congrArg toComplex heq
  rw [toComplex_mul,toComplex_mul,toComplex_sub,toComplex_sub] at heq'
  change d * (x e.1 - x m.source.1) = (y e.2 - y m.target.1) * c at heq'
  have hs : a * (x e.1 - x m.source.1) = y e.2 - y m.target.1 := by
    calc
      _ = (d * (x e.1 - x m.source.1)) / c := by unfold a; ring
      _ = _ := (div_eq_iff hcn).2 heq'
  unfold b
  linear_combination hs
noncomputable def point (i : Fin 29) : ℂ := toComplex (vertices i) / 384
theorem scaled_orientation (reverse : Bool) (z : ℂ) :
    UnitDistanceCertificate.oriented reverse z / 384 =
      UnitDistanceCertificate.oriented reverse (z / 384) := by
  cases reverse <;> simp [UnitDistanceCertificate.oriented]
theorem transformed2_eval (m : Motion) (i : Fin 29) (hi : 2 ≤ i.val) :
    toComplex2 (transformed2 m i) =
      UnitDistanceCertificate.oriented m.reflect (toComplex (vertices i)) := by
  rw [toComplex_eq_v2 i hi]
  cases h : m.reflect <;> simp [h,transformed2,UnitDistanceCertificate.oriented,toComplex2_conj]
theorem motionCheck2_sound (m : Motion) (hm : motionCheck2 m = true) :
    ∃ a b : ℂ,‖a‖ = 1 ∧ ∀ e ∈ m.pairs,
      a * UnitDistanceCertificate.oriented m.reflect (toComplex (vertices e.1)) + b =
        toComplex (vertices e.2) := by
  simp only [motionCheck2,Bool.and_eq_true] at hm
  obtain ⟨⟨⟨hge,hpairs⟩,hnorm⟩,hcross⟩ := hm
  obtain ⟨hs1,hs2,ht1,ht2⟩ := of_decide_eq_true hge
  obtain ⟨han1,han2⟩ := of_decide_eq_true hnorm
  let x (i : Fin 29) := toComplex2 (transformed2 m i)
  let y (i : Fin 29) := toComplex2 (v2 i)
  let c := toComplex2 (u2 m)
  let d := toComplex2 (w2 m)
  let a := d / c
  let b := y m.target.1 - a * x m.source.1
  have hcp : 0 < Complex.normSq c := by
    have hlo := (bounds2_sound (sqNorm2 (u2 m))).1
    rw [eval_sqNorm2] at hlo
    exact (Rat.cast_pos.2 han1).trans_le hlo
  have hcn : c ≠ 0 := Complex.normSq_pos.1 hcp
  have hnd : ‖d‖ = ‖c‖ := by
    have h := congrArg eval2 han2.symm
    rw [eval_sqNorm2,eval_sqNorm2,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h
  have ha : ‖a‖ = 1 := by
    dsimp [a]
    rw [norm_div,hnd,div_self (norm_ne_zero_iff.2 hcn)]
  refine ⟨a,b,ha,?_⟩
  intro e he
  obtain ⟨he1,he2⟩ := of_decide_eq_true (List.all_eq_true.1 hpairs e he)
  rw [← transformed2_eval m e.1 he1,toComplex_eq_v2 e.2 he2]
  change a * x e.1 + b = y e.2
  have hraw := List.all_eq_true.1 hcross e he
  simp only [Bool.and_eq_true] at hraw
  have heq :
      mulC2 (w2 m) (sub2 (transformed2 m e.1) (transformed2 m m.source.1)) =
      mulC2 (sub2 (v2 e.2) (v2 m.target.1)) (u2 m) :=
    Prod.ext (of_decide_eq_true hraw.1) (of_decide_eq_true hraw.2)
  have heq' := congrArg toComplex2 heq
  rw [toComplex2_mul,toComplex2_mul,toComplex2_sub,toComplex2_sub] at heq'
  change d * (x e.1 - x m.source.1) = (y e.2 - y m.target.1) * c at heq'
  have hs : a * (x e.1 - x m.source.1) = y e.2 - y m.target.1 := by
    calc
      _ = (d * (x e.1 - x m.source.1)) / c := by unfold a; ring
      _ = _ := (div_eq_iff hcn).2 heq'
  unfold b
  linear_combination hs
theorem motionCheckFast_sound (m : Motion) (hm : motionCheckFast m = true) :
    ∃ a b : ℂ,‖a‖ = 1 ∧ ∀ e ∈ m.pairs,
      a * UnitDistanceCertificate.oriented m.reflect (toComplex (vertices e.1)) + b =
        toComplex (vertices e.2) := by
  unfold motionCheckFast at hm
  split_ifs at hm
  · exact motionCheck2_sound m hm
  · exact motionCheck_sound m hm
theorem scaledMotion_sound (m : Motion) (hm : motionCheckFast m = true) :
    ∃ a b : ℂ,‖a‖ = 1 ∧ ∀ e ∈ m.pairs,
      a * UnitDistanceCertificate.oriented m.reflect (point e.1) + b = point e.2 := by
  obtain ⟨a,b,ha,hab⟩ := motionCheckFast_sound m hm
  refine ⟨a,b / 384,ha,?_⟩
  intro e he
  have h := congrArg (fun z : ℂ => z / 384) (hab e he)
  change (_ * _ + _) / (384 : ℂ) = point e.2 at h
  rwa [add_div,mul_div_assoc,scaled_orientation] at h
abbrev CertificateRow := ℤ × ℕ × ℕ
abbrev ProofRow := ℤ × Finset (Fin 29) × Finset (Fin 29)
def maskSet (mask : ℕ) : Finset (Fin 29) :=
  Finset.univ.filter fun i => mask.testBit i
theorem mem_maskSet (mask : ℕ) (i : Fin 29) :
    i ∈ maskSet mask ↔ mask.testBit i = true := by
  simp [maskSet]
theorem maskSet_or_two_pow (s : ℕ) (u : Fin 29) :
    maskSet (s ||| 2^u.val) = insert u (maskSet s) := by
  ext i
  simp only [mem_maskSet,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,
    decide_eq_true_eq,Finset.mem_insert]
  constructor
  · rintro (h | h)
    · exact Or.inr h
    · exact Or.inl (Fin.ext h.symm)
  · rintro (rfl | h)
    · exact Or.inr rfl
    · exact Or.inl h
def pairMask {α : Type} (use : α → Bool) (index : α → ℕ) : List α → ℕ
  | [] => 0
  | x :: xs => (if use x then 2^(index x) else 0) ||| pairMask use index xs
theorem testBit_pairMask {α : Type} (use : α → Bool) (index : α → ℕ)
    (xs : List α) (k : ℕ) :
    (pairMask use index xs).testBit k = true ↔ ∃ x ∈ xs,use x = true ∧ index x = k := by
  induction xs with
  | nil => simp [pairMask]
  | cons x xs ih =>
    simp only [pairMask,Nat.testBit_or,Bool.or_eq_true,ih,List.mem_cons,exists_eq_or_imp]
    cases he : use x <;> simp [Nat.testBit_two_pow]
def proofRow (r : CertificateRow) : ProofRow :=
  (r.1,maskSet r.2.1,maskSet r.2.2)
def Congruent (r : ProofRow) : Prop :=
  ∃ a b : ℂ,‖a‖ = 1 ∧
    ((r.2.1.image fun i => a * point i + b) = r.2.2.image point ∨
      (r.2.1.image fun i => a * star (point i) + b) = r.2.2.image point)
def BoundedRow (r : CertificateRow) : Prop :=
  r.2.1 < 2^29 ∧ r.2.2 < 2^29
def singletonRow (r : ℤ × Fin 29 × Fin 29) : CertificateRow :=
  (r.1,2^(r.2.1.val),2^(r.2.2.val))
theorem maskSet_singleton (i : Fin 29) : maskSet (2^i.val) = {i} := by
  ext j
  rw [mem_maskSet,Nat.testBit_two_pow,decide_eq_true_eq,Finset.mem_singleton]
  exact ⟨fun h => Fin.ext h.symm,fun h => h ▸ rfl⟩
theorem singletonRow_congr (r : ℤ × Fin 29 × Fin 29) :
    Congruent (proofRow (singletonRow r)) := by
  refine ⟨1,point r.2.2 - point r.2.1,norm_one,Or.inl ?_⟩
  change (maskSet (2^r.2.1.val)).image _ = (maskSet (2^r.2.2.val)).image _
  rw [maskSet_singleton,maskSet_singleton]
  simp [sub_eq_add_neg,add_comm]
theorem singletonRow_bounded (r : ℤ × Fin 29 × Fin 29) :
    BoundedRow (singletonRow r) :=
  ⟨Nat.pow_lt_pow_right (by decide : 1 < 2) r.2.1.isLt,
    Nat.pow_lt_pow_right (by decide : 1 < 2) r.2.2.isLt⟩
def maskOf (I : Finset (Fin 29)) : ℕ :=
  ∑ j ∈ I.image Fin.val,2^j
theorem testBit_maskOf (I : Finset (Fin 29)) (i : ℕ) :
    (maskOf I).testBit i = true ↔ ∃ j ∈ I,(j : ℕ) = i := by
  rw [← Nat.mem_bitIndices,← List.mem_toFinset,maskOf,Finset.toFinset_bitIndices_sum_two_pow]
  exact Finset.mem_image
theorem testBit_maskOf_fin (I : Finset (Fin 29)) (i : Fin 29) :
    (maskOf I).testBit i = true ↔ i ∈ I := by
  rw [testBit_maskOf]
  constructor
  · rintro ⟨j,hj,he⟩
    rwa [← Fin.ext he]
  · exact fun h => ⟨i,h,rfl⟩
theorem maskOf_lt (I : Finset (Fin 29)) : maskOf I < 2^29 := by
  apply Nat.lt_pow_two_of_testBit
  intro k hk
  cases hb : (maskOf I).testBit k
  · rfl
  · obtain ⟨j,_,hj⟩ := (testBit_maskOf I k).1 hb
    exact False.elim (by have hj' := j.isLt; omega)
theorem submask_iff_subset (I : Finset (Fin 29)) (s : ℕ) (hs : s < 2^29) :
    UDP.submask s (maskOf I) ↔ maskSet s ⊆ I := by
  rw [UDP.submask_iff]
  constructor
  · intro h i hi
    exact (testBit_maskOf_fin I i).1 (h _ ((mem_maskSet s i).1 hi))
  · intro h k hb
    have hk0 := Nat.ge_two_pow_of_testBit hb
    have hk : k < 29 := by
      by_contra hn
      have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt hn)
      omega
    exact (testBit_maskOf_fin I ⟨k,hk⟩).2 (h ((mem_maskSet s ⟨k,hk⟩).2 hb))
def rowTerms (r : CertificateRow) : UDP.Terms :=
  [(r.2.1,r.1),(r.2.2, -r.1)]
theorem score_rowTerms (I : Finset (Fin 29)) (r : CertificateRow) (h : BoundedRow r) :
    UDP.score (maskOf I) (rowTerms r) =
      r.1 * ((if (proofRow r).2.1 ⊆ I then 1 else 0) -
             (if (proofRow r).2.2 ⊆ I then 1 else 0)) := by
  unfold UDP.score rowTerms proofRow
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    submask_iff_subset I _ h.1,submask_iff_subset I _ h.2]
  split_ifs <;> ring
theorem score_rows (I : Finset (Fin 29)) (rows : List CertificateRow)
    (h : ∀ r ∈ rows,BoundedRow r) :
    UDP.score (maskOf I) (rows.flatMap rowTerms) =
      ((rows.map proofRow).map fun r => r.1 *
        ((if r.2.1 ⊆ I then 1 else 0) - (if r.2.2 ⊆ I then 1 else 0))).sum := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    have h₁ := score_rowTerms I r (h r List.mem_cons_self)
    have h₂ := ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
    simp only [List.flatMap_cons,List.map_cons,List.sum_cons]
    rw [show UDP.score (maskOf I) (rowTerms r ++ rs.flatMap rowTerms) =
      UDP.score (maskOf I) (rowTerms r) +
      UDP.score (maskOf I) (rs.flatMap rowTerms) by
        simp [UDP.score],h₁,h₂]
    rfl
def edgeMask (i : ℕ) : ℕ :=
  pairMask (fun e => decide (e.1.val = i)) (fun e => e.2.val) (edges ++ edges.map Prod.swap)
theorem edgeMask_dist {i j : ℕ} (he : (edgeMask i).testBit j = true) :
    ∃ a b : Fin 29,a.val = i ∧ b.val = j ∧ dist (point a) (point b) = 1 := by
  rw [edgeMask,testBit_pairMask] at he
  obtain ⟨e,he,hai,hbj⟩ := he
  refine ⟨e.1,e.2,of_decide_eq_true hai,hbj,?_⟩
  rcases List.mem_append.1 he with h | h
  · exact edge_dist h
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.1 h
    rw [dist_comm]
    exact edge_dist hr
theorem maskOf_independent (I : Finset (Fin 29))
    (hI : ∀ i ∈ I,∀ j ∈ I,dist (point i) (point j) ≠ 1) :
    UDP.Independent edgeMask (maskOf I) := by
  intro i j he hi
  obtain ⟨a,b,rfl,rfl,hab⟩ := edgeMask_dist he
  cases hj : (maskOf I).testBit b
  · rfl
  · exact False.elim
      (hI a ((testBit_maskOf_fin I a).1 hi) b ((testBit_maskOf_fin I b).1 hj) hab)
def proofRows (rows : List CertificateRow) : List ProofRow :=
  rows.map proofRow
def completeTerms (d n : ℤ) (rows : List CertificateRow) : UDP.Terms :=
  (0,d) :: (1, -n) :: rows.flatMap rowTerms
theorem score_completeTerms (I : Finset (Fin 29)) (d n : ℤ)
    (rows : List CertificateRow) (hb : ∀ r ∈ rows,BoundedRow r) :
    UDP.score (maskOf I) (completeTerms d n rows) =
      d - n * (if (0 : Fin 29) ∈ I then 1 else 0) +
        ((proofRows rows).map fun r => r.1 *
          ((if r.2.1 ⊆ I then 1 else 0) - (if r.2.2 ⊆ I then 1 else 0))).sum := by
  have h₀ : UDP.submask 0 (maskOf I) := by
    exact Nat.zero_and _
  have h₁ : UDP.submask 1 (maskOf I) ↔ (0 : Fin 29) ∈ I := by
    have hs := submask_iff_subset I 1 (by decide)
    have ht : maskSet 1 = {(0 : Fin 29)} := by
      simpa using maskSet_singleton (0 : Fin 29)
    rwa [ht,Finset.singleton_subset_iff] at hs
  unfold completeTerms
  change (if UDP.submask 0 (maskOf I) then d else 0) +
      ((if UDP.submask 1 (maskOf I) then -n else 0) +
      UDP.score (maskOf I) (rows.flatMap rowTerms)) = _
  rw [if_pos h₀,score_rows I rows hb]
  by_cases hi : (0 : Fin 29) ∈ I
  · simp [hi,h₁,proofRows]
    ring
  · simp [hi,h₁,proofRows]
theorem certificate_sound (d n : ℤ) (rows : List CertificateRow)
    (hb : ∀ r ∈ rows,BoundedRow r)
    (hc : ∀ r ∈ rows,Congruent (proofRow r))
    (hscore : ∀ I < 2^29,UDP.Independent edgeMask I →
      0 ≤ UDP.score I (completeTerms d n rows))
    (hd : 0 < d) (hn : 4*d < n) :
    ∃ p : Fin 29 → ℂ,∃ C : List ProofRow,
      (∀ r ∈ C,∃ a b : ℂ,‖a‖ = 1 ∧
        (r.2.1.image (fun i ↦ a * p i + b) = r.2.2.image p ∨
          r.2.1.image (fun i ↦ a * star (p i) + b) = r.2.2.image p)) ∧
      ∃ D N : ℤ,0 < D ∧ 4 * D < N ∧
        ∀ I : Finset (Fin 29),(∀ i ∈ I,∀ j ∈ I,dist (p i) (p j) ≠ 1) →
          N * (if 0 ∈ I then 1 else 0) ≤ D +
            (C.map fun r ↦ r.1 * ((if r.2.1 ⊆ I then 1 else 0) -
                                          (if r.2.2 ⊆ I then 1 else 0))).sum := by
  classical
  refine ⟨point,proofRows rows,?_,d,n,hd,hn,?_⟩
  · intro r hr
    obtain ⟨s,hs,rfl⟩ := List.mem_map.1 hr
    exact hc s hs
  · intro I hI
    have h := hscore (maskOf I) (maskOf_lt I) (maskOf_independent I hI)
    rw [score_completeTerms I d n rows hb] at h
    omega
def edgeMasks : Array ℕ :=
  #[16,16,256,2080,35,32920,4605312,8421728,528580,1024,34744896,67142664,
    256,33588224,163904,335571104,134348800,83008,5767232,262400,33817600,
    12582912,44302400,274727040,100663296,223355904,453019648,100728832,75530240]
def adj (v : ℕ) : ℕ := edgeMasks[v]?.getD 0
theorem adj_fin_check :
    (List.range 29).all (fun i => adj i == edgeMask i) = true := by decide +kernel
theorem adj_eq : adj = edgeMask := by
  funext i
  by_cases hi : i < 29
  · exact beq_iff_eq.1 (List.all_eq_true.1 adj_fin_check i (List.mem_range.2 hi))
  · have hlen : edgeMasks.size ≤ i := Nat.le_of_not_gt hi
    have hz : adj i = 0 := by simp [adj,Array.getElem?_eq_none hlen]
    rw [hz]
    apply Nat.eq_of_testBit_eq
    intro j
    cases e : (edgeMask i).testBit j
    · simp
    · obtain ⟨a,_,hai,_,_⟩ := edgeMask_dist e
      exact False.elim (hi (hai ▸ a.isLt))
def scatter : List (Fin 29) → ℕ → ℕ
  | [],_ => 0
  | v :: vs,sub => (if sub % 2 = 1 then 2^v.val else 0) ||| scatter vs (sub >>> 1)
theorem scatter_lt (vs : List (Fin 29)) (sub : ℕ) : scatter vs sub < 2^29 := by
  induction vs generalizing sub with
  | nil => simp [scatter]
  | cons v vs ih =>
    apply Nat.or_lt_two_pow _ (ih _)
    split_ifs
    · exact Nat.pow_lt_pow_right (by decide : 1 < 2) v.isLt
    · decide
theorem maskSet_scatter_congr (f : Fin 29 → ℂ) (ps : List (Fin 29 × Fin 29))
    (hps : ∀ e ∈ ps,f e.1 = point e.2) (sub : ℕ) :
    (maskSet (scatter (ps.map Prod.fst) sub)).image f =
      (maskSet (scatter (ps.map Prod.snd) sub)).image point := by
  induction ps generalizing sub with
  | nil =>
    have hz : maskSet 0 = ∅ := by ext i; simp [mem_maskSet]
    simp [scatter,hz]
  | cons e rest ih =>
    rcases e with ⟨u,v⟩
    have hrest : ∀ x ∈ rest,f x.1 = point x.2 := fun x hx => hps x (List.mem_cons_of_mem _ hx)
    simp only [List.map_cons,scatter]
    split_ifs
    · rw [Nat.or_comm,maskSet_or_two_pow,Nat.or_comm,maskSet_or_two_pow,
        Finset.image_insert,Finset.image_insert,hps (u,v) List.mem_cons_self,ih hrest]
    · simpa [Nat.zero_or] using ih hrest (sub >>> 1)
theorem restrictMask_zero (free : List ℕ) : UDP.restrictMask free 0 = 0 := by
  induction free with
  | nil => rfl
  | cons _ _ ih => simp [UDP.restrictMask,ih]
theorem restrictMask_or (free : List ℕ) (a b : ℕ) :
    UDP.restrictMask free (a ||| b) = UDP.restrictMask free a ||| UDP.restrictMask free b := by
  induction free with
  | nil => simp [UDP.restrictMask]
  | cons v vs ih =>
    apply Nat.eq_of_testBit_eq
    intro k
    cases k with
    | zero => simp [UDP.restrictMask,Nat.testBit_or]
    | succ k => simp [UDP.restrictMask,Nat.testBit_bit_succ,Nat.testBit_or,ih]
theorem submask_or_iff (a b m : ℕ) :
    UDP.submask (a ||| b) m ↔ UDP.submask a m ∧ UDP.submask b m := by
  simp only [UDP.submask_iff,Nat.testBit_or,Bool.or_eq_true]
  exact ⟨fun h => ⟨fun k hk => h k (Or.inl hk),fun k hk => h k (Or.inr hk)⟩,
    fun h k hk => hk.elim (h.1 k) (h.2 k)⟩
theorem submask_two_pow_iff (i m : ℕ) :
    UDP.submask (2^i) m ↔ m.testBit i = true := by
  simp only [UDP.submask_iff,Nat.testBit_two_pow,decide_eq_true_eq]
  exact ⟨fun h => h i rfl,fun h k hk => hk ▸ h⟩
def projMask (allowed : ℕ) : List (Fin 29) → ℕ
  | [] => 0
  | v :: vs => (if allowed.testBit v.val then 1 else 0) ||| (projMask allowed vs <<< 1)
theorem submask_scatter_iff (allowed : ℕ) (vs : List (Fin 29)) (sub : ℕ)
    (hsub : sub < 2^vs.length) :
    UDP.submask (scatter vs sub) allowed ↔ UDP.submask sub (projMask allowed vs) := by
  induction vs generalizing sub with
  | nil =>
    have h0 : sub = 0 := by simp at hsub; omega
    subst h0
    simp [scatter,projMask,UDP.submask]
  | cons v vs ih =>
    have hsub' : sub >>> 1 < 2^vs.length := by
      rw [Nat.shiftRight_eq_div_pow,pow_one]
      simp only [List.length_cons,pow_succ] at hsub
      omega
    have hbit0 : sub.testBit 0 = decide (sub % 2 = 1) := by
      rw [Nat.testBit_zero]
    have hshift (k : ℕ) :
        ((if allowed.testBit v.val then 1 else 0) ||| (projMask allowed vs <<< 1)).testBit (k + 1) =
          (projMask allowed vs).testBit k := by
      rw [Nat.testBit_or,Nat.testBit_shiftLeft]
      have hz : (if allowed.testBit v.val then (1 : ℕ) else 0).testBit (k + 1) = false := by
        split_ifs <;> simp [Nat.testBit_lt_two_pow]
      simp [hz]
    have h0' :
        ((if allowed.testBit v.val then 1 else 0) ||| (projMask allowed vs <<< 1)).testBit 0 =
          allowed.testBit v.val := by
      rw [Nat.testBit_or,Nat.testBit_shiftLeft]
      cases allowed.testBit v.val <;> simp
    simp only [scatter,projMask,submask_or_iff,ih (sub >>> 1) hsub']
    constructor
    · rintro ⟨hv,hvs⟩
      rw [UDP.submask_iff] at hvs ⊢
      intro k hk
      cases k with
      | zero =>
        rw [h0']
        have hm1 : sub % 2 = 1 := of_decide_eq_true (hbit0 ▸ hk)
        rw [if_pos hm1,submask_two_pow_iff] at hv
        exact hv
      | succ k =>
        rw [hshift]
        exact hvs k (by simpa [Nat.testBit_shiftRight,Nat.add_comm] using hk)
    · intro h
      rw [UDP.submask_iff] at h
      refine ⟨?_,(UDP.submask_iff _ _).2 fun k hk => ?_⟩
      · split_ifs with hm1
        · rw [submask_two_pow_iff,← h0']
          exact h 0 (hbit0.symm ▸ decide_eq_true hm1)
        · exact Nat.zero_and _
      · have h1 := h (k + 1) (by simpa [Nat.testBit_shiftRight,Nat.add_comm] using hk)
        rwa [hshift] at h1
theorem projMask_lt (allowed : ℕ) (vs : List (Fin 29)) :
    projMask allowed vs < 2^vs.length := by
  induction vs with
  | nil => simp [projMask]
  | cons v vs ih =>
    simp only [projMask,List.length_cons]
    apply Nat.or_lt_two_pow
    · split_ifs <;> exact Nat.lt_of_lt_of_le (by decide : _ < 2) (by
        have := Nat.one_le_two_pow (n := vs.length); rw [pow_succ]; omega)
    · rw [Nat.shiftLeft_eq,pow_one,pow_succ]; omega
theorem and_xor_allOnes_eq_zero (k sub m : ℕ) (hsub : sub < 2^k) :
    Nat.land sub ((2^k - 1) ^^^ m) = 0 ↔ UDP.submask sub m := by
  rw [UDP.submask_iff]
  change (sub &&& ((2^k - 1) ^^^ m) = 0) ↔ _
  constructor
  · intro h i hi
    have hik : i < k := by
      by_contra hge
      have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt hge)
      simp [Nat.testBit_lt_two_pow (hsub.trans_le hp)] at hi
    have h0 := congrArg (fun x => x.testBit i) h
    simp only [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.zero_testBit,
      hi,Bool.true_and,decide_eq_true hik,Bool.true_xor] at h0
    cases hmi : m.testBit i
    · simp [hmi] at h0
    · rfl
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.zero_testBit]
    cases hs : sub.testBit i
    · simp
    · have hik : i < k := by
        by_contra hge
        have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt hge)
        simp [Nat.testBit_lt_two_pow (hsub.trans_le hp)] at hs
      simp [decide_eq_true hik,h i hs]
theorem and_and_ne_zero (sub b1 b2 : ℕ) (h : Nat.land sub (Nat.land b1 b2) ≠ 0) :
    Nat.land sub b1 ≠ 0 ∧ Nat.land sub b2 ≠ 0 := by
  change (sub &&& b1 ≠ 0) ∧ (sub &&& b2 ≠ 0)
  change (sub &&& (b1 &&& b2) ≠ 0) at h
  constructor <;> intro h0 <;> apply h
  · rw [← Nat.and_assoc,h0,Nat.zero_and]
  · rw [Nat.and_comm b1 b2,← Nat.and_assoc,h0,Nat.zero_and]
theorem testBit_scatter_eq_false (vs : List (Fin 29)) (v : Fin 29) (hv : v ∉ vs) (sub : ℕ) :
    (scatter vs sub).testBit v.val = false := by
  induction vs generalizing sub with
  | nil => simp [scatter]
  | cons u us ih =>
    have hne : u.val ≠ v.val := fun h => hv (Fin.ext h ▸ List.mem_cons_self)
    simp only [scatter,Nat.testBit_or,ih (fun h => hv (List.mem_cons_of_mem _ h)),Bool.or_false]
    split_ifs <;> simp [Nat.testBit_two_pow_of_ne hne]
theorem restrictMask_and_zero (free : List ℕ) {a b : ℕ} (h : a &&& b = 0) :
    UDP.restrictMask free a &&& UDP.restrictMask free b = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and,Nat.zero_testBit]
  by_cases hi : i < free.length
  · rw [UDP.testBit_restrictMask free a i hi,UDP.testBit_restrictMask free b i hi]
    have h0 := congrArg (fun x => x.testBit (free[i]'hi)) h
    simpa [Nat.testBit_and] using h0
  · have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt hi)
    simp [Nat.testBit_lt_two_pow ((UDP.restrictMask_lt free a).trans_le hp)]
theorem nat_or_eq_add_of_and_zero {a b : ℕ} (h : a &&& b = 0) : a ||| b = a + b := by
  induction a using Nat.strong_induction_on generalizing b with
  | h a ih =>
    by_cases ha : a = 0
    · subst ha; simp
    · have hdiv_and : (a / 2) &&& (b / 2) = 0 := by
        apply Nat.eq_of_testBit_eq
        intro i
        have h0 := congrArg (fun x => x.testBit (i + 1)) h
        simpa [Nat.testBit_and,Nat.testBit_div_two] using h0
      have hih := ih (a / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero ha) (by decide)) hdiv_and
      have hdiv_or : (a ||| b) / 2 = (a / 2) ||| (b / 2) := by
        apply Nat.eq_of_testBit_eq
        intro i
        simp [Nat.testBit_div_two,Nat.testBit_or]
      have hbit0 : (a.testBit 0 && b.testBit 0) = false := by
        rw [← Nat.testBit_and,h]; rfl
      have hmod_or : (a ||| b) % 2 = a % 2 + b % 2 := by
        have hor0 : (a ||| b).testBit 0 = (a.testBit 0 || b.testBit 0) := Nat.testBit_or a b 0
        simp only [Nat.testBit_zero] at hbit0 hor0
        rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha1 <;>
        rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb1 <;>
        rcases Nat.mod_two_eq_zero_or_one (a ||| b) with hab0 | hab1 <;>
        simp_all
      omega
def rmsOf (width : ℕ) (free : List ℕ) (allowed : ℕ) (vs : List (Fin 29)) : List ℕ :=
  vs.map fun v => if allowed.testBit v.val then width * UDP.restrictMask free (2^v.val) else 0
def tabSum : List ℕ → ℕ → ℕ
  | [],_ => 0
  | r :: rs,sub => (if sub % 2 = 1 then r else 0) + tabSum rs (sub >>> 1)
theorem tabSum_rmsOf (width : ℕ) (free : List ℕ) (allowed : ℕ) (vs : List (Fin 29))
    (hnd : vs.Nodup) (sub : ℕ) (hok : UDP.submask (scatter vs sub) allowed) :
    tabSum (rmsOf width free allowed vs) sub = width * UDP.restrictMask free (scatter vs sub) := by
  induction vs generalizing sub with
  | nil => simp [rmsOf,tabSum,scatter,restrictMask_zero]
  | cons v vs ih =>
    obtain ⟨hv,hnd'⟩ := List.nodup_cons.1 hnd
    simp only [scatter,submask_or_iff] at hok
    have hih := ih hnd' (sub >>> 1) hok.2
    have hcons : rmsOf width free allowed (v :: vs) =
        (if allowed.testBit v.val then width * UDP.restrictMask free (2^v.val) else 0) ::
          rmsOf width free allowed vs := rfl
    rw [hcons,tabSum,scatter,restrictMask_or]
    by_cases hm1 : sub % 2 = 1
    · have hall : allowed.testBit v.val = true := by
        simpa [if_pos hm1,submask_two_pow_iff] using hok.1
      have hdisj : (2^v.val) &&& scatter vs (sub >>> 1) = 0 := by
        apply Nat.eq_of_testBit_eq
        intro k
        simp only [Nat.testBit_and,Nat.zero_testBit]
        by_cases hk : v.val = k
        · subst hk; simp [testBit_scatter_eq_false vs v hv]
        · simp [Nat.testBit_two_pow_of_ne hk]
      have hrm := nat_or_eq_add_of_and_zero (restrictMask_and_zero free hdisj)
      rw [if_pos hm1,if_pos hm1,if_pos hall,hih,hrm,Nat.mul_add]
    · rw [if_neg hm1,if_neg hm1,restrictMask_zero,Nat.zero_or,Nat.zero_add,hih]
theorem tabSum_le_sum (rs : List ℕ) (sub : ℕ) : tabSum rs sub ≤ rs.sum := by
  induction rs generalizing sub with
  | nil => simp [tabSum]
  | cons r rs ih =>
    simp only [tabSum,List.sum_cons]
    have h := ih (sub >>> 1)
    split_ifs <;> omega
theorem tabSum_split (rs : List ℕ) (m sub : ℕ) :
    tabSum rs sub = tabSum (rs.take m) (sub % 2^m) + tabSum (rs.drop m) (sub / 2^m) := by
  induction m generalizing rs sub with
  | zero => simp [tabSum]
  | succ m ih =>
    cases rs with
    | nil => simp [tabSum]
    | cons r rs =>
      simp only [List.take_succ_cons,List.drop_succ_cons,tabSum]
      have hmod : (sub % 2^(m+1)) % 2 = sub % 2 := by
        rw [pow_succ,Nat.mul_comm,Nat.mod_mul_right_mod]
      have hsh : (sub % 2^(m+1)) >>> 1 = (sub >>> 1) % 2^m := by
        rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,pow_one,pow_succ,
          Nat.mul_comm (2^m) 2,Nat.mod_mul_right_div_self]
      have hdiv : sub / 2^(m+1) = (sub >>> 1) / 2^m := by
        rw [Nat.shiftRight_eq_div_pow,pow_one,pow_succ,Nat.mul_comm (2^m) 2,Nat.div_div_eq_div_mul]
      rw [hmod,hsh,hdiv,ih rs (sub >>> 1)]
      omega
theorem rmsOf_sum_lt (free : List ℕ) (allowed : ℕ) (vs : List (Fin 29))
    (hfl : free.length ≤ 15) (hnd : vs.Nodup) :
    (rmsOf 45 free allowed vs).sum < 2^32 := by
  have hlen : vs.length ≤ 29 := by
    simpa using hnd.length_le_card
  have hbound (l : List (Fin 29)) : (rmsOf 45 free allowed l).sum ≤ l.length * 1474560 := by
    induction l with
    | nil => simp [rmsOf]
    | cons v l ih =>
      have hcons : rmsOf 45 free allowed (v :: l) =
          (if allowed.testBit v.val then 45 * UDP.restrictMask free (2^v.val) else 0) ::
            rmsOf 45 free allowed l := rfl
      rw [hcons,List.sum_cons,List.length_cons,Nat.succ_mul]
      have hlt : UDP.restrictMask free (2^v.val) < 32768 :=
        (UDP.restrictMask_lt free _).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hfl)
      split_ifs <;> omega
  have h := hbound vs
  omega
theorem encodeVector_append (base : ℕ) (xs ys : List ℕ) :
    UDP.encodeVector base (xs ++ ys) =
      UDP.encodeVector base xs + UDP.encodeVector base ys * base^xs.length := by
  induction xs with
  | nil => simp [UDP.encodeVector]
  | cons x xs ih =>
    simp only [List.cons_append,UDP.encodeVector,List.length_cons,pow_succ,ih]
    ring
theorem encodeVector_mul (base r : ℕ) (xs : List ℕ) :
    r * UDP.encodeVector base xs = UDP.encodeVector base (xs.map (r * ·)) := by
  induction xs with
  | nil => simp [UDP.encodeVector]
  | cons x xs ih =>
    simp only [UDP.encodeVector,List.map_cons,Nat.mul_add,Nat.mul_left_comm r base,ih]
def buildTabGo (ones sh : ℕ) : List ℕ → ℕ → ℕ
  | [],t => t
  | r :: rs,t =>
    buildTabGo (ones + (ones <<< sh)) (sh * 2) rs (t + ((t + r * ones) <<< sh))
def buildTab (rs : List ℕ) : ℕ := buildTabGo 1 32 rs 0
theorem buildTabGo_eq (rs : List ℕ) (k : ℕ) (f : ℕ → ℕ)
    (hf : ∀ i < 2^k,f i + rs.sum < 2^32) :
    buildTabGo (UDP.encodeVector (2^32) ((List.range (2^k)).map fun _ => 1))
      (32 * 2^k) rs (UDP.encodeVector (2^32) ((List.range (2^k)).map f)) =
    UDP.encodeVector (2^32)
      ((List.range (2^(k + rs.length))).map fun c => f (c % 2^k) + tabSum rs (c / 2^k)) := by
  induction rs generalizing k f with
  | nil =>
    simp only [buildTabGo,List.length_nil,Nat.add_zero]
    congr 1
    apply List.map_congr_left
    intro c hc
    have hlt : c < 2^k := List.mem_range.1 hc
    simp [tabSum,Nat.mod_eq_of_lt hlt]
  | cons r rs ih =>
    simp only [buildTabGo,List.length_cons]
    have hsh : 2^(32 * 2^k) = (2^32)^(2^k) := by rw [← Nat.pow_mul]
    have hones :
        UDP.encodeVector (2^32) ((List.range (2^k)).map fun _ => 1) +
        (UDP.encodeVector (2^32) ((List.range (2^k)).map fun _ => 1) <<< (32 * 2^k)) =
        UDP.encodeVector (2^32) ((List.range (2^(k+1))).map fun _ => 1) := by
      rw [Nat.shiftLeft_eq,hsh]
      have happ := encodeVector_append (2^32)
        ((List.range (2^k)).map fun _ => (1 : ℕ)) ((List.range (2^k)).map fun _ => (1 : ℕ))
      simp only [List.length_map,List.length_range] at happ
      rw [← happ]
      congr 1
      have hsp : List.range (2^(k+1)) = List.range (2^k) ++ (List.range (2^k)).map (2^k + ·) := by
        rw [pow_succ,Nat.mul_two,List.range_add]
      rw [hsp,List.map_append,List.map_map]; rfl
    have ht_add :
        UDP.encodeVector (2^32) ((List.range (2^k)).map f) +
        r * UDP.encodeVector (2^32) ((List.range (2^k)).map fun _ => 1) =
        UDP.encodeVector (2^32) ((List.range (2^k)).map fun i => f i + r) := by
      rw [encodeVector_mul,List.map_map]
      have hbal := UDP.encodeVector_balance (2^32) f (fun _ => r * 1) (fun i => f i + r)
        (fun _ => 0) (2^k) (fun i _ => by omega)
      have hz : UDP.encodeVector (2^32) ((List.range (2^k)).map fun _ => 0) = 0 := by
        clear hbal
        induction (2^k) with
        | zero => rfl
        | succ m ihz =>
          rw [List.range_succ,List.map_append,encodeVector_append,ihz]
          simp [UDP.encodeVector]
      rw [hz,Nat.zero_add] at hbal
      exact hbal.symm
    let f' : ℕ → ℕ := fun i => f (i % 2^k) + if i < 2^k then 0 else r
    have ht_new :
        UDP.encodeVector (2^32) ((List.range (2^k)).map f) +
        ((UDP.encodeVector (2^32) ((List.range (2^k)).map f) +
          r * UDP.encodeVector (2^32) ((List.range (2^k)).map fun _ => 1)) <<< (32 * 2^k)) =
        UDP.encodeVector (2^32) ((List.range (2^(k+1))).map f') := by
      rw [ht_add,Nat.shiftLeft_eq,hsh]
      have happ := encodeVector_append (2^32)
        ((List.range (2^k)).map f) ((List.range (2^k)).map fun i => f i + r)
      simp only [List.length_map,List.length_range] at happ
      rw [← happ]
      congr 1
      have hsp : List.range (2^(k+1)) = List.range (2^k) ++ (List.range (2^k)).map (2^k + ·) := by
        rw [pow_succ,Nat.mul_two,List.range_add]
      rw [hsp,List.map_append,List.map_map]
      congr 1
      · apply List.map_congr_left
        intro i hi
        have hlt : i < 2^k := List.mem_range.1 hi
        simp [f',Nat.mod_eq_of_lt hlt,hlt]
      · apply List.map_congr_left
        intro i hi
        have hlt : i < 2^k := List.mem_range.1 hi
        have hge : ¬(2^k + i < 2^k) := by omega
        simp [f',Nat.add_mod_left,Nat.mod_eq_of_lt hlt,hge]
    have hmul2 : 32 * 2^k * 2 = 32 * 2^(k+1) := by rw [pow_succ]; ring
    rw [hones,hmul2,ht_new]
    have hf' : ∀ i < 2^(k+1),f' i + rs.sum < 2^32 := by
      intro i _
      have hmod := Nat.mod_lt i (Nat.two_pow_pos k)
      have hfi := hf (i % 2^k) hmod
      simp only [List.sum_cons] at hfi
      dsimp only [f']
      split_ifs <;> omega
    rw [ih (k + 1) f' hf']
    have hpow : k + 1 + rs.length = k + (rs.length + 1) := by omega
    rw [hpow]
    congr 1
    apply List.map_congr_left
    intro c _
    have hmod_mod : (c % 2^(k+1)) % 2^k = c % 2^k := by
      rw [pow_succ,Nat.mod_mul_right_mod]
    have hdiv_mod : (c / 2^k) % 2 = if c % 2^(k+1) < 2^k then 0 else 1 := by
      have h1 : c % 2^(k+1) = c % 2^k + 2^k * ((c / 2^k) % 2) := by
        rw [pow_succ,Nat.mod_mul]
      have h2 := Nat.mod_lt c (Nat.two_pow_pos k)
      rcases Nat.mod_two_eq_zero_or_one (c / 2^k) with h0 | h0
      · rw [h0,Nat.mul_zero,Nat.add_zero] at h1
        rw [h0,if_pos (h1 ▸ h2)]
      · rw [h0,Nat.mul_one] at h1
        have hge : ¬(c % 2^(k+1) < 2^k) := by omega
        rw [h0,if_neg hge]
    have hdiv_sh : (c / 2^k) >>> 1 = c / 2^(k+1) := by
      rw [Nat.shiftRight_eq_div_pow,pow_one,pow_succ,Nat.div_div_eq_div_mul]
    dsimp only [f']
    simp only [tabSum,hmod_mod,hdiv_mod,hdiv_sh]
    by_cases hlt : c % 2^(k+1) < 2^k
    · simp [hlt]
    · simp [hlt]; omega
theorem lane_buildTab (rs : List ℕ) (hsum : rs.sum < 2^32) (c : ℕ) (hc : c < 2^rs.length) :
    UDP.lane (2^32) (buildTab rs) c = tabSum rs c := by
  change UDP.lane (2^32)
    (buildTabGo (UDP.encodeVector (2^32) ((List.range (2^0)).map fun _ => 1))
      (32 * 2^0) rs (UDP.encodeVector (2^32) ((List.range (2^0)).map fun _ => 0))) c = _
  rw [buildTabGo_eq rs 0 (fun _ => 0) (fun _ _ => by omega)]
  rw [UDP.lane_vector (Nat.two_pow_pos 32)]
  · simp only [Nat.zero_add,List.getElem?_map,List.getElem?_range hc,Option.map_some,
      Option.getD_some,pow_zero,Nat.div_one]
  · intro d hd
    obtain ⟨i,_,rfl⟩ := List.mem_map.1 hd
    simpa [pow_zero,Nat.div_one] using (tabSum_le_sum rs i).trans_lt hsum
def lookup9 (t0 t1 sub : ℕ) : ℕ :=
  Nat.add
    (Nat.mod (Nat.shiftRight t0 (Nat.mul (Nat.mod sub 512) 32)) 4294967296)
    (Nat.mod (Nat.shiftRight t1 (Nat.mul (Nat.div sub 512) 32)) 4294967296)
theorem lookup9_eq (rs : List ℕ) (hsum : rs.sum < 2^32) (sub : ℕ) (hsub : sub < 2^rs.length) :
    lookup9 (buildTab (rs.take 9)) (buildTab (rs.drop 9)) sub = tabSum rs sub := by
  have h429 : (4294967296 : ℕ) = 2^32 := by decide
  have h512 : (512 : ℕ) = 2^9 := by decide
  have hlane (t c : ℕ) :
      Nat.mod (Nat.shiftRight t (Nat.mul c 32)) 4294967296 = UDP.lane (2^32) t c := by
    change (t >>> (c * 32)) % 4294967296 = (t / (2^32)^c) % 2^32
    rw [Nat.shiftRight_eq_div_pow,Nat.mul_comm c 32,Nat.pow_mul,h429]
  unfold lookup9
  change Nat.mod (Nat.shiftRight _ (Nat.mul (sub % 512) 32)) 4294967296 +
         Nat.mod (Nat.shiftRight _ (Nat.mul (sub / 512) 32)) 4294967296 = _
  rw [hlane,hlane,tabSum_split rs 9 sub,← h512]
  have hsp := List.take_append_drop 9 rs
  have hsums : (rs.take 9).sum + (rs.drop 9).sum = rs.sum := by
    rw [← List.sum_append,hsp]
  have hc0 : sub % 512 < 2^(rs.take 9).length := by
    rw [List.length_take]
    by_cases h9 : 9 ≤ rs.length
    · rw [Nat.min_eq_left h9]; exact Nat.mod_lt sub (by decide)
    · rw [Nat.min_eq_right (Nat.le_of_not_ge h9)]
      have hpow : 2^rs.length ≤ 2^9 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      have hlt512 : sub < 512 := by omega
      rwa [Nat.mod_eq_of_lt hlt512]
  rw [lane_buildTab (rs.take 9) (by omega) (sub % 512) hc0]
  congr 1
  by_cases h9 : 9 ≤ rs.length
  · have hc1 : sub / 512 < 2^(rs.drop 9).length := by
      rw [List.length_drop,h512]
      have hmul : 2^rs.length = 2^9 * 2^(rs.length - 9) := by
        rw [← Nat.pow_add,Nat.add_sub_of_le h9]
      rw [hmul] at hsub
      exact Nat.div_lt_of_lt_mul hsub
    exact lane_buildTab (rs.drop 9) (by omega) (sub / 512) hc1
  · have hd : rs.drop 9 = [] := List.drop_eq_nil_of_le (by omega)
    rw [hd]; simp [buildTab,buildTabGo,UDP.lane,tabSum]
def decodeCoefficient (u : ℕ) : ℤ :=
  if u % 2 = 0 then Int.ofNat (u / 2) else -Int.ofNat (u / 2 + 1)
def unpackBlockGo (ps : List (Fin 29 × Fin 29)) (modCw modK : ℕ) :
    ℕ → ℕ → List CertificateRow
  | 0,_ => []
  | n + 1,cur =>
    let sub := cur % modK
    let w := decodeCoefficient ((cur % modCw) / modK)
    (w,scatter (ps.map Prod.fst) sub,scatter (ps.map Prod.snd) sub) ::
      unpackBlockGo ps modCw modK n (cur / modCw)
def unpackBlock (ps : List (Fin 29 × Fin 29)) (b : ℕ × ℕ × ℕ) : List CertificateRow :=
  unpackBlockGo ps (2^b.2.1) (2^ps.length) b.1 b.2.2
theorem unpackBlockGo_valid (m : Motion) (hm : motionCheckFast m = true)
    (modCw modK n cur : ℕ) (r : CertificateRow)
    (hr : r ∈ unpackBlockGo m.pairs modCw modK n cur) :
    BoundedRow r ∧ Congruent (proofRow r) := by
  obtain ⟨a,b,ha,hab⟩ := scaledMotion_sound m hm
  let f := fun i : Fin 29 => a * UnitDistanceCertificate.oriented m.reflect (point i) + b
  induction n generalizing cur with
  | zero => cases hr
  | succ n ih =>
    rcases List.mem_cons.1 hr with rfl | hr
    · refine ⟨⟨scatter_lt _ _,scatter_lt _ _⟩,a,b,ha,?_⟩
      have himg := maskSet_scatter_congr f m.pairs hab (cur % modK)
      cases hrf : m.reflect
      · exact Or.inl (by simpa [proofRow,f,hrf,UnitDistanceCertificate.oriented] using himg)
      · exact Or.inr (by simpa [proofRow,f,hrf,UnitDistanceCertificate.oriented] using himg)
    · exact ih (cur / modCw) hr
def blockMassGo (modCw modK : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,_,acc => acc
  | n + 1,cur,acc =>
    let u := Nat.div (Nat.mod cur modCw) modK
    let aw := if Nat.beq (Nat.mod u 2) 0 then Nat.div u 2 else Nat.add (Nat.div u 2) 1
    blockMassGo modCw modK n (Nat.div cur modCw) (Nat.add acc (Nat.mul 2 aw))
def blockMass (k : ℕ) (b : ℕ × ℕ × ℕ) : ℕ :=
  blockMassGo (2^b.2.1) (2^k) b.1 b.2.2 0
theorem decodeCoeff_natAbs (u : ℕ) :
    (decodeCoefficient u).natAbs = if u % 2 = 0 then u / 2 else u / 2 + 1 := by
  unfold decodeCoefficient
  split_ifs
  · rfl
  · rw [Int.natAbs_neg]; rfl
theorem blockMassGo_eq (ps : List (Fin 29 × Fin 29)) (modCw modK n cur acc : ℕ) :
    blockMassGo modCw modK n cur acc =
      acc + UDP.totalMass ((unpackBlockGo ps modCw modK n cur).flatMap rowTerms) := by
  induction n generalizing cur acc with
  | zero => simp [blockMassGo,unpackBlockGo,UDP.totalMass]
  | succ n ih =>
    have htm (r : CertificateRow) (rs : List CertificateRow) :
        UDP.totalMass ((r :: rs).flatMap rowTerms) =
          2 * r.1.natAbs + UDP.totalMass (rs.flatMap rowTerms) := by
      simp only [List.flatMap_cons,rowTerms,UDP.totalMass,List.map_append,List.sum_append,
        List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.natAbs_neg,add_zero]
      omega
    rw [unpackBlockGo,htm,decodeCoeff_natAbs]
    change blockMassGo modCw modK n (cur / modCw)
      (acc + 2 * if Nat.beq (((cur % modCw) / modK) % 2) 0 then ((cur % modCw) / modK) / 2
                 else ((cur % modCw) / modK) / 2 + 1) = _
    rw [ih (cur / modCw)]
    simp only [Nat.beq_eq]
    split_ifs <;> omega
def packBlockGo (modCw modK badBoth badS badT s0 s1 t0 t1 : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0,_,p,q => (p,q)
  | n + 1,cur,p,q =>
    let sub := Nat.mod cur modK
    match Nat.beq (Nat.land sub badBoth) 0 with
    | false => packBlockGo modCw modK badBoth badS badT s0 s1 t0 t1 n (Nat.div cur modCw) p q
    | true =>
      match Nat.beq (Nat.land sub badS) 0 with
      | true =>
        let u := Nat.div (Nat.mod cur modCw) modK
        let shS := lookup9 s0 s1 sub
        match Nat.beq (Nat.land sub badT) 0 with
        | true =>
          let shT := lookup9 t0 t1 sub
          match Nat.beq (Nat.mod u 2) 0 with
          | true =>
            let mag := Nat.div u 2
            packBlockGo modCw modK badBoth badS badT s0 s1 t0 t1 n (Nat.div cur modCw)
              (Nat.add p (Nat.shiftLeft mag shS)) (Nat.add q (Nat.shiftLeft mag shT))
          | false =>
            let mag := Nat.add (Nat.div u 2) 1
            packBlockGo modCw modK badBoth badS badT s0 s1 t0 t1 n (Nat.div cur modCw)
              (Nat.add p (Nat.shiftLeft mag shT)) (Nat.add q (Nat.shiftLeft mag shS))
        | false =>
          match Nat.beq (Nat.mod u 2) 0 with
          | true =>
            packBlockGo modCw modK badBoth badS badT s0 s1 t0 t1 n (Nat.div cur modCw)
              (Nat.add p (Nat.shiftLeft (Nat.div u 2) shS)) q
          | false =>
            packBlockGo modCw modK badBoth badS badT s0 s1 t0 t1 n (Nat.div cur modCw)
              p (Nat.add q (Nat.shiftLeft (Nat.add (Nat.div u 2) 1) shS))
      | false =>
        match Nat.beq (Nat.land sub badT) 0 with
        | true =>
          let u := Nat.div (Nat.mod cur modCw) modK
          let shT := lookup9 t0 t1 sub
          match Nat.beq (Nat.mod u 2) 0 with
          | true =>
            packBlockGo modCw modK badBoth badS badT s0 s1 t0 t1 n (Nat.div cur modCw)
              p (Nat.add q (Nat.shiftLeft (Nat.div u 2) shT))
          | false =>
            packBlockGo modCw modK badBoth badS badT s0 s1 t0 t1 n (Nat.div cur modCw)
              (Nat.add p (Nat.shiftLeft (Nat.add (Nat.div u 2) 1) shT)) q
        | false =>
          packBlockGo modCw modK badBoth badS badT s0 s1 t0 t1 n (Nat.div cur modCw) p q
def packBlockNoInt (modK badBoth badS badT s0 s1 t0 t1 : ℕ)
    (a : ℕ × ℕ) (b : ℕ × ℕ × ℕ) : ℕ × ℕ :=
  packBlockGo (2^b.2.1) modK badBoth badS badT s0 s1 t0 t1 b.1 b.2.2 a.1 a.2
theorem packAdd_ofNat (w : ℕ) (a : ℕ × ℕ) (m k : ℕ) :
    UDP.packAdd w a (m,Int.ofNat k) = (a.1 + (k <<< (w * m)),a.2) := by
  unfold UDP.packAdd
  have h : (0 : ℤ) ≤ Int.ofNat k := Int.natCast_nonneg k
  rw [if_pos h]; rfl
theorem packAdd_neg_ofNat (w : ℕ) (a : ℕ × ℕ) (m k : ℕ) :
    UDP.packAdd w a (m,-Int.ofNat k) = (a.1,a.2 + (k <<< (w * m))) := by
  unfold UDP.packAdd
  by_cases hk : k = 0
  · subst hk; simp [Nat.zero_shiftLeft]
  · have h : ¬((0 : ℤ) ≤ -Int.ofNat k) := by change ¬((0 : ℤ) ≤ -(k : ℤ)); omega
    rw [if_neg h]; simp
theorem packStep_rowTerms (free : List ℕ) (allowed : ℕ) (hfl : free.length ≤ 15)
    (ps : List (Fin 29 × Fin 29))
    (hndS : (ps.map Prod.fst).Nodup) (hndT : (ps.map Prod.snd).Nodup)
    (sub u p q : ℕ) (hsub : sub < 2^ps.length) :
    let badS := (2^ps.length - 1) ^^^ projMask allowed (ps.map Prod.fst)
    let badT := (2^ps.length - 1) ^^^ projMask allowed (ps.map Prod.snd)
    let badBoth := Nat.land badS badT
    let srms := rmsOf 45 free allowed (ps.map Prod.fst)
    let trms := rmsOf 45 free allowed (ps.map Prod.snd)
    let s0 := buildTab (srms.take 9)
    let s1 := buildTab (srms.drop 9)
    let t0 := buildTab (trms.take 9)
    let t1 := buildTab (trms.drop 9)
    (match Nat.beq (Nat.land sub badBoth) 0 with
    | false => (p,q)
    | true =>
      match Nat.beq (Nat.land sub badS) 0 with
      | true =>
        let shS := lookup9 s0 s1 sub
        match Nat.beq (Nat.land sub badT) 0 with
        | true =>
          let shT := lookup9 t0 t1 sub
          match Nat.beq (Nat.mod u 2) 0 with
          | true =>
            let mag := Nat.div u 2
            (Nat.add p (Nat.shiftLeft mag shS),Nat.add q (Nat.shiftLeft mag shT))
          | false =>
            let mag := Nat.add (Nat.div u 2) 1
            (Nat.add p (Nat.shiftLeft mag shT),Nat.add q (Nat.shiftLeft mag shS))
        | false =>
          match Nat.beq (Nat.mod u 2) 0 with
          | true => (Nat.add p (Nat.shiftLeft (Nat.div u 2) shS),q)
          | false => (p,Nat.add q (Nat.shiftLeft (Nat.add (Nat.div u 2) 1) shS))
      | false =>
        match Nat.beq (Nat.land sub badT) 0 with
        | true =>
          let shT := lookup9 t0 t1 sub
          match Nat.beq (Nat.mod u 2) 0 with
          | true => (p,Nat.add q (Nat.shiftLeft (Nat.div u 2) shT))
          | false => (Nat.add p (Nat.shiftLeft (Nat.add (Nat.div u 2) 1) shT),q)
        | false => (p,q)) =
    (rowTerms (decodeCoefficient u,scatter (ps.map Prod.fst) sub,scatter (ps.map Prod.snd) sub)).foldl
      (UDP.addProjection 45 free allowed) (p,q) := by
  intro badS badT badBoth srms trms s0 s1 t0 t1
  have hsubS : sub < 2^(ps.map Prod.fst).length := by simpa using hsub
  have hsubT : sub < 2^(ps.map Prod.snd).length := by simpa using hsub
  have hs_iff : Nat.beq (Nat.land sub badS) 0 = true ↔
      UDP.submask (scatter (ps.map Prod.fst) sub) allowed := by
    rw [Nat.beq_eq]
    have h1 := and_xor_allOnes_eq_zero ps.length sub (projMask allowed (ps.map Prod.fst)) hsub
    exact h1.trans (submask_scatter_iff allowed (ps.map Prod.fst) sub hsubS).symm
  have ht_iff : Nat.beq (Nat.land sub badT) 0 = true ↔
      UDP.submask (scatter (ps.map Prod.snd) sub) allowed := by
    rw [Nat.beq_eq]
    have h1 := and_xor_allOnes_eq_zero ps.length sub (projMask allowed (ps.map Prod.snd)) hsub
    exact h1.trans (submask_scatter_iff allowed (ps.map Prod.snd) sub hsubT).symm
  have hshS (h : UDP.submask (scatter (ps.map Prod.fst) sub) allowed) :
      lookup9 s0 s1 sub = 45 * UDP.restrictMask free (scatter (ps.map Prod.fst) sub) := by
    rw [lookup9_eq srms (rmsOf_sum_lt free allowed _ hfl hndS) sub (by simpa [srms,rmsOf] using hsub)]
    exact tabSum_rmsOf 45 free allowed _ hndS sub h
  have hshT (h : UDP.submask (scatter (ps.map Prod.snd) sub) allowed) :
      lookup9 t0 t1 sub = 45 * UDP.restrictMask free (scatter (ps.map Prod.snd) sub) := by
    rw [lookup9_eq trms (rmsOf_sum_lt free allowed _ hfl hndT) sub (by simpa [trms,rmsOf] using hsub)]
    exact tabSum_rmsOf 45 free allowed _ hndT sub h
  dsimp only [rowTerms,List.foldl_cons,List.foldl_nil,UDP.addProjection]
  cases hB : Nat.beq (Nat.land sub badBoth) 0
  · have hne : Nat.land sub (Nat.land badS badT) ≠ 0 := by
      intro h0; exact Bool.false_ne_true (hB ▸ Nat.beq_eq.mpr h0)
    obtain ⟨hn1,hn2⟩ := and_and_ne_zero sub badS badT hne
    have hnS : ¬UDP.submask (scatter (ps.map Prod.fst) sub) allowed := fun h =>
      hn1 (Nat.beq_eq.mp (hs_iff.2 h))
    have hnT : ¬UDP.submask (scatter (ps.map Prod.snd) sub) allowed := fun h =>
      hn2 (Nat.beq_eq.mp (ht_iff.2 h))
    simp [hnS,hnT]
  · cases hS : Nat.beq (Nat.land sub badS) 0 <;> cases hT : Nat.beq (Nat.land sub badT) 0
    · have hnS : ¬UDP.submask (scatter (ps.map Prod.fst) sub) allowed := by rw [← hs_iff,hS]; decide
      have hnT : ¬UDP.submask (scatter (ps.map Prod.snd) sub) allowed := by rw [← ht_iff,hT]; decide
      simp [hnS,hnT]
    · have hnS : ¬UDP.submask (scatter (ps.map Prod.fst) sub) allowed := by rw [← hs_iff,hS]; decide
      have hyT : UDP.submask (scatter (ps.map Prod.snd) sub) allowed := ht_iff.1 hT
      simp only [hnS,hyT,ite_false,ite_true,hshT hyT,decodeCoefficient]
      cases hu : Nat.beq (Nat.mod u 2) 0
      · have hne : u % 2 ≠ 0 := fun h => Bool.false_ne_true (hu ▸ Nat.beq_eq.mpr h)
        rw [if_neg hne,neg_neg,packAdd_ofNat]; rfl
      · have heq : u % 2 = 0 := Nat.beq_eq.mp hu
        rw [if_pos heq,packAdd_neg_ofNat]; rfl
    · have hyS : UDP.submask (scatter (ps.map Prod.fst) sub) allowed := hs_iff.1 hS
      have hnT : ¬UDP.submask (scatter (ps.map Prod.snd) sub) allowed := by rw [← ht_iff,hT]; decide
      simp only [hyS,hnT,ite_true,ite_false,hshS hyS,decodeCoefficient]
      cases hu : Nat.beq (Nat.mod u 2) 0
      · have hne : u % 2 ≠ 0 := fun h => Bool.false_ne_true (hu ▸ Nat.beq_eq.mpr h)
        rw [if_neg hne,packAdd_neg_ofNat]; rfl
      · have heq : u % 2 = 0 := Nat.beq_eq.mp hu
        rw [if_pos heq,packAdd_ofNat]; rfl
    · have hyS : UDP.submask (scatter (ps.map Prod.fst) sub) allowed := hs_iff.1 hS
      have hyT : UDP.submask (scatter (ps.map Prod.snd) sub) allowed := ht_iff.1 hT
      simp only [hyS,hyT,ite_true,hshS hyS,hshT hyT,decodeCoefficient]
      cases hu : Nat.beq (Nat.mod u 2) 0
      · have hne : u % 2 ≠ 0 := fun h => Bool.false_ne_true (hu ▸ Nat.beq_eq.mpr h)
        rw [if_neg hne,neg_neg,packAdd_neg_ofNat,packAdd_ofNat]; rfl
      · have heq : u % 2 = 0 := Nat.beq_eq.mp hu
        rw [if_pos heq,packAdd_ofNat,packAdd_neg_ofNat]; rfl
theorem packBlockGo_eq (free : List ℕ) (allowed : ℕ) (hfl : free.length ≤ 15)
    (ps : List (Fin 29 × Fin 29))
    (hndS : (ps.map Prod.fst).Nodup) (hndT : (ps.map Prod.snd).Nodup)
    (modCw n cur p q : ℕ) :
    let badS := (2^ps.length - 1) ^^^ projMask allowed (ps.map Prod.fst)
    let badT := (2^ps.length - 1) ^^^ projMask allowed (ps.map Prod.snd)
    let srms := rmsOf 45 free allowed (ps.map Prod.fst)
    let trms := rmsOf 45 free allowed (ps.map Prod.snd)
    packBlockGo modCw (2^ps.length) (Nat.land badS badT) badS badT
      (buildTab (srms.take 9)) (buildTab (srms.drop 9))
      (buildTab (trms.take 9)) (buildTab (trms.drop 9)) n cur p q =
    ((unpackBlockGo ps modCw (2^ps.length) n cur).flatMap rowTerms).foldl
      (UDP.addProjection 45 free allowed) (p,q) := by
  intro badS badT srms trms
  induction n generalizing cur p q with
  | zero => rfl
  | succ n ih =>
    simp only [packBlockGo,unpackBlockGo,List.flatMap_cons,List.foldl_append]
    have hstep := packStep_rowTerms free allowed hfl ps hndS hndT
      (cur % 2^ps.length) ((cur % modCw) / 2^ps.length) p q (Nat.mod_lt _ (Nat.two_pow_pos _))
    dsimp only at hstep
    rw [← hstep]
    change (match Nat.beq (Nat.land (cur % 2^ps.length) (Nat.land badS badT)) 0 with
      | false => packBlockGo _ _ _ _ _ _ _ _ _ n (cur / modCw) p q
      | true =>
        match Nat.beq (Nat.land (cur % 2^ps.length) badS) 0 with
        | true =>
          let u := (cur % modCw) / 2^ps.length
          let shS := lookup9 (buildTab (srms.take 9)) (buildTab (srms.drop 9)) (cur % 2^ps.length)
          match Nat.beq (Nat.land (cur % 2^ps.length) badT) 0 with
          | true =>
            let shT := lookup9 (buildTab (trms.take 9)) (buildTab (trms.drop 9)) (cur % 2^ps.length)
            match Nat.beq (Nat.mod u 2) 0 with
            | true =>
              let mag := Nat.div u 2
              packBlockGo _ _ _ _ _ _ _ _ _ n (cur / modCw)
                (Nat.add p (Nat.shiftLeft mag shS)) (Nat.add q (Nat.shiftLeft mag shT))
            | false =>
              let mag := Nat.add (Nat.div u 2) 1
              packBlockGo _ _ _ _ _ _ _ _ _ n (cur / modCw)
                (Nat.add p (Nat.shiftLeft mag shT)) (Nat.add q (Nat.shiftLeft mag shS))
          | false =>
            match Nat.beq (Nat.mod u 2) 0 with
            | true => packBlockGo _ _ _ _ _ _ _ _ _ n (cur / modCw)
                (Nat.add p (Nat.shiftLeft (Nat.div u 2) shS)) q
            | false => packBlockGo _ _ _ _ _ _ _ _ _ n (cur / modCw)
                p (Nat.add q (Nat.shiftLeft (Nat.add (Nat.div u 2) 1) shS))
        | false =>
          match Nat.beq (Nat.land (cur % 2^ps.length) badT) 0 with
          | true =>
            let u := (cur % modCw) / 2^ps.length
            let shT := lookup9 (buildTab (trms.take 9)) (buildTab (trms.drop 9)) (cur % 2^ps.length)
            match Nat.beq (Nat.mod u 2) 0 with
            | true => packBlockGo _ _ _ _ _ _ _ _ _ n (cur / modCw)
                p (Nat.add q (Nat.shiftLeft (Nat.div u 2) shT))
            | false => packBlockGo _ _ _ _ _ _ _ _ _ n (cur / modCw)
                (Nat.add p (Nat.shiftLeft (Nat.add (Nat.div u 2) 1) shT)) q
          | false => packBlockGo _ _ _ _ _ _ _ _ _ n (cur / modCw) p q) = _
    cases Nat.beq (Nat.land (cur % 2^ps.length) (Nat.land badS badT)) 0
    · exact ih (cur / modCw) p q
    · cases Nat.beq (Nat.land (cur % 2^ps.length) badS) 0 <;>
      cases Nat.beq (Nat.land (cur % 2^ps.length) badT) 0
      · exact ih (cur / modCw) p q
      · dsimp only; cases Nat.beq (Nat.mod ((cur % modCw) / 2^ps.length) 2) 0 <;> exact ih (cur / modCw) _ _
      · dsimp only; cases Nat.beq (Nat.mod ((cur % modCw) / 2^ps.length) 2) 0 <;> exact ih (cur / modCw) _ _
      · dsimp only; cases Nat.beq (Nat.mod ((cur % modCw) / 2^ps.length) 2) 0 <;> exact ih (cur / modCw) _ _
def singletonRows : List (ℤ × Fin 29 × Fin 29) := [(-37271,0,2),(2841,0,3),(32,0,4),(-3481,0,5),(21894,0,6),(18630,0,7),(11954,0,8),(-21369,0,9),(29963,0,10),(7872,0,11),(-27786,0,12),(10207,0,13),(25370,0,14),(19794,0,15),(-12832,0,16),(21434,0,17),(10973,0,18),(-20561,0,19),(18197,0,20),(-31,0,21),(10749,0,22),(5398,0,23),(-15906,0,24),(22233,0,25),(9917,0,26),(2917,0,27),(8864,0,28)]
def rowBlocks : List (List (ℕ × ℕ × ℕ)) := [
  [(96,27,0xf3490d7e3a0483c4204a7796c81ee085d3d9509a7ac114275249c8e883187cf50a438e40c4f1a4d20e309187c2543af8041d0ee218e9dc01107b68662f5830446ab0c29d2a38c59ca002f243240e4429e4c4aa083861510ef201b0dd4210cb6a5149641a302c98e55d900ca2ae0aa87545718aa80ab0d296261a1898853f000b27a4205cee0d688e01b871b189862f0ca04310c8b85d02430a1233212519240a49647e04a82f900621ef0461b7c19836cc1194da14649af0ef035042696724148ce153898f0615306192c600d198be961a96d01852b7086c5488b20a7085114c2090a74a30c4709bd48c965a10a30d0200514c3c891d472443acca110a191504331621c660131a4b300f116280242841384501b784940a301121c0a1cea82238133a06e2a888b9142915099d42996404532ab008c83831210a02150a6841616b081a05a2),(96,28,0xf4855a1f0c4284eee0984ec35491eb80988eae800ce6e0362e716010e612491e44008ae3c2394e381d62e0462c0e046314dfd42a9dc208cbdb80cc0db20588dae1112da9180ad920d4bd8968a8d78516ad782884d6e098cd664dc2d530ca9d314214d190213d0063a9cbc5828c9e4092c9408ebc6a03c4c6883a4c364921c296869c25586cc142c01be005abbc819aabb160a1ba20d43b8651e0b644961b5849cbb040410ad52841ab818abab44d4aaa21963a8e1441a642210a445884a394211a241d82a286c48a282c80a1c69e8a1514c1a106168a1211629fa802c9f423209ee18ec9ce81a09b463e89b209419b0652197441e097a820c95415009520289944812193c044290e09838f902848cc61448c255ea8a508c28a502ab89802c8890596187c21e987c40e287401a386c416a85008c38361540830238082482247fc61a17f401a17cc51ea7d059eb79e09e0),(96,29,0xb0404b0d8180c26c1106155f415ebae85100d6e04246b589149598020cabf2874d6018f26ae890d95665c49a92947053e1260a9e847434f4220ca780e81d39873a296c23274a92c29a5010c05260620e8a50911430a221a1206b0d0a04586812214740122109fe0a49cf7053827c058433d02d019d62e304ea58ba674d07513721ce09b52130cd8846a26ba442934c2c4999f28894cf5a012664872731c510c98c26904bd954225e009232e48222962a855cb01258e53812d328e1ce393e200649b5a19248c82c322a5c6890e0451c88c71aa3f0a1231e451128ee04724721470235c12d5194a2008cd0475c62400322e0214115404418a72890c5040baa27caa270fe51c086f0881c37052a21c48a950d4208486d0610c2b5a38211c31c708c404484341164181b3a6064ab0700e10038044140c00944aa004b8d2fec23a87eab034bf3c0a0df480306fa514137c8a631be28452df0c93c0f5e0ca9),(96,29,0xe9a9230f471518fa510509d1a4512e7506b5f388142b9aad1d3cd91043e6a0c427335082799022c9cae410be4f02d4f27101338e08b91c6a8489e26a130f0e0b0a38541007bc209a4dd341d4edc1968768a20d7b3e1ca3d8500b66b206793592b199a98a0a9d4d410269d110474dca257a642294d324086696800534588427a1c6929cfcaa15e729768b360b0479a01d42ccd04956641340b2f241819760589cb40466654976ab28480299342194c9521c56498370b1c828878cc4c02c6620166321504f1709ad387204a9c3484156175330f0b42ad784d4293c198808e0ac73a6fdc99577dc0591be4108a5e8a0c82f3002d97954409bca50c45e556392f0ac1217646321ba28861dcd04446e2040296f48421b790e40dbc006aadd090476e609c1b710009db780d8ed9886556b61829b5b2894dab96322d5230536942288b3eb420d99021aec9a4051644422bb2250d0590184a6c58492361803ea),(96,30,0x8d90262a35e09298d70422232d68c08c9a022a32a01438c8024aa310680c8c120e2e2dc14808b71340e2ca1dc88af20aa62ac43c38a7280322a0800c8a328c12284a0a08a29702a2760c8b89b0b78626850a089300a3224e094988e08c1222802e4887801ae21068c88829058a1e1546986c9272a185680085da06b215680ab85618f8214e5da184e8710612405088351b0a60d51801831127a20af02c38290633209850928240a602078588181c862ae07021298170a7860541d218151b22604c10228111a48603251a380b105120284ccb80728a3201e48c380715025ffc442b7fd48845ff4482a7fa401a9fe010e07f128431fbc18e07f015609f8861287db83005f6241647d14708df444ce27d006229f3c65e17c60670df1a1cc97be58845ee84d8a7a60178de76432479e82789e72118979c18581e3c59ac78717085dfc43907781270ddda159377586191db4452b76b122a9da9542176017721d7958447561068dd344013),(96,30,0xaa44302aa820303a9928e02a524c8ba945012ea3d022ba89127a6a26838ca89036aaa124463a79282269d06094a73146529c458e1a6d0638e99a112ca5d1262294e4263a45001b291a18c8a44060ae8f9044aa3c204a68da4413a34126128c05862a302108a8bd02c8a0c824328288381a08925a680614c99fe027927cc68a09f100a267c04c289ee410467b0082a9ebc70a278480849e2188a6778690c9db945a2764a2049d85232e75848e49d60639272844039c60b4266fa83a09b018b266b0056a9a6853a668c60a999d165a666d14419991330265401eb98c813265de4349970a0e865be114996c5a1265a94213963800ae58a5d699614110658568c8957033a654080a394d0b2a25284d009451508e5105882942824b25086cc8935824864d243419275630249405429240825245401ea90ea0a3243042c890c8090e41f42e19065210a411502b8ff588423fa49818f6937023c082218ed9562a3b2018a8eb002b236a58c9),(96,30,0xca2936072760343c9790e0725a0963c92188b323d50c3c82c322b1e25410c681b2831904129c629104717d02e9c5b20e1314c50e0c46105af10a1c68c41930af0ee0261c35057870c5002cc2f811070951011c218312b07942c1c120084704144a3c0a5600700f1411beb1238efa48480be482626f7060c8bda86432f4c508abd2100aef34512abc4214a6f04a229bbf00da6efa590cbba5020eede4823bb492602ec04c61bae924a6eae15aab9b102b2e6a1c2ab941164ae450261b8f17122e290413b891342ae1c01a8b839124ade61063b6986712d935c2bb611750ad788521b54a0a26d5081abb498208ed260901b4920a0ace95491b3418482cbc59a1b2a054a2ca80d68b1f41302c6b08a3b198540ec594229b0d13782c3144e9b0a56186be56c09af6955a2bc80944af143186ba00224ae585046b765de0ad25210eb3280acabba0aaaae88201ab887306adc45eaab89712aad9186bab30238eab40c69aa918e52a9e456b),(96,30,0xe3e50b878f50c4be3c4a2a38c45522e2e105878a20c49e2590d0f88059aae204438387255e8e1828a138621c63e139084f84968c9e094632381619e2e03125a38101dc3df5292237d01988df3925837c42880de5937077981ce2de31a7137586889dd38082773441e3dcb214ab72d4469dca057ab7204cebdc4053076fd0093db6855236c42984db0109936ba02c9dac127236b20308d9f20eaf6720590d9120e2363a4103d8e123af618488bd844429360c8389d83d0a4f600488ad7c5a3b35e44c01d780318759460c0d621a78356e0241d58a0e935585541d51082475340c42d48c428f51a55c3d448122750c55c2d42155a74c443c4d25846b349308ecd1e9050747a18c1d1c055a34602921d0e502534286d00d07411af4045964cfd292273f42cc9cfc1638b3e524e0cf8947933d855e8cf5862333a510a9cd7935073352880cbd1a1a32e82981cba1a2a32d823c0cb6805072cd28e4cad034032a05063ca5105a729681a3),(96,31,0x826a901504c8268207d208840f2088a81b04ad302e971aa0530e3040a415a9809801d900f934a60122ae1bff0a3007fa89bd6ff8210adfe82114bfbc41ac7f3c1288fe545045fcb24a1bf7441a97eb40298fc894649f8c36e0bf025ca37dec1ac2fb120a25f5300c43e6e0de87cca2126f8e0b025f0b0811be0243207bdc80d6f771750deee8108bde2582b7ba43010f69074adecc08e53d6d24e97ae204d2f58051a1ea612c0bd3245a07a1cb902f43c70a5e878149bd0904617a110a06f4010e4de6b08b1bcbc820b79810306f2484731e380844bc68436b78c013d2f13182a1e2290623bf004a277510610eea11289dd022083b8a114c76e22122ed621609da89204bb4e19627692c122ed215601da442413b44230c7622b080eb728ca1d682270bac814c0756ca186eaa84581d5094303a9ca30875189b84e890564dd1404d5ba214c8b74103a00e8010729cfb04a1b9d01c60736a5180e6c02591cd42a8839a481a072943b14e48132a9c8a8850b91a54e9),(96,31,0x92b4ab472508564649840d1c92a51289204181323d1138a478a42548e8438b91a8d1c12358478a46d2a65c8c2438990ea845721c80e2a43231d4485e0c2b906804d720c531023f320c447ad582a8f4943431e5153063c42052477083a08e9109531c55a1223762ca246e081098dc433571b52100635b01c246a859638ce10343195135a231b41054630a0888c54ba05189931aa30e8150c610616c8c00514917c915822e400d4c5b011138b348b93166154a62c20132458280a28ad88887159861262b0a100c54a05ca8a6041811449302228214e0450102a3899c892313486606262421544c5002a895e29231274332a23b2af0447448ec88dc39871144602e22328d643d14c608750c9830e71b4a61cf04d5c39a11a98718b3d10df108321aa0189c31814a285e0c5510ba014a2168a240c2a455e98536185109d1508a1269404c245184084680755075065820d8821441a441948330042706520a860be20f6417425c182a88619055126ae0a40cb0c12d44ab),(96,31,0xa2ec222745b182928b22e50d16402a9a272040344710f2a88c115251142cc0a20c3b1743b134aa872411550da19e0a17411d542b856ae84e11d050984c03a0f28921413d33a681c0a144fe4500c9fc41a413de9670a7b80611cf7201619ecc2a553daa10a27a701c9cf3655119e709b453bb5030e77341c4ced40c039da507093b28164a75aa0614e8e45029d24a2d739a9752271e8211ce30418c9c5a85d138700ba270b21a54e0209c39b88b903367865126c614b0cd8a51ec9ad0285535690c466a02c654d08648099d88055336043a665508a54ca502c098f8c58931d4008e63604d64c6d446198d4a20731a288266283248cc4414109884138130f9660661d4154cc240c2b981832c7301452465f72a80cbcc698c97881b012ec904865c204d04b741542963081152c34825257324d04ab12229954e81972a51b6065322ab14a3e5c09946c181128b1172650424e249ea184393c8b055278050264f0304849ce511193242251264c22b24bf00c649820360),(96,31,0xb404a30567508ba6ce8168459b4030cb372c1d365e20822c980415d928048ab24a900764491586c848c5058fe8084b1f41213638563b2c5e1280d8b16049b10c115761f8500ec3a8870d8720c48b0c0a347614024a6c20917058320304aff040195f80a302bee505457c4a588af7a04935ec11586bd206d157746590aed105195d640852ba6aa45d7444d48ae7c80875ce07382b8634e0d6d254c9ad9058c15a428a82b41a615567009a1accc130159a00fa6b3240d4d6645c41acc029535900120aaf60c45d5ec2291abdd011957c503b2ae32c90d5c80968ab70a12156420c26ac500c4d5534c68aaa03b0754520622a8c319454dc6161a98892475310270ea56106254aa4363a928d05352410982a4804d254904344a8bc1851515867aaa1d2ee0542d020aa84c325550306202a038a70d3e801eca60850494bd104b297924a5d2e65949a59943014b158a0694f08e152820961a4d880d548c9448a8fc425451ec4523a3dc082147a130868d88114d1b0456b),(96,31,0xc4b08a078950218f1200ae1e2312084c45d001588390e8f0fd0ca4e1da0149c3a89259865965870b00188e15063c4c2a0b0c384f952430a1063561314c0ac2503a47836851870548605e0921410c0ec1a8181a8640702e2c60e0554241c02c23c17f515386fc30c91df78102bbed832897c51048ef8212c4dee548c4bdc600277b7124a6f66b624deac42c9bcfcb08779580f8ef269674de42086abc74180778b08fa6f1126105e042388bbe09a4577a14622ede10925dbd4411bb614b43767d338eec742055d792820bae8334975b04086eb38e75dd5f42e9baa890457530478ee772cd1dce80960b9ca09c573613706e674190dcc42d40b978db4172d9748ae4e96005c788320b868125170610a46df2a235dbe25924b7b485836ea90a46dcc91545b694228b6b2a8276cd00ea6d810c84dae25520b5a881956b5822aad6940c5dac0590cb58419d16ae21282d542a49daa54421b5441a956a61578ed32b4045a2808abb444b1036850268ad0494745a025960),(96,31,0xd53601c7a965628b51e14a26a3e0249d44c9891a82d30a74f40814e9cc5163d370a251a668618f4cb21b6699340c3d2f88b85a56126b34a81414693d02e8d24408d7a429671347fa661e8d415abd1b0b803a3490cab4630188e890088bd0fc86c1a192069342e24e6683e592cd05499d5a0218087400a808e7ae4314cf2c20279e2870a73c08c2467786228cec0dad19c81524737724a0e6ee1862cd982b519b0041af35d02b1e6ae15c2cd48a1819a70229334202c5667e8522cc20da919844418730422816602812ccbe8878197d1b6272e0aa08e5b548e2cb64071395c288332b50e41e55e4d68cac48913953876032a28a00e52440e3ca102a879414b10727d262564db18e8c96013079228229323ea274647a1491c8a0d981914488272272ae564315001c8400995904824831f402a1e3dc828bc7a803578f00208f1d210d4e3a81183c73c87538e20544f1be4115e3824111c6e0a2c98d7543071a242c4e3414491c668c4298bc0350316a40c562da0982),(96,31,0xe3c43a45c758040f8e2865171b64129e3709157c66109878cb219471902588e31418c5c5f50b138ad4254712e4c28e204b241c40462af86e01b170d80ce2e16c8355c2680aa782c311270521824e0a013d7c06088477f441866fd52849def81301bde2040f7aaa4766f5219c3de4220c7bc25a28378401b46f051081de043083bbb4438f76e94146ec2486add68ba43bac409a375836046ea922a1dcd82381b91047837192225ee305023dc42a043b840458370642c06df84511dbc8c329b76054076d6a6256da15012db340653b6200c8b6c40c14ed560349da98d381b401268b66b04b5ecbc49c9d972a817b2b10e336540cd06c9d22c0d9429147b230740b64121e06c6e08a3d8a880c5b111831361d00966c261129d8182023aff1152f5fb2c35ebf451c4d7681a85ae8831075c826e5eb9043e4d6e40583ad9508ab5ae9100eb5c41e9d6782881acf0360f59d2c756b2049a3d6380811ac51130758822056b1065c8d5e204c7ab500f2b55704f66ab258a3),(96,31,0xf300a105e5890f8fc890664f906154bf1c80259e371b703c6620c478ce49c0f198b145e34166a3c5d0eb4787a1500f0a90059e1292503c252189f83960c4f0614009e0a17323c15024977f95443efb00711df48208bbbe0ee577661dc2eebc9255dcd58207b892c8276f86190edf0ba83dbe82793b790c5076f25d49edd94a03db48672fb6800f4f6ca1d23ed781197dadc024fb5a2a6176ac6860ed641347da940907b502051768e03a8ed021997d9b877a3b324104f65e158becc087c5d94089a7b272125f64425c8ec5cb0d9d8a085a3b1301d4f5fe116cec08ba03d6e00433add008675a81182eb4cb291d68806afabd04b4f55e450ae9f84b43d371260fa620cc274851023e9001985d0b10733a0b400273fd4281e7f40223cf990f879ee315673ca416ce77099c1cec10e0f9ce2810f384096ae6e20527cd7955239aaaa74f362418ae6984581cc28740b9802c9672d8a104e5294213ca51632f9312e64f2592068e47482c1c874400790406f5f1e80923),(96,32,0x819e05a88168a2a8812a02638124a20880fc820c8100511180f8236080b0282080a04d0180a118808095584b806c43cb804c85a1802a18a4800045887ff8818b7f9824697f7649617f7409217f6c05a37f5801e87f4445917f4410c87f3e54c37f054c627ef950e97ee4450b7ee150a37ec819807e9283087e6c84a27e4849e47e3914107e1c196b7e1562017e042d817e014c437df914217df550237dec000c7de000ca7dd409c87db849c07db043147da2516c7d8c044a7d8609cb7d7b0c487d730c087d4d02107d3815417d3950817d2e81a87d1908c47d0862947cf242147cc860917cbd580a7cb083a27ca249a27c80028a7c8241847c5401937c5a51ca7c3a4d437bf8444b7bf558287bd680227b9350147b8a14907b8001697b52094b7b4021a47b2010697b1544107b046da87b004dc07b0043617af843c27af044c07ade012b7ae1020b7ada1daa7ab542a37a9942c37a8e41927a692c017a4619897a1c4de879fd2ce079f21d6279dd400b79e2509379da01ec79c40c6b79820c02),(96,32,0x8a2e510289f840a389df54c389d9622c89c4280489b418c889a0496c89644d2189586389894d08a28950a28089304ca9892ca084892a414b891a1929890e021488ec4493884e02298840012b883843aa88344513883482a288314c20881c6508880249e987f9220c87f001e387ac45e1879201c4878a0c63878102e0874848a28714688086f8211186d403e886a85d2386aa1014869c296886a0604486802889867e036186616c40864c0c8b86520824864a4412863e5014862a516486202c0086221dc385f84dc885af08c3858009848580608085564d218512454984be156884b61580849e5d09848680aa8406496a83f4631183e01de2838444e0838a432c83784d4383682088836849a4835540ab834e156a83444449832962ac832281048314800a8316038c8304a38982de19a982de030c82d0286482bc04e282bca1a982bc022982ba4920829942ac829002ac828e85a082800191826964a182611469824148c38238a481822c638c821c03c381ec852381ec04e181e819c881b954a1),(96,32,0x938c629193360322932610939322559192f4696992e058c892c403e392c821c492c819e092b241a892996c48927d14e99268101392484d4292246de991fc69a191c201a891a86028916e49009166154a91581cc3915a0c8191455481913954c1911a1164911a820390f0150290d425289084218490704c6890564922903802e08ff484298fc003a88fb2818c8fa548e38f9c05e18f7c23c48f8019eb8f7464c88f68a0818f6082038f5885818f365c298f2d402c8f2c68a98f24482b8f1f0ce88f0619418eea58098ec60dc08e7d1c2b8e7168898e552ca98e44016b8e265d018e1e414c8e1d20a88e22102b8de844638dd242118dac49698daa55aa8d8049c28d0c23148d025d8a8ce002918cc249c28cb455128ca942c98c9063ac8c8465888c6619cc8c5461c48c1a55008bf458ec8bf65de88bdc59808bd41d438bc659ac8b7658e88b7a5c488b6528898b6240128b5003eb8b3450118b3615088b2420118b0ca3208af5426a8afa14438aaa84218a7218218a6a19ec8a4a510c8a40a281),(96,32,0x9c5c2c409c5e032c9c521d0a9c4611ec9c5045109c2968809c1001ca9bf00d699be245889bcd08039bbc032b9bae03019ba500949b9e08439b76598b9b6554c39b6044c29b4844129b4645299b3c50889b385c209b161d839b1059689ae900c29ade05a09aca81819aae59699aa425219a8424809a5441eb9a5318289a1f4c6a99fa022399f6410499ee5c8b99e4541099e442aa99c6494299b42c8999a041a19964a124994c6da1993811e4993249a398fc14c298f46d6998e810e398b280a4986c038b986b10839858a508983a81a2981c850a980251cc97fd5c2397dca30997da494a97da010197c8248897c0244197b5024397ae08e4977e43ab976243a197454c2a971940ac96f2554196856ce0967d684096504543963402e1963a03e896244cc2961645099600436295d022a19598212c95904292958619a29580601495744423957128a09530092b9530822c952802e39484618c94780d4194706d019468a0a194282d28941650129400238493f063c893d46ce193c883a993a20d63),(96,32,0xa5c45822a5b48181a5a45d03a5a502a9a57840e4a55e0313a55ca384a5001580a4dd68cca4cd4289a4a91409a4645dc0a45ca301a3fe1562a36804c2a31d582ba31405c2a30c48e2a2f064e0a2ec2181a2ec5523a2e06ce8a2e219c0a2cd2cc0a276838ba26e5143a25c80aaa22d0c8aa1da458aa1d8542ba1ba43a8a19a4c0aa1868402a1664269a15d4093a1506c80a10c0d43a101102ba0f05d60a0e418a0a0d850a9a0c0184ca0b40ccaa0ac5411a0981962a0805583a03d4463a0206369a01d28689fec00939fe0688c9fe1084c9fd211489fd24ce09fc868619fc0a1a89fbf02e39fa208e39f7050c89f55402a9f5a41eb9f2041609f165d689f0a48ca9ef682089ef455909ef040849eda1d829eba11a39e9450809e9248ab9e6203649e5b02139e4ca0809e3922499e3914e19e2e49cc9e194c429e0869449dbe15299dbca5a89dae480a9d9d64919d640d8a9d6255029d5869ec9d3e41209d34a12c9d3a49239d1d42039d0c5c429cfa4cca9ca5184b9c8a01e09c7419299c72490a),(96,32,0xafdf1869afc285a8afae4322afa828a0af861dc0af840364af6a1d20af5c406baf4485a0af04428caefe4143aef60ccaaee04de3aedd1ca2aecc052bae5424e0ae4055c0ae39040aae128209addd02e4addc49a1ade04dc3adb810a9ad902190ad701540ad6c434cad50436aad405412ad1c1d41ad154263ad1018caace81dc8acc54ca2ac6d5823ac702561ac6841c4ac604d83ac3648e3ac2e4149ac25420babe55882ab950281ab442381ab2c2d80ab284884ab150cc2ab1a19a3aae4a528aace1921aa9e0291aa6e10ebaa1868aca9fe5162a9c46d28a9c06188a9986089a98c8321a980018aa979026ba97063e9a96a0d8aa95018eba92a83a2a8f82c41a8e12014a8d840cca8d28003a8c461a8a8a8156aa87218e2a81b4093a80148c2a7ef0014a7de0d22a7cc6c81a7c82324a7b50493a7a64dc3a7a819aba7846d08a7656241a7600c8aa734036ca71a8188a6c04de9a6b51490a6a618eaa6a84388a67e4210a6780511a65c2390a64e5522a61c6368a5ed10aaa5dc42e8a5d51c03),(96,32,0xb7ba0114b7981d01b7951ce2b79258c3b7796809b7380982b7244d28b7152091b6b5088ab6a558c4b6860960b67442a9b6712090b6644528b6610203b6284442b6285490b618a3a4b60c4c29b6104de2b60d10c1b5bc54a1b5c021a0b5b88220b58c1dc2b5844549b57528c8b56e4348b5686984b53445cbb52ca321b522830cb518a3a0b5142361b4ac1862b49c6011b48c51c8b48c0422b4816269b47a1ca1b46d2884b46c1964b4695009b46c58eab4244d63b4000523b3eb4013b3e46110b3dc0d60b3d46061b3cd42e3b3bd22e9b3ba418bb3ac4da3b3810283b37c5520b3760193b36c1c61b35e1820b34851e8b3306d49b2fc59eab2f9186ab2e81882b2be43c9b2844ca2b24d444bb23e1dabb20a82acb1e619e4b1e0838ab1a918a1b1865063b1661920b15e5c83b15a4949b13400e4b128096bb10c2280b10a15e0b1095063b0e54c4bb0d645a2b0c080acb0c24de0b0ae810cb0a16cc0b08e41a3b08948ccb0660512b03d2cc9b03a0129b0220883b0211013b00e1c28b0048228),(96,32,0xbf5e4308bf5c41c2bf5843a4bf3e1983bf22412abf1d4c6bbf00a121bef8a184bef2838abee88403bedc0cabbe945844be8c4cc8be9251eabe9019a1be844922be7e5de3be6a596cbe6219e8be3c1d22be128123bdfc15cabdf6014bbde858e0bde9002bbdda4309bdb61d00bda560a9bda41c80bda20dc3bd9c4128bd740262bd6e0c42bd4601ccbd4021a8bd2e456abd305089bd1455a9bd115441bd041482bcfc2191bcee83acbcb085a2bcb24c09bca809c0bc986869bc895029bc816481bc4c118abc4e8408bc296094bc1910e8bbfc1188bbee5160bba81c03bb8e0d69bb6c456abb6318a9bb604daabb4c0ce0bb2e5863bb10a38cbaf20269bae92294bad00d03bac6488abab702a9bab118c4baa64569ba9e09acba942468ba861543ba7c1863ba802dc8ba5922e1ba4811c2b9ec5929b9ea0113b96002a3b9524904b9525dcbb9351003b92a0922b91c82a3b90a03c8b8f84921b8f04d41b8ea012ab8d809c1b88050a4b84e418cb82649cbb82128acb7f6430cb7be1168b7be5940),(96,32,0xc7541560c7546169c726030bc72428e4c71d426bc7031c68c6dc19a3c6b540eac6904289c66802a2c66954e3c6541583c65a09c9c6321542c5f869a0c5f28529c5b01d61c5844294c5806280c5796824c5786388c57a14ebc5442ca9c5386928c5384268c5321ccac5102868c4f45461c4fa4de8c4cd4441c4d1440bc474810ac47258cac43429c8c42449e0c40c802bc3f1426cc3da1903c3d82290c3b8436cc38828c8c36861e4c3471caac344584cc2fd4210c2f21928c2de1da8c2b64523c2ac4548c2920121c2801cc1c27c2261c27922e4c275544bc25c110cc25e498ac23504a8c231580bc21110abc1f009aac1ec1d40c1e88229c1e718abc1e84d29c1dc20a0c1d420a4c1d11ca1c1a485a8c184406cc15e0063c11e18a8c1181d80c1004c2ac0f74caac0d96c01c0ce0321c0c710ebc09422e1c09249e3c0852029c07e8229c07203a4c0686960c0565903c0442128bfe822e0bfe65191bfdc6221bfdd486cbfda4c2abfac0411bf99188abf984369bf8a098bbf76510bbf70006b),(96,32,0xcf1a4109cf061513ceef4410cee408cacec0186bceb2492bcea402eacea659c0cea02024ce9e59e9ce7e4d69ce7c4290ce5c6d21ce4418eace46016ace420323ce38036bce324522ce181860ce164342ce004064cde9004bcdd3108bcdca8281cdae8309cd742311cd50054acd3c69cccd3869c8cd2a1191cd11144bcd102c68cd086408ccb6550acc965942cc5c0260cc485592cc431c2acc0a192bcbee09c4cb8d4283cb8611e4cb890490cb6e4369cb691809cb6259a4cb5c49c1cb545dc2cb4d04a2cb31488acb220522cae9028ccade41e0ca9c634cca940c81ca9248a3ca8d2061ca700c82ca6e184cca5c51e3ca586c09ca4011eaca368328ca2d44a9ca0e1183ca0821a1c9f058c2c9be10c3c9c043a2c9be1da2c9b568a9c8fa1143c8f11041c8ec6210c8ed18e0c8e601a3c8e84c40c8c68223c8c0092cc8b459a2c8ac6904c89a8520c87055c1c85a194bc8482344c8285922c8082d49c8028323c7fc4482c7bc5492c7b44492c7b460a0c7af42c3c7a651e2c7a24d00c7942969),(96,32,0xd7e50410d7cf0490d7942188d75d24c0d72158c8d71b4214d7145560d6e1482ad6c44508d6b51069d6a642e9d6940de8d67700c3d67029c4d6552c21d65858a1d64c808cd62849a9d61e03abd612404bd5f42d68d5c20da1d5a86511d5a84c6ad5a02568d598614cd54e518ad5164d42d4d80293d4c01421d4b45084d4ad08ebd49d6291d4670caad420088ad41455e1d40829e0d4020328d3b249e8d3916209d374682cd36e1d03d3664de1d30d6829d3045501d2fd4c0bd2f609a2d2f055ead2e95423d2bc58ccd2b45190d2ab40e3d28e4c63d28e0294d284496ad27849ecd22e49c9d2321123d228a32cd20649c3d1f54221d1ec5dcad1d86de8d1d00ca1d1bd2441d1aa11c8d19114aad18e19a1d1745d6bd16e10cbd1655c40d156452bd0ed2009d0e2842bd0d8050ad0ba0dc1d0b12c69d0a8516cd0a08301d0984168d0514012d04809cad0344092d02c152acfec2d48cfc84448cfb409e0cfba1d6acfb88328cf9c446bcf8615a3cf745028cf5d086acf582988cf2142a8cf228224),(96,32,0xe0351c22e03025e1e00e5d81e0060ce0e00b5011dfdc0383df901423df68098cdf5b4413ded540e3dec110c4deaf0092de9409c2de8d6009de8008c2de582da9de5462a0de501094de260d02de1c4882de1c8303de101deade0d10e9ddd2416adda4022cdda80c2add8a43e0dd6c29ecdd242410dd26552add0502e1dcd56c08dcb84d23dcb5486adc92416bdc271093dc2a8221dc184163dbfe49e4dbdd626cdbde1d48dbc64013dbbc02c1db90412bdb7c1c02db6c08e2db4c0268db4554a3db39006cdb390290db391ccadafa5941dad558eadac25091dab554abdab56cc8dab24490daa90c60da944d61da9a4189da5b10c1da2c51c2da2a03e1da2150e3da1209c8d9e11021d9d80223d99102c1d9880381d98618ccd9642021d9616ca0d95b18e1d93ca2a1d9352c60d9280568d91f44c9d90c1413d8ea50ebd8d4606cd8cc408cd8ca498cd8c81c21d8be5d0ad8ac6490d8a819a2d88c6c00d8934014d8740562d86850e9d8342888d83644c1d8281c63d810496bd80a0003d8060d81),(96,32,0xe9315410e9221c8ae9160490e8da5562e8c80344e8b05d4ae8ac68e8e89e4112e8815c21e8345160e8348402e838198ae81041eae7f50caae7f82821e7d0086ae7c20de0e7c0452ae7bc02ece7b02591e7a06111e79a1583e7850228e7640981e76144a8e75802a8e750628ce748290ce72a118ae72100a3e6fc59e0e69410e1e66e1109e65d02a8e63a41e4e62c6dc8e62c55a2e624596ce6240382e6200caae6090063e5fe51aae5dc54e8e5cd4c8ae59c0269e5984981e57281a1e56a54c1e5581060e5424114e52ca3a1e5085500e508626ce4980ce8e47603e9e4524383e43e48eae43a4deae40d4863e4086989e4082461e3ee09a9e3e4490ce3c500c4e39842e4e3804862e36550a9e35c41abe354494ce33a0863e32819e1e2f258aae2d1586ae2ba092be29a110be29648ece2780c29e24c49e3e2482421e22a5101e2041da3e2014c03e2024daae1ca5510e1ae498be19c2d21e1728284e1654c21e14858e8e13a5989e1190208e0fe484be1024902e078504ce05c82a0e0424901),(96,32,0xf0ca5528f09814a0f08c45aaf090a101f05b50e3f04a0409f0254013f0046d09effe0c0aefd848c2efb61c09efa00c63efa01981ef988408ef946510ef8859c0ef6c15a1ef5c0c60ef521c23ef3814e2ef3818aaef0e0981eef04023eece832ceeb463a4eeb211e8ee9e01acee944320ee9468e9ee8845a8ee655091ee624c62ee3d0c03ee406180ee240963ee186410ee0010eaeded62a1edf15c4aedf0a480edde8409edcd086ceda64cc9ed185dc3ecbe0c20ec9904e9ec6005c1ec4c1cc2ec4a4388ec4a0344ec3c04a9ec29046aec110882ec02512cebe51c42ebc20de3eb655ccbeb484263eb2e5983eb0e0ca1eb0e0968eb0044a1eb028189eaea482aeae2410ceadc5d48ead061cceace0d6aeac258cceaaa8228eaa08024ea9c59c2ea8c49caea884928ea820023ea6e5928ea614caaea5c432cea546081ea36514ce9f20928e9e44960e9dc4d62e9c48522e9c015aae9b90408e9b203a2e99c09cce9a01d20e99644e9e96e086be96850e3e9514c01e9465848e9384288e93819ea),(96,32,0xf9875013f950812cf91d1860f916430bf8f5020cf8f46421f8de18aaf8bca220f8a64410f89e5828f89458a4f8880228f85869e9f8484183f83e8322f8024989f7d203e0f7d302a1f7d08283f7884ccaf78a5580f77041a8f7514268f73e55abf7350209f72e02e9f7261041f7216214f6e68381f6ca1da0f6921528f68522c8f67a5d41f6734c28f65e0461f6350291f63481aaf6241191f6265cc1f62201c1f60b14c1f604544bf5e21848f5dd44c1f5b41922f5b28301f5a8636cf5aa1423f59641a1f58c20e9f58d0c2af580a2a9f55d18e2f5586084f558586af53a152bf52449ebf51603a1f4fd5848f4f04c48f4ea4908f4be0221f4bca580f4b8116bf468808af4245829f4148223f3e050e8f3c68420f3a56868f39c8204f38e59e4f38c29c1f3761809f3721942f2fe5883f2ea03caf2e0518af2d50468f2b4a289f2b05029f2a65590f2948083f24c0dcaf22550cbf1da1c43f1d500ecf1da4ca1f19024c8f162490bf1410482f12c23a4f1241c01f1082321f0e041e2f0ce1c48),(96,33,0x81412031c09b07302047949530220498c80f60295407c164a203c231d501de452180d6341240651a086030418810179280180aea249c0541a606024c3a85011651a280842ab0c03a8042e01d0862300d8119380508110c026921b20120ca13002042c4801106f5bffe01489ffd43a50ffb649847fbf2220bfde52289fed81218ff6d5c027f8d0ab0bfb3034a9fda10308fed0038c7f6694263fb49090dfd640656fe7d28247f404085bf9d48b11fca40824fe3445427f1120813f8808411fc314b02fdf4146a7ef4a630bf78c72a1fba0d358fda05c807eb60221bf5590d91fa8c8602fd2a4de97e8502c13f3a92621f98c09d2fcb682017e5ca615bf2a48105f8fd0854fc704ce97e390049bf17c4325f8781b04fc344d2b7e1b08a23f090a381f8450056fc116c287dfe24353efc060a9f79c87d0fbac2d417dab86753ed30a181f670b306fb280c017d830a91beb596401f5b28056fad082ab7d662111beb2974a5f5889146fabc43917d5a40153e9d86221f4e02a52fa321cc87d010e753e7b4228df3aa2926f98a4304),(96,33,0x85be2a81c2de80d2e16de11070b581c00858a41d442c51668e162830c90b0e5d00856e4211c2b5016a2158a38050aca03c3855606e4429b8310e14d907470a6841aa85310c51429728ea6149107010a381061850c26d4427f874ae13e8594109dc59a084e89130c2690a68212f8388109680c6884ab24b142550372e1260d2c308ad4cea8453a615c2240122210e81b57086484818434a641c2102022e1052a121080081a883e0410541eb531aa0f34a229078e1c6983c4ac50c1e1955a60ef85a5307784c6283aa04e241d0862a60e74222307140510837e2204c1b38562a0d450801069e4122833a415641990118e0cd49ad7065809ec83241114c18a0b5820c3a581306184c8283040695c1645638a0ae43291053c4980829ab274c149167b20a18c78305050294827c2126413b5428609bc899304c428c4825c21914127082a208fc82030445044b821b2415c10c96726081807c1041160cc82012610c0e90708e072052c10366104381a32680c0d1c60b20670c119031118618180960440bf00a92054c021302881503),(96,33,0x8b112cd0c58418fb22bcc202115e81da28aed06a1455d9348e2a5a8425152c0c6a8a97210945460a4a62a082b1514e4084c8a6e8e604535107a229aca29314a419e38a4c14d24515924a2289c8147143d44a18a1b0e80c505034062788892313c0596a89ce812444e886492271c32c11335026a898c30c8c4c6a0e2225dad8c112ec5168896f4094c4b51b0062570865112b82dc1895642c5449d8080e24da058512345c408908827444831219223b0ab1511b5601488d524e0c463284a6231058911170018b889f0655c44f20ca62260c5d9110e5521888926a5c43b8162a21d8082710f2429388602284c41fa162220741097101410a187faa21443fa0370a1f3013530f9805c887c642d4c3e200d8e1e0906590ef4054b877d2ef143b8853861daa30110eb88122873c2170439d583061c8c92130e39480286df0c30c367027261b2621230d860d4186b5a849c35210b8a1a3218850cd310138663068543275338a193088c10c8a09eb863c0ac8c31208aa2185c13550c14616486090cb442fa8404a17d483030bac2cc8),(96,33,0x90992230c84a18626423085d921051c609078a849483c125924178c22920a41d4890544245481d0102a406a2887202c588a90042aa047e88330e3ee013c51f3805a18f8104f0c7b3952463c8a91951e3c84288f1c1422478b8542e3c4839931e0e82a18ef50aa4c7750b6a23b2807151d3948eb8e8e02c9c7454312a398813171cc00d0a8e518e34c70418326380ab0051be442148df0115046f410c42378833811bbd6c688dcb4211c6e41220e36a4b1511b1558648d8d0ea0c6bd1132a35dc92891ab21c4a8d5124f146a841246350493071a7518498d36a441468f1302e348251111a2c02aa8d1482654687051ae34289ad519f82d898cca8641465443302322c034318cd24218c668814c631040b2317412c918b643618c0eb472460615126301a4521180069688bea3280c5f31b5062f888bc517b102888bd7028145e71104e2f0406d9177442a28bb928b545da4110e2e9801d5172458808b9434d4c5c84720a2e38c09916e801c38b75269145af9540e2d5245d116a21d888b3a8161c593145862c9285d516405144),(96,33,0x950a3244ca81202925402d9c329e682a294d604f0ca6990f225320b0d9298914c094b54084ca540424e528a0911294a1da3948ca245ca3f9243251f0dbc128e8102894704080ca2e189325168098128a84408944c4191ca268648a51148393287a01a9943c24f54a1d0778650da89c5282c19ca940e80414a0809726502c8513280944e193f221b449e4186924f005209275e45aa93a601d249c5166064e2c19d526e8556b935e314849a91a0a24d2010c92675006b931f2425498e50a2e4c6c3955262e05e0931224a24975550064bb1001725c8426b92d70ef5c967077a24b389257259118a392c522f0495f9372a4abc8305255001e192a70cc64951c63064a24bb8524b461ac924a4095c92218a06490c9291247c40c4923f0432491b0268e48e03193243e454b91f82294c8f01448e46e50a052361488b91a811f0c8cd8443246589bc32302196b917a347648b80628e45b0b15522d9024a916c1030c8b4841864578984522ae080b91550e1048a25838645142b95222c046a90e124554870453a242785159213c0da8),(96,33,0x9aba2cd24d5c0428a6adc9bc5355c088c9aad08814d52163ae69680b03349843e39a480094cd2400f9268b830d3344a43629a1a10e04d06184866828412133f421e199ee0a88ccf681486673909553360840a999b0eb0ccb00272e64f83383325b028b992c30f64c851144a63e88a4531c8486398dc0851cc6e151ae63608391319d688898cd0e30cc5fc0b2e62fa0017317e188198a220c84c4a860a2623c058730de5ca19854a175cc274100e6108b181305c15c1982480754c0c4530e6054071730186268980aa1164bf8106465f794a432fa054a097ca21144be31018e5e80a8072f0d1009977f06f54bb3055a65d9248032e78046297342c324b99152025c8898472e484c2b97028c604b79c20b25bb507572dd4002b96e100c1cb6c9052a5b3082192d700d6a96b612244b4ea0a2e5a38c9412cd420c8963f880a4b1ba082e589a31552c4a0341962206e04b1018e8257bad9012bd2098a95c216044ad78642e56a020472b296c20958c01924ab4177265540c7c32a9a11c0953ab610ca978152a547d07472a3428cc),(96,33,0xa07741855039a062a81023103403a5929a01ca221cffb916a27fba28c33fe251619fbc8c724fde946a67ed230c93f464ce89f9500b1cfb84b2027da818053eb461819f54a150cfa01162e7c98d2593e3e106b9f1e8c224f8b90c8e7c2842d33df50ce09ef68a654f77110aa7bc433413dcc29289eb724924f4b1070e7a3208d33cd414aa9e650ef14f2c8084e791ca2833c7e85899e342c45cf18a0ca6781e01473bde41249defa0094ee718332771418533b7259ab9da822c9ced208ea6767284473b1a112b9d872808ceb818e42756883933ab405029d472ed4cea113726750088453a2a59c39d1204424e890378a743838c53a104cc39cfb4181ce739340a738c319339c215609cc60281ce591758672ac221539501d689ca411464e47423aa71f288d138e850ec9c6408744e2d8092e71288653389019289c3682614e01a08826ff4878537c600439bc920944ddf410266ee5035736fe54eb9b6a24624db4961326d341209367d2ca09b302191cd858670a6c14b1d3360259cb9afd0cd64d6640b126b34839535754822),(96,33,0xa5f0a435d2efc620e975c21d34b90026ca5b20cc152d987422967882c54b0514e3a574344452ba5638295c851514acc4324a55a24f152a3562aa952089214a8405eaa53f0431529b10e06949ac9934a200989a504b260d27b147b293ca85c949d1100ba4e200e452675220e9342852349a241c0a4cb418252689160a92d2b011494510c8a49c0164d23928ea291bc285748de0123a46a8c75d231827a69070314947f942c2a3f520b4d1f800e4e8f7818c54761184aa3b041c151d0442528e7a58c346e45182a3680845519da04068cc0b2c1466019cca3260c14518d9332e8c5a8857461019c4a30430f4d17f8422e8be0b3c545f00d8ba2cf0c61d15f180b28ad80a5345541c81a2a028f05147808468a188b13450c418ba2840a95d13e4890688f28487446014e3a2142ca650fbc60a68798a84343ac1491a1d0415250e51a1928710ab2343881510a1a50ce0d0d0115a2863c05c342fd042aa16d20f450a6175aa85281a1742716490a13321a5d096872ae846898954230416ca0fa06f4d0580368282680983412f08aa),(96,33,0xabf408d5d5f61318eaf660547578860acabac0cb555d0c020eae64ab4557004283ab71a24855acd0b2eace0384556605984ab222e01d58e93502abb020c555b24580aaceaa70d558a040eaab420d3554a4123aa980a215549489a2aa5023d3551219aaaa854250553c294a6a9d4b11154ca4c43aa4f8a61d52459226a8ca08c7540c50c2aa002171d4fd9220ea790d8d353be19eba9ab4200d4d69150ea688c823533684a9a998149054c71360aa62c871752f14401a97814e4d4b8284a2a5b8a39552aa09cca94e0c3554980100aa4a2a1275250a4a8a9189634548aa108aa34d0915516c1ce1a89e2ce4d44012112a1e8d88150f86da9a85704c4542b827a2a0f8870950181923a7e6a809d3ed931269f7487834f7a1d43a7902e30d3b70628a9d6d0a134eac48caa74b0c7253a55138e9ca01bc34e511083a71d2c60d38c082a69c3945114df12c40a6eaa0495372a00aa9b2d0a514d8e45caa6ae9134d339066a299c01ac74cb418c1a64d00b5d3241804298e8b1114c5c5d49a62e042253165400e980845534bf95412),(96,33,0xb1e300b4d8eb10702c7250215638641a9b1c02cc158dc0b702c66a995763001881b17a08d0d8b90a626c570ab9562702391b10a4191587e90daec3f031c561dd6801b0ce8621d863493a2c2d00b95616083aab09e01e2584753002c230515360a20168b04124b458144a332c0a4b1436050a021b00c9140d7f603102bf9845035fbc43e0afd901a457e980e0ebf0005875f7c1d63afbd01d1d7d280682be4c32875f28812aaf890ad4d7bc48a46bdca39855ecc6269af500230d7a1a142abce211955e4e0368af1022a0578780f06bb5884895da85988ae9a8442574c034a2ba5ea1235d2a5d21ae6b21e5572f9660ab97009275cac414cae3d2ee0d71a18192b7bcb3995bd4518cadcd8645d6d80332eb6c250195b44058bad9f24d456cd14612b62943495af20184ad40511456a084326b4e019515a5444c9ad1e3170568a83722b410449959f20320acec26d5d670067a2b3401887599548aaacb01630d65503706b2901a9159106804ac600ae1562c0142eb13c81275844036aac169234d608c0a26b02885595810486b),(96,33,0xb72a2870db9542392dc9cb8576e4460e9b718b4145b7b8072adbb046d96dac2d88b6bc42815b5c4a012dada01196d5c00ccb6a42ea05b40009aad97028236cac0c21b648aa24db2297602d8e84bd16c7254abb61a26c0db0e9460ed862a9276bd21110b5dd2ca1dae6103aad6fa85c56b555089b5a740915abe9564ad5bd00476ac40d4ab5563250daa89542ed53432c36a62506bb4feb224da74916aed36883c3693643a0b49088485a455a032d1d001c7689c838cb44e0661da1d4538ad0c14119680245cbb3ff2c84d9fc1752ecfb03ac167d402abb3e1a248d9e585442cf208743675a5d42b3902eb4d9af1638ecd28b0d16688042ab3400894d99518b22cc6007416628484cb30aa425d98583522cc103045660059ccb2fcae30597c00232cbda984765ed62a9b2e908c6596c1372acb44908765900569b2c3a634d95911186ca9013c765144221b2869040d940092a6c9e0cbd164f14862b2732ae4593319586c974b3c164a21d81b2450ea5592197502c8ec8b21641340ebb1fa0e20d8fc1552ac7c00b5563de0cc1),(96,33,0xbc8228315e4010626f1f8045578ee03e2bc6d28a5de311b126f178c62178b828e8bc5821ca5e27810a6f0b01991783d5c42bc124001de0a9404ef03c862177fa140bbbc28c215de020c0aeec899c7775054cabba42a51ddd0915a2ee70935176f82529bb690850ddae5b186ed4c92077698046bbb4122f4dd9b10846ec48b255761462e9bade08545d6907782eafc9b5175704489baa4a2615d4f4a0b2ea56119774ab0210ba492235dd2202032e8d838417461022aba261414dd110378ee880881774425d2bba0b0cd25d0508da2e836082373fb08eab9bb24c15cd4431a6e5d03b5772bc1169b95e94765caa17306e43c865371e64290b8ea2af05c6c492a6e359015771982869b8c804f45c5b8002ee27c2bd1712e0924b87f24b65c3947206e1b4858770b65189b8162ac0dc0c18f02e04a9099701d146bb8080641dc0020492dfe850c36fdc65a8b7e09414dbe0861aedef404036f740ca9b7b83650dbdc56202de80d3016f2e4c81b78b0294dbc4501aede2432c96f041823b78528f45bac0308add2820556e850863),(96,33,0xc2f81110e178a0a830bc4911785d82328c2ca4185e161511270ad0b985855e100bc29f0e70e14a58a430a363953850028ecc25c2e11e12c9612707e02a4183dd104bc1d30eb1e0e7806ab0740b981838c1403c1c00194e0d0809af05a43951826a03c9c12e31906094164af047c0b4381fa03ebc0ec2e8060725730b0380525981941481c0c14154605c0a73302e05b4381491884c09b009460451312701e0934180c45dc1c05f8615602d0062701050649803004e0c00f21ca600087426fff82b477f79024bbfb92aa55fdb18782fecad9437f5060e0bf84284a5fc110a4efe004a117ee46068bf7026055fb652212fce902477e4611cabf1c0c605f721008afb08c1d97d6e022bbea2a6615f4c1404ef9c210877ccd62c9be3a2055df0e18a92f848a0d97be30ca8bdeb2c045ef6831a2f770a9037bba5483bdda2635deca10792f632b8457af56229bd790c565eaa55026f4b492c77a2841c1bd112644de7517002f3a48a5579c20d01bce10e74de65851a6f3208583797e15c3bcb22a515e4d1322af25e0923792a5d60),(96,33,0xc884a036643f1150721e83945907e0ca8c83c28b1641e1223320c4305590381d6bc7f501b4e3f6480471f8018178fac15c8c79a8e10e3c3031071db81a538ed6808bc764405163b19528f1d701a438e9c08ecc73e3254e39b806071c9885178e0d44cbc706149263721628f1b94a3898dc142abc6cc2ab46362160af1af031978d0a4dcbc666807163250678b1928b3898c7e43aac6362161e31356027188c8a918c3861c0c60c0e2162ff5500f17f8a9c18bf01490c5f011b4e2eb95387166438118b1a1900c5910605e2c5280a7162c19138afe1463c5758445e2aa1938715309b438a94056bc5332cb2628e5b003141a19d389f1208cc4ec0ab5e272134231388a8d189bd080cc4c616e4e2589772312108b8788f8a224c4625250e21b5120f10143305880a4592c3f851c0e1fb10a930fa10a138795182ac3cb0af161de4502b0e3c98d786fd2c48c3708061e1ad0104b0d3010c586911428c33e9434e19d8242f0ced0309866a1492c3322c726196431ab0c9c1b17863885aac31236c06183292830c003bc785f0028b),(96,33,0xce5101e6672418787390483239c7c144bce3b2c7666fb00e47376c2a059b624c8acdad24d4e6d3132af366046219b0a09a8cd7c218266b118a27352e04299a74280ccd3326a56699a060f34b081279a390844cd010c70e6791512b33d0284599e841cbcce002d4e6670220b32e481579951406acc9806d1e646865333188469998c80468cc592611e61d0a7a330d83991985f10c3cc2c8865e6085338f3028181598105502cbce3150e5e34b2072eb4bb079718100ccb8aa06665bf9368f2de019d796ed02accb4416b4e59c4084b2ca82bd1963a11c3cb008c44657f907232bf8854795cc6591cad98c64e5469708f2a0c299794fc1921ca7aaa4865349458f290c2a23947c5069ca3b28b4e5170570327a1405993a560ecc9b211c664d7035af26a8825593460388c9865210e4bfc122725f8325792f54844c9790ef564b600e2725aa010792d02d00c95b8e71e49e146ab246a3883923649acc90b2120e4824232f23c9065591e40c4bc8f2a201e46a108b323250853917944c3c8b89050e44f48043226c8ac5911c5962),(96,33,0xd4bb2cd4ea5c0a13352b60993a95142ccd4a428656a381712b51b0cb03a89520acd42f08c46a0f8778f50590551a82045c1d3e58c3669f1965ab4f110a51a73c51e4d37a24d569be0144f4d583319a6ab00cbd33b20e5e99a1262b4cd433c7a62a4d62d2f4886069711178f4b950445a5b48409d2d8ae01e96690aa74b1c1055a58068a4d2a42e70694f90e474a380651a5224da0d27f0149e93b1172b49b4b255a4ca01e3d2628111e930110a34952d0c1a499108cd24030f4691f2068b4878a951a4241582d1f69224e8f71a623478c87c9a3ad6011d1d40a50e8e8916474710a851a3824493d1aaa26568d1852a746648681a31e18e0d1728145e8910348f441c18c1a1bc6ca9d0d250c0e8470b4834240ab41a11a1091d0850481e81115107405847919ff06d40cfc12af167da831873eb483c59f4844c8cfa0164467d01758f3e1823c39f0d4043cf5e08e1e7ab80c933d4028259e640288cf22a045e785837873bd058539dc25d20ceda9074676500a0f3aec83d99d6a1d40ceb02854672e077073950b8939ca4298c),(96,33,0xdbf0a0716dee143136f64bb95b78619c9dba628516dcba028f6df239d5b6aa430adb2e02a0ed94006b36bf430d5b5ca450bdad906606d66845076ad80b11b54c1462da9e2ef06d3b8708769828007b4a46dc9da300ed0ed14012a368120513b3f0190cd9f90284eced0a20767328195b38849e1d9730a55ecb818b936592a997b2aa1590d94d04766ca403783650e0423b280a2acd9342a606c8fd538f64141145b1ff0281d8fe2621ec771a11363781351b1b51cebd8d304e56c661b10763243019b16c018cd8b040c66c4d0720f62310047b06a10abd81c86006c07931a360161017afcc450ad7a0a6116bca0160b5d840417aec44360d73c22446b9d461335caca241ae10a009d6f68600eb790524b5bd087d7add042a8d6cb20966b611648f5a802391acfe01e8d6740a24eb39064ab59c88325acad04a9d64a11306b269504758f884d5ac7d6881d63a36706b154b3a358250107aba002ebd5a00ee06acf8600f55c42285aab211aad55424b16aa55328f54f430d3aa5e5922d51f24f56a859150b533a5043a99014e8),(96,33,0xe2292889f1040078387c8cb01c3bc54e3e1da0211f0d140b3386209813c30c59e1e17e30867098836a384b0c1d1c2561908e1122eb470888130783f90649c1e4850be0ef0491f05a5632b82604a91c1265c2ae08706d4f03f0618781dad0c3c0b043abe02632606ffe807937ff28189bfd964a9dfe320b46fed810477f50cb81bfa15c48dfbf20f1efd3866037e142a15bef96061df7830e0efad166337d6028c7be9c506adf1a11746f8b9044f7c32b053bded0ca1deca2cb5ef56543877a804b51bd2e556ade998174ef43907ab79ec9b45bcea0ce9de6801f66f2b280a3790a38c7bc5e0d21de2c01f16f13410a77862b0d1bc2828a1de070cb56ef39058f77a40923bbb215c8ddc8a4756ee0d104b768ab095bb492c49dd9eb660eecb9472775dc0893baee50c1dd6d214a6ea49732b75125103ba7e0cc2dd3e2170ee958062f73f94759b9c84c41dce011626e700b7a373703089b92502c9dc800130ee3c863a371d43893b8d423e0dc6942d4ee2f9448f717c2b81b8b429a9dc3402c86e168562370514313b805142a),(96,33,0xe9322195f49111583a4701189d21c6529e8fe28757479c33a7a3aa1187d17c1508e8b64284745c48323a28c07d9d1424303e88e2275743c84603a1849259d0381441e8062650f3fd4502f9f82d089cfa86ca8e7b38855f3b4408b39be41057cdb249c4e6d324f673680720b9b1a5851cd3c6284e6990ac17345c43879a280743cd006820e67a01d5f32596683990c8b13cc44202ce606924872fb1672397308595cb7003c8e5a78a51f2cf0024b960040d3cae44569e5548205f2998530794820115ca2e582ae516ae00f28214287939228d5c99c5081e4d00201f25f136a793021903c9306964e49026b5f2450068392300ac7c8e41da0e468a641722c0160f90e859d1c85e822ae431a04a72120638790348705c80a0d00e3fe0670f2000670b8fb2d119c7985513e3ac083671c2167a78dcac821c6e25109e36406f571af90b278d44b119c6a04d49e34b0c827195173878c983a97c61c232ce2fb01a571604a1938ac8a245c5591869e2980e85f14a827ab8a283185c5121823e2642645f123815a3891884d9c4646029),(96,33,0xf0aa864078528150bc22c3911e07021c1f02ba208f802422abbf925193df9811a0efc3810977da462a7bec83019df202da0ef8ea830f7c28612bbd6403d5de8059caef308c70f78f1552fbbfc90c7ddd522eceee90e90f76f8322bbb1618d3dd8882aaeebe2684f75548007b852a953dc1029e9ee00316676fc16793b742b099db851028edc006c0f6e05608bb688a351db095c82ed7a2e8176b348887b58c3b83dabd4c02ed5d0c41f6ab85483b5204981da4a558bed152849767750b2fb3aad883d9ae0de2ecd38170f65809443b2acb9d5d94845a2ec9a3426763f86723b1b8d8d1d8e01ca3ec640a85761f80e83b0a09a17d8502189ec24a209f5eb21223af5d0249d7a5224cebac51c475c621287ae242241d70005cbeb7002e075b594633acec0699d64a15eaeb1e8a11f58a80e07abea3045d5f2812beaf03610f571288b3ab8205c7d598580cea7c01b0752785287a9204243d4350013ea168614f4ff97787a7ee2993d3ea18a1e9e6012674ef13023a7700659d34700ebe992a125f4af80a07a548c723d2a06881),(96,33,0xf7758055fbb255227dd22b043ee610c23f72d2625fb911428fdc100457edf800aaf6ee8071fb6b144b3db1c2023ed508304f6968a50fb4800c87da228855ecc00292f6600174fb1609243d8310511ec10a5a0f606ac51faff90707d7d02185eb982580f5c630927ae00b207d5e4b097ead4a024f56728a17aac5028fd502a907ea6e59e3f52e50567a9744213d4a62907ea4021e0f51c8c667a7b1a693d3c43b97e99a432bf4c226d07a5a10aafd29c3045e93c15a0f4734141fa2d18f33d162c1c9e88c5d83f42521d17a0b8222fcf225189e7544111f3a7046679d31b223ce7c0387e7201969f380881679ba41383cd9a2199e6d02029f364867579aea0e0fcce0d189e6640c28f30c2a41798647383cc1c0a47e5dc04c8f2e28c60f96b0b083cb483313e5650c83f2682131793105187c952c513e4912c20f23324d0f91a0352fc8a50b43e3e80384f1cc2c90f8e090733c6ecb115e348094cf186240678ae85227c4e0c183e2686461f13228557899460afc4448a81e2105cc9f10488767871a0aafc3800a25e17f4493),(96,34,0x8016866120036580b8004541a5ffc020ac7fecc3125ff3f0c097fb85b3a1fed1480c7f93834a1fe3a0d607f72a1209fd5460e47f520578dfd3402c47f3c815a9fcac1ce37f1591701fc24154a7ef691685fbaa1c8b7eda402b1faf6458b7eb9553adfae281287eac06221fa90288c7e8885425f9ab54cb7e64814a1f986052a7e584220df92443637e3c1b0a1f8dc14017e13a1201f8421ca27e0d4202df83011c17e079060df81643e27dfa017adf7b900927dde8742df76e19a87dd528a91f6f148647da593089f6710c217d9140131f6412c897d8f80645f5f5446a7d7e18d11f5b54c487d55a1485f54120e07d4650925f4cd288c7d2c81581f4865d0b7d1821225f44a508b7d1013205f3ea18607cf30a6b1f3a242817ce6140b1f38e5ceb7cdb05641f34241a27cc610eb1f30c05a27cb190429f2c718a87cb290b85f2bd20697cab28631f2761d607c9dc0251f25a4d0a7c91a102df1f54cc07c7c14305f1f054017c70141a1f16e412b7c435402df0f168e87c3614731f09405c37c151a285efb0a0a47bde40b89ef5850617bc046325eefc4429),(96,34,0x83e8062a20fa060a183d4844860f32586883c19578e0f0281aa83b84330e0ed655c283ac461060eae554b83968462e0e38458a837d90fae0deb54138376906ae0db41162834f045b20d2443898335045aa0cc6112a8328a0a2a0c11586b82e9062a60b94049082e5206b20b480d0282c61b3060add441282a64530a0a9302c18292090460a2b0cc8825650ba6094402e282451618208fe094c823c8308a08e86211823a9468608d84441822f1439208ab14e382278652a083402ca820b027aa081a556181da92692075810aa81ce531a20734208c81cc803ae07010c4181ac0112e0696580c81a2108aa068008a28199094460660282c81988012e065100cc818fd084e06210282815a10e8205461da1814c962ae05241c68813d1502204a4a5898129543b2049e5d82810f9670603f008ac80f89640a03b8446a80ea563ae0395682080cb1464603296c8880c10920602e140cb80b48548a02a42590809b18cb20230630c80851962601c4112b806e834a60190a1ac80618142201801ca1805a9352201281d298034960a600b0418480190332600545d62),(96,34,0x875fc104e1d74140a8755183861d4014e18745816461cd500ab872d856261c9d608987149064e1c4259448707944421c10140b86ff9612a1be9622186ea1b5861b9c23c186e6807a61b8414ca86e19672a1b4c512986d00124a1ae4444a86b4926aa1ab040ec86a69740e1a8815238692843061a446920868f856a21a1e080c867e2162219d842ea866a580a6198e558886605018e195d2411865346292194d68a4862cc630e189054c386218118e180e5c8a860290c8617fc1d0985fd4632e17dd08ab85f41048a173d182185cb4222e16dc40aa85ae5a0b2168168a1859613326164c18e88586c432e160b0cca857a0502215de48eb856a4238e159858a085554730e15401d8a8549520ae14ec2de985368025214d819ac85241678e146564618512c61aa143c43c885058752e13c645e884f09638e13a2598c84e457302137c45e884d5163a6133c1c4384cb03422125c45a984804520611f91c8a84745618211ce042b847358b86118a5923845f97022114420e08452a0692113e1c2284429668a10ac446283fa440aa0fea822b83f78640a0fc44193),(96,34,0x8c5e013ae316b14cb8c3f0822630c61ca08c1718726305ca4098c06461b2300d58818c01836aa2f9445828bb8086322eda4cc88bb18068a2eb4620c8b93865a62e3e4c0b8b8fa0a222de410ca8b75111a22d4122288b4f845862d4144ea8b45141122ce805e28b308558e2cb451a08b1b0a5322c30546a8b04141ae2b7b40928abc472ae2af11c018aa8017a22a7451a18a95071262a160d828a821718a29fa59c88a7c08fa229c144298a67a042e291958cb8a431662a28cd6c298a1bc332e285f0c0b8a0cc628e27ee058089e98628e27a2554289c51568e26a45821899d962a6263401c1897ac21ae25e1146389531564e251c652089391762a24a95c6a88fc8268623be592b88e44a1b2234649e188cb29426231a554388b258326228d14a888928544a216c4c608858296a62143188b88424212e20c80c4a881e861b2204815e98811077ae1ff96c6987fb0a3261fa40ca387dec61a21f4010eb87cb8568a1f1e05e987b9946a21ec0612c87ab00f861e9c5dcb87a34032a1e54502b878f00eb21e081c4887815b2261ded5094877980f921d8001cc),(96,34,0x908d9362a41ea4ce39077c332641e344cb90741552641cd242890541670640f200c3903448ab240d3421190348360240c0112c90281178240812cc890168522e40165dc39002822323fe21c2b8ff4a100e3fa30c2b8fdb0a5923e8245c18f900038a3e1c18c48f7f154263e0255498f80c302a3df650a98f79081a23dd164098f6f1a7863d8454898f448578e3cf411a98f301328e3ca4192c8f1b10a063c48482c8f0d1020e3c32480c8ef74512a3bdc4c898ee98158a3b940cea8ed0422923b2924688ec68528e3ad245138eb15732a3a8021c88e994238a3a50600c8e834a2a639be45418e3c906b2387102ec8e0e8360e38180d098dfd00e8a376e43028dcd9752a370c42cc8d9e490a6366158e38d8710e8e35ec41648d770352635d910128d75914a235ce81a98d74c62b235c811228d6f50bb235a601eb8d475a2b2351c194c8d4218ca634d820e88d282162e341502a48cfd0548a33b455488ce9050a633711c618cc510f06330e51048cb280b8e32b60cc88caa90fa6327e55128c9c420b232081ca08c7e4702e31e86d888c6f9750e31c054aa),(96,34,0x96698300259844312965981386595255c096251978258581d4a960a8622657dd4c2895f743102571248cb95c24622e56ca03ac95ac4628a55a24142955f4700254d6426b95199420e54591862951010e2a542a14c395095708254190c0294fb9360e53c0248994d11550a52f520cc94b91872252c4142b94af942ae529d6cc9949c088825268156294831702652064d499460163125174418a945a90e32514d042b94549504a514051a2943b4219250ea594a94318460a504c04aa94161a4925016444393f3589264fc469a893f110faa4f6804ea93c8057824d9204239358073a24d2f0cc3934a551864d290ce893485622a4d0451839328837a64ca0154b932490da24c625ce892d4935aa4b5148ab92c9017824b09641192b3906824a681c699291073aa4a1c512192888213249e02081925b1861249310ca9923ac12a648d718e3922c58b06487a40e3921a50a4a474e0c2391d2c732e46b609e391a99168e468d6041918b5420e460868e4916b580864540502a9148031264422041391039560a44081c2b90fb10ea243be549290e351226435564e1),(96,34,0x9b6190a0e6d09480b9b3a08b226c791c809b138702e6c461ca99b0f042926b7a45109ad7075a66b6245209ac4847126b080cc19ab7070a66ac968849aac1044a6aad68c49a9f088926a7554aa9a9c060866a650c229a9a460a26a3815929a8b952066a1d62949a6004632695244819a4a9202e69180c899a424708268380d629a0c015866811582c99f69340e6736484c99be530a666ca082c99ad162326692110499a0d430e65fb58e3997b204a265d85ce999649178e651948e4992b9358264465d8b99020672663e2188a98f21532663c21c8998de817026341108998ae214ae62b05c68986f503ae61c35410985187626613c5c2298410078a60f645eb9839086b260e0004c9824a0c2e60811c4a98199472260205d2b97f78448a5fa10ce197a3117025e7c550a979f847aa5e786381979718d925e410c62976c480865d9e05109760a14aa5cde4d80971c181a65c4c58839713d32a65c485448970c906525c27084b96fe124aa5bf9202c96c8196825afe4c2996b308d925ab9204996a3531065a6055c89694066a65a1042cb967c1760a59be1d2a),(96,34,0xa07c551ae81d61ce2a076845a681bd1ce1a0551350280f05180a02700792809461a9a025976ae807c5ccaa01d161ae804044aaa00e075267fcc11289feec10427f5201c89f98089a27e4058a99f8c834227e1e08ac9f80016267de918039f71047a27d6d14689f4a5332a7c9a434c9f1b8632a7bf11c6b9eed453aa7b5b04e19ecf80f2e7b3c18a19ec01262e7b0044ab9eb98504a7ad24cc19e7d431a279b659849e608072e795c22449e4e931827892096c9e22d1306780459c39df308286779e49ab9dca543aa76d859899db10762e768a05489d8912626754a04699d2f0420a749118239d1c093a27465086b9d1990f0e745508cc9d0b8158674280da99d020069273fc556a9cfe1502a73f011a39cf5865b2738d18899cce53286731610499cbd174a672e643849cab1a792726a4dab9c7d1a21271ee55409c58513ae7158144a9c53003ae71145d209c408420e70f063249c310760670c400a39c2e04642708043e89c18023aa702924109c08923326ff255939bf30a3a66fc31cc39bdb195266f5a01229bbf012266ed15c419b9d842266e19024c),(96,34,0xa5f21358296d018e9a5ae452a696985c02a59020eb296240304a5844630e95f16821a569c61ae959a5962a55520a2a95391ccba54650a5294ce188ba519216ae94081868a4f1c32ae935e11a1a4d0866229322590ba4b89404292c4204ca49dc0b2691e95842a47210f86916e59eba45b932aa91540592a4489461290965cc8a4241158a904e5d88a4000662e8f9e05c2a3db562128f525908a3a61618e8e6051aca391520b28e3e812aa375020b28dd025e0a370194a28db40449a36c471028d760314a35a056228d085d09a30b032228c2254e3a2eb030268b841968a2cd802ae8b242161a2c5190268afa4249a2b91478a8aa924a8a2610208a892601c9a2318368288c245c8a221022aa885e8582a21200f068835106aa2031502e880348c3a1f71362287b25581a1e194326873c24a8a1c6842a686f65d62a180591a6857e1c6aa15200d32852f44e1a13a48aa684ae5889a1211320e84814c08a10d9653284064cc3a0fdd404283e5588ba0ef409b283b84364a0dfa0a92837518e3a0ce0b38683292861a0c028ca682ed5803a09420cae821e5da0),(96,34,0xabee9032eaf3120e9ab9a59086ae3823acab8a29006adf659e2ab7cc124eada9142bab6814192ad2e41e9ab47863aead084ce1ab3185486ac715c81ab1b93222ac4e0c83aaeb57186aaaf4210aa830072ea9f9082baa7a93686a9b60d09aa4f08e26a91f4291aa1917602a85468c1a9fe1a386a79e05e3a9e39652ea78e032aa9d756032a7124508a9ab90252a63e8500a98319222a5d2116aa96d08b92a5a558a0a9470098ea50c542aa942c22aea4f60c80a9339712ea4a91c83a925874a6a472588ba90a94226a40d58c9a8fb1424ea3c85869a8e7013a2a33c2ca1a8bea1602a2ea05c9a8b30348aa2a0106aa87e042b2a1f31493a8790544aa1a640eba85f4632aa16e5ce9a811d71aea00d506ba7fa0458e9f4c1d28a7c79030e9f0815a2a7c00338e9efa190aa7abc73a29e924d09a79d193269e6518e9a7789730e9da684a2a74d031229d128508a735453829ca021eca722103ae9c4659e8a6df846ae9b0a1d6ba6ae442a29aa44321a6970a3869a08086ca678144ae99892ca8a655821b299504d80a6514702a990058c3a603482a697ef1cc1),(96,34,0xb2d10258acb4102cbb2c492532ca3c25c0b254c31aac93a1090b2485a132c8a01cebb20b9738ec7ba5c6bb1df047aec74e4c61b1ab18ba2c69a4d61b19256126c5df5490b1530530ec52e1c6bb1478538ec4f31490b12a0430ec4a85563b111c20aec3f6182cb0ec00912c2f70290b0ba0b382c2d54cc9b0aa4500ec1f84c4bb07b072aec1e61483b0559140ec1385de2b04c18e12c04259ecb00800e8ebfa411aaafd24a3a6beed28a1afac97422be7245eaaf81076aabdec1488af7683386bda2858aaf5980592bd1d2c88af47087a2bce24d28af2d8524ebc7c428aaef4817aebba202a1aee608332baff48abae8f4a112b9b558c2ae5010ea6b9380d88ae420422eb90203aaae3d112a2b8e422acae15152aeb7f1504badda43282b75650e3ada45a306b62150c9ad695a1b2b5a01dcbad6797586b5791cc1ad1a4328eb42e0ce3ad091158eb3fc10abacfc966a2b3d54c69ace794606b38411a2acbc8332eb2c285a2acaf91446b2354c09ac8c977a6b22444a3ac82d23aeb1dd4c81ac74817a2b1bd58e8ac4494206b0f70c4aac3b9328eb0961592),(96,34,0xb96145126e57608e2b95a423b2e52704c1b93ec3226e43d1883b90f4218ae43920c1b90d17686e2fe0540b8b3855a6e2ae10e1b891c3386e2245deab870832aae1a855e2b8621438ae136144bb84c07422e10e0549b81895726dfc4108cb7e595706df725d4bb7cca12aadeff486bb7a8c4252dea2104bb78d93422ddd14c49b76b122b2dd9a4449b7658612edd9003cbb72ac20aadc994cc8b722d20aedc1c45abb6f7156aadb9c03c0b6e2047b2db2d4023b6bf085b2dace0c69b693c522ed972582cb63ac7326d8e11c29b62007026d8080922b5f38112ed72043c9b5bf18d86d6dc4583b5b700c8ed6b46380b58600726d55255a8b546010aed49308e3b5200064ad4721de1b51c96602d46122ccb517573aad4171413b50541122d3db1010b4eb912aed3464344b4ba03022d2a421ccb44246032d1040da1b43a4528ed0385de8b3d59510ecf2e0d62b3ba1152acec055a8b3a784252ce3d0c2bb38e9020ecdda0d89b3768102ecdac1d6ab3559464ecd5610a3b34fc3222ccc059abb3249732ecc2022ecb2f40b3a6cbae198ab2e15702ecb810449),(96,34,0xc09a09287025202cbc07a80aaf013c1889c03f173a300ba19cac01948b06ffac6c20bfcf0448efe982449bfa1041a2fe4540e4bf6f85506fdb52289bf68a0a8efd2a180bbf429768efcc44ca8bf2ad13a6fbe50c63bed9461a2fad0188cbead9338af9fd1ca0be7c002aef9f0694cbe751718ef9a065a9be6193722f94a50cbbe4d81722f9364581be3f177a6f8cc014cbdf81742af70c00c3bdc05108ef6ea0391bd8e93726f6020d2abd6a58006f5a85c29bd6554312f5081509bd2714706f45b0492bcfd162a2f3ab1c0bbcd5954aef32c096cbccc01122f2ea5ce1bca5071aef27f4294bc9b9358ef25d1882bc9740a2af2544313bc5e1732ef0aa0c88bc1c974aaf00a1c4bbbd518c12ef4c2c69bbcd977aaeedf02abbbb40712eee690cc9bb6b0418eedaf008bbb648368aec6d2ce1bb09043b2ebf90ce2bae75518eeb7801a2bad685682eb182289bab8195a6ea5a0c6bba8f166a6ea181c28ba7b08192e9ce0d88ba70045a2e9a655a0ba668342ee88a0283ba1790b2ee7e243a4b9f380faae7a0112ab9ded43aee7795cc9b9d59658ee7445528),(96,34,0xc8795618b21d843ccc86e8258b213e19e1c83f9542720d14492c83400713202922c9c8080a3071f5a10e3c7c9c23af1e301092c77f1352f1de06401c76e9428f1d9869c9c75e08f931d4a1449c72d90b8f1caa4390c725047331c0e01e1c6f39462f1b8f0c68c6d7d124b1b4b0294c6c7c70af1af548a4c6a600cab1a411c43c6870064319b864a8c639171a718b25c0bc6224022f177d28c1c5b81469316c44222c5a00899316051cc9c5771068b153e036bc544533a714c822c1c52c0853313f41521c4fc41307133e4190c4cd84493133010e4c4c5933a7123e55cbc46e10e4b11ac516bc45f18f931144a428c452815a7110c696cc43956223104205e2c4020020f0f4a5124c390550ab0dfd04e1c34fc13a70d212481c33c088b30cce1868c318972ab0c5e182bc2e4290230b425c28c2cd4208f0b061092c29dd524f09cc2228c23750b2b08c4226cc2309578708b35012c20c483b3076e496bc1b0c738706ac11a4c14b972af04ee4469c1304600b049d546ac1140859303e30292c0f184453039c10e2c0da40aab035a0d49c0d0117af02e850ab),(96,34,0xd16b441b3453402cbd13fa0eab44705d81d0fb5630f43c402c2d0e51362f4295048ad0a29524f410600e3d012431233f445c4bcfcb153ab3f064d2acfb7472ab3eb258ebcfa40562f3da65c89cf40083873cf65dc9cf29837273c7c43e9cf101748b3c1a5188ceff40a4b3bc259eacecb1742f3a7029a8ce59113af38de028bce3200a0b38a5108bcdfd5b3a737a644a9cde1c504336c600cbcdaf0420f3688686ccd621b183357958a4cd3118b0734cb4cabcd30145a734550c08cd000560733b15ce2ccd909683333a1c62cccb8372f330c05c9ccbb154af32ca41a4ccaf07023325d10c9cc5200b332fe81caacbe890a8f2f6044a9cbb4154232dd684a1cb670102f2d906d20cb5b18a232d111049cb0c5208f2c0814c8cb0018aa72c0104c8cae9920b32b5d20e1cacb0464b2b2040c3caa9815af2a9422c9ca9e5620f2a1c21c9ca5f4032f29634290ca2b28007282c6c61ca098312f272441a4c96b0471325910cabc9604420b25765869c9300928324741ce9c91a8468b23ae180ac8d50348323581ccac8d31232f22ad04eac8a55a387225e0d03),(96,34,0xdbcb4722f6ebe11c1db83083b36d8718eadb20936236c6851a9db1550aab6ba05c0bdab4195836ac95c2bdaac976276aaa51c1da7a8504f69e44382da2f08fb3682484a3da019522f67fb54ebd9f69602b67820dcad9c74928766cc19e9d9a7c712f64b64d0bd92b0932764320ca0d9071b583640a5da8d8b518e8762b81121d8ae17787623c1d88d88d8752761d144c9d8549070f612b44e3d8398020f60c102cad81f053af601c15cbd7ee045135ef158c1d7a75720f5e0c2329d764184135d5810ccd74a132235c505193d6bc9320f5a664d89d64c90f2f58d8296cd5f6932a356bc8583d555d238f54f95c0ad53c40393544c186cd50a0152753cd00aad4da1168f52b205aad47f462a3514a43c4d44a9138751081469d4285430b50654ce1d406190a74fd651c3d3dc10a874efe5144d3ab550a74e8a8481d39c152234e5a0c82d340463a34cbc582cd32e077a74cb645c3d31dc404b4b328523d2c69442b4a3a4563d2750742b49d40d89d268046a3490885a3d20a053ab48216441d20340baf47a851e1d1be5422f46e81c6ad1891730f45d90822),(96,34,0xe8210b783a04c1c2ae80f162af9fe06541e7f64b3079e3403cce77d4520f9d2e15ebe72fd32a39c2b42e3e6fe873af9b86488ce6da8328f9b3b0cc1e690532039a2644cbe66c934af9957086ae6551720b992c14e9e64a8572f98f859cbe6079338797fe4500e5e0c338f970062e1e5a9d0b0795a24d8be54e1702393ae05cbe4ce9360b92fb4ceae4b4954a792451092e48f9522791d4150be42f067b38ea425a9e3710732f8d2c448ae349845af8cc51c4be2f208f338bb820c9e2ec543338b561dcae288430a3894444e9e22043027874d54c9e183195a385d251c2e166c320f85301da8e1465730f84404d89e0e113307837c104ce08e875a7822a59e1e0810022f814e58ace04a1138f810a11c9e0389722380c4118be005093a77fa94ce0df7c817877d941064df3090a4b7cb80dc9df115524b7b641c0bdec143323799450c3de2e956277770a429dda54932376725d6add9c946af7660550bdd7f471ab75b2036add61488b3757c5c6adced8578773786548dcd114327733a00a3dcc50879372fa4c69dc8f1742371405da3dc30154ab6f425043),(96,34,0xf6bc56227da484483f67f8732fd9506360f5c51a327d5254ca0f513813afd44084abf50101427d3a605c1f4aa8632fd2788483f47519707d0f56429f412913afcfb845e9f3b4453afce7d5ca2f39d017a7ce512089f362111a7cd085429f2bb5332fcad61184f2648152fc8010412f1ed8150fc7ac286cf1af936a7c6b01489f1875438bc5f60cebf1709518fc5b8206cf16390e4bc5010c6bf13c94253c3d91068f0d41044fc2a61101f0978124fc25219e9f08a403afc2015c63f046c73abbf98408befe3817abbf0d1843efbb9164fbdb645e2eefd14333bbb5182cee9c90787ba5b18aaee5b09527b9565d28ee1e876a7b82010c9ee0310fb3b7f645e1eddd151a7b7346428edb690fb3b69d0cc1eda085207b6611863ed8394287b5d56401ed63422b3b4dd58e1ed0e4b287b3ad0c49ecc54128fb29f18e9ec9c54393b0e85181ec3690513b0b415e2ec25170a3aef55049eb7f80693addc6540eb2c1470fab05488ceaa3011a7a7c615c9e9de972a7a778148ae9cb1130fa6c02509e99447323a5c51ca3e8b80478ba21e436ae882c0a47a1b758c3),(96,35,0x83f1c811707c0113a20e942841c1bc818ec8374ab85506dfc63b20cc2ae24c196659aa832248b850620060b20b000e9541599048982af24993053a90faa0a2e8a44c13c05c8382632b801048a0462608fc1260c11a55c68821b8c89103b6851ae07428e2440e5411ac81bc28155034f4430a067b20e240ca524c181638a915024f4124a04438265c07052489809ac05d700e68348e01b48a45c02c45ca38038a29970059942420080a644c00be41c27fbe48a02ff4a814adfdf83664bfacc15637f4e23184fe651444dfcca2c64bf8c2832a7f1102a90fd9e42231fb388e343f5ac20c17eb185982fd5aa16adf9bf42c5bf32e42a17e4c02298fc98489b1f81a0ce5bf01643cc7e0303b12fbcd90eb1f77e8671beea858ac7dce493d6fb99a0cadf71988493ede611a07d98c0b56fafa96629f57e0a51bea7450eb7d4e63056fa8315621f4aa8a643e8b558417ca4a21c8f8838100df0b62ed13e14e050b7c234a396f83cc53a5f07506d5bdf5e05017bde251c2f7b401325ef4b2c853de0d5cc87bb88a158f76c153a5ee8a0271bdcd41dc97b8b68592f70345049edba86543db0442eb),(96,35,0x8ecc0bb411d968110e3afcae04c752c65e98e92621d31cd7170ae37d32af4c6f8004e98de9007851bca4322236d52870c6d795c4b8dae40b171b58933ae36280261c6ad51c698d44ab9431a55532a634702ec4467dc40cb8cf0ab0d319c44120e330a0e44c65e302eb8cbaca29519614422a329c0e45c653414488c71249c3184f0562630912a91c60b148ac8c10406211799d42522ef4a660c5d9a43128ba6c2103172e0702a2d8902e1c5adc54a98b59839151636a14062c0a8644c577644a18adbe852515b31738a2b66ac31c514b42128a0c82a93140f562b227dfa261c4f771090894f2095711fc1548623ba01e4c47785deb88af4b2d710ce56232211aae60c40f044cb881a039111032533ae20130151c40170ca387e0c85570f4d470261e742a75c3cdd5c8a8793838950ea69478e1ccc2e15436ec54c886c740a230d3508b321a4b06d1c33b21dc9865b8c9d10c9e1912619260865c31db4c6b8617618970bb84028a16968245c2c34848b8586401170aff8478e15e6861042b2a4de3853c485170a41a160614450a80c2874548384eccb3110962174a2118b4255c211514ab),(96,35,0x9f828b3173ef0142327d0882554f9e651809ef1041c93d758328a7ac926514f57041829e7ee29d73c25570a678192251ceba014839cf204bd3394b1702a724e9064ce42464699c52a2159388647126700522d4cdfa685039be9a40d936f28168e6ddc2e21cd83a51909aa1ca3293540857066a060e544d3b20ce299da001973387d13ae65ce1214ccb8e0d2b98e3d0a573189533a260e00cb64bc1c5ca096fc009472d7c4132e5af20241cb5d11c2a967c4aad72cdb5738258de8c464b17e11e995e34a8972b7d5322256cba465ca5b865c994ab0062928b3174aa512688754a18114929422849c3280c857a64e7908c949bd118ac93418a35726635432a4c2a3220c97bc18ac92cb229932576052ae4a882e75495085c899283c239724f6d424249cb2c70c936d04eb9256ad95124ac9160e490202a448f8c14c991ec4995323779328246db2ad0c8d965413918ee305522fc95286458742d54894958a890fe0479321fa8140e42b82c44c81f91ce3901e42b431fe5076a63ecd02a0c7d301ca98fa5238111e9d147a63d168261c795520e48f20221c51e38957ae3c4e8c764776b4ce8),(96,35,0xc5f24bac78bb8176a71744ae34e28b658cbc4372b9178784147af0ca38241e15c60583c2a94230383f0c130f0459a665e05280194c00ba09937f3ec128ef7fe0265ded6c148bbda4ca0977aa01432ef3650255dda1704e3bb29a391175149130ee9c601ca5d0245da8b9f3ab1537355172aae628b654dc5645189b861423c370adc524ae0ef2241dc0a61190b78e2b8516b41c12aed3322e54da62c508bb4374bbd76729951aece2328d259bb4558bb2a7609d765188164ec99d8e35d8fb811cbb022ab8115b73c632eb6658a55d6af248acacfbab88759f2c122eb36a01c9562ed5c6bac462b1d357758144eaea7aa0955c8c448bab3c4a341560e1722aaade2e44555b50cebaa940072153c09122ea750ac55d4c405589a907a395351e8a142ea1cc0ae4d41d15843a7e6631d74d0d512aa99868e14532945d89a63c4a3d34c5e193a696f82e5152a9d1ce8a545cba474a7940a8a94f108d25282454cba4d7ea12548441738e8f288271d199455c9a31c0091745f7877a68ae20255d0be45de3a13d50917423d80c4a83ec2ae5d04985daaa087409974080171ae7fd832344fe420581),(72,36,0xbc92d5ca8b5b395ca9ad6fd5ce99f2f2119493c555cab93b0358cb906315c888bb874ceb86e4451cb852415ce8851f055ab81a6d5c897f6d85cab7e73354927c70455eb7c6585ca87bd5e4deb77e4f58eb774455ce3770da048375832039275728518b755eb0ceb730de85a3729e65d6b7247204e3724061581711615ceb711345dab70ffe04a370f3e04c370d191ca86fed211eb6fd0851c96fa0603906f54a54a96f3ba03946e45601946d7e95ca36d7145ceb6d37750cb6d29814cb6cf4284a36c78242eb6c6e35cab6c23b14126b8ff42eb6b2fe048b6afc910ca6add85d8b6acae55a969b295ce16948651eb69472858368fb644e3685e8548b677cc1194672870c6b6725e8483671a15ca0670b55c80664e95caa6627d10a26592e5ca86586651e1656f45c8b651914ca864d211ce964cb91c8963f4411c963eb7041263de65563)],
  [(96,22,0xc02892e1828ba410ae1944b8509300906ba485ae0904c04982a0046b080d2a1264b04842c1248b04192c0044b01212c0444a8602260406a0400e60206981812804049821168184490a11641230904382488448848e24122890118240a048a125228044900912212448c01125026490191a40445844122012248050d1e0a067c41a1e1242706181a224470211d6062460a91180634604181290485012594060650584941096544191410685255114162452211501094402910e1021392110e14a43aa510a1598284918a2946304308a10b830091889044204820828441c211060446188110616341840e0410281040c0490161261105064410109040405101250208440aa11021048),(96,23,0xec2831d8551bb088b781114ee1489c8691390523722146e12129b84653549226c2144cc448d98151b40283660616cc020da0041330282649040c4028990211b18a64642046bca08582125af0a4b600264c02a89701512e0d205a04c1b41049702192d89325c1018ac4029608852b091a5604a4b012895a451ac100b5810a8a822255a411a9110b5210c6a9408948484aa0a60521428a804694861929001a4e0224a430013842c280203ce161099328d32610264323460644882111085222114234014c27e1090e82019e08833c1084782828f20911d0b0a3a1086791488e84509e025a3c10426c282ce08191c081a3810166c2028e05859b090b3812146c21c8d85721b0a623214a8640cc8d04119980322e0464),(96,24,0xe28146e09246de1494d660c5d61118d24547d08414d00047d094c2ca8416c61868c88016c81621c21146c20486be8246bc1446bb0647ba0114bc0514bc9846bc1618bc44a5bc9496b60516b80116b81848b20207b299c3b21092b48144b41510b24605ae2025b01842aa4044aa1a60aa5634aa8094ac8046a80805a60045a80094a810e8a71248a28944a22805a012409b06649684469c1a64960a6496909696aa449821149615129894449228649221169414929401468e18468e10989011449084449102448e14908b04448c10908ea2448d04648a15408a09468a44408612188691168829448216088418c28444448420458000148006148010127e20967e04147e02147e14127c04167a00167a91447c02167c1410768014761514768644),(96,26,0xa281196865889a225712840596a00601e7a95419d06116741425998165262548992c211a4c0a4788c51922010c088080161c196484961120e1887831504a0011907f04691ea10257a04711e219477884311dd00467685181ce05a47400611c019456f05905b650126d22919b415166c05101a8052468a21199c89466595519921430652a1198e92405f806517c81945f052197614c65e125917694405d856597411835bc41197005845a9a911661a425a0464962404658050e160520752a69114d18484fa15113b01604ea14513c81144d851093414054d289192f41c54c249092f04464b816192814b049103951e6029485459512044745069190e443843a04590c2807428551d081607408811d0016303f86310fe11603da6108ec85163b05190ea98483a08720e6144439a8118e4859639a8510e48546),(96,27,0xaec320f5d0a516b80ae4d6818c5abc1249548471ea70ad254659c2a88240b500501e9f342253a1145a7121854a8481e8f0314d1694c0a2812c9450591a8820a2506a8409f528853e1851a7a0b324ec04989c422513485912640c604c05534974220f21419a63e0462c7268488e2018f1b8865a334a4c45e85498a4aa8714c491a264aa2c4a54408812a8d0f2691e122523422464281d042d0286205f98c343e615c67d0882cf6d0915eb0ca13d411987a42260f0953a1e12402bae99447590c2ce816025ce4aa438a14e070c22c8dd04491b3228b36654c26bd2282d4a5919a12ab233e1a41640418cc80091d878b3230a94466188ac8c25111d8484e330808845fc030cbfc21917e42ca2f810b45e214c8b8a69016d0ac3ad619465a40c8eb490519658432ac286405602b24ab86015570803ab0100554829c8a9111914f28322924064),(96,28,0x898110587854108745a0985a514685310e9853426584820658440665822050582441c581a28e481729c781642057fe11e07f401257ee92487e220077e059e97da05347d650387d80a057c856297c811e97c21a437b814217ae55427ac108979aa0c6774aa4875c110375d04c774e9618743596973e11c87380a457261441722500771c150771d41c370a19e070215906f816256f215246f451946d445466d054486c506436c258e06c241166be00e56a251c06a41168695056468f08c168254b468044b467f406167e098767b1447672104767018a466c15c066921c764e964264e0945648090563728c5632104562e06386232843622090762218e0622509261a6944614464060809a460460445f010c55e409475d215885c229055c246165c045075bc15035ba01645b801245b809c55b6a9405a896445a8821459e14e559a91c3594416458e022558018c857a8614),(96,28,0xcb700c6cb301c9cb30246caa1447ca290c9c970048c900642c7001b4c6141c7c5c5964c5a90c1c58a946c5400c7c521187c3ea847c384105c2c5a45c1829c5c141489c0e9045c110646c105094c109047c0c19c4bfa1640bfc99c5bf811c2bee1134bdc1a07bc21a05bae1201baaaa40bac1660ba218a5b811443b7d19e1b760605b7414b8b6a15c3b665114b5c28c0b501642b322947b1e1643b1414c7b002907acc1203ac64534ac31947ab06041aac4114a8328e1a831643a764207a625409a624405a605434a591641a545144a465210a3a0607a389148a2815c4a210460a1a9a42a141188a110242a0291c0a0060439fa01c49be11c09bb44499b699c19ac55169985147952184794c462594214b493a0145934214592e86489180545914a145906214790216619025541900921890058c28e401478e158e98cd15c98ba49c48b700418b310498a2160589b2065),(96,29,0x87d0c41c3c0184a1ce09870e4864586614a1c330806218611930c12a4584e4a244261691e0f4a35306c55408230ada408154e2028a46900e421480324234014671dfecd08afe120457ed2083bf60110dfa4244afbc15897d68af23eb11851f38a08cf7d08417b72a483db40791ec889caf6282457ad4c613d4850a5e9c5306f4c45607a30c32bd01051de782c02f386065793a0a2bc78071de28084af0a50147770463bba100d1dc82106edc54147542b203a10a215cda8286e6a148773304f238f9851dc6cb288e3318e47152a20b8991985c14a088dd610876ec2b323761571db960486dca45e46da08a3b6aaa115b2821cad8e6a646c23022b612851dad44128d6616036b00072356c0505ab220d2d55004569e852334e01915a6c2930d284944694005a34894591a314380d1650b06870b24340161199d12c80ce004c766e4b22b351409599c4150cc914e16600c6332fca7159782086cba0245),(96,29,0x9fb2220cfd042967d422873e712479eb0cc2cf32171677434073ba11c69d615304e91085a73ab09339c11b49cc0c724e59421e7080cd338421e49b40c82cd9144e26bd028f34e210599c2303ccc98912660910b32b09659960082cca0841e608085330201079772a14cbb0470e5c424872de10a196624324b21405a580230d2aca1429530af44a72830a539509129c01c594a2a43ca4816d252201c928f00e09470220ca31445a51a82c328705e09422222c9f901164e4232d270964193303204940600e49e1093244944591d4d2348f066064712131230544291800d2489244624440ac321150e5904280c47a2031e3c08a0b1d218258e80a21c72a406238928311ba54188d98122c6c9011e368311319690c58c98330465010a2324087118818a88bb0c81c5a5091e2c22bd115e18e58ad0ae0c54c49062a0a12114a44148a6200a451910d2286148f13c10c88992823c4c908d222642c31040265),(96,29,0xc7394a2e35004d3178a92d8b805e1c5c04c362c82197134aad38990544c3680a3618925170a90c8585021a5c1e0252e09a011f04d22858220165c11004b6089690b03d2b8d8009143bfc0c10dfbc231afb142817d88096be20cb05ee8a902f28344b79408a4bbf48a05cda851ae49008b70e8445b7a2b225b68591edaa24876d110c9b512a605a4a871ed20897168b1648b4384e2da000816cd634916521481b1a343258c24312c5428076242194b112921d87429a2c2ca1135ed5249af450245730201eb9431d15bb0946ad84c6055e9690eae1028b55e19c2aa8285c54f902d2a74090f5324016a900c50d481484aa40a18551c54c8a8a0443d43a15169ea0c8b4ec4845a722a495374111e990aa894c01483a6014f0d2f9505a97e8c8f4a34147a500910d25aa50e92024d14886246a40aab2d21449268e92c914606945a2e0aca50f06806879232d42e2869a0f10705071051682933813fa5494),(96,29,0xe930d23f470141fa36a1d3d0614c3e803122f40055939eca8d1cf68196e682243f2b11427958c289ca11168e43282470dc13278640c4bc2c5242e105520f0800697824ab31c0c50c0e000a04efd118d37d609c1bc50260dda02706e9858a372e52cbb8e15a1dbd0cb2ede054276bc4171b5c10c1dac91346d5423a3680914bb3a1085d9d15236ce50117635128bb049249d800412ebf944c35d6898baea4565d6f308b6b7958535be508fad860e8d680b1c6ae9201f55a8293aa85214d4c0a30ea501907520ac83a8020e4d3f48cc691289034702103a325098d192c24e8b8a527459548da244594d110ce3689054d3440330fa1a8492d064223e7e451873e054c99ce04c8cd430e4e6804907336118798e9041cc1152165ac11a72c12b3195f1164cad5063e57044e32a8298b95458a5ca40d146512491726c09d392a0a25c910854e450a21f220c3818fe91c4c7f0321e3f0065b1f6038d8f305c7),(96,30,0x8bc1441e2f068408b92611e2d128e88ab940d22ac44428ab046e2285084589e8452225c20c789215312242464588f06216238148588d163a22264244887443a221015c7884055221f6092587cc23161ec60c787a184d21c705478681a79219c01c685c1091616c99c48502151e13c5a4184d847a213228608472472610811c583e868860d856168218891e065016480b4411e01a90437ffa5125ff0a8c57f801061fdc55497f316301fc606187f01211dfb209c77ea95841fa692477e9062a5f9e15417e202215f7e56427de20711f6a62187d681591f2f60697c712915f1899c27bf84985efa51457bd15849ee668c87b8c231dee020857a201921e74451479325325e4420e878d91119e3488c778941921e2490c778682611e145438784045a5e0e08c478196519de611c97792451dde2521677725305dd4994077096191dba296876d94905d7e551475d98049d6405e07588151dd560a0775146905d43186974e14525d361065),(96,30,0xa43025968f30247a3a852a68e44647a36843868d54965a269698289a21c6a23d151e88a54c6a201421687615e0a198632685c50e0a05118268040985a01059a27f894c89fba23167d618889f6501967c718419de1411676450c49d6949027580a659d48121672e49659c81171271e58619c3854166df01449b42a71e6d045e19b1981026b905e19ad2a7126acaa429a31031667c5a4699d9565a67854989879610e61a944197d846a25f508c497b0a9265eb4945973c59865be294096e281065a29145965c690e59041c49640a1025625445953aa51e54e424794dd092652518e993f0a9224f66a47939c49a24ce4096930054624bb484992b1870e482444991ba8102470454491b945a246a21289179650e45e14c89162490e440106190a9811a40d48458fa857923e650a98f3920963b894c58ed1251a3a428428e8aa10e3a110e48dc4251234e54258d38a30e34c05288d21191233406038c82430232140c38c6181862fb2147),(96,30,0xc312850f0be5029c258079306f1146c104030f03054c3bf990196fa44494be7817a2f801561bde04696f745244bd991992f4005e5bce10992f224407bc5888a2f14a8c4bc415192f010147bbd0550eed880c6bb61111ee9c6114ba1aa506e825248b9791096e286016b7c9430edf40660b7945592dde98c3b770a90edd145e1b70525a6dba29e4b6a0a316d8c5860b5f846c2d790a41b55869a2d431847b4c22312cfa1542b32011a6cc409c4b2d040a6cac4485b2980196c9518c9b17a5502c5a2843b110a826c3814c1b0d15722c2414a1b0911462c1e6196b0286486bf21009af6d0986bc25142aec94706ba311c6ae825726b8e1185adc0a106b5f10c4ad6c5392b546047ace851a2b1aa247ac7056c2af90a45ab982796ad65096ab142522aba8847aa51511aa9091c1aa314392a822861a9ca5462a6a55c1a98489a6a3019c0a87950c29ea28c4a68c01a699a2964a65144a696e59c5a522a5169364468a4dc81a2914a042),(96,30,0xe07a650b8062264dfd844977f509e4df41511f7ca0512de9868237a22234de6a17277981465ddc018a37630546dd11291371e04c4dc3885937045009db6d43176dc54b0db5a87136d01a48da50491f6845545d9e14323660a047d8aa69235ea6145d75181275d01a45d72d11a75a6a045d640549754829a5d4e463235392145d4a4190751254c1d41d15174f614a5d3d0a5834be00c6d2f423234b091c2d27d031749f0868d27401a348e94c4d23a671f46a50a5d11811874484165d10ca1874411a68d06a43234161469d029a90340840c6d01969133f50945cf0108973b02248cdcc019736050b4cd38558333a51c2cc3c270f30815e1cbe053a32d249e4cb1d03072c05847caa863072a01581ca60131729118c1c9f2471b24e4665c889610b21e40c7c81050231fea043c7ec19271e529e9c77a651f1df1541c75013931d108e0c6cc43231a404e5c650570b18a1829c604198717c0565c5ad21970d70047c33011a30c300c1),(96,31,0x833ea48f0571a10e0ad02b4412d10c6824ca8c3045167920814b23c0f059a981cd318f0380131a05f2a5c409e44c1811604d10209131a03a8ce2c05b0543808ca9c0ffb4211dff38b34bfc54a497f6c248afe44a585fb54ae43f4452187e808852fbd95585f6a4062bebe1a657d78c084fae2511df4f22603e9605387ca2508af8e81695f1b0cc1be2441947c34c028f852191df084ca4be0844487be9348af7a802e1ed84ae3bdad15617b0cd08ef550431de9110f2bd2319457a3c8a8af474811de854c623cee99c679d050caf348610de6111343cbb42437909098af1685115e262432bc28684678450a80efb861a5def82b03bd655e177a45090ef524721dd18524bba019437740b480edf94915db7111c3b2ea2427604a0c0ec0ca525d77105a3aca606874ecc4cae9910391d2d2a223a166a4373da308ae7746705ceb0292b98418e172e4a4c8e54918e1caa1484b938112172583292e3bd23a5c782c14b8ea2825718e028ae2685121c408222b82d1a49),(96,31,0x985121872fa919065f20834cb3d0941964cb0d12c0ca19654c2c724a4a409493c4138d277144d24d828e349a268659320898b2610140e4c010da492419259200440b23388522456025c48a45469910a08c32150818240e88a2c8168247901c0b811f98171e3f230a1c7d060608fa120931e3545263b788e3c76851258ec683931d7023923982b22c72c94c68e4613d11c7c612638d24e3470555c98e06298d1be953923750330c6e114418d5c8c8d1aaa611634f2ae2469821858d31238b1a606522349109a469256608d1a018b1988891632c2c24463856468c5e2a8f1878146230f8a34c61f40698bf00c9317c9871a2d52ae4c59420988b1e11d3163115862a58221c53889478a45339313fc05a2277286344da5449895c940b1281830624b02a1c4944196887d5085107a431a1ff2aca43df1061879433510dfc530e1baa464c30a298785f0848d0b41125a15330e0c27e10c384f8d29109f4292213782724252190884248269079249060ee8d23c1b629c4),(96,31,0xac5242d157f9890aaf28a22d5c64548ab910b8f56f5431ead6826155a51843ab492b8b565d451eab928f2556e6946aa8823c955012396a9790b2d5190549aa16888b536886a2a511014d48e4265a8d8c2815144670ea255521d41d1948a836918b4fd881a29e202b053ae6194a758538f4e6066869c61062d3890061a6de038b4db157029b40932d34f5469a678a2c14cd0a3229792482d2ba20c4a55c5285498046069222a32d2185460a3a1318d46e044268be0914d17c0541a29811cb4535271e89b8130d12661e1a1d0ac1342ac512685124a3d09e5947a12c530b41dc53a68220ac2d03841b4a07042cb40c41716810a4a3d01d1041a0390325400d47267ec3123cfac50c19f4603c13e58a3a27c78c62cf9028a59f0530873dd853867b728b0cf6310459eb044313cf9126279b02604f3618619cc022cb39595496716204c4e2712699bb40b8b35a411966a935244d4b11e19a84c28534f407126914ae0cd1e15a599d220cb337069a666a88a3cc302260),(96,31,0xc93952859241830b2428870e47c61a9c8e2408791bc452320b4a63e40244e4c76a298f8e0c59271be0ad4634d0961c668a0c38bf843a717e826262c50269c52611c98a4904971440aa2e2341929c44c22c38708a3970dd04d2e1a261b4c348524b85ac85a70ab1092e1205942c2100b89827929970298434e0522a29c0608c87809c110700db074e0021665bfed44917e4a131af5f80a1de6a1549bcccd3c1798012a6f2e220c5e4a5638bc604493772a4526ed18a62dda45869bb26018975ac5306eac10e25d4915c5ba0ca2917389150ae6a8521dcb311e4b844c42d6ecd411edc734a05b8095c0b6f8b18d6d2147a2d9f50e15b2e2129b65a41d36c89491ad880c24dae45909b5b5038b6b59824ad5114b2da7ca1c6b4d48887697988d2d1d2aa3da0a5225b404c1c965dc59a2c9c02dc58c04525b100c38f61f1071ec3d40e3584c84c4b02889135ffa6322bef101c57b41645af2e12c95e0c2712b8aa0f2d70204e8adca09835b2111a6b348922d62c2a45),(96,31,0xe1e83251c32849a78558860f0842a47e0b45283c101529781c8064f0250449e0140913bff409977fc28b2efe91647dfbd418bbf28a9077ce4a21ef8a1a29de1aaccbbb78221b76d80a4eed06214dd98a471b9d8130f7119132ee0f58e5dbbca213b76182536eb8ae46db15449db4c5407b64a11276c30cd4ed68a245dabcd38bb539a3a76930adc6d224a64d9f601d1b23d69276430d24ec609a49d8b08c25b03913876068a246bf02160d704aac1ae0425a35bd0224eb0a50e8d6142253aab9471354e301a6a4618c7d478a4c1a861249750450a469f861c2d3940a81a5fc49974b610b469305196d24c2b07a42445874702232e8d01988d14a2a91a1f1472343b4aa3e87041e5d0b8b4c9a0ed032741c8ca0e81c55c6cf9cd48b9e81890f3bd1502e76b0861ce8c54cb9cb1571739010f0e7209a43ce2cd2c99c00104b37b0a9866340592cc5cc193978017072ec0924e5c605c6cb8244c396d847072d32c22e55b29e1ca91328b93ec13172762ce264bf10e5),(96,31,0xfa2c43d1f3da8507e6d8cb47c9628c7f8d4334bf1195523dfc1401fbd29941f7884051eea92317dd1ac34fb7a20e5f680c091ecc158c3d780d04faa848c4f4f22993e9bc0587d33a074fa662169f4742acbe89a5927ce00d30f9a45443f31432d1e5ec47a3cbc9030f97510c5f2d654d3e4d08997c8face4f8eb00c8f1b0aa61e2d2a917c5824c2f8aa9643f0ce0387e1852997c0922da78044540ef500331de5c470fbb78024f72455c2ee38a48fdc486627b732c6276e51468edc85183db50a383b574263f67211a1ecbc3391d8d146c3b162b30f6225043eba8c12dd7501527ae2826475be6842eb708c31d6dd6527adb2523f59a89c4eace8987d58c17a3aa200f2f52a5065e9ed2987d369231ba443424f4785118e810a393cf29590f9df303273b28418e7540371ceaa61279c330b0735859e5e59453d3ca315897908226271fc84c9e3dcc169c75819a38da907471ad0548e2ec0951c5c846278a63120713858a9e27241c3c4c983038958532f1131043),(96,32,0x8e8c55e48e7a21e08e7948698e6e44c28e542a258e2b00428e2885188e1e11e58d0612098d0315c38cdc29e88bfe22298bfc44618bf344c98bea05898b4719438b2e16498b2c61c58b1018e98b0245968aec04c98ab815388aa729478a8a29e08a514a478a4c08c68a1261c48a02409289ee21098982a149894b1549892685c4892354e5885c4907883318e887625618872c5a4986e655b086e5294386de45c086c4456886aa2225869b11c5869b18c3866819c1860c8618860441c685dc514385ca286885b605858598a0c484faaa4784ae95438495024984631a45845c1568842221c783cb504983b604e183a821e983a45049836c85c18368506883281149831e152183206212830a19c982d4694782cb024882c45a61825055b4823605a8822e150881bd054581b22a07817819e8812b15e1811f14e88065186180251261801d01c77fd469607fd810c97fbc59c37f9e99487f9854c57f9655187f8d0a697eed06687edb02417ed905c97da315437d9255097d4f54c77d3a6a467d2e80c4),(96,32,0xa12095c3a0a518c7a07d28419fef04c69fd720c79fa419619f9259c69f910a619f8c16099f6085429f4d1a699f0291c79ee021879ed811a99ed505419ecc60c49ebe46299d8e10499ca4a8c09c9895429c2216299bb151e59b2256479b1205e99b0655659ae248e49ac608a59ac344659a7e44609a3a844299ca622999a2180999872a6198eb046898e82a6898e8190998e84a2598d66260982e89c797e66069977119e8972a49a5971310c7970c611296611143962ea9c595f020a595ee45e0959244c7958128c7957528c3953754c994d0a1c394c2592994c5404994bf154594a90043948659c19464aa49945b41659423426993dc98c593c505e4939640b8939089c69352453892ec11e192c2526892c219e492be216192a44185925215c592444a07922940479218a098920b18659205506591fe55a5917c5209911718e190b4954990865510907a44129056059890506164904109c7901454a98fb019e98f5499438f286a428eda98c18ed340438eb229038eb098418ea862648e9148c7),(96,32,0xbdcc2849bd6911e5bcd105c3bca55169bc1c54e1bc0b2245bc0c61e0bb7f2849bb2c8a47bae41449bacd5069b9c00442b9a349e9b99e58c8b8ee95c2b7e54561b7c485c6b7bc4660b7b69a41b7566841b72284c1b6f645c5b6dc4543b64829c3b60aa0c3b5d31465b54400c4b4f921c5b4d8a049b4ba8a45b49c5169b3c75465b3810949b26c1669b206a948b1ad0165b15e4648b1528448b10a5665b0f520c8b0bf4645b0be4541b0240569afc02929af5745e5af2e49c7aee05198aeab4847ae805865ae182118adf901c1adda6860adc28098adc44598adb288c6ad450943abcc99c8ab565229ab2e60c3aaa61528aa8e54c7aa28a8c3aa1668c1a9f44192a9d081c7a9cc89c5a96705c4a93060e0a91e05e4a8f0a8c7a8e48498a8d02948a8bf0665a86c14e9a84258c1a7db4661a79e19c3a7622209a76418c3a71904e8a69111c1a5fb5569a50c05c3a4f42207a47e5230a4666165a40a51b4a3da00c5a32884c8a2d30947a2c85669a28259c9a23e5969a1fa8092a1e244a9a1690148),(96,32,0xe16e8641e0e0a949e0db2149e05ca1c5df0b0448ddb505e5dd1451c3dd0855e0dc5719c8db9b4549db5a55e8db2500e9daa259e8da580448da506238da120185d9ac4483d9705a68d93c21a9d8ef09c8d8a51965d8625249d83511c8d7935549d6ca54e5d6a820a9d65d2869d6525192d5db2069d4d098c9d39348e1d34d2a65d32251e0d2d151c7d2731568d22069c4d1c32941cf726241cf0e1969cecc0187cde845c1cd9914e5cd654949cd5a6a68cd1e0583ccd85648ccba2061cc3f1141cb6269e5cb2a2809cb2a60c8cb0320c3cafa05c9ca3c51c5c9ef58c9c9d08643c9a48440c9648441c95515c1c92320c5c90069c8c8a02829c8405187c706a9c6c6eb1961c66b0565c60e14c9c5620492c55428a8c51320e5c4c855b8c48901e8c44960c9c3a72041c3105945c2ca68e0c2c34461c2931165c288a249c23d15c7c220a841c15b0569c1031645c0b500e5c05d18e5c04b40c7c04660c6c01e45c6c01815e5bffe19c5bfcb01c8bf4110c3bee858c3be9640c4be5041e4be1829c6),(96,33,0x89c43532c4d6c172223e4518d11c9456988af1470c42d8898620de10871042614187cc426143b61444a1b8ea4d30d6909e986350ab4c3100161e15f20ad10abe6943850834a1427c98796139053cb09884668845990f442259061e1110c11306a459c7829928c841428a20e0784b49102c0a8c6815988e4c0641564202e90c93010219e17faa2ab43fa91431dfcf8d180fcbd15657e5554643ef8946e1f6c4c1c2fb1c62497d8b3134be8544525f3754180f87f22437b9c35303db90671ded7e33caf69458e17b2c31343d7f94315eae4ac92f52045c279fe3072bcf9113a1e75ca1c2f3412141798634b2bcc096701e56ea3d2f28268e878fa22d2bc76913a5e36a2ccaf14c616177f330f23be7a1505dedc0a52eeb451a5775034e0bb9a11249dbfa1392ed5ca0c17621a270bafd0a701d72844d2eb1144c775688d32baa588715d4b84370e9ce208774d43130ba3515795d1a02bd2e88a5589742b2c74ba0b41719cef4a9d2e67aa1c173332d32b98f567a5c98089c0e45545c5714a10a4b88354325c3ac8b70e19328e9),(96,33,0xadf32cf0d6e8aa30ab6188a255ac55649ac6240cc561e916a6aee8918f56ce6968aafc1530d5781a906aa3e82d354fe29c2a9af5424d48851726a3e0b3c151c469e1a8d63430d449182e29f5a44834e705a29a6c790f0d2ef94326977caa254bb521e5a5a982b0d2b9d29a68edcab87457340e5a2a184b4d14f1658689a8431343996269a1a1ab34d0ae16526824603cb40f88548a00e34e14feb187227e70a1cb3f2109e59ed2ad34cf51c1396773ea9d33afc55a99d4784f0ce97d2916704d0981366f08e59aae50644d469a7266a28518534d861689a4922f2cd131a1a26832018533444585991a2c64cc0b146266022938b2fe460189765109c4b81083865962448f2b034649952230f4ca7414996538cd387284a49c593db304c49e0c27064d8c0a8526b241a593403461c9839a70246a82a5322bf04e9914130c9489dca906438634c3207445498fab30a446e1941a636bcc4911a8d21e98cdaa2b2c64f5199630442b53181044c98be62324c5cc1a3862d308987164c54c98abf94e1c50f959a227aa52d3139a5965),(96,33,0xe76790e0f3568a9a79874b1cbcb6ca243e53b9064f249417a78f880b91c45121c9e1af22c3f06dca91f814ac2d3bd7a6869dd3022e3ee8a143a76ede4493b25629c8d7a72443eb4c917a353ae2bd3a82b1169d1d82934e7e7503873f2a23d39f884529ce45a932e71b9658332ae01c3972f29e5cb8f14c4e4d74a90f2410511391f144e5c8ed1464e35b2150f1a9a11c38d1b49c9c63e8270e30fa170b178c8b258b0c6198c44728f2e1d4c65270e9a519387045968c376b474e1569132307f0c25383f268e5c17c42e0608412796fffd4483800068e4bfd5301c5fa7c1706f8208b137c0741e1bd0142cc5e6d1a316f36051d377e90169bba254e15d9381522ebf0930f74764198ba22a472dcea18526e5c0abd3707f28c1b82d54e05bff081a6df3e93cb6e9e5a69b6c78af2da7c94986d2d4c153687520c1b3412334d92f9471ec9640985635019e5b18202d4d8c14a396c560d193623668c4b0e034a0d86baa70ec2ecd18560b269c6b0174221d8009170ebf4a40935f266a49af7480a1575a4a926b9faabcb5c785592),(69,35,0x6300869699a534d3d31e9eaa726075e309c3d43269616adf4c370d4cb2a3259cf054e0b27b955e962980d4d2c44d9a98582b614e4aea6d41e95b92232d2b7064870d6c7b10e4ad46b45e958b028cd2ab508a5a5544f42e429c5469e8533a0d152a442106e143f022f4a858b61e94e54052c29851c07a52f7334a4a59f651e94b0d48ad293dd4a70524688ab4a448f21434660451528c8ea8721143a2ce42274f19e944cfd518288f791725107142e1a1fab01c243ac4c2d28660966250bf622e4217ac69c741b08d18c82a328725027394e4a0190a9c83fcfa33927efe9631cfa6134639f1f058c53e0480b847b45954a4f60680f09ea92a0c93d3368b8e7a1588660f2c642619e39661183bdc0a3c277ad183a4ee332ca41d90144e93ae0853527477987a0e87b14e09cf3620e9)],
  [(96,27,0x8242a27040622a068ca9bfb2a297ef00e8fa24549ed96a1bd21ae478a05f0ee481b1d8cea13b0029375b00fae7e2229cdc681b8034346ea70e2dd471d1ba0865b6702da69131d2d026409a042a8b3e80b96522104c98032d8c408c3190ac560248a6bf8444d7b0168ae5214b5b40926b4845655f89382b3b15b5562078a7c01494a80382908af14fc14329f085693d1a18a6b815a4d0501698691812c8a3a25498bd4a9252494463092785a9a4888e948b19488ba4d0d11c836201005c3ee68c87c491c0f1d9321e410783c609e078852d0ec42389b4386435854066700348cc4c6c9919af1317159a612630caf42a994a18ca28c4096510414c9cc6381331a7925e09a44b64bc092457291b988d1cf14f834203e05dc93e8b0bc3415201e02a0100c478aa908b828211346861c6150c2bc544827a838030544a04881c00148450012029),(96,28,0x8d9a03d8b38a128a802f088eab1388e2a5b88b9a4a88318a484cb86583e9aca83d906583a91427cc88fc7bd9d027a63c707a305427998453786811b77eaa13776b07c765803c762a43175c2a71754190b7439a8a742b86d74228647398454726041271f80797092a786fd98ec6f0a90b6e788f16d418b56d310526b992346ab988968614126782a3c678045267322716581a7c653240363b029262a18716272c4361eb22c618083d6178d5360a922460502746011b425fe02345e10a785d988705d100a95c88c745bb0a3c5b019435ad20745aaac6459f122c597a46457e08f05749c43570ba64567b0345662413560a80354d106453b90f1530085450f0b1950794f550725035059d13501ba294f9831b4f83c244dd01524d884514c50c714b394c34b1991a4a002d249088ec48ca26d4823c714809c9347e047047b204a46f327044f9a7042f04a541c2c214192839),(96,28,0xdd8a064dd69ac3dc3226cdb3027cda48878da1a14ada10271d9aba2cd9a2265d91a025d858075d7808a4d771a3dd748054d251842d23035bd12a420d0408c9d020a34cf980daceda02ccd78552cb18b59c9ca243c879913c861445c760513c6b0c83c69130bc632471c57207cc3a08b4c36a474c2a10f0c1b1402c18190ac140c51bf78a9aba3a274ba41512b8e8053b8da94ab708464b680352b648278b5b0addb5610f5b4eab0bb4ca903b489453b4180bcb27189bb0b889ab0a08d9af5284aaef8482ae21c82add00dbad88839ad11a5bac0235bab9b039a96110ba91a143a543c35a40ba6ca372043a1e015ba149c64a0f805b9f9b0719f9a4259e1823c9d808b89d704139d3a3539c738709bb92539ab104a9a500f99a3390b9a23475992b84b991286c98dac7198588dd9739a9b95000d394318d39379a0d92614529198afc90a807c905895390310438fd984b),(96,29,0x95f1529caae214e531449729510e9947c28949b2120e46f14712373474915d914c896a56a44715a321c84e190a18a5c848c996423118320511438ff00a9c77a0bf23b144f91d69a0b8e4002d4702540a37610e91b6295b8d1121a46700d4e32105e317d290a8bd1210c5b8296a2d3208516214438ab101c452e429626044e111a991b8880d85c38c700e1a731c30d0aa2485fcd8542e0889616608e90ae9a5283fd42dc1dec1920c614a305a011382741a8c1366b4e08c157902b202481212a9c070899202d5069016114a80a583c402421620055417002b4307f5c838bf606891f9c15d8fad02ed7d0488cbe5c1249f273284f91a5137c2405ebdbcc9d5eaf2904f499ac27a006323c800969e39244af02187878042613be46829dec3a86ef292747744834bb5e8169da501a2ebc8ab8757c65a3a9eb40dd3c3884e9283197470965b9b4e1d5ca55014e4192fc71e9d1eb8eee8e5c6a05d2dfca81a),(96,29,0xc449409e1de88e708a644984112e4c1d9e3260224a6afb754c97d78859be84d3a5ebc2372f23392577ab065bb48ea9dd6209c2e7011cb7343069b950188dc3e440edeb70f96e18495b65dc1e5b2a286ad24309b6838cf0b3cc46659c4554ecdd0597669194ab2a4861d8465292bf400f15f60912afb1c3a57ca5396bc024db5bd88f4addd814d6e808e2b6b16b75a3984aad18538567c0a2ab202495586203cac04c2ed5c0e1e2aaf546b54d80e9a9e415c544ea0a69e932254e2a913a67051ad2be819695a40db4ab00b4a4d5d16d22aa8e290f64d94873075a36c870d1a0c9d28ae3079456205ba280d26d116094a88332134162053a0a425a4ff6634a7e050873c005039de005c4ee22d6a76f150b3b4285a9d34981ce68c06e7241071387087c9c1d805cdd281e26c1684935dac359aa8272cd3631526983297345243099ec172cce64b2a5ed02a32f622539760169cb9c22265c021c92c312fd),(96,29,0xf125438f72c4bb3b715863dada878ed450adf6883347b344469d7a9242eb40028f4f0b0c3a7334bbd1a0899e7f8560f38a0c4f9b71aa3cbe9a38e5f503ef2dec9e796d14e9c9b2c34e49c8a9f24a030f91335f3c860ad2e3915adf19e21738b330c9c571a82e2a0545f07041f378e2073bc32238de19a386eea231776a3827baf88d8dd50468ee94230b74542a7b9c127cdc9cc72ee0e69b36fe30d3b6398fddaec02eed0c627767e74f3b0e1b02d84007eebd6690b5e750ebaec90a9d728e78eb7ec0f35a32497ace08f8d62806e6ad021d75523153a89222cd3a0561e98ac9c74923695a398d41d1480ac689040a741e01e99fe8ac2cfe1e18e7e4c1b33e519279d310b4ce1806166e0a0d733c39879831a78cbecc7ce5cce1e72de188994b2278ca1055664e849c724224f391284f4c87495ee43852d721974f19070a1bc7bcd3ee3e081871e832078f000f5c6dc95e62b66af7156319b8910aa5),(96,30,0x8f88b14e3ba95438ebee09239812648e42515638d12c28df6121637320718d6c338235500ad8cb8a46a31e2c258c3e80d22fe98828b26330a2a69ce18a96f0962a3305b8a3c622e284054189fc616a27f84c389b4d0d62679d03893e03f222d307488b02386226149288560b6e1ff987c87e041d61e6835a87724b6e1919b43863e534e188888386148d2e180a424858a29c616298e4853643d214b287c84ee680a10d90ec83e671c60ca18538314e46e0be222982da89860aa8a5c82a680d609f1a258276490e09d1cd38262504e09214a582302d4a04d9843810c0bd203d0b1280e2a8b602ab420806a720e001105a7fe04429fed8af07f56a90dfd31a1b7f221381fc02c037ef46849fb2a23c7ea288f5fa3ab4b7dc022e5f6489587d0ec9f1f429afc7cf03349f1238347c282335ef890e57b36a9b1ec29c557b02e1b1ec114e17ad6e1f5eb40d027a2821e5e7f1c7079d481d5e6baa3979980a91e6608d3795c2aa5e30b869),(96,30,0xa94a51c2a423024a8e62b66a3294f1a844c9e2a020a53a7fa2d469e10959a7342c6a9a42870a66263c29941a53a61c51929809ab9a6002bd29553861a4e2a50e9292a61a3ac2a2a8e31061a372296e8d3883ca350436e8aa9845a27e350a89a04d3a18a344a8550c53a13c29668499870a10c432a7ef934a9fb4550a7b1a8259eb42a6678ca25b9e2c6bc27812a4b9df8615677b102c9d0c6ad672e90929c822b4e72108e49bd4f0866d69c539b4ce9c26ce1b4b9acc4d2e6ab1cd29a40244e68ba86199a461d2652091898d00466634394b9886d1c661f04e498324be660cb04b97dc81e65e912c3979c72d65ba9adb96be256e5adba65967833d257c92ad958e6a9255a0aca95226c0e53b926c94a4c9f651a84d193f22a4e4f59a1d93ae2c6e4c9a8799322300e4c58a5293120b0a4be382592dc2a924948253923463b64598af89152c1c24549442914863c6448107d911890d6441885590ca21464179403904080e64069879),(96,30,0xcfcc03b33c002a5ceea48f33950461cd582a0f34218dacca0b18329492e9ca344c4f2861c52c978226f22c94f0c8ac718322482ddc87241e72110852c83648a71dda443c76e68d31bf8a3dc682f1d719494e4c61c69c71559278c544412f141123dc3a013c70e1bc20c35c61270c9ba35c20668e707c82f9c1bca06f05888d2c028696afc9283cbf10434efbf8ae9bef42232fbc1070bdc86bd2f6490c2bd764bd2f2a1a6dbc78a0b6f1992edbb1c22f2eb41b52ba1ca1a6e5192f1b89012d6dfb9a8bb7e62272df018f4b78c6992de13460b6dc4d0adb2311bb5ec4996d793235b59ce9d6d32186cb4beb092d2c9a83b492b082d178ae1b3e4ac0ecf800f1b382c0b2cc7ac70b2842546c4d00e5b12ce9a6c3bb061b0dac0d6c3118a5b0960ab6c19a853b0260a6abff88caaffae9f6bb09949ae82a9f2b830ac9ae04656eb7a02e4ad987116b5490acad0ce02eb23995aac840b0eaa82543a9e66ab2a7190b5a9944a0aa5688c3),(96,30,0xfaca61b7e660a55f8ba032be269038f8544293e1498c9f84a0a0fdff92d3f6e2a997db48d13f646b04fd8f120bf5bed097d500359f4ee4b4bcf00893f2eca52fcb8287df29a2ad3c9bab53f25e3393c879239f12641d3c4a0c12f126314bc451471f0a2a0f7c2202fdef306197bc180e4eed068b3ba3903dedc66187b61aa34ed4e2b93b442b43ed0c624bb399a4bec3a68d7b01202dec00e8e3ae21859eb7c6ae3acc914bea5c4be3a938071e9b2224ba4182ece8a82217a159483e770426f9ca0039e6d6254b9afb26de5d4130795c90f8e574324b95780ede536222f9288c82e40c700b8fa1a75e3aa614b8c6085de27c21c787798cbe19e21f78629a1ae038e9f37b9023dddcc434b72e98fcdbfc0aa76a980b5daa2730b6a30d43d9004d4f5efb421d788b1d35db9203d70e318757f3079d5d249d754f915ad4e0304f5339b5ad4346bb34f48919d3aa51d74a6121ad1a0096f45d08cbd0d0015741d18dbd02c540f403111a),(96,31,0x966a051b2ba8256a54d15164a91115b951125cb29f489f65378588ca64226994be007b291229d65145c1ac9cf8295937720b725b2110a49d815e49278a82922b21272452e9c6483047ec903126991f315b5224009e643ad5384868906d9080504920e21316413cd89481d1493901218851ffc88d63f80949c7b394608e8815251ca265663875c16c70198dd8df821071b9e918636b4d7c4688187d8cd13171194e334e3274d52c649028b8c6b40d318c2518630a06a946010ce18b99223716da69a62db8d01c59e98998b305a27161423562be543a4566303d89691805124c530a242c50ac44f0275886610b710be729220bc454c407105587ec52a70f30220a1d9511243b33c30875a14730e966b861998546c30788f98425646907a2c9a60d40e89417588a582d632a5056468a608d5d12411814e081ab60fb031ce0b205a891c40611a438051509700344949ffa0d693fc481597f743106fda0a195fb0c856bf488cc17e7e6472fc920ad1f8320403ee2bc74),(96,31,0xb8f408877128e9b6e0d9232dbdd00ddb72c25736d600a6ed8754165afe2c75b5a205c36b14d186d5d4c49da7d3025b3522569657e2c4ec8c49a958e40aedb09b20bb6138246ec12cc14d8101465af5111b75e62704abb4448d57621c61ae2034795ace1156b508c7ad688a91bacdb3637581e68b6ae4087e555c90bcaaa908cb536660b2a1bcd4953d6306da70354374d980ae6985c01c530980e1a5b974e94b4ac8e29228970d201385ba3e31159473e754a8d30a7a51992a3da326744b44224a0e8605d30d0bdbc60a17854f342e0e0a684dce7a50779ca5a0531439402e09f68058c7c4fe68a5d9f2c08eb3e40c0e27c40620cf4612ac9e6f48eb3c6a29e6786da32ce84109a9cb510b53956626a72ad6a9ce3a12139be2205b36b233c66d44446cd6f928a9a95014b34e261d66980e784d0102ca999f3071332689e6644092dcc8518ac98f115ab31e02b6e63a953acc5aa275981b11312ff64ae25f0014ecb7e123596f636b72dc84c6e5b09c1c4b5a922d),(96,32,0x892d92b588fb0c958646383d85620cc585228c8583a708b5839e8c75834e844182f7ba3c81da80d581818ab58108b23d80a6323c80651acb7f1982bd7de1aa7d7ce78c457bb41a9a7bae3a347ad11b137aca18b97ac11ce47a36935b79da0a7d79ba983d79559aed791802b579060af578ce1afd77cf135a764db22575e5128b75619ce074ae2b1b7405909d72bb089d716c2a6d7125b83970351ce56fda82f56fd61ae56f7f2a746f429aa96f2288f56f0c1ab46ebb92a46d180c656cb98acb6ca02c616c370af96c1982396be5b95b6b648c436b3418bc6a73b02d69fb921b69ee8cd569ac9b5368879abc67ae04d5678b08da677d182d66c082ac65f91a93653112da64cda86d648c88ed64890c5564780cc363bf926163ab84f5637c9ada6343bc61632f985b62f89a6562c58235625f326161d18a9b619a0a136197908b616f8afd616eb81b614b1a6160c58ab9604e12a9603d94d25fd780d95fd110f95f44aa695eb3a22d5e3e925a5e071b1a5d2919195cef0a1d5cd5929b5c9f90da),(35,32,0xca6f10bdc4139af5c1889c65bd4aac65b5cc90fdb59208adb3139cf5b27010ddaf7b90b9ae8c0abdaa161c75a8948ce5a7c1322da3160cf5a2611aada23712f5a10e8aad9cb210b89c910ca59bd78cb59b0104459a8e12a59a0b8a9d97119a13946788bd940b3c6593a198ad90b098b4905e02d58f191ae98c980a958c4988958a42183989b510ed894a1cb4)],
  [(96,25,0x9cf089ce3f48670aa4537f9339be2844cec4966790832eb903938e544920c42482a211cdd228dd2a446b48962b3423156330878424c386ca21a92810cbc2985e50ac2cec120ef21706151183086e41244ea03d254ff40a57f088d3b2c325d2aab0e84cc172909ab8d9429bec940ded9396d4615b40a5459a1992c9d8c861ee89b0e83617d9108bae803573c142aea4354d6a06a5d4c1517e11a87a4494084429e08854eae0da5f22212aaa6494e0bc463068a1d6c950c20907f11313f6c8d1f97444ee304668f34833925898aa0e8c0022a5cdc2a2e399095cf164a306b04d793826569d12593009234924703312216508e4250471708a32630517ada48b68cb057181628c89414645a893021447f0aa2370c80eda6406ca4f02d112012791507d06203ce4141786a003505c),(96,26,0xadcd4ceb65b30aaba0ceaa9245aa264caa1d8b9a74142e97d33ca5c20aa96823ca4d954692b95ca3e0922815205a03128680721ca0161368035219f945467a1cc09e4815270fd019c228a26c45309ac0d1268c4d099b446e64f8ac987e02a5510b4933b44a473d028eb2d2226c0ad88f4c2220d81b8270ca608c24d8060236015a057fd28e1fe3c037d35449f215207bf8931edc05879f8205e77949799cd01e1f133776acd1da413b74a04c1d060ac72f6475cbb8bd72004c9c78cc8718b0edc2a5026d38531b14b216bf24c1acdd5169fb105a6092468e602d9fcb4167e70619ad0a9660140595f112641310189f0a861acc957eb9235e2a49575b8815c830456ef51b5b0340d6bb0dd5aa2141683c8959b7085612b40575948d54ba50550606953553a53c31214ddd3052e644d4a8cd95048505411341),(96,27,0x8e9ea731b2714235e426466d9228ca7a3519084f231949d45b384488dd8a3109689220fc12c41a1558803a410e5d2061c1882c2eb91483ab24306584e60b3450c0f8d40800c62aff16d45fb9aacbf741147e65a62fc044e1f516053df012d7b65262f5bf125eb1858bd18a317954a54f14348de27e5cbc4dd0b789301af1274a9e20e40bc1730c77cf6b2edc2ce1d83514bad78a475a1240eaba121d35ea43a08a1473fd872e63c175cc7c2c38f995571c1488e3694c5c6a84ab850cd0707f230e0f2871c1cda638175416db0670da01241aea188b4fd09069c0952d2ca445a0d12a33d651366a300acc6ac4197b0ac32d7134654f1b0ca8cd5195119ab19453b6316668c3d8971834c8530552445ff12babec08557d0d1e2f424c95e03802bbb626575fd80ae82a455b2b268b6328116b3d262d1cd0a58f8aa0aee35055c45162b87111),(96,27,0xd961ab1b0bac235f444aeb82835d611933a9f2c17531c2e6a10c80d3789a3a60c4f740b446e7968a5cede8a39d4c2f7394c62e6efa55cd0741999a63032d56996547948ca1f17193e036719f609e2c5224c30e60385d451305a928e084314c08b9a378b72a6ee34165d45a59ba7fa716e28136d9c98c5a37c88b453163689a976ce722cd9af148b2c96b1649a152c7e1a8d82ed00aec041b5c44526b4c604d625b09ac371a357664eead3c4e557eb18aae56235570246aaa9aad51d83ba9df413538cce69f6044530594ca5194b149f8c6693bd245240b20a11ca3541ba54282cda8500dc989feb26b3f6b2467bd0aa4f77d089e8313b3ce8876777c0ace824899c9611337460c66d2d26cd7b89199c59712fbc1265c69ae4b7c4a896eba212a922a251bdae4a33b3c93be493266e3264cac09c98db14919764921e88b23df406479f958),(96,28,0xab53119a9c911ca8b611da7a3059a7110b0a5fe0d0a4d504ca4468c4a30f90ca045b44a00bb319f5493d9e458049e42c1a9d06b2c9b624509adf0c19a258b499fbb1c99a11459755c199723d49963ab0c93bf82993a04d89385a1d932aa2192be4b8911e8cd90f8c90905a22d8f2ea5c8e9e0cc8e4ea418dc09458d518248d478cc8d3c5298d30a518d108988c739548c4c31c8bba82b8b778898af5a188ad49048a9c81c8a60ca08a2f35989d94918978c33893b258891f25d88b6a258783d3386ff8c183ea81d83b552b83144b082afa5481b908c8163231814ad098134a0d806788c7f665387f449447f2db197ddf3287cb14887b653047b350b579ce24179590b877a0519778d85177240c576a68d07628094757ab00755234c754d0d57346159731b0cd72c2838725350971f6a1970f7235702a3246ed3c386ed03496ec5c286ebd32d6eb62346da29026cbb859),(96,30,0x93aeed764228a3d876941561be02398237ac75dce7d1b74d3ecf5b7c38dd69b4ad35a3b635d67d868e5931dcb062d04d3571ec91b5b02b4ed5c9731d5649e8b5510b23d5325a2f1477f9195059f4e53f7a8a94e9b8535359c9294d0e32c52d56b544b06526127ded1949f668d5270e8d9480ee3511e45d594689896519e98ad4633ec550b214d941cb2d5504fd4b940a22cb501a091c403f1265007115d3fbe0cf4f2e99283c6fa370f15b5403c3734a0f0d15183be120d0ef290a13bb370c4ec85b45396f48a4e48485d390d02e4e126b3537a30c34db5a09d36d22354d9cbc3a363a2ce4d62583c3490f360d1adb2934663460d0048b033816440cc10c5832e44434cb23d2931d94264c6729593134e534c23e83930244270bff1b0d2fe58c24bdec15c2f6034acba7c82d2e6e0350b91792b2df35160b68b20c2d75e0f4b58392c2cf8a8d0b2f592d2ca18260b1fd8142c4e0d14b1222552bec54a0ae3fd502b4c9524ac1f214)],
  [(96,29,0xc9d1720e38455231ba129388a2d48c1ea4c4de845326e3e10c36a94968b538290da495026d1aa0c357b2d40aba072051b4598287498633cb51099a8a8144cdc524a670a0d331c284997888e44bb8044247e13132222a4190a8294c6ac45a21e810250bf0d688479288c1354182064126501c10917f1a8b13f543121f3a1c82f5c10c97a12a94bc684425dd00ad0eca546175c8730395c5189c9e1192e0821096cf883135d525099ca1064cda08c163faa30317833217dea8d0bea10895eda424af0846456529182b1d09425648a19292c05a1477186499d4d604bda660a4f8318522a198490f284140e88349f2521a4e2c98d268410c12fa00b117794188ab818d052c046922d08c490c0358485822523d250681b0c6348c28a52460e5a242eb28121600a090a953308538542026501290d62814864451a026811241168d6108a082483eca50414622c40900462042a8b000e150a0060aa420018832),(96,30,0xd169224b42b5462d09825873fd5561cfe401872894891c9b4318b2030d60c49ca84711248c9c3c936070c84c49c1f0a02707b0cc1bfb015a6f6f0d42bbd42106eec0d12bb0d3302ea50509b9c455a6de11161b6b45486da54961b5f49406d598c61b56144a6c762942b0d801a6c1915c1aea0270aabb4d68a888258a9f94981a6c9364293349c2a3dd22428b91482a1e4230a7a111609e61324a74688619cc421266452c4297d4b12258d4c8195c039865395130931831a645915c090acb90236a4d118bfd40ca2cb49628acc57222632842897c840618c491285e540261390881843451260fb4821812c290602511487d582985f322d117c6d24c1f148d697bfd2445ecc55607a593321e1a0d4878412205db4893275080315d23156074388445ce41149719d2721c655432713021a5c41091270b42189bfc0c606f384981b9554306df81185b1c4d416b94b505ace54216b083705a252c416800a4499ea5022676c45a597b1529),(96,31,0xaefa20d15bf93122b672461561f1491aae89a1354f45226a9882b0d5172a40a9f6a24353b0a102a699488d4ba4931a90f502351e4a426a2f0ac0d43b1431a86c0ac54fe1358698500b0d2df2940a5a8132549f84186916a6a4d1f909c0a12490c53f7c312678584e0cefd2c119d7c93833970b1027108930cd2e144899b82245317524265da05204b224949960420c129b8352652a02b04a4d14c1941490612694b8424ca2408c95e08c09278111323c040ca4700a3048c54d8990c62263203531a240528b0c7fa49298fe412d11ea520a63cb2a14c75b09608ad6098b14ad30ca1fc960943d54c12874013030d1c532217280b4c2d809698568a2d109ad248613204e440a2281180d89322fb392581f1606993e034c4179a02382f0a950c5dc88494bb480891760c9a64ebd225a5d6f2648ba79084274302ad0e72520c5cd3a409397a4990700b10d2df243249bde2810b78d50306ea2a2d2dc444089b7d0484b6f614426d389082d9a45309ae02430b53b4889),(96,32,0x9f5488219e6d08689ccb4c099c392d499c0c54229a86896098f10d1198d85528972f1231957e156194a60c4191d54992914155098fdd88318f7616318f7588608dda0c428d0f0d628c6651208b71552289f2094087540cc9867f556885e5486084e54969844c1661832d8d32830d1562810c2d097e4009c97dd810317d7e15097be62e117be2a8017b7754697a032d01796014697727053276db4c9074d8294874751132746e88097455512874494c61733c49c0729b284871e65132709e4dc86f4488626f2dad116f03ac016ecf48486ec755206db549326d984d126c9d15496c3f49416af148c06a58ac1169b94c62693d0948690d0991685b54206854290168260dc066f448c86655896865e24dc164cd11c963d80c12632b158962d51592626b4d4861cf503161a12d42614e4c6061121591607c89315f8a48325f6b89615f2a11215eee25095eb10a605e4208605caf51225bd4513159c508c859b10c3259ab4d91597a0cc059584c2158d0494858814c305816a91157cc1481579a4809),(80,34,0x8689634a5cb3d8d3170b5a34859b7a55305c45230a567444dc959b523589544c0d294fe8234253b784dc24e360560926c70d2148ecd54c521c80d3146dd6302518af4d29462743225118615314301c3709074e4d9240fdeb42501514cc93fe5230c4fcba55623ea585300f6e24c293d6552724f4408d683d02e3084f21a4d303c5581040f09e4d693bba45408ed1ca9093b3fe31a0eac40d893a0c05724e62eac093789d34c4db2915c2351d05448d2561542340f414c4cf564c893244d3700c8855532315983644c2261532302762588be998d602f6e63188bd3688682f3c43244ba800c812e9143424b9f789092e5f93588b8c314612e0843504b7848c602dd7620a4b5c5a9012cf443724b29215222bb9a24a4ad9e0d012af943720ab8055692ac493484aaee2c492a6243604a8532c0929fcc5088a6d7892129602b404a47e0941290d6a024a4230d692876121a0a11d0d92)],
  [(96,25,0xbc4b70dd85802e88d4b6d2024b2b365d922926aaecc954a2caa80a62d360a0e8eb111471943a223145048ba27cad93337641891332c384a061b84510c202c851b30426532a0f31970694e1831282c009925f74996f99b007c23613de6831ea28d0f46a4a78b272bb6130dd87688e9b4b073d346b8ccb81c524c8e034296f9256b701929af050ad2c6e868952033a1b959784d2c872cb63d26230d2d016e4a02b132a85783652b95109582d42aaf0a55552742a6550145cd12a0d669462b5421b42510cc9d281f8824002251ef5308f310127838433b40221ca5d14e449986905342cb4a215e50c0abe9524df46c253440113859086d224413884202b120f580b45f88422f260913a23488e43903b4c421cb06d0b254004c53b4224c840fba0806c216833200c134a8403584d),(96,26,0xbd96a2af1a8c0bb69b22e87702b9fe40ae2b510b645b16d3388cb265916c8d0e5b17cab2c380adaddc9b6a8aa48a9989369fb4c8a64db0e948910a4f58a683e4659fed4c27bd84b9dc583274f3259be690a6f6a439ba29326c844b98b52825ac66c951913647e9009109d0e43d9148fd92863d15608ec51163194c98bdd50e2b67648a2ab1227584089b013622b8448728a861894ec853492a13944c84d6b09fdd2457e39901f302a57c159a1eb13607902129e3b88b77fc191de664c76fdb31dad6c47600385d780a475d080dd628c47502011d3a4e474cd409d1d06873d5935ce3105737eb01c2b64b701e029b6b4cd6c8ac0da9a04c69b0815a598496949049a4444068894859f94a5675512598162565ee20d97620b6531d0994a443651d29190a54164184518e2561629a33184a9426026a09803701),(96,27,0x9bf24493659a0a6a54064d0a60199e455b32508b2615b704bbf160974ec872cd4d065820b0ca10b4293acc89274481243223247f562c8f9340b1f29d8236a21a46108148c1215917aa9122c4464c55646d8aa340314ed04227a22444dd64889a060712fdd0221c426440c8c287c91030db4d12170316c24ca888225583042c91207b960c0ccacb8078d14fb29241f4b4453e8d1347c8041af8a1095f062a2be072497bb8680f6280d1ea1390bce246179aa6c8f166505e18c643ba642c7723604ed80c09d55b7239f8a8572b749ae3d2329c5e114b89c894703a590e05c931c0a506b7c98896d5ea00da9982dac513035642096a72e82d4c5c0da91a0a351c6cd694cacad220a09a2214434016e967fe484cf3e3059e5352334894065f7186ca908959414493275241632cdd8c53cc1587ec2130b4744610224ac1e292d82c2562ffd603),(96,28,0x888d0258876124880281286f22ed86ec54486e6520860faca84fa2c584546ed82df0cc825628c822288d81ab28a80cb2a47fb62e47f769047d9f6057ccf2e97c8728d7c366c17bceacd7a3fac579cc0e07943a89786da41778b845777a90177711657657503760d68175f32c474d034573690b072faa8d719b4c1710d5646f886a96eef4246e3b68b6de92a96dbaa816d1d6846d060b46cd226c6be06856b3d5146a622846a404946a2026168f3890688a26867af304673e60466b1504655f34264fbac964b234364ad2e163fa80263b6428630068360e822d606f8cd5f323245eae8415e9d68c5e7e2485c71b015bc59035b7d4925b4c1445a51680590aac3586452557a0ac857355125689524562280b55cb06c5589460554c945552fa8c5525885548b06953f366153874c0538366d5358a4553502c251ed04551bd6c0515d24b4fd060d4f42a024f124414e2e289),(64,29,0xd9dd854debd682ef27618b2f0ea8b8d0fb92c5166a0e1d629690d207057f84c06bf0d4515e69b090ed3d0ed7633074b802e415befc6cad8da029699307634389d859bb7686cda760a669797633341381964419acadc0a1647d966b19a8b318232d10bdad6ad5e2fb822e10dd956ed4188b46d36158a0402ac48cb0d5f9f508ae9a2e55681032aab0c185509560aa6f14a8532fa22296618094a64c40a284700510dd66281ead053c8e4189e18a094e20da2a6af890d3019608949ba04499e945a4c71a8125b0d5890ea6084840462a39a9c911cb6e408d34a03467b932a3272829130059288c30e8)],
  [(96,25,0xf3b04b787a153b64095ca68e6ddb4136d487935ee06f974148ca08c363a078f0d218d7fc9a1bdd41b5e4a4dad283c364c897a9d203d2e835a81414d40a0329f5205cd621da5242ad20a9868ed0f845a84d61de0ecf921e0749450b958099ba920edaa0975e38732cf9391598364acc9874c5091a59029d18832c8200333cb4799b9a0dcd911066b41f132a4f3978a39ca383444989e424544391dc0988091c03fc2551da4710ea84d875a00e3368c418b0c38a022884ed16425889611d213073828c39c3241aa8070d327106003881fd20c0f80b207347202a874814c0160a60a204226101f12880d42ee06611602d039015c2180b010c05681602944301620180a40ce04048601f10380dc29c06522c02a00a01504900a920805821402a10b014203004881802042c00e016),(96,27,0x9b10323361a2d66be0facd6d066975d0ad2d8c35a57d433ca84847925c02f24a085e41f0d8c80e8a690200ed1ff0752392863c6884e08cea1e9195a75a2f1041c5ba4e18b340cd122405e23c4d3c33a16585a116d096039a0e0250c1b51b682208c901584c60112733fd01977ece14cfda409df934a33d8e8d67aaf36ef3b8529e650c9bcb2157793d146f0c03c1db84f2b9da42772a634ce51209dc440ebb7b81276f323e8de4a719bc20f9b6464c56a6b1eacb4a7d591402b32198e561442ecc19a6cd7bc8e32f6c4a65e7d12ab9687d16bf0932d301d3579124caee884d5a14d1ab400e35538346a4a83cd404cd3a8051874f743cc9eb245d3b7463a7600f14e3118c9c3024d313449a61c4664b3029294ca65925e243a4ac0b3490888c8eb891d155039a2790e5447502e83a02d8feb0eb1f900c33f008ce7dc034cf7c84b1eee0d2),(96,28,0x9579077951e8d594b01f693f10b693cc1e5915a86490b90f590868b1905a4a4903e2568f848b38f2a4c08d4e1e28b9c9b589a29a68980947880c133873c8f586cc1e7853e4e584c7137847912783b48d480e70677dbf0877ca40e57bdd0d57ac4134781e1a777f71c777dd0f6777f0d776f016476cd88774a09e67486483736e83572d688572b296772ac1a6726e0e071729f770cb8976f188746d911d66d8b0976d549456b9695469e402769c4966682424567749b666ea9f6660520765da1b6646284663860b162da9c4627485562204c161908a761341f26132915604c4655ff84815fd20b75f5c1175f5e0e15edc9c75df71d45dee4c65d929055d080f25b870365b381b459360c7583e9a5582498558128e15732995565d8f6562a8f255c00135562037546c1665378036530d8b7529a115521424650e48e350d414b50b48664fe58e64f849b74f740874eb00f7),(96,29,0xb44fc5b570d8746a58d2af5096845a7388f35229231670909c7384810999504eacbbc469e5bf12ab262c925929b472c8faa3d2424c3ef1ef30c58f3112244c6909624de36f0d208f085f8873c26e928e11ac1ed053c4058294402c0d3812e06584a902169d4803a253bd601295e7d63ecf0780b5757a8f2b9fa939dce5c986e11a9656f4a4fa379c85d1b634168daa64856ce1c53b61ea5d9acb00aed32e1d0695447bb4741115a2ee1a8d004956645103bb20b0391881a188c40a9c561a3412b07a0655836642ec1621675ff447b2fc1465d7af51e2bc692155e198e22ecda49d76550eabb081b75d6646bae0e86d56d950eeb6a50b758ba0eaac4f20555e313aeaeec424575f902ab110551557d32ea9818a654648e2aa1ba2dd4fc01eaa510937521b8eaa8ef2295451e32ca2284c450c109ba857a15d40a48889f449b14f7307a26b3a4d535081ae9a360e74c510d9a626e39d311f1ee97e2257),(12,30,0xf53347dee39b1e7938485561748175833fc3ddedbe4477b5fc75dcf8c9776bb1131da5fc86566cdc7d57762975)],
  [(96,25,0xcf4ca8668e0ab33345b8d59acc584ca5d08716d7d8d16a60d1b24430d8306a2bfc1d35fb9a0afcc35556c39298e9a14b6ce9a54c54d1a26927769233af9a59b50eacaf92224392a320f0c58acc34c3b114606f8c700524d7e2cf63eb8355f2904af7e0e07bc2743d8f301ec30c6f009e4734c6838aa491b97228cd49a862cc06afc86b171f452b098e957a8f02b912055233209bdcc84d3495256e2b11f09808f4a0446f4c8a19a5310b72aa84f90c3f44919f62854f9584073a815343d1099fb0accb63d06579843164d094ca1aca6041a527c0227de1193006549583ca4a5185246c8211286947db2c63cc9611cc1220de263067324a300c6916bc1187c93203a03a015682b07a22803204541222220881a103e0c881d86340a322002a18c014490809c640043222003194),(96,26,0xe03a6177ce490df025537b6805dda322370724cdb9c3336df960dae30ab69a829d9f89a3613155d52e59348c9c4d19a18b4614c1d06a39334ba24cd067972a81cdca6e4171d91e1c6d330713084dc4ac7131048a1c3dc8a707ea55c02f02af29868bc642a2f05ca0bbd86a6e60a6db915226db50a4b692742d6622db2a2896c76a28b06d346bd7215ad56086b549e8ad3a4569d88c4a68a216991a45a15a25682f0a19ea2436797a2c9c102a66ff2059b087b665d260984a84658a1d4949b1aa501c5193fa1464f0c4393b32424a108d91064ae3cc0a58c57326301c0b8bc718215a92084b1286117411811a9860034a97f569a5fb6c227c023b5ec6c037aa8791de88917792835dd9c617636941d7580c73b4995cdc09572ae045c7a1e971289b5c229cd6fc0941bd796a6e12731ab3965692a355a4798d),(96,27,0xdf2f11bb4ff0a7660e406bdc8e1d5d9089aaba4a7537870ea499c5d47f811a46894747ee00e6dbcd1cd970ab97ba5af2f64486523ca1c8759518bca98315f50661fcc21c3e442185f83b2fea4f4def94e0bbc1903776c3b6ed5528dd7c1ccba5b1296bc3026d28842d919214b12244b5c41326b4d914564cc48abbc88156fb126ad3c36d5448e5aa2282151772269d6608d215962a376459430712a855468cf4acd09dff2893b5f3866ed0a8cd72c42997b8c532af2465f4cf04b474e9964788128c32a6502ce8c9479d4926f1d9232314242a4d6c7811ad8d0b82116c22322418e8c415860879d3c30d260b61614a2c11aa54817a1d10064335fd51063f149d57c990d8f8e47b1f0dd26bde1ce87a43850f356315d8dcd4bb170ad756048ae810845cda47039a884573018d6e463105c88c1138f692271e332ae2d0885c20a503815a05),(47,29,0x733125b6f729049404b864971acb4bf81a9b1f52f498e6778a8645e466b010a9957d1d1a8bd980e55e4f456ae8c6535744b0a8abde0ac5124d32280867b53f358009cc92694d9dc94265b898532bc4d896be4e14b37e25a57c24b12b6714a95642544a5dcb624f52051273080292d3850483dc16240788911f0d0988ef18654660c6622d2a5a10a1e4c882f72554100c96a01a0230f2751d07746a443b8c6701dc292a0eb1b4d07355a14)],
  [(96,25,0xd5c8556a104a748e8239f0508cba304e550907297b05913a8bc5d340e2d182307415382a122bed320defc506ee92256fbc13b4d0a4d8a08a6b2d229571985aa528954c4aa29c4a134956c8a1d942d08d22675eca13886519ad106cd2622a5c2d132ce481943816c8c154633611b18e4c1876a9042ed542120d1107c4a37e8608be7caadeda882f1ce01785604bc104a9df830aef1e807778a43884705b2a580d8408c696095b49982d9caa50ccec8165eb01b2408a9908b02c3320b60ccc5af630054a5816a1a42b4dd2a0a6ba821349c1297f0ac453255a259489056352806d813eb4029d3ba0cdf49806c552135328099c1440c9cc925ecd132b0a9593e952093635445b52a22d48211444a07a75083ba6401d6a148d0548c67ec522475490c950584c08b4188380076d11),(96,27,0xa086d07401b62a7e740a4e94c809ad901b32702ae5d0112cb404a292383471f4242a3e50a8c716d028e0e9151866a16309064c5e78888914451121d026210d06c3e31a5852ab44fefa431fa1b60be715a17b6a14af39d501e5b364bc0fc8b76c4312eb4540dd3ea05ba33e11739620ae6e9429c98cc538d941371adc16e140b05bd5310b79d6016eee516d645145a7a164b4a5c036922492cf974299f296433e162a6728d54ce11845986f0432652a96418342c81d84d8e38d13147205605fc06c0608ad7c79162f71d105e7a842bcc900578eb142ef8d005a7eb56b1909455d38642b872aa5682306ab1340d447cc0a83f4c94f1511897dc0ad2c7309254ec824a4ab82931112524015223ca123468a04a8c4f449149405a280a0544c22a087859210e52889f7288d3ebba0279a0940f072d19d7b28d36c24286d77228d905061ae020c),(96,28,0xae7d58bae08583ad1b212ac6790ba8fc4a1a59b483a40858aa27428a9fd3e819f229119eaa08a9ad4a8d992f18d98ea0ad9857a09963d289926cd0b910c2ac90c3e828f7d0a48f5d8858b62905888a5a987b34a98741d8b86e7112861fe1285445c083fa089831488b82ff08b7ff16237ee7d087ce06227bac6a87b3848b7ad528c798da15794aa14793ee8a79041c8785268b77811c9777841276bd6a27657c897609a8c75d628873b658873ab20a72f01ad714d10c6e616026e354a86c8fe8b6c099016bc218b6ac71ab6a02682688840366ee12c668a5c9668690365f2a8864fdd8364de248647411563a348862ea125615e815615e908612e113601e4c85f9ca045f63d095ece50b5eb35895d461815c1410d5b5660a5a366c058f14aa58c512d58902a5561208555fee1355910a854f75c8543768a53e7423531151352989835231529518fc12518a5aa5138450),(41,29,0x195ffa13c8276c4dd8ae632db654234fe0988a0af4c6cfd2084e50b10272815d888e9b104c47a08561e9cd470b62d808575c44c0716625f3a1c04f6fbe887942c89bc0a320dde10d52e7476a17233b55b9052a25c144350df38a126e06315b69d8691b09d910d7efa8a6a22744b3bff8298cfa314c4ef1ac6125c86ae4526116e6cb40b6ad9155a33484acf2d6a1631655aaec8a0a)],
  [(96,25,0x825a88c0921c6041360ffe2327c46a9bca85dde41aa0f0927077e2a3bb1d5d1caf3f2e5516971183a362e559a80ac4d04dd065b0ccb27e6958c8af0c091615ea4e2af3490570c284b7ad765608ea292894d4461a69ab8f24b2131257c4cd2003308d8560438eeb208c5d4fa72cc7b52523d0aab9da6488e91b867489a13838931b6c900d8d3e666b1393194e217cd45ca502a84e816426acd1931e4649483724899622254a9907e50c802a823c18761c49198dab514618acc2fb93217a6b40b2e5045782102b714514c89b09b159c4ca4cc1bad750dc03c06924dc3454ca18a9d30c143c84425801e04ea0e916305ae8b02ae55c152a240891440406a201984900c7212059149026898811e4d0058a0602054000bc94005a480026270011930006a88002b4c8012a28001d18),(96,26,0xc96e7672541a9c6e6163158256c30a5230b11e3c11080f03e140c0c675702e171bdc970aed21d6bada95ed5ba45b3de4a6cd91a8b1c471ebea5d7ae3830eb4d579aa123ce9a0974a4a469e926170a0c47a68145549e620ce68a12797f84865a1277962456656f1b292807423faa168ee051a3a5dd28dee6c63089518b634562aa2768a069462761c388586d212fa50816a596054075813e48df679c97cdb521f1f0687b3c745d24a4374875c1ce5260735c6e1ca8214700f595befd516f13509baa9736e864d5b9ad716c1084daee947686d56198a55965617618ca244629e6cd80e1d75ece4957681f15c965e169b96859dc1c9660572584550d5a4d64568459d5a054654ca8454bda1751ce1c1465032510e30942b9b64f5b4cd2850d8497d5252131c1478662518755244a67a110c15542bb44d05bd19),(96,28,0x9b028539819855939c8d48f3f2478c4a9e78a82ad5875f2d78237dd980d82d1794e05470c8a026b492f26b278776a5d856697721568c984868c35d168820d56636dd5649398863a38d763039d86202df3617a05260f1d695f470505e3e8d25d5da725cf8d635cc8ad35a70057577d9c657002745619a42560e1e65569573530d01952249f550dca6350bd0d94e6dd774e331b54dda2c34c4a9184ac9a12499b1a2494b0d048a9ad6473d561467821045e4ad045669f0451f9a6440a2d2436f9e2427a1e541a4073418815841522713ffc1763fdf8513fc79523e329793db01a43d709a03d480d63d141f73c8b9b73c1b2463c0b5f23b9b1f43b819503b7c9723af25d43a1a9f639b19e439921e038ea81838c755538969e1384e2f337c09d236101f835f104935e81f235ab255352c85934f51c234f4dd334b0ac234a2d56346c261344206932efa6432e7a67325da73),(5,28,0xe7391c8d2c38d1cbb29c0ca292d4bb6ea54)],
  [(96,25,0xb2102558efd22c31a095ff703af3029d5f0e02ade41b518552a5ba5152b90927c20c13c1c8299a9a1cb4912240ba071fab858e6dc0c37ce0e1a2a250ba451839505c06ac21f77c00f82d9279e940bc3b881e13d44ee2f097266a03689a81aca2a0d6450869062631a39058c1e84c292415fcb112f4c2156ac504b07e0157e7852b42925591f0aa92c62544488a89fa013788269b740c4c67a2262da0d275d028f968247af31230e8290ee8168684a0423e10211a511084e1a80e5023dfc291e31020eb540274e148395fc09c7e290da6c866cf45035c2829a4492ccc650865de0b304f051825c00c064125c55422da8a915edd28abce044e2c49211a30103cc007c2a1435491317e1510bd498846af061a9c450c6aa204b5e0814da0205840a024912011dd0c016444005062),(96,26,0xce0344f34c405ccb888328d842c89a50f20a44dc7a78171cab01c63791711d184c2d510703ce09c0ec643037a64bd5e90ef3230aba53102e81a83b6c3a92dae780b6a8d02d9f704b572c12d43410b4d752ac68403b07aa02be9341ae8692aba1104ac3ad32a97342a64ac0a92e602a42614687bd0b9edf24e77faa49af591269cb0b9a7520266c5509957922590910955fe124f2c1192f79324a484b904b2423bbd0d8ec2d2a3825938d289822a964d8a7093626c14987efd061e4e0387210121a904385f3642171c12841792604c1457f82915f04e647b4720deb1e427a39981e85708786d929d9f4917624831d77c027227645bfdb036fd6509be6c526d21249b39d006ca4d11ae1c536a85c05a5628567cf6099e05486450e098e644a621760183b38460d28157e9c645cdb4416b9c4b598b821655443),(77,28,0xb317585a87af0ca4fef4da03a7459c73b499524d818c64c85896834d81374817d896847d67f4b7c19b45789f60d72ef34b6e54d516d800916bc160c6752d4c64e97496442a0263a29855dd74425d6c30c5d1b7405a14991597c10d5966c2258d0203585d74c566551154e089353579055263a4c50cf6405048d494f4954b4e6f5414b6814c4ab55094a8894b4a179414a1815149af34846f2b0d440fa08439654d42bf50c427714a42632424230d8441f4c09418ed4540e494d40022a03fab2483f495833f379123e65f053e394843d953053bd1e043bad90c3bad1933b074443aeb70b3a24553390364b38b6543389530937ad192379dca4378ec0d36fc95336e1624366c06435a468533e4c01)],
  [(96,24,0x98488396708b95a853954d99947d65927c138db055896c8188c1b38860b58700b085719381dca28110918024bb7bf4a073a5507288447181bb6f4c026e41536b5d5364d4a364c80b6114ba5cf45058399d564c034d595141ed9a3d21ba3c244437e5513595933145402ec0892eb8812e84b82e3c4529389526c09d267c802288a12074a11f34821f2c8a1b789b12194111d1951159600f98aa0e09610d78980d78620c8d8b0bacb20b10a208a5440878ad08258307ac1a07308807118b06ec8406988a06448c062d420618a505c1990540a804708d0390a002d95002a89c02b09402898302799c01508401498a01519a01558a00c99400c0ac00c08200994000988500988c009d8200a18200a1420099430099920061540029910008a4000952),(96,26,0x9bf806e62d01d989307659e49b94cb1c64fcc9890b024e1f445287180461bc83a867306e15d41483070cdff041c7de52b5f534b07c65189ea94927a63265e170b373fb2cdc62018717e1d5c234326ec2049b938426beb655ae14b96b21551a7d03269dd2a19e657066ec2ad987560661322d947caa65152d19268b15e2b2a57714835cc615163d16357e30295f2590576b2c55b2d91565b1013878bb4cf22a53330b94ca82f12fcc8d4b741d12b44654a1b64926c41947ab5911df47446762f514859b44cf1c1125c42444f191083485418f2f103b0643ff1514fda8433f18590fb909a3e36248f580453cbb548ec65983ac7504e36d55372a5ccdb089935dd224d6497133a6594c69944319266cc3b9452b7550cabe4112abc1c0aae5942a5b294a80c8828fa5c89e8cac279d14c9c6ca4267a6c89868b4),(73,29,0x11b2f0905364030a8c7c05532f78208cff06044e4231a14231d5004b06677d34183bab8399d1e218cdd99032687ed63303740517faf180bed082a5f3fc722f654281603c0eca9d50285346c61297464a946155849820ae449df45123faa1d919ef1cc8bac93a45288712285609111736e886e103440645b21f448390f5802c875bc03839bb59d1cafeb98e10f2d47030ac4380e4941bcf6b88dcc502c6aeb874352a1751a8d2ba8d39d2f46912b7630b0d7417a085c0bc7400c5e2b2e02edac931736a558b9a76cc5b951462ce68651623a2a0aea910457119382b01955156d6ce0ab5d24455859342a89490153a6218a826104528b17428b5852142202889da85d04e5d8aa2724013)],
  [(96,26,0xcbff0272bb04dca371131ce4d1c6851230e448bc2ab013098405c1f838f061423c0f437702744fbc0808ee82c19b60c066d1d451b23118ac6a497b09b156bab498acf52069a3219a32127e7b30629d911766f5443971484e58d212954c08a4e84da8eeb1322c449b8b0f03a1f3c01877d3820ab407827306df2841877c9111dcb419741c86dcf8c1868370198bd2115e311316ef4914ec5211352c5c4cc121d32a25949f016526749d49892150fc41541f135102f4903a81160e4249538f5220d214d23445228cf6cdd33a934cc6a0e22f40250b8b4832dd7044ac64a128651388db4a2215d12c8194111ecf11c7414df1b8533c6dc48e19812305cac14161c17455d4e214a01784e505c0fcc03c3984c80dc42742eb40e08c127022d494080d07020241408091541ef09c074d108162c8d04110880a840c),(96,27,0xf5e69a1e95727bc7f622f7994d9ebc69bdd75f01fa6a846f4a641ae92e983cedd2279d780ff35a218e5a88c7c6830777ca870ef0fc59dbee893b75107f6d8831eda4c05db3c91baf1f15f5c5a6dea72c95d292099a1d8383407e0ae79a441cca78358f8715319722de31d4cbc5228a1874505f0a7200e12f48fbfaa80d7e1104ef4a84adcb0492b6e298d695725ecf4006598c4d8b1f682163af276c59a0dd801018ad5a13f57a9376ad0030d5924e1aaea8255254946a2b26254554c7a7824214d6928e997606d31e482a62381f4abd17e93a60e525bc0ca29214145192667f4a674e03461937793925c00363aa225475301b8d9888f1a0d33231e22bc60f4c284ca927061d0760c0850c174c9f818e242fe0d00dfa4627bed84a07d98146fad9371e63827bc99c4e733d9aae511181c97a0237b440b6dc003ad9d5269aee64a339dc46),(59,29,0x51fc707e7ba44132d954568c1022f3ccfc039d9e41aadece0856a3d62b33b5d11598bc980c1f901c5fcb20b2fdf538d7c3681ab9f3c4d5cb526b2da311495e26144aea601e572c64b2aeec17d51dc98aa6a14965339a2e2925103d46db82ca29509e504ce2f27e4025d3bda8a69b9cc514d72a0f258cd35d2b3843494ff45a4a18a6aa4bb317d24d582091b84c946b1261a35112791a6299a8cd64ca465280d2306307913e409c89e3060435be42a1aa11650c6812c85e6c5d42636092103704cfe1088c7df64863ee022a1f289024f7ed82e7b1e44d)],
  [(96,26,0x907c22a3ec2d08f3eb46329a9388f4026042aa37ef6b81ed600a7a59859e45a52742c84dc730d171b00a5a762d76709a419baa156698845995e12651d85d871685607280d8112565ec8885775e145970449654ac458bab155d7a9555da9814d52065330b0148ea5751e86653fd8194af6a892bd2824aa86212a3ad448e6b092302e2467e0451889984610b8d1732c345c66a514f89a44a8545116e1142caa4904da543fea64cf902143d24814f28a0139aa904e50a223827a4ce0281a374eb18d84216356ca18d00681337a354c4e9922d40a14acf09b2981854a4f10b27da62c9b88512652248925805203488c72fa071b239446b8e971a6895462ba61173c6445bc60116c49085a5a62162ea1058812915ca62456391a137415448e691121c42842f81b096384022391007d49001c7a51070184c0f0605),(73,28,0xfb6f081d98f897d398815bf2d089b06309382a90176ee62976b6209068428136677a8765fea126438202616e8915e5a0125c5180b5b6988558b7a9056232475569ed55563096525f2a151ffad3509e19a4d3c8184c710144c2728349332914916ae14774ad6460481642dc91942978a9415d1184124e963fd61113fa26d13f3b9133e8aa813bdb88b3ae069438999d138781093822898375e99b3748a04369725035c36923549263353da43347a89434292d2334129431b8a463191e953074a962f486552f1ea102e519012e140952cc22442c981082c1fa172c012c12b972d52b8498a2aef9902a698882a0f099299e181296cac7274125326a111b2655a45)],
  [(96,28,0xf401661ef60678e5ea109e4d8711d910370d4e2231d2e9221ccd4638c9dc292c8c4192c491371c44c252c308361c04025abf7d651bf68331bbd889ab9a2639b788238b5ea239b462519b38d232a9f4372a959361a53c398a4bc231a3d8369a35c351a338272a2e4270a2a90b2a2982589d293219cb8311999a329943e4398fd82b28b0088a85357217f2c3587be562173b03526de1272670d092660e139651033961a07295f461195e7c2395e612b25d9031a57e921157d0212558c359510c35a50102984fa098a4ba12314b346494afc2694ae829a49242b046ec21a42782303c386293b78392385c70930da419308d3112f6827a29b0232267039a25443182196219209c2791fad6111f2c2291eec658199461117d927117391921554312133c6690f002180d162290c4e1310bea111087837806fc21906fc319063d25205d825902b51b2013c251014021100cc609),(59,31,0x14c191de6570c3acbd7e077178fc0e72e61d18e5c78c33cb85947196b5d8cb2cd5719c59a86bb8adcbc3ba580a8e629f3418653c24b38a778e3394b528ea288da8c651131214a1d40631418a864282dc5cc502181dc1f03e3093d1a06f278e758c4eefa3b49c82099233cf076467832668cc603289981c371310506745ffc5d84ba749a896ec81b22dd626e458ad4cc4b12c1bd1599c3322b13425255d41de0a8a0ba89420074928230374503a0ae89d9eb8893a4433824ca8ec247ee0ca48c9039090dec23a21a5857041bb49448268138903dc27820060d703f4e94e47dfc0cd0f4ed261)],
  [(96,24,0xbf4888b9c107b836e1b12d0bb04b03ad8b82a9a22ca90460a6b3a0a00aa99e3069984dcb97cd2096f98595c6118f18918da78d8b5bc985fa8a854388816384806d8677a20b74e1c173f180726b2971c89071010a7031a46cdb056c2e4265fc53648c8c60352d5c73ac5ada8559838c57fb6056cf8755865252a724512be04dff8e4d790941eb6141724b4128e940680e4012e83e90843cefa83a7a2833eb412fefc32ca44a2b5183252ec324e4d3238c8621f1a120cfca207fa51e678f1d58871b6d811b588e1b15c21aad431a07061934ca17610e15f9c815b789147da913f8cb12498b0dc20f0d9b0209994a07ffad055d690280c0022d8a0212240206a80199e100bb25008542007ac1004eac003ac90032d20024d10022d00010c80004c2),(49,27,0x48980a5842ee10d707a055aaa41a6e04484aa1d26911008518ac2820935043fa9c267f082b4fd5b169f7aa683d3881278e5d20e746809cdff21359c4926a4f5a0cd0644968d7282c07c4a574c23cad6a5214fb0a129b8292521a4b0a3324913b72a027007d24a85c3c93b841109fb0c211d81a41b1a2c8160868f740031edbc143d0210c7412f40e774e01ce88c237aa5006af0288ce90291978e963164a346243060c14812)],
  [(96,25,0xea34b4f42a24f9bf813ca6682e168c0f0a75637f4933beee53de0f11ee2b4676e6231b6f263dad321e3a484f00ff077b5323ba08345bd54a6d7d2b3638058afd63054d08169b5cc14a8182a4cf49d22d5868cde234334819ff041cec26027496c331930197af00c995c821ffe42fc8c827e3231be1858def9cc2f6392179e722bbf985dd22caee77d83727e44352fd8da6ac22d2c65566fb81335e8498b0f02c58523610b10af49065753b20ac3d2855bba0a9ce16540fa409db2834ecab02298c0d0fe04287528042c7a920bfd0d0219227fff40385d311c04e40db8844645b8231e63497a0854ab54a453f1082862c9936dd889066843e01681cb1800dffd806958c22e1b221703890a606443cbf221dee420d80a40608a44278cac10e6400825a8834762012550200fc29),(42,27,0x3464523e85820298ccc452a7891a44c90b442c023842b6a7042f81a06a1c9bd3ca5074d50c4e94781dcb8b89b7fb7926f4a324dcdfe01aea510338a09866fa112cdbf125943f2a30b22415d96332b19f9455ff72228f90184e462c49578489298b0a24a161048d8620914c0a12272a4a39dd9843b4ea07fff248f4a5491e6da033c8e89077f6a40efc0849dc0d89)],
  [(96,24,0xecdf03e8ec98e4cf98d7d454d66123d2572bd18489cf331ac7b3aac73ca2bcfe16b7143bb703bab47babb2fa55afcfb1adc389aaf732aa1e99a9f1b3a8a2a8a80d2aa7ec39a36cba9cdf049bf1b99bed8b9bdf169aca6b9a8d8299849b98284b941a798dbab98cc22a8aa78084102b7dc87a7bc4887424aa71b4926fcf836e39a06cd1146bb99b689ba160bda860a0b1603f335c17115c151359c017567da35534a9538a1b5204684dbb1849620b47efbb46ed9046531940b6913a75913a72b33a3a4537561536711735ef0531e33b31985b31925a2ecb992d33b82b2c46289a7826e33122ada2226d3822383a220d1b1f93921ce84a18ea56169d0a16593a14f31513b014134a440e91390d806a0c618108b28b07af93077818001cab001657),(33,27,0x437824959a2914b0c028d05aacd1f2a9883ced71479d6c40f37b4d1d70c1a379d0325dacac8b40f2c16552072c43f605626284a92f3493a85b2273b9044d621649aa74992da3062496d7648bd4c08cf023907810720ef96041d6c4880e2d48fe3d0b1f01cf63cb2a0c78471c0ed58b8)],
  [(96,24,0xbfd1a9bcb4a8b68b69a391cd88f6358859a081031580874c7bfa88712ead6e86b06ced2d6a7c4869cf30657f8c58e15158760e5742525715cc55334653f5e151eb4251be505154554f97c14e70ec4e25e84b6a1648269047c0c84712c546cea1463924444a4a4372d140a8563f1bce3eab6c3dba743d9ec63cb2853b15e43b0e0939f56037b4c93785143627f535ed06354b613206e0316fc2314f2c3100453093752f39892c39d52bf6292bedd62ae2f429926528609127d43126b6a422ee682239862229f01ffb8d1dafa51c20b11bb8961b58ca1ae2f119ad2519888a18b63418359417da4e144c9513c2821149d40fec920f1dd00db8b40aeb2808b249089dac076ee505cb64054a4d05017003a2b502ef7101b28e01afd200f481001e41),(9,25,0x1b781c4caa4aa5c77f021763dae99a44707574b5341b5a58024c75684)],
  [(96,24,0xeb827be9a85be5cc6ae4699ddc7b38d59c69c44e61bdfb8dbb893abacf3bb52719b3db1aa5c659a453229e7a4999279c8e113988f83b88e98c88b073811a6378610d738931725ad37188db6eba4b6e952d6d586b6bf10b6b5b356b426865e93c5e771d5c8a5358ad8957439849163a41118540c38b4061093f48833f33293eb2c338d72a35fd9231cd88312d1c2de1842db7212b78cb2a572c2a412b2a112529828b24c103213a932119232073812057931f889b1efc431ed11b183d1218190517ef1317d0d817cada17c89a1786d2150cd914c73314b13213d492137b9412da711182d1103f150e9e510bf7830b5b9b0a8b9a0a40790a0e780853990786d0054f9101b18a01a28a01a4ca01a2c800fec90054c0005482004ac10029820028c2),(4,25,0x93e5864418cf61f2cf50c0795)],
  [(72,26,0xb38891a84114782f0419f5f7077947d19e50c47745dd0dc8de9262cb50961e88357610a949f4aa49bf8e0fb50b83dc840cf3bab03c6f960ed428a39edae8d56533334d2c8c7564330d0c4cb6e1222c8f948b034932aa5b68a80d5228c9b08a2275128654089f3c8827aea609a2f5025fd5048c13232236acc87d51121b9d147590ca1d572686ea2a21b2fc406b385a1aafa0469bab1197faa06384a017590e8590482156c14c547b0114c3348505cd81237284486f12111128c3beb310edb4803aa7320e2c340365ed10bb824427d90506b354c16d130057f4841492c80470b4c0c64c00200b0c016ec1)],
  [(60,27,0xafb2ceb421c9dda42959b0748b7529eb6e9ba7add2ea8d3a5d14974a7394e90a1a1d13103aa25e197442610e880d61d01614b98a8c77308ba725894a9ca7489994cca552654ce64a61a8c8f5b8b91d80a322edb463aa72cc69509b8cde657184b3722b584d44f788a88548a90ee3f2e1d061e4388e39069f4b90bbb8e614d745c25bed483c9cb206ddb2a0da86cc1af25b0304c5705fa0aa0b4f4d8136e3a02669b50423b0a082a6940ddb9b80f0476001f94c003b158006a4b000c854000eb2c0016218001e8b00030a2)],
  [(57,25,0x12029d0752e29b8e67cda457a4aa8530524eb9232e58d0d51c47ca6b13d26929b6a064d791a265ca8328ddd19376e50972dc24774711ea60a8daca4c6b6164328386186b618c14d085b34242725a613285a07784d8332fe015a2330ab25b84de01c21b92e0d07270602ea82ef2581576b207ec7503bbbb816ecd40b498e03ea2201786b80b410402aab00100e0004c6b00151d8003de8001866000b2a0004f2400238c000ae50004b200005100001ce0000c8)],
  [(31,22,0x32b9ff818fddd8caf4a5178f587e2dacfca087b26f33c8556b1e8c9c714f31a45bc6025f1116d8371b70b0a8c2c3330ae8f82abbb0a88ac296760907e803467007fc8013e300433800fae002b9800b620019b8001ea)],
  [(34,23,0x3d2606d4f32f49cfe88f7828fa9a71f38eb39fbd45cf21c6c13a8ce2ff16ddbc29caf852a2a8a4abc123fba22b07c425cc8823730f0afa1cb0ec3695b86107a09fcae0a63701320781ccdb039a340356580677b00474b002edc0056c800849800552)],
  [(30,25,0x2e44bcf3212e66b0fe3303ff893c8acc798c673a94a39d40b8ce79f4c6d1f9734966392622188f016c408c951fd0340fa24dc780c4e35cbe81a86930b291184ed1282758870e4b4b06b32d02be76e12336904be53824bfa408f16a02b136)],
  [(29,24,0xf97c75d73d35c0bcb5a02a489e71a37e0e834fbb5833f434334e6a2d3d632be7b4298aa2281e4b27b34a24b355239c8b22ae7820b3791f7e591e4aab1c696216c34914385407f674064f690646aa04598a01e16801896b)],
  [(29,26,0x221757351e9ccd44d562441aacd0ccf6341726ccfc1b6a3821d48b8cf722dfe508a98b9327b2dc49bbd31200b528725b431bee644651d511898ac85423b1125be483baf530b8fec02a415009b64c811e64a037b6c80cb97002aa9a8000b30)],
  [(27,25,0x42819855ee9a4a21e534efb61a70238525793489b7da3db10d1cb9f04bf9ba65f4aa12d84e8945ae288fccb44071521808ac0bc3b28545bb029475111c78c07fbd283f8b841f0298079328030bd0c14f284056ad0)],
  [(25,24,0xd042645f28aa3e667031c06931147930c07130bc6128f870230261229e7119da6216546515b06d0ab2650a087801224400f25000de4500ba41009858005e51005845005851005a42000449)],
  [(26,24,0xc279abb97cf1a7cd3381c32b7d5f8b6e4d0b6063b3511ff14b5be945b06940ce0b36ded13694ab34cb13298b6926d4e9210dd119b22b18fd911867b11381930e948b0115c900cac9002c49000949)],
  [(25,27,0x435162b69e2056c0f0a2d2f6d51a20920b3e4ed1276482acd3135598c730a2c10d9258029249ad345119c749202d5443fcbc2c78db550dc46091ac4d4230988a447598488a4ea90d8755005c042c03c259005be48)],
  [(25,25,0x1b20b1aa6bc8dbcc8069ae3b467e89863571c89a7c560d246b24e6ad126962c9275d1089ec363f3a191a70a48cecd0453fba2289dc4135cc98939d203dee3213214c07f9d9833de9813daa207a5c1)],
  [(23,25,0x47544b1975e48aa11b941f7c51f78eacf4f34656fab9257ad50da7ec4697370332ba9193cc18a306884fd0782706b80a59d80445e0820b3420fe93c0168c58035ac4005468002534)],
  [(22,26,0x8f206c5ffb8a160ab2913e8b933a34868ca06312e07acc8b6013217bccc84789b1a5146045759a0ea3c6c38b8190e12e602c73580a8ee64217cd9042af440b2959020168c0328d8)],
  [(22,24,0xe84d2ae76bcda1aac982062e788ad1732cc5700d8e6ae1d25fbe2d5f929244bf2c3d592936f0d034533129c1c829b1ce2790cc2658ca22de30192126102d320e25c1)],
  [(21,22,0x356a7cbe25aaeec79ac27f50ac383f7af0fabf53c26f4cd0b92a07c0a19351e7bb4749f41c91945b5f1143ea84eeb108fb8817e78007e8800234)],
  [(21,24,0xa513d07880d743f9d53c6d563813c7377ec528685725b7d221b2542057471ebcc21a20d31008d10b51450b2fc10b21c30996d408d3d603425500f4c400ddc6)],
  [(19,23,0x1b098c285b9949b7378625e8f1d0c5dc1d3354a7347e2188c3ad8fd1119e148d37bda2686b9ccd17118d3c925a5ae47a54c79b3a807c15)],
  [(17,25,0x1a0cdcaaf3a6d55ce74e06d1169aecd14755c1a30106d0a91b6852dc93f87ad1dbe54c8e99964544d918102d8a2dfa42e79c21170e8)],
  [(15,26,0x2820c2b5ecba4d23522b4610accee4e3333c0a0c7e1eab1d134cc724aa31c4c4ac64868b15d62cc382a1308e848c201cab)],
  [(14,24,0xfa3585b1532583e4316ed3136cd1835e54325b808a52312b37678b29df8928f33515cb3314382a0fab82)],
  [(14,21,0x24ec5eec36e54c7aa76fcd1c2da7666b31dd3106ed0763ca1aeac0cf1b81519c016ec005a4)],
  [(13,23,0x6ca46bced5d735432e4c73dba307362a4e292036ceb92599862b32b4f264286c2422983dc5b)],
  [(13,24,0xa0dcaa8a91c874a89a744ce870cf9864f18a6080d851555849a9da431b1a4224ca3af85a20bbea)],
  [(12,22,0xfe8171718d4594bf5160552c52dc7341b1b29e858bf914b078453360fce7c33598)],
  [(12,22,0xfd0cc7444bbc001e2e9fb08d49c9c8a7358c3e55ca3a46a7ad1a4e83de1a4226aa)],
  [(12,26,0x89706d5c4e4b564526515ab5954e5d45109353534456d0add9d1237b54473313412b24540f18b4)],
  [(12,26,0xb072d41d813185c2ac453e0b513d68d649f11192726564941b582036c647d91510f6ac402fcaa4)],
  [(11,25,0x622f3c6de90e2b0226344825897c798497f44a3ba0351a08928a602d447e06205a2a5)],
  [(9,22,0x2b735b928e6d8405d40a64cf2259069d6816851024d5404753)],
  [(10,21,0x3a9bdb626a3a83b5abd1911ee5e8132c3d63312cc9c541ca0d26e)],
  [(10,23,0x36a957516ea55e7f489d269920e9b1b202e2205581c6eb41411900baa9)],
  [(10,26,0xb9b863298098932eb730c62dc829ee4c4a33e34287c7247715d11acd3245afdc1)],
  [(9,24,0xf616b27d97b36e003352cb324550b1422cc82f80b0255aca100031)],
  [(9,25,0x1627d79ab143eba11df1849cf0c19b6d566fbaa49a194ff98e844db3d)],
  [(8,23,0xb36d82f1c345b06e22a05c52fd5805b3f506766809f0d5)],
  [(8,22,0xee97db9db66e753c5ffdb57a019dcd0b76570c88ab33)],
  [(8,23,0xd5f248f2e88d080911f6b2737104a60f4ac4551503ca26)],
  [(8,22,0x923576097ad43b474b3c392b74f4a6d352171543939d)],
  [(7,21,0x7542b15b8fe65dfa328ec94e7b87fc763b5cd)],
  [(7,20,0xbb64e869df82dbd7d9cc6c1db5bae93c38a)],
  [(7,21,0x4c699e16b2abd2de47fe7a152b036c4c06dfd)],
  [(7,20,0xcbc497e4ca416ed3403c3336e2a8af2174b)],
  [(7,22,0x31bfea7a1ca1205d8172ae83a48a09bb68041f8)],
  [(7,22,0x39d1b3b8d2ca3c0956552c5746334a06e49f0a9)],
  [(7,27,0x103ba9c8e5a3029c690722296d0a43e70148159380b21485)],
  [(7,22,0x2cfd5aab11e80d46a02a5240645901512405559)],
  [(6,20,0xa71e17fa65711e27126349be441260)],
  [(6,23,0x23f538b5b67d46406a69f9949cb168ef839)],
  [(5,21,0x1d43d57dcea002b4c016a400a42)],
  [(6,26,0x8b0cb4dd558d7574cb1d3572e508c225c108287)],
  [(6,23,0x26ac56a5cacd46335e17c2a42f1d58015c9)],
  [(5,24,0x9c9c4a4481433c8bcb2bb54b204e53)],
  [(5,24,0x8915293138432636b42634a41f1aa5)],
  [(4,21,0xdea51d6fe0d5ed0e165c7)],
  [(5,24,0xf7c8e49b62c463b0c53b0a653268e5)],
  [(4,22,0xa7b235632632fd14830193)],
  [(4,24,0xbd5b8f9ad93553fe87006c95)],
  [(3,22,0x283a875d2328900e1)],
  [(3,21,0x5537a54457010479)],
  [(3,18,0x304fd79e2cfc9f)],
  [(3,22,0x3d0fcd55cf386090e)],
  [(3,19,0x12446d3509a07fa)],
  [(3,23,0x1803d6da914d9a051b)],
  [(3,24,0x8836c98500317d48b1)],
  [(3,22,0x24d2c775669cca987)],
  [(3,20,0xad99b13d5b01559)],
  [(3,23,0x1a04c6eaf24dd23a99)],
  [(2,21,0x328844a4de3)],
  [(2,20,0xb55bc4e4bd)],
  [(2,20,0x87b8b8608a)],
  [(2,19,0x287259da89)],
  [(2,23,0x2b8eb1c6e3e5)],
  [(2,23,0x298ea88c6e55)],
  [(2,10,0x9e475)],
  [(2,24,0xc2c6ca46872c)],
  [(2,20,0x8ad2700aa6)],
  [(1,20,0xe2a8d)],
  [(1,16,0xa7eb)],
  [(1,21,0x1bc5f3)],
  [(1,18,0x25ccd)],
  [(1,17,0x1abd7)],
  [(1,17,0x1c53e)],
  [(1,22,0x3f58da)],
  [(1,22,0x34994f)],
  [(1,21,0x119f95)],
  [(1,15,0x5057)],
  [(1,19,0x63315)],
  [(1,20,0xa3723)],
  [(1,18,0x3b97d)],
  [(1,19,0x5b72d)],
  [(1,22,0x21dce9)],
  [(1,8,0xb3)],
  [(1,17,0x19d7b)],
  [(1,17,0x16193)],
  [(1,19,0x5705b)],
  [(1,11,0x7ee)],
  [(1,11,0x40b)],
  [(1,14,0x23fd)],
  [(1,16,0xb436)],
  [(1,21,0x115ad5)]]
def rowChunks : List (List CertificateRow) :=
  (singletonRows.map singletonRow) ::
    (chunkedMotions.zip rowBlocks).flatMap (fun p => p.2.map (unpackBlock p.1.pairs))
def allRows : List CertificateRow := rowChunks.flatten
theorem allRows_valid (hmotions : chunkedMotions.all motionCheckFast = true)
    (r : CertificateRow) (hr : r ∈ allRows) :
    BoundedRow r ∧ Congruent (proofRow r) := by
  obtain ⟨batch,hb,hr⟩ := List.mem_flatten.1 hr
  rcases List.mem_cons.1 hb with rfl | h
  · obtain ⟨p,_,rfl⟩ := List.mem_map.1 hr
    exact ⟨singletonRow_bounded p,singletonRow_congr p⟩
  · obtain ⟨⟨m,blocks⟩,hm,hbatch⟩ := List.mem_flatMap.1 h
    obtain ⟨block,_,rfl⟩ := List.mem_map.1 hbatch
    have ha := List.all_eq_true.1 hmotions m (List.of_mem_zip hm).1
    exact unpackBlockGo_valid m ha _ _ _ _ r hr
def denominator : ℤ := 30000
def numerator : ℤ := 120001
def termBlocks : List UDP.Terms :=
  [(0,denominator),(1, -numerator)] :: rowChunks.map (·.flatMap rowTerms)
theorem flatten_terms (chunks : List (List CertificateRow)) :
    (chunks.map (·.flatMap rowTerms)).flatten = chunks.flatten.flatMap rowTerms := by
  induction chunks with
  | nil => rfl
  | cons rs chunks ih =>
    simp only [List.map_cons,List.flatten_cons,List.flatMap_append,ih]
theorem termBlocks_eq :
    termBlocks.flatten = completeTerms denominator numerator allRows := by
  rw [termBlocks,List.flatten_cons,flatten_terms]
  rfl
theorem mass_flatten (blocks : List UDP.Terms) :
    UDP.totalMass blocks.flatten = (blocks.map UDP.totalMass).sum := by
  induction blocks with
  | nil => rfl
  | cons row rows ih =>
    simp only [List.map_cons,List.flatten_cons,List.sum_cons]
    have hr : UDP.totalMass (row ++ rows.flatten) =
        UDP.totalMass row + UDP.totalMass rows.flatten := by
      simp [UDP.totalMass]
    rw [hr,ih]
def totalMassDirect : ℕ :=
  denominator.natAbs + numerator.natAbs +
  (singletonRows.map fun r => 2 * r.1.natAbs).sum +
  ((chunkedMotions.zip rowBlocks).map fun p =>
    (p.2.map (blockMass p.1.pairs.length)).sum).sum
theorem totalMassDirect_eq : totalMassDirect = (termBlocks.map UDP.totalMass).sum := by
  have hsing (rs : List (ℤ × Fin 29 × Fin 29)) :
      (rs.map fun r => 2 * r.1.natAbs).sum =
        UDP.totalMass ((rs.map singletonRow).flatMap rowTerms) := by
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.map_cons,List.sum_cons,List.flatMap_cons,singletonRow,rowTerms,
        UDP.totalMass,List.map_append,List.sum_append,List.map_nil,List.sum_nil,
        Int.natAbs_neg,add_zero] at ih ⊢
      omega
  have hblks (m : Motion) (bs : List (ℕ × ℕ × ℕ)) :
      (bs.map (blockMass m.pairs.length)).sum =
        ((bs.map (unpackBlock m.pairs)).map (fun c => UDP.totalMass (c.flatMap rowTerms))).sum := by
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      rw [List.map_cons,List.sum_cons,List.map_cons,List.map_cons,List.sum_cons,ih,
        blockMass,unpackBlock,blockMassGo_eq m.pairs,Nat.zero_add]
  have hzip (zs : List (Motion × List (ℕ × ℕ × ℕ))) :
      (zs.map fun p => (p.2.map (blockMass p.1.pairs.length)).sum).sum =
        ((zs.flatMap fun p => p.2.map (unpackBlock p.1.pairs)).map
          (fun c => UDP.totalMass (c.flatMap rowTerms))).sum := by
    induction zs with
    | nil => rfl
    | cons p zs ih =>
      rw [List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,List.sum_append,ih,hblks]
  unfold totalMassDirect termBlocks rowChunks
  simp only [List.map_cons,List.sum_cons,List.map_map,Function.comp_def,UDP.totalMass,
    List.map_nil,List.sum_nil,Int.natAbs_neg,add_zero,hsing,hzip]
  omega
def noDupMask (seen : ℕ) : List (Fin 29) → Bool
  | [] => true
  | v :: vs => !(seen.testBit v.val) && noDupMask (seen ||| 2^v.val) vs
theorem noDupMask_sound (seen : ℕ) (vs : List (Fin 29)) (h : noDupMask seen vs = true) :
    vs.Nodup ∧ ∀ u ∈ vs,seen.testBit u.val = false := by
  induction vs generalizing seen with
  | nil => simp
  | cons v vs ih =>
    simp only [noDupMask,Bool.and_eq_true,Bool.not_eq_true'] at h
    obtain ⟨hnd,hmem⟩ := ih (seen ||| 2^v.val) h.2
    refine ⟨List.nodup_cons.2 ⟨fun hv => ?_,hnd⟩,fun u hu => ?_⟩
    · have hf := hmem v hv
      simp [Nat.testBit_or] at hf
    · rcases List.mem_cons.1 hu with rfl | hu
      · exact h.1
      · have hf := hmem u hu
        simp only [Nat.testBit_or,Bool.or_eq_false_iff] at hf
        exact hf.1
theorem motions_nodup :
    chunkedMotions.all (fun m => noDupMask 0 (m.pairs.map Prod.fst) && noDupMask 0 (m.pairs.map Prod.snd)) = true := by
  decide +kernel
def packProjectedDirect (free : List ℕ) (fixed : ℕ) : ℕ × ℕ :=
  let allowed := fixed ||| UDP.freeMask free
  let init : UDP.Terms :=
    [(0,denominator),(1, -numerator)] ++ (singletonRows.map singletonRow).flatMap rowTerms
  let a0 := init.foldl (UDP.addProjection 45 free allowed) (0,0)
  (chunkedMotions.zip rowBlocks).foldl (fun acc p =>
    let ps := p.1.pairs
    let modK := 2^ps.length
    let badS := (modK - 1) ^^^ projMask allowed (ps.map Prod.fst)
    let badT := (modK - 1) ^^^ projMask allowed (ps.map Prod.snd)
    let badBoth := Nat.land badS badT
    let srms := rmsOf 45 free allowed (ps.map Prod.fst)
    let trms := rmsOf 45 free allowed (ps.map Prod.snd)
    let s0 := buildTab (srms.take 9)
    let s1 := buildTab (srms.drop 9)
    let t0 := buildTab (trms.take 9)
    let t1 := buildTab (trms.drop 9)
    p.2.foldl (packBlockNoInt modK badBoth badS badT s0 s1 t0 t1) acc) a0
theorem packProjectedDirect_eq (free : List ℕ) (fixed : ℕ) (hfl : free.length ≤ 15) :
    packProjectedDirect free fixed = UDP.packProjected 45 free fixed termBlocks := by
  let allowed := fixed ||| UDP.freeMask free
  let add := UDP.addProjection 45 free allowed
  have hblks (m : Motion) (hndS : (m.pairs.map Prod.fst).Nodup) (hndT : (m.pairs.map Prod.snd).Nodup)
      (bs : List (ℕ × ℕ × ℕ)) (a : ℕ × ℕ) :
      let ps := m.pairs
      let modK := 2^ps.length
      let badS := (modK - 1) ^^^ projMask allowed (ps.map Prod.fst)
      let badT := (modK - 1) ^^^ projMask allowed (ps.map Prod.snd)
      let srms := rmsOf 45 free allowed (ps.map Prod.fst)
      let trms := rmsOf 45 free allowed (ps.map Prod.snd)
      bs.foldl (packBlockNoInt modK (Nat.land badS badT) badS badT
        (buildTab (srms.take 9)) (buildTab (srms.drop 9))
        (buildTab (trms.take 9)) (buildTab (trms.drop 9))) a =
      ((bs.map (unpackBlock ps)).map (·.flatMap rowTerms)).foldl (fun x b => b.foldl add x) a := by
    induction bs generalizing a with
    | nil => rfl
    | cons b bs ih =>
      simp only [List.foldl_cons,List.map_cons,packBlockNoInt,unpackBlock]
      rw [packBlockGo_eq free allowed hfl m.pairs hndS hndT (2^b.2.1) b.1 b.2.2 a.1 a.2]
      exact ih _
  have hzip (zs : List (Motion × List (ℕ × ℕ × ℕ)))
      (hnd : ∀ p ∈ zs,(p.1.pairs.map Prod.fst).Nodup ∧ (p.1.pairs.map Prod.snd).Nodup)
      (a : ℕ × ℕ) :
      zs.foldl (fun acc p =>
        let ps := p.1.pairs
        let modK := 2^ps.length
        let badS := (modK - 1) ^^^ projMask allowed (ps.map Prod.fst)
        let badT := (modK - 1) ^^^ projMask allowed (ps.map Prod.snd)
        let badBoth := Nat.land badS badT
        let srms := rmsOf 45 free allowed (ps.map Prod.fst)
        let trms := rmsOf 45 free allowed (ps.map Prod.snd)
        let s0 := buildTab (srms.take 9)
        let s1 := buildTab (srms.drop 9)
        let t0 := buildTab (trms.take 9)
        let t1 := buildTab (trms.drop 9)
        p.2.foldl (packBlockNoInt modK badBoth badS badT s0 s1 t0 t1) acc) a =
      ((zs.flatMap fun p => p.2.map (unpackBlock p.1.pairs)).map (·.flatMap rowTerms)).foldl
        (fun x b => b.foldl add x) a := by
    induction zs generalizing a with
    | nil => rfl
    | cons p zs ih =>
      obtain ⟨hndS,hndT⟩ := hnd p List.mem_cons_self
      rw [List.foldl_cons,List.flatMap_cons,List.map_append,List.foldl_append,
        ih (fun q hq => hnd q (List.mem_cons_of_mem _ hq)),hblks p.1 hndS hndT]
  unfold packProjectedDirect UDP.packProjected termBlocks rowChunks
  simp only [List.map_cons,List.foldl_cons,List.foldl_append]
  apply hzip (chunkedMotions.zip rowBlocks)
  intro p hp
  have hm := List.all_eq_true.1 motions_nodup p.1 (List.of_mem_zip hp).1
  simp only [Bool.and_eq_true] at hm
  exact ⟨(noDupMask_sound 0 _ hm.1).1,(noDupMask_sound 0 _ hm.2).1⟩
def checkProjectedDirect (adj : ℕ → ℕ) (free : List ℕ) (fixed : ℕ) : Bool :=
  let n := free.length
  let (p,q) := packProjectedDirect free fixed
  let (g,valid) := UDP.auditGuards 45 (UDP.restrictRows adj free) (2^n-1)
  let word := g + UDP.zetaWord 45 n p - UDP.zetaWord 45 n q
  word &&& valid == valid
theorem checkProjectedDirect_eq (adj : ℕ → ℕ) (free : List ℕ) (fixed : ℕ) (hfl : free.length ≤ 15) :
    checkProjectedDirect adj free fixed =
      UDP.checkProjected 45 adj free fixed termBlocks := by
  unfold checkProjectedDirect UDP.checkProjected
  rw [packProjectedDirect_eq free fixed hfl]
abbrev MassBound : Prop := totalMassDirect < 360000000
abbrev Good (free : List ℕ) (fixed : ℕ) : Prop :=
  UDP.NonnegativeOn adj free fixed termBlocks.flatten
theorem checked_leaf (hm : MassBound) (free : List ℕ) (fixed : ℕ)
    (hlen : free.length ≤ 15)
    (h : checkProjectedDirect adj free fixed = true) : Good free fixed := by
  apply UDP.checkProjected_sound (by decide) adj free fixed termBlocks _ (checkProjectedDirect_eq adj free fixed hlen ▸ h)
  rw [mass_flatten,← totalMassDirect_eq]
  calc
    _ < 360000000 * 2^free.length := Nat.mul_lt_mul_of_pos_right hm (Nat.two_pow_pos _)
    _ ≤ 360000000 * 2^15 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) hlen)
    _ < 2^(45-1) := by decide
inductive BranchTree
  | leaf
  | node (v : ℕ) (l r : BranchTree)
def collectLeaves (free : List ℕ) (fixed : ℕ) : BranchTree → List (List ℕ × ℕ)
  | .leaf => [(free,fixed)]
  | .node v l r =>
    collectLeaves (UDP.omitVertex free v) (UDP.exclude fixed v) l ++
    collectLeaves (UDP.omitNeighbors adj free v) (UDP.includeVertex adj fixed v) r
theorem collectLeaves_sound (hm : MassBound) (free : List ℕ) (fixed : ℕ) (t : BranchTree)
    (h : ∀ p ∈ collectLeaves free fixed t,
      p.1.length ≤ 15 ∧ checkProjectedDirect adj p.1 p.2 = true) : Good free fixed := by
  induction t generalizing free fixed with
  | leaf =>
    have hp := h (free,fixed) (by simp [collectLeaves])
    exact checked_leaf hm free fixed hp.1 hp.2
  | node v l r ihl ihr =>
    exact UDP.nonnegative_branch adj free fixed v termBlocks.flatten
      (ihl _ _ fun p hp => h p (List.mem_append_left _ hp))
      (ihr _ _ fun p hp => h p (List.mem_append_right _ hp))
def branchTree : BranchTree := (.node 6 (.node 15 (.node 25 (.node 10 (.node 8 (.node 23 (.node 26 (.node 4 (.node 18 (.node 3 (.node 16 (.node 5 (.node 14 (.node 21 .leaf .leaf) .leaf) (.node 14 .leaf .leaf)) (.node 5 .leaf .leaf)) (.node 16 (.node 14 .leaf .leaf) .leaf)) (.node 3 (.node 16 .leaf .leaf) .leaf)) (.node 18 (.node 16 (.node 3 .leaf .leaf) .leaf) .leaf)) (.node 4 (.node 18 (.node 5 .leaf .leaf) .leaf) .leaf)) (.node 4 (.node 26 (.node 3 (.node 16 .leaf .leaf) .leaf) .leaf) .leaf)) (.node 26 (.node 4 (.node 22 (.node 3 (.node 16 .leaf .leaf) .leaf) .leaf) .leaf) .leaf)) (.node 8 (.node 23 (.node 4 (.node 26 (.node 5 .leaf .leaf) .leaf) .leaf) .leaf) .leaf)) (.node 8 (.node 4 (.node 23 (.node 3 .leaf .leaf) .leaf) .leaf) .leaf)) (.node 25 (.node 8 (.node 10 (.node 18 (.node 4 .leaf .leaf) .leaf) .leaf) .leaf) .leaf)) (.node 26 (.node 15 (.node 25 (.node 4 (.node 3 (.node 23 .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf))
def allLeaves : List (List ℕ × ℕ) := collectLeaves (List.range 29) 0 branchTree
theorem allLeaves_len : allLeaves.length = 56 := by decide +kernel
def checkLeafIdx (i : ℕ) : Bool :=
  match allLeaves[i]? with
  | none => true
  | some p => decide (p.1.length ≤ 15) && checkProjectedDirect adj p.1 p.2
abbrev CL (i : ℕ) : Prop := checkLeafIdx i = true
abbrev CheckFrom (k : ℕ) : Prop := ∀ i,k ≤ i → i < allLeaves.length → CL i
theorem checkFrom_step {k : ℕ} (hk : CL k) (hnext : CheckFrom (k + 1)) : CheckFrom k := by
  intro i hik hlt
  by_cases he : i = k
  · exact he ▸ hk
  · exact hnext i (by omega) hlt
set_option maxHeartbeats 0 in set_option maxRecDepth 180000 in
def massAudit : PLift MassBound := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in set_option maxRecDepth 180000 in def l0 : PLift (CL 0) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in set_option maxRecDepth 180000 in def l1 : PLift (CL 1) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in set_option maxRecDepth 180000 in def l2 : PLift (CL 2) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in set_option maxRecDepth 180000 in def l3 : PLift (CL 3) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in set_option maxRecDepth 180000 in def l4 : PLift (CL 4) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in set_option maxRecDepth 180000 in def l5 : PLift (CL 5) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in set_option maxRecDepth 180000 in def l6 : PLift (CL 6) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in set_option maxRecDepth 180000 in def l7 : PLift (CL 7) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in set_option maxRecDepth 180000 in def l8 : PLift (CL 8) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in set_option maxRecDepth 180000 in def l9 : PLift (CL 9) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in set_option maxRecDepth 180000 in def l10 : PLift (CL 10) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in set_option maxRecDepth 180000 in def l11 : PLift (CL 11) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in set_option maxRecDepth 180000 in def l12 : PLift (CL 12) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in set_option maxRecDepth 180000 in def l13 : PLift (CL 13) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in set_option maxRecDepth 180000 in def l14 : PLift (CL 14) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in set_option maxRecDepth 180000 in def l15 : PLift (CL 15) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in set_option maxRecDepth 180000 in def l16 : PLift (CL 16) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in set_option maxRecDepth 180000 in def l17 : PLift (CL 17) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in set_option maxRecDepth 180000 in def l18 : PLift (CL 18) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in set_option maxRecDepth 180000 in def l19 : PLift (CL 19) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in set_option maxRecDepth 180000 in def l20 : PLift (CL 20) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in set_option maxRecDepth 180000 in def l21 : PLift (CL 21) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in set_option maxRecDepth 180000 in def l22 : PLift (CL 22) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in set_option maxRecDepth 180000 in def l23 : PLift (CL 23) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in set_option maxRecDepth 180000 in def l24 : PLift (CL 24) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in set_option maxRecDepth 180000 in def l25 : PLift (CL 25) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in set_option maxRecDepth 180000 in def l26 : PLift (CL 26) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in set_option maxRecDepth 180000 in def l27 : PLift (CL 27) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in set_option maxRecDepth 180000 in def l28 : PLift (CL 28) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in set_option maxRecDepth 180000 in def l29 : PLift (CL 29) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in set_option maxRecDepth 180000 in def l30 : PLift (CL 30) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in set_option maxRecDepth 180000 in def l31 : PLift (CL 31) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in set_option maxRecDepth 180000 in def l32 : PLift (CL 32) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in set_option maxRecDepth 180000 in def l33 : PLift (CL 33) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in set_option maxRecDepth 180000 in def l34 : PLift (CL 34) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in set_option maxRecDepth 180000 in def l35 : PLift (CL 35) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in set_option maxRecDepth 180000 in def l36 : PLift (CL 36) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in set_option maxRecDepth 180000 in def l37 : PLift (CL 37) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in set_option maxRecDepth 180000 in def l38 : PLift (CL 38) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in set_option maxRecDepth 180000 in def l39 : PLift (CL 39) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in set_option maxRecDepth 180000 in def l40 : PLift (CL 40) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in set_option maxRecDepth 180000 in def l41 : PLift (CL 41) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in set_option maxRecDepth 180000 in def l42 : PLift (CL 42) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in set_option maxRecDepth 180000 in def l43 : PLift (CL 43) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in set_option maxRecDepth 180000 in def l44 : PLift (CL 44) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in set_option maxRecDepth 180000 in def l45 : PLift (CL 45) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in set_option maxRecDepth 180000 in def l46 : PLift (CL 46) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in set_option maxRecDepth 180000 in def l47 : PLift (CL 47) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in set_option maxRecDepth 180000 in def l48 : PLift (CL 48) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in set_option maxRecDepth 180000 in def l49 : PLift (CL 49) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in set_option maxRecDepth 180000 in def l50 : PLift (CL 50) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in set_option maxRecDepth 180000 in def l51 : PLift (CL 51) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in set_option maxRecDepth 180000 in def l52 : PLift (CL 52) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in set_option maxRecDepth 180000 in def l53 : PLift (CL 53) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in set_option maxRecDepth 180000 in def l54 : PLift (CL 54) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in set_option maxRecDepth 180000 in def l55 : PLift (CL 55) := ⟨by decide +kernel⟩
theorem allLeaves_ok : CheckFrom 0 := by
  have h56 : CheckFrom 56 := by intro i hi hlt; rw [allLeaves_len] at hlt; omega
  have h55 := checkFrom_step l55.down h56
  have h54 := checkFrom_step l54.down h55
  have h53 := checkFrom_step l53.down h54
  have h52 := checkFrom_step l52.down h53
  have h51 := checkFrom_step l51.down h52
  have h50 := checkFrom_step l50.down h51
  have h49 := checkFrom_step l49.down h50
  have h48 := checkFrom_step l48.down h49
  have h47 := checkFrom_step l47.down h48
  have h46 := checkFrom_step l46.down h47
  have h45 := checkFrom_step l45.down h46
  have h44 := checkFrom_step l44.down h45
  have h43 := checkFrom_step l43.down h44
  have h42 := checkFrom_step l42.down h43
  have h41 := checkFrom_step l41.down h42
  have h40 := checkFrom_step l40.down h41
  have h39 := checkFrom_step l39.down h40
  have h38 := checkFrom_step l38.down h39
  have h37 := checkFrom_step l37.down h38
  have h36 := checkFrom_step l36.down h37
  have h35 := checkFrom_step l35.down h36
  have h34 := checkFrom_step l34.down h35
  have h33 := checkFrom_step l33.down h34
  have h32 := checkFrom_step l32.down h33
  have h31 := checkFrom_step l31.down h32
  have h30 := checkFrom_step l30.down h31
  have h29 := checkFrom_step l29.down h30
  have h28 := checkFrom_step l28.down h29
  have h27 := checkFrom_step l27.down h28
  have h26 := checkFrom_step l26.down h27
  have h25 := checkFrom_step l25.down h26
  have h24 := checkFrom_step l24.down h25
  have h23 := checkFrom_step l23.down h24
  have h22 := checkFrom_step l22.down h23
  have h21 := checkFrom_step l21.down h22
  have h20 := checkFrom_step l20.down h21
  have h19 := checkFrom_step l19.down h20
  have h18 := checkFrom_step l18.down h19
  have h17 := checkFrom_step l17.down h18
  have h16 := checkFrom_step l16.down h17
  have h15 := checkFrom_step l15.down h16
  have h14 := checkFrom_step l14.down h15
  have h13 := checkFrom_step l13.down h14
  have h12 := checkFrom_step l12.down h13
  have h11 := checkFrom_step l11.down h12
  have h10 := checkFrom_step l10.down h11
  have h9 := checkFrom_step l9.down h10
  have h8 := checkFrom_step l8.down h9
  have h7 := checkFrom_step l7.down h8
  have h6 := checkFrom_step l6.down h7
  have h5 := checkFrom_step l5.down h6
  have h4 := checkFrom_step l4.down h5
  have h3 := checkFrom_step l3.down h4
  have h2 := checkFrom_step l2.down h3
  have h1 := checkFrom_step l1.down h2
  have h0 := checkFrom_step l0.down h1
  exact h0
theorem full_certificate : OMA.R_Erdos1070_erdos_1070_parts_ii_R1.H1 := by
  refine certificate_sound denominator numerator allRows
    (fun r hr => (allRows_valid chunkedAudit r hr).1)
    (fun r hr => (allRows_valid chunkedAudit r hr).2) ?_ (by decide) (by decide)
  intro I hb hi
  rw [← termBlocks_eq]
  refine UDP.nonnegative_unconstrained adj 29 termBlocks.flatten ?_ I (adj_eq.symm ▸ hi) hb
  apply collectLeaves_sound massAudit.down (List.range 29) 0 branchTree
  intro p hp
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hp
  have hc := allLeaves_ok i (Nat.zero_le i) hi
  dsimp only [CL,checkLeafIdx,allLeaves] at hc
  rw [List.getElem?_eq_getElem hi] at hc
  simp only [Bool.and_eq_true] at hc
  exact ⟨of_decide_eq_true hc.1,hc.2⟩
end SnailCoordinates
namespace OMA.Erdos1070

open Filter BigOperators Topology

section FiniteSums

variable {ι G : Type*} [Fintype ι] [AddCommGroup G]

private def evalBox (g : ι → G) (n : ℕ) (a : ι → Fin (2 * n + 1)) : G :=
  ∑ i, (((a i : ℕ) : ℤ) - (n : ℤ)) • g i

private noncomputable def sumBox (g : ι → G) (n : ℕ) : Finset G :=
  by
    classical
    exact Finset.univ.image (evalBox g n)

private theorem zero_mem_sumBox (g : ι → G) (n : ℕ) : 0 ∈ sumBox g n := by
  classical
  apply Finset.mem_image.mpr
  refine ⟨fun _ ↦ ⟨n, by omega⟩, Finset.mem_univ _, ?_⟩
  simp [evalBox]

private theorem sumBox_card (g : ι → G) (n : ℕ) :
    (sumBox g n).card ≤ (2 * n + 1) ^ Fintype.card ι := by
  classical
  exact Finset.card_image_le.trans_eq (by simp)

private theorem sumBox_translate (g : ι → G) (n : ℕ) (d : ι → ℤ)
    (hd : ∀ i, -1 ≤ d i ∧ d i ≤ 1) {x : G} (hx : x ∈ sumBox g n) :
    (∑ i, d i • g i) + x ∈ sumBox g (n + 1) := by
  classical
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
  let b (i : ι) : Fin (2 * (n + 1) + 1) :=
    ⟨(((a i : ℕ) : ℤ) + 1 + d i).toNat, by
      have ha := (a i).isLt
      have hdi := hd i
      omega⟩
  apply Finset.mem_image.mpr
  refine ⟨b, Finset.mem_univ _, ?_⟩
  unfold evalBox
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← add_zsmul]
  congr 1
  have hdi := hd i
  change (((((a i : ℕ) : ℤ) + 1 + d i).toNat : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ)
    = d i + (((a i : ℕ) : ℤ) - (n : ℤ))
  omega

theorem exists_finite_sum_boxes (g : ι → G) (ε : ℝ) (hε : 0 < ε) :
    ∃ A B : Finset G, A.Nonempty ∧ ((B.card : ℝ) < (1 + ε) * (A.card : ℝ)) ∧
      ∀ (d : ι → ℤ), (∀ i, -1 ≤ d i ∧ d i ≤ 1) →
        ∀ x ∈ A, (∑ i, d i • g i) + x ∈ B := by
  classical
  suffices h : ∃ n, ((sumBox g (n + 1)).card : ℝ) < (1 + ε) * (sumBox g n).card by
    obtain ⟨n, hn⟩ := h
    exact ⟨sumBox g n, sumBox g (n + 1), ⟨0, zero_mem_sumBox g n⟩, hn,
      fun d hd _ hx ↦ sumBox_translate g n d hd hx⟩
  by_contra! h
  have hLower (n : ℕ) : (1 + ε) ^ n ≤ ((sumBox g n).card : ℝ) := by
    induction n with
    | zero =>
      simp only [pow_zero]
      exact_mod_cast Finset.card_pos.mpr (show (sumBox g 0).Nonempty from
        ⟨0, zero_mem_sumBox g 0⟩)
    | succ n ih =>
      rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left ih (by positivity)).trans (h n)
  let k := Fintype.card ι
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt k (by linarith : 1 < 1 + ε)
  have hlt : ∀ᶠ n : ℕ in atTop,
      (3 : ℝ)^k * ((n : ℝ)^k / (1 + ε)^n) < 1 := by
    apply (tendsto_const_nhds.mul hlim).eventually_lt tendsto_const_nhds
    simp
  obtain ⟨n, hn, hne⟩ := ((eventually_ge_atTop (1 : ℕ)).and hlt).exists
  have hpoly : ((sumBox g n).card : ℝ) ≤ (3 : ℝ)^k * (n : ℝ)^k := by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    calc
      ((sumBox g n).card : ℝ) ≤ ((2 * (n : ℝ) + 1) ^ k) := by
        exact_mod_cast sumBox_card g n
      _ ≤ (3 * (n : ℝ)) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = _ := mul_pow _ _ _
  rw [← mul_div_assoc, div_lt_iff₀ (pow_pos (by positivity) _), one_mul] at hne
  exact (not_lt_of_ge ((hLower n).trans hpoly)) hne

end FiniteSums

end OMA.Erdos1070

namespace OMA.Erdos1070

open BigOperators ComplexConjugate

private def oriented (r : Additive Circle × Bool) (z : ℂ) : ℂ :=
  (r.1.toMul : ℂ) * (if r.2 then conj z else z)

private noncomputable def composeOrientation (s r : Additive Circle × Bool) : Additive Circle × Bool :=
  (r.1 + (if r.2 then -s.1 else s.1), r.2 ^^ s.2)

private theorem oriented_add (r : Additive Circle × Bool) (b z : ℂ) :
    oriented r (z + b) = oriented r z + oriented r b := by
  cases r with
  | mk r f =>
    cases f <;> simp [oriented, mul_add]

private theorem oriented_dist (r : Additive Circle × Bool) (x y : ℂ) :
    dist (oriented r x) (oriented r y) = dist x y := by
  cases r with
  | mk r f =>
    cases f <;> simp [oriented, dist_eq_norm, ← mul_sub, ← map_sub, Circle.norm_coe]

private theorem oriented_compose (s r : Additive Circle × Bool) (z : ℂ) :
    oriented (composeOrientation s r) z = oriented r (oriented s z) := by
  rcases r with ⟨r, fr⟩
  rcases s with ⟨s, fs⟩
  have hc : ((s.toMul : ℂ)⁻¹) = conj (s.toMul : ℂ) := by
    rw [← Circle.coe_inv]
    exact Circle.coe_inv_eq_conj _
  cases fr <;> cases fs <;>
    simp [oriented, composeOrientation, mul_assoc, hc]

private theorem composeOrientation_inj (s : Additive Circle × Bool) :
    Function.Injective (composeOrientation s) := by
  rintro ⟨a, fa⟩ ⟨b, fb⟩ h
  have h₂ := congrArg Prod.snd h
  have hbool : fa = fb := by
    change (fa ^^ s.2) = (fb ^^ s.2) at h₂
    cases fs : s.2 <;> simpa [fs] using h₂
  subst fb
  have h₁ := congrArg Prod.fst h
  change a + (if fa then -s.1 else s.1) = b + (if fa then -s.1 else s.1) at h₁
  exact congrArg (fun v ↦ (v, fa)) (add_right_cancel h₁)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private noncomputable def shifts (B : Finset ℂ) (v : ι → ℂ) (S : Finset ι) : Finset ℂ := by
  classical
  exact if h : S.Nonempty then
    (B.image fun z ↦ z - v h.choose).filter fun t ↦ ∀ i ∈ S, v i + t ∈ B
    else ∅

private theorem mem_shifts {B : Finset ℂ} {v : ι → ℂ} {S : Finset ι} (hS : S.Nonempty) (t : ℂ) :
    t ∈ shifts B v S ↔ ∀ i ∈ S, v i + t ∈ B := by
  classical
  rw [shifts, dif_pos hS, Finset.mem_filter]
  refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  exact Finset.mem_image.mpr ⟨v hS.choose + t, h _ hS.choose_spec, by abel⟩

private theorem card_shifts_le {B : Finset ℂ} {v : ι → ℂ} {S : Finset ι} :
    (shifts B v S).card ≤ B.card := by
  classical
  by_cases hS : S.Nonempty
  · rw [shifts, dif_pos hS]
    exact (Finset.card_filter_le _ _).trans Finset.card_image_le
  · simp [shifts, hS]

private theorem card_shifts_singleton (B : Finset ℂ) (v : ι → ℂ) (i : ι) :
    (shifts B v {i}).card = B.card := by
  classical
  have h : shifts B v {i} = B.image (fun b ↦ b - v i) := by
    ext t
    rw [mem_shifts (Finset.singleton_nonempty i), Finset.mem_image]
    simp only [Finset.mem_singleton, forall_eq]
    exact ⟨fun h ↦ ⟨v i + t, h, by abel⟩, by
      rintro ⟨b, hb, rfl⟩
      rwa [add_comm, sub_add_cancel]⟩
  rw [h, Finset.card_image_of_injective]
  exact sub_left_injective

private theorem card_shifts_congr {B : Finset ℂ} {u v : ι → ℂ}
    {S R : Finset ι} (hS : S.Nonempty) (hR : R.Nonempty) (c : ℂ)
    (h : S.image (fun i ↦ u i + c) = R.image v) :
    (shifts B u S).card = (shifts B v R).card := by
  classical
  have hs : (shifts B u S).image (fun t ↦ t - c) = shifts B v R := by
    ext t
    rw [mem_shifts hR, Finset.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hx, rfl⟩ j hj
      have hmem : v j ∈ S.image (fun i ↦ u i + c) :=
        h.symm ▸ Finset.mem_image_of_mem v hj
      obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hmem
      rw [← he, show u i + c + (x - c) = u i + x by abel]
      exact (mem_shifts hS x).mp hx i hi
    · intro ht
      refine ⟨t + c, (mem_shifts hS _).mpr ?_, add_sub_cancel_right _ _⟩
      intro i hi
      have hmem : u i + c ∈ R.image v :=
        h ▸ Finset.mem_image_of_mem (fun i ↦ u i + c) hi
      obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hmem
      rw [show u i + (t + c) = u i + c + t by abel, ← he]
      exact ht j hj
  rw [← hs, Finset.card_image_of_injective]
  exact sub_left_injective


private theorem exists_orientation_boxes (o : ι → Additive Circle × Bool) (ε : ℝ) (hε : 0 < ε) :
    ∃ F L : Finset (Additive Circle × Bool), F.Nonempty ∧ F ⊆ L ∧
      (L.card : ℝ) < (1 + ε) * (F.card : ℝ) ∧
      ∀ i r, r ∈ F → composeOrientation (o i) r ∈ L := by
  classical
  obtain ⟨A, B, hA, hcard, hMove⟩ := exists_finite_sum_boxes (fun i ↦ (o i).1) ε hε
  have hSub : A ⊆ B := by
    intro a ha
    simpa using hMove (fun _ ↦ 0) (fun _ ↦ by norm_num) a ha
  let F := A ×ˢ (Finset.univ : Finset Bool)
  let L := B ×ˢ (Finset.univ : Finset Bool)
  refine ⟨F, L, hA.product Finset.univ_nonempty, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨h, hf⟩ := Finset.mem_product.mp hx
    exact Finset.mem_product.mpr ⟨hSub h, hf⟩
  · dsimp [F, L]
    simp only [Finset.card_product, Nat.cast_mul, ← mul_assoc]
    exact mul_lt_mul_of_pos_right hcard (by norm_num)
  · intro i r hr
    let d j : ℤ := if j = i then (if r.2 then -1 else 1) else 0
    have hd : ∀ j, -1 ≤ d j ∧ d j ≤ 1 := by
      intro j
      by_cases hij : j = i <;> cases hbool : r.2 <;> simp [d, hij, hbool]
    have hsum : ∑ j, d j • (o j).1 = if r.2 then -(o i).1 else (o i).1 := by
      cases hbool : r.2 <;> simp [d, hbool, ite_smul]
    have h := hMove d hd r.1 (Finset.mem_product.mp hr).1
    rw [hsum, add_comm] at h
    exact Finset.mem_product.mpr ⟨h, Finset.mem_univ _⟩

private theorem exists_translation_boxes (g : ι → ℂ) (ε : ℝ) (hε : 0 < ε) :
    ∃ X T : Finset ℂ, X.Nonempty ∧ X ⊆ T ∧ (T.card : ℝ) < (1 + ε) * (X.card : ℝ)
      ∧ ∀ i x, x ∈ X → x - g i ∈ T := by
  classical
  obtain ⟨X, T, hX, hcard, hMove⟩ := exists_finite_sum_boxes g ε hε
  have hSub : X ⊆ T := by
    intro x hx
    simpa using hMove (fun _ ↦ 0) (fun _ ↦ by norm_num) x hx
  refine ⟨X, T, hX, hSub, hcard, ?_⟩
  intro i x hx
  let d j : ℤ := if j = i then -1 else 0
  have hd : ∀ j, -1 ≤ d j ∧ d j ≤ 1 := by
    intro j
    by_cases hji : j = i <;> simp [d, hji]
  have hsum : ∑ j, d j • g j = -g i := by simp [d, ite_smul]
  have h := hMove d hd x hx
  rwa [hsum, add_comm, ← sub_eq_add_neg] at h

private theorem sum_shift_error {α : Type*} [DecidableEq α]
    {F L : Finset α} (hF : F ⊆ L) {f : α → ℝ} {M : ℝ}
    (hValues : ∀ x ∈ L, 0 ≤ f x ∧ f x ≤ M) (e : α ↪ α) (he : F.map e ⊆ L) :
    |(∑ x ∈ F, f (e x)) - ∑ x ∈ F, f x| ≤ ((L.card : ℝ) - F.card) * M := by
  have rest (A : Finset α) (hA : A ⊆ L) :
      0 ≤ ∑ x ∈ L \ A, f x ∧
        (∑ x ∈ L \ A, f x) ≤ ((L.card : ℝ) - A.card) * M := by
    have hsubset : L \ A ⊆ L := Finset.sdiff_subset
    have hCount : ((L \ A).card : ℝ) = (L.card : ℝ) - A.card := by
      rw [Finset.card_sdiff_of_subset hA, Nat.cast_sub (Finset.card_le_card hA)]
    refine ⟨Finset.sum_nonneg (fun x hx ↦ (hValues x (hsubset hx)).1), ?_⟩
    calc
      (∑ x ∈ L \ A, f x) ≤ ∑ x ∈ L \ A, M :=
        Finset.sum_le_sum fun x hx ↦ (hValues x (hsubset hx)).2
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hCount]
  have h₁ := Finset.sum_sdiff hF (f := f)
  have h₂ := Finset.sum_sdiff he (f := f)
  have hb₁ := rest F hF
  have hb₂ := rest (F.map e) he
  rw [Finset.sum_map] at h₂
  rw [Finset.card_map] at hb₂
  exact abs_le.mpr ⟨by linarith [hb₁.1, hb₂.2], by linarith [hb₂.1, hb₁.2]⟩


theorem exists_complex_moments (p : ι → ℂ)
    (C : List (ℤ × Finset ι × Finset ι)) (i₀ : ι)
    (hCongruent : ∀ r ∈ C, ∃ a b : ℂ, ‖a‖ = 1 ∧
      (r.2.1.image (fun i ↦ a * p i + b) = r.2.2.image p ∨
        r.2.1.image (fun i ↦ a * conj (p i) + b) = r.2.2.image p))
    (hLarge : ∀ X : Finset ℂ, ∃ B ⊆ X, (X.card : ℝ) / 4 ≤ B.card ∧
      ∀ x ∈ B, ∀ y ∈ B, dist x y ≠ 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ μ : Finset ι → ℝ,
      (∀ I, 0 ≤ μ I) ∧ (∑ I, μ I) = 1 ∧
      (∀ I, ¬ (∀ i ∈ I, ∀ j ∈ I, dist (p i) (p j) ≠ 1) → μ I = 0) ∧
      let moment := fun S : Finset ι ↦ ∑ I, if S ⊆ I then μ I else 0
      1 / 4 - ε ≤ moment {i₀} ∧ ∀ r ∈ C, |moment r.2.1 - moment r.2.2| ≤ ε := by
  classical
  let CSet := C.toFinset
  have hMaps (r : CSet) : ∃ (o : Additive Circle × Bool) (b : ℂ),
      r.val.2.1.image (fun i ↦ oriented o (p i) + b) = r.val.2.2.image p := by
    obtain ⟨a, b, ha, hb⟩ := hCongruent r.val (List.mem_toFinset.mp r.property)
    let v : Circle := ⟨a, mem_sphere_zero_iff_norm.mpr ha⟩
    rcases hb with h | h
    · exact ⟨(Additive.ofMul v, false), b, h⟩
    · exact ⟨(Additive.ofMul v, true), b, h⟩
  choose o b hb using hMaps
  obtain ⟨F, L, hF, hFL, hFLCard, hFMove⟩ := exists_orientation_boxes o ε hε
  let g (i : F × ι) := oriented (i.1 : Additive Circle × Bool) (p i.2)
  obtain ⟨X, T, hX, hXT, hXTCard, hTMove⟩ := exists_translation_boxes g ε hε
  obtain ⟨B, hBX, hBCard, hB⟩ := hLarge X
  let P := F ×ˢ T
  let atom (z : (Additive Circle × Bool) × ℂ) : Finset ι :=
    Finset.univ.filter fun i ↦ oriented z.1 (p i) + z.2 ∈ B
  let μ (I : Finset ι) : ℝ := ((P.filter fun z ↦ atom z = I).card : ℝ) / P.card
  let moment (S : Finset ι) : ℝ := ∑ I, if S ⊆ I then μ I else 0
  have hFPos : 0 < (F.card : ℝ) := by exact_mod_cast hF.card_pos
  have hTPos : 0 < (T.card : ℝ) := by exact_mod_cast (hX.mono hXT).card_pos
  have hPPos : 0 < (P.card : ℝ) := by
    dsimp [P]
    rw [Finset.card_product, Nat.cast_mul]
    exact mul_pos hFPos hTPos
  have hMoment (S : Finset ι) :
      moment S = ((P.filter fun z ↦ S ⊆ atom z).card : ℝ) / P.card := by
    have hc := Finset.sum_card_fiberwise_eq_card_filter P
      (Finset.univ.filter fun I : Finset ι ↦ S ⊆ I) atom
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.sum_filter] at hc
    have hI (I : Finset ι) :
        (if S ⊆ I then ((P.filter fun z ↦ atom z = I).card : ℝ) / P.card else 0) =
          (if S ⊆ I then ((P.filter fun z ↦ atom z = I).card : ℝ) else 0) / P.card := by
      split_ifs <;> simp
    unfold moment μ
    simp_rw [hI]
    rw [← Finset.sum_div]
    congr 1
    exact_mod_cast hc
  have hMomentShifts (S : Finset ι) (hS : S.Nonempty) :
      moment S = (∑ r ∈ F, ((shifts B (fun i ↦ oriented r (p i)) S).card : ℝ)) / P.card := by
    rw [hMoment, Finset.card_filter, Nat.cast_sum]
    dsimp only [P]
    rw [Finset.sum_product]
    congr 1
    apply Finset.sum_congr rfl
    intro r hr
    have hEq : (T.filter fun t ↦ S ⊆ atom (r,t)) =
        shifts B (fun i ↦ oriented r (p i)) S := by
      ext t
      rw [Finset.mem_filter, mem_shifts hS]
      constructor
      · intro ht i hi
        exact (Finset.mem_filter.mp (ht.2 hi)).2
      · intro ht
        have hXt := hBX (ht hS.choose hS.choose_spec)
        have hMove := hTMove (⟨r, hr⟩, hS.choose) (oriented r (p hS.choose) + t) hXt
        have htT : t ∈ T := by
          convert hMove using 1
          dsimp [g]
          abel
        exact ⟨htT, fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht i hi⟩⟩
    rw [← hEq, Finset.card_filter, Nat.cast_sum]
  refine ⟨μ, fun I ↦ div_nonneg (Nat.cast_nonneg _) hPPos.le, ?_, ?_, ?_, ?_⟩
  · rw [show (∑ I, μ I) = moment ∅ by simp [moment], hMoment]
    simp [hPPos.ne']
  · intro I hI
    have he : (P.filter fun z ↦ atom z = I) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro z hz
      obtain ⟨_, hEq⟩ := Finset.mem_filter.mp hz
      apply hI
      subst I
      intro i hi j hj hij
      have hi' := (Finset.mem_filter.mp hi).2
      have hj' := (Finset.mem_filter.mp hj).2
      apply hB _ hi' _ hj'
      rwa [dist_add_right, oriented_dist]
    simp [μ, he]
  · change 1 / 4 - ε ≤ moment {i₀}
    rw [hMomentShifts _ (Finset.singleton_nonempty _)]
    simp only [card_shifts_singleton, Finset.sum_const, nsmul_eq_mul]
    dsimp only [P]
    rw [Finset.card_product, Nat.cast_mul, mul_div_mul_left _ _ hFPos.ne']
    have hXLe : (X.card : ℝ) ≤ T.card := by exact_mod_cast Finset.card_le_card hXT
    have hXError : (T.card : ℝ) - X.card ≤ ε * T.card := by
      exact (show (T.card : ℝ) - X.card ≤ ε * X.card by linarith [hXTCard]).trans
        (mul_le_mul_of_nonneg_left hXLe hε.le)
    apply (le_div_iff₀ hTPos).mpr
    linarith [hXError, mul_nonneg hε.le hTPos.le]
  · intro r hr
    change |moment r.2.1 - moment r.2.2| ≤ ε
    let c : CSet := ⟨r, List.mem_toFinset.mpr hr⟩
    have hEq := hb c
    change r.2.1.image (fun i ↦ oriented (o c) (p i) + b c) = r.2.2.image p at hEq
    by_cases hLeft : r.2.1.Nonempty
    · have hRight : r.2.2.Nonempty := Finset.image_nonempty.mp
        (hEq ▸ hLeft.image _)
      let e : (Additive Circle × Bool) ↪ (Additive Circle × Bool) :=
        ⟨composeOrientation (o c), composeOrientation_inj _⟩
      have hMap : F.map e ⊆ L := by
        intro a h
        obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp h
        exact hFMove c z hz
      let f (z : Additive Circle × Bool) :=
        ((shifts B (fun i ↦ oriented z (p i)) r.2.1).card : ℝ)
      have hReindex (z : Additive Circle × Bool) :
          f (e z) = ((shifts B (fun i ↦ oriented z (p i)) r.2.2).card : ℝ) := by
        dsimp [f, e]
        exact_mod_cast card_shifts_congr hLeft hRight (oriented z (b c)) (by
          have he := congrArg (Finset.image (oriented z)) hEq
          simpa only [Finset.image_image, Function.comp_def, oriented_add, oriented_compose] using he)
      have hValues (z) (_ : z ∈ L) : 0 ≤ f z ∧ f z ≤ (B.card : ℝ) := by
        refine ⟨Nat.cast_nonneg _, ?_⟩
        dsimp [f]
        exact_mod_cast card_shifts_le
      have herror := sum_shift_error hFL hValues e hMap
      rw [hMomentShifts _ hLeft, hMomentShifts _ hRight, abs_sub_comm,
        ← sub_div, abs_div, abs_of_pos hPPos]
      simp only [hReindex] at herror
      apply (div_le_iff₀ hPPos).mpr
      refine herror.trans ?_
      have hBT : (B.card : ℝ) ≤ T.card := by exact_mod_cast Finset.card_le_card (hBX.trans hXT)
      calc
        ((L.card : ℝ) - F.card) * (B.card : ℝ) ≤ (ε * F.card) * (B.card : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith [hFLCard]) (Nat.cast_nonneg _)
        _ ≤ (ε * F.card) * (T.card : ℝ) :=
          mul_le_mul_of_nonneg_left hBT (mul_nonneg hε.le hFPos.le)
        _ = ε * (P.card : ℝ) := by
          rw [show P.card = F.card * T.card by exact Finset.card_product _ _, Nat.cast_mul]
          ring
    · have hn : r.2.1 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hLeft
      rw [hn, Finset.image_empty, eq_comm, Finset.image_eq_empty] at hEq
      rw [hn, hEq, sub_self, abs_zero]
      exact hε.le

end OMA.Erdos1070

private theorem h2_proof : OMA.R_Erdos1070_erdos_1070_parts_ii_R1.H2 := by
  intro p C hCongruent hLarge ε hε
  exact OMA.Erdos1070.exists_complex_moments p C 0 hCongruent hLarge ε hε

theorem OMA.solution :
    type_of% @Erdos1070.erdos_1070.variants.matolcsi_ruzsa_varga_zsamboki_graphs := by
  classical
  have hEx : ∃ Y : Finset (EuclideanSpace ℝ (Fin 2)), Y.Nonempty ∧
      ((SimpleGraph.UnitDistancePlaneGraph (Y : Set (EuclideanSpace ℝ (Fin 2)))).indepNum : ℝ) <
        (1 / 4) * Y.card := by
    by_contra hAll
    push_neg at hAll
    apply OMA.R_Erdos1070_erdos_1070_parts_ii_R1.not_all_complex_quarter
      SnailCoordinates.full_certificate h2_proof
    intro X
    by_cases hX : X.Nonempty
    · let e := Complex.orthonormalBasisOneI.repr
      let Y : Finset (EuclideanSpace ℝ (Fin 2)) := X.map e.toEquiv.toEmbedding
      let G := SimpleGraph.UnitDistancePlaneGraph (Y : Set (EuclideanSpace ℝ (Fin 2)))
      obtain ⟨D, hD⟩ := G.exists_isNIndepSet_indepNum
      let r : (Y : Set (EuclideanSpace ℝ (Fin 2))) ↪ ℂ :=
        ⟨fun v ↦ e.symm v.val, fun v w hvw ↦ Subtype.ext (e.symm.injective hvw)⟩
      refine ⟨D.map r, ?_, ?_, ?_⟩
      · intro x hx
        obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
        obtain ⟨z, hz, hzy⟩ := Finset.mem_map.mp (show y.val ∈ Y from y.property)
        convert hz using 1
        change e.symm y.val = z
        exact e.symm_apply_eq.mpr hzy.symm
      · rw [Finset.card_map, hD.card_eq]
        have hc : Y.card = X.card := Finset.card_map _
        have hY := hAll Y (Finset.map_nonempty.mpr hX)
        rw [hc] at hY
        linarith
      · intro x hx y hy hxy
        obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hx
        obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hy
        have hdist := e.symm.isometry.dist_eq v.val w.val
        change dist (e.symm v.val) (e.symm w.val) = 1 at hxy
        rw [hdist] at hxy
        have hne : v ≠ w := by
          intro eq
          subst w
          simp at hxy
        exact hD.isIndepSet hv hw hne hxy
    · rw [Finset.not_nonempty_iff_eq_empty] at hX
      subst hX
      exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩
  obtain ⟨Y, hYne, hYlt⟩ := hEx
  intro ε hε
  refine ⟨Y, hYne, ?_⟩
  have hcard : (0 : ℝ) ≤ Y.card := Nat.cast_nonneg _
  nlinarith
