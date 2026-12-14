import OMAStatements.S_oeis_a084023
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.Palindrome
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Zify
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.Tactic.Abel

/-!
For the Murthy–Srikanth conjecture in OEIS A084023, it suffices to
construct one admissible palindrome. For large indices the outer digits
ensure the required divisibility by powers of two and five. Interior
mirrored blocks preserve the digit sum while varying the value through
a sum of eight-q6 progressions. Counting the nonzero block coefficients
in each cyclic quotient gives every necessary residue. A finite table
supplies the witnesses at indices below 128, with each entry checked by
the Lean kernel.

Source of the conjecture: https://oeis.org/A084023
-/

namespace OMA.A084023

open OMA.S_oeis_a084023

private theorem q45 {n N : ℕ} (h : qualifies n N) : N < 10 ^ n := by
  obtain ⟨P, z, _, _, _, hlen, rfl, _, _⟩ := h
  have hP : P < 10 ^ (Nat.digits 10 P).length :=
    Nat.lt_base_pow_length_digits (by decide)
  rw [← hlen, pow_add]
  exact Nat.mul_lt_mul_of_pos_right hP (Nat.pow_pos (by decide))

theorem q14 {n N : ℕ} (h : qualifies n N) : term n ≠ 0 := by
  have bdd : BddAbove {M : ℕ | qualifies n M} :=
    ⟨10 ^ n, fun M hM => (q45 hM).le⟩
  have hN : N ≤ a084022 n := le_csSup bdd h
  obtain ⟨P, z, hP, _, _, _, hNform, hdiv, _⟩ := h
  have hpos : 0 < N := hNform ▸ Nat.mul_pos (Nat.pos_of_ne_zero hP) (Nat.pow_pos (by decide))
  have hn : 0 < n := by
    by_contra! h
    have hzero : n = 0 := by omega
    simp [hzero] at hdiv
    omega
  exact Nat.ne_of_gt (Nat.div_pos ((Nat.le_of_dvd hpos hdiv).trans hN) hn)

theorem exact_of_witness :
    (∀ n : ℕ, 0 < n → ∃ N : ℕ, qualifies n N) → type_of% @OMA.S_oeis_a084023.main := by
  intro h n hn
  obtain ⟨N, hN⟩ := h n hn
  exact q14 hN



open OMA.S_oeis_a084023

private def q17 : Array ℕ := #[
  0,
  4,
  44,
  606,
  8008,
  55055,
  840048,
  7700077,
  88000088,
  990000099,
  992000299,
  99220002299,
  888000000888,
  8891000001988,
  89830000003898,
  599700000007995,
  8699000000009968,
  98881000000018889,
  899910000000019998,
  9996500000000056999,
  8999500000000059998,
  999870000000000078999,
  8999900000000000099998,
  98997400000000000479989,
  888996000000000000699888,
  5799992000000000002999975,
  89998900000000000000989998,
  999999000000000000000999999,
  8899985000000000000005899988,
  99989860000000000000006898999,
  99999960000000000000006999999,
  8999988200000000000000028899998,
  88898995000000000000000059989888,
  999999660000000000000000066999999,
  8999898800000000000000000088989998,
  59999979400000000000000000497999995,
  889999992000000000000000000299999988,
  9999999109001000000000001009019999999,
  88999899700000000000000000000799899988,
  999979998000000000000000000000899979999,
  889999999100000000000000000001999999988,
  99999999541000000000000000000014599999999,
  899999899500000000000000000000005998999998,
  9999997997000000000000000000000007997999999,
  88999999990000000000000000000000009999999988,
  599999999940000000000000000000000049999999995,
  8999999998400000000000000000000000048999999998,
  98999999995000000000000000000000000059999999989,
  888999999990000000000000000000000000099999999888,
  9999998999720000000000000000000000000279998999999,
  5999999999950000000000000000000000000599999999995,
  999999899985000000000000000000000000000589998999999,
  8899999998980000000000000000000000000000898999999988,
  99999999988810000000000000000000000000001888999999999,
  899999999999100000000000000000000000000001999999999998,
  5999999999995100000000000000000000000000015999999999995,
  88899999998980000000000000000000000000000008989999999888,
  999999899998800000000000000000000000000000008899998999999,
  8999999998999100000000000000000000000000000019998999999998,
  99999999999793000000000000000000000000000000039799999999999,
  89999999999994000000000000000000000000000000049999999999998,
  9999999999989600000000000000000000000000000000069899999999999,
  89999999899989100000000000000000000000000000000198999899999998,
  999999999998982000000000000000000000000000000000289899999999999,
  8889899999999960000000000000000000000000000000000699999999989888,
  59999999999889910000000000000000000000000000000001998899999999995,
  899999999999997000000000000000000000000000000000000799999999999998,
  9999999999979991000000000000000000000000000000000001999799999999999,
  88999999999999930000000000000000000000000000000000003999999999999988,
  999899999999989500000000000000000000000000000000000005989999999998999,
  999999999999989600000000000000000000000000000000000006989999999999999,
  99999998999899990000000000000000000000000000000000000009999899989999999,
  888999999999999930000000000000000000000000000000000000039999999999999888,
  9999999999999994700000000000000000000000000000000000000074999999999999999,
  89999999999999199040000000000000000000000000000000000004099199999999999998,
  579999999999999993000000000000000000000000000000000000000399999999999999975,
  8899999999999899920000000000000000000000000000000000000000299989999999999988,
  99999999999999599500000000000000000000000000000000000000000599599999999999999,
  899999999999999697000000000000000000000000000000000000000000796999999999999998,
  9999999899999997980000000000000000000000000000000000000000000897999999989999999,
  8889999999999999991000000000000000000000000000000000000000001999999999999999888,
  999999999999999999000000000000000000000000000000000000000000000999999999999999999,
  8999999999999999795000000000000000000000000000000000000000000005979999999999999998,
  99999999899998999960000000000000000000000000000000000000000000006999989999899999999,
  889999999999999999800000000000000000000000000000000000000000000008999999999999999988,
  5999999999998999999400000000000000000000000000000000000000000000049999998999999999995,
  89999999999999989984000000000000000000000000000000000000000000000048998999999999999998,
  999899999999999999850000000000000000000000000000000000000000000000058999999999999998999,
  8889999999999999999800000000000000000000000000000000000000000000000089999999999999999888,
  99999989999999989999000000000000000000000000000000000000000000000000099998999999998999999,
  99999999999999999999000000000000000000000000000000000000000000000000099999999999999999999,
  9999999999999999991991000000000000000000000000000000000000000000000001991999999999999999999,
  88999999999999999989700000000000000000000000000000000000000000000000000798999999999999999988,
  999999999899999998998000000000000000000000000000000000000000000000000000899899999998999999999,
  8999989999999999999991000000000000000000000000000000000000000000000000001999999999999999899998,
  59999999999999899989970000000000000000000000000000000000000000000000000007998999899999999999995,
  888989999999999999999700000000000000000000000000000000000000000000000000007999999999999999989888,
  9999999998999999999996000000000000000000000000000000000000000000000000000006999999999998999999999,
  89999999999999999998990000000000000000000000000000000000000000000000000000009989999999999999999998,
  999999999999999999999900000000000000000000000000000000000000000000000000000009999999999999999999999,
  99999999999999999999992000000000000000000000000000000000000000000000000000029999999999999999999999,
  99999999999999999999787000000000000000000000000000000000000000000000000000000078799999999999999999999,
  899999999999999999999880000000000000000000000000000000000000000000000000000000088999999999999999999998,
  9999999899999999999999810000000000000000000000000000000000000000000000000000000189999999999999989999999,
  88899999999999999999997600000000000000000000000000000000000000000000000000000000679999999999999999999888,
  599999999999999999999979000000000000000000000000000000000000000000000000000000000979999999999999999999995,
  8999999999999989999998971000000000000000000000000000000000000000000000000000000001798999999899999999999998,
  99999999999999899989999900000000000000000000000000000000000000000000000000000000000999998999899999999999999,
  889999999999999999999999200000000000000000000000000000000000000000000000000000000002999999999999999999999988,
  9999999998999999999998994000000000000000000000000000000000000000000000000000000000004998999999999998999999999,
  9999999999999999999999992200000000000000000000000000000000000000000000000000000000022999999999999999999999999,
  999999999999999999999999420000000000000000000000000000000000000000000000000000000000024999999999999999999999999,
  8889999999999999999999999200000000000000000000000000000000000000000000000000000000000029999999999999999999999888,
  99999998999999999999998993000000000000000000000000000000000000000000000000000000000000039989999999999999989999999,
  899999999999999999999999940000000000000000000000000000000000000000000000000000000000000049999999999999999999999998,
  5999999999999989999989999920000000000000000000000000000000000000000000000000000000000000299999899999899999999999995,
  88999999999999999999989999100000000000000000000000000000000000000000000000000000000000000199998999999999999999999988,
  999999999999999999999999981000000000000000000000000000000000000000000000000000000000000000189999999999999999999999999,
  8999999989999999999999998950000000000000000000000000000000000000000000000000000000000000000598999999999999999899999998,
  99999999999999999999998989600000000000000000000000000000000000000000000000000000000000000000698989999999999999999999999,
  88999999999999999999999999800000000000000000000000000000000000000000000000000000000000000000899999999999999999999999988,
  9999999999999999999999999944000000000000000000000000000000000000000000000000000000000000000004499999999999999999999999999,
  89999999899999999999999999930000000000000000000000000000000000000000000000000000000000000000003999999999999999999899999998,
  999999999999999999999999894900000000000000000000000000000000000000000000000000000000000000000009498999999999999999999999999,
  8899999999999999988999999998100000000000000000000000000000000000000000000000000000000000000000018999999998899999999999999988,
  57899999999999999999999999995000000000000000000000000000000000000000000000000000000000000000000059999999999999999999999999875,
  899999999999999999999999999640000000000000000000000000000000000000000000000000000000000000000000046999999999999999999999999998,
  9999998999999999999999999899400000000000000000000000000000000000000000000000000000000000000000000049989999999999999999998999999]

private def q43 (n : ℕ) : Prop :=
  let P := q17[n]!
  let l := Nat.digits 10 P
  let z := tz n
  P ≠ 0 ∧ l.reverse = l ∧ l.length + z = n ∧
    (P * 10 ^ z) % n = 0 ∧ l.sum % n = 0

private instance (n : ℕ) : Decidable (q43 n) := by
  unfold q43
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 500000 in
private theorem q37 : ∀ n : Fin 128, 0 < n.val → q43 n.val := by
  decide +kernel

theorem exists_witness_small (n : ℕ) (hn : 0 < n) (hlt : n < 128) :
    ∃ N, qualifies n N := by
  have h := q37 ⟨n, hlt⟩ hn
  obtain ⟨hP, hpal, hlen, hdiv, hsum⟩ := h
  let P := q17[n]!
  refine ⟨P * 10 ^ tz n, P, tz n, hP, rfl, ?_, hlen, rfl,
    Nat.dvd_of_mod_eq_zero hdiv, Nat.dvd_of_mod_eq_zero hsum⟩
  exact List.Palindrome.iff_reverse_eq.mpr hpal



open scoped BigOperators

def q5 (outer inner : List ℕ) : List ℕ :=
  outer ++ inner ++ outer.reverse

theorem q16 (outer inner : List ℕ) (hi : inner.Palindrome) :
    (q5 outer inner).Palindrome := by
  apply List.Palindrome.of_reverse_eq
  simp [q5, hi.reverse_eq, List.append_assoc]

theorem q12 (outer inner : List ℕ) :
    (q5 outer inner).length = 2 * outer.length + inner.length := by
  simp [q5]
  omega

theorem q32 (outer inner : List ℕ) :
    (q5 outer inner).sum = 2 * outer.sum + inner.sum := by
  simp [q5]
  omega

theorem q31 (outer inner : List ℕ)
    (ho : ∀ x ∈ outer, x < 10) (hi : ∀ x ∈ inner, x < 10) :
    ∀ x ∈ q5 outer inner, x < 10 := by
  intro x hx
  simp only [q5, List.mem_append, List.mem_reverse] at hx
  rcases hx with (ho' | hi') | ho'
  · exact ho x ho'
  · exact hi x hi'
  · exact ho x ho'

theorem q9 (outer inner : List ℕ) :
    Nat.ofDigits 10 (q5 outer inner) =
      Nat.ofDigits 10 outer + 10 ^ outer.length * Nat.ofDigits 10 inner +
        10 ^ (outer.length + inner.length) * Nat.ofDigits 10 outer.reverse := by
  simp [q5, Nat.ofDigits_append, pow_add]
  ring

def q8 (v : Fin 9) (inner : List ℕ) : List ℕ :=
  q5 [v.val, 8 - v.val] inner

private theorem q35 (v : Fin 9) (inner : List ℕ) :
    Nat.ofDigits 10 (q8 v inner) =
      v.val + 10 * (8 - v.val) + 100 * Nat.ofDigits 10 inner +
        (100 * 10 ^ inner.length) * ((8 - v.val) + 10 * v.val) := by
  rw [q8, q9]
  simp only [List.length_cons, List.length_nil, Nat.zero_add, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.cons_append, Nat.ofDigits_cons,
    Nat.ofDigits_nil, mul_zero, add_zero]
  norm_num [pow_add]

private theorem q51 (v : Fin 9) (inner other : List ℕ) (delta : ℕ)
    (hlen : inner.length = other.length)
    (hval : Nat.ofDigits 10 inner = Nat.ofDigits 10 other + delta) :
    Nat.ofDigits 10 (q8 v inner) =
      Nat.ofDigits 10 (q8 0 other) + 100 * delta +
        v.val * (9 * (100 * 10 ^ inner.length - 1)) := by
  rw [q35, q35, hval, ← hlen]
  change v.val + 10 * (8 - v.val) + 100 * (Nat.ofDigits 10 other + delta) +
      (100 * 10 ^ inner.length) * ((8 - v.val) + 10 * v.val) =
    0 + 10 * (8 - 0) + 100 * Nat.ofDigits 10 other +
      (100 * 10 ^ inner.length) * ((8 - 0) + 10 * 0) + 100 * delta +
      v.val * (9 * (100 * 10 ^ inner.length - 1))
  have hv : v.val ≤ 8 := by omega
  have hpow : 1 ≤ 100 * 10 ^ inner.length := Nat.succ_le_of_lt (by positivity)
  zify [hv, hpow]
  ring

def q20 (oddLength : Bool) : List ℕ :=
  if oddLength then [4] else []

def q4 (oddLength : Bool) : ℕ :=
  if oddLength then 1 else 0

theorem q22 (oddLength : Bool) :
    (q20 oddLength).length = q4 oddLength := by
  cases oddLength <;> rfl

def q2 (oddLength : Bool) : (r : ℕ) → (Fin r → Fin 9) → List ℕ
  | 0, _ => q20 oddLength
  | r + 1, v => q8 (v (Fin.last r))
      (q2 oddLength r (fun j => v j.castSucc))

theorem q11 (oddLength : Bool) (r : ℕ) (v : Fin r → Fin 9) :
    (q2 oddLength r v).length = 4 * r + q4 oddLength := by
  induction r with
  | zero => simpa [q2] using q22 oddLength
  | succ r ih =>
    rw [q2, q8, q12, ih]
    simp
    omega

theorem q69 (oddLength : Bool) (r : ℕ) (v : Fin r → Fin 9) :
    (q2 oddLength r v).sum = 16 * r + 4 * q4 oddLength := by
  induction r with
  | zero => cases oddLength <;> rfl
  | succ r ih =>
    rw [q2, q8, q32, ih]
    simp only [List.sum_cons, List.sum_nil, add_zero]
    have hv := (v (Fin.last r)).isLt
    omega

theorem q39 (oddLength : Bool) (r : ℕ) (v : Fin r → Fin 9) :
    (q2 oddLength r v).Palindrome := by
  induction r with
  | zero =>
    cases oddLength
    · exact List.Palindrome.nil
    · exact List.Palindrome.singleton 4
  | succ r ih => exact q16 _ _ (ih _)

theorem q57 (oddLength : Bool) (r : ℕ) (v : Fin r → Fin 9) :
    ∀ x ∈ q2 oddLength r v, x < 10 := by
  induction r with
  | zero => cases oddLength <;> simp [q2, q20]
  | succ r ih =>
    apply q31 _ _ _ (ih _)
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact (v (Fin.last r)).isLt.trans (by decide)
    · omega

def q13 (oddLength : Bool) : ℕ := if oddLength then 81 else 891

def q15 (oddLength : Bool) (j : ℕ) : ℕ :=
  if oddLength then
    ∑ k ∈ Finset.range (3 + 4 * j), 10 ^ k
  else
    ∑ k ∈ Finset.range (1 + 2 * j), 100 ^ k

private theorem q36 (oddLength : Bool) (j : ℕ) :
    9 * (100 * 10 ^ (4 * j + q4 oddLength) - 1) =
      q13 oddLength * q15 oddLength j := by
  cases oddLength
  · change 9 * (100 * 10 ^ (4 * j + 0) - 1) =
      891 * ∑ k ∈ Finset.range (1 + 2 * j), 100 ^ k
    have hpow : 100 * 10 ^ (4 * j + 0) = 100 ^ (1 + 2 * j) := by
      rw [show (100 : ℕ) = 10 ^ 2 by decide, ← pow_add, ← pow_mul]
      congr 1
      omega
    rw [hpow, ← geom_sum_mul_of_one_le (by decide : 1 ≤ (100 : ℕ))]
    ring
  · change 9 * (100 * 10 ^ (4 * j + 1) - 1) =
      81 * ∑ k ∈ Finset.range (3 + 4 * j), 10 ^ k
    have hpow : 100 * 10 ^ (4 * j + 1) = 10 ^ (3 + 4 * j) := by
      rw [show (100 : ℕ) = 10 ^ 2 by decide, ← pow_add]
      congr 1
      omega
    rw [hpow, ← geom_sum_mul_of_one_le (by decide : 1 ≤ (10 : ℕ))]
    ring

def q1 (oddLength : Bool) (r : ℕ) (j : Fin r) : ℕ :=
  100 ^ (r - 1 - j.val) * q15 oddLength j.val

theorem q63 (oddLength : Bool) (r : ℕ) (v : Fin r → Fin 9) :
    Nat.ofDigits 10 (q2 oddLength r v) =
      Nat.ofDigits 10 (q2 oddLength r (fun _ => 0)) +
        q13 oddLength * ∑ j : Fin r, (v j).val * q1 oddLength r j := by
  induction r with
  | zero => simp [q2]
  | succ r ih =>
    rw [q2, q2]
    rw [q51 _ _ _ _ (by simp [q11]) (ih _)]
    rw [q11, q36, Fin.sum_univ_castSucc]
    have hsum :
        (∑ j : Fin r, (v j.castSucc).val * q1 oddLength (r + 1) j.castSucc) =
          100 * ∑ j : Fin r, (v j.castSucc).val * q1 oddLength r j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have ej : r + 1 - 1 - j.castSucc.val = (r - 1 - j.val) + 1 := by
        change r + 1 - 1 - j.val = (r - 1 - j.val) + 1
        have hjr := j.isLt
        omega
      unfold q1
      rw [ej, pow_succ]
      simp only [Fin.val_castSucc]
      ring
    rw [hsum]
    simp only [q1, Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    ring



open OMA.S_oeis_a084023

private theorem q40 (n : ℕ) (hn : 0 < n) :
    ∃ u : ℕ, 0 < u ∧ ¬ 10 ∣ u ∧ n = 10 ^ tz n * u := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hdvd : 10 ∣ n
    · have hmod : n % 10 = 0 := Nat.mod_eq_zero_of_dvd hdvd
      have hdivide : 10 * (n / 10) = n := by
        simpa only [hmod, zero_add] using Nat.mod_add_div n 10
      have hquot : 0 < n / 10 := by omega
      have htz : tz n = tz (n / 10) + 1 := by
        unfold tz
        rw [Nat.digits_def' (by decide) hn, hmod]
        simp
      obtain ⟨u, hu, hud, heq⟩ := ih (n / 10) (Nat.div_lt_self hn (by decide)) hquot
      refine ⟨u, hu, hud, ?_⟩
      rw [htz, pow_succ', mul_assoc, ← heq, hdivide]
    · have hmod : n % 10 ≠ 0 := fun h => hdvd (Nat.dvd_of_mod_eq_zero h)
      have htz : tz n = 0 := by
        unfold tz
        rw [Nat.digits_def' (by decide) hn]
        simp [hmod]
      exact ⟨n, hn, hdvd, by simp [htz]⟩

private theorem q54 (u : ℕ) (hu : 0 < u) :
    ∃ a b m : ℕ, 0 < m ∧ m.Coprime 10 ∧ u = (2 ^ a * 5 ^ b) * m := by
  induction u using Nat.strong_induction_on with
  | h u ih =>
    by_cases h2 : 2 ∣ u
    · obtain ⟨w, hw⟩ := h2
      have hw0 : 0 < w := by omega
      have hwu : w < u := by omega
      obtain ⟨a, b, m, hm, hmc, h⟩ := ih w hwu hw0
      refine ⟨a + 1, b, m, hm, hmc, ?_⟩
      rw [hw, h, pow_succ']
      ring
    by_cases h5 : 5 ∣ u
    · obtain ⟨w, hw⟩ := h5
      have hw0 : 0 < w := by omega
      have hwu : w < u := by omega
      obtain ⟨a, b, m, hm, hmc, h⟩ := ih w hwu hw0
      refine ⟨a, b + 1, m, hm, hmc, ?_⟩
      rw [hw, h, pow_succ']
      ring
    refine ⟨0, 0, u, hu, ?_, by simp⟩
    have hc2 := (Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm
    have hc5 := ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr h5).symm
    exact hc2.mul_right hc5

theorem q49 (n : ℕ) (hn : 0 < n) :
    ∃ a b m : ℕ, 0 < m ∧ m.Coprime 10 ∧ ¬ 10 ∣ 2 ^ a * 5 ^ b ∧
      n = 10 ^ tz n * ((2 ^ a * 5 ^ b) * m) := by
  obtain ⟨u, hu, hud, hzu⟩ := q40 n hn
  obtain ⟨a, b, m, hm, hmc, heq⟩ := q54 u hu
  refine ⟨a, b, m, hm, hmc, ?_, hzu.trans (congrArg (10 ^ tz n * ·) heq)⟩
  exact fun hdvd => hud (heq ▸ dvd_mul_of_dvd_left hdvd m)

theorem q50 (r s : ℕ) (hs : s ≤ 9 * r) :
    ∃ l : List ℕ, l.length = r ∧ l.sum = s ∧ ∀ x ∈ l, x < 10 := by
  induction r generalizing s with
  | zero =>
    have hs0 : s = 0 := by omega
    exact ⟨[], rfl, by simp [hs0], by simp⟩
  | succ r ih =>
    let x := min s 9
    have hx : x < 10 := (min_le_right s 9).trans_lt (by decide)
    have hxs : x ≤ s := min_le_left s 9
    have hrem : s - x ≤ 9 * r := by
      dsimp [x]
      omega
    obtain ⟨l, hl, hsum, hdigits⟩ := ih (s - x) hrem
    refine ⟨x :: l, by simp [hl], ?_, ?_⟩
    · simp only [List.sum_cons, hsum]
      omega
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      · exact hdigits y hy

private theorem q48 (a b z : ℕ) :
    2 ^ (a + b + z) ≤ 10 ^ z * (2 ^ a * 5 ^ b) := by
  rw [pow_add, pow_add]
  calc
    2 ^ a * 2 ^ b * 2 ^ z = 2 ^ z * (2 ^ a * 2 ^ b) := by ring
    _ ≤ 10 ^ z * (2 ^ a * 5 ^ b) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))

private theorem q30 (e : ℕ) (he : 7 ≤ e) : 16 * e ≤ 2 ^ e := by
  induction e, he using Nat.le_induction with
  | base => decide
  | succ e he ih =>
    rw [pow_succ]
    omega

/-- The untouched center has enough blocks for the residue construction. -/
theorem q44 (a b z m n : ℕ) (hn : 128 ≤ n) (hm : 0 < m)
    (hfactor : n = 10 ^ z * ((2 ^ a * 5 ^ b) * m)) :
    let L := n - z
    let d := a + b + 1
    let R := (L / 2 - (3 * d + z)) / 2
    3 * d + z ≤ L / 2 ∧ m - 1 ≤ 16 * (R / 3) := by
  dsimp
  let e := a + b + z
  have hpow : 2 ^ e * m ≤ n := by
    rw [hfactor, ← mul_assoc]
    exact Nat.mul_le_mul_right m (q48 a b z)
  have hpowpos : 1 ≤ 2 ^ e := Nat.one_le_pow _ _ (by decide)
  have hmle : m ≤ n :=
    (by simpa using Nat.mul_le_mul_right m hpowpos : m ≤ 2 ^ e * m).trans hpow
  have he : 16 * e ≤ n := by
    by_cases h : e ≤ 8
    · omega
    exact (q30 e (by omega)).trans
      ((by simpa using Nat.mul_le_mul_left (2 ^ e) (Nat.succ_le_of_lt hm) : 2 ^ e ≤ 2 ^ e * m).trans hpow)
  by_cases h : e = 0
  · dsimp [e] at h
    omega
  · have htwo : 2 ≤ 2 ^ e := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (Nat.pos_of_ne_zero h)
    have hml : 2 * m ≤ n := (Nat.mul_le_mul_right _ htwo).trans hpow
    dsimp [e] at he
    omega



private theorem q41 {q : ℕ} (hq : q ∣ 81) (j : ℕ) :
    (10 : ZMod q) ^ j = 1 + 9 * (j : ZMod q) := by
  have h81 : (81 : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff 81 q).mpr hq
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ih, Nat.cast_succ]
    calc
      (1 + 9 * (j : ZMod q)) * 10 =
          1 + 9 * ((j : ZMod q) + 1) + 81 * (j : ZMod q) := by ring
      _ = _ := by rw [h81, zero_mul, add_zero]

/-- In any divisor modulus of 81 the weighted digit sum of a palindrome depends
only on its length and its unweighted digit sum. -/
private theorem q29 {q : ℕ} (hq : q ∣ 81) {l : List ℕ}
    (h : l.Palindrome) :
    2 * (↑(Nat.ofDigits (α := ℕ) 10 l) : ZMod q) =
      (2 + 9 * ((l.length : ZMod q) - 1)) * (l.sum : ZMod q) := by
  have h81 : (81 : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff 81 q).mpr hq
  induction h with
  | nil => simp
  | singleton x => simp
  | @cons_concat x l hl ih =>
    change 2 * (↑(Nat.ofDigits (α := ℕ) 10 (q5 [x] l)) : ZMod q) =
      (2 + 9 * (((q5 [x] l).length : ZMod q) - 1)) * ((q5 [x] l).sum : ZMod q)
    rw [q9, q12, q32]
    simp only [List.length_cons, List.length_nil, Nat.zero_add, pow_one,
      List.reverse_singleton, Nat.ofDigits_singleton, List.sum_cons, List.sum_nil, add_zero,
      Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [q41 hq]
    simp only [Nat.cast_add, Nat.cast_one]
    have ht :
        2 * ((x : ZMod q) + 10 * (↑(Nat.ofDigits (α := ℕ) 10 l) : ZMod q) +
            (1 + 9 * ((1 : ZMod q) + (l.length : ZMod q))) * (x : ZMod q)) =
          10 * (2 * (↑(Nat.ofDigits (α := ℕ) 10 l) : ZMod q)) +
            2 * (x : ZMod q) * (2 + 9 * ((l.length : ZMod q) + 1)) := by ring
    rw [ht, ih]
    have hz :
        (81 : ZMod q) * ((l.length : ZMod q) - 1) * (l.sum : ZMod q) = 0 := by simp [h81]
    linear_combination hz

private theorem q19 {l : List ℕ} (hp : l.Palindrome)
    (he : Even l.length) : 11 ∣ Nat.ofDigits 10 l := by
  have h10 : (10 : ZMod 11) = -1 := by decide
  have h100 : (10 : ZMod 11) ^ 2 = 1 := by decide
  induction hp with
  | nil => simp
  | singleton x => simp at he
  | @cons_concat x l hl ih =>
    change Even (q5 [x] l).length at he
    rw [q12] at he
    simp only [List.length_singleton] at he
    have hlEven : Even l.length := by
      obtain ⟨k, hk⟩ := he
      exact ⟨k - 1, by omega⟩
    have hzero : (↑(Nat.ofDigits (α := ℕ) 10 l) : ZMod 11) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (ih hlEven)
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    change (↑(Nat.ofDigits (α := ℕ) 10 (q5 [x] l)) : ZMod 11) = 0
    rw [q9]
    simp only [List.length_singleton, pow_one, List.reverse_singleton, Nat.ofDigits_singleton,
      Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hzero, mul_zero, add_zero]
    have hpw : (10 : ZMod 11) ^ l.length = 1 := by
      obtain ⟨k, hk⟩ := hlEven
      rw [show l.length = 2 * k by omega, pow_mul, h100, one_pow]
    rw [pow_add, hpw, pow_one, mul_one, h10]
    ring

private theorem q53 {l : List ℕ} (m : ℕ) (hp : l.Palindrome)
    (hsum : m ∣ l.sum) : Nat.gcd m 81 ∣ Nat.ofDigits 10 l := by
  let g := Nat.gcd m 81
  have hg : g ∣ 81 := Nat.gcd_dvd_right _ _
  have hc : Nat.Coprime g 2 := (by decide : Nat.Coprime 81 2).coprime_dvd_left hg
  apply hc.dvd_of_dvd_mul_left
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  have hs : (l.sum : ZMod g) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr ((Nat.gcd_dvd_left _ _).trans hsum)
  rw [Nat.cast_mul, Nat.cast_ofNat, q29 hg hp, hs, mul_zero]

theorem q46 (m : ℕ) (oddLength : Bool) {l : List ℕ} (hp : l.Palindrome)
    (hsum : m ∣ l.sum) (hlen : l.length % 2 = q4 oddLength) :
    Nat.gcd m (q13 oddLength) ∣ Nat.ofDigits 10 l := by
  cases oddLength
  · change Nat.gcd m 891 ∣ _
    have hm81 := q53 m hp hsum
    have hEven : Even l.length := even_iff_two_dvd.mpr (Nat.dvd_of_mod_eq_zero hlen)
    have h11 := q19 hp hEven
    let g := Nat.gcd m 891
    have hg : g ∣ 81 * 11 := Nat.gcd_dvd_right _ _
    change g ∣ _
    rw [← (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime (x := g)
      (by decide : Nat.Coprime 81 11)).mpr hg]
    have ha : Nat.gcd g 81 ∣ Nat.gcd m 81 := Nat.dvd_gcd
      ((Nat.gcd_dvd_left g 81).trans (Nat.gcd_dvd_left m 891)) (Nat.gcd_dvd_right g 81)
    have hc := (by decide : Nat.Coprime 81 11).gcd_both g g
    exact hc.mul_dvd_of_dvd_of_dvd (ha.trans hm81) ((Nat.gcd_dvd_right g 11).trans h11)
  · exact q53 m hp hsum

theorem q42 {m F P : ℕ} (hm : 0 < m)
    (hP : Nat.gcd m F ∣ P) :
    ∃ t : ZMod (m / Nat.gcd m F),
      ∀ D : ℕ, (D : ZMod (m / Nat.gcd m F)) = t → m ∣ P + F * D := by
  let g := Nat.gcd m F
  let M := m / g
  let f := F / g
  let p := P / g
  have hunit : Nat.Coprime f M :=
    (Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left F hm)).symm
  have hmg : g * M = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m F)
  have hfg : g * f = F := Nat.mul_div_cancel' (Nat.gcd_dvd_right m F)
  have hpg : g * p = P := Nat.mul_div_cancel' hP
  let u : (ZMod M)ˣ := ZMod.unitOfCoprime f hunit
  have hu : (u : ZMod M) = f := ZMod.coe_unitOfCoprime f hunit
  refine ⟨-(p : ZMod M) * ↑u⁻¹, ?_⟩
  intro D hD
  change (D : ZMod M) = -(p : ZMod M) * ↑u⁻¹ at hD
  have hzero : ((p + f * D : ℕ) : ZMod M) = 0 := by
    push_cast
    rw [hD, ← hu, mul_left_comm, Units.mul_inv, mul_one, add_neg_cancel]
  obtain ⟨w, hw⟩ := (ZMod.natCast_eq_zero_iff (p + f * D) M).mp hzero
  refine ⟨w, ?_⟩
  calc
    P + F * D = g * (p + f * D) := by rw [mul_add, ← mul_assoc, hfg, hpg]
    _ = m * w := by rw [hw, ← mul_assoc, hmg]



open OMA.S_oeis_a084023
open scoped BigOperators

def q25 : Prop :=
  ∀ base start q6 R p : ℕ, p.Prime → p ≠ 2 → (¬ p ∣ base) → Odd start →
    (q6 = 2 ∨ q6 = 4) →
    2 * (R / 3) ≤ ((Finset.univ : Finset (Fin R)).filter (fun i =>
      (∑ k ∈ Finset.range (start + q6 * i.val), base ^ k) % p ≠ 0)).card

def q59 : Prop :=
  ∀ (R M : ℕ), 0 < M → ∀ (a : Fin R → ℕ),
    (∀ d : ℕ, d ∣ M → 1 < d →
      d - 1 ≤ 8 * ((Finset.univ : Finset (Fin R)).filter (fun i => a i % d ≠ 0)).card) →
    ∀ t : ZMod M, ∃ c : Fin R → Fin 9,
      (∑ i : Fin R, ((c i : ℕ) : ZMod M) * (a i : ZMod M)) = t

private theorem q38 (l : List ℕ) (h : ∀ x ∈ l, x < 10) :
    l.sum ≤ 9 * l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp only [List.sum_cons, List.length_cons]
    omega

private theorem q27 (a b : ℕ) (hnpart : ¬ 10 ∣ 2 ^ a * 5 ^ b) :
    ∃ first tail, first ≠ 0 ∧ (first :: tail : List ℕ).length = a + b + 1 ∧
      Nat.ofDigits 10 (first :: tail) = 2 ^ a * 5 ^ b ∧
      ∀ x ∈ (first :: tail : List ℕ), x < 10 := by
  let B := 2 ^ a * 5 ^ b
  let d := a + b + 1
  have hB : 0 < B := by positivity
  have hBlt : B < 10 ^ d := by
    calc
      B ≤ 10 ^ a * 10 ^ b := Nat.mul_le_mul
        (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left (by decide) _)
      _ = 10 ^ (a + b) := (pow_add _ _ _).symm
      _ < 10 ^ d := Nat.pow_lt_pow_right (by decide) (by omega)
  let l := Nat.digitsAppend 10 d B
  have hlen : l.length = d := Nat.length_digitsAppend (by decide) _ hBlt
  have hval : Nat.ofDigits 10 l = B := by
    change Nat.ofDigits 10 (Nat.digitsAppend 10 d B) = B
    rw [Nat.digitsAppend, Nat.ofDigits_append_replicate_zero, Nat.ofDigits_digits]
  have hdigits : ∀ x ∈ l, x < 10 := fun x hx =>
    Nat.lt_of_mem_digitsAppend (by decide) _ _ hx
  let tail := Nat.digits 10 (B / 10) ++ List.replicate (d - (Nat.digits 10 B).length) 0
  have hcons : l = B % 10 :: tail := by
    unfold l tail Nat.digitsAppend
    conv_lhs => lhs; rw [Nat.digits_def' (by decide) hB]
    rfl
  exact ⟨B % 10, tail, fun h => hnpart (Nat.dvd_of_mod_eq_zero h),
    hcons ▸ hlen, hcons ▸ hval, hcons ▸ hdigits⟩

private theorem q21 (geometry : q25)
    (oddLength : Bool) {R p d outerLength : ℕ} (hp : p.Prime)
    (hp10 : ¬ p ∣ 10) (hd : p ∣ d) :
    2 * (R / 3) ≤ ((Finset.univ : Finset (Fin R)).filter fun i =>
      (10 ^ outerLength * q1 oddLength R i) % d ≠ 0).card := by
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact hp10 (by decide)
  have hp100 : ¬ p ∣ 100 := fun h => hp10 (hp.dvd_of_dvd_pow (n := 2) h)
  have hg : 2 * (R / 3) ≤ ((Finset.univ : Finset (Fin R)).filter (fun i =>
      q15 oddLength i.val % p ≠ 0)).card := by
    cases oddLength
    · simpa only [q15, Bool.false_eq_true, ↓reduceIte] using
        geometry 100 1 2 R p hp hp2 hp100 (by decide) (Or.inl rfl)
    · simpa only [q15, ↓reduceIte] using
        geometry 10 3 4 R p hp hp2 hp10 (by decide) (Or.inr rfl)
  apply hg.trans (Finset.card_le_card ?_)
  intro i hi
  have hi' := (Finset.mem_filter.mp hi).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  intro hzero
  have h := hd.trans (Nat.dvd_of_mod_eq_zero hzero)
  rw [q1] at h
  rcases hp.dvd_mul.mp h with hleft | hright
  · exact hp10 (hp.dvd_of_dvd_pow hleft)
  · rcases hp.dvd_mul.mp hright with hleft | hright
    · exact hp100 (hp.dvd_of_dvd_pow hleft)
    · exact hi' (Nat.mod_eq_zero_of_dvd hright)

private theorem q18 (outer inner inner0 : List ℕ) (F D : ℕ)
    (hlen : inner.length = inner0.length)
    (h : Nat.ofDigits 10 inner = Nat.ofDigits 10 inner0 + F * D) :
    Nat.ofDigits 10 (q5 outer inner) =
      Nat.ofDigits 10 (q5 outer inner0) + F * (10 ^ outer.length * D) := by
  rw [q9, q9, h, hlen]
  ring

private theorem q28 {first : ℕ} {tail inner : List ℕ} (hfirst : first ≠ 0) :
    ∀ h : q5 (first :: tail) inner ≠ [],
      (q5 (first :: tail) inner).getLast h ≠ 0 := by
  have hshape : q5 (first :: tail) inner =
      ((first :: tail) ++ inner ++ tail.reverse) ++ [first] := by
    simp [q5, List.append_assoc]
  simp only [hshape, List.getLast_append_singleton, ne_eq]
  exact fun _ => hfirst

theorem exists_witness_large_of_cover (geometry : q25) (cover : q59)
    (n : ℕ) (hn : 128 ≤ n) : ∃ N, qualifies n N := by
  obtain ⟨a, b, m, hm, hmc, hpart, hf⟩ := q49 n (by omega)
  let z := tz n
  let B := 2 ^ a * 5 ^ b
  let L := n - z
  let d := a + b + 1
  let reserveLength := 2 * d + z
  let R := (L / 2 - (3 * d + z)) / 2
  let extra := (L / 2 - (3 * d + z)) % 2
  let oddLength := decide (L % 2 = 1)
  have hcenter : q4 oddLength = L % 2 := by
    by_cases h : L % 2 = 1
    · simp [oddLength, q4, h]
    · simp [oddLength, q4, h]
      omega
  have hf' : n = 10 ^ z * (B * m) := hf
  have hm_dvd_n : m ∣ n := by
    rw [hf']
    exact dvd_mul_of_dvd_right (dvd_mul_left m B) _
  obtain ⟨hroom, hcount⟩ := q44 a b z m n hn hm hf'
  have hroom' : 3 * d + z ≤ L / 2 := hroom
  have hcount' : m - 1 ≤ 16 * (R / 3) := hcount
  obtain ⟨first, tail, hfirst, hpLen, hpNum, hpDigits⟩ := q27 a b hpart
  let initial := first :: tail
  have hinitLen : initial.length = d := hpLen
  have hinitNum : Nat.ofDigits 10 initial = B := hpNum
  have hinitD : ∀ x ∈ initial, x < 10 := hpDigits
  have hinitSum := q38 initial hinitD
  rw [hinitLen] at hinitSum
  let reserveSum := 4 * reserveLength + 2 * z + 4 * d - initial.sum
  have hresBound : reserveSum ≤ 9 * reserveLength := by
    dsimp [reserveSum, reserveLength]
    omega
  obtain ⟨reserve, hresLen, hresSum, hresDigits⟩ :=
    q50 reserveLength reserveSum hresBound
  let outer := initial ++ reserve ++ List.replicate extra 4
  have houtLen : outer.length = d + reserveLength + extra := by
    simp [outer, hinitLen, hresLen, Nat.add_assoc]
  have houtSum : outer.sum = 4 * (d + reserveLength + extra) + 2 * z := by
    simp only [outer, List.sum_append, List.sum_replicate, hresSum]
    dsimp [reserveSum, reserveLength]
    omega
  have houtDigits : ∀ x ∈ outer, x < 10 := by
    intro x hx
    simp only [outer, List.mem_append] at hx
    rcases hx with (h | h) | h
    · exact hinitD x h
    · exact hresDigits x h
    · obtain ⟨_, rfl⟩ := List.mem_replicate.mp h
      decide
  let word (v : Fin R → Fin 9) := q5 outer (q2 oddLength R v)
  have hwordLen (v : Fin R → Fin 9) : (word v).length = L := by
    change (q5 outer (q2 oddLength R v)).length = L
    rw [q12, q11, hcenter, houtLen]
    dsimp [L, reserveLength, R, extra] at *
    omega
  have hwordSum (v : Fin R → Fin 9) : (word v).sum = 4 * n := by
    change (q5 outer (q2 oddLength R v)).sum = 4 * n
    rw [q32, q69, hcenter, houtSum]
    dsimp [L, reserveLength, R, extra] at *
    omega
  have hwordPal (v : Fin R → Fin 9) : (word v).Palindrome :=
    q16 _ _ (q39 _ _ _)
  let F := q13 oddLength
  let P0 := Nat.ofDigits 10 (word (fun _ => 0))
  have hP0 : Nat.gcd m F ∣ P0 := by
    apply q46 m oddLength (hwordPal _)
    · rw [hwordSum]
      exact dvd_mul_of_dvd_right hm_dvd_n _
    · rw [hwordLen, hcenter]
  let M := m / Nat.gcd m F
  have hMdiv : M ∣ m := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left m F)
  have hMpos : 0 < M := Nat.pos_of_dvd_of_pos hMdiv hm
  let coefficient (i : Fin R) := 10 ^ outer.length * q1 oddLength R i
  have hcover (q : ℕ) (hqM : q ∣ M) (hq : 1 < q) :
      q - 1 ≤ 8 * ((Finset.univ : Finset (Fin R)).filter
        (fun i => coefficient i % q ≠ 0)).card := by
    obtain ⟨p, hp, hpq⟩ := Nat.exists_prime_and_dvd (by omega : q ≠ 1)
    have hqm : q ∣ m := hqM.trans hMdiv
    have hpm : p ∣ m := hpq.trans hqm
    have hp10 : ¬ p ∣ 10 := by
      intro hd
      have he := Nat.dvd_gcd hpm hd
      rw [hmc.gcd_eq_one] at he
      exact hp.not_dvd_one he
    have hnonzero := q21 geometry oddLength
      (R := R) (outerLength := outer.length) hp hp10 hpq
    have hqle := Nat.le_of_dvd hm hqm
    calc
      q - 1 ≤ m - 1 := Nat.sub_le_sub_right hqle 1
      _ ≤ 16 * (R / 3) := hcount'
      _ = 8 * (2 * (R / 3)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 8 hnonzero
  obtain ⟨t, ht⟩ := q42 hm hP0
  obtain ⟨v, hv⟩ := cover R M hMpos coefficient hcover t
  let P := Nat.ofDigits 10 (word v)
  have hPv : P = P0 + F * ∑ i : Fin R, (v i).val * coefficient i := by
    have ha := q18 outer (q2 oddLength R v)
      (q2 oddLength R (fun _ => 0)) F
      (∑ i : Fin R, (v i).val * q1 oddLength R i)
      (by rw [q11, q11]) (q63 oddLength R v)
    change P = P0 + F * _ at ha
    have hsum : 10 ^ outer.length * (∑ i : Fin R, (v i).val * q1 oddLength R i) =
        ∑ i : Fin R, (v i).val * coefficient i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      dsimp [coefficient]
      ring
    rw [ha, hsum]
  have hmP : m ∣ P := by
    rw [hPv]
    apply ht
    push_cast
    exact hv
  have hBpow : B ∣ 10 ^ d := by
    rw [show (10 : ℕ) = 2 * 5 by decide, mul_pow]
    exact Nat.mul_dvd_mul (Nat.pow_dvd_pow _ (by dsimp [d]; omega))
      (Nat.pow_dvd_pow _ (by dsimp [d]; omega))
  have houterPow : B ∣ 10 ^ outer.length :=
    hBpow.trans (Nat.pow_dvd_pow _ (by rw [houtLen]; omega))
  have houterNum : B ∣ Nat.ofDigits 10 outer := by
    unfold outer
    rw [List.append_assoc, Nat.ofDigits_append, hinitNum, hinitLen]
    exact dvd_add dvd_rfl (dvd_mul_of_dvd_left hBpow _)
  have hBP : B ∣ P := by
    change B ∣ Nat.ofDigits 10 (q5 outer (q2 oddLength R v))
    rw [q9, pow_add]
    exact dvd_add (dvd_add houterNum (dvd_mul_of_dvd_left houterPow _))
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left houterPow _) _)
  have hBmc : B.Coprime m := (hmc.symm.pow_left d).coprime_dvd_left hBpow
  have hNP : n ∣ P * 10 ^ z := by
    rw [hf', mul_comm P]
    exact Nat.mul_dvd_mul_left _ (hBmc.mul_dvd_of_dvd_of_dvd hBP hmP)
  have houterHead : outer = first :: (tail ++ reserve ++ List.replicate extra 4) := by
    simp [outer, initial, List.append_assoc]
  have hlast : ∀ h : word v ≠ [], (word v).getLast h ≠ 0 := by
    have horig : word v = q5 (first :: (tail ++ reserve ++ List.replicate extra 4))
        (q2 oddLength R v) := by
      change q5 outer _ = _
      rw [houterHead]
    simpa only [horig] using
      (q28 (tail := tail ++ reserve ++ List.replicate extra 4)
        (inner := q2 oddLength R v) hfirst)
  have hcanon : Nat.digits 10 P = word v :=
    Nat.digits_ofDigits 10 (by decide) _ (q31 _ _ houtDigits (q57 _ _ _)) hlast
  have hP : P ≠ 0 := by
    intro hzero
    have h0 : (word v).length = 0 := by rw [← hcanon, hzero]; simp
    rw [hwordLen] at h0
    dsimp [d] at hroom'
    omega
  refine ⟨P * 10 ^ z, P, z, hP, rfl, ?_, ?_, rfl, hNP, ?_⟩
  · rw [hcanon]
    exact hwordPal v
  · rw [hcanon, hwordLen]
    dsimp [L]
    exact Nat.sub_add_cancel (by omega)
  · rw [hcanon, hwordSum]
    exact dvd_mul_left n 4

end OMA.A084023

namespace A084023Geometry

open scoped BigOperators

private def q68 (base n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, base ^ k

private theorem q52 (base n p : ℕ) :
    (q68 base n : ZMod p) = ∑ k ∈ Finset.range n, (base : ZMod p) ^ k := by
  simp [q68]

private theorem q55 (q6 gap : ℕ) (ht : q6 = 2 ∨ q6 = 4)
    (hgap : 1 ≤ gap) (hg' : gap ≤ 2) : q6 * gap ∣ 8 := by
  rcases ht with rfl | rfl <;> interval_cases gap <;> decide

private theorem q64 {start q6 : ℕ} (hs : Odd start) (ht : q6 = 2 ∨ q6 = 4)
    (i : ℕ) : Odd (start + q6 * i) := by
  obtain ⟨k, hk⟩ := hs
  rcases ht with rfl | rfl
  · exact ⟨k + i, by omega⟩
  · exact ⟨k + 2 * i, by omega⟩

private theorem q24 {base start q6 p i j : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hs : Odd start) (ht : q6 = 2 ∨ q6 = 4)
    (hij : i < j) (hclose : j ≤ i + 2)
    (hi : q68 base (start + q6 * i) % p = 0)
    (hj : q68 base (start + q6 * j) % p = 0) : False := by
  let m := start + q6 * i
  let gap := j - i
  let k := q6 * gap
  let r : ZMod p := base
  have hsum : m + k = start + q6 * j := by
    dsimp [m, k, gap]
    rw [Nat.mul_sub_left_distrib]
    have hle := Nat.mul_le_mul_left q6 (Nat.le_of_lt hij)
    omega
  have hk : k ∣ 8 := q55 q6 gap ht (by dsimp [gap]; omega) (by dsimp [gap]; omega)
  have hcop : p.Coprime (2 ^ 3) := (Nat.coprime_two_right.mpr (hp.odd_of_ne_two hp2)).pow_right 3
  have iz : (∑ l ∈ Finset.range m, r ^ l) = 0 := by
    rw [← q52]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_iff_mod_eq_zero.mpr hi)
  have jz : (∑ l ∈ Finset.range (m + k), r ^ l) = 0 := by
    rw [hsum, ← q52]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_iff_mod_eq_zero.mpr hj)
  by_cases hr : r = 1
  · have hm : (m : ZMod p) = 0 := by simpa [hr] using iz
    have hmk : ((m + k : ℕ) : ZMod p) = 0 := by simpa [hr] using jz
    have hkc : (k : ZMod p) = 0 := by simpa [Nat.cast_add, hm] using hmk
    have hpk : p ∣ k := (ZMod.natCast_eq_zero_iff _ _).mp hkc
    exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hcop (dvd_refl _) (dvd_trans hpk hk))
  · have hm : r ^ m = 1 := by
      have h := geom_sum_mul r m
      rw [iz, zero_mul] at h
      exact sub_eq_zero.mp h.symm
    have hmk : r ^ (m + k) = 1 := by
      have h := geom_sum_mul r (m + k)
      rw [jz, zero_mul] at h
      exact sub_eq_zero.mp h.symm
    have hk' : r ^ k = 1 := by rwa [pow_add, hm, one_mul] at hmk
    have hdm : orderOf r ∣ m := orderOf_dvd_of_pow_eq_one hm
    have hd8 : orderOf r ∣ 2 ^ 3 := dvd_trans (orderOf_dvd_of_pow_eq_one hk') hk
    have hcm : m.Coprime (2 ^ 3) :=
      (Nat.coprime_two_right.mpr (q64 hs ht i)).pow_right 3
    exact hr (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcm hdm hd8))

theorem geometric_surviving_count (base start q6 R p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (_hpBase : ¬ p ∣ base) (hs : Odd start) (ht : q6 = 2 ∨ q6 = 4) :
    2 * (R / 3) ≤ ((Finset.univ : Finset (Fin R)).filter
      (fun i => (∑ k ∈ Finset.range (start + q6 * i.val), base ^ k) % p ≠ 0)).card := by
  let good (i : ℕ) := q68 base (start + q6 * i) % p ≠ 0
  have hgood : ∀ a b, a < b → b ≤ a + 2 → ¬ good a → good b := by
    intro a b hab hd ha hb
    exact q24 hp hp2 hs ht hab hd (not_not.mp ha) hb
  let select (i : ℕ) (j : ℕ) :=
    if j = 0 then (if good i then 0 else 1)
    else if good i ∧ good (i + 1) then 1 else 2
  have hselect (i : ℕ) (j : Fin 2) : select i j < 3 ∧ good (i + select i j) := by
    rcases j with ⟨j, hj⟩
    interval_cases j
    · by_cases hi : good i
      · simp [select, hi]
      · have h := hgood i (i + 1) (by omega) (by omega) hi
        simp [select, hi, h]
    · by_cases hi : good i
      · by_cases hnext : good (i + 1)
        · simp [select, hi, hnext]
        · have h := hgood (i + 1) (i + 2) (by omega) (by omega) hnext
          simp [select, hi, hnext, h]
      · have h := hgood i (i + 2) (by omega) (by omega) hi
        simp [select, hi, h]
  have hselect_lt (i : ℕ) : select i 0 < select i 1 := by
    by_cases hi : good i
    · by_cases hnext : good (i + 1) <;> simp [select, hi, hnext]
    · simp [select, hi]
  let f (a : Fin (R / 3) × Fin 2) : Fin R :=
    ⟨3 * a.1.val + select (3 * a.1.val) a.2.val,
      by have := a.1.isLt; have := (hselect (3 * a.1.val) a.2).1; omega⟩
  have hf (a : Fin (R / 3) × Fin 2) : good (f a).val :=
    (hselect (3 * a.1.val) a.2).2
  let target := (Finset.univ : Finset (Fin R)).filter (fun i => good i.val)
  let f' (a : Fin (R / 3) × Fin 2) : {b // b ∈ target} :=
    ⟨f a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf a⟩⟩
  have hinj : Function.Injective f' := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ he
    have he' := congrArg (fun b : {b // b ∈ target} => b.val.val) he
    change 3 * i.val + select (3 * i.val) j.val = 3 * i'.val + select (3 * i'.val) j'.val at he'
    have h₁ := (hselect (3 * i.val) j).1
    have h₂ := (hselect (3 * i'.val) j').1
    have hii : i = i' := Fin.ext (by omega)
    subst i'
    have hsame : select (3 * i.val) j.val = select (3 * i.val) j'.val := by omega
    have hjj : j = j' := by
      by_contra hne
      have hne' : j.val ≠ j'.val := fun q => hne (Fin.ext q)
      have hlt := hselect_lt (3 * i.val)
      have hj := j.isLt
      have hj' := j'.isLt
      interval_cases j.val <;> interval_cases j'.val <;> omega
    subst j'
    rfl
  have h := Fintype.card_le_of_injective f' hinj
  rw [Fintype.card_coe] at h
  change 2 * (R / 3) ≤ target.card
  simpa only [Fintype.card_prod, Fintype.card_fin, Nat.mul_comm] using h

end A084023Geometry

open scoped BigOperators

namespace CyclicSumset

private def q6 {A : Type*} [AddCommGroup A] [DecidableEq A]
    (b : A) (s : Finset A) : Finset A :=
  s ∪ s.image (fun x => x + b)

private def q7 {A : Type*} [AddCommGroup A] [DecidableEq A]
    (b : A) : ℕ → Finset A → Finset A
  | 0, s => s
  | k + 1, s => q6 b (q7 b k s)

private def q23 {A : Type*} [AddCommGroup A] [DecidableEq A] :
    (R : ℕ) → (Fin R → A) → Finset A
  | 0, _ => {0}
  | R + 1, a => q7 (a 0) 8 (q23 R (fun i => a i.succ))

private def q3 {A : Type*} [AddCommGroup A] (s : Finset A) : AddSubgroup A where
  carrier := {d | ∀ x : A, x + d ∈ s ↔ x ∈ s}
  zero_mem' := fun x => by simp
  add_mem' := by
    intro a b ha hb x
    change (∀ x : A, x + a ∈ s ↔ x ∈ s) at ha
    change (∀ x : A, x + b ∈ s ↔ x ∈ s) at hb
    change x + (a + b) ∈ s ↔ x ∈ s
    rw [← add_assoc, hb, ha]
  neg_mem' := by
    intro a ha x
    change (∀ x : A, x + a ∈ s ↔ x ∈ s) at ha
    change x + -a ∈ s ↔ x ∈ s
    simpa [add_assoc] using (ha (x + -a)).symm

private lemma q34 {A : Type*} [AddCommGroup A] [DecidableEq A]
    {s : Finset A} {d : A} (hd : d ∈ q3 s) (b : A) :
    d ∈ q3 (q6 b s) := by
  change (∀ x : A, x + d ∈ s ↔ x ∈ s) at hd
  change ∀ x : A, x + d ∈ q6 b s ↔ x ∈ q6 b s
  intro x
  simp only [q6, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (hx | ⟨y, hy, he⟩)
    · exact Or.inl ((hd x).mp hx)
    · refine Or.inr ⟨y - d, (hd (y - d)).mp (by simpa using hy), ?_⟩
      calc
        y - d + b = (y + b) - d := by abel
        _ = x := by rw [he]; abel
  · rintro (hx | ⟨y, hy, he⟩)
    · exact Or.inl ((hd x).mpr hx)
    · refine Or.inr ⟨y + d, (hd y).mpr hy, ?_⟩
      calc
        y + d + b = (y + b) + d := by abel
        _ = x + d := by rw [he]

private lemma q47 {A : Type*} [AddCommGroup A] [DecidableEq A]
    {s : Finset A} {d : A} (hd : d ∈ q3 s) (b : A) (k : ℕ) :
    d ∈ q3 (q7 b k s) := by
  induction k with
  | zero => exact hd
  | succ k ih => exact q34 ih b

private lemma q66 {A : Type*} [AddCommGroup A] [DecidableEq A]
    (s : Finset A) (b : A) : s.card ≤ (q6 b s).card :=
  Finset.card_le_card Finset.subset_union_left

private lemma q33 {A : Type*} [AddCommGroup A] [DecidableEq A]
    (s : Finset A) (b : A) (hb : b ∉ q3 s) : s.card < (q6 b s).card := by
  by_contra h
  have he : q6 b s = s :=
    (Finset.eq_of_subset_of_card_le Finset.subset_union_left (Nat.le_of_not_gt h)).symm
  have hsub : s.image (fun x => x + b) ⊆ s := by
    intro x hx
    have hx' : x ∈ q6 b s := Finset.mem_union.mpr (Or.inr hx)
    rwa [he] at hx'
  have himage : s.image (fun x => x + b) = s := by
    have hinj : Function.Injective (fun x : A => x + b) := fun _ _ hxy => add_right_cancel hxy
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_image_of_injective s hinj]
  apply hb
  change ∀ x : A, x + b ∈ s ↔ x ∈ s
  intro x
  constructor
  · intro hx
    rw [← himage] at hx
    obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hx
    rwa [add_right_cancel he] at hy
  · intro hx
    have hx' : x + b ∈ s.image (fun x => x + b) := Finset.mem_image.mpr ⟨x, hx, rfl⟩
    rwa [himage] at hx'

private lemma q58 {A : Type*} [AddCommGroup A] [DecidableEq A]
    (s : Finset A) (b : A) (k : ℕ)
    (h : ∀ d ∈ q3 (q7 b k s), d = 0) :
    s.card + (if b = 0 then 0 else k) ≤ (q7 b k s).card := by
  induction k with
  | zero => simp [q7]
  | succ k ih =>
    have hp : ∀ d ∈ q3 (q7 b k s), d = 0 :=
      fun d hd => h d (q34 hd b)
    have hrec := ih hp
    by_cases hb : b = 0
    · have hs := q66 (q7 b k s) b
      simp only [hb, if_true, q7] at hrec hs ⊢
      omega
    · have hs := q33 (q7 b k s) b (fun hp' => hb (hp b hp'))
      simp only [hb, if_false, q7] at hrec ⊢
      omega

private lemma q65 {A : Type*} [AddCommGroup A] [DecidableEq A]
    (R : ℕ) (a : Fin R → A) (h : ∀ d ∈ q3 (q23 R a), d = 0) :
    1 + 8 * (∑ i : Fin R, if a i ≠ 0 then 1 else 0) ≤ (q23 R a).card := by
  induction R with
  | zero => simp [q23]
  | succ R ih =>
    let s := q23 R (fun i : Fin R => a i.succ)
    have hprev : ∀ d ∈ q3 s, d = 0 :=
      fun d hd => h d (q47 hd (a 0) 8)
    have hrec := ih (fun i : Fin R => a i.succ) hprev
    have hstep := q58 s (a 0) 8 h
    rw [Fin.sum_univ_succ]
    change _ ≤ (q7 (a 0) 8 s).card
    change 1 + 8 * (∑ i : Fin R, if a i.succ ≠ 0 then 1 else 0) ≤ s.card at hrec
    by_cases hb : a 0 = 0 <;> simp only [hb, ne_eq, not_true_eq_false, not_false_eq_true,
      if_true, if_false] at hstep hrec ⊢ <;> omega

private lemma q62 {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [DecidableEq A] [DecidableEq B] (f : A →+ B) (b : A) (s : Finset A) :
    (q6 b s).image f = q6 (f b) (s.image f) := by
  simp only [q6, Finset.image_union, Finset.image_image, Function.comp_def, map_add]

private lemma q56 {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [DecidableEq A] [DecidableEq B] (f : A →+ B) (b : A) (s : Finset A) (k : ℕ) :
    (q7 b k s).image f = q7 (f b) k (s.image f) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [q7, q7, q62, ih]

private lemma q61 {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [DecidableEq A] [DecidableEq B] (f : A →+ B) (R : ℕ) (a : Fin R → A) :
    (q23 R a).image f = q23 R (fun i => f (a i)) := by
  induction R with
  | zero => simp [q23]
  | succ R ih => rw [q23, q23, q56, ih]

private lemma q10 {A : Type*} [AddCommGroup A] [DecidableEq A]
    (s : Finset A) [DecidableEq (A ⧸ q3 s)] (x : A) :
    QuotientAddGroup.mk' (q3 s) x ∈ s.image (QuotientAddGroup.mk' (q3 s)) ↔ x ∈ s := by
  constructor
  · intro hx
    obtain ⟨y, hy, hq⟩ := Finset.mem_image.mp hx
    have hp : x - y ∈ q3 s := QuotientAddGroup.eq_iff_sub_mem.mp hq.symm
    change ∀ z : A, z + (x - y) ∈ s ↔ z ∈ s at hp
    have hxy : y + (x - y) = x := by abel
    exact hxy ▸ (hp y).mpr hy
  · intro hx
    exact Finset.mem_image.mpr ⟨x, hx, rfl⟩

private lemma q26 {A : Type*} [AddCommGroup A] [DecidableEq A]
    (s : Finset A) [DecidableEq (A ⧸ q3 s)] :
    ∀ d ∈ q3 (s.image (QuotientAddGroup.mk' (q3 s))), d = 0 := by
  intro d hd
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective (q3 s) d
  have hy : y ∈ q3 s := by
    change ∀ x : A, x + y ∈ s ↔ x ∈ s
    intro x
    change ∀ e, e + QuotientAddGroup.mk' (q3 s) y ∈
      s.image (QuotientAddGroup.mk' (q3 s)) ↔
      e ∈ s.image (QuotientAddGroup.mk' (q3 s)) at hd
    simpa only [← map_add, q10] using
      hd (QuotientAddGroup.mk' (q3 s) x)
  exact (QuotientAddGroup.eq_zero_iff y).mpr hy

private lemma q60 {A : Type*} [AddCommGroup A] [DecidableEq A]
    (s : Finset A) (b : A) (k : ℕ) {x : A} (hx : x ∈ q7 b k s) :
    ∃ j ≤ k, ∃ y ∈ s, x = y + j • b := by
  induction k generalizing x with
  | zero => exact ⟨0, le_rfl, x, hx, by simp⟩
  | succ k ih =>
    change x ∈ q6 b (q7 b k s) at hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨j, hj, y, hy, rfl⟩ := ih hx
      exact ⟨j, hj.trans (Nat.le_succ _), y, hy, rfl⟩
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, hj, y, hy, rfl⟩ := ih hz
      exact ⟨j + 1, Nat.succ_le_succ hj, y, hy, by rw [succ_nsmul, add_assoc]⟩

private lemma q67 {A : Type*} [AddCommGroup A] [DecidableEq A]
    (R : ℕ) (a : Fin R → A) {x : A} (hx : x ∈ q23 R a) :
    ∃ c : Fin R → Fin 9, (∑ i : Fin R, (c i : ℕ) • a i) = x := by
  induction R generalizing x with
  | zero =>
    have hx' : x = 0 := Finset.mem_singleton.mp hx
    subst x
    exact ⟨Fin.elim0, by simp⟩
  | succ R ih =>
    obtain ⟨j, hj, y, hy, rfl⟩ :=
      q60 (q23 R (fun i : Fin R => a i.succ)) (a 0) 8 hx
    obtain ⟨c, hc⟩ := ih _ hy
    refine ⟨Fin.cons ⟨j, by omega⟩ c, ?_⟩
    rw [Fin.sum_univ_succ, add_comm]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_mk, hc]

/-- Every residue is obtained with coefficients in `0, …, 8` if for each nontrivial
divisor `d` of the modulus there are enough weights that are nonzero modulo `d`. -/
theorem coefficientsCover (M : ℕ) [NeZero M] {R : ℕ} (a : Fin R → ℕ)
    (h : ∀ d : ℕ, d ∣ M → 1 < d →
      d - 1 ≤ 8 * ((Finset.univ : Finset (Fin R)).filter (fun i => a i % d ≠ 0)).card)
    (t : ZMod M) :
    ∃ c : Fin R → Fin 9,
      (∑ i : Fin R, ((c i : ℕ) : ZMod M) * (a i : ZMod M)) = t := by
  classical
  let s := q23 R (fun i => (a i : ZMod M))
  let H := q3 s
  let Q := ZMod M ⧸ H
  let q : ZMod M →+ Q := QuotientAddGroup.mk' H
  let : Fintype Q := Fintype.ofFinite Q
  let d := addOrderOf (q 1)
  have hnat (n : ℕ) : n • q 1 = q (n : ZMod M) := by
    rw [← map_nsmul, nsmul_eq_mul, mul_one]
  have hdiv (n : ℕ) : d ∣ n ↔ q (n : ZMod M) = 0 := by
    rw [← hnat]
    exact addOrderOf_dvd_iff_nsmul_eq_zero
  have hdM : d ∣ M := (hdiv M).mpr (by rw [ZMod.natCast_self, map_zero])
  have hdQ : d = Fintype.card Q := by
    rw [← Nat.card_eq_fintype_card]
    apply addOrderOf_eq_card_of_forall_mem_zmultiples
    intro x
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective H x
    refine ⟨(y.val : ℤ), ?_⟩
    change (y.val : ℤ) • q 1 = q y
    rw [natCast_zsmul, hnat, ZMod.natCast_zmod_val]
  have hsame (i : Fin R) : (q (a i : ZMod M) ≠ 0) ↔ a i % d ≠ 0 := by
    change ¬(q (a i : ZMod M) = 0) ↔ ¬(a i % d = 0)
    rw [← hdiv, Nat.dvd_iff_mod_eq_zero]
  have hs : s.image q = q23 R (fun i => q (a i : ZMod M)) :=
    q61 q R _
  have haper : ∀ e ∈ q3 (q23 R (fun i => q (a i : ZMod M))), e = 0 := by
    rw [← hs]
    exact q26 s
  have hcard : 1 + 8 * ((Finset.univ : Finset (Fin R)).filter (fun i => a i % d ≠ 0)).card ≤
      (q23 R (fun i => q (a i : ZMod M))).card := by
    simpa only [hsame, Finset.sum_boole, Nat.cast_id] using
      q65 R (fun i => q (a i : ZMod M)) haper
  have hsize : d ≤ (s.image q).card := by
    rw [hs]
    by_cases hd : 1 < d
    · have hcount := h d hdM hd
      omega
    · omega
  have hfull : s.image q = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simpa only [Finset.card_univ, ← hdQ])
  have ht : t ∈ s := (q10 s t).mp (by
    change q t ∈ s.image q
    rw [hfull]
    exact Finset.mem_univ _)
  simpa only [nsmul_eq_mul] using q67 R (fun i => (a i : ZMod M)) ht

end CyclicSumset

theorem OMA.solution : type_of% @OMA.S_oeis_a084023.main := by
  apply OMA.A084023.exact_of_witness
  intro n hn
  by_cases hsmall : n < 128
  · exact OMA.A084023.exists_witness_small n hn hsmall
  · refine OMA.A084023.exists_witness_large_of_cover
      A084023Geometry.geometric_surviving_count ?_ n (Nat.le_of_not_gt hsmall)
    intro R M hM a h t
    let : NeZero M := ⟨Nat.ne_of_gt hM⟩
    exact CyclicSumset.coefficientsCover M a h t
